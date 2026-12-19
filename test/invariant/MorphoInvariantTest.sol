// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

import {BaseTest} from "../BaseTest.sol";
import {Market} from "../../src/interfaces/IMorpho.sol";
import {SharesMathLib} from "../../src/libraries/SharesMathLib.sol";

/// @title MorphoInvariantTest
/// @notice Stateful invariant suite for a single Morpho Blue market, built on BaseTest.
/// @dev Coverage:
///      1. sharesConserved: supply/borrow shares summed over the deduplicated holder set
///         (two suppliers, borrower, fee recipient), so no single holder can mask a leak.
///      2. Ghost accounting identities: cash C+W+L = C0+P+R, supply book S+W+D = S0+P+I,
///         borrow book B+debtReduced+D = B0+L+I. Every ghost variable is referenced by an
///         invariant. Repaid assets R and debt reduced are tracked separately: when
///         zeroFloorSub truncates, the two differ and must not be conflated.
///      3. Handler success-rate accounting: successes/failures counted per action,
///         failures classified by revert selector; afterInvariant asserts success floors
///         for the deterministic actions.
///      4. roundTrip bounds raised to the real share range (totalShares up to 1e36),
///         plus directed boundary cases and a fuzz entry point.
///      5. Small supply/withdraw path (1..100) covering the formation of non-integer
///         exchange rates.
///      Scope limits: single market, no liquidate path (bad debt D is identically 0),
///      loan and collateral tokens are distinct, no transfers outside the handler.
contract MorphoInvariantHandler is BaseTest {
    /// @dev Second supplier, distinct from SUPPLIER/BORROWER and from the fee recipient.
    address internal constant SUPPLIER2 = address(0x5EED2);
    // FEE_RECIPIENT and OWNER are inherited from BaseTest (internal state vars,
    // set in BaseTest.setUp; morpho.feeRecipient already == FEE_RECIPIENT).

    /// @dev Fee toggle levels: 0 and 10% (MAX_FEE = 25%).
    uint256 internal constant FEE_ON = 0.1e18;

    // ---- Ghost accounting variables (all referenced by invariants) ----
    uint256 public ghostSupplied; // P: cumulative assets actually supplied (supply return value)
    uint256 public ghostWithdrawn; // W: cumulative assets actually withdrawn (withdraw return value)
    uint256 public ghostBorrowed; // L: cumulative assets actually borrowed (borrow return value)
    uint256 public ghostRepaid; // R: cumulative assets actually repaid (repay return value, pulled by the protocol)
    uint256 public ghostDebtReduced; // Cumulative debt reduced (actual decrease of totalBorrowAssets, tracked apart from R)
    uint256 public ghostInterest; // I: cumulative interest (inferred from totalSupplyAssets deltas around each call)
    uint256 public ghostBadDebt; // D: cumulative bad debt written off. No liquidate path here, identically 0 (see scope limits)
    uint256 public ghostBookAnomaly; // Count of book deltas implying negative interest/debt reduction; must stay 0

    // ---- setUp baselines (identities carry baselines, no zero-initial assumption) ----
    uint256 public ghostInitialMorphoLoanBalance; // C0
    uint256 public ghostInitialSupplyAssets; // S0
    uint256 public ghostInitialBorrowAssets; // B0

    /// @dev Whether the fee was successfully armed in setUp (handler pranks OWNER).
    ///      If false, the feeRecipient share path is uncovered; check this value in output.
    bool public ghostFeeArmed;

    // ---- Success-rate accounting: indices map one-to-one to handler actions ----
    uint256 internal constant ACT_SUPPLY = 0;
    uint256 internal constant ACT_SUPPLY_SMALL = 1;
    uint256 internal constant ACT_SUPPLY_COLLATERAL = 2;
    uint256 internal constant ACT_BORROW = 3;
    uint256 internal constant ACT_REPAY = 4;
    uint256 internal constant ACT_WITHDRAW = 5;
    uint256 internal constant ACT_WITHDRAW_SMALL = 6;
    uint256 internal constant ACT_TOGGLE_FEE = 7;
    uint256 internal constant ACT_WARP_ACCRUE = 8;
    uint256 internal constant ACT_SET_RT = 9;
    uint256 internal constant ACT_COUNT = 10;

    uint256[ACT_COUNT] public ghostOk;
    uint256[ACT_COUNT] public ghostFail;
    /// @dev Failure classification: counted by the first 4 bytes (selector) of revert data.
    mapping(bytes4 => uint256) public ghostFailBySelector;
    uint256 public ghostFailNoData; // Revert with no data
    uint256 public ghostFailShortData; // Revert data of length 1..3, no selector
    uint256 public ghostFailPanic; // Panic(uint256) 0x4e487b71
    uint256 public ghostFailErrorString; // Error(string) 0x08c379a0

    // ---- roundTrip parameters (bounds in setRoundTripParams) ----
    uint256 public rtAssets = 1e18;
    uint256 public rtTotalAssets = 1e24;
    uint256 public rtTotalShares = 1e30;

    function setUp() public virtual override {
        super.setUp();
        loanToken.setBalance(SUPPLIER, 1e30);
        loanToken.setBalance(SUPPLIER2, 1e30);
        collateralToken.setBalance(BORROWER, 1e30);
        loanToken.setBalance(BORROWER, 1e30);

        // Approvals for the second supplier; re-approving SUPPLIER/BORROWER is harmless
        // and avoids depending on BaseTest presets.
        vm.prank(SUPPLIER);
        loanToken.approve(address(morpho), type(uint256).max);
        vm.prank(SUPPLIER2);
        loanToken.approve(address(morpho), type(uint256).max);
        vm.prank(BORROWER);
        loanToken.approve(address(morpho), type(uint256).max);
        vm.prank(BORROWER);
        collateralToken.approve(address(morpho), type(uint256).max);

        // BaseTest already set feeRecipient = FEE_RECIPIENT and owner = OWNER;
        // the handler is NOT owner, so setFee must be pranked as OWNER.
        // (Unpranked, setFee/setFeeRecipient revert NOT_OWNER and the fee path stays dead.)
        vm.prank(OWNER);
        try morpho.setFee(marketParams, FEE_ON) {
            ghostFeeArmed = true;
        } catch {}

        // Baselines are snapshotted after all setUp actions; identities start here.
        ghostInitialMorphoLoanBalance = loanToken.balanceOf(address(morpho));
        Market memory m = morpho.market(id);
        ghostInitialSupplyAssets = m.totalSupplyAssets;
        ghostInitialBorrowAssets = m.totalBorrowAssets;
    }

    // ---- Internal bookkeeping ----

    function _book() internal view returns (uint256 supplyAssets, uint256 borrowAssets) {
        Market memory m = morpho.market(id);
        return (m.totalSupplyAssets, m.totalBorrowAssets);
    }

    /// @dev Infers interest and debt reduction after one successful call.
    ///      Mechanical relations: deltaS = I + supplied - withdrawn;
    ///      deltaB = I + borrowed - debtReduced. Subtracting eliminates I.
    ///      Time only advances inside warpAndAccrue, which accrues in the same call,
    ///      so checkpoints never carry stale interest. (supplyCollateral does not
    ///      accrue in production; its delta is 0.) Bad-debt write-off only happens
    ///      in liquidate, which this handler does not exercise, so D stays 0.
    function _recordBook(
        uint256 supplyBefore,
        uint256 borrowBefore,
        uint256 supplied,
        uint256 withdrawn,
        uint256 borrowed
    ) internal {
        (uint256 supplyAfter, uint256 borrowAfter) = _book();
        int256 interest = int256(supplyAfter) - int256(supplyBefore) - int256(supplied) + int256(withdrawn);
        int256 debtReduced = interest + int256(borrowed) - (int256(borrowAfter) - int256(borrowBefore));
        if (interest < 0 || debtReduced < 0) {
            ghostBookAnomaly++;
            return;
        }
        ghostInterest += uint256(interest);
        ghostDebtReduced += uint256(debtReduced);
    }

    function _recordOk(uint256 action) internal {
        ghostOk[action]++;
    }

    function _recordFail(uint256 action, bytes memory err) internal {
        ghostFail[action]++;
        if (err.length == 0) {
            ghostFailNoData++;
        } else if (err.length < 4) {
            ghostFailShortData++;
        } else {
            bytes4 selector;
            assembly {
                selector := mload(add(err, 32))
            }
            ghostFailBySelector[selector]++;
            if (selector == bytes4(0x4e487b71)) ghostFailPanic++;
            if (selector == bytes4(0x08c379a0)) ghostFailErrorString++;
        }
    }

    // ---- Handler actions ----

    /// @dev Bound rationale: a real market with 1e24 assets at the virtual share rate
    ///      of 1e6 shares/asset corresponds to 1e30 real shares; a 1e24 cap on
    ///      totalShares would leave that whole range untested. totalShares now goes
    ///      to 1e36 (1e6 headroom above the real magnitude), assets/totalAssets to 1e30.
    ///      Multiplication ceiling: x*(Q+1e6) in toSharesDown peaks near
    ///      1e30*1e36 = 1e66, s*(A+1) in toAssetsDown is the same magnitude, both far
    ///      below 2^256 (~1.15e77), so no overflow.
    function setRoundTripParams(uint256 assets, uint256 totalAssets, uint256 totalShares) public {
        rtAssets = bound(assets, 1, 1e30);
        rtTotalAssets = bound(totalAssets, 0, 1e30);
        rtTotalShares = bound(totalShares, 0, 1e36);
        _recordOk(ACT_SET_RT);
    }

    function supply(uint256 actorSeed, uint256 assets) public {
        assets = bound(assets, 100, 1e24);
        address actor = actorSeed % 2 == 0 ? SUPPLIER : SUPPLIER2;
        (uint256 s0, uint256 b0) = _book();
        vm.prank(actor);
        try morpho.supply(marketParams, assets, 0, actor, "") returns (uint256 assetsSupplied, uint256) {
            ghostSupplied += assetsSupplied;
            _recordBook(s0, b0, assetsSupplied, 0, 0);
            _recordOk(ACT_SUPPLY);
        } catch (bytes memory err) {
            _recordFail(ACT_SUPPLY, err);
        }
    }

    /// @dev Small supplies of 1..100: a uniform bound(100, 1e24) never reaches the
    ///      small range, but forming non-integer exchange rates (e.g. supply 101,
    ///      withdraw 100, 1 remains) needs this high-density small path.
    function supplySmall(uint256 actorSeed, uint256 assets) public {
        assets = bound(assets, 1, 100);
        address actor = actorSeed % 2 == 0 ? SUPPLIER : SUPPLIER2;
        (uint256 s0, uint256 b0) = _book();
        vm.prank(actor);
        try morpho.supply(marketParams, assets, 0, actor, "") returns (uint256 assetsSupplied, uint256) {
            ghostSupplied += assetsSupplied;
            _recordBook(s0, b0, assetsSupplied, 0, 0);
            _recordOk(ACT_SUPPLY_SMALL);
        } catch (bytes memory err) {
            _recordFail(ACT_SUPPLY_SMALL, err);
        }
    }

    function supplyCollateral(uint256 assets) public {
        assets = bound(assets, 100, 1e24);
        (uint256 s0, uint256 b0) = _book();
        vm.prank(BORROWER);
        try morpho.supplyCollateral(marketParams, assets, BORROWER, "") {
            _recordBook(s0, b0, 0, 0, 0);
            _recordOk(ACT_SUPPLY_COLLATERAL);
        } catch (bytes memory err) {
            _recordFail(ACT_SUPPLY_COLLATERAL, err);
        }
    }

    function borrow(uint256 assets) public {
        assets = bound(assets, 1, 1e24);
        (uint256 s0, uint256 b0) = _book();
        vm.prank(BORROWER);
        try morpho.borrow(marketParams, assets, 0, BORROWER, BORROWER) returns (uint256 assetsBorrowed, uint256) {
            ghostBorrowed += assetsBorrowed;
            _recordBook(s0, b0, 0, 0, assetsBorrowed);
            _recordOk(ACT_BORROW);
        } catch (bytes memory err) {
            _recordFail(ACT_BORROW, err);
        }
    }

    function repay(uint256 assets) public {
        assets = bound(assets, 1, 1e24);
        (uint256 s0, uint256 b0) = _book();
        vm.prank(BORROWER);
        try morpho.repay(marketParams, assets, 0, BORROWER, "") returns (uint256 assetsRepaid, uint256) {
            // R records assets actually pulled; debt reduced is inferred separately
            // from book deltas in _recordBook. Under zeroFloorSub truncation
            // assetsRepaid > debtReduced; the two must never be conflated.
            ghostRepaid += assetsRepaid;
            _recordBook(s0, b0, 0, 0, 0);
            _recordOk(ACT_REPAY);
        } catch (bytes memory err) {
            _recordFail(ACT_REPAY, err);
        }
    }

    function withdraw(uint256 actorSeed, uint256 assets) public {
        assets = bound(assets, 100, 1e24);
        address actor = actorSeed % 2 == 0 ? SUPPLIER : SUPPLIER2;
        (uint256 s0, uint256 b0) = _book();
        vm.prank(actor);
        try morpho.withdraw(marketParams, assets, 0, actor, actor) returns (uint256 assetsWithdrawn, uint256) {
            ghostWithdrawn += assetsWithdrawn;
            _recordBook(s0, b0, 0, assetsWithdrawn, 0);
            _recordOk(ACT_WITHDRAW);
        } catch (bytes memory err) {
            _recordFail(ACT_WITHDRAW, err);
        }
    }

    /// @dev Small withdrawals of 1..100: paired with supplySmall to create
    ///      share/asset exchange-rate residuals.
    function withdrawSmall(uint256 actorSeed, uint256 assets) public {
        assets = bound(assets, 1, 100);
        address actor = actorSeed % 2 == 0 ? SUPPLIER : SUPPLIER2;
        (uint256 s0, uint256 b0) = _book();
        vm.prank(actor);
        try morpho.withdraw(marketParams, assets, 0, actor, actor) returns (uint256 assetsWithdrawn, uint256) {
            ghostWithdrawn += assetsWithdrawn;
            _recordBook(s0, b0, 0, assetsWithdrawn, 0);
            _recordOk(ACT_WITHDRAW_SMALL);
        } catch (bytes memory err) {
            _recordFail(ACT_WITHDRAW_SMALL, err);
        }
    }

    /// @dev Fee toggle between 0 and 10%. setFee accrues interest first, minting
    ///      feeRecipient shares under the old fee; book deltas record it as usual.
    function toggleFee(uint256) public {
        // Production setFee reverts ALREADY_SET when newFee == current fee, so a
        // random 0/FEE_ON choice fails ~half the time and would break the
        // zero-failure assertion in afterInvariant. Flip deterministically.
        uint256 newFee = morpho.market(id).fee == 0 ? FEE_ON : 0;
        (uint256 s0, uint256 b0) = _book();
        vm.prank(OWNER);
        try morpho.setFee(marketParams, newFee) {
            _recordBook(s0, b0, 0, 0, 0);
            _recordOk(ACT_TOGGLE_FEE);
        } catch (bytes memory err) {
            _recordFail(ACT_TOGGLE_FEE, err);
        }
    }

    /// @dev Advances time and accrues: without this action interest stays 0, fee
    ///      shares are never minted, and the fee path is dead. Warp and accrue happen
    ///      in the same call, so at invariant checkpoints the book is always accrued
    ///      to the current timestamp.
    function warpAndAccrue(uint256 dt) public {
        dt = bound(dt, 0, 30 days);
        (uint256 s0, uint256 b0) = _book();
        vm.warp(block.timestamp + dt);
        try morpho.accrueInterest(marketParams) {
            _recordBook(s0, b0, 0, 0, 0);
            _recordOk(ACT_WARP_ACCRUE);
        } catch (bytes memory err) {
            _recordFail(ACT_WARP_ACCRUE, err);
        }
    }
}

contract MorphoInvariantTest is MorphoInvariantHandler {
    function setUp() public override {
        super.setUp();
        targetContract(address(this));
        bytes4[] memory sel = new bytes4[](10);
        sel[0] = this.supply.selector;
        sel[1] = this.supplySmall.selector;
        sel[2] = this.supplyCollateral.selector;
        sel[3] = this.borrow.selector;
        sel[4] = this.repay.selector;
        sel[5] = this.withdraw.selector;
        sel[6] = this.withdrawSmall.selector;
        sel[7] = this.toggleFee.selector;
        sel[8] = this.warpAndAccrue.selector;
        sel[9] = this.setRoundTripParams.selector;
        targetSelector(FuzzSelector(address(this), sel));
    }

    /// Invariant 1: borrows never exceed supply; the pool cannot go underwater.
    /// forge-config: default.invariant.runs = 128
    /// forge-config: default.invariant.depth = 256
    function invariant_borrowLeSupply() public view {
        Market memory m = morpho.market(id);
        assertLe(m.totalBorrowAssets, m.totalSupplyAssets);
    }

    /// Invariant 2: share round-trip loses only to rounding; it never creates assets.
    /// forge-config: default.invariant.runs = 128
    /// forge-config: default.invariant.depth = 256
    function invariant_roundTripLossOnly() public view {
        uint256 s = SharesMathLib.toSharesDown(rtAssets, rtTotalAssets, rtTotalShares);
        uint256 back = SharesMathLib.toAssetsDown(s, rtTotalAssets, rtTotalShares);
        assertLe(back, rtAssets);
    }

    /// Invariant 3: deduplicated holder sum equals total market shares.
    /// Holder set = {SUPPLIER, SUPPLIER2, BORROWER, FEE_RECIPIENT, current feeRecipient}.
    /// The last entry is read dynamically, so the actual recipient is included even
    /// if setFeeRecipient never succeeded.
    /// forge-config: default.invariant.runs = 128
    /// forge-config: default.invariant.depth = 256
    function invariant_sharesConserved() public view {
        Market memory m = morpho.market(id);
        address[] memory holders = new address[](5);
        holders[0] = SUPPLIER;
        holders[1] = SUPPLIER2;
        holders[2] = BORROWER;
        holders[3] = FEE_RECIPIENT;
        holders[4] = morpho.feeRecipient();

        uint256 supplySum;
        uint256 borrowSum;
        for (uint256 i = 0; i < holders.length; i++) {
            bool duplicate = false;
            for (uint256 j = 0; j < i; j++) {
                if (holders[j] == holders[i]) duplicate = true;
            }
            if (duplicate) continue;
            supplySum += morpho.position(id, holders[i]).supplyShares;
            borrowSum += morpho.position(id, holders[i]).borrowShares;
        }
        assertEq(supplySum, m.totalSupplyShares);
        assertEq(borrowSum, m.totalBorrowShares);
    }

    /// Invariant 4: cash identity C + W + L = C0 + P + R.
    /// C is the protocol's actual loan-token balance. Assumes a single market,
    /// a distinct collateral token, and no transfers outside the handler.
    /// forge-config: default.invariant.runs = 128
    /// forge-config: default.invariant.depth = 256
    function invariant_cashIdentity() public view {
        uint256 c = loanToken.balanceOf(address(morpho));
        assertEq(c + ghostWithdrawn + ghostBorrowed, ghostInitialMorphoLoanBalance + ghostSupplied + ghostRepaid);
    }

    /// Invariant 5: supply book identity S + W + D = S0 + P + I.
    /// D is identically 0 here because this handler has no liquidate path and
    /// bad-debt write-off is unreachable; adding a liquidate action requires
    /// ghostBadDebt accounting in the same change, or this identity truly breaks.
    /// forge-config: default.invariant.runs = 128
    /// forge-config: default.invariant.depth = 256
    function invariant_supplyBookIdentity() public view {
        Market memory m = morpho.market(id);
        assertEq(
            uint256(m.totalSupplyAssets) + ghostWithdrawn + ghostBadDebt,
            ghostInitialSupplyAssets + ghostSupplied + ghostInterest
        );
        assertEq(ghostBookAnomaly, 0);
    }

    /// Invariant 6: borrow book identity B + debtReduced + D = B0 + L + I.
    /// Uses debt reduced, not repaid assets R: under zeroFloorSub truncation
    /// R > debtReduced, and the difference stays in the cash identity.
    /// forge-config: default.invariant.runs = 128
    /// forge-config: default.invariant.depth = 256
    function invariant_borrowBookIdentity() public view {
        Market memory m = morpho.market(id);
        assertEq(
            uint256(m.totalBorrowAssets) + ghostDebtReduced + ghostBadDebt,
            ghostInitialBorrowAssets + ghostBorrowed + ghostInterest
        );
    }

    /// @dev Success floors, asserted only for deterministic actions:
    ///      - supply/supplySmall/supplyCollateral: balances of 1e30 against a
    ///        per-call cap of 1e24 (cumulative cap within depth 256 is 2.56e26),
    ///        max approvals, amounts inside uint128; no revert reason in normal
    ///        states. The 90% floor leaves room for pathological exchange rates;
    ///        dropping below it means coverage has degraded into failed-call padding.
    ///      - warpAndAccrue: accrual has no state precondition; 90% floor.
    ///      - toggleFee: 100% required only when setUp armed the fee; when not
    ///        armed, no floor is asserted and ghostFeeArmed exposes the gap.
    ///      - borrow/repay/withdraw success depends on position/liquidity/health
    ///        state; a hard floor would be flaky, so these are only counted and
    ///        classified (ghostOk/ghostFail/ghostFailBySelector), with no floor.
    function afterInvariant() public view {
        _assertSuccessFloor(ACT_SUPPLY, 10, 90);
        _assertSuccessFloor(ACT_SUPPLY_SMALL, 10, 90);
        _assertSuccessFloor(ACT_SUPPLY_COLLATERAL, 10, 90);
        _assertSuccessFloor(ACT_WARP_ACCRUE, 5, 90);
        if (ghostFeeArmed && ghostOk[ACT_TOGGLE_FEE] + ghostFail[ACT_TOGGLE_FEE] > 0) {
            assertEq(ghostFail[ACT_TOGGLE_FEE], 0);
        }
    }

    function _assertSuccessFloor(uint256 action, uint256 minAttempts, uint256 minPercent) internal view {
        uint256 attempts = ghostOk[action] + ghostFail[action];
        if (attempts >= minAttempts) {
            assertGe(ghostOk[action] * 100, attempts * minPercent);
        }
    }

    // ---- roundTrip directed boundary cases and fuzz entry point ----

    function _roundTrip(uint256 x, uint256 totalAssets, uint256 totalShares) internal pure returns (uint256) {
        uint256 s = SharesMathLib.toSharesDown(x, totalAssets, totalShares);
        return SharesMathLib.toAssetsDown(s, totalAssets, totalShares);
    }

    function test_roundTrip_boundaries() public pure {
        // Extreme: (x,A,Q)=(1,1e6,0) shares round down to 0, round-trip returns 0;
        // a 100% loss still creates nothing.
        assertEq(_roundTrip(1, 1e6, 0), 0);
        // Empty pool: virtual share rate 1e6, lossless round-trip.
        assertEq(_roundTrip(1, 0, 0), 1);
        assertEq(_roundTrip(1e18, 0, 0), 1e18);
        // A=0, Q>0: astronomical share count, round-trip still exact.
        assertEq(_roundTrip(1e18, 0, 1e24), 1e18);
        // Non-integer exchange rate: (Q+1e6)/(A+1) not an integer; several x
        // magnitudes lose or break even, never gain.
        uint256[6] memory xs = [uint256(1), 2, 3, 10, 100, 1e18];
        for (uint256 i = 0; i < xs.length; i++) {
            assertLe(_roundTrip(xs[i], 3, 7), xs[i]);
            assertLe(_roundTrip(xs[i], 1e18 + 1, 3e24 + 7), xs[i]);
        }
        // Real share range: A=1e24 assets, Q=1e30 shares; loss is rounding-scale only.
        uint256 backReal = _roundTrip(1e24, 1e24, 1e30);
        assertLe(backReal, 1e24);
        assertGt(backReal, 1e24 - 1e6);
        // Parameter-domain ceiling: A=1e30, Q=1e36, x=1e30; multiplication ~1e66,
        // no overflow, lose-or-even only.
        assertLe(_roundTrip(1e30, 1e30, 1e36), 1e30);
        // Very high share price: x=1 cannot buy 1 share, round-trip returns 0.
        assertEq(_roundTrip(1, 1e30, 1e24), 0);
    }

    function testFuzz_roundTrip(uint256 x, uint256 totalAssets, uint256 totalShares) public pure {
        x = bound(x, 1, 1e30);
        totalAssets = bound(totalAssets, 0, 1e30);
        totalShares = bound(totalShares, 0, 1e36);
        assertLe(_roundTrip(x, totalAssets, totalShares), x);
    }
}
