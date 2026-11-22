# LEAD-R17-A9 c2 — T0 Support Audit (`SUPPORT.md`)

## (a) Monotonicity

Implemented and built in `source/A9ZSupportMono.lean`:
- `Poincare4D.A9Y.Row3GeometryR32.mono : Row3GeometryR32 Q S B → (∀ a, B a ⊆ B' a) → (∀ a, IsClosed (B' a)) → Row3GeometryR32 Q S B'`
- `mono_core`, `mono_core_track`, `mono_torus` hold definitionally (`rfl`).
- Verified directly against `cont4/source/A9XStatementsR32.lean` lines 20–52: the ONLY two fields of `Row3GeometryR32 Q S B` that mention `B` are `bend_closed : ∀ a, IsClosed (B a)` and `core_track_fixed : ∀ a (t : unitInterval) z, z ∉ B a → core_track a (t, z) = actualExtendedCore Q a z`.

## (b) Every downstream reference to `B`, `core_track_fixed`, or `core_track_stationary`

**Plain answer: NOTHING downstream in R3.2, R3, or R3.1 constrains `B`.**

Exhaustive audit of both requested locations:

1. **`cont4/source/A9XStatementsR32.lean` (R3.2)**:
   - `Row3GeometryR32.core_track_stationary` (lines 59–62): helper lemma `B a = ∅ → core_track a (t, z) = actualExtendedCore Q a z`. Used ONLY in the obstruction proof `cont4/source/A9XPositiveStationary4.lean:68` (`IsEmpty` for `B = fun _ => ∅`).
   - Every downstream R3.2 structure/target (`Row3WhitneyDualR32`, `CapInteriorSmoothingTargetR32`, `ParallelCapWhitneyPairingTargetR32`, `Row3AlgebraicDualOutputR32`, `Row3WhitneyDualR32.toOutput`, `torusCompressionBridgeTargetR32`, `a9TargetR32`, `a9TargetR32_of_parts`, `torusCompressionBridgeTargetR32_of_parts`) quantifies over `{B : BendNeighborhoodR32 Q}` as an **unconstrained implicit parameter** only to type `E : Row3GeometryR32 Q S B`. None of them read `B`, `bend_closed`, `core_track_fixed`, or `core_track_stationary`.
   - In cont4–cont6 and parent run 1 (`lead_r17_a9`), every use of `core_track_fixed` / `bend_closed` is an **obstruction proof** showing that a too-small `B` forces `Row3GeometryR32` to be empty (`A9XPositiveStationary4`, `A9XNegativeJoinObstruction4`, `A9XStandardCoreObstruction6`, `A9YNegativeObstructionR2`).

2. **`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3` (R3 and R3.1)**:
   - Contains **ZERO** references to `Row3GeometryR32`, `BendNeighborhoodR32`, `core_track_fixed`, or `core_track_stationary` (it uses the older R3 record `Row3Geometry := A9A.Row3GeometryInward`, which had `core_image : Subtype.val '' range (core a) = extendedCoreSet Q a`).
   - Note on the R3→R3.2 bridge for future B4/B5 porting: in R3, `E.core_image` was used in three places:
     - `R3CB4Initial.lean:98` (`B4Configuration.original`) — only for `core_off_boundary` and `core_disjoint`, both already explicit fields of `Row3GeometryR32`.
     - `R3CB4InitialCrossings.lean:140` (`originalCore_not_injective`) — to keep the child kink disks inside `range (core a)` (already satisfied whenever `B a` avoids the strict child disk `‖z‖ < r/2`, and `crossings` is already an explicit field of `Row3GeometryR32`).
     - `R3CB5LowerGerm.lean:125,133,177` (`spine_agrees_near_lowerSpine`, `spine_subset_original_union_footprint`, `spine_physicalBoundary_read`) — uses `E.core_image` so that `M.spine` agrees with `lowerSpine ... 2` near `lowerSpine ... 1`. Note that even the old `joinSupport` already ran out to `‖z‖ → ∞` (non-compact, meeting `lowerSpine ... 1` in closure), so B5's port to R3.2 will rely on `core_proper` + `core_off_boundary` + `core_track_proper` (or a compact support if `B` is made compact), NOT on the size of a non-compact `B`. Keeping `joinSupportR2 a ⊆ {z | r/2 ≤ ‖z‖}` still keeps the entire child disk (`‖z‖ < r/2`, including both child kink centres) completely fixed!
