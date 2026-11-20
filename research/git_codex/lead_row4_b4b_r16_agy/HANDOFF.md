# LEAD-R16-AGY-B4B Handoff (`lead_row4_b4b_r16_agy`, prefix `B4A`)

## 1. Verdict on Frozen `geometricDualNegligibleTarget` (T1)
Detailed analysis in `LANE_STATUS.md`.

**Verdict: FALSE AS WRITTEN (missing boundary-avoidance field on `MovedCores.core`).**
- `MovedCores` (`R4DStatements.lean` l. 98–116) omits off-boundary avoidance for `M.core` (compare `RelativeCoreMove.off_boundary` in `R34Row4.lean` l. 100).
- `coreAmbient E` charts `Complement Q` inside `Handle Q` (`RootHandle Q`), not `interior (Stage Q 2)`. Under `LowNonterminal Q 2`, `physicalBoundary Q 2 \ lowerSpine Q 1` meets `interior (Handle Q)` along depth-3 attaching solid tori (`node_trace Q 2 w`), so `M.core a` can touch `physicalBoundary Q 2` with a smooth embedded dome (`z = 0, w = exp(-1/(1 - ‖u‖²))` for `‖u‖ < 1`, resting on `{w = 0}` for `1 ≤ ‖u‖ ≤ 2`) without disturbing `M.dual` or other cores.
- A meridian loop around the dome is nullhomotopic in `Complement Q` (inside the contractible half-box) yet nontrivial in `π₁(M.spineᶜ)` (detected by an explicit global winding map to `loopCircle` of index `1 ≠ 0`), refuting injectivity and `M.Negligible`.
- Because `Row3Geometry Q` and `MovedCores E` inhabitancy are open leaves (`torusTransverseOnceTarget`, `lemma31MovesTarget`), unconditional `¬ geometricDualNegligibleTarget` cannot be compiled without solving those open leaves. Instead, `B4AObstruction.not_negligible_of_boundaryDome` compiles the exact geometric obstruction (`BoundaryDomeData M → ¬ M.Negligible`) with no extra hypotheses.

## 2. Smallest Repair & Consumer Step (T2)
Frozen in `source/B4AStatements.lean` (`B4AStatements-001.json`, `exit=0`):
- `MovedCoresOffBoundary M : Prop := ∀ a z, (M.core a z).val ∉ physicalBoundary Q 2`
- `geometricDualNegligibleTargetR2 : Prop := ∀ Q, LowNonterminal Q 2 → ∀ (E : Row3Geometry Q) (M : MovedCores E), MovedCoresOffBoundary M → M.Negligible`
- `lemma31MovesTargetR2 : Prop` strengthens `Nonempty (MovedCores E)` in `lemma31MovesTarget` to `∃ M : MovedCores E, MovedCoresOffBoundary M`.
- **Consumer step re-proved unconditionally:** `B4AProof.lemma31_of_partsR2 : lemma31MovesTargetR2 → geometricDualNegligibleTargetR2 → lemma31Target` recovers the **exact frozen** `lemma31Target` (`R4DStatements.lean` l. 146) unchanged.

## 3. Compiled Proofs & Remaining Open Leaves (T2 / T3)
Every topological step of `geometricDualNegligibleTargetR2` is formally proved and officially built:
- **Path-connectedness of `Complement Q`** (unconditional): `B4AConn.complement_pathConnected : LowNonterminal Q 2 → PathConnectedSpace (Complement Q)`.
- **Closedness of moved core union** (unconditional): `B4AProof.isClosed_movedUnion : IsClosed (movedUnion M)`.
- **Geometric-dual meridian nullity & clopen propagation** (`B4AMeridian`): `nullhomotopic_of_circle_null`, `dual_kills_base` (via `R34CylinderSphere.cylinderSphereHomeomorph` + `GeometricDualMeridian.normalMeridian_free_nullhomotopic`), `nullNbhd_of_chart_point`, `simplePoint_nullNbhd` (clopen propagation on `Plane \ doublePoints M a`).
- **Path-connectedness of `M.spineᶜ`, π₁ surjectivity, and π₁ injectivity** (`B4AProof`, via `PathPushoff.path_pushoff_of_flat` and `GridPushoff.gridPushoffTarget_holds`): `movedUnion_goodBasis`, `movedCores_negligible_of_charts`, and the compiled reduction `geometricDualNegligibleTargetR2_of_localCharts : SimplePointChartsTarget → DualPointChartsTarget → DoublePointChartsTarget → geometricDualNegligibleTargetR2`.
- **Compiled obstruction** (`B4AObstruction`): `not_negligible_of_boundaryDome : BoundaryDomeData M → ¬ M.Negligible`.

**Remaining open leaves (all 3 frozen as `Prop` defs in `B4AMeridian.lean`):**
1. `SimplePointChartsTarget`: local IFT open product-ball chart (`Z₁ = ∅, Z₂ = {0}`) around every simple point of `M.core a` using `MovedCoresOffBoundary M`.
2. `DualPointChartsTarget`: local IFT transverse chart around `((M.geometric a).first, (M.geometric a).second)` aligning `{0} × closedBall 0 r_d` with `M.dual a`.
3. `DoublePointChartsTarget`: local IFT normal-crossing chart (`Z₁ = {0}, Z₂ = {0}`) around every self-intersection of `M.core a`.

**Unbuilt drafts preserved in `dev/drafts/` (not imported by audited modules):**
Complete drafts of all four local-chart modules (`B4AStageInterior.lean`, `B4ALocalBase.lean`, `B4ASimpleDualChart.lean`, `B4ADoubleChart.lean`) are preserved in `dev/drafts/`. The only blocker in the box was a Lean 4 elaboration/kernel slowdown in `B4AStageInterior.not_mem_levelSet_succ` (240 s watchdog kill when unifying `blockBoundary`/`nodeBlock` across `CorrectedStageR3` without `set_option backward.isDefEq.respectTransparency false`). Setting `respectTransparency false` or proving `not_mem_levelSet_three_of_not_mem_physicalBoundary` directly via `R34Transfer.compare_block` + `InfiniteCorrectedBlockCover` is the expected fast path to close all three local-chart leaves.

## 4. Official Build Receipts & Throwing Audit (T3)
All 6 modules in `source/` are ≤ 300 lines, built via `environment/build.py` on attempt `-001` with `exit_code=0`:

| Module | Lines | Receipt | Exit | Peak RSS (KB) | `.olean` SHA256 prefix |
|---|---:|---|---:|---:|---|
| `B4AStatements` | 69 | `build/B4AStatements-001.json` | 0 | 4099424 | `c7bbd52cbb72` |
| `B4AObstruction` | 300 | `build/B4AObstruction-001.json` | 0 | 4207680 | `2109b446bc80` |
| `B4AConn` | 215 | `build/B4AConn-001.json` | 0 | 4159984 | `de72747d0f4d` |
| `B4AMeridian` | 298 | `build/B4AMeridian-001.json` | 0 | 4196048 | `9e9904bd41c3` |
| `B4AProof` | 274 | `build/B4AProof-001.json` | 0 | 4185696 | `ce21d75690e7` |
| `B4AAudit` | 114 | `build/B4AAudit-001.json` | 0 | 4369888 | `e87470dab03a` |

`B4AAudit` output: `ALL_OWNED_SAFE_PASS OWNED 138 CLOSURE 83853 AXIOMS [Quot.sound, propext, Classical.choice]` and `B4A_AUDIT_PASS`. Every root theorem closure uses only `propext`, `Classical.choice`, `Quot.sound` (zero `sorry`, `admit`, `unsafe`, `partial`, `implemented_by`, or extra axioms).

## 5. Lead Decision Needed
Adopt `MovedCoresOffBoundary` (`∀ a z, (M.core a z).val ∉ physicalBoundary Q 2`) into the B4a/B4b interface (`lemma31MovesTargetR2` and `geometricDualNegligibleTargetR2`, keeping `lemma31Target` and `row4_of_leaves` unchanged via `lemma31_of_partsR2`), and dispatch a short follow-up to build the 3 local IFT chart leaves in `dev/drafts/` (`SimplePointChartsTarget`, `DualPointChartsTarget`, `DoublePointChartsTarget`).
