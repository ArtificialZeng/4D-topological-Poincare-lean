# Review of I5 Planar Carrier (`regularSublevelDiskCarrierLeaf`, `innermostContourLeaf`, `PLANAR.md`)

**Scope reviewed (read-only):**
- [I5XSublevelCarrier.lean](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XSublevelCarrier.lean)
- [I5XContourLeaf.lean](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XContourLeaf.lean)
- [I5XContourReduction.lean](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XContourReduction.lean)
- [I5XCarrierRecognition.lean](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XCarrierRecognition.lean)
- [I5XSublevelClosedCell.lean](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XSublevelClosedCell.lean)
- [I5XPlanarSmoothing.lean](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XPlanarSmoothing.lean)
- [PLANAR.md](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/PLANAR.md)

## Verdict: **ACCEPT** (with one strategic route note for the lead)

Both `I5X.regularSublevelDiskCarrierLeaf` and `I5X.innermostContourLeaf` are **true as stated**, **non-vacuous on actual objects**, and **exact for their consumers**. No edits to the Lean statements are required.

---

## 1. Truth for all allowed inputs

1. **Compiled implication from smooth planar Schoenflies:**
   `regularSublevelDiskCarrierLeaf_of_smoothPlaneSchoenflies` ([I5XSublevelCarrier.lean:93-130](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XSublevelCarrier.lean#L93-L130)) already proves `smoothPlaneSchoenfliesLeaf → regularSublevelDiskCarrierLeaf` unconditionally in Lean (standard 3 axioms, verified by `I5XAudit3-001`). Moreover, `innermostContourLeaf_iff_regularSublevelDiskCarrier` ([I5XCarrierRecognition.lean:142-145](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XCarrierRecognition.lean#L142-L145)) proves logical equivalence `innermostContourLeaf ↔ regularSublevelDiskCarrierLeaf`. Because smooth planar Schoenflies is true, **no counterexample exists** to either leaf.
2. **Non-proper `f`:**
   Safe and intentional. `scalar_contour_as_regular_sublevel` ([I5XRegularSublevel.lean:28-140](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XRegularSublevel.lean#L28-L140)) explicitly constructs a non-proper `f` (constant `1` outside `W`). In fact, `IsCompact {x | f x ≤ 1/2}` is completely unused in both `regularSublevelDiskCarrierLeaf_of_smoothPlaneSchoenflies` (line 95: `_`) and `regularSublevelDiskCarrierLeaf_of_innermostContour` ([I5XCarrierRecognition.lean:76](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XCarrierRecognition.lean#L76): `_`); it is retained solely to feed `exists_regular_upper_band` for the alternate `regularSublevelClosedCellLeaf` reduction ([I5XSublevelClosedCell.lean:43](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XSublevelClosedCell.lean#L43)).
3. **Zero level with several components:**
   - In `regularSublevelDiskCarrierLeaf` ([I5XSublevelCarrier.lean:25](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XSublevelCarrier.lean#L25)), `{x | f x = 0} = F '' sphere 0 1` with `F : Disk 2 ≃ₜ Disk 2` forces `{f = 0}` to be a single connected Jordan curve (multiple components are excluded by hypothesis).
   - In `innermostContourLeaf` ([I5XContourLeaf.lean:20-27](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XContourLeaf.lean#L20-L27)), `contourLevel g = ball 0 1 ∩ g ⁻¹' {0}` may have finitely many nested or side-by-side circle components (`IsCompact` rules out arcs hitting `sphere 0 1`, `Nonempty` excludes the empty level, regularity rules out plateaus). `scalar_contour_as_regular_sublevel` isolates an innermost component and eliminates all others before calling `regularSublevelDiskCarrierLeaf`.
4. **Orientation-reversing `F : Disk 2 ≃ₜ Disk 2`:**
   Harmless. Neither `regularSublevelDiskCarrierLeaf` nor its consumer requires `e` to agree with `F`'s orientation or isotopy class; `image_ball_eq_inside_image_sphere` identifies `F '' ball 0 1 = Schoenflies.inside (F '' sphere 0 1)` regardless of orientation, and `e '' sphere 0 1 ⊆ {f = 0}` plus `e '' ball 0 1 ⊆ {f < 0}` with full rank and injectivity on `closedBall 0 1` is invariant under orientation reversal.
5. **Weakness of `⊆` vs `=`:**
   Asking only `e '' sphere 0 1 ⊆ {f = 0}` and `e '' ball 0 1 ⊆ {f < 0}` (rather than `=`) is sound for the consumer: `innermostContourLeaf_of_regularSublevelDiskCarrier` ([I5XSublevelCarrier.lean:62-89](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XSublevelCarrier.lean#L62-L89)) uses only `⊆` (along with `extendSmoothNearClosedDisk`, `planar_open_enlargement`, `planar_exterior_zero_free`, and `radial_signs_of_regular_circle` in [I5XContourReduction.lean](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XContourReduction.lean)). (Note also that injectivity + continuity forces `e '' sphere 0 1 = {f = 0}` automatically.)

---

## 2. Non-vacuity on actual objects & consumer match

- **Actual producers compiled:**
  - `paired_contour_input` ([I5XContourLeaf.lean:43-57](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XContourLeaf.lean#L43-L57)) produces the literal input of `innermostContourLeaf` from any actual `I5C.TransverseInteriorDisk X N B` with nonempty `interiorMeet X D`.
  - `scalar_contour_as_regular_sublevel` ([I5XRegularSublevel.lean:28](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XRegularSublevel.lean#L28)) produces the literal input of `regularSublevelDiskCarrierLeaf` from that scalar.
  - `planar_contour_round_example` ([I5XContourExample.lean:13](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XContourExample.lean#L13)) gives an explicit round witness.
- **Consumer match:** Exact. `i5GeometryW_of_disk_approximation_and_regularSublevelDiskCarrier` ([I5XSublevelCarrier.lean:134-138](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XSublevelCarrier.lean#L134-L138)) delivers the exact frozen `i5GeometryW R` from `I5C.TransverseDiskApproximationLeaf U` and `regularSublevelDiskCarrierLeaf`.

---

## 3. Is the reduction from smooth planar Schoenflies the right, minimal one?

- **Mathematically minimal:** Yes. `regularSublevelDiskCarrierLeaf` strips out global ambient diffeomorphism, exterior smoothness, smooth inverse, prescribed boundary parametrization, and coorientation, and is literally equivalent (`↔`) to `innermostContourLeaf`.
- **Practically redundant for closing H1 in this repo:** As [PLANAR.md:32-49](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/PLANAR.md#L32-L49) itself notes, the repository already has `PlanarJordan.smooth_schoenflies` proved in source (70 missing `.olean` modules in the canonical I5 environment, vs. 273 for `SublevelSmoothDisk` which imports `smooth_schoenflies` anyway), and [I5XPlanarSmoothing.lean:140-143](file:///Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XPlanarSmoothing.lean#L140-L143) already compiles `i5GeometryW_of_disk_approximation_and_smoothPlaneSchoenflies` directly. Unless the lead prefers a fresh proof of `regularSublevelDiskCarrierLeaf` (e.g., Riemann mapping + boundary regularity), staging the 70-module `SmoothSchoenflies` closure directly into `I5XPlanarSmoothing` is the shorter path to closure.
