# CL-ACTUAL-THREE-STAGE-MERIDIAN: unfilled three-stage low spine, meridian, and its filling disk (author report)

Author: Claude proof engineer (LEAD-011 Casson lane), on branch `agent/claude`, in the exclusive scope
`research/git_claude/actual_three_stage_meridian/`. Dispatch `c7a224fbc`, supplement `cfc22b56a`.

**Status**
- CP1 is proved (Final).
- **CP1b is proved (Final):** the low spine is homeomorphic to the standard two-stage core/mapping-cylinder
  spine, by the original map on every piece (`cp1b`, `spineHomeomorph`). See the CP1b section.
- **The CP2 disk target `lemma41_meridian_filling_target` is proved (Final, `lemma41_meridian_filling`
  in `MeridianDisk.lean`, commit `160623043`).** For every depth-1 vertex `v`, the second-core meridian
  bounds a disk in `T₃ − C₁₋₂`. The proof is the leaf chain L1–L5 below. The gate checks that the proof
  has exactly the frozen target type; all 771 owned declarations are std3. The hypothesis
  `NoTerminalVertices` is not used.
- All eight frozen targets are unchanged (`TARGET_FREEZE.sha256` verifies).
- Nothing has been independently reviewed.
- Nothing outside the scope was changed: no raw or corrected retarget, no capped `Windows.Window`,
  and no edits to stable435 or to other scopes.
- The disk is a continuous map of the closed disk (the target's notion), not an embedding. The later
  consumers of Lemma 4.1 in Freedman's chain are not implemented (see the last section).

Source: Freedman (1982) §4, read in `research/sources/freedman1982.txt` lines 1212–1360 and 1472–1535,
i.e. printed pp. 385–388 and 391–393.
- Notation `C_{a–b}` (p. 385).
- Lemma 4.1 with the final clause "a small linking circle to C₂ is already null homotopic in
  T₃ − C₁₋₂ … since C₂ ∩ (X ∪ Y's) = ∅" (p. 388).
- The proof of 4.2 gives `a₂ = [a₁, γ⁻¹a₁γ]`, with γ zero in `T₂₋₄ − C₂₋₃` (p. 388).
- The use in 4.4 (p. 391).

## Commits

| Commit | Content |
|---|---|
| `fc2b4231c` | CP1 geometry and Target frozen (`ThreeStageMeridianTarget`, sha256 in `TARGET_FREEZE.sha256`) |
| `5c5c460f3` | CP1 proved: `cp1 : cp1Target`, with the gate (65 declarations) |
| `4edab1984` | CP2 Target (verbatim dispatch statement) and first leaf `seamSlideTarget` frozen (`MeridianFillingTarget`) |
| `4e0b93ed5` | First leaf proved (`seamSlide_holds`); combined gate; first report |
| `e3c2f501a` | CP1b Target frozen (`SpineFaithfulTarget`, sha256 appended to `TARGET_FREEZE.sha256`) |
| `79a46b775` | CP1b proved (`cp1b`, `spineHomeomorph`); gate over 152 declarations |
| `c36e60cbb` | Overclaiming wording corrected (CP1 docstrings, this report); rebuilt chain |
| `f8c631a27`, `c9204f5b6` | L2 frozen, then proved (`cylinderDescent_holds`); gate over 165 declarations |
| `98f9efbb9`, `3bf64e776` | L2b frozen, then proved (`tubeMeridian_holds`); gate over 182 declarations |
| `1e8e0df6a` | Report: L2/L2b and the refined L3–L5 route |
| `b48dad377`, `59b3cae00` | L3 frozen, then proved (`torusCommutator_holds`); gate over 280 declarations |
| `6afb6f14f` | Report: L3 and the L4–L5 plan |
| `ce7e4d07d`, `96f149c68` | L4a frozen, then proved (`transport_holds`); gate over 391 declarations |
| `e32ac0d29` | L4b/L4c frozen (`LongitudeNullTarget`) |
| `e1a492a58` | L4c part 1 (intermediate): local nullity at a child kink (`child_lineLoop_null`); gate over 476 declarations |
| `e5290a4cf` | L4b/L4c proved (`longitudeNull_holds`, with L4c part 2 `correctedParallel_null`); gate over 639 declarations |
| `160623043` | **L5: CP2 proved (`lemma41_meridian_filling`)**; gate over 771 declarations |
| this commit | Report: L4a–L5 |

## CP1: the actual geometry (`ThreeStageMeridianTarget.lean`, proofs in `ThreeStageMeridian.lean`)

**Definitions.** All are built on the EXISTING `InfiniteCorrected.BlockUnion T`.
- `threeStagePrefix T = ⋃ d < 3, ⋃ v, range (blockIn T d v)`. These are the unfilled original node
  blocks.
- `coreImage T d v = blockIn T d v '' range (FiniteKinkCore.coreDisk (T.sign d v))`.
- `tubeCore T w z` is the parent's explicit attaching map at normal zero, i.e. the generator core.
- `attachTrack T w (t, z) = FiniteKinkRetraction.homotopyFun _ (t, tubeCore T w z)` is the parent's
  ACTUAL SDR track. `attachCylinder T w` is its image in the quotient.
- `lowSpine T` is the image set of the depth-0 and depth-1 cores together with ALL depth-1 SDR-track
  cylinders. CP1 alone does NOT identify it with Freedman's `C₁₋₂`; CP1b does.
- `ThreeStageLowSpineComplement T = ↥(threeStagePrefix T \ lowSpine T)`.
- `meridianPoint T v` is the normal circle of radius `normalRadius/2` over the outside-chart base
  `2i` of block `(1, v)`. The base is at distance ≥ 2 from every port center (which lie on the real
  axis), and it is chosen independently of any filling.

**Proved (`cp1`).** These are endpoint, avoidance and containment facts ONLY.
- Spec `d5b298f2b` and review `239bb994f` correctly pointed out that they do not make the track
  image a mapping cylinder.
- An earlier version of this report, and the docstrings of `ThreeStageMeridian.lean`, said
  "genuinely attached mapping cylinder". That overclaimed what `cp1` proves. The docstrings are now
  corrected.
- The docstring of the frozen `cp1Target` (`fc2b4231c`) still contains the phrase. The frozen file is
  left unchanged. The phrase is superseded by CP1b, which proves the identification separately.
- **Top.** `attachCylinder T w (0, z) = blockIn T 1 w (coreDisk ⟨z,_⟩)`: the child core boundary,
  via the corrected `Edge.seam`, `markingTwist_center` and `core_outerCircle`.
- **Bottom.** `attachCylinder T w (1, z) ∈ coreImage T 0 (parent)`, via `homotopyFun_one_mem_core`.
- **Off the parent core before the bottom.** For `t < 1`, the track is not a parent core point.
- **Off the parent boundary after the top.** For `t > 0`, the track is not a parent physical-boundary
  point.
- **Contact with the second stage.** The cylinder meets second-stage blocks ONLY along its top: for
  `t > 0` it differs from every `blockIn T 1 w' q`.
- `lowSpine T ⊆ threeStagePrefix T`.
- The whole meridian lies in `threeStagePrefix T \ lowSpine T`. `secondCoreMeridian T v` is the
  resulting loop into the complement.

**Key lemma `track_props`.** The generator core is a physical-boundary point that is not on the outer
torus (`explicitAttach_ne_outerMark`, via `block_mem_cap_iff` and `outer_not_mem_cap`).
- **Outside representative `(b, w)`.** Here `‖w‖ = normalRadius` and the track is `(b, (1−t)w)`.
- **Local representative with realization `(z, w)`.** Here both `‖z‖, ‖w‖ ≥ normalRadius`, and the
  track is the actual straight line `((1−t+tc₁)z, (1−t+tc₂)w)`. The smaller coordinate has
  coefficient `0` (`coefficient_eq_zero`).
- Ports reach a local axis only at normal zero (`port_normal_eq_zero_of_axes`).

## CP1b: the low spine is the standard two-stage spine (`SpineFaithfulTarget.lean`, `SpineFaithful.lean`)

**The model.** `SpineModel T` is defined independently of the evaluation map. It is the adjunction space
of the cylinders `Σ w, I × S¹_w` onto the base `rootCore ⊔ Σ w, coreImage T 1 w` along two ORIGINAL
maps:
- the bottom `(w, 1, z)` goes to the SDR endpoint `p_w z` in the WHOLE root core (the mapping-cylinder
  relation of `p_w`);
- the top `(w, 0, z)` goes to the second-stage core boundary point `blockIn T 1 w (coreDisk z)`.

The relation is the standard attaching relation, NOT the kernel of the output map. `spineEval`
evaluates every piece by its original map.

**Frozen `cp1bTarget`, all proved.**
1. Joint injectivity before the bottom, over ALL depth-1 vertices: equal cylinder points with
   `t, t' < 1` have equal `⟨w, (t, z)⟩ : Σ w, I × S¹_w`. All depth-1 vertices share the single root
   parent (`width 0 = 1`), so there is no distinct-parent case at this depth.
2. Cylinders of distinct vertices are disjoint, bottoms included.
3. A cylinder point is in the root core iff `t = 1`.
4. A cylinder point is in the second-stage core of `w'` iff `w' = w` and `t = 0`.
5. The root core is disjoint from every second-stage core, and distinct second-stage cores are
   disjoint.
6. `spineEval` is a closed embedding with range exactly `lowSpine`. Hence
   `spineHomeomorph : SpineModel T ≃ₜ lowSpine T` is the original map on every piece.

**The mathematics.**
- **`track_injective`.** The parent's actual SDR `H` is jointly injective on
  `[0,1) × (physical boundary − outer torus)`.
  - Outside, `H(t, (b, v)) = (b, (1-t) v)` with `‖v‖ = nR`.
  - Locally, a boundary point lies on a face (`‖w‖ = nR ≤ ‖z‖ ≤ pR` or the symmetric one). With
    `C = 2` the coefficient law gives `c₁ ‖z‖ = 2(‖z‖ - nR)`. So `‖Hᵢ‖ = (1+t)‖xᵢ‖ - 2t·nR` for both
    coordinates.
  - The smaller coordinate norm is `(1-t) nR`, which recovers `t`; the norms and the positive factors
    then recover `x`.
  - A local track that reaches a port has a coordinate norm `pR = 2nR`, which forces `‖xᵢ‖ = pR`. So it
    started on a port, and the outside case applies.
- **Distinct vertices.** Every generator tube point of kink `k` lies in the compact single-plumbing
  block `ArbitraryFinite.block sign k` (`block_tube`). The SDR preserves that block for every
  `t ∈ [0, 1]`, and distinct blocks are disjoint.
- **The SDR bottom.** The SDR endpoint `p_w` need not be injective. The model glues the cylinder bottom
  along `p_w` into the whole root core, exactly as a mapping cylinder does, so no injectivity at `t = 1`
  is needed or claimed.

**Raw / corrected gap.** Everything here is in the corrected quotient `InfiniteCorrected.BlockUnion`,
with corrected outer marks. Nothing is asserted about the raw `CandidateTargets` model.

## CP2: frozen targets (`MeridianFillingTarget.lean`)

- `lemma41_meridian_filling_target` is the dispatch statement verbatim, with the actual names:
  `∀ T, NoTerminalVertices T → ∀ v : Vertex T 1, ∃ F : C(closedBall 0 1, ThreeStageLowSpineComplement T),
  F|∂ = secondCoreMeridian T v`. **PROVED** (`lemma41_meridian_filling`, see L5).
- `seamSlideTarget` is the first leaf. **PROVED** (`seamSlide_holds`).

## First leaf: `seamSlide_holds` (`MeridianFilling.lean`)

`child_point_not_mem_lowSpine` is a reusable fact: any depth-1 block point off its own core avoids
ALL of `C₁₋₂`. Two cases make this work:
- A root point coinciding with a depth-1 point is an explicit tube point. It is never a root core
  point (CP1 track at `t = 0`).
- A cylinder point coinciding with a depth-1 point is at `t = 0`, i.e. that child's core boundary.

**The slide.**
- It keeps the normal `meridianRadius • z` and moves the base along `((1−s)·2 + s·R)·i`. The base
  stays at imaginary part ≥ 2, away from every port, and reaches `seamPoint = R·i`.
- It is an actual free homotopy of loops in `T₃ − C₁₋₂`, from `secondCoreMeridian` to the seam
  meridian.
- Through `markingTwist⁻¹` and `Edge.seam`, the seam meridian is EXACTLY the parent's explicit tube at
  `seamPoint` with normal `meridianRadius • (c·z)`, where `c = phase(θ₀)^(−correction)`. This is a full
  normal circle at the attachment-cylinder top.

## L2 and L2b: down the attachment cylinder (`CylinderDescent*.lean`, `TubeMeridian*.lean`)

**L2 (`cylinderDescent_holds`).** For every `s < 1`, the second-core meridian is freely homotopic in
`T₃ − C₁₋₂` to the seam tube normal circle pushed for time `s` along the parent's ACTUAL SDR. The
descended circle avoids the spine for `0 < s < 1`:
- the root core, by `track_props`;
- the second-stage cores, because it is off the physical boundary;
- every cylinder, by `tubeTrack_eq` (the CP1b injectivity plus block disjointness) and its nonzero
  tube normal.

**L2b (`tubeMeridian_holds`).** The same holds at ANY point `b` of the child's outer circle.
- The child normal circle first slides along the outer circle. Outer marks with nonzero normal avoid
  the child core (`outerMark_not_mem_core`).
- The corrected seam at `b` has phase `c = phase(θ_b)^(-correction)`.

**Why L2b is needed.** `seamPoint` is tube parameter `1/4`, the middle of the LOCAL arc of the
generator. There the local geometry depends on the sign of the root kink. On the right part of the
local arc (local longitudinal `ℓ_B`, with `σ = -gap/2`) both signs look alike:
- positive sign: `ℓ_B = gap/2`, `localCoordinates = (−ℓ, π/2 + u/2 + v, π/2 − u/2)`;
- negative sign: `ℓ_B = 3π/2 + gap/2`, `localCoordinates = (σ, 3π/2 + u/2 − v, 3π/2 + u/2)`.

In both cases the tube normal circle lies on the single torus of radii `(nR, nR + gap/2)` and winds
once around one point:
- `(π/2, π/2)` (positive) or `(3π/2, 3π/2)` (negative);
- this point is where the cylinder meets the torus;
- it is a single point because cylinder points at unequal radii lie only on the constant-angle face
  pieces.

The SDR descent keeps the angles and shrinks the radii to `((1−s)nR, (1−s)nR + (1+s)gap/2)`.

## L3: the descended meridian is a torus square (`TorusCommutator*.lean`)

**Setting.** The face-B torus of the root kink `k` is `(nR e^{i a₁}, (nR + gap/2) e^{i a₂})` in the
root's local coordinates. Its points are root boundary points.
- **`coreCircle_face`.** The generator core curve meets it only at `P`. On the local half, the second
  radius forces `σ = -gap/2`, hence `ℓ = ℓ_B` and the angles `P`. On the outside half a coincidence
  would be a port point, which has a coordinate of norm `pR`.
- **`face_track_cylinder` and `torusLoopPoint_mem`.** The SDR image at time `0 < s < 1` of a face-B
  point off `P` avoids `C₁₋₂`. For cylinders this follows from CP1b `track_injective` together with
  block disjointness.
- **`explicitAttach_face`.** The parent's explicit attaching map at the crossing, with normal `w`, is
  the face-B point at `P + shear((δ/nR)w)`:
  - positive sign: `shear(u, v) = (u/2 + v, −u/2)`;
  - negative sign: `shear(u, v) = (u/2 − v, u/2)`.

**`torusCommutator_holds`.** For any phase `c` and `0 < s < 1`, the descended tube meridian at the
crossing is freely homotopic in `T₃ − C₁₋₂` to the boundary of the square of half-side `π` around
`P`. The homotopy has three steps:
1. rotate the phase;
2. deform the shear to the identity (determinant `(1−τ+2τ²)/2 > 0`);
3. push radially.

Development of this leaf used a scratch probe with the same Lean binary and `LEAN_PATH`. It produced no
receipts. The official build is `TorusCommutator-001`.

## L4a: transport along the tube longitude (`Transport*.lean`)

**`transport_holds`.** For `0 < s < 1` there is a homotopy of loops in `T₃ − C₁₋₂` from the `ε`-th
z-rotation to the w-rotation at the crossing of the face-B torus with the descended tube longitude. Its
basepoint goes once around that longitude.
- **The family.** It is built on the root's physical boundary in one plumbing block:
  - the periodic-family arc, where the port collars have weight `0`/`1` and the outside half is a
    normal circle;
  - then the corner w-rotations.
- **Avoidance.**
  - Locally, by the core angles (`neg_core_beta`, `collar_coreFree`, `corner_coreFree`).
  - Outside, by the injectivity of the explicit tube (`gamma_offset_ne`).
  - After descent, by `rootBlockTrack_mem` (CP1b injectivity plus block disjointness).
- **The track** is literally the tube longitude with real normal `meridianRadius` (`longitude_block`).

## L4c part 1: local nullity at a child kink (`ChildTorus.lean`, intermediate)

**`child_lineLoop_null`.** Let `u` be a depth-2 vertex sitting on kink `j` of the depth-1 vertex `v`, and
let `ε` be the sign of `j`. Every face-B torus line loop of slope `±(-ε, 1)` at that kink is null in
`T₃ − C₁₋₂`.
- **Torus algebra (`lineLoop_null_core`).** Suppose a free homotopy goes from `Z^ε` to `W` and its
  basepoint track is null. The square `square_boundary_homotopic` then gives `Z^ε ≃ W` based. So the
  `(-ε, 1)` line, which is `Z^{-ε}·W` by a straight-line square in angle space, is null.
- **The homotopy** is the L4a family, run in the child block at time `0`. Child-block points off the
  child core lie in `T₃ − C₁₋₂` (`local_not_core`, `child_mem`).
- **The track** is the child generator longitude. Through the depth-1 corrected seam (`seam_one`) it
  is a depth-2 corrected-mark loop. That loop is null because the joint pushoff shrinks it onto the
  depth-2 core disk (`depthTwoLoop_null`).
- Depth-2 points avoid `C₁₋₂` (`depth2_mem`), because:
  - depth-0 and depth-2 blocks never meet (`root_ne_depth2`, via `node_overlap` and the seams);
  - a depth-1 core point never meets a depth-2 block (`childCore_ne_depth2`).

## L4c part 2: the corrected parallel bounds a pushoff disk (`PushoffDisk.lean`, intermediate)

**`correctedParallel_null`.** The child's corrected parallel is null in `T₃ − C₁₋₂`.

**The disk (`pushDisk`).** It is the child's actual joint pushoff, with the normal field
`meridianRadius · ∏ₐ ((x−cₐ)/|x−cₐ|)^{eₐ}`, where `eₐ = −ε_{a.1}`.
- **Off the hole centres** the field is a unit vector, so the pushoff avoids the child core
  (`pushOff_mem`, from the existing `pushOff_eq_core_iff`).
- **On each hole boundary** the pushoff is a local sheet point (`pushOff_eq_sheet`).
  - Shrink the other factors to their value at the centre, and move the radii onto the face-B torus
    along a path inside the cross (`holeHomotopy`).
  - The result is a face-B line of slope `(1, −ε)` for sheet `b = false`. For `b = true` it is the
    `planeTwist` image `(ε e, ε)` with `eε = −ε²`.
  - Either way the slope is `±(−ε, 1)`, so the loop is null by part 1 (`holeLoop_null`).
- **Pasting.** The fillings from `exists_continuous_closedBall_of_nullhomotopic` are pasted to the
  outer pushoff over the actual closed piece cover of the source disk (`liftClosedCover`).
- **Boundary (`boundaryHomotopy`).** On the outer circle, slide the centres `t·cₐ` to the origin. The
  field stays nonzero because `|b| = R > |t cₐ|`. At `t = 0` it is `φ^{Σ eₐ}` with
  `Σ eₐ = −2 Σ εⱼ = correction` (`holeExp_sum`), so the boundary is exactly the corrected mark
  (`boundary_zero_point`).

This realizes Freedman's zero-framing mechanism with a field whose zeros sit exactly at the double
points, so no conjugation bookkeeping between distinct meridians is needed. It is a deviation from
the planned L4c route, which bundled the hole loops by `π₁` conjugation.

## L4b: ascent, and `longitudeNull_holds` (`LongitudeNull.lean`)

The descended longitude point at time `t` lies in `T₃ − C₁₋₂` for every `0 ≤ t < 1`:
- for `t > 0` by `descendedAt_mem` (`tubeNormalAt_one`);
- at `t = 0` through the depth-0 corrected seam (`seam_zero`), where it is the child's corrected
  parallel.

Running the SDR time from `s` down to `0` and then contracting by part 2 proves the frozen
`longitudeNullTarget`.

## L5: the CP2 disk (`MeridianDisk.lean`)

**`lemma41_meridian_filling : lemma41_meridian_filling_target`.** We take `s = 1/2`.
1. **L2b** takes the meridian to the descended tube meridian at the face-B crossing.
2. **L3** takes that to `squareLoop`, the `∞`-norm circle of radius `π` around the cylinder puncture `P`.
3. **Reparametrization (`squareEnd_null`).** The family `π·sqdR((1−t)z + t·E(θ))` goes from the square
   loop to the edge-by-edge loop `E`. It stays on the square boundary. It never meets `P`, because the
   circle point and the edge point always share a closed quarter cone (`square_combo_ne`). The
   edge-by-edge loop is the commutator `Z_y W_y Z_y⁻¹ W_y⁻¹` of the generator loops at the corner
   `y = P + (π, −επ)` (`cornerLoop_eq`).
4. **Algebra.**
   - The L4a square and the L4b/L4c null longitude give `Z_x^ε ≃ W_x` at the crossing `x`
     (`zEps_homotopic_wCross`).
   - The straight path from `x` to `y` keeps both angles off `P` modulo `2π`. It conjugates `Z_x` to
     `Z_y` and `W_x` to `W_y` (`zCross_conj`, `wCross_conj`).
   - So `[Z_y, W_y]` is the conjugate of `[Z, Z^{±1}] = 1` (`q_commutator`, `cornerCommutator_null`).
5. **Disk.** A null circle extends over the closed disk (`exists_continuous_closedBall_of_nullhomotopic`).

**Development.** Every leaf from L4a to L5 was developed in a scratch probe with the same Lean binary and
`LEAN_PATH`. The probe produced no receipts. The official builds below are the only evidence.

## Receipts

All builds used official Lean 4.35.0 via `environment/build.py`, under the self-watchdog. Failures are
kept.

| Receipt | Exit | Notes |
|---|---|---|
| `ThreeStageMeridianTarget-001` | 1 | Two definitional-proof errors. |
| `ThreeStageMeridianTarget-002` | 0 | |
| `ThreeStageMeridian-001` | 1 | Missing `open DifferentialGeometry.Topology`. |
| `ThreeStageMeridian-002` | 0 | Empty log. |
| `AuditThreeStageMeridian-001` | 1 | The gate correctly REJECTED a malformed consumer containing `sorryAx`. |
| `AuditThreeStageMeridian-002` | 0 | 65 declarations; CP1 EXACT_RAW_CONSUMER_PASS. |
| `MeridianFillingTarget-001` | 0 | |
| `MeridianFilling-001`, `-002` | 1 | Implicit-argument elaboration; in one case the unifier picked `count := T.kinkCount 1`. |
| `MeridianFilling-003` | 0 | One lint warning. |
| `MeridianFilling-004` | 0 | Empty log. |
| `AuditMeridianFilling-001` | 1 | The gate correctly rejected a `sorryAx` consumer (wrong lemma namespace). |
| `AuditMeridianFilling-002` | 0 | See below. |
| `SpineFaithfulTarget-001` | 1 | `TopologicalSpace (SpineModel T)`: instance size limit. Fixed with `synthInstance.maxSize`. |
| `SpineFaithfulTarget-002` | 0 | Frozen. |
| `SpineFaithful-001`, `-002` | 1 | Elaboration errors, then a heartbeat timeout from a `▸` cast. The cast was replaced by `rw ... at`. |
| `SpineFaithful-003` | 0 | Empty log. |
| `AuditSpineFaithful-001` | 0 | 152 declarations over 6 modules, all std3. `SPINE_FAITHFUL_EXACT_RAW_CONSUMER_PASS`. |
| `ThreeStageMeridian-003`, `MeridianFilling-005`, `SpineFaithful-004`, `AuditSpineFaithful-002` | 0 | Rebuilt after the docstring-only correction. Same gate output. |

| `CylinderDescentTarget-001`–`-003` | 1 | Continuity elaboration of `meridianRadius • (c*z)`; fixed with `fun_prop`. |
| `CylinderDescentTarget-004`, `CylinderDescent-001` | 0 | L2 frozen and proved. |
| `AuditCylinderDescent-001` | 0 | 165 declarations over 8 modules, std3. |
| `TubeMeridianTarget-001` | 0 | L2b frozen. |
| `TubeMeridian-001`–`-003` | 1 | A `set` shadowing; arg endpoints; the seam rewrite. |
| `TubeMeridian-004` | 0 | L2b proved. |
| `AuditTubeMeridian-001` | 0 | 182 declarations over 10 modules, std3. |
| `TorusCommutatorTarget-001`, `TorusCommutator-001` | 0 | L3 frozen and proved. |
| `AuditTorusCommutator-001` | 0 | 280 declarations over 12 modules, std3. |
| `TransportTarget-001`, `Transport-001` | 0 | L4a frozen and proved. |
| `AuditTransport-001` | 0 | 391 declarations over 14 modules, std3; `TRANSPORT_EXACT_RAW_CONSUMER_PASS`. |
| `LongitudeNullTarget-001` | 0 | L4b/L4c frozen. |
| `ChildTorus-001` | 0 | L4c part 1. |
| `AuditChildTorus-001` | 0 | 476 declarations over 16 modules, std3; `CHILD_TORUS_EXACT_RAW_CONSUMER_PASS`. |
| `PushoffDisk-001`, `LongitudeNull-001` | 0 | L4c part 2; L4b and `longitudeNull_holds`. |
| `AuditLongitudeNull-001` | 0 | 639 declarations over 18 modules, std3; `LONGITUDE_NULL_EXACT_RAW_CONSUMER_PASS`. |
| `MeridianDisk-001` | 0 | L5, `lemma41_meridian_filling`. |
| `AuditMeridianDisk-001` | 0 | 771 declarations over 19 modules, std3. Prints `CP2_DISK_TARGET_PROVED_EXACT_FROZEN_TYPE` and `MERIDIAN_DISK_EXACT_RAW_CONSUMER_PASS`. |

`AuditMeridianFilling-002` prints:
- `THREE_STAGE_MERIDIAN_CP1_LEAF1_ALL_OWNED_STD3_SAFETY_PASS`. It covers 94 owned declarations over 4
  modules, private and generated ones included, all std3, with no owned axiom, unsafe, partial or
  implementedBy.
- `CP2_DISK_TARGET_NOT_CLAIMED` (true at that checkpoint; the target was proved later, at `160623043`).
- `SEAM_SLIDE_EXACT_RAW_CONSUMER_PASS`.

The environment is the `corrected_native_boundary` node path (`compile-bt.sh` lineage), with
`core_casson_target/evidence` appended for `CandidateTargets`.

## What remains after CP2

CP2 is closed: the leaf DAG planned in earlier versions of this report (the refined route L3–L5 and the
original L2–L5) is now fully proved. The plan text is kept in Git history (`6afb6f14f`).

Still open, and not implemented anywhere in this scope:
- the later consumers in Freedman's chain: Lemma 4.2 torus surgery, Lemma 3.1, and Theorems
  4.1–4.5/5.1;
- the raw/corrected comparison;
- the six-stage reembedding, design and β;
- framing, control and shrinking;
- DET;
- the full Poincaré theorem.

This CP2 result is a stage of the four-dimensional topological Poincaré programme, not its completion.
