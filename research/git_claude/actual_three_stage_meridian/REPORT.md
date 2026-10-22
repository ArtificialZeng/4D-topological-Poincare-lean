# CL-ACTUAL-THREE-STAGE-MERIDIAN: unfilled three-stage low spine, meridian, first filling leaf (author report)

Author: Claude proof engineer (LEAD-011 Casson lane), on branch `agent/claude`, in the exclusive scope
`research/git_claude/actual_three_stage_meridian/`. Dispatch `c7a224fbc`, supplement `cfc22b56a`.

**Status**
- CP1 is proved (Final).
- **CP1b is proved (Final):** the low spine is homeomorphic to the standard two-stage core/mapping-cylinder
  spine, by the original map on every piece (`cp1b`, `spineHomeomorph`). See the CP1b section.
- The CP2 targets are frozen.
- The CP2 leaves L1 (seam slide), L2 (cylinder descent), L2b (descent at any tube parameter) and L3
  (torus commutator) are proved (Final).
- **The CP2 disk target `lemma41_meridian_filling_target` is NOT proved.** The gate checks
  syntactically that no owned declaration claims it.
- Nothing has been independently reviewed.
- Nothing outside the scope was changed: no raw or corrected retarget, no capped `Windows.Window`,
  and no edits to stable435 or to other scopes.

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
| this commit | Report: L3 and the L4–L5 plan |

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
  F|∂ = secondCoreMeridian T v`. **OPEN.**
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

`AuditMeridianFilling-002` prints:
- `THREE_STAGE_MERIDIAN_CP1_LEAF1_ALL_OWNED_STD3_SAFETY_PASS`. It covers 94 owned declarations over 4
  modules, private and generated ones included, all std3, with no owned axiom, unsafe, partial or
  implementedBy.
- `CP2_DISK_TARGET_NOT_CLAIMED`.
- `SEAM_SLIDE_EXACT_RAW_CONSUMER_PASS`.

The environment is the `corrected_native_boundary` node path (`compile-bt.sh` lineage), with
`core_casson_target/evidence` appended for `CandidateTargets`.

## Honest remaining leaf DAG for the CP2 disk (Freedman's mechanism, pp. 388, 391)

**Refined route (current plan, after L2b).** This supersedes the original L2–L5 list below where they
differ. `X = T₃ − C₁₋₂`, and `k` is the root kink of `v`.
1. **L3, torus commutator (M).** At the face-B parameter `b_B`, the descended tube meridian lies on a
   local torus of kink `k` with one cylinder puncture. Within that punctured torus it is freely
   homotopic to the boundary of the fundamental square: the commutator of the two torus generators
   `m_Z` (z-rotation, a sheet-B meridian of the root core) and `m_W` (w-rotation, a sheet-A meridian),
   based at the opposite corner.
2. **L4a, transport along the tube longitude (L).** The descended tube longitude `λ_s`
   (`θ ↦ H(s, explicitAttachMap(θ, p))`, with `p` real and nonzero) carries `m_Z` to `m_W^{±1}`. The
   family of core meridians along `λ_s` avoids the cylinder:
   - z-rotations on face B;
   - normal circles in the outside chart;
   - w-rotations on face A.
   The conjugating loop IS the tube longitude, so no framing is computed by hand.
3. **L4b (S–M).** `λ_s` is homotopic in `X` to the child's corrected parallel, by SDR ascent as in L2.
4. **L4c, the child's corrected parallel is null in `X` (L).**
   - In the child's outside chart (a product), the corrected parallel is (outer boundary loop) times
     `N^correction`, where `N` is the child normal circle, i.e. the C₂ meridian.
   - The outer boundary is the product of the hole loops.
   - Each hole loop is a conjugate of `N^{±1}` through the child's local patch.
   - `N` commutes with the child's generator loops, because each one is the attaching curve of a
     depth-2 core. This is where `NoTerminalVertices` enters.
   - The exponent sum is zero because `correction = −2 Σ ε_j`. This is where the zero framing enters.
   - The existing `FiniteCorrectedPushOff` / `FinitePeripheralHomotopy` machinery may shorten this
     step.
5. **L5, assembly (M).** Free homotopy → based commutator `[m_W, λ⁻¹ m_W^{±1} λ]` with `λ` null →
   trivial → a disk, i.e. `lemma41_meridian_filling_target`.

**Concrete plan after L3 (the transport is done on the root's physical boundary, then descended).**
- **L4a.** Unroll the tube longitude from the face-B crossing `θ_B`. The core-meridian family has four
  pieces:
  - on `[θ_B, 1/2]` (weight 1) it is the periodic family `v ↦ periodicFamily(θ, (u, v))`, a z-rotation
    at port true;
  - on the outside half it is the normal circle;
  - on `[0, θ_A]` (weight 0) it is a w-rotation;
  - from `θ_A` back through the corner to `θ_B` it is an explicit w-rotation of the local
    coordinates.
  Every loop misses the generator core curve, because the transverse `u ≠ 0` keeps the relevant angle
  off the core angles. The SDR at depth `s` carries the family into `X`. Then
  `basedCircleHomotopyTrack_commutes` gives `[λ][m_Z] = [m_W]^{±1}[λ]`.
- **L4b + L4c.** `λ` is freely null in `X`.
  - The SDR ascent identifies `λ` with the child's corrected parallel.
  - In the child's outside chart (a product), that parallel is the outer circle times `N^correction`.
  - The constant-normal pushoff disk `FiniteNormalPushOff.pushOff` bounds the outer circle and meets
    the child core only at the `2n` hole centres.
  - Each hole loop is `N^{±1}` up to conjugation by base loops (central with `N` in the product) and
    by generator loops (null through the depth-2 cores).
  - The exponent sum cancels `correction = −2 Σ ε_j`.
- **L5.** Chain the free homotopies L1 → L2b → L3, convert to based loops on `loopCircle`, use the
  `π₁` relations, and conclude with `exists_continuous_closedBall_of_nullhomotopic`.

**Original DAG (kept for the record).**

The meridian is now at the cylinder top. Freedman's 4.2 proof says this circle is `[a₁, γ⁻¹a₁γ]`.
That is null exactly when the conjugating loop `γ`, the zero-framed pushoff of `∂C₂`, is null in the
complement. The remaining leaves:

1. **L2, cylinder descent (M).**
   - Slide the seam meridian down `attachCylinder` to a small loop around the cylinder's foot on
     `C₁`, inside the root block minus (core ∪ cylinders).
   - Use the outside-chart formula `outsidePoint t q = (gamma t u, nR·e^{i·normalAngle})` and the
     track `(b, (1−t)w)`. Root-block points off the parent boundary never coincide with depth-1
     points (`root_child_coincidence`), so only the root core and cylinders need avoiding.
   - It must first be checked that `seamPoint`'s tube parameter lies in the outside half of
     `periodicFamily`. If not, choose the slide endpoint accordingly; any base with imaginary part
     ≥ 2 works.
2. **L3, three-page relation at the foot (M).** Near the foot, `C₁ ∪ cylinder` is three half-planes
   along the shadow arc. The foot loop is freely homotopic to `a₊ · a₋⁻¹`: root-core meridians on the
   two sides of the shadow arc, conjugate by a loop around it.
3. **L4, γ null in `T₃ − C₁₋₂` (L–XL; the genuine zero-framed three-stage calculation).** The
   corrected longitude `blockIn T 1 v (correctedMark (θ, w₀))`, `w₀ ≠ 0`, is the zero-framed pushoff
   of `∂C₂`. It bounds the pushoff of `C₂`, which meets `C₂` in pairs near each self-plumbing of
   block `v`. Those pairs are removed using the depth-2 (third-stage) blocks, whose cores bound
   block `v`'s generators. This is where `NoTerminalVertices` and the zero framings enter. Whole-tower
   simple connectivity does NOT supply it.
4. **L5, assembly (S–M).** `[a, g a g⁻¹]` with `g` null gives a disk, composed with L1–L3.

None of L2–L5 is asserted. The later consumers in Freedman's chain (Lemma 4.2 torus surgery,
Lemma 3.1, Theorems 4.1–4.5/5.1) are NOT implemented anywhere and remain open, as do:
- the raw/corrected comparison;
- the six-stage reembedding, design and β;
- framing, control and shrinking;
- DET;
- the full Poincaré theorem.
