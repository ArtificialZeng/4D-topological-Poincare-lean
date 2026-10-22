import TubeMeridian

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 leaf L3 frozen target: the descended meridian is a torus square

Let `k` be the root kink of `v` and `negative` its sign. In the root's local plumbing chart of kink `k`,
consider the **face-B torus**
`(z, w) = (nR • e^{i a₁}, R₂ • e^{i a₂})`, with `R₂ = nR + gap/2`.
Its points are physical-boundary points of the root (`‖z‖ = nR ≤ ‖w‖ ≤ pR`).

`torusLoopPoint T v s a` is the image of the face-B torus point with angles `a` under the parent's
ACTUAL SDR at time `s`. By the face law the SDR keeps the angles and moves the torus to radii
`((1-s)nR, (1+s)R₂ - 2s·nR)`.

**Where the generator crosses it.** The generator core curve meets the face-B torus exactly once, at
the local longitudinal parameter `ℓ_B` (`σ = -gap/2`), at the angles `P`:
- positive sign: `ℓ_B = gap/2`, `P = (π/2, π/2)`;
- negative sign: `ℓ_B = 3π/2 + gap/2`, `P = (3π/2, 3π/2)`.

`faceBPoint T v` is the child's outer-circle point whose tube parameter is that crossing. There the tube
normal circle lies ON the face-B torus and winds once around `P`.

**The square loop.** `squareLoop T v s` traverses the image of the boundary of the square of
half-side `π` centred at `P`. Its edges are the two torus generators through the corner `P + (π, π)`:
- the z-rotation, a meridian of the core sheet `{z = 0}`;
- the w-rotation, a meridian of the core sheet `{w = 0}`.
As a based loop it is their commutator. This is used in L5.

**Frozen statement `torusCommutatorTarget`.** For every phase `c` and every `0 < s < 1`, the descended
tube meridian `descendedAt T v (faceBPoint T v) c s` is freely homotopic in `T₃ − C₁₋₂` to
`squareLoop T v s`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

/-- The larger radius of the face-B torus. -/
def faceRadius : ℝ := normalRadius + BoundaryPeriodicLocal.gap / 2

/-- The face-B torus in realization coordinates. -/
def faceAmbient (a : ℝ × ℝ) : KinkyPlumbing.Ambient :=
  (normalRadius • (Circle.exp a.1 : Plane), faceRadius • (Circle.exp a.2 : Plane))

theorem faceAmbient_mem (a : ℝ × ℝ) :
    faceAmbient a ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  right
  constructor
  · change ‖normalRadius • (Circle.exp a.1 : Plane)‖ ≤ normalRadius
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by norm_num [normalRadius])]
  · change ‖faceRadius • (Circle.exp a.2 : Plane)‖ ≤ portRadius
    rw [norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by norm_num [faceRadius, BoundaryPeriodicLocal.gap, portRadius, normalRadius])]
    norm_num [faceRadius, BoundaryPeriodicLocal.gap, portRadius, normalRadius]

/-- The face-B torus point of a single local plumbing patch. -/
def facePatch (negative : Bool) (a : ℝ × ℝ) : GlobalSelfPlumbing.LocalPatch negative :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm
    ⟨faceAmbient a, faceAmbient_mem a⟩

/-- The angles where the generator crosses the face-B torus. -/
def facePuncture (negative : Bool) : ℝ × ℝ :=
  if negative then (3 * Real.pi / 2, 3 * Real.pi / 2) else (Real.pi / 2, Real.pi / 2)

/-- The local longitudinal parameter of the crossing (`σ = -gap/2`). -/
def faceLongitudinal (negative : Bool) : ℝ :=
  if negative then 3 * Real.pi / 2 + BoundaryPeriodicLocal.gap / 2 else BoundaryPeriodicLocal.gap / 2

/-- The local-family time of the crossing. -/
def faceLocalTime (negative : Bool) : ℝ :=
  (faceLongitudinal negative - BoundaryPeriodicLocal.leftParameter negative) /
    (BoundaryPeriodicLocal.rightParameter negative - BoundaryPeriodicLocal.leftParameter negative)

/-- The tube parameter of the crossing: the local half of the loop circle at half the local time. -/
def faceTheta (negative : Bool) : DifferentialGeometry.Topology.loopCircle :=
  ((faceLocalTime negative / 2 : ℝ) : DifferentialGeometry.Topology.loopCircle)

/-- The child's outer-circle point whose tube parameter is the crossing. -/
def faceBPoint (T : LevelTree) (v : Vertex T 1) :
    sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 1 v)) :=
  (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 v)).symm
    (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v)))

/-- The face-B torus point of the root's patch `k`, as a root boundary point. -/
def faceTorusPoint (T : LevelTree) (v : Vertex T 1) (a : ℝ × ℝ) :
    FiniteKinkPlumbing.Space (T.sign 0 (parentOf T v)) :=
  FiniteKinkPlumbing.localInclusion (T.sign 0 (parentOf T v)) (kinkOf T v)
    (facePatch (T.sign 0 (parentOf T v) (kinkOf T v)) a)

/-- The face-B torus point pushed for time `s` along the parent's actual SDR. -/
def torusLoopPoint (T : LevelTree) (v : Vertex T 1) (s : I) (a : ℝ × ℝ) : BlockUnion T :=
  blockIn T 0 (parentOf T v)
    (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v)) (s, faceTorusPoint T v a))

/-- The `∞`-norm radial projection of the unit circle onto the boundary of `[-1, 1]²`. -/
def squareDir (z : sphere (0 : ℂ) 1) : ℝ × ℝ :=
  ((z : ℂ).re / max |(z : ℂ).re| |(z : ℂ).im|, (z : ℂ).im / max |(z : ℂ).re| |(z : ℂ).im|)

/-- The boundary of the square of half-side `π` centred at the puncture, on the descended torus. -/
def squareLoop (T : LevelTree) (v : Vertex T 1) (s : I) (z : sphere (0 : ℂ) 1) : BlockUnion T :=
  torusLoopPoint T v s
    (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) + Real.pi • squareDir z)

/-- **L3 (frozen).** -/
def torusCommutatorTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1) (c : Circle) (s : I), 0 < (s : ℝ) → (s : ℝ) < 1 →
    ∃ H : C(I × sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T),
      (∀ z, (H (0, z)).val = descendedAt T v (faceBPoint T v) c s z) ∧
      (∀ z, (H (1, z)).val = squareLoop T v s z)

end Poincare4D.ThreeStageMeridian

#print Poincare4D.ThreeStageMeridian.torusCommutatorTarget
