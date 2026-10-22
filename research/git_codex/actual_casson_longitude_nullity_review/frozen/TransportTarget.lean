import TorusCommutator

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 leaf L4a frozen target: transport along the tube longitude

L3 reduced the second-core meridian to the boundary of a square on the descended face-B torus of the
root kink `k`. That square is the commutator of the torus generators:
- the z-rotation, a meridian of the core sheet `{z = 0}`;
- the w-rotation, a meridian of the core sheet `{w = 0}`.

Freedman's mechanism (proof of 4.2, p. 388) says the two are conjugate by the generator loop of the
kink. This leaf proves that conjugation geometrically. The conjugating loop is LITERALLY the parent's
tube longitude with a fixed real normal, descended by the actual SDR, so no framing is computed by
hand.

**The longitude.** `tubeLongitude T v s τ` is the descended parent tube point with:
- the real normal `meridianRadius`;
- tube parameter `θ_B + τ`, where `θ_B` is the face-B crossing.
At `τ = 0` and `τ = 1` it is the crossing point `torusLoopPoint T v s (crossAngles T v)`.

**Frozen statement `transportTarget`.** For `0 < s < 1` there is a homotopy `H` of loops in
`T₃ − C₁₋₂` with:
- `H(0, ·)`: the z-rotation `crossAngles + (ε·2πφ, 0)` through the crossing, `ε = ±1` the kink sign;
- `H(1, ·)`: the w-rotation `crossAngles + (0, 2πφ)` through the crossing;
- basepoint track `H(τ, 0) = tubeLongitude T v s τ`, i.e. once around the longitude.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

/-- The real normal of the longitude. -/
def longitudeNormal : closedBall (0 : Plane) normalRadius :=
  ⟨(meridianRadius : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg meridianRadius_pos.le]
    norm_num [meridianRadius, normalRadius]⟩

/-- The angles where the descended longitude crosses the face-B torus. -/
def crossAngles (T : LevelTree) (v : Vertex T 1) : ℝ × ℝ :=
  facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) +
    faceShear (T.sign 0 (parentOf T v) (kinkOf T v)) (tubeScale T v) 0

/-- The parent's tube longitude with normal `meridianRadius`, from the crossing, descended for time `s`. -/
def tubeLongitude (T : LevelTree) (v : Vertex T 1) (s τ : I) : BlockUnion T :=
  blockIn T 0 (parentOf T v)
    (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
      (s, CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v)) (fun _ => T.kinkCount 1 v)
        (kinkOf T v)
        ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 v)).symm
          (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v)) + ((τ : ℝ) : loopCircle)),
          longitudeNormal)))

/-- **L4a (frozen).** -/
def transportTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1) (s : I), 0 < (s : ℝ) → (s : ℝ) < 1 →
    ∃ H : C(I × loopCircle, ThreeStageLowSpineComplement T),
      (∀ φ : ℝ, (H (0, (φ : loopCircle))).val = torusLoopPoint T v s (crossAngles T v +
        (BoundaryPeriodicLocal.epsilon (T.sign 0 (parentOf T v) (kinkOf T v)) * (2 * Real.pi * φ), 0))) ∧
      (∀ φ : ℝ, (H (1, (φ : loopCircle))).val =
        torusLoopPoint T v s (crossAngles T v + (0, 2 * Real.pi * φ))) ∧
      (∀ τ : I, (H (τ, 0)).val = tubeLongitude T v s τ)

end Poincare4D.ThreeStageMeridian

#print Poincare4D.ThreeStageMeridian.transportTarget
