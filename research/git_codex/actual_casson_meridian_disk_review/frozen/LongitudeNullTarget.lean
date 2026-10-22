import Transport

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 leaves L4b/L4c frozen target: the tube longitude is null

L4a conjugates the two torus generators at the crossing by the descended parent tube longitude. This
leaf states that the longitude itself is freely null in `T₃ − C₁₋₂`. This is the zero-framing content of
Freedman's mechanism (proof of 4.2, p. 388; "only zeros would result in … an unlink", p. 387).

**Why it is null.**
- **L4b.** Through the corrected seam, the parent tube longitude with real normal `meridianRadius` is
  the child's CORRECTED parallel. The parent's actual SDR carries one to the other.
- **L4c.** The child's corrected parallel is null in `T₃ − C₁₋₂`:
  - It bounds the child's constant-normal pushoff disk, re-normalized by a normal field with winding
    `−ε_j` around each of the `2m` hole centres. On the outer circle the field winds
    `−2 Σ ε_j = correction`.
  - Near each hole centre the loop is a torus loop at a double point of the child core.
  - That loop is null because transport around the child generator, which bounds the depth-2 core,
    identifies the two torus generators.

**Frozen statement `longitudeNullTarget`.** For `0 < s < 1`, the descended parent tube longitude, as a
loop in `T₃ − C₁₋₂`, is freely homotopic there to a constant loop.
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

/-- The descended parent tube longitude as a loop on the tube parameter. -/
def tubeLongitudeLoop (T : LevelTree) (v : Vertex T 1) (s : I) : C(loopCircle, BlockUnion T) :=
  ⟨fun θ => blockIn T 0 (parentOf T v)
      (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
        (s, CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v)) (fun _ => T.kinkCount 1 v)
          (kinkOf T v)
          ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 v)).symm
            (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v)) + θ), longitudeNormal))),
    (blockIn T 0 (parentOf T v)).continuous.comp ((FiniteKinkRetraction.continuous_homotopyFun _).comp
      (continuous_const.prodMk ((CoreFramedTubeBridge.explicitAttachMap _ _ _).continuous.comp
        ((((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 v)).symm.continuous.comp
          (continuous_const.add continuous_id))).prodMk continuous_const))))⟩

theorem tubeLongitude_eq_loop (T : LevelTree) (v : Vertex T 1) (s τ : I) :
    tubeLongitude T v s τ = tubeLongitudeLoop T v s ((τ : ℝ) : loopCircle) := rfl

/-- **L4b/L4c (frozen).** -/
def longitudeNullTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1) (s : I), 0 < (s : ℝ) → (s : ℝ) < 1 →
    ∃ H : C(I × loopCircle, ThreeStageLowSpineComplement T),
      (∀ θ, (H (0, θ)).val = tubeLongitudeLoop T v s θ) ∧ ∃ x, ∀ θ, H (1, θ) = x

end Poincare4D.ThreeStageMeridian

#print Poincare4D.ThreeStageMeridian.longitudeNullTarget
