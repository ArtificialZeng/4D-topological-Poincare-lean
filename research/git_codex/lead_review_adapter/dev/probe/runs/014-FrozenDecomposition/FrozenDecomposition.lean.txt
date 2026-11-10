import IdealTreeAdapterTarget

/-!
LEAD-CX-ADAPTER I2(c), phase 1. Corollary STATEMENT only, unproved.
The quotient is by endRel, not a pointwise ambient extension over the ends.
No claim about the four-dimensional alpha decomposition is made here.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.IdealAdapter

open Set
open Poincare4D.ActualSignedRamifiedDesignBridge (BoundarySphere)
open Poincare4D.ActualDepthDesign (rootN)
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDesignDecomposition
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

def standardEndRel (T : LevelTree) := endRel (rootStdEnds T) (rootStandardTube T)
def idealEndRel (T : LevelTree) := endRel (rootIdealEnds T) (rootIdealTube T)

/-- I2(c), UNPROVED: canonical root quotients, exterior agreement, complete
same-path correspondence, and identity off the explicit hosting region. -/
def decompositionAdapterTarget : Prop :=
  ∀ T : LevelTree,
    ∃ F : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T)),
      IsRootAdapter T F ∧
      ∃ h : Quot (standardEndRel T) ≃ₜ Quot (idealEndRel T),
        (∀ x : F.extA, h (Quot.mk _ x.val) = Quot.mk _ (F.exteriorHomeomorph x).val) ∧
        (∀ x ∈ rootStdEnds T, ∃ y ∈ rootIdealEnds T,
          ∀ (d : ℕ) (w : Vertex T d), x ∈ rootStandardTube T d w ↔ y ∈ rootIdealTube T d w) ∧
        (∀ y ∈ rootIdealEnds T, ∃ x ∈ rootStdEnds T,
          ∀ (d : ℕ) (w : Vertex T d), x ∈ rootStandardTube T d w ↔ y ∈ rootIdealTube T d w) ∧
        (∀ x ∈ rootStdEnds T, ∀ y ∈ rootIdealEnds T,
          (∀ (d : ℕ) (w : Vertex T d), x ∈ rootStandardTube T d w ↔ y ∈ rootIdealTube T d w) →
          h (Quot.mk _ x) = Quot.mk _ y) ∧
        (∀ x : BoundarySphere (rootN T), x ∉ rootSupport T → h (Quot.mk _ x) = Quot.mk _ x)

end Poincare4D.IdealAdapter
