import IdealDecompositionAdapterTarget

/-!
Original actual -> ideal ROOT comparison, as requested by independent review
finding 2. This is a 3D end-quotient statement. It asserts neither an ambient
extension across the ends nor a four-dimensional height/branch comparison.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealAdapter
open Set
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters BoundarySphere)
open Poincare4D.ActualDepthDesign (rootN actualPoint standardPoint boundaryP)
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDesignDecomposition (endRel)
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- The ORIGINAL actual relation, with literal original coface tubes. -/
def actualRootEndRel (T : LevelTree) :=
  endRel (rootActualEnds T) (fun d (w : Vertex T d) => range (actualPoint T d w))

/-- Only a canonical change of the subtype describing the middle exterior. -/
def standardExteriorIdentification (T : LevelTree)
    (F : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T)))
    (hF : IsRootAdapter T F) : rootStdExterior T ≃ₜ F.extA :=
  Homeomorph.setCongr (by
    change (rootStdEnds T)ᶜ = (F.endsA)ᶜ
    have he : F.endsA = rootStdEnds T := by
      simp only [SupportedFamily.endsA, hF.source_stages, rootStdEnds]
    rw [he])

/-- The composite of the ORIGINAL actual-to-standard exterior map and the new
standard-to-ideal exterior map, with the exact middle subtype identification. -/
def actualIdealExterior (T : LevelTree)
    (F : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T)))
    (hF : IsRootAdapter T F) : rootActualExterior T ≃ₜ F.extS :=
  (rootExteriorHomeomorph T).trans ((standardExteriorIdentification T F hF).trans F.exteriorHomeomorph)

/-- Unconditional root quotient composition, including partner existence in both
directions, same-index end paths, the whole original attaching solid torus fixed,
and the original tube-boundary markings evaluated at their escape stage. -/
def actualIdealRootComparisonTarget : Prop :=
  ∀ T : LevelTree,
    ∃ (F : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T))) (hF : IsRootAdapter T F),
      ∃ h : Quot (actualRootEndRel T) ≃ₜ Quot (idealEndRel T),
        (∀ x : rootActualExterior T, h (Quot.mk _ x.val) = Quot.mk _ (actualIdealExterior T F hF x).val) ∧
        (∀ x ∈ rootActualEnds T, ∃ y ∈ rootIdealEnds T,
          ∀ (d : ℕ) (w : Vertex T d), x ∈ range (actualPoint T d w) ↔ y ∈ rootIdealTube T d w) ∧
        (∀ y ∈ rootIdealEnds T, ∃ x ∈ rootActualEnds T,
          ∀ (d : ℕ) (w : Vertex T d), x ∈ range (actualPoint T d w) ↔ y ∈ rootIdealTube T d w) ∧
        (∀ x ∈ rootActualEnds T, ∀ y ∈ rootIdealEnds T,
          (∀ (d : ℕ) (w : Vertex T d), x ∈ range (actualPoint T d w) ↔ y ∈ rootIdealTube T d w) →
          h (Quot.mk _ x) = Quot.mk _ y) ∧
        (∀ x : BoundarySphere (rootN T),
          ‖((x.1 : CompactHandle (rootN T)).1 : ℂ)‖ = Poincare4D.FiniteKinkPorts.outerRadius (rootN T) →
          h (Quot.mk _ x) = Quot.mk _ x) ∧
        (∀ (d : ℕ) (w : Vertex T d) (a : Parameters), a ∈ boundaryP →
          h (Quot.mk _ (actualPoint T d w a)) = Quot.mk _ (F.G (d + 1) (standardPoint T d w a)))

end Poincare4D.IdealAdapter
