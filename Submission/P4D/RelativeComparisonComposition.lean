import Submission.P4D.Port436
import Submission.P4D.RelativeComparisonContract
import Submission.P4D.RegularClosedSSet
import Submission.P4D.FormalClosedSSet
import Submission.P4D.RegularDifferential
import Submission.P4D.Poincare4D.BasicTopology

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Compose two genuine strict relative comparisons without concatenating
time. The final homotopy restricts to the entire original given homotopy.
The nested-set consumer uses the original regular/formal restriction maps. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory Set

namespace LashofRelativeComparisonComposition
open LashofRelativeComparisonIsoTransport
universe u

/-- Two successive lifts retain the original prescribed whole homotopy. -/
theorem trans {A₂ A₁ A₀ B₂ B₁ B₀ : SSet.{u}}
    (p₂₁ : A₂ ⟶ A₁) (p₁₀ : A₁ ⟶ A₀)
    (q₂₁ : B₂ ⟶ B₁) (q₁₀ : B₁ ⟶ B₀)
    (d₂ : A₂ ⟶ B₂) (d₁ : A₁ ⟶ B₁) (d₀ : A₀ ⟶ B₀)
    (h₂₁ : StrictRelativeComparison p₂₁ q₂₁ d₂ d₁)
    (h₁₀ : StrictRelativeComparison p₁₀ q₁₀ d₁ d₀) :
    StrictRelativeComparison (p₂₁ ≫ p₁₀) (q₂₁ ≫ q₁₀) d₂ d₀ := by
  intro K f₀ φ₂ H₀
  let H₀' : SSet.Homotopy (f₀ ≫ d₀) ((φ₂ ≫ q₂₁) ≫ q₁₀) := {
    h := H₀.h
    h₀ := H₀.h₀
    h₁ := by
      change SSet.ι₁ ≫ H₀.h = (φ₂ ≫ q₂₁) ≫ q₁₀
      simpa only [Category.assoc] using H₀.h₁
    rel := H₀.rel }
  obtain ⟨f₁,hf₁,H₁,hH₁⟩ := h₁₀ K f₀ (φ₂ ≫ q₂₁) H₀'
  obtain ⟨f₂,hf₂,H₂,hH₂⟩ := h₂₁ K f₁ φ₂ H₁
  refine ⟨f₂,?_,H₂,?_⟩
  · rw [← Category.assoc,hf₂,hf₁]
  · change H₂.h ≫ (q₂₁ ≫ q₁₀) = H₀'.h
    rw [← Category.assoc,hH₂,hH₁]

/-- The zero-step comparison retains the prescribed map and homotopy. -/
theorem refl {A B : SSet.{u}} (d : A ⟶ B) :
    StrictRelativeComparison (𝟙 A) (𝟙 B) d d := by
  intro K f φ H
  let H' : SSet.Homotopy (f ≫ d) φ := {
    h := H.h
    h₀ := H.h₀
    h₁ := by
      change SSet.ι₁ ≫ H.h = φ
      simpa only [Category.comp_id] using H.h₁
    rel := H.rel }
  exact ⟨f,Category.comp_id f,H',Category.comp_id H'.h⟩

section OriginalSets
open Poincare4D

variable {M : Type} [TopologicalSpace M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]

/-- The exact original Euclidean-target comparison on nested spatial sets. -/
abbrev NestedComparison (D K : Set M) (hDK : D ⊆ K) : Prop :=
  StrictRelativeComparison
    (LashofRegularGermSSet.restriction (Q := Euclidean4) hDK)
    (LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4) hDK)
    (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 K)
    (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 D)

/-- Nesting preserves the full original formal homotopy on D, not only
its endpoints or its homotopy class. No closedness is needed for this step. -/
theorem nested_sets_trans {D K L : Set M} (hDK : D ⊆ K) (hKL : K ⊆ L)
    (hDKcomp : NestedComparison D K hDK)
    (hKLcomp : NestedComparison K L hKL) :
    NestedComparison D L (hDK.trans hKL) := by
  have h := trans
    (LashofRegularGermSSet.restriction (Q := Euclidean4) hKL)
    (LashofRegularGermSSet.restriction (Q := Euclidean4) hDK)
    (LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4) hKL)
    (LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4) hDK)
    (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 L)
    (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 K)
    (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 D)
    hKLcomp hDKcomp
  simpa only [LashofRegularClosedSSet.restriction_comp,
    LashofFormalClosedSSet.restriction_comp] using h

/-- The original spatial restriction to the same set supplies the base case
for a finite ordered comparison. The original quotient representatives remain. -/
theorem nested_sets_refl (D : Set M) : NestedComparison D D subset_rfl := by
  have hr : LashofRegularGermSSet.restriction (Q := Euclidean4)
      (show D ⊆ D from subset_rfl) = 𝟙 (LashofRegularGermSSet.regular M Euclidean4 D) := by
    ext n F
    obtain ⟨R,rfl⟩ := LashofRegularGerms.exists_representative F
    rfl
  have hf : LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
      (show D ⊆ D from subset_rfl) =
        𝟙 (LashofFormalGermSSet.formal (E := Euclidean4) M Euclidean4 D) := by
    ext n F
    obtain ⟨R,rfl⟩ := LashofFormalSpatialGerms.exists_representative F
    rfl
  unfold NestedComparison
  rw [hr,hf]
  exact refl _

end OriginalSets
end LashofRelativeComparisonComposition

#print axioms LashofRelativeComparisonComposition.trans
#print axioms LashofRelativeComparisonComposition.refl
#print axioms LashofRelativeComparisonComposition.nested_sets_trans
#print axioms LashofRelativeComparisonComposition.nested_sets_refl
