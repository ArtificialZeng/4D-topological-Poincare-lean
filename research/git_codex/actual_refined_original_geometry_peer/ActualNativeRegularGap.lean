import ActualIsolatedCriticalValueGap

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualIsolatedCriticalValueGap
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The original physical-end formulas actually supply the required
bottom identity; it is not a new external regularity hypothesis. -/
theorem original_bottom_restriction_eq (D : OriginalMorseData U g f₀ f₁) :
    (fun x : P => g (bottom (U:Set P) x))=f₀ := by
  funext x
  have h := D.bottom_form (D.bottom_in (show bottom (U:Set P) x∈range (bottom (U:Set P)) from ⟨x,rfl⟩))
  simpa only [bottom,ContinuousMap.coe_mk,Subtype.coe_mk,Prod.fst,Prod.snd,
    Set.Icc.coe_zero,add_zero] using h

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The original top formula, including its literal membership branch,
supplies the true top identity at physical height one. -/
theorem original_top_restriction_eq (D : OriginalMorseData U g f₀ f₁) :
    (fun x : U => g (top (U:Set P) x))=f₁ := by
  funext x
  have h := D.top_form (D.top_in (show top (U:Set P) x∈range (top (U:Set P)) from ⟨x,rfl⟩))
  simpa [top,x.property] using h

/-- One produced punctured gap gives genuine regularity of the literal
original native g and its actual physical-end restrictions. All identities
and the gap are generated internally from the original data record. -/
theorem exists_original_native_punctured_gap (D : OriginalMorseData U g f₀ f₁) (c : ℝ) :
    ∃δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀t : ℝ, |t-c|<δ → t≠c →
      (∀x, g x=t → ¬IsCriticalPointAt nativeModel g x) ∧
      (∀x : P, g (bottom (U:Set P) x)=t →
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : P=>g (bottom (U:Set P) y)) x) ∧
      (∀x : U, g (top (U:Set P) x)=t →
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : U=>g (top (U:Set P) y)) x) := by
  obtain ⟨δ,hδ,hδ1,hgap⟩ := exists_original_morse_punctured_gap D c
  refine ⟨δ,hδ,hδ1,?_⟩
  intro t ht htc
  obtain ⟨hG,hB,hT⟩ := hgap t ht htc
  refine ⟨hG,?_,?_⟩
  · intro x hx
    have heq := original_bottom_restriction_eq D
    rw [heq]
    exact hB x ((congrFun heq x).symm.trans hx)
  · intro x hx
    have heq := original_top_restriction_eq D
    rw [heq]
    exact hT x ((congrFun heq x).symm.trans hx)

end Poincare4D.ActualIsolatedCriticalValueGap
