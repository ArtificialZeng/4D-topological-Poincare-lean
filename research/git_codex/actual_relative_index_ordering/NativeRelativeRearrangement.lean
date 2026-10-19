import ActualCompactMorseSlab
import ActualNativeRegularGap

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRelativeIndexOrdering
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Same original W, NEW explicitly constructed function. It need not equal
old g: a genuine ordering construction must be allowed to change g. -/
def relativeFormula (g μ : CappedCylinder (U:Set P)→ℝ) (ρ : ℝ→ℝ) :
    CappedCylinder (U:Set P)→ℝ := fun x=>g x+μ x*(ρ (g x)-g x)

theorem relativeFormula_smooth (D : OriginalMorseData U g f₀ f₁)
    (μ : CappedCylinder (U:Set P)→ℝ) (hμ : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ μ)
    (ρ : ℝ→ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (relativeFormula g μ ρ) :=
  D.smooth.add (hμ.mul (((hρ.contMDiff).comp D.smooth).sub D.smooth))

omit [ChartedSpace Euclidean4 P] in
/-- Actual strip preservation is algebraic and has NO Boundaryless premise.
This does not assert that the new function remains Morse or ordered. -/
theorem relativeFormula_modifiedWithin (μ : CappedCylinder (U:Set P)→ℝ)
    (ρ : ℝ→ℝ) {a b : ℝ} (hμ : ∀x, μ x∈Icc 0 1)
    (hρid : ∀t, t∉Ioo a b → ρ t=t) (hρmaps : MapsTo ρ (Ioo a b) (Ioo a b)) :
    ModifiedWithin g a b (relativeFormula g μ ρ) := by
  constructor
  · intro x hx
    simp only [relativeFormula,hρid (g x) hx,sub_self,mul_zero,add_zero]
  · intro x hx
    simpa only [relativeFormula,smul_eq_mul] using
      (convex_Ioo a b).add_smul_sub_mem hx (hρmaps hx) (hμ x)

omit [ChartedSpace Euclidean4 P] in
theorem relativeFormula_eqOn (μ : CappedCylinder (U:Set P)→ℝ)
    (ρ : ℝ→ℝ) (C : Set (CappedCylinder (U:Set P))) (hμ : ∀x∈C, μ x=0) :
    EqOn (relativeFormula g μ ρ) g C := by
  intro x hx
  simp only [relativeFormula,hμ x hx,zero_mul,add_zero]

/-- Both original physical-end neighborhood formulas survive when the
special cutoff really vanishes there. The reference Swap-specific
trajectory cutoff is not produced here; arbitrary local bump shifts
are NOT required to be invariant under an entire flow. -/
theorem relativeFormula_original_end_formulas (D : OriginalMorseData U g f₀ f₁)
    (μ : CappedCylinder (U:Set P)→ℝ) (ρ : ℝ→ℝ)
    (hμ : ∀x∈D.bottom_neighborhood ∪ D.top_neighborhood, μ x=0) :
    EqOn (relativeFormula g μ ρ) (fun z=>f₀ z.val.1+(z.val.2:ℝ)) D.bottom_neighborhood ∧
    EqOn (relativeFormula g μ ρ)
      (fun z=>if hp:z.val.1∈U then f₁ ⟨z.val.1,hp⟩+(1-(z.val.2:ℝ)) else 0)
      D.top_neighborhood ∧
    (∀x : P, relativeFormula g μ ρ (bottom (U:Set P) x)=f₀ x) ∧
    (∀x : U, relativeFormula g μ ρ (top (U:Set P) x)=f₁ x) := by
  have hb : EqOn (relativeFormula g μ ρ) g D.bottom_neighborhood :=
    relativeFormula_eqOn μ ρ _ (fun x hx=>hμ x (Or.inl hx))
  have ht : EqOn (relativeFormula g μ ρ) g D.top_neighborhood :=
    relativeFormula_eqOn μ ρ _ (fun x hx=>hμ x (Or.inr hx))
  refine ⟨hb.trans D.bottom_form,ht.trans D.top_form,?_,?_⟩
  · intro x
    rw [hb (D.bottom_in ⟨x,rfl⟩)]
    exact congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq D) x
  · intro x
    rw [ht (D.top_in ⟨x,rfl⟩)]
    exact congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq D) x

omit [ChartedSpace Euclidean4 P] in
/-- An actual neutral resident: the conditional algebra engine is nonempty,
but this identity does NOT solve any inverted critical ordering. -/
theorem relativeFormula_zero (ρ : ℝ→ℝ) : relativeFormula g (fun _=>0) ρ=g := by
  funext x
  simp only [relativeFormula,zero_mul,add_zero]

end Poincare4D.ActualRelativeIndexOrdering
