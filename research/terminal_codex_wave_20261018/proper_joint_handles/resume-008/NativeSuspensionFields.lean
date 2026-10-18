import NativeComparisonRates
import NativeCompactCutoffs

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeComparisonTransport

/-- Assemble a genuine field on the actual product model from a proved
horizontal lift and two smooth coefficients. No product flow is assumed. -/
theorem suspension_field_smooth
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
    (V : (z:X×ℝ)→TangentSpace I z.1)
    (hV : ContMDiff (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun z=>(⟨z,(V z,0)⟩ : TangentBundle (I.prod 𝓘(ℝ,ℝ)) (X×ℝ))))
    (α β : X×ℝ→ℝ)
    (hα : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ α)
    (hβ : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ β) :
    ContMDiff (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun z=>(⟨z,(α z • V z,β z)⟩ : TangentBundle (I.prod 𝓘(ℝ,ℝ)) (X×ℝ))) := by
  have hspace : ContMDiff (I.prod 𝓘(ℝ,ℝ)) I.tangent ∞
      (fun z=>(⟨z.1,α z • V z⟩ : TangentBundle I X)) :=
    ((contMDiff_equivTangentBundleProd (I:=I) (I':=𝓘(ℝ,ℝ)) (n:=∞)).comp
      (hα.smul_section hV)).fst
  have htime : ContMDiff (I.prod 𝓘(ℝ,ℝ)) (𝓘(ℝ,ℝ)).tangent ∞
      (fun z=>(⟨z.2,β z⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) := by
    intro z
    rw [Bundle.contMDiffAt_totalSpace]
    constructor
    · exact contMDiffAt_snd
    · exact (hβ z).congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y=>by simp))
  exact (contMDiff_equivTangentBundleProd_symm (I:=I) (I':=𝓘(ℝ,ℝ)) (n:=∞)).comp
    (hspace.prodMk htime)

/-- Compact spatial and temporal cutoffs give a compact suspension, even
when the underlying W is noncompact. -/
theorem suspension_support_compact
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [T2Space X]
    (V : X×ℝ→E) (A χ ρ : X×ℝ→ℝ)
    (hχ : IsCompact (tsupport χ)) (hρ : IsCompact (tsupport ρ)) :
    IsCompact (tsupport (fun z:X×ℝ=>(χ z • (A z • V z),ρ z*temporalCutoff z.2))) := by
  apply (hχ.union hρ).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ ((isClosed_tsupport χ).union (isClosed_tsupport ρ))
  intro z hz
  by_contra h
  have hx : χ z=0 := image_eq_zero_of_notMem_tsupport (fun hx=>h (Or.inl hx))
  have hr : ρ z=0 := image_eq_zero_of_notMem_tsupport (fun hr=>h (Or.inr hr))
  exact hz (by simp [hx,hr])
end Poincare4D.NativeComparisonTransport
