import TwoCommonCriticalDeep
import AllStrataCriticalValues

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.TwoCommonCriticalAttachments
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles HCAllStrataCriticalValueContract
open NativeRegularSlabProduct OrderedInteriorSlabs

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
  (F : JointFamily U g f₀ f₁ u v N)

/-- Actual all-three-stratum critical values remain in the original slab. -/
theorem allCriticalValue_mem_slab (c : ℝ) (hc : c∈allCriticalValues F) : c∈Icc u v := by
  rcases (exact_membership_checkpoint F c).mp hc with
    ⟨x,hx,-,he⟩|⟨x,hx,-,he⟩|⟨x,hx,-,he⟩ <;> exact he ▸ hx

/-- Adjacency is taken in the finite union of ALL three original value sets.
The actual open gap consequently excludes g, bottom and top critical points.
No whole-interval endpoint regularity is substituted for the missing proof. -/
theorem all_strata_gap_regular {c₁ c₂ l r : ℝ}
    (hc₁ : c₁∈allCriticalValues F) (hc₂ : c₂∈allCriticalValues F)
    (hadj : ∀d∈allCriticalValues F, d≤c₁ ∨ c₂≤d)
    (hl : c₁<l) (hr : r<c₂) :
    (∀x, g x∈Icc l r → ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x) ∧
    (∀x, f₀ x∈Icc l r → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x) ∧
    (∀x, f₁ x∈Icc l r → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) := by
  have hs₁ := allCriticalValue_mem_slab F c₁ hc₁
  have hs₂ := allCriticalValue_mem_slab F c₂ hc₂
  have hsub : Icc l r⊆Icc u v := by intro d hd; exact ⟨hs₁.1.trans (hl.le.trans hd.1),(hd.2.trans hr.le).trans hs₂.2⟩
  have hnone (d : ℝ) (hd : d∈allCriticalValues F) (hb : d∈Icc l r) : False := by
    rcases hadj d hd with hd|hd <;> linarith [hb.1,hb.2]
  refine ⟨?_,?_,?_⟩
  · intro x hx hcrit
    exact hnone (g x) ((exact_membership_checkpoint F (g x)).mpr (Or.inl ⟨x,hsub hx,hcrit,rfl⟩)) hx
  · intro x hx hcrit
    exact hnone (f₀ x) ((exact_membership_checkpoint F (f₀ x)).mpr (Or.inr (Or.inl ⟨x,hsub hx,hcrit,rfl⟩))) hx
  · intro x hx hcrit
    exact hnone (f₁ x) ((exact_membership_checkpoint F (f₁ x)).mpr (Or.inr (Or.inr ⟨x,hsub hx,hcrit,rfl⟩))) hx

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.isManifold_capped

/-- The existing actual regular-product supplier is instantiated only on the
newly proved all-strata-regular gap. Its whole-sublevel flow transport is an
output, not an extra homeomorphism or an interior-only replacement gap. -/
theorem exists_all_strata_gap_transport
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hproducts : HasAllNativeRegularSlabProducts U g f₀ f₁)
    {c₁ c₂ l r : ℝ} (hc₁ : c₁∈allCriticalValues F) (hc₂ : c₂∈allCriticalValues F)
    (hadj : ∀d∈allCriticalValues F, d≤c₁ ∨ c₂≤d)
    (hl : c₁<l) (hr : r<c₂) (hlr : l<r) :
    Nonempty (RegularTransport U g l r) := by
  obtain ⟨hgi,hbi,hti⟩ := all_strata_gap_regular F hc₁ hc₂ hadj hl hr
  exact exists_regular_transport U g l r hg hlr (hproducts l r hlr hgi hbi hti)

end Poincare4D.TwoCommonCriticalAttachments
