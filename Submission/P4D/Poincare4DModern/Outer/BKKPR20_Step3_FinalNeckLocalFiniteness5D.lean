import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_CollarNeighborhoods5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeModel5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Local finiteness of the final attached framed spheres from finite
incident copies of duals and the guide-tube families. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

theorem step3_locallyFinite_union
    {M : Type*} [TopologicalSpace M] {χ : Type*} {A B : χ → Set M}
    (hA : LocallyFinite A) (hB : LocallyFinite B) :
    LocallyFinite (fun k => A k ∪ B k) := by
  intro x
  obtain ⟨U,hU,hUf⟩ := hA x
  obtain ⟨V,hV,hVf⟩ := hB x
  refine ⟨U ∩ V,inter_mem hU hV,(hUf.union hVf).subset ?_⟩
  rintro k ⟨y,hy,hyUV⟩
  rcases hy with hy | hy
  · exact Or.inl ⟨y,hy,hyUV.1⟩
  · exact Or.inr ⟨y,hy,hyUV.2⟩

/-- A compact locally finite raw geometric carrier family can be enlarged
to open neighborhoods with compact locally finite closures. Perturbations
and finite parallel-copy families supported in these neighborhoods therefore
remain locally finite. -/
theorem exists_step3_local_perturbation_carriers
    {M : Type*} [MetricSpace M] [LocallyCompactSpace M] {χ : Type*}
    (K : χ → Set M) (hc : ∀ k, IsCompact (K k)) (hlf : LocallyFinite K) :
    ∃ U : χ → Set M, (∀ k, IsOpen (U k)) ∧ (∀ k, K k ⊆ U k) ∧
      (∀ k, IsCompact (closure (U k))) ∧ LocallyFinite (fun k => closure (U k)) := by
  classical
  obtain ⟨W,hWo,hKW,hWlf⟩ := exists_locallyFinite_open_expansion K hlf
  have h : ∀ k, ∃ U, IsOpen U ∧ K k ⊆ U ∧ closure U ⊆ W k ∧ IsCompact (closure U) :=
    fun k => exists_open_between_and_isCompact_closure (hc k) (hWo k) (hKW k)
  choose U hUo hKU hUW hUc using h
  exact ⟨U,hUo,hKU,hUc,hWlf.subset hUW⟩

/-- The final framed double tube contains no geometric part beyond the
original L framing, the chosen partner G framing, and the two actual
neck chart images. Thus local finiteness is a direct consequence of
local finiteness of the guide carriers and finite incidence for copies. -/
theorem step3_smoothDoubleTube_final_framing_locallyFinite
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {χ : Type} {K : Set M}
    (L G : χ → AnnularCInfFramedSphere M K)
    (v₁ v₂ : χ → Euc 2) (r₀ : χ → ℝ) (hr₀ : ∀ k, 0 < r₀ k)
    (hb₁ : ∀ k, ‖v₁ k‖ + r₀ k ≤ 1) (hb₂ : ∀ k, ‖v₂ k‖ + r₀ k ≤ 1)
    (N : ∀ k, SmoothDoubleTubeNeckData (L k) (G k) (v₁ k) (v₂ k)
      (r₀ k) (hr₀ k) (hb₁ k) (hb₂ k))
    (hL : LocallyFinite (fun k => Set.range (L k).framing))
    (hG : LocallyFinite (fun k => Set.range (G k).framing))
    (K₁ K₂ : χ → Set M)
    (hK₁ : LocallyFinite K₁) (hK₂ : LocallyFinite K₂)
    (h₁ : ∀ k, (N k).ψ₁ '' (neckModelMapZ (1 / 2) (N k).ε₁ ''
      {p : Euc 3 × Euc 2 | p.1 ∈ SphereS2 ∧ |p.1 2 - 1 / 2| ≤ 1 / 8 ∧
        p.2 ∈ Metric.closedBall 0 1}) ⊆ K₁ k)
    (h₂ : ∀ k, (N k).ψ₂ '' (neckModelMapZ (-1 / 2) (N k).ε₂ ''
      {p : Euc 3 × Euc 2 | p.1 ∈ SphereS2 ∧ |p.1 2 + 1 / 2| ≤ 1 / 8 ∧
        p.2 ∈ Metric.closedBall 0 1}) ⊆ K₂ k) :
    LocallyFinite (fun k => Set.range (N k).toAnnularCInfFramedSphere.framing) := by
  apply (step3_locallyFinite_union (step3_locallyFinite_union
    (step3_locallyFinite_union hL hG) hK₁) hK₂).subset
  intro k x hx
  rcases (N k).range_framing_subset hx with ((hL' | hG') | h₁') | h₂'
  · exact Or.inl (Or.inl (Or.inl hL'))
  · exact Or.inl (Or.inl (Or.inr hG'))
  · exact Or.inl (Or.inr (h₁ k h₁'))
  · exact Or.inr (h₂ k h₂')

#print axioms step3_locallyFinite_union
#print axioms exists_step3_local_perturbation_carriers
#print axioms step3_smoothDoubleTube_final_framing_locallyFinite

end Poincare4DModern.Outer
