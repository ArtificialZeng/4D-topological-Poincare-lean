import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3AmbientWhitneyPostcomp4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
A reciprocal stable point-clearance operation. Move one compact
surface off stationary forbidden points, then use the inverse of a
stationary-surface perturbation to move the first surface's designated
points off the stationary cores. All actual already-proved
transversality relations persist, and all changes remain within one
prescribed open ambient support.
-/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff

private lemma stage3_recip_transverse_symm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    {α β : Euc 2 → M} {p q : Euc 2}
    (h : IsManifoldTransverseAt 4 α β p q) : IsManifoldTransverseAt 4 β α q p := by
  intro he
  have ht := h he.symm
  dsimp only [IsManifoldTransverseAt] at ht ⊢
  rw [he,sup_comm]
  exact ht

/-- Simultaneous reciprocal point clearance: the moved compact surface
misses every stationary forbidden point, and every designated point
on the moved surface is disjoint from all stationary compact surfaces.
Only intersections with the designated points need be inside the
chosen open support; the stationary surfaces can extend arbitrarily
outside it. The original transversality relation remains true. -/
theorem stage3_exists_reciprocal_point_clearance
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {α : Euc 2 → M} {KA UA : Set (Euc 2)}
    (hKA : IsCompact KA) (hUA : IsOpen UA) (hKAUA : KA ⊆ UA)
    (hα : ContMDiffOn (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ α UA)
    {B : ℕ} {β : Fin B → Euc 2 → M} {KB UB : Fin B → Set (Euc 2)}
    (hKB : ∀ j, IsCompact (KB j)) (hUB : ∀ j, IsOpen (UB j)) (hKBUB : ∀ j, KB j ⊆ UB j)
    (hβ : ∀ j, ContMDiffOn (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (β j) (UB j))
    (htr : ∀ j, ∀ p ∈ KA, ∀ q ∈ KB j, IsManifoldTransverseAt 4 α (β j) p q)
    {P_stationary P_moving : Set M}
    (hPs : P_stationary.Finite) (hPm : P_moving.Finite)
    (hPm_sub : P_moving ⊆ α '' KA)
    {Ω : Set M} (hΩ : IsOpen Ω)
    (hα_in : ∀ p ∈ KA, α p ∈ P_stationary → α p ∈ Ω)
    (hβ_in : ∀ j, ∀ q ∈ KB j, β j q ∈ P_moving → β j q ∈ Ω) :
    ∃ (C : Set M) (Φ : SmoothDiffeo4D M),
      IsCompact C ∧ C ⊆ Ω ∧ (∀ x, x ∉ C → Φ x = x) ∧
      (∀ j, ∀ p ∈ KA, ∀ q ∈ KB j, IsManifoldTransverseAt 4 (Φ ∘ α) (β j) p q) ∧
      (∀ p ∈ KA, Φ (α p) ∉ P_stationary) ∧
      (∀ j, ∀ q ∈ KB j, β j q ∉ Φ '' P_moving) := by
  classical
  let Ps₁ := P_stationary ∩ Ω
  have hPs₁ : Ps₁.Finite := hPs.subset Set.inter_subset_left
  obtain ⟨C₁,φ,hC₁,hC₁Ω,hφfix,htr₁,havoid₁⟩ :=
    stage3_exists_transverse_preserving_diffeo_avoid_points
      (A := 1) (α := fun _ => α) (KA := fun _ => KA) (UA := fun _ => UA)
      (fun _ => hKA) (fun _ => hUA) (fun _ => hKAUA) (fun _ => hα)
      hKB hUB hKBUB hβ (fun _ j => htr j) hPs₁ hΩ Set.inter_subset_right
  have hAvoid₁ (p : Euc 2) (hp : p ∈ KA) : φ (α p) ∉ P_stationary := by
    intro hPsφ
    apply havoid₁ 0 p hp
    refine ⟨hPsφ,?_⟩
    rcases φ.pointwise_support hφfix (α p) with he | hs
    · rw [he]
      exact hα_in p hp (he ▸ hPsφ)
    · exact hC₁Ω hs.2
  let α₁ := φ ∘ α
  have hα₁ : ContMDiffOn (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ α₁ UA :=
    φ.contMDiff_fwd.comp_contMDiffOn hα
  let Pm₁ := φ '' P_moving
  have hPm₁ : Pm₁.Finite := hPm.image _
  have hPm₁_disj : Disjoint Pm₁ P_stationary := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,hp,rfl⟩ := hPm_sub hx
    exact hAvoid₁ p hp
  let Ω₂ := Ω ∩ P_stationaryᶜ
  have hΩ₂ : IsOpen Ω₂ := hΩ.inter hPs.isClosed.isOpen_compl
  have hβ_in₂ (j : Fin B) (q : Euc 2) (hq : q ∈ KB j)
      (hm : β j q ∈ Pm₁) : β j q ∈ Ω₂ := by
    refine ⟨?_,Set.disjoint_left.mp hPm₁_disj hm⟩
    obtain ⟨x,hx,he⟩ := hm
    rcases φ.pointwise_support hφfix x with he' | hs
    · have heq : x = β j q := he'.symm.trans he
      exact hβ_in j q hq (heq ▸ hx)
    · rw [← he]
      exact hC₁Ω hs.2
  let Pm₂ := Pm₁ ∩ Ω₂
  have hPm₂ : Pm₂.Finite := hPm₁.subset Set.inter_subset_left
  obtain ⟨C₂,ψ,hC₂,hC₂Ω,hψfix,htr₂,havoid₂⟩ :=
    stage3_exists_transverse_preserving_diffeo_avoid_points
      (α := β) (KA := KB) (UA := UB)
      hKB hUB hKBUB hβ
      (B := 1) (β := fun _ => α₁) (KB := fun _ => KA) (UB := fun _ => UA)
      (fun _ => hKA) (fun _ => hUA) (fun _ => hKAUA) (fun _ => hα₁)
      (fun j _ q hq p hp => stage3_recip_transverse_symm (htr₁ 0 j p hp q hq))
      hPm₂ hΩ₂ Set.inter_subset_right
  have hAvoid₂ (j : Fin B) (q : Euc 2) (hq : q ∈ KB j) :
      ψ (β j q) ∉ Pm₁ := by
    intro hm
    apply havoid₂ j q hq
    refine ⟨hm,?_⟩
    rcases ψ.pointwise_support hψfix (β j q) with he | hs
    · rw [he]
      exact hβ_in₂ j q hq (he ▸ hm)
    · exact hC₂Ω hs.2
  let Φ := φ.trans ψ.symm
  have hψ_fixPs (x : M) (hx : x ∈ P_stationary) : ψ x = x :=
    hψfix x (fun hC => (hC₂Ω hC).2 hx)
  have hψinv_fix (x : M) (hx : x ∉ C₂) : ψ.symm x = x := by
    change ψ.toHomeomorph.symm x = x
    calc ψ.toHomeomorph.symm x = ψ.toHomeomorph.symm (ψ x) := by rw [hψfix x hx]
      _ = x := ψ.toHomeomorph.symm_apply_apply x
  refine ⟨C₁∪C₂,Φ,hC₁.union hC₂,union_subset hC₁Ω (hC₂Ω.trans Set.inter_subset_left),?_,?_,?_,?_⟩
  · intro x hx
    change ψ.symm (φ x) = x
    rw [hφfix x (fun h => hx (Or.inl h)),hψinv_fix x (fun h => hx (Or.inr h))]
  · intro j p hp q hq
    have ht := stage3_recip_transverse_symm (htr₂ j 0 q hq p hp)
    have hαat := hα₁.contMDiffAt (hUA.mem_nhds (hKAUA hp))
    have hβat : ContMDiffAt (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (ψ ∘ β j) q :=
      ψ.contMDiff_fwd.contMDiffAt.comp q
        ((hβ j).contMDiffAt ((hUB j).mem_nhds (hKBUB j hq)))
    have ht' := isManifoldTransverseAt_comp_diffeo
      ψ.contMDiff_bwd ψ.contMDiff_fwd hαat hβat ht
    have he1 : (ψ.toHomeomorph.symm : M → M) ∘ α₁ = Φ ∘ α := rfl
    have he2 : (ψ.toHomeomorph.symm : M → M) ∘ (ψ ∘ β j) = β j := by
      funext z
      exact ψ.toHomeomorph.symm_apply_apply (β j z)
    rwa [he1,he2] at ht'
  · intro p hp hx
    apply hAvoid₁ p hp
    have he := hψ_fixPs _ hx
    change ψ (ψ.symm (φ (α p))) = ψ.symm (φ (α p)) at he
    change ψ.toHomeomorph (ψ.toHomeomorph.symm (φ (α p))) = _ at he
    rw [ψ.toHomeomorph.apply_symm_apply] at he
    rw [he]
    exact hx
  · intro j q hq hx
    obtain ⟨x,hx,he⟩ := hx
    apply hAvoid₂ j q hq
    refine ⟨x,hx,?_⟩
    have he' := congrArg ψ he
    change ψ.toHomeomorph (ψ.toHomeomorph.symm (φ x)) = _ at he'
    rw [ψ.toHomeomorph.apply_symm_apply] at he'
    exact he'

#print axioms stage3_exists_reciprocal_point_clearance

end Poincare4DModern.Core
