import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_34_NormalFitAllRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_26_RichInnerCapRooms4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1400000

noncomputable section
noncomputable section
namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- A buffered band provides an exact finite-width outer seam on the
cut inner cap. Simultaneous normal fitting takes place *before* the
radial restriction, retaining the original outer formula. The output
also records the fixed collar region for any room-localized deformation. -/
theorem cdxUltra3A_fit_cut_on_buffer
    {K : Set M} {A H : Type} {b : A → FramedDiskBoundary M K}
    (C : ∀ a, SmoothCap4D (b a))
    (hCinj : ∀ a, Injective (C a).disc.framing)
    (hCpw : Pairwise fun a c => Disjoint (range (C a).disc.framing) (range (C c).disc.framing))
    (hClf : LocallyFinite fun a => range (C a).disc.framing)
    (s t : A → ℝ) (hs : ∀ a, 0 < s a) (hst : ∀ a, s a < t a) (ht : ∀ a, t a < 1)
    (U R : H → Set M) (hRo : ∀ h, IsOpen (R h))
    (hRlf : LocallyFinite R) (hUR : ∀ h, closure (U h) ⊆ R h)
    (hBuffer : ∀ a h, Disjoint ((C a).disc.framing ''
      {p : StandardHandle | s a ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ t a}) (closure (R h))) :
    ∃ (ρ : A → ℝ) (bᵢ : A → FramedDiskBoundary M K) (I : ∀ a, SmoothCap4D (bᵢ a)),
      (∀ a, 0 < ρ a ∧ ρ a ≤ 1) ∧
      (∀ a p, (I a).disc.framing p = (C a).disc.extMap
        (euc2ProdToEuc4 (t a • p.1.1,ρ a • p.2.1))) ∧
      (∀ a, range (I a).disc.framing ⊆ range (C a).disc.framing) ∧
      (∀ a, Injective (I a).disc.framing) ∧
      Pairwise (fun a c => Disjoint (range (I a).disc.framing) (range (I c).disc.framing)) ∧
      LocallyFinite (fun a => range (I a).disc.framing) ∧
      (∀ a h u, (I a).disc.core u ∈ U h → ∀ v : ClosedD2, (I a).disc.framing (u,v) ∈ R h) ∧
      (∀ a p, s a / t a ≤ ‖p.1.1‖ →
        (I a).disc.framing p ∈ (C a).disc.framing ''
          {p : StandardHandle | s a ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ t a}) ∧
      (∀ a h p, s a / t a ≤ ‖p.1.1‖ → (I a).disc.framing p ∉ closure (R h)) ∧
      (let O := (⋃ h, closure (R h))ᶜ
       IsOpen O ∧ (∀ a, range (bᵢ a).map ⊆ O) ∧ (∀ h, Disjoint (closure O) (R h))) := by
  classical
  have ht0 (a : A) : 0 < t a := (hs a).trans (hst a)
  have hFit (a : A) := cdxS2P2_normal_fit_all_rooms (C a) (hCinj a) U R hRo hRlf hUR
    (η := 1) zero_lt_one
  choose ρ b' C' hρ0 hρ1 _ hExt hFr hC hSub hInj hF using hFit
  have hCut (a : A) := fplus_smoothCap_restrict_inner_disc (C' a) (hInj a) (ht0 a) (ht a)
  choose bᵢ I _ hIext hIfr hIinj hIrng _ using hCut
  let radial (a : A) (u : ClosedD2) : ClosedD2 :=
    ⟨t a • u.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (ht0 a).le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp u.2) (ht0 a).le).trans
        (by rw [mul_one]; exact (ht a).le))⟩
  let normal (a : A) (v : ClosedD2) : ClosedD2 :=
    ⟨ρ a • v.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (hρ0 a).le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.2) (hρ0 a).le).trans
        (by rw [mul_one]; exact hρ1 a))⟩
  have hIRad (a : A) (p : StandardHandle) :
      (I a).disc.framing p = (C' a).disc.framing (radial a p.1,p.2) := by
    rw [hIfr,← (C' a).disc.extMap_eq]
    simp [affDisc4D,handleToEuc4,radial]
  have hIFr (a : A) (p : StandardHandle) :
      (I a).disc.framing p = (C a).disc.extMap (euc2ProdToEuc4 (t a • p.1.1,ρ a • p.2.1)) := by
    rw [hIRad,hFr]
  have hIF (a : A) (p : StandardHandle) :
      (I a).disc.framing p = (C a).disc.framing (radial a p.1,normal a p.2) := by
    rw [hIFr,← (C a).disc.extMap_eq]; rfl
  have hISub (a : A) : range (I a).disc.framing ⊆ range (C a).disc.framing := by
    rintro _ ⟨p,rfl⟩; exact ⟨_,(hIF a p).symm⟩
  have hBand (a : A) (p : StandardHandle) (hp : s a / t a ≤ ‖p.1.1‖) :
      (I a).disc.framing p ∈ (C a).disc.framing ''
        {p : StandardHandle | s a ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ t a} := by
    let q : StandardHandle := (radial a p.1,normal a p.2)
    have hq : ‖q.1.1‖ = t a * ‖p.1.1‖ := by
      change ‖t a • p.1.1‖ = _; rw [norm_smul,Real.norm_of_nonneg (ht0 a).le]
    have hqs : s a ≤ ‖q.1.1‖ := by
      rw [hq,mul_comm]; exact (div_le_iff₀ (ht0 a)).mp hp
    have hqt : ‖q.1.1‖ ≤ t a := by
      rw [hq]; exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2)
        (ht0 a).le).trans (by rw [mul_one])
    exact ⟨q,⟨hqs,hqt⟩,(hIF a p).symm⟩
  have hSh (a : A) (h : H) (p : StandardHandle) (hp : s a / t a ≤ ‖p.1.1‖) :
      (I a).disc.framing p ∉ closure (R h) :=
    fun hx => disjoint_left.mp (hBuffer a h) (hBand a p hp) hx
  let O := (⋃ h, closure (R h))ᶜ
  have hOo : IsOpen O := hRlf.closure.isClosed_iUnion (fun _ => isClosed_closure) |>.isOpen_compl
  refine ⟨ρ,bᵢ,I,fun a => ⟨hρ0 a,hρ1 a⟩,hIFr,hISub,hIinj,
    fun a c hn => (hCpw hn).mono (hISub a) (hISub c),hClf.subset hISub,?_,hBand,hSh,hOo,?_,?_⟩
  · intro a h u hu v
    rw [hIRad]
    exact hF a h (radial a u) ((hIRad a (u,⟨0,mem_closedBall_self zero_le_one⟩)) ▸ hu) v
  · intro a
    rintro _ ⟨p,rfl⟩
    rw [← (I a).disc.agrees_boundary p]
    intro hx
    obtain ⟨h,hh⟩ := mem_iUnion.mp hx
    have hp : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    exact hSh a h p.1 (by rw [hp,div_le_iff₀ (ht0 a),one_mul]; exact (hst a).le) hh
  · intro h
    have hSubO : O ⊆ (R h)ᶜ := by
      intro x hx hr
      exact hx (mem_iUnion.mpr ⟨h,subset_closure hr⟩)
    exact disjoint_left.mpr fun _ hx hr =>
      (closure_minimal hSubO (hRo h).isClosed_compl hx) hr

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_fit_cut_on_buffer
