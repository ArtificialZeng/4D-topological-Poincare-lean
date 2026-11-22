import R3CAssemblyR31

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X × unitInterval,Y)) (K : Set Y)

/-- The compact-parameter upper boundary of the part of each ray in K. -/
structure RayContacts where
  closed : IsClosed K
  meets_pos : ∀ x : X, ∃ t : unitInterval, 0 < (t : ℝ) ∧ f (x,t) ∈ K
  top_out : ∀ x : X, f (x,1) ∉ K

namespace RayContacts
variable {f K} (H : RayContacts f K)

include H in
private theorem exists_max (x : X) :
    ∃ t : unitInterval, f (x,t) ∈ K ∧ ∀ v : unitInterval, f (x,v) ∈ K → (v : ℝ) ≤ (t : ℝ) := by
  let A := (fun t : unitInterval => f (x,t)) ⁻¹' K
  have hA : IsClosed A := H.closed.preimage (f.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨t,_,ht⟩ := H.meets_pos x
  obtain ⟨q,hq,hM⟩ := hA.isCompact.exists_isMaxOn ⟨t,ht⟩ continuous_subtype_val.continuousOn
  exact ⟨q,hq,fun _ ht => hM ht⟩

def stop (x : X) : unitInterval := (H.exists_max x).choose

theorem hit (x : X) : f (x,H.stop x) ∈ K := (H.exists_max x).choose_spec.1

theorem largest {x : X} {t : unitInterval} (ht : f (x,t) ∈ K) : (t : ℝ) ≤ (H.stop x : ℝ) :=
  (H.exists_max x).choose_spec.2 t ht

theorem stop_pos (x : X) : 0 < (H.stop x : ℝ) := by
  obtain ⟨t,hp,ht⟩ := H.meets_pos x
  exact hp.trans_le (H.largest ht)

theorem stop_lt (x : X) : (H.stop x : ℝ) < 1 := by
  apply lt_of_le_of_ne (H.stop x).property.2
  intro h
  have h₁ : H.stop x = 1 := Subtype.ext h
  exact H.top_out x (h₁ ▸ H.hit x)

theorem stop_frontier (x : X) : f (x,H.stop x) ∈ frontier K := by
  refine ⟨subset_closure (H.hit x),?_⟩
  intro hi
  let V := (fun t : unitInterval => f (x,t)) ⁻¹' interior K
  have hV : IsOpen V := isOpen_interior.preimage (f.continuous.comp (continuous_const.prodMk continuous_id))
  have hm : H.stop x ∈ V := hi
  obtain ⟨ε,hε,hr⟩ := Metric.isOpen_iff.mp hV _ hm
  let δ := min (ε/2) ((1-(H.stop x : ℝ))/2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith [H.stop_lt x])
  let s : unitInterval := ⟨(H.stop x : ℝ) + δ,by
    constructor
    · linarith [H.stop_pos x]
    · have hh := min_le_right (ε/2) ((1-(H.stop x : ℝ))/2)
      linarith [H.stop_lt x]⟩
  have hs : s ∈ Metric.ball (H.stop x) ε := by
    change |(H.stop x : ℝ) + δ - (H.stop x : ℝ)| < ε
    rw [add_sub_cancel_left,abs_of_pos hδ]
    have hh := min_le_left (ε/2) ((1-(H.stop x : ℝ))/2)
    linarith
  have hle := H.largest (interior_subset (hr hs : f (x,s) ∈ interior K))
  change (H.stop x : ℝ) + δ ≤ _ at hle
  linarith

/-- A continuous cut results if the last intersection can be approached by
inside points on each ray. This hypothesis is preserved by transverse entry. -/
theorem continuous_stop
    (hin : ∀ (x : X) (ε : ℝ), 0 < ε → ∃ t : unitInterval,
      (H.stop x : ℝ) - ε < (t : ℝ) ∧ f (x,t) ∈ interior K) :
    Continuous H.stop := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := {t : unitInterval | (H.stop x : ℝ) + ε ≤ (t : ℝ)}
  have hB : IsCompact B := (isClosed_le continuous_const continuous_subtype_val).isCompact
  let V := f ⁻¹' Kᶜ
  have hV : IsOpen V := H.closed.isOpen_compl.preimage f.continuous
  have hXV : ({x} : Set X) ×ˢ B ⊆ V := by
    rintro ⟨w,t⟩ ⟨hw,ht⟩
    have e : w = x := hw
    subst w
    intro hK
    have hle := H.largest (x := x) (t := t) hK
    change (H.stop x : ℝ) + ε ≤ (t : ℝ) at ht
    linarith
  obtain ⟨U,W,hU,_,hx,hW,hUW⟩ := generalized_tube_lemma isCompact_singleton hB hV hXV
  obtain ⟨v,hv,hvi⟩ := hin x ε hε
  let U' := (fun w : X => f (w,v)) ⁻¹' interior K
  have hU' : IsOpen U' := isOpen_interior.preimage (f.continuous.comp (continuous_id.prodMk continuous_const))
  filter_upwards [hU.mem_nhds (hx (mem_singleton x)),hU'.mem_nhds (show x ∈ U' from hvi)]
    with w hw hw'
  have hlo := hv.trans_le (H.largest (interior_subset (show f (w,v) ∈ interior K from hw')))
  have hup : (H.stop w : ℝ) < (H.stop x : ℝ) + ε := by
    by_contra hn
    have hstop : H.stop w ∈ B := le_of_not_gt hn
    exact (hUW (show (w,H.stop w) ∈ U ×ˢ W from ⟨hw,hW hstop⟩)) (H.hit w)
  change dist (H.stop w : ℝ) (H.stop x : ℝ) < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hlo,hup]

end RayContacts
end Poincare4D.Row34R31
