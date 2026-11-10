import HoleAnchorProperties

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology Filter
open Poincare4D.BingShrinking.Whitehead
attribute [local instance] Classical.propDecidable

abbrev FlowArgs := Set.Ici (0 : ℝ) × PlaneRegion

def flowRadius (q : FlowArgs) : ℝ :=
  max (kappaInv q.2.val).2.val 2 - min (q.1.val * planarOutward q.2.val) (9 / 2)

def flowCollar (q : FlowArgs) : CollarDomain :=
  ((kappaInv q.2.val).1, ⟨flowRadius q, by
    have hm := le_max_right (kappaInv q.2.val).2.val (2 : ℝ)
    have hn := min_le_right (q.1.val * planarOutward q.2.val) (9 / 2 : ℝ)
    dsimp [flowRadius]
    linarith, by
    have hm : max (kappaInv q.2.val).2.val 2 < 3 := max_lt (kappaInv q.2.val).2.property.2 (by norm_num)
    have hn : 0 ≤ min (q.1.val * planarOutward q.2.val) (9 / 2 : ℝ) :=
      le_min (mul_nonneg q.1.property (planarOutward_nonneg q.2.property)) (by norm_num)
    dsimp [flowRadius]
    linarith⟩)

def planarFlowRaw (q : FlowArgs) : ℝ × ℝ :=
  if q.2.val ∈ truncDisk 2 then q.2.val else kappa (flowCollar q)

theorem planarFlowRaw_of_disk {q : FlowArgs} (hq : q.2.val ∈ truncDisk 2) : planarFlowRaw q = q.2.val := by
  simp [planarFlowRaw, hq]

theorem planarFlowRaw_on_collar {q : FlowArgs} (hq : q.2.val ∈ range kappa) :
    planarFlowRaw q = kappa (flowCollar q) := by
  by_cases hd : q.2.val ∈ truncDisk 2
  · have hm := (disk_iff_inv hq).mp hd
    have ha := planarOutward_of_disk hd
    have hc : flowCollar q = kappaInv q.2.val := by
      apply Prod.ext
      · rfl
      apply Subtype.ext
      change max (kappaInv q.2.val).2.val 2 - min (q.1.val * planarOutward q.2.val) (9 / 2) = _
      rw [ha, mul_zero, max_eq_left hm]
      norm_num
    rw [planarFlowRaw_of_disk hd, hc, kappa_kappaInv hq]
  · exact ite_eq_right hd

theorem continuousAt_flowCollar (q : FlowArgs) (hq : q.2.val ∈ range kappa) : ContinuousAt flowCollar q := by
  have hb : Continuous (fun a : FlowArgs => a.2.val) := continuous_subtype_val.comp continuous_snd
  have hi0 : ContinuousAt kappaInv q.2.val := continuousOn_kappaInv.continuousAt (open_kappa.isOpen_range.mem_nhds hq)
  have hi : ContinuousAt (fun a : FlowArgs => kappaInv a.2.val) q :=
    ContinuousAt.comp' (f := fun a : FlowArgs => a.2.val) hi0 hb.continuousAt
  have hr : ContinuousAt (fun a : FlowArgs => (kappaInv a.2.val).2.val) q :=
    ContinuousAt.comp' (f := fun a : FlowArgs => (kappaInv a.2.val).2) continuous_subtype_val.continuousAt
      (ContinuousAt.comp' (f := fun a : FlowArgs => kappaInv a.2.val) continuous_snd.continuousAt hi)
  have ht : Continuous (fun a : FlowArgs => a.1.val) := continuous_subtype_val.comp continuous_fst
  have ha : Continuous (fun a : FlowArgs => planarOutward a.2.val) := continuous_regionOutward.comp continuous_snd
  have hm : Continuous (fun a : FlowArgs => min (a.1.val * planarOutward a.2.val) (9 / 2 : ℝ)) :=
    (ht.mul ha).min continuous_const
  have hR : ContinuousAt flowRadius q := (hr.max continuousAt_const).sub hm.continuousAt
  apply ContinuousAt.prodMk
  · exact ContinuousAt.comp' (f := fun a : FlowArgs => kappaInv a.2.val) continuous_fst.continuousAt hi
  · apply tendsto_subtype_rng.mpr
    exact hR

theorem continuous_planarFlowRaw : Continuous planarFlowRaw := by
  have hb : Continuous (fun a : FlowArgs => a.2.val) := continuous_subtype_val.comp continuous_snd
  rw [continuous_iff_continuousAt]
  intro q
  rcases q.2.property with hq | hq
  · apply hb.continuousAt.congr
    filter_upwards [(isOpen_interior.preimage hb).mem_nhds hq] with a ha
    exact (planarFlowRaw_of_disk (interior_subset ha)).symm
  · have hk : ContinuousAt (fun a : FlowArgs => kappa (flowCollar a)) q :=
      ContinuousAt.comp' (f := flowCollar) continuous_kappa.continuousAt (continuousAt_flowCollar q hq)
    apply hk.congr
    filter_upwards [(open_kappa.isOpen_range.preimage hb).mem_nhds hq] with a ha
    exact (planarFlowRaw_on_collar ha).symm

theorem planarFlowRaw_mem (q : FlowArgs) : planarFlowRaw q ∈ planarDomain := by
  by_cases hq : q.2.val ∈ truncDisk 2
  · rw [planarFlowRaw_of_disk hq]
    exact disk_subset_planarDomain hq
  · rw [planarFlowRaw, ite_eq_right hq]
    exact Or.inr ⟨flowCollar q, rfl⟩

def planarFlow (q : FlowArgs) : PlaneRegion := ⟨planarFlowRaw q, planarFlowRaw_mem q⟩

theorem continuous_planarFlow : Continuous planarFlow := continuous_planarFlowRaw.subtype_mk _

theorem planarFlowRaw_zero (p : PlaneRegion) : planarFlowRaw (⟨0, by norm_num⟩, p) = planarAnchor p.val := by
  by_cases hd : p.val ∈ truncDisk 2
  · rw [planarFlowRaw_of_disk hd, planarAnchor_of_disk hd]
  · have hc := outside_in_collar p.property hd
    have hr : (kappaInv p.val).2.val < 2 := not_le.mp (mt (disk_iff_inv hc).mpr hd)
    have hf : flowCollar (⟨0, by norm_num⟩, p) = ((kappaInv p.val).1, ⟨2, by norm_num⟩) := by
      apply Prod.ext
      · rfl
      apply Subtype.ext
      change max (kappaInv p.val).2.val 2 - min ((0 : ℝ) * planarOutward p.val) (9 / 2) = 2
      rw [max_eq_right hr.le]
      norm_num
    rw [planarFlowRaw, planarAnchor, ite_eq_right hd, ite_eq_right hd, hf]

theorem planarFlowRaw_one (p : PlaneRegion) (ha : planarOutward p.val < 9 / 2) :
    planarFlowRaw (⟨1, by norm_num⟩, p) = p.val := by
  by_cases hd : p.val ∈ truncDisk 2
  · exact planarFlowRaw_of_disk hd
  · have hc := outside_in_collar p.property hd
    have hr : (kappaInv p.val).2.val < 2 := not_le.mp (mt (disk_iff_inv hc).mpr hd)
    have hf : flowCollar (⟨1, by norm_num⟩, p) = kappaInv p.val := by
      apply Prod.ext
      · rfl
      apply Subtype.ext
      change max (kappaInv p.val).2.val 2 - min ((1 : ℝ) * planarOutward p.val) (9 / 2) = _
      rw [max_eq_right hr.le, one_mul, min_eq_left ha.le, planarOutward, ite_eq_right hd]
      ring
    rw [planarFlowRaw, ite_eq_right hd, hf, kappa_kappaInv hc]

end Poincare4D.IdealDesign.HoleParam
