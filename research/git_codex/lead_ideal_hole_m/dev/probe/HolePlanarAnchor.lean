import HoleCollarSides

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
attribute [local instance] Classical.propDecidable

instance : Nonempty CollarDomain := ⟨(0, ⟨0, by norm_num⟩)⟩

def kappaChart : OpenPartialHomeomorph CollarDomain (ℝ × ℝ) :=
  open_kappa.toOpenPartialHomeomorph kappa

def kappaInv (p : ℝ × ℝ) : CollarDomain := kappaChart.symm p

theorem kappaInv_kappa (p : CollarDomain) : kappaInv (kappa p) = p :=
  open_kappa.toOpenPartialHomeomorph_left_inv kappa

theorem kappa_kappaInv {p : ℝ × ℝ} (hp : p ∈ range kappa) : kappa (kappaInv p) = p :=
  open_kappa.toOpenPartialHomeomorph_right_inv kappa hp

theorem continuousOn_kappaInv : ContinuousOn kappaInv (range kappa) := by
  have ht : kappaChart.target = range kappa := by simp [kappaChart]
  rw [← ht]
  exact kappaChart.continuousOn_symm

theorem kappa_mem_disk (p : CollarDomain) : kappa p ∈ truncDisk 2 ↔ 2 ≤ p.2.val := by
  constructor
  · intro hp
    by_contra h
    exact lowerMap_outside (p.1, ⟨p.2.val, p.2.property.1, lt_of_not_ge h⟩) hp
  · intro hp
    rcases eq_or_lt_of_le hp with he | he
    · have hp' : p = (p.1, ⟨2, by norm_num⟩) := Prod.ext rfl (Subtype.ext he.symm)
      rw [hp', kappa_edge]
      exact truncEdge_subset_truncDisk (by norm_num) le_rfl
        (collarMap_one_mem_truncEdge (by norm_num) le_rfl p.1)
    · exact interior_subset (upperMap_inside (p.1, ⟨p.2.val, he, p.2.property.2⟩))

def planarDomain : Set (ℝ × ℝ) := interior (truncDisk 2) ∪ range kappa

theorem isOpen_planarDomain : IsOpen planarDomain := isOpen_interior.union open_kappa.isOpen_range

theorem disk_subset_planarDomain : truncDisk 2 ⊆ planarDomain := by
  intro p hp
  by_cases hi : p ∈ interior (truncDisk 2)
  · exact Or.inl hi
  · have hf : p ∈ frontier (truncDisk 2) := ⟨subset_closure hp, hi⟩
    rw [frontier_truncDisk (by norm_num : (0 : ℝ) ≤ 2) le_rfl,
      truncEdge_eq (by norm_num : (0 : ℝ) < 2) le_rfl, ← range_innerCircleMap] at hf
    obtain ⟨u, rfl⟩ := hf
    exact Or.inr ⟨(u, ⟨2, by norm_num⟩), kappa_edge u⟩

def collarClamp (p : CollarDomain) : CollarDomain :=
  (p.1, ⟨max p.2.val 2, lt_of_lt_of_le (by norm_num : (-3 : ℝ) < 2) (le_max_right _ _),
    max_lt p.2.property.2 (by norm_num)⟩)

theorem continuous_collarClamp : Continuous collarClamp := by
  apply Continuous.prodMk continuous_fst
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_snd).max continuous_const

def planarAnchor (p : ℝ × ℝ) : ℝ × ℝ :=
  if p ∈ truncDisk 2 then p else kappa ((kappaInv p).1, ⟨2, by norm_num⟩)

def planarOutward (p : ℝ × ℝ) : ℝ := if p ∈ truncDisk 2 then 0 else 2 - (kappaInv p).2.val

theorem planarAnchor_of_disk {p : ℝ × ℝ} (hp : p ∈ truncDisk 2) : planarAnchor p = p := by
  simp [planarAnchor, hp]

theorem planarOutward_of_disk {p : ℝ × ℝ} (hp : p ∈ truncDisk 2) : planarOutward p = 0 := by
  simp [planarOutward, hp]

theorem planarAnchor_on_collar {p : ℝ × ℝ} (hp : p ∈ range kappa) :
    planarAnchor p = kappa (collarClamp (kappaInv p)) := by
  have hm : p ∈ truncDisk 2 ↔ 2 ≤ (kappaInv p).2.val := by
    have hh := kappa_mem_disk (kappaInv p)
    rwa [kappa_kappaInv hp] at hh
  by_cases hd : p ∈ truncDisk 2
  · rw [planarAnchor_of_disk hd]
    have hc : collarClamp (kappaInv p) = kappaInv p := by
      apply Prod.ext
      · rfl
      exact Subtype.ext (max_eq_left (hm.mp hd))
    rw [hc, kappa_kappaInv hp]
  · unfold planarAnchor
    rw [ite_eq_right hd]
    have hc : collarClamp (kappaInv p) = ((kappaInv p).1, ⟨2, by norm_num⟩) := by
      apply Prod.ext
      · rfl
      exact Subtype.ext (max_eq_right (not_le.mp (mt hm.mpr hd)).le)
    rw [hc]

theorem planarOutward_on_collar {p : ℝ × ℝ} (hp : p ∈ range kappa) :
    planarOutward p = max (2 - (kappaInv p).2.val) 0 := by
  have hm : p ∈ truncDisk 2 ↔ 2 ≤ (kappaInv p).2.val := by
    have hh := kappa_mem_disk (kappaInv p)
    rwa [kappa_kappaInv hp] at hh
  by_cases hd : p ∈ truncDisk 2
  · rw [planarOutward_of_disk hd, max_eq_right (sub_nonpos.mpr (hm.mp hd))]
  · unfold planarOutward
    rw [ite_eq_right hd, max_eq_left (sub_nonneg.mpr (not_le.mp (mt hm.mpr hd)).le)]

theorem continuousOn_planarAnchor : ContinuousOn planarAnchor planarDomain := by
  have hC : ContinuousOn planarAnchor (range kappa) :=
    ((continuous_kappa.comp continuous_collarClamp).comp_continuousOn continuousOn_kappaInv).congr
      (fun p hp => planarAnchor_on_collar hp)
  have hD : ContinuousOn planarAnchor (interior (truncDisk 2)) :=
    continuous_id.continuousOn.congr (fun p hp => planarAnchor_of_disk (interior_subset hp))
  intro p hp
  rcases hp with hp | hp
  · exact (hD.continuousAt (isOpen_interior.mem_nhds hp)).continuousWithinAt
  · exact (hC.continuousAt (open_kappa.isOpen_range.mem_nhds hp)).continuousWithinAt

theorem continuousOn_planarOutward : ContinuousOn planarOutward planarDomain := by
  have hr : ContinuousOn (fun p : ℝ × ℝ => 2 - (kappaInv p).2.val) (range kappa) :=
    continuousOn_const.sub (continuous_subtype_val.comp_continuousOn
      (continuous_snd.comp_continuousOn continuousOn_kappaInv))
  have hc : ContinuousOn (fun p : ℝ × ℝ => max (2 - (kappaInv p).2.val) 0) (range kappa) :=
    continuous_max.comp_continuousOn (hr.prodMk continuousOn_const)
  have hC : ContinuousOn planarOutward (range kappa) := hc.congr
    (fun p hp => planarOutward_on_collar hp)
  have hz : ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) (interior (truncDisk 2)) := continuous_const.continuousOn
  have hD : ContinuousOn planarOutward (interior (truncDisk 2)) :=
    hz.congr (fun p hp => planarOutward_of_disk (interior_subset hp))
  intro p hp
  rcases hp with hp | hp
  · exact (hD.continuousAt (isOpen_interior.mem_nhds hp)).continuousWithinAt
  · exact (hC.continuousAt (open_kappa.isOpen_range.mem_nhds hp)).continuousWithinAt

end Poincare4D.IdealDesign.HoleParam
