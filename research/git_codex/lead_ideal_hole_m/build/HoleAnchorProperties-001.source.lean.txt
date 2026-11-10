import HolePlanarAnchor

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
attribute [local instance] Classical.propDecidable

abbrev PlaneRegion := ↥planarDomain

theorem outside_in_collar {p : ℝ × ℝ} (hp : p ∈ planarDomain) (hd : p ∉ truncDisk 2) : p ∈ range kappa := by
  rcases hp with hi | ha
  · exact False.elim (hd (interior_subset hi))
  · exact ha

theorem disk_iff_inv {p : ℝ × ℝ} (hp : p ∈ range kappa) : p ∈ truncDisk 2 ↔ 2 ≤ (kappaInv p).2.val := by
  have h := kappa_mem_disk (kappaInv p)
  rwa [kappa_kappaInv hp] at h

theorem planarAnchor_mem_disk {p : ℝ × ℝ} (_hp : p ∈ planarDomain) : planarAnchor p ∈ truncDisk 2 := by
  by_cases hd : p ∈ truncDisk 2
  · rw [planarAnchor_of_disk hd]
    exact hd
  · rw [planarAnchor, ite_eq_right hd, kappa_edge]
    exact truncEdge_subset_truncDisk (by norm_num) le_rfl
      (collarMap_one_mem_truncEdge (by norm_num) le_rfl _)

theorem planarOutward_pos_of_outside {p : ℝ × ℝ} (hp : p ∈ planarDomain) (hd : p ∉ truncDisk 2) :
    0 < planarOutward p := by
  have hc := outside_in_collar hp hd
  have hh : (kappaInv p).2.val < 2 := not_le.mp (mt (disk_iff_inv hc).mpr hd)
  rw [planarOutward, ite_eq_right hd]
  exact sub_pos.mpr hh

theorem planarOutward_nonneg {p : ℝ × ℝ} (hp : p ∈ planarDomain) : 0 ≤ planarOutward p := by
  by_cases hd : p ∈ truncDisk 2
  · rw [planarOutward_of_disk hd]
  · exact (planarOutward_pos_of_outside hp hd).le

theorem planarOutward_zero_iff {p : ℝ × ℝ} (hp : p ∈ planarDomain) : planarOutward p = 0 ↔ p ∈ truncDisk 2 := by
  constructor
  · intro hz
    by_contra hd
    have hh := planarOutward_pos_of_outside hp hd
    rw [hz] at hh
    exact lt_irrefl _ hh
  · exact planarOutward_of_disk

theorem planarOutward_lt_five {p : ℝ × ℝ} (_hp : p ∈ planarDomain) : planarOutward p < 5 := by
  by_cases hd : p ∈ truncDisk 2
  · rw [planarOutward_of_disk hd]
    norm_num
  · rw [planarOutward, ite_eq_right hd]
    have hh := (kappaInv p).2.property.1
    linarith

theorem planarAnchor_idem {p : ℝ × ℝ} (hp : p ∈ planarDomain) : planarAnchor (planarAnchor p) = planarAnchor p :=
  planarAnchor_of_disk (planarAnchor_mem_disk hp)

theorem continuous_regionAnchor : Continuous (fun p : PlaneRegion => planarAnchor p.val) :=
  continuousOn_planarAnchor.comp_continuous continuous_subtype_val (fun p => p.property)

theorem continuous_regionOutward : Continuous (fun p : PlaneRegion => planarOutward p.val) :=
  continuousOn_planarOutward.comp_continuous continuous_subtype_val (fun p => p.property)

end Poincare4D.IdealDesign.HoleParam
