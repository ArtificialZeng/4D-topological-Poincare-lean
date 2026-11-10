import HoleBundleCone
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

abbrev ClosedCollarParams := Real.Angle × Set.Icc (-2 : ℝ) 2

def diskRegionMap (p : truncDisk 2) : PlaneRegion := ⟨p.val, disk_subset_planarDomain p.property⟩
def collarRegionMap (p : ClosedCollarParams) : PlaneRegion :=
  ⟨kappa (p.1, ⟨p.2.val, lt_of_lt_of_le (by norm_num) p.2.property.1,
    lt_of_le_of_lt p.2.property.2 (by norm_num)⟩), Or.inr ⟨_, rfl⟩⟩

theorem continuous_diskRegionMap : Continuous diskRegionMap := continuous_subtype_val.subtype_mk _

theorem continuous_collarRegionMap : Continuous collarRegionMap := by
  apply Continuous.subtype_mk
  apply continuous_kappa.comp
  apply Continuous.prodMk continuous_fst
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp continuous_snd

def compactPlanarCore : Set PlaneRegion := range diskRegionMap ∪ range collarRegionMap

theorem compact_compactPlanarCore : IsCompact compactPlanarCore := by
  let : CompactSpace (truncDisk 2) := isCompact_iff_compactSpace.mp (isCompact_truncDisk (by norm_num : (0 : ℝ) ≤ 2) le_rfl)
  let : CompactSpace (Set.Icc (-2 : ℝ) 2) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (isCompact_range continuous_diskRegionMap).union (isCompact_range continuous_collarRegionMap)

theorem plane_mem_compactCore {p : PlaneRegion} (ha : planarOutward p.val ≤ 4) : p ∈ compactPlanarCore := by
  by_cases hd : p.val ∈ truncDisk 2
  · exact Or.inl ⟨⟨p.val, hd⟩, rfl⟩
  · have hc := outside_in_collar p.property hd
    have hr : (kappaInv p.val).2.val < 2 := not_le.mp (mt (disk_iff_inv hc).mpr hd)
    have hlo : -2 ≤ (kappaInv p.val).2.val := by
      rw [planarOutward, ite_eq_right hd] at ha
      linarith
    right
    refine ⟨((kappaInv p.val).1, ⟨(kappaInv p.val).2.val, hlo, hr.le⟩), ?_⟩
    apply Subtype.ext
    exact kappa_kappaInv hc

theorem compact_radius_le_one {H : ℝ × ℝ → ℝ} (hH : Continuous H) {j : ℝ} (hj : 0 < j) :
    IsCompact {b : Bundle | bundleRadius H j b ≤ 1} := by
  obtain ⟨M, hM⟩ := (isCompact_truncDisk (by norm_num : (0 : ℝ) ≤ 2) le_rfl).exists_bound_of_continuousOn hH.continuousOn
  let L := max M 0 + j
  have hK : IsCompact (compactPlanarCore ×ˢ (Icc (-L) L ×ˢ Icc (-(1 / 8 : ℝ)) (1 / 8))) :=
    compact_compactPlanarCore.prod (isCompact_Icc.prod isCompact_Icc)
  refine hK.of_isClosed_subset (isClosed_le (continuous_bundleRadius hH j) continuous_const) ?_
  intro b hb
  change bundleRadius H j b ≤ 1 at hb
  have ha : planarOutward b.1.val ≤ 4 := (outward_le_bundleRadius H j b).trans (by linarith)
  have hp := plane_mem_compactCore ha
  have hnormal : |b.2.2| ≤ 1 / 8 := by
    have hn := normal_le_bundleRadius H j b
    rw [abs_mul, abs_of_pos (normalScale_pos b)] at hn
    have hm := mul_nonneg (sub_nonneg.mpr (normalScale_ge b)) (abs_nonneg b.2.2)
    nlinarith
  have hanchor : |anchorHeight H b| ≤ max M 0 := by
    have hh := hM (planarAnchor b.1.val) (planarAnchor_mem_disk b.1.property)
    have hh' : |anchorHeight H b| ≤ M := by simpa [anchorHeight, Real.norm_eq_abs] using hh
    exact hh'.trans (le_max_left _ _)
  have hheight : |b.2.1| ≤ L := by
    have hh := height_le_bundleRadius H hj b
    have hm := mul_le_mul_of_nonneg_left hb hj.le
    have ht := abs_add_le (b.2.1 - anchorHeight H b) (anchorHeight H b)
    rw [sub_add_cancel] at ht
    dsimp [L]
    linarith
  exact ⟨hp, abs_le.mp hheight, abs_le.mp hnormal⟩

theorem compact_bundleBase {H : ℝ × ℝ → ℝ} (hH : Continuous H) {j : ℝ} (hj : 0 < j) :
    IsCompact {b : Bundle | bundleRadius H j b = 1} :=
  (compact_radius_le_one hH hj).of_isClosed_subset (isClosed_eq (continuous_bundleRadius hH j) continuous_const)
    (fun _ h => h.le)

/-- The radius approaches zero uniformly towards the whole disk. -/
theorem exists_small_radius_in_neighbourhood {H : ℝ × ℝ → ℝ} (hH : Continuous H) {j : ℝ} (hj : 0 < j)
    {U : Set Bundle} (hU : IsOpen U) (hzero : {b : Bundle | bundleRadius H j b = 0} ⊆ U) :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧ ∀ b : Bundle, bundleRadius H j b < eps → b ∈ U := by
  let K : Set Bundle := {b | bundleRadius H j b ≤ 1} ∩ Uᶜ
  have hK : IsCompact K := (compact_radius_le_one hH hj).of_isClosed_subset
    ((isClosed_le (continuous_bundleRadius hH j) continuous_const).inter hU.isClosed_compl) inter_subset_left
  by_cases hne : K.Nonempty
  · obtain ⟨b0, hb0, hmin⟩ := hK.exists_isMinOn hne (continuous_bundleRadius hH j).continuousOn
    have hpos : 0 < bundleRadius H j b0 := by
      by_contra h
      have he : bundleRadius H j b0 = 0 := le_antisymm (not_lt.mp h) (bundleRadius_nonneg H j b0)
      exact hb0.2 (hzero he)
    refine ⟨min 1 (bundleRadius H j b0), lt_min zero_lt_one hpos, min_le_left _ _, ?_⟩
    intro b hb
    by_contra hn
    have hbk : b ∈ K := ⟨(hb.trans_le (min_le_left _ _)).le, hn⟩
    have hm := isMinOn_iff.mp hmin b hbk
    exact not_lt_of_ge hm (hb.trans_le (min_le_right _ _))
  · refine ⟨1, zero_lt_one, le_rfl, ?_⟩
    intro b hb
    by_contra hn
    exact hne ⟨b, hb.le, hn⟩

end Poincare4D.IdealDesign.HoleParam
