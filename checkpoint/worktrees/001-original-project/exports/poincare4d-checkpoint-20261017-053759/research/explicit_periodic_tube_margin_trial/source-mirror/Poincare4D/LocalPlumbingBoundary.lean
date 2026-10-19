import Poincare4D.GlobalPlumbingInteriorCharts
import Poincare4D.GlobalPlumbingInterior
import Poincare4D.GlobalPlumbingBoundaryDefs
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-! Actual lateral boundary coordinates for the physical closed plumbing
crossing, retaining its unrounded corner. The angular factors are unit
circles, not Euclidean coordinate planes. -/

noncomputable section

open Set Metric Topology
open Poincare4D.GlobalSelfPlumbing

namespace Poincare4D.LocalPlumbingBoundary

abbrev Phase := sphere (0 : Plane) 1

def lateralSet (r R : ℝ) : Set Ambient :=
  {p | r ≤ ‖p.1‖ ∧ r ≤ ‖p.2‖ ∧ ‖p.1‖ < R ∧ ‖p.2‖ < R ∧
    (‖p.1‖ = r ∨ ‖p.2‖ = r)}

abbrev Source (r R : ℝ) := Ioo (-(R - r)) (R - r) × Phase × Phase

def firstRadius (r s : ℝ) : ℝ := r + max s 0
def secondRadius (r s : ℝ) : ℝ := r + max (-s) 0

theorem radius_difference (r s : ℝ) : firstRadius r s - secondRadius r s = s := by
  by_cases hs : 0 ≤ s
  · simp [firstRadius, secondRadius, max_eq_left hs, max_eq_right (neg_nonpos.mpr hs)]
  · have hs' : s ≤ 0 := le_of_not_ge hs
    simp [firstRadius, secondRadius, max_eq_right hs', max_eq_left (neg_nonneg.mpr hs')]

theorem radii_bounds {r R : ℝ} (_hr : 0 < r) (hrr : r < R)
    (s : Ioo (-(R-r)) (R-r)) :
    r ≤ firstRadius r s ∧ r ≤ secondRadius r s ∧
      firstRadius r s < R ∧ secondRadius r s < R ∧
      (firstRadius r s = r ∨ secondRadius r s = r) := by
  have hs0 := s.2.1
  have hs1 := s.2.2
  have h0 : 0 < R-r := sub_pos.mpr hrr
  refine ⟨by dsimp [firstRadius]; linarith [le_max_right (s:ℝ) 0],
    by dsimp [secondRadius]; linarith [le_max_right (-(s:ℝ)) 0], ?_, ?_, ?_⟩
  · dsimp [firstRadius]
    have hm : max (s:ℝ) 0 < R-r := max_lt hs1 h0
    linarith
  · dsimp [secondRadius]
    have hm : max (-(s:ℝ)) 0 < R-r := max_lt (by linarith) h0
    linarith
  · by_cases hs : 0 ≤ (s:ℝ)
    · right
      simp [secondRadius, max_eq_right (neg_nonpos.mpr hs)]
    · left
      simp [firstRadius, max_eq_right (le_of_not_ge hs)]

def lateralMap {r R : ℝ} (hr : 0 < r) (hrr : r < R) (p : Source r R) : lateralSet r R :=
  ⟨(firstRadius r p.1 • (p.2.1 : Plane), secondRadius r p.1 • (p.2.2 : Plane)), by
    have hb := radii_bounds hr hrr p.1
    have h1 : ‖firstRadius r p.1 • (p.2.1 : Plane)‖ = firstRadius r p.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans_le hb.1),
        mem_sphere_zero_iff_norm.mp p.2.1.2, mul_one]
    have h2 : ‖secondRadius r p.1 • (p.2.2 : Plane)‖ = secondRadius r p.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans_le hb.2.1),
        mem_sphere_zero_iff_norm.mp p.2.2.2, mul_one]
    change r ≤ ‖firstRadius r p.1 • (p.2.1 : Plane)‖ ∧
      r ≤ ‖secondRadius r p.1 • (p.2.2 : Plane)‖ ∧
      ‖firstRadius r p.1 • (p.2.1 : Plane)‖ < R ∧
      ‖secondRadius r p.1 • (p.2.2 : Plane)‖ < R ∧ _
    rw [h1, h2]
    exact hb⟩

theorem norm_lateralMap_first {r R : ℝ} (hr : 0 < r) (hrr : r < R) (p : Source r R) :
    ‖((lateralMap hr hrr p : lateralSet r R) : Ambient).1‖ = firstRadius r p.1 := by
  have hb := radii_bounds hr hrr p.1
  exact (norm_smul _ _).trans (by
    rw [Real.norm_eq_abs, abs_of_pos (hr.trans_le hb.1),
      mem_sphere_zero_iff_norm.mp p.2.1.2, mul_one])

theorem norm_lateralMap_second {r R : ℝ} (hr : 0 < r) (hrr : r < R) (p : Source r R) :
    ‖((lateralMap hr hrr p : lateralSet r R) : Ambient).2‖ = secondRadius r p.1 := by
  have hb := radii_bounds hr hrr p.1
  exact (norm_smul _ _).trans (by
    rw [Real.norm_eq_abs, abs_of_pos (hr.trans_le hb.2.1),
      mem_sphere_zero_iff_norm.mp p.2.2.2, mul_one])

def phaseOf (z : Plane) (hz : 0 < ‖z‖) : Phase :=
  ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hz, inv_mul_cancel₀ hz.ne'])⟩

def lateralInverse {r R : ℝ} (hr : 0 < r) (p : lateralSet r R) : Source r R :=
  (⟨‖(p : Ambient).1‖ - ‖(p : Ambient).2‖, by
    rcases p.2 with ⟨h1,h2,h3,h4,h5⟩
    rcases h5 with h5 | h5 <;> constructor <;> linarith⟩,
   phaseOf (p : Ambient).1 (hr.trans_le p.2.1),
   phaseOf (p : Ambient).2 (hr.trans_le p.2.2.1))

theorem lateralInverse_lateralMap {r R : ℝ} (hr : 0 < r) (hrr : r < R)
    (p : Source r R) : lateralInverse hr (lateralMap hr hrr p) = p := by
  have hb := radii_bounds hr hrr p.1
  apply Prod.ext
  · apply Subtype.ext
    exact (congrArg₂ (fun a b : ℝ => a-b)
      (norm_lateralMap_first hr hrr p) (norm_lateralMap_second hr hrr p)).trans
      (radius_difference r p.1)
  · apply Prod.ext <;> apply Subtype.ext
    · change ‖((lateralMap hr hrr p : lateralSet r R) : Ambient).1‖⁻¹ •
        (firstRadius r p.1 • (p.2.1 : Plane)) = _
      rw [norm_lateralMap_first, smul_smul, inv_mul_cancel₀ (hr.trans_le hb.1).ne', one_smul]
    · change ‖((lateralMap hr hrr p : lateralSet r R) : Ambient).2‖⁻¹ •
        (secondRadius r p.1 • (p.2.2 : Plane)) = _
      rw [norm_lateralMap_second, smul_smul, inv_mul_cancel₀ (hr.trans_le hb.2.1).ne', one_smul]

theorem lateralMap_lateralInverse {r R : ℝ} (hr : 0 < r) (hrr : r < R)
    (p : lateralSet r R) : lateralMap hr hrr (lateralInverse hr p) = p := by
  have hn1 := hr.trans_le p.2.1
  have hn2 := hr.trans_le p.2.2.1
  have hrad : firstRadius r (‖(p:Ambient).1‖-‖(p:Ambient).2‖) = ‖(p:Ambient).1‖ ∧
      secondRadius r (‖(p:Ambient).1‖-‖(p:Ambient).2‖) = ‖(p:Ambient).2‖ := by
    rcases p.2.2.2.2.2 with h | h
    · rw [h]
      simp only [firstRadius, secondRadius,
        max_eq_right (sub_nonpos.mpr p.2.2.1), neg_sub,
        max_eq_left (sub_nonneg.mpr p.2.2.1)]
      constructor <;> ring
    · rw [h]
      simp only [firstRadius, secondRadius,
        max_eq_left (sub_nonneg.mpr p.2.1), neg_sub,
        max_eq_right (sub_nonpos.mpr p.2.1)]
      constructor <;> ring
  apply Subtype.ext
  apply Prod.ext
  · change firstRadius r (‖(p:Ambient).1‖-‖(p:Ambient).2‖) •
      (‖(p:Ambient).1‖⁻¹ • (p:Ambient).1) = _
    rw [hrad.1, smul_smul, mul_inv_cancel₀ hn1.ne', one_smul]
  · change secondRadius r (‖(p:Ambient).1‖-‖(p:Ambient).2‖) •
      (‖(p:Ambient).2‖⁻¹ • (p:Ambient).2) = _
    rw [hrad.2, smul_smul, mul_inv_cancel₀ hn2.ne', one_smul]

theorem continuous_lateralMap {r R : ℝ} (hr : 0 < r) (hrr : r < R) :
    Continuous (lateralMap hr hrr) := by
  have hs : Continuous (fun p : Source r R => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (((continuous_const.add (hs.max continuous_const)).smul
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
    ((continuous_const.add (hs.neg.max continuous_const)).smul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).subtype_mk _

theorem continuous_lateralInverse {r R : ℝ} (hr : 0 < r) :
    Continuous (lateralInverse (R:=R) hr) := by
  have h1 : Continuous (fun p : lateralSet r R => (p:Ambient).1) :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous (fun p : lateralSet r R => (p:Ambient).2) :=
    continuous_snd.comp continuous_subtype_val
  exact ((h1.norm.sub h2.norm).subtype_mk _).prodMk
    ((((h1.norm.inv₀ (fun p => (hr.trans_le p.2.1).ne')).smul h1).subtype_mk _).prodMk
      (((h2.norm.inv₀ (fun p => (hr.trans_le p.2.2.1).ne')).smul h2).subtype_mk _))

def lateralHomeomorph {r R : ℝ} (hr : 0 < r) (hrr : r < R) :
    Source r R ≃ₜ lateralSet r R where
  toFun := lateralMap hr hrr
  invFun := lateralInverse hr
  left_inv := lateralInverse_lateralMap hr hrr
  right_inv := lateralMap_lateralInverse hr hrr
  continuous_toFun := continuous_lateralMap hr hrr
  continuous_invFun := continuous_lateralInverse hr

theorem lateralSet_subset_closedCross (r R : ℝ) :
    lateralSet r R ⊆ KinkyPlumbing.closedCrossSet r R := by
  rintro p ⟨_,_,h1,h2,h⟩
  rcases h with h | h
  · exact Or.inr ⟨h.le,h2.le⟩
  · exact Or.inl ⟨h1.le,h.le⟩

theorem lateralSet_iff (r R : ℝ) (p : Ambient) :
    p ∈ lateralSet r R ↔ p ∈ KinkyPlumbing.closedCrossSet r R ∧
      r ≤ ‖p.1‖ ∧ r ≤ ‖p.2‖ ∧ ‖p.1‖ < R ∧ ‖p.2‖ < R := by
  constructor
  · intro h
    exact ⟨lateralSet_subset_closedCross r R h, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · rintro ⟨hc,h1,h2,h3,h4⟩
    refine ⟨h1,h2,h3,h4,?_⟩
    rcases hc with hc | hc
    · exact Or.inr (le_antisymm hc.2 h2)
    · exact Or.inl (le_antisymm hc.1 h1)

@[simp] theorem lateralHomeomorph_apply_coe {r R : ℝ} (hr : 0 < r) (hrr : r < R)
    (p : Source r R) :
    ((lateralHomeomorph hr hrr p : lateralSet r R) : Ambient) =
      (firstRadius r p.1 • (p.2.1 : Plane), secondRadius r p.1 • (p.2.2 : Plane)) := rfl

@[simp] theorem lateralHomeomorph_symm_sigma {r R : ℝ} (hr : 0 < r) (hrr : r < R)
    (p : lateralSet r R) :
    (((lateralHomeomorph hr hrr).symm p).1 : ℝ) = ‖(p:Ambient).1‖-‖(p:Ambient).2‖ := rfl

theorem localBoundary_iff_norms_ge (negative : Bool) (p : LocalPatch negative) :
    p ∈ GlobalPlumbingBoundaryDefs.localBoundary negative ↔
      normalRadius ≤ ‖(KinkyPlumbing.closedRealization negative
        (by norm_num : normalRadius ≤ portRadius) p).1‖ ∧
      normalRadius ≤ ‖(KinkyPlumbing.closedRealization negative
        (by norm_num : normalRadius ≤ portRadius) p).2‖ := by
  change ¬ (_ < normalRadius ∨ _ < normalRadius) ↔ _
  exact not_or.trans (and_congr not_lt not_lt)

def localWindow (negative : Bool) : Set (LocalPatch negative) :=
  {p | ‖(KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius) p).1‖ < portRadius ∧
    ‖(KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius) p).2‖ < portRadius}

theorem isOpen_localWindow (negative : Bool) : IsOpen (localWindow negative) := by
  have hc : Continuous (KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius)) :=
    continuous_subtype_val.comp (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).continuous
  exact (isOpen_lt (continuous_fst.comp hc).norm continuous_const).inter
    (isOpen_lt (continuous_snd.comp hc).norm continuous_const)

theorem localPorts_not_mem_localWindow (negative : Bool) (a : Ports) :
    localPorts negative a ∉ localWindow negative := by
  have hz := mem_sphere_zero_iff_norm.mp a.2.1.2
  change ¬ (_ < portRadius ∧ _ < portRadius)
  rw [GlobalPlumbingCore.localPorts_realization]
  cases a.1 <;> simp [hz]

theorem preimage_localWindow_image (negative : Bool) :
    DifferentialGeometry.Topology.adjunctionMk (localPorts negative) outsidePorts ⁻¹'
      (localInclusion negative '' localWindow negative) = Sum.inl '' localWindow negative :=
  GlobalPlumbingInteriorCharts.preimage_localInclusion_image negative
    (localPorts_not_mem_localWindow negative)

theorem isOpen_localWindow_image (negative : Bool) :
    IsOpen (localInclusion negative '' localWindow negative) :=
  GlobalPlumbingInteriorCharts.isOpen_localInclusion_image negative
    (isOpen_localWindow negative) (localPorts_not_mem_localWindow negative)

def lateralLocal (negative : Bool) : lateralSet normalRadius portRadius → LocalPatch negative :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).symm ∘
      Set.inclusion (lateralSet_subset_closedCross normalRadius portRadius)

theorem isEmbedding_lateralLocal (negative : Bool) : IsEmbedding (lateralLocal negative) :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).symm.isEmbedding.comp
      (IsEmbedding.inclusion (lateralSet_subset_closedCross normalRadius portRadius))

@[simp] theorem realization_lateralLocal (negative : Bool)
    (p : lateralSet normalRadius portRadius) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (lateralLocal negative p) = (p : Ambient) :=
  congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)

theorem lateralLocal_mem_boundary (negative : Bool)
    (p : lateralSet normalRadius portRadius) :
    localInclusion negative (lateralLocal negative p) ∈
      GlobalPlumbingBoundaryDefs.boundarySet negative := by
  apply (GlobalPlumbingBoundaryDefs.localInclusion_mem_iff negative _).mpr
  change ¬ (_ < normalRadius ∨ _ < normalRadius)
  rw [realization_lateralLocal]
  exact not_or.mpr ⟨not_lt_of_ge p.2.1, not_lt_of_ge p.2.2.1⟩

theorem lateralLocal_mem_window (negative : Bool)
    (p : lateralSet normalRadius portRadius) : lateralLocal negative p ∈ localWindow negative := by
  change _ < portRadius ∧ _ < portRadius
  rw [realization_lateralLocal]
  exact ⟨p.2.2.2.1, p.2.2.2.2.1⟩

theorem exists_lateralLocal_of_window_boundary (negative : Bool) (q : LocalPatch negative)
    (hq : q ∈ localWindow negative)
    (hb : localInclusion negative q ∈ GlobalPlumbingBoundaryDefs.boundarySet negative) :
    ∃ p : lateralSet normalRadius portRadius, lateralLocal negative p = q := by
  let v := KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius) q
  have hn : normalRadius ≤ ‖v.1‖ ∧ normalRadius ≤ ‖v.2‖ := by
    have hb' := (GlobalPlumbingBoundaryDefs.localInclusion_mem_iff negative q).mp hb
    change ¬ (_ < normalRadius ∨ _ < normalRadius) at hb'
    exact ⟨le_of_not_gt (not_or.mp hb').1, le_of_not_gt (not_or.mp hb').2⟩
  have hc : v ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius :=
    (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius) q).2
  have he : ‖v.1‖ = normalRadius ∨ ‖v.2‖ = normalRadius := by
    rcases hc with h | h
    · exact Or.inr (le_antisymm h.2 hn.2)
    · exact Or.inl (le_antisymm h.1 hn.1)
  let p : lateralSet normalRadius portRadius := ⟨v, hn.1, hn.2, hq.1, hq.2, he⟩
  refine ⟨p, ?_⟩
  exact (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).symm_apply_apply q

def boundaryChart (negative : Bool) : Source normalRadius portRadius →
    GlobalPlumbingBoundaryDefs.BoundarySpace negative :=
  fun p => ⟨localInclusion negative
    (lateralLocal negative (lateralHomeomorph (by norm_num) (by norm_num) p)),
      lateralLocal_mem_boundary negative _⟩

theorem isEmbedding_boundaryChart (negative : Bool) : IsEmbedding (boundaryChart negative) := by
  have h : IsEmbedding (localInclusion negative ∘ lateralLocal negative ∘
      lateralHomeomorph (by norm_num : 0 < normalRadius)
        (by norm_num : normalRadius < portRadius)) :=
    ((isClosedEmbedding_localInclusion negative).isEmbedding.comp
      (isEmbedding_lateralLocal negative)).comp (lateralHomeomorph (by norm_num) (by norm_num)).isEmbedding
  exact h.codRestrict (GlobalPlumbingBoundaryDefs.boundarySet negative) _

theorem range_boundaryChart (negative : Bool) :
    range (boundaryChart negative) =
      Subtype.val ⁻¹' (localInclusion negative '' localWindow negative) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, lateralLocal_mem_window negative _, rfl⟩
  · rintro ⟨q, hq, he⟩
    have hb : localInclusion negative q ∈ GlobalPlumbingBoundaryDefs.boundarySet negative :=
      he ▸ x.2
    obtain ⟨p, hp⟩ := exists_lateralLocal_of_window_boundary negative q hq hb
    refine ⟨(lateralHomeomorph (by norm_num : 0 < normalRadius)
      (by norm_num : normalRadius < portRadius)).symm p, ?_⟩
    apply Subtype.ext
    change localInclusion negative (lateralLocal negative
      ((lateralHomeomorph (by norm_num : 0 < normalRadius)
        (by norm_num : normalRadius < portRadius))
        ((lateralHomeomorph (by norm_num : 0 < normalRadius)
          (by norm_num : normalRadius < portRadius)).symm p))) = x.1
    rw [Homeomorph.apply_symm_apply, hp]
    exact he

/-- Actual corner-containing lateral boundary coordinates, open in the
global boundary's original relative topology. -/
theorem isOpenEmbedding_boundaryChart (negative : Bool) :
    IsOpenEmbedding (boundaryChart negative) := by
  refine ⟨isEmbedding_boundaryChart negative, ?_⟩
  rw [range_boundaryChart]
  exact (isOpen_localWindow_image negative).preimage continuous_subtype_val

end Poincare4D.LocalPlumbingBoundary
