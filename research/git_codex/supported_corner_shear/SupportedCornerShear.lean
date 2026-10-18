import PolygonalCorner
import DifferentialGeometry.Topology.Homeomorph.Graph
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! A genuinely compactly supported shear of the ORIGINAL four coordinates.
The reference parametric scalar graph shift supplies its actual PL inverse. -/
noncomputable section
set_option autoImplicit false
open Set

namespace LashofSupportedCornerShear
open LashofPolygonalCorner

abbrev Base := ℝ × ℝ × ℝ

/-- Only a coordinate permutation: all four original physical coordinates
are retained, with x1 the scalar direction to be stretched. -/
def split : E4 ≃ₜ Base × ℝ where
  toFun x := ((x 0,x 2,x 3),x 1)
  invFun p := WithLp.toLp 2 ![p.1.1,p.2,p.1.2.1,p.1.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨t,u,v⟩,y⟩; rfl
  continuous_toFun :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3))).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1)
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.fst
    · exact continuous_snd
    · exact continuous_fst.snd.fst
    · exact continuous_fst.snd.snd)

def tent (t : ℝ) : ℝ := max 0 (min t (2-t))
def hat (s : ℝ) : ℝ := max 0 (min 1 (2-|s|))
def delta (b : Base) : ℝ := tent b.1 * hat b.2.1 * hat b.2.2

theorem continuous_delta : Continuous delta := by
  have ht : Continuous tent := continuous_const.max
    (continuous_id.min (continuous_const.sub continuous_id))
  have hh : Continuous hat := continuous_const.max
    (continuous_const.min (continuous_const.sub continuous_id.abs))
  exact ((ht.comp continuous_fst).mul (hh.comp continuous_snd.fst)).mul
    (hh.comp continuous_snd.snd)

theorem tent_mem (t : ℝ) : tent t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
  by_cases h : t ≤ 1
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem hat_mem (s : ℝ) : hat s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem delta_mem (b : Base) : delta b ∈ Ioo (-4 : ℝ) 4 := by
  have ht := tent_mem b.1
  have hu := hat_mem b.2.1
  have hv := hat_mem b.2.2
  have hnon : 0 ≤ delta b := mul_nonneg (mul_nonneg ht.1 hu.1) hv.1
  have hle : delta b ≤ 1 := by
    exact (mul_le_mul (mul_le_mul ht.2 hu.2 hu.1 (by norm_num)) hv.2 hv.1
      (by norm_num)).trans (by norm_num)
  constructor <;> linarith

theorem tent_eq (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : tent t = t := by
  rw [tent,min_eq_left (by linarith),max_eq_right h0]

theorem tent_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : tent t = 0 :=
  max_eq_left ((min_le_left _ _).trans ht)

theorem tent_zero_of_ge_two {t : ℝ} (ht : 2 ≤ t) : tent t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem hat_eq_one {s : ℝ} (hs : |s| ≤ 1) : hat s = 1 := by
  rw [hat,min_eq_left (by linarith),max_eq_right (by norm_num)]

theorem hat_zero {s : ℝ} (hs : 2 ≤ |s|) : hat s = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

def baseBox : Set Base := Icc (0 : ℝ) 2 ×ˢ (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2)
def productBox : Set (Base × ℝ) := baseBox ×ˢ Icc (-4 : ℝ) 4
/-- The explicit box in ORIGINAL coordinate order, not an unbounded cylinder. -/
def box : Set E4 := split ⁻¹' productBox

theorem mem_box_iff (x : E4) : x ∈ box ↔
    0 ≤ x 0 ∧ x 0 ≤ 2 ∧ |x 1| ≤ 4 ∧ |x 2| ≤ 2 ∧ |x 3| ≤ 2 := by
  simp [box,productBox,baseBox,split,abs_le,and_assoc,and_left_comm,and_comm]

theorem delta_zero_of_notMem {b : Base} (hb : b ∉ baseBox) : delta b = 0 := by
  by_cases ht0 : 0 ≤ b.1
  · by_cases ht2 : b.1 ≤ 2
    · by_cases hu : |b.2.1| ≤ 2
      · have hv : 2 ≤ |b.2.2| := by
          by_contra hn
          apply hb
          exact ⟨⟨ht0,ht2⟩,abs_le.mp hu,abs_le.mp (not_le.mp hn).le⟩
        simp [delta,hat_zero hv]
      · simp [delta,hat_zero (not_le.mp hu).le]
    · simp [delta,tent_zero_of_ge_two (not_le.mp ht2).le]
  · simp [delta,tent_zero_of_nonpos (not_le.mp ht0).le]

def productShear : Base × ℝ ≃ₜ Base × ℝ :=
  Homeomorph.graphShift continuous_delta (by norm_num : (-4 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 4) delta_mem

/-- An actual ambient homeomorphism, with genuine inverse/continuity inherited
from the explicitly inverted reference PL scalar interpolation. -/
def supportedShear : E4 ≃ₜ E4 := split.trans (productShear.trans split.symm)

theorem supportedShear_fixed_nonpos {x : E4} (hx : x 0 ≤ 0) : supportedShear x = x := by
  have hd : delta (split x).1 = 0 := by
    simp [delta,split,tent_zero_of_nonpos hx]
  have hs : productShear (split x) = split x :=
    Homeomorph.graphShift_eq_self_of_eq_zero continuous_delta (by norm_num) (by norm_num)
      delta_mem hd
  change split.symm (productShear (split x)) = x
  rw [hs,split.symm_apply_apply]

theorem supportedShear_symm_fixed_nonpos {x : E4} (hx : x 0 ≤ 0) :
    supportedShear.symm x = x := by
  apply supportedShear.injective
  rw [supportedShear.apply_symm_apply,supportedShear_fixed_nonpos hx]

theorem supportedShear_fixed_outside {x : E4} (hx : x ∉ box) : supportedShear x = x := by
  have hs : productShear (split x) = split x := by
    by_cases hb : (split x).1 ∈ baseBox
    · apply Homeomorph.graphShift_eq_self_of_notMem_Ioo continuous_delta
        (by norm_num) (by norm_num) delta_mem
      intro hy
      exact hx ⟨hb,hy.1.le,hy.2.le⟩
    · exact Homeomorph.graphShift_eq_self_of_eq_zero continuous_delta
        (by norm_num) (by norm_num) delta_mem (delta_zero_of_notMem hb)
  change split.symm (productShear (split x)) = x
  rw [hs,split.symm_apply_apply]

theorem supportedShear_symm_fixed_outside {x : E4} (hx : x ∉ box) : supportedShear.symm x = x := by
  apply supportedShear.injective
  rw [supportedShear.apply_symm_apply,supportedShear_fixed_outside hx]

theorem supportedShear_cross_section (x : E4) (h0 : 0 ≤ x 0) (h1 : x 0 ≤ 1)
    (hy : x 1 = 0) (hu : |x 2| ≤ 1) (hv : |x 3| ≤ 1) :
    supportedShear x = x + (x 0) • e1 := by
  have hd : delta (split x).1 = x 0 := by
    simp [delta,split,tent_eq (x 0) h0 h1,hat_eq_one hu,hat_eq_one hv]
  have he : split x = ((split x).1,0) := by
    simp [split,hy]
  change split.symm (productShear (split x)) = _
  rw [he]
  change split.symm (Homeomorph.graphShift continuous_delta
    (by norm_num : (-4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 4)
    delta_mem ((split x).1,0)) = _
  rw [Homeomorph.graphShift_apply_zero,hd]
  apply split.injective
  simp only [Homeomorph.apply_symm_apply]
  apply Prod.ext
  · simp [split,e1]
  · simp [split,e1,hy]

theorem supportedShear_axis (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    supportedShear (t • e0) = t • e0 + t • e1 := by
  simpa [e0] using supportedShear_cross_section (t • e0)
    (by simpa [e0] using h0) (by simpa [e0] using h1) (by simp [e0])
    (by simp [e0]) (by simp [e0])

/-- Actual equality with the previously constructed positiveShear on the
whole stated cross-section; no open x1-collar equality is asserted. -/
theorem supportedShear_agrees_positiveShear (x : E4) (h0 : 0 ≤ x 0) (h1 : x 0 ≤ 1)
    (hy : x 1 = 0) (hu : |x 2| ≤ 1) (hv : |x 3| ≤ 1) :
    supportedShear x = positiveShear x := by
  rw [supportedShear_cross_section x h0 h1 hy hu hv]
  change x + x 0 • e1 = x + max (x 0) 0 • e1
  rw [max_eq_left h0]

theorem supportedShear_axis_agreement (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    supportedShear (t • e0) = positiveShear (t • e0) := by
  rw [supportedShear_axis t h0 h1,positiveShear_axis,max_eq_left h0]

theorem isCompact_box : IsCompact box := by
  have hp : IsCompact productBox :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc
  have he : box = split.symm '' productBox := by
    ext x
    constructor
    · intro hx
      exact ⟨split x,hx,split.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa [box] using hy
  rw [he]
  exact hp.image split.symm.continuous

theorem isBounded_box : Bornology.IsBounded box := isCompact_box.isBounded

theorem isCompact_moved_closure : IsCompact (closure {x : E4 | supportedShear x ≠ x}) := by
  apply isCompact_box.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isCompact_box.isClosed
  intro x hx
  by_contra hn
  exact hx (supportedShear_fixed_outside hn)

theorem isCompact_symm_moved_closure :
    IsCompact (closure {x : E4 | supportedShear.symm x ≠ x}) := by
  apply isCompact_box.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isCompact_box.isClosed
  intro x hx
  by_contra hn
  exact hx (supportedShear_symm_fixed_outside hn)

end LashofSupportedCornerShear
