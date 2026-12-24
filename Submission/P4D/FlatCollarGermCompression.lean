import Submission.P4D.Port436
import Submission.P4D.LashofHandleContract
import Submission.P4D.DifferentialGeometry.Topology.ClosedBall.RadialCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A source compression of the actual Lashof collar into an arbitrary
neighborhood of the attaching set. The homeomorphism preserves the whole
handle core, but need not fix its interior pointwise. -/

noncomputable section
set_option autoImplicit false

namespace LashofCollarCompression
open Set Metric Topology Poincare4D LashofHandleContract DifferentialGeometry.Topology

private abbrev E := Euclidean4
private abbrev T := EuclideanSpace ℝ (Fin 3)
private abbrev Param := Icc (0 : ℝ) 1

private def split : E ≃ₜ ℝ × T where
  toFun x := (x 0, transverse x)
  invFun z := WithLp.toLp 2 (Fin.cons z.1 z.2)
  left_inv x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := by apply Prod.ext; rfl; ext i; rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk continuous_transverse
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

private def axis (c s : ℝ) : ℝ := (2 / (1 + c)) • radialStretch (1/2) c s

private def deformation (c : Param) (x : E) : E :=
  split.symm (axis c (x 0), radialStretch 1 c (transverse x))

private theorem continuous_stretch {Z V : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (d : ℝ) (hd : 0 < d) (c : Z → ℝ) (x : Z → V)
    (hc : Continuous c) (hx : Continuous x) :
    Continuous (fun z => radialStretch d (c z) (x z)) := by
  unfold radialStretch
  exact ((continuous_const.add (hc.mul ((continuous_const.max hx.norm).sub
    continuous_const))).div (continuous_const.max hx.norm)
      (fun z => (lt_of_lt_of_le hd (le_max_left _ _)).ne')).smul hx

private theorem continuous_deformation : Continuous (fun q : Param × E => deformation q.1 q.2) := by
  apply split.symm.continuous.comp
  apply Continuous.prodMk
  · unfold axis
    exact ((continuous_const.div (continuous_const.add
      (continuous_subtype_val.comp continuous_fst)) (fun q => by
        exact (show (0 : ℝ) < 1 + (q.1 : ℝ) by linarith [q.1.property.1]).ne')).smul (continuous_stretch (1/2) (by norm_num)
          (fun q : Param × E => q.1.val) (fun q => q.2 0)
          (continuous_subtype_val.comp continuous_fst)
          ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)))
  · exact continuous_stretch 1 (by norm_num) _ _
      (continuous_subtype_val.comp continuous_fst)
      (continuous_transverse.comp continuous_snd)

private theorem norm_stretch_large {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c) {x : V} (hx : d ≤ ‖x‖) :
    ‖radialStretch d c x‖ = d + c * (‖x‖ - d) := by
  have hn : 0 < ‖x‖ := hd.trans_le hx
  rw [radialStretch_of_le_norm hx, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact div_mul_cancel₀ _ hn.ne'

private theorem abs_axis_large {c s : ℝ} (hc : 0 ≤ c) (hs : (1/2 : ℝ) ≤ |s|) :
    |axis c s| = (1 + c * (2 * |s| - 1)) / (1 + c) := by
  have hd : 0 < 1+c := by positivity
  change ‖axis c s‖ = _
  rw [axis, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_stretch_large (by norm_num) hc (by simpa only [Real.norm_eq_abs] using hs)]
  rw [Real.norm_eq_abs]
  ring

private theorem abs_axis_small {c s : ℝ} (hc : 0 ≤ c) (hs : |s| ≤ (1/2 : ℝ)) :
    |axis c s| ≤ 1 := by
  rw [axis, radialStretch_of_norm_le (by norm_num) (by simpa only [Real.norm_eq_abs] using hs)]
  simp only [smul_eq_mul, abs_mul, abs_of_nonneg (show 0 ≤ 2/(1+c) by positivity)]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < 1+c by positivity)).mpr
  nlinarith

private theorem axis_core_iff {c s : ℝ} (hc : 0 < c) : |axis c s| ≤ 1 ↔ |s| ≤ 1 := by
  by_cases hs : |s| ≤ (1/2 : ℝ)
  · exact iff_of_true (abs_axis_small hc.le hs) (by linarith)
  · rw [abs_axis_large hc.le (le_of_not_ge hs), div_le_iff₀ (show 0 < 1+c by positivity)]
    constructor <;> intro h <;> nlinarith

private theorem axis_expanded {c s : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hs : |s| < 2) :
    |axis c s| < 2 := by
  by_cases hh : |s| ≤ (1/2 : ℝ)
  · exact (abs_axis_small hc hh).trans_lt (by norm_num)
  · rw [abs_axis_large hc (le_of_not_ge hh), div_lt_iff₀ (show 0 < 1+c by positivity)]
    have hh' : 0 < 2-|s| := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr (le_of_lt hs))]

private theorem stretch_core_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℝ} (hc : 0 < c) (x : V) : ‖radialStretch 1 c x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [radialStretch_of_norm_le (by norm_num) hx]
  · rw [norm_stretch_large (by norm_num) hc.le (le_of_not_ge hx)]
    constructor <;> intro h <;> nlinarith

private theorem stretch_expanded {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) {x : V} (hx : ‖x‖ < 2) :
    ‖radialStretch 1 c x‖ < 2 := by
  by_cases hh : ‖x‖ ≤ 1
  · rw [radialStretch_of_norm_le (by norm_num) hh]
    linarith
  · rw [norm_stretch_large (by norm_num) hc (le_of_not_ge hh)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr (le_of_not_ge hh))]

private def closedCollar : Set E :=
  {x | (1/2 : ℝ) ≤ |x 0| ∧ |x 0| ≤ 2 ∧ ‖transverse x‖ ≤ 2}

private theorem compact_closedCollar : IsCompact closedCollar := by
  have hp := (isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2)).prod
    (isCompact_closedBall (0 : T) 2)
  have he : split.symm '' (Icc (-2 : ℝ) 2 ×ˢ closedBall (0 : T) 2) =
      {x : E | |x 0| ≤ 2 ∧ ‖transverse x‖ ≤ 2} := by
    ext x
    constructor
    · rintro ⟨⟨s,z⟩, ⟨hs,hz⟩, rfl⟩
      exact ⟨abs_le.mpr hs, by simpa [split, transverse] using hz⟩
    · intro hx
      exact ⟨split x, ⟨abs_le.mp hx.1, by rw [mem_closedBall_zero_iff]; exact hx.2⟩,
        split.symm_apply_apply x⟩
  have hr : IsCompact {x : E | |x 0| ≤ 2 ∧ ‖transverse x‖ ≤ 2} := by
    rw [← he]
    exact hp.image split.symm.continuous
  exact hr.of_isClosed_subset
    ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0).abs).inter
      ((isClosed_le (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
        (isClosed_le continuous_transverse.norm continuous_const)))
    (fun _ hx => ⟨hx.2.1,hx.2.2⟩)

private theorem deformation_zero {x : E} (hx : x ∈ closedCollar) :
    deformation ⟨0, by norm_num⟩ x ∈ attaching := by
  constructor
  · exact (abs_axis_large (by norm_num) hx.1).trans (by norm_num)
  · change ‖radialStretch 1 0 (transverse x)‖ ≤ 1
    by_cases ht : ‖transverse x‖ ≤ 1
    · rw [radialStretch_of_norm_le (by norm_num) ht]
      exact ht
    · rw [norm_stretch_large (by norm_num) (by norm_num) (le_of_not_ge ht)]
      norm_num

private def compression (c : ℝ) (hc : 0 < c) : E ≃ₜ E :=
  split.trans ((
    (radialStretchHomeomorph (1/2) c (by norm_num) hc).trans
      (Homeomorph.smulOfNeZero (2/(1+c)) (by positivity))).prodCongr
    (radialStretchHomeomorph 1 c (by norm_num) hc)) |>.trans split.symm

/-- Compress the entire actual collar into an arbitrary attaching germ,
while preserving the original core and ambient expanded source. -/
theorem exists_collar_compression
    (V : TopologicalSpace.Opens Euclidean4) (hV : attaching ⊆ V) :
    ∃ e : Euclidean4 ≃ₜ Euclidean4,
      e '' handleCore = handleCore ∧
      (∀ x ∈ attaching, e x = x) ∧
      MapsTo e (expanded : Set Euclidean4) expanded ∧
      MapsTo e (collar : Set Euclidean4) V := by
  let z : Param := ⟨0, by norm_num⟩
  have ho : IsOpen ((fun q : Param × E => deformation q.1 q.2) ⁻¹' (V : Set E)) :=
    V.isOpen.preimage continuous_deformation
  obtain ⟨A,B,hA,hB,hzA,hKB,hAB⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({z} : Set Param)) compact_closedCollar ho (by
      rintro ⟨c,x⟩ ⟨hc,hx⟩
      have : c=z := by simpa only [mem_singleton_iff] using hc
      subst c
      exact hV (deformation_zero hx))
  have hz : z ∈ A := hzA (mem_singleton z)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hA z hz
  let c : ℝ := min (ε/2) (1/2)
  have hc : 0 < c := lt_min (half_pos hε) (by norm_num)
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let p : Param := ⟨c,hc.le,hc1⟩
  have hp : p ∈ A := hball (by
    change dist c 0 < ε
    rw [dist_zero_right, Real.norm_of_nonneg hc.le]
    exact (min_le_left _ _).trans_lt (by linarith))
  let e := compression c hc
  have he (x : E) : e x = deformation p x := rfl
  have hcore (x : E) : e x ∈ handleCore ↔ x ∈ handleCore := by
    change (|axis c (x 0)| ≤ 1 ∧ ‖radialStretch 1 c (transverse x)‖ ≤ 1) ↔ _
    rw [axis_core_iff hc, stretch_core_iff hc]
    rfl
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (hcore y).mpr hy
    · intro hx
      exact ⟨e.symm x, (hcore _).mp (by simpa using hx), e.apply_symm_apply x⟩
  · intro x hx
    apply split.injective
    apply Prod.ext
    · change axis c (x 0) = x 0
      rw [axis, radialStretch_of_le_norm (by simpa only [Real.norm_eq_abs, hx.1] using
        (show (1/2 : ℝ) ≤ 1 by norm_num))]
      rw [Real.norm_eq_abs, hx.1]
      simp only [smul_eq_mul]
      have hd : 1+c ≠ 0 := by positivity
      field_simp
      ring
    · exact radialStretch_of_norm_le (by norm_num) hx.2
  · intro x hx
    exact ⟨axis_expanded hc.le hc1 hx.1, stretch_expanded hc.le hc1 hx.2⟩
  · intro x hx
    have hxK : x ∈ closedCollar := ⟨hx.1.le,hx.2.1.le,hx.2.2.le⟩
    have hxB : x ∈ B := hKB hxK
    have hmem : (p,x) ∈ A ×ˢ B := ⟨hp,hxB⟩
    have hval : deformation p x ∈ V := hAB hmem
    exact hval

end LashofCollarCompression
