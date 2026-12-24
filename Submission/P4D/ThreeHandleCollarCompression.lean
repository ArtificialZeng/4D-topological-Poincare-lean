import Submission.P4D.Port436
import Submission.P4D.ThreeHandleGeometry
import Submission.P4D.DifferentialGeometry.Topology.ClosedBall.RadialCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Genuine index-three compression in the actual Side3 × Free1 four-space.
The full radial/tube proof is adapted from the independently checked
TwoHandleCollarCompression.lean, source SHA2275974f…26c837. Only the new
ThreeHandleGeometry object is imported; no p2 object is a substitute. -/
noncomputable section
set_option autoImplicit false

namespace LashofThreeHandleCompression
open Set Metric Topology LashofThreeHandleGeometry DifferentialGeometry.Topology
private abbrev Param := Icc (0 : ℝ) 1
private def axis (c : ℝ) (u : Side) : Side :=
  (2 / (1+c)) • radialStretch (1/2) c u
private def deformation (c : Param) (x : Space) : Space :=
  (axis c x.1, radialStretch 1 c x.2)

private theorem continuous_stretch {Z V : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (d : ℝ) (hd : 0 < d) (c : Z → ℝ) (x : Z → V)
    (hc : Continuous c) (hx : Continuous x) :
    Continuous (fun z => radialStretch d (c z) (x z)) := by
  unfold radialStretch
  exact ((continuous_const.add (hc.mul ((continuous_const.max hx.norm).sub
    continuous_const))).div (continuous_const.max hx.norm)
      (fun z => (lt_of_lt_of_le hd (le_max_left _ _)).ne')).smul hx

private theorem continuous_deformation :
    Continuous (fun q : Param × Space => deformation q.1 q.2) := by
  apply Continuous.prodMk
  · unfold axis
    have hc : Continuous (fun q : Param × Space => (2 : ℝ)/(1+q.1.val)) :=
      continuous_const.div (continuous_const.add
        (continuous_subtype_val.comp continuous_fst)) (fun q =>
          (show (0 : ℝ) < 1+q.1.val by linarith [q.1.property.1]).ne')
    exact hc.smul (continuous_stretch (1/2) (by norm_num)
      (fun q : Param × Space => q.1.val) (fun q => q.2.1)
      (continuous_subtype_val.comp continuous_fst) continuous_snd.fst)
  · exact continuous_stretch 1 (by norm_num) _ _
      (continuous_subtype_val.comp continuous_fst) continuous_snd.snd

private theorem norm_stretch_large {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c) {x : V} (hx : d ≤ ‖x‖) :
    ‖radialStretch d c x‖ = d + c * (‖x‖ - d) := by
  have hn : 0 < ‖x‖ := hd.trans_le hx
  rw [radialStretch_of_le_norm hx, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact div_mul_cancel₀ _ hn.ne'

private theorem norm_axis_large {c : ℝ} {u : Side} (hc : 0 ≤ c)
    (hu : (1/2 : ℝ) ≤ ‖u‖) :
    ‖axis c u‖ = (1+c*(2*‖u‖-1))/(1+c) := by
  rw [axis,norm_smul,Real.norm_of_nonneg (by positivity),
    norm_stretch_large (by norm_num) hc hu]
  ring

private theorem norm_axis_small {c : ℝ} {u : Side} (hc : 0 ≤ c)
    (hu : ‖u‖ ≤ (1/2 : ℝ)) : ‖axis c u‖ ≤ 1 := by
  rw [axis,radialStretch_of_norm_le (by norm_num) hu,norm_smul,
    Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < 1+c by positivity)).mpr
  nlinarith

private theorem axis_core_iff {c : ℝ} (hc : 0 < c) (u : Side) :
    ‖axis c u‖ ≤ 1 ↔ ‖u‖ ≤ 1 := by
  by_cases hu : ‖u‖ ≤ (1/2 : ℝ)
  · exact iff_of_true (norm_axis_small hc.le hu) (by linarith)
  · rw [norm_axis_large hc.le (le_of_not_ge hu),
      div_le_iff₀ (show 0 < 1+c by positivity)]
    constructor <;> intro h <;> nlinarith

private theorem axis_expanded {c : ℝ} {u : Side}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hu : ‖u‖ < 2) : ‖axis c u‖ < 2 := by
  by_cases hh : ‖u‖ ≤ (1/2 : ℝ)
  · exact (norm_axis_small hc hh).trans_lt (by norm_num)
  · rw [norm_axis_large hc (le_of_not_ge hh),
      div_lt_iff₀ (show 0 < 1+c by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr (le_of_lt hu))]

private theorem stretch_core_iff {c : ℝ} (hc : 0 < c) (u : Free) :
    ‖radialStretch 1 c u‖ ≤ 1 ↔ ‖u‖ ≤ 1 := by
  by_cases hu : ‖u‖ ≤ 1
  · rw [radialStretch_of_norm_le (by norm_num) hu]
  · rw [norm_stretch_large (by norm_num) hc.le (le_of_not_ge hu)]
    constructor <;> intro h <;> nlinarith

private theorem stretch_expanded {c : ℝ} {u : Free}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hu : ‖u‖ < 2) :
    ‖radialStretch 1 c u‖ < 2 := by
  by_cases hh : ‖u‖ ≤ 1
  · rw [radialStretch_of_norm_le (by norm_num) hh]
    linarith
  · rw [norm_stretch_large (by norm_num) hc (le_of_not_ge hh)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr (le_of_not_ge hh))]

private def closedCollar : Set Space :=
  {x | (1/2 : ℝ) ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 2 ∧ ‖x.2‖ ≤ 2}
private theorem compact_closedCollar : IsCompact closedCollar := by
  have hr : IsCompact {x : Space | ‖x.1‖ ≤ 2 ∧ ‖x.2‖ ≤ 2} := by
    convert (isCompact_closedBall (0 : Side) 2).prod
      (isCompact_closedBall (0 : Free) 2) using 1
    ext x
    simp [mem_closedBall,dist_zero_right]
  exact hr.of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst.norm).inter
      ((isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_le continuous_snd.norm continuous_const)))
    (fun _ hx => ⟨hx.2.1,hx.2.2⟩)

private theorem deformation_zero {x : Space} (hx : x ∈ closedCollar) :
    deformation ⟨0,by norm_num⟩ x ∈ attaching := by
  constructor
  · exact (norm_axis_large (by norm_num) hx.1).trans (by norm_num)
  · change ‖radialStretch 1 0 x.2‖ ≤ 1
    by_cases ht : ‖x.2‖ ≤ 1
    · rw [radialStretch_of_norm_le (by norm_num) ht]
      exact ht
    · rw [norm_stretch_large (by norm_num) (by norm_num) (le_of_not_ge ht)]
      norm_num

private def compression (c : ℝ) (hc : 0 < c) : Space ≃ₜ Space :=
  ((radialStretchHomeomorph (1/2) c (by norm_num) hc).trans
    (Homeomorph.smulOfNeZero (2/(1+c)) (by positivity))).prodCongr
      (radialStretchHomeomorph 1 c (by norm_num) hc)

/-- Compress the entire genuine three-handle collar into any original attaching
neighborhood, keep the whole D³×D¹ core setwise and its attaching pair pointwise,
and map the original expanded source into itself. No compression input. -/
theorem exists_collar_compression (V : TopologicalSpace.Opens Space)
    (hV : attaching ⊆ V) :
    ∃ e : Space ≃ₜ Space,
      e '' core = core ∧
      (∀ x ∈ attaching, e x = x) ∧
      MapsTo e (expanded : Set Space) expanded ∧
      MapsTo e (collar : Set Space) V := by
  let z : Param := ⟨0,by norm_num⟩
  have ho : IsOpen ((fun q : Param × Space => deformation q.1 q.2) ⁻¹' (V : Set Space)) :=
    V.isOpen.preimage continuous_deformation
  obtain ⟨A,B,hA,_hB,hzA,hKB,hAB⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({z} : Set Param)) compact_closedCollar ho (by
      rintro ⟨c,x⟩ ⟨hc,hx⟩
      have : c=z := by simpa only [mem_singleton_iff] using hc
      subst c
      exact hV (deformation_zero hx))
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hA z (hzA (mem_singleton z))
  let c : ℝ := min (ε/2) (1/2)
  have hc : 0 < c := lt_min (half_pos hε) (by norm_num)
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let p : Param := ⟨c,hc.le,hc1⟩
  have hp : p ∈ A := hball (by
    change dist c 0 < ε
    rw [dist_zero_right,Real.norm_of_nonneg hc.le]
    exact (min_le_left _ _).trans_lt (by linarith))
  let e := compression c hc
  have he (x : Space) : e x = deformation p x := rfl
  have hcore (x : Space) : e x ∈ core ↔ x ∈ core := by
    change (‖axis c x.1‖ ≤ 1 ∧ ‖radialStretch 1 c x.2‖ ≤ 1) ↔ _
    rw [axis_core_iff hc,stretch_core_iff hc]
    rfl
  refine ⟨e,?_,?_,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (hcore y).mpr hy
    · intro hx
      exact ⟨e.symm x,(hcore _).mp (by simpa using hx),e.apply_symm_apply x⟩
  · intro x hx
    apply Prod.ext
    · change axis c x.1 = x.1
      rw [axis,radialStretch_of_le_norm (by rw [hx.1]; norm_num),hx.1,smul_smul]
      have hscalar : 2/(1+c)*((1/2+c*(1-1/2))/1) = (1 : ℝ) := by
        have hd : 1+c ≠ 0 := by positivity
        field_simp
        ring
      rw [hscalar,one_smul]
    · exact radialStretch_of_norm_le (by norm_num) hx.2
  · intro x hx
    exact ⟨axis_expanded hc.le hc1 hx.1,stretch_expanded hc.le hc1 hx.2⟩
  · intro x hx
    have hxK : x ∈ closedCollar := ⟨hx.1.le,hx.2.1.le,hx.2.2.le⟩
    exact hAB (show (p,x) ∈ A ×ˢ B from ⟨hp,hKB hxK⟩)

/-- A concrete nonempty collar is an actual admissible neighborhood. -/
theorem collar_compression_nonvacuity :
    attaching.Nonempty ∧
      ∃ e : Space ≃ₜ Space,
        e '' core = core ∧
        (∀ x ∈ attaching, e x = x) ∧
        MapsTo e (expanded : Set Space) expanded ∧
        MapsTo e (collar : Set Space) collar := by
  exact ⟨attaching_nonempty, exists_collar_compression collar attaching_subset_collar⟩

end LashofThreeHandleCompression
