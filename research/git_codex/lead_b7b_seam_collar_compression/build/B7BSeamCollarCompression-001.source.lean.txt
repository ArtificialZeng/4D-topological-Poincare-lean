import SSLeafCarrier

/-! The closed child strip in the actual seam collar, with affine normal compression. -/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Metric Topology
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)
open Poincare4D.PlacementContractR3 (Stage physicalBoundary)
open Poincare4D.GlobalSelfPlumbing (normalRadius)
open DifferentialGeometry.Topology (loopCircle)

namespace Poincare4D.SmoothStageLead.SeamCompression

/-- The affine normal scale at child depth `t`. -/
def scale (h lam t : ℝ) : ℝ := lam + (1 - lam) * t / h

/-- All real phase lifts of the closed child strip. -/
def strip (δ h : ℝ) : Set (ℂ × ℂ) :=
  {q | 0 ≤ q.1.im ∧ q.1.im ≤ h ∧ ‖q.2‖ ≤ δ}

/-- All real phase lifts of the strip after normal compression. -/
def compressedStrip (δ h lam : ℝ) : Set (ℂ × ℂ) :=
  {q | 0 ≤ q.1.im ∧ q.1.im ≤ h ∧ ‖q.2‖ ≤ scale h lam q.1.im * δ}

private def scaleNormal (f : ℝ → ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (q.1, f q.1.im • q.2)

/-- Compression preserves the entire first coordinate. -/
def compressCoord (h lam : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  scaleNormal (scale h lam) q

private def expandCoord (h lam : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  scaleNormal (fun t => (scale h lam t)⁻¹) q

variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m}
variable {h lam : ℝ}

theorem scale_bounds (hh : 0 < h) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {t : ℝ} (ht : 0 ≤ t) (hth : t ≤ h) :
    0 < scale h lam t ∧ scale h lam t ≤ 1 := by
  have hdiv : t / h ≤ 1 := (div_le_iff₀ hh).2 (by simpa using hth)
  rw [scale, mul_div_assoc]
  constructor
  · exact add_pos_of_pos_of_nonneg hlam_pos (mul_nonneg (by linarith) (div_nonneg ht hh.le))
  · have hb := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 1 - lam by linarith)
    linarith

private theorem strip_subset_model (C : SeamCollar B s) (hhε : h < C.ε) :
    strip s.delta h ⊆ seamModel s.delta C.ε := by
  rintro q ⟨h₀, hhq, hz⟩
  exact ⟨by rw [abs_of_nonneg h₀]; exact hhq.trans_lt hhε,
    hz.trans_lt (lt_add_of_pos_right _ C.ε_pos), Or.inr hz⟩

private theorem compressedStrip_subset (C : SeamCollar B s)
    (hh : 0 < h) (hlam_pos : 0 < lam) (hlam_lt : lam < 1) :
    compressedStrip s.delta h lam ⊆ strip s.delta h := by
  rintro q ⟨h₀, hq, hz⟩
  refine ⟨h₀, hq, hz.trans ?_⟩
  have hδ := lt_trans C.ε_pos C.ε_lt
  simpa using mul_le_mul_of_nonneg_right (scale_bounds hh hlam_pos hlam_lt h₀ hq).2 hδ.le

private theorem compressCoord_mem (hh : 0 < h) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {δ : ℝ} {q : ℂ × ℂ} (hq : q ∈ strip δ h) :
    compressCoord h lam q ∈ compressedStrip δ h lam := by
  rcases hq with ⟨h₀, hq, hz⟩
  have hp := (scale_bounds hh hlam_pos hlam_lt h₀ hq).1
  refine ⟨h₀, hq, ?_⟩
  change ‖scale h lam q.1.im • q.2‖ ≤ scale h lam q.1.im * δ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left hz hp.le

private theorem expandCoord_mem (hh : 0 < h) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {δ : ℝ} {q : ℂ × ℂ} (hq : q ∈ compressedStrip δ h lam) :
    expandCoord h lam q ∈ strip δ h := by
  rcases hq with ⟨h₀, hq, hz⟩
  have hp := (scale_bounds hh hlam_pos hlam_lt h₀ hq).1
  refine ⟨h₀, hq, ?_⟩
  change ‖(scale h lam q.1.im)⁻¹ • q.2‖ ≤ δ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  calc
    (scale h lam q.1.im)⁻¹ * ‖q.2‖ ≤ (scale h lam q.1.im)⁻¹ * (scale h lam q.1.im * δ) :=
      mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hp.le)
    _ = δ := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

/-- The model contains the compressed coordinates for every point of the closed strip. -/
theorem compressCoord_mem_model (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1) {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    compressCoord h lam q ∈ seamModel s.delta C.ε :=
  strip_subset_model C hhε (compressedStrip_subset C hh hlam_pos hlam_lt (compressCoord_mem hh hlam_pos hlam_lt hq))

theorem compressCoord_fst (h lam : ℝ) (q : ℂ × ℂ) :
    (compressCoord h lam q).1 = q.1 := rfl

theorem compressCoord_normal_zero (h lam : ℝ) {q : ℂ × ℂ} (hz : q.2 = 0) :
    compressCoord h lam q = q := by
  exact Prod.ext rfl (by simp [compressCoord, scaleNormal, hz])

theorem compressCoord_at_cutoff (hh : 0 < h) {q : ℂ × ℂ} (ht : q.1.im = h) :
    compressCoord h lam q = q := by
  refine Prod.ext rfl ?_
  change scale h lam q.1.im • q.2 = q.2
  have hr : scale h lam h = 1 := by
    rw [scale, mul_div_assoc, div_self hh.ne', mul_one]
    ring
  rw [ht, hr, one_smul]

private theorem normal_lt {δ : ℝ} (hδ : 0 < δ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {z : ℂ} (hz : ‖z‖ ≤ δ) : ‖lam • z‖ < δ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
  exact (mul_le_mul_of_nonneg_left hz hlam_pos.le).trans_lt (mul_lt_of_lt_one_left hδ hlam_lt)

/-- At depth zero the whole normal disk, including its rim, enters the open disk. -/
theorem compressCoord_at_seam_lt (C : SeamCollar B s) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {q : ℂ × ℂ} (ht : q.1.im = 0) (hz : ‖q.2‖ ≤ s.delta) :
    ‖(compressCoord h lam q).2‖ < s.delta := by
  simpa [compressCoord, scaleNormal, scale, ht] using normal_lt (lt_trans C.ε_pos C.ε_lt) hlam_pos hlam_lt hz

private theorem seamPoint_mem_model (C : SeamCollar B s) {q : ℂ × ℂ}
    (ht : q.1.im = 0) (hz : ‖q.2‖ ≤ s.delta) : q ∈ seamModel s.delta C.ε :=
  ⟨by simpa [ht] using C.ε_pos, hz.trans_lt (lt_add_of_pos_right _ C.ε_pos), Or.inr hz⟩

/-- The original and compressed depth-zero points read on the original child mark.
Both reads use the same circle parameter and the new normal is exactly `lam` times the old one. -/
theorem depthZero_read (C : SeamCollar B s) (h : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {q : ℂ × ℂ} (ht : q.1.im = 0) (hz : ‖q.2‖ ≤ s.delta) :
    ∃ a b : FiniteKinkPorts.OuterTorus s.count,
      a.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm (q.1.re : loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / s.delta) • q.2 ∧
      b.1 = a.1 ∧ (b.2 : ℂ) = lam • (a.2 : ℂ) ∧
      C.Γ q = s.childMark a ∧ C.Γ (compressCoord h lam q) = s.childMark b ∧
      C.Γ (compressCoord h lam q) ∉ physicalBoundary T m := by
  let q' := compressCoord h lam q
  have hq' : ‖q'.2‖ < s.delta := compressCoord_at_seam_lt C hlam_pos hlam_lt ht hz
  have hm' := seamPoint_mem_model C (q := q') ht hq'.le
  obtain ⟨a, ha₁, ha₂, ha⟩ := C.seam q (seamPoint_mem_model C ht hz) ht hz
  obtain ⟨b, hb₁, hb₂, hb⟩ := C.seam q' hm' ht hq'.le
  refine ⟨a, b, ha₁, ha₂, hb₁.trans ha₁.symm, ?_, ha, hb, ?_⟩
  · rw [ha₂, hb₂]
    change (normalRadius / s.delta) • ((scale h lam q.1.im) • q.2) =
      lam • ((normalRadius / s.delta) • q.2)
    rw [ht, scale, mul_zero, zero_div, add_zero, smul_comm]
  · intro hx
    rcases (C.boundary q' hm').1 hx with hl | hr
    · exact (not_le.mpr hq') hl.2
    · exact (ne_of_lt hq') hr.2

/-- The collar's one-period law iterates over every integer, with depth and normal fixed. -/
private theorem gamma_eq_of_coordinates (C : SeamCollar B s) {p q : ℂ × ℂ}
    (hp : p ∈ seamModel s.delta C.ε) (hz : q.2 = p.2) (ht : q.1.im = p.1.im)
    {n : ℤ} (hr : q.1.re = p.1.re + n) : C.Γ q = C.Γ p := by
  let f := fun u : ℝ => C.Γ (⟨u, p.1.im⟩, p.2)
  have hp' (u : ℝ) : (⟨u, p.1.im⟩, p.2) ∈ seamModel s.delta C.ε := hp
  have hf : Function.Periodic f 1 := by
    intro u
    have h : (⟨u, p.1.im⟩ : ℂ) + 1 = ⟨u + 1, p.1.im⟩ :=
      Complex.ext (by simp) (by simp)
    simpa only [f, h] using C.periodic (⟨u, p.1.im⟩, p.2) (hp' u)
  have hq : (⟨p.1.re + n, p.1.im⟩, p.2) = q :=
    Prod.ext (Complex.ext hr.symm ht.symm) hz.symm
  have he : f (p.1.re + n) = f p.1.re := by
    simpa only [mul_one] using hf.int_mul n p.1.re
  simpa only [f, hq, Complex.eta] using he

private theorem mem_center_window (q : ℂ × ℂ) : q ∈ phaseWindow q.1.re := by
  change |q.1.re - q.1.re| < 1 / 4
  norm_num

private theorem continuousOn_gamma (C : SeamCollar B s) :
    ContinuousOn C.Γ (seamModel s.delta C.ε) := by
  intro q hq
  have ho : IsOpen (phaseWindow q.1.re) :=
    isOpen_lt ((Complex.continuous_re.comp continuous_fst).sub continuous_const).abs continuous_const
  have hc : ContinuousOn C.Γ (seamModel s.delta C.ε ∩ phaseWindow q.1.re) :=
    continuousOn_iff_continuous_domRestrict.mpr (C.emb q.1.re).continuous
  exact (hc q ⟨hq, mem_center_window q⟩).mono_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (mem_center_window q))))

private def descend (C : SeamCollar B s) (A : Set (ℂ × ℂ)) (f : ℝ → ℝ) (y : Stage T m) :
    Stage T m :=
  C.Γ (scaleNormal f (Function.invFunOn C.Γ A y))

private theorem descend_apply (C : SeamCollar B s) {A : Set (ℂ × ℂ)} {f : ℝ → ℝ}
    (hA : A ⊆ seamModel s.delta C.ε) (hF : MapsTo (scaleNormal f) A (seamModel s.delta C.ε))
    {q : ℂ × ℂ} (hq : q ∈ A) :
    descend C A f (C.Γ q) = C.Γ (scaleNormal f q) := by
  let p := Function.invFunOn C.Γ A (C.Γ q)
  have hp : p ∈ A := Function.invFunOn_apply_mem hq
  have he : C.Γ p = C.Γ q := Function.invFunOn_apply_eq hq
  obtain ⟨hz, ht, n, hr⟩ := C.inj _ (hA hq) _ (hA hp) he.symm
  apply gamma_eq_of_coordinates C (hF hq) (n := n)
  · change f p.1.im • p.2 = f q.1.im • q.2
    rw [ht, hz]
  · exact ht
  · exact hr

/-- Local phase lifts of points of the actual image stay in the strip, by injectivity modulo phase.
On each such window the descent is a continuous map in the original coordinates. -/
private theorem continuousOn_descend (C : SeamCollar B s) {A : Set (ℂ × ℂ)} {f : ℝ → ℝ}
    (hA : A ⊆ seamModel s.delta C.ε)
    (hInvariant : ∀ ⦃p q : ℂ × ℂ⦄, p ∈ A → q.2 = p.2 → q.1.im = p.1.im → q ∈ A)
    (hF : MapsTo (scaleNormal f) A (seamModel s.delta C.ε))
    (hf : ContinuousOn (scaleNormal f) A) :
    ContinuousOn (descend C A f) (C.Γ '' A) := by
  rintro _ ⟨q, hq, rfl⟩
  let W := seamModel s.delta C.ε ∩ phaseWindow q.1.re
  let ΓW := fun u : W => C.Γ u
  let V := C.Γ '' A
  let qw : W := ⟨q, hA hq, mem_center_window q⟩
  have hpre : MapsTo (Subtype.val : W → ℂ × ℂ) (ΓW ⁻¹' V) A := by
    rintro u ⟨p, hp, he⟩
    obtain ⟨hz, ht, _⟩ := C.inj p (hA hp) u u.property.1 he
    exact hInvariant hp hz ht
  have hc : ContinuousOn (descend C A f ∘ ΓW) (ΓW ⁻¹' V) := by
    refine (((continuousOn_gamma C).comp hf hF).comp
      continuous_subtype_val.continuousOn hpre).congr ?_
    intro u hu
    exact descend_apply C hA hF (hpre hu)
  have hl := hc qw (show qw ∈ ΓW ⁻¹' V from ⟨q, hq, rfl⟩)
  change ContinuousWithinAt (descend C A f) V (ΓW qw)
  unfold ContinuousWithinAt Filter.Tendsto at hl ⊢
  rw [← (C.emb q.1.re).map_nhdsWithin_preimage_eq V qw, Filter.map_map]
  exact hl

private theorem continuous_scale (h lam : ℝ) : Continuous (scale h lam) :=
  continuous_const.add ((continuous_const.mul continuous_id).div_const h)

private theorem continuousOn_compressCoord :
    ContinuousOn (compressCoord h lam) (strip s.delta h) :=
  (continuous_fst.prodMk (((continuous_scale h lam).comp
    (Complex.continuous_im.comp continuous_fst)).smul continuous_snd)).continuousOn

private theorem continuousOn_expandCoord (hh : 0 < h) (hlam_pos : 0 < lam) (hlam_lt : lam < 1) :
    ContinuousOn (expandCoord h lam) (compressedStrip s.delta h lam) := by
  have hc : ContinuousOn (fun q : ℂ × ℂ => (scale h lam q.1.im)⁻¹)
      (compressedStrip s.delta h lam) :=
    ((continuous_scale h lam).comp (Complex.continuous_im.comp continuous_fst)).continuousOn.inv₀
      fun _ hq => (scale_bounds hh hlam_pos hlam_lt hq.1 hq.2.1).1.ne'
  exact continuous_fst.continuousOn.prodMk (hc.smul continuous_snd.continuousOn)

private theorem expand_compress (hh : 0 < h) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {q : ℂ × ℂ} (h₀ : 0 ≤ q.1.im) (ht : q.1.im ≤ h) :
    expandCoord h lam (compressCoord h lam q) = q := by
  refine Prod.ext rfl ?_
  change (scale h lam q.1.im)⁻¹ • (scale h lam q.1.im • q.2) = q.2
  rw [smul_smul, inv_mul_cancel₀ (scale_bounds hh hlam_pos hlam_lt h₀ ht).1.ne', one_smul]

private theorem compress_expand (hh : 0 < h) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {q : ℂ × ℂ} (h₀ : 0 ≤ q.1.im) (ht : q.1.im ≤ h) :
    compressCoord h lam (expandCoord h lam q) = q := by
  refine Prod.ext rfl ?_
  change scale h lam q.1.im • ((scale h lam q.1.im)⁻¹ • q.2) = q.2
  rw [smul_smul, mul_inv_cancel₀ (scale_bounds hh hlam_pos hlam_lt h₀ ht).1.ne', one_smul]

private theorem descend_compress_apply (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1) {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    descend C (strip s.delta h) (scale h lam) (C.Γ q) = C.Γ (compressCoord h lam q) :=
  descend_apply C (strip_subset_model C hhε)
    (fun _ hp => compressCoord_mem_model C hh hhε hlam_pos hlam_lt hp) hq

private theorem descend_expand_apply (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {q : ℂ × ℂ} (hq : q ∈ compressedStrip s.delta h lam) :
    descend C (compressedStrip s.delta h lam) (fun t => (scale h lam t)⁻¹) (C.Γ q) =
      C.Γ (expandCoord h lam q) :=
  descend_apply C ((compressedStrip_subset C hh hlam_pos hlam_lt).trans (strip_subset_model C hhε))
    (fun _ hp => strip_subset_model C hhε (expandCoord_mem hh hlam_pos hlam_lt hp)) hq

/-- The actual closed strip is homeomorphic to its image with the compressed normal bound. -/
def compression (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1) :
    (C.Γ '' strip s.delta h : Set (Stage T m)) ≃ₜ
      (C.Γ '' compressedStrip s.delta h lam : Set (Stage T m)) where
  toFun y := ⟨descend C (strip s.delta h) (scale h lam) y, by
    obtain ⟨q, hq, he⟩ := y.property
    rw [← he, descend_compress_apply C hh hhε hlam_pos hlam_lt hq]
    exact ⟨compressCoord h lam q, compressCoord_mem hh hlam_pos hlam_lt hq, rfl⟩⟩
  invFun y := ⟨descend C (compressedStrip s.delta h lam) (fun t => (scale h lam t)⁻¹) y, by
    obtain ⟨q, hq, he⟩ := y.property
    rw [← he, descend_expand_apply C hh hhε hlam_pos hlam_lt hq]
    exact ⟨expandCoord h lam q, expandCoord_mem hh hlam_pos hlam_lt hq, rfl⟩⟩
  left_inv y := by
    obtain ⟨q, hq, he⟩ := y.property
    apply Subtype.ext
    change descend C (compressedStrip s.delta h lam) (fun t => (scale h lam t)⁻¹)
      (descend C (strip s.delta h) (scale h lam) y) = y.val
    rw [← he, descend_compress_apply C hh hhε hlam_pos hlam_lt hq,
      descend_expand_apply C hh hhε hlam_pos hlam_lt (compressCoord_mem hh hlam_pos hlam_lt hq),
      expand_compress hh hlam_pos hlam_lt hq.1 hq.2.1]
  right_inv y := by
    obtain ⟨q, hq, he⟩ := y.property
    apply Subtype.ext
    change descend C (strip s.delta h) (scale h lam)
      (descend C (compressedStrip s.delta h lam) (fun t => (scale h lam t)⁻¹) y) = y.val
    rw [← he, descend_expand_apply C hh hhε hlam_pos hlam_lt hq,
      descend_compress_apply C hh hhε hlam_pos hlam_lt (expandCoord_mem hh hlam_pos hlam_lt hq),
      compress_expand hh hlam_pos hlam_lt hq.1 hq.2.1]
  continuous_toFun := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    refine (continuousOn_iff_continuous_domRestrict (s := C.Γ '' strip s.delta h)
      (f := descend C (strip s.delta h) (scale h lam))).mp ?_
    apply continuousOn_descend C (strip_subset_model C hhε) _ _ continuousOn_compressCoord
    · intro p q hp hz ht
      simpa only [strip, mem_ofPred_eq, hz, ht] using hp
    · exact fun _ hq => compressCoord_mem_model C hh hhε hlam_pos hlam_lt hq
  continuous_invFun := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    refine (continuousOn_iff_continuous_domRestrict (s := C.Γ '' compressedStrip s.delta h lam)
      (f := descend C (compressedStrip s.delta h lam) (fun t => (scale h lam t)⁻¹))).mp ?_
    apply continuousOn_descend C
      ((compressedStrip_subset C hh hlam_pos hlam_lt).trans (strip_subset_model C hhε)) _ _
      (continuousOn_expandCoord hh hlam_pos hlam_lt)
    · intro p q hp hz ht
      simpa only [compressedStrip, mem_ofPred_eq, hz, ht] using hp
    · exact fun _ hq => strip_subset_model C hhε (expandCoord_mem hh hlam_pos hlam_lt hq)

/-- Compression as a map of the actual strip into the original stage. -/
def compressionMap (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1) :
    (C.Γ '' strip s.delta h : Set (Stage T m)) → Stage T m :=
  fun y => (compression C hh hhε hlam_pos hlam_lt y).val

section
variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
variable (hlam_pos : 0 < lam) (hlam_lt : lam < 1)

theorem compressionMap_apply {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    compressionMap C hh hhε hlam_pos hlam_lt ⟨C.Γ q, q, hq, rfl⟩ =
      C.Γ (q.1, scale h lam q.1.im • q.2) :=
  descend_compress_apply C hh hhε hlam_pos hlam_lt hq

theorem compression_symm_apply {q : ℂ × ℂ} (hq : q ∈ compressedStrip s.delta h lam) :
    ((compression C hh hhε hlam_pos hlam_lt).symm ⟨C.Γ q, q, hq, rfl⟩ : Stage T m) =
      C.Γ (q.1, (scale h lam q.1.im)⁻¹ • q.2) :=
  descend_expand_apply C hh hhε hlam_pos hlam_lt hq

theorem isEmbedding_compressionMap : IsEmbedding (compressionMap C hh hhε hlam_pos hlam_lt) :=
  IsEmbedding.subtypeVal.comp (compression C hh hhε hlam_pos hlam_lt).isEmbedding

theorem range_compressionMap :
    range (compressionMap C hh hhε hlam_pos hlam_lt) = C.Γ '' compressedStrip s.delta h lam := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact (compression C hh hhε hlam_pos hlam_lt p).property
  · intro hy
    obtain ⟨p, hp⟩ := (compression C hh hhε hlam_pos hlam_lt).surjective ⟨y, hy⟩
    exact ⟨p, congrArg Subtype.val hp⟩

theorem compressionMap_at_cutoff {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) (ht : q.1.im = h) :
    compressionMap C hh hhε hlam_pos hlam_lt ⟨C.Γ q, q, hq, rfl⟩ = C.Γ q := by
  calc
    _ = C.Γ (compressCoord h lam q) := compressionMap_apply C hh hhε hlam_pos hlam_lt hq
    _ = C.Γ q := congrArg C.Γ (compressCoord_at_cutoff hh ht)

theorem compressionMap_normal_zero {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) (hz : q.2 = 0) :
    compressionMap C hh hhε hlam_pos hlam_lt ⟨C.Γ q, q, hq, rfl⟩ = C.Γ q := by
  calc
    _ = C.Γ (compressCoord h lam q) := compressionMap_apply C hh hhε hlam_pos hlam_lt hq
    _ = C.Γ q := congrArg C.Γ (compressCoord_normal_zero h lam hz)

end

private theorem childMark_injective (s : SeamIndex T m) : Function.Injective s.childMark :=
  (blockIn_injective T m (s.d + 1) s.hd s.w).comp
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark (T.sign (s.d + 1) s.w)).injective

/-- Every original mark parameter has a depth-zero collar lift with the corresponding rescaled normal. -/
private theorem mark_lift (C : SeamCollar B s) (a : FiniteKinkPorts.OuterTorus s.count) :
    ∃ q : ℂ × ℂ, q.1.im = 0 ∧ ‖q.2‖ ≤ s.delta ∧ C.Γ q = s.childMark a := by
  obtain ⟨u, hu⟩ := (QuotientAddGroup.mk_surjective (α := ℝ) (s := AddSubgroup.zmultiples (1 : ℝ)))
    (FiniteOuterCoordinates.circleCoordinate s.count a.1)
  change (u : loopCircle) = FiniteOuterCoordinates.circleCoordinate s.count a.1 at hu
  let q : ℂ × ℂ := (⟨u, 0⟩, (s.delta / normalRadius) • (a.2 : ℂ))
  have hδ : 0 < s.delta := lt_trans C.ε_pos C.ε_lt
  have hR : 0 < normalRadius := by norm_num [normalRadius]
  have hq : ‖q.2‖ ≤ s.delta := by
    change ‖(s.delta / normalRadius) • (a.2 : ℂ)‖ ≤ s.delta
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ hR)]
    calc
      s.delta / normalRadius * ‖(a.2 : ℂ)‖ ≤ s.delta / normalRadius * normalRadius :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp a.2.property) (div_pos hδ hR).le
      _ = s.delta := div_mul_cancel₀ _ hR.ne'
  have ht : q.1.im = 0 := rfl
  obtain ⟨b, hb₁, hb₂, hb⟩ := C.seam q (seamPoint_mem_model C ht hq) ht hq
  have hba : b = a := by
    apply Prod.ext
    · rw [hb₁]
      change (FiniteOuterCoordinates.circleCoordinate s.count).symm (u : loopCircle) = a.1
      rw [hu, Homeomorph.symm_apply_apply]
    · apply Subtype.ext
      rw [hb₂]
      change (normalRadius / s.delta) • ((s.delta / normalRadius) • (a.2 : ℂ)) = (a.2 : ℂ)
      rw [smul_smul, show normalRadius / s.delta * (s.delta / normalRadius) = 1 by
        field_simp, one_smul]
  exact ⟨q, ht, hq, hb.trans (congrArg s.childMark hba)⟩

/-- The same circle point with its normal coordinate multiplied by the compression factor. -/
def compressMark {n : ℕ} (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (a : FiniteKinkPorts.OuterTorus n) : FiniteKinkPorts.OuterTorus n :=
  (a.1, ⟨lam • (a.2 : ℂ), mem_closedBall_zero_iff.mpr
    (normal_lt (by norm_num [normalRadius]) hlam_pos hlam_lt
      (mem_closedBall_zero_iff.mp a.2.property)).le⟩)

/-- On every original child mark parameter, the actual strip map scales only the normal.
The map is evaluated at the original mark itself, with its membership in the actual strip image. -/
theorem compressionMap_childMark (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1) (a : FiniteKinkPorts.OuterTorus s.count) :
    let b := compressMark lam hlam_pos hlam_lt a
    ∃ ha : s.childMark a ∈ C.Γ '' strip s.delta h,
      compressionMap C hh hhε hlam_pos hlam_lt ⟨s.childMark a, ha⟩ = s.childMark b ∧
      ‖(b.2 : ℂ)‖ < normalRadius ∧ s.childMark b ∉ physicalBoundary T m := by
  obtain ⟨q, ht, hz, hmark⟩ := mark_lift C a
  have hq : q ∈ strip s.delta h := ⟨ht.ge, ht ▸ hh.le, hz⟩
  obtain ⟨a', b, _, _, hb₁, hb₂, ha', hb, havoid⟩ := depthZero_read C h hlam_pos hlam_lt ht hz
  have he : a' = a := childMark_injective s (ha'.symm.trans hmark)
  subst a'
  have hb' : b = compressMark lam hlam_pos hlam_lt a := Prod.ext hb₁ (Subtype.ext hb₂)
  subst b
  have hlt : ‖lam • (a.2 : ℂ)‖ < normalRadius :=
    normal_lt (by norm_num [normalRadius]) hlam_pos hlam_lt
      (mem_closedBall_zero_iff.mp a.2.property)
  refine ⟨⟨q, hq, hmark⟩, ?_, hlt, hb ▸ havoid⟩
  have hp : (⟨s.childMark a, q, hq, hmark⟩ : ↑(C.Γ '' strip s.delta h)) =
      ⟨C.Γ q, q, hq, rfl⟩ := Subtype.ext hmark.symm
  rw [hp]
  exact (compressionMap_apply C hh hhε hlam_pos hlam_lt hq).trans hb

end Poincare4D.SmoothStageLead.SeamCompression
