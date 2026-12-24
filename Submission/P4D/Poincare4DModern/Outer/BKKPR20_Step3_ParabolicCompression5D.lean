import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_OuterCollarsAndDualsBuild5D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CollarChart4D
import Submission.P4D.Poincare4DModern.DiffTop.SmoothFlow

set_option maxSynthPendingDepth 3

noncomputable section


/-! The thick rectangular Whitney collar can be squeezed into an arbitrarily thin
neighborhood of the parabolic Whitney-circle boundary, preserving both complete
crossing sheets. The squeeze is smooth and everywhere regular; its two saturation
functions have explicit smooth local left inverses. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace

private def squeeze (p t : ℝ) : ℝ := t / Real.sqrt (t^2 + p^2)
private def unsqueeze (p v : ℝ) : ℝ := p*v / Real.sqrt (1-v^2)

private lemma squeeze_sq {p : ℝ} (hp : 0 < p) (t : ℝ) :
    squeeze p t ^ 2 = t^2/(t^2+p^2) := by
  unfold squeeze
  rw [div_pow, Real.sq_sqrt (by positivity)]

private lemma squeeze_abs_lt_one {p : ℝ} (hp : 0 < p) (t : ℝ) : |squeeze p t| < 1 := by
  have h : squeeze p t ^ 2 < 1 := by rw [squeeze_sq hp]; exact (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos hp])
  by_contra! hne
  nlinarith [sq_abs (squeeze p t), abs_nonneg (squeeze p t)]

private lemma unsqueeze_squeeze {p : ℝ} (hp : 0 < p) (t : ℝ) :
    unsqueeze p (squeeze p t) = t := by
  have hden : 0 < t^2+p^2 := by positivity
  have h : 1-squeeze p t^2 = p^2/(t^2+p^2) := by rw [squeeze_sq hp]; field_simp; ring
  rw [unsqueeze, h, Real.sqrt_div (sq_nonneg p), Real.sqrt_sq hp.le]
  unfold squeeze
  field_simp [Real.sqrt_ne_zero'.mpr hden, hp.ne']

private lemma contDiff_squeeze {p : ℝ} (hp : 0 < p) : ContDiff ℝ ∞ (squeeze p) := by
  unfold squeeze
  exact contDiff_id.div (((contDiff_id.pow 2).add contDiff_const).sqrt fun t => by positivity)
    (fun t => Real.sqrt_ne_zero'.mpr (by positivity))

private lemma contDiffAt_unsqueeze {p v : ℝ} (hv : |v| < 1) : ContDiffAt ℝ ∞ (unsqueeze p) v := by
  have hv' : 0 < 1-v^2 := by nlinarith [sq_abs v, abs_nonneg v]
  unfold unsqueeze
  exact (contDiffAt_const.mul contDiffAt_id).div ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hv'.ne')
    (Real.sqrt_ne_zero'.mpr hv')

private lemma squeeze_injective {p : ℝ} (hp : 0 < p) : Function.Injective (squeeze p) :=
  fun x y he => (unsqueeze_squeeze hp x).symm.trans ((congrArg (unsqueeze p) he).trans (unsqueeze_squeeze hp y))

private lemma one_sub_abs_squeeze_le {p : ℝ} (hp : 0 < p) (t : ℝ) :
    1-|squeeze p t| ≤ p^2/(t^2+p^2) := by
  have hab := squeeze_abs_lt_one hp t
  have he : 1 - squeeze p t ^ 2 = p^2 / (t^2 + p^2) := by
    rw [squeeze_sq hp]; field_simp [show t^2+p^2 ≠ 0 by positivity]; ring
  rw [← he]
  nlinarith [sq_abs (squeeze p t), abs_nonneg (squeeze p t),
    mul_nonneg (abs_nonneg (squeeze p t)) (show 0 ≤ 1-|squeeze p t| by linarith)]

private def lensX (p s : ℝ) : ℝ := Real.sqrt (1+p^2) * squeeze p s
private def lensScale (p s : ℝ) : ℝ := p^2/(s^2+p^2)
private def lensAmp (p s : ℝ) : ℝ := lensScale p s * Real.sqrt ((1-s^2)^2+p^2)

private lemma lensScale_pos {p : ℝ} (hp : 0 < p) (s : ℝ) : 0 < lensScale p s := by unfold lensScale; positivity
private lemma lensScale_le_one {p : ℝ} (hp : 0 < p) (s : ℝ) : lensScale p s ≤ 1 := by
  unfold lensScale; exact (div_le_one (by positivity)).mpr (by linarith [sq_nonneg s])

private lemma lensAmp_pos {p : ℝ} (hp : 0 < p) (s : ℝ) : 0 < lensAmp p s := by
  unfold lensAmp; positivity [lensScale_pos hp s]

private lemma lensX_identity {p : ℝ} (hp : 0 < p) (s : ℝ) :
    1 - lensX p s ^ 2 = lensScale p s * (1-s^2) := by
  unfold lensX lensScale
  rw [mul_pow, Real.sq_sqrt (by positivity), squeeze_sq hp]
  field_simp [show s^2+p^2 ≠ 0 by positivity]; ring

private lemma lensX_one {p : ℝ} (hp : 0 < p) : lensX p 1 = 1 := by
  unfold lensX squeeze
  rw [one_pow]
  field_simp [Real.sqrt_ne_zero'.mpr (show 0 < 1+p^2 by positivity)]

private lemma lensX_neg_one {p : ℝ} (hp : 0 < p) : lensX p (-1) = -1 := by
  unfold lensX squeeze
  rw [show (-1:ℝ)^2=1 by norm_num]
  field_simp [Real.sqrt_ne_zero'.mpr (show 0 < 1+p^2 by positivity)]

private def lensSqueeze (p : ℝ) (z : Euc4) : Euc4 :=
  Core.mkEuc4 (p*z 0) (lensX p (z 1)) (lensAmp p (z 1) * squeeze p (z 2)) (p*z 3)

private def lensRecoverX (p : ℝ) (z : Euc4) : ℝ := unsqueeze p (z 1 / Real.sqrt (1+p^2))
private def lensSqueezeInv (p : ℝ) (z : Euc4) : Euc4 :=
  Core.mkEuc4 (z 0/p) (lensRecoverX p z)
    (unsqueeze p (z 2 / lensAmp p (lensRecoverX p z))) (z 3/p)

private lemma lensRecoverX_lensSqueeze {p : ℝ} (hp : 0 < p) (z : Euc4) :
    lensRecoverX p (lensSqueeze p z) = z 1 := by
  unfold lensRecoverX lensSqueeze
  simp only [mkEuc4_apply_1,lensX]
  rw [mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by positivity)),unsqueeze_squeeze hp]

private lemma lensSqueezeInv_left {p : ℝ} (hp : 0 < p) :
    Function.LeftInverse (lensSqueezeInv p) (lensSqueeze p) := by
  intro z
  ext i; fin_cases i
  · simp [lensSqueezeInv,lensSqueeze,hp.ne']
  · exact lensRecoverX_lensSqueeze hp z
  · unfold lensSqueezeInv
    simp only [mkEuc4_apply_2,lensRecoverX_lensSqueeze hp]
    change unsqueeze p (lensAmp p (z 1)*squeeze p (z 2)/lensAmp p (z 1)) = z 2
    rw [mul_div_cancel_left₀ _ (lensAmp_pos hp _).ne',unsqueeze_squeeze hp]
  · simp [lensSqueezeInv,lensSqueeze,hp.ne']

private lemma coord_cd (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma lensAmp_cd {p : ℝ} (hp : 0 < p) : ContDiff ℝ ∞ (lensAmp p) := by
  unfold lensAmp lensScale
  refine (contDiff_const.div ((contDiff_id.pow 2).add contDiff_const) (fun s => by positivity)).mul ?_
  exact (((contDiff_const.sub (contDiff_id.pow 2)).pow 2).add contDiff_const).sqrt (fun s => by positivity)

private lemma lensSqueeze_cd {p : ℝ} (hp : 0 < p) : ContDiff ℝ ∞ (lensSqueeze p) := by
  unfold lensSqueeze
  exact contDiff_mkEuc4 (contDiff_const.mul (coord_cd 0))
    (contDiff_const.mul ((contDiff_squeeze hp).comp (coord_cd 1)))
    (((lensAmp_cd hp).comp (coord_cd 1)).mul ((contDiff_squeeze hp).comp (coord_cd 2)))
    (contDiff_const.mul (coord_cd 3))

private lemma lensSqueezeInv_cdAt {p : ℝ} (hp : 0 < p) (z : Euc4) :
    ContDiffAt ℝ ∞ (lensSqueezeInv p) (lensSqueeze p z) := by
  let w := lensSqueeze p z
  have hX : lensRecoverX p w = z 1 := lensRecoverX_lensSqueeze hp z
  have hXarg : w 1 / Real.sqrt (1+p^2) = squeeze p (z 1) := by
    dsimp [w,lensSqueeze,lensX]; exact mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by positivity))
  have hXcd : ContDiffAt ℝ ∞ (lensRecoverX p) w :=
    (contDiffAt_unsqueeze (p:=p) (by rw [hXarg]; exact squeeze_abs_lt_one hp _)).comp w
      ((coord_cd 1).contDiffAt.div_const _)
  have hamp := (lensAmp_cd hp).contDiffAt.comp w hXcd
  have harg : w 2/lensAmp p (lensRecoverX p w) = squeeze p (z 2) := by
    rw [hX]; dsimp [w,lensSqueeze]
    exact mul_div_cancel_left₀ _ (lensAmp_pos hp _).ne'
  have hy := (contDiffAt_unsqueeze (p:=p) (by change |w 2/lensAmp p (lensRecoverX p w)| < 1; rw [harg]; exact squeeze_abs_lt_one hp _)).comp w
    ((coord_cd 2).contDiffAt.div hamp (lensAmp_pos hp _).ne')
  unfold lensSqueezeInv
  have hp0 : ContDiffAt ℝ ∞ (fun v : Euc4 => v 0 / p) w := (coord_cd 0).contDiffAt.div_const _
  have hp3 : ContDiffAt ℝ ∞ (fun v : Euc4 => v 3 / p) w := (coord_cd 3).contDiffAt.div_const _
  let H : Euc4 → (Fin 4 → ℝ) := fun v => ![v 0/p,lensRecoverX p v,
    unsqueeze p (v 2/lensAmp p (lensRecoverX p v)),v 3/p]
  have hH : ContDiffAt ℝ ∞ H w := by
    rw [contDiffAt_pi]
    intro i; fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp w hH

private lemma bijective_fderiv_of_smooth_leftInv {f g : Euc4 → Euc4} (h : Function.LeftInverse g f)
    {z : Euc4} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z)) :
    Function.Bijective (fderiv ℝ f z) := by
  have hcomp : g ∘ f = id := funext h
  have hD := (hg.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [hcomp,fderiv_id] at hD
  have hi : Function.Injective (fderiv ℝ f z) := by
    intro a b hab
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hD
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hD
    simp only [ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply] at ha hb
    rw [hab] at ha
    exact ha.trans hb.symm
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

private lemma lensSqueeze_bij {p : ℝ} (hp : 0 < p) (z : Euc4) :
    Function.Bijective (fderiv ℝ (lensSqueeze p) z) :=
  bijective_fderiv_of_smooth_leftInv (lensSqueezeInv_left hp)
    ((lensSqueeze_cd hp).differentiable (by simp) z)
    ((lensSqueezeInv_cdAt hp z).differentiableAt (by simp))

private def whitneyToLens (z : Euc4) : Euc4 :=
  Core.mkEuc4 (z 2) (Real.sqrt 2*z 0) (2*z 1 - 3 + 2*z 0^2) (z 3)
private def lensToWhitney (z : Euc4) : Euc4 :=
  Core.mkEuc4 (z 1/Real.sqrt 2) ((z 2+3-z 1^2)/2) (z 0) (z 3)

private lemma whitneyToLens_left : Function.LeftInverse lensToWhitney whitneyToLens := by
  intro z; ext i; fin_cases i
  · simp [lensToWhitney,whitneyToLens]
  · change (2*z 1-3+2*z 0^2+3-(Real.sqrt 2*z 0)^2)/2=z 1
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; ring
  · rfl
  · rfl

private lemma whitneyToLens_cd : ContDiff ℝ ∞ whitneyToLens := by
  unfold whitneyToLens
  exact contDiff_mkEuc4 (coord_cd 2) (contDiff_const.mul (coord_cd 0))
    (((contDiff_const.mul (coord_cd 1)).sub contDiff_const).add (contDiff_const.mul ((coord_cd 0).pow 2)))
    (coord_cd 3)
private lemma lensToWhitney_cd : ContDiff ℝ ∞ lensToWhitney := by
  unfold lensToWhitney
  exact contDiff_mkEuc4 ((coord_cd 1).div_const _) (((coord_cd 2).add contDiff_const |>.sub ((coord_cd 1).pow 2)).div_const _)
    (coord_cd 0) (coord_cd 3)

private lemma whitneyToLens_bij (z : Euc4) : Function.Bijective (fderiv ℝ whitneyToLens z) :=
  bijective_fderiv_of_smooth_leftInv whitneyToLens_left
    (whitneyToLens_cd.differentiable (by simp) z) (lensToWhitney_cd.differentiable (by simp) _)

/-- A global smooth injective comparison map of the two Euclidean collar models. -/
def whitneyLensCompression (p : ℝ) : Euc4 → Euc4 := lensSqueeze p ∘ whitneyToLens

lemma whitneyLensCompression_cd {p : ℝ} (hp : 0 < p) : ContDiff ℝ ∞ (whitneyLensCompression p) :=
  (lensSqueeze_cd hp).comp whitneyToLens_cd
lemma whitneyLensCompression_injective {p : ℝ} (hp : 0 < p) : Function.Injective (whitneyLensCompression p) :=
  (lensSqueezeInv_left hp).injective.comp whitneyToLens_left.injective
lemma whitneyLensCompression_bij {p : ℝ} (hp : 0 < p) (z : Euc4) :
    Function.Bijective (fderiv ℝ (whitneyLensCompression p) z) := by
  rw [whitneyLensCompression,fderiv_comp z ((lensSqueeze_cd hp).differentiable (by simp) _) (whitneyToLens_cd.differentiable (by simp) z)]
  exact (lensSqueeze_bij hp _).comp (whitneyToLens_bij z)

private lemma lensSquash_upper_eq {p : ℝ} (hp : 0 < p) (s t : ℝ) :
    lensAmp p s * squeeze p t = 1-lensX p s^2 ↔ t=1-s^2 := by
  have hR : 0 < Real.sqrt ((1-s^2)^2+p^2) := by positivity
  have hI : lensAmp p s * squeeze p (1-s^2) = 1-lensX p s^2 := by
    rw [lensX_identity hp]
    unfold lensAmp squeeze
    field_simp [hR.ne']
  constructor
  · intro h
    apply squeeze_injective hp
    exact mul_left_cancel₀ (lensAmp_pos hp s).ne' (h.trans hI.symm)
  · rintro rfl; exact hI

private lemma lensSquash_lower_eq {p : ℝ} (hp : 0 < p) (s t : ℝ) :
    lensAmp p s * squeeze p t = lensX p s^2-1 ↔ t=s^2-1 := by
  have hneg : squeeze p (-t) = -squeeze p t := by simp [squeeze, neg_div]
  constructor
  · intro h
    have he : lensAmp p s * squeeze p (-t) = 1-lensX p s^2 := by rw [hneg,mul_neg,h]; ring
    have ht := (lensSquash_upper_eq hp s (-t)).mp he
    linarith
  · intro h
    have ht : -t=1-s^2 := by linarith
    have he := (lensSquash_upper_eq hp s (-t)).mpr ht
    rw [hneg,mul_neg] at he
    linarith

/-- Exact preservation of the flat sheet (both membership directions). -/
lemma whitneyLensCompression_flat_iff {p : ℝ} (hp : 0 < p) (z : Euc4) :
    whitneyLensCompression p z ∈ range parabSheetF ↔ z 1 = 1 ∧ z 2 = 0 := by
  let w := whitneyLensCompression p z
  have hF : w ∈ range parabSheetF ↔ w 0 = 0 ∧ w 2 = w 1 ^ 2-1 := by
    constructor
    · rintro ⟨u,hu⟩; rw [← hu]; simp [parabSheetF]
    · rintro ⟨h0,h2⟩
      refine ⟨Core.mkEuc2 (w 1) (w 3),?_⟩
      ext i; fin_cases i <;> simp [parabSheetF,h0,h2]
  rw [hF]
  change p*z 2=0 ∧ lensAmp p (Real.sqrt 2*z 0)*squeeze p (2*z 1-3+2*z 0^2) =
    lensX p (Real.sqrt 2*z 0)^2-1 ↔ _
  rw [mul_eq_zero,lensSquash_lower_eq hp,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  constructor
  · rintro ⟨h0|h0,h1⟩
    · exact (hp.ne' h0).elim
    · exact ⟨by linarith,h0⟩
  · rintro ⟨h1,h0⟩
    exact ⟨Or.inr h0,by linarith⟩

/-- Exact preservation of the parabolic arch sheet. -/
lemma whitneyLensCompression_arch_iff {p : ℝ} (hp : 0 < p) (z : Euc4) :
    whitneyLensCompression p z ∈ range parabSheetG ↔ z 1 = 2-2*z 0^2 ∧ z 3 = 0 := by
  let w := whitneyLensCompression p z
  have hG : w ∈ range parabSheetG ↔ w 3 = 0 ∧ w 2 = 1-w 1^2 := by
    constructor
    · rintro ⟨u,hu⟩; rw [← hu]; simp [parabSheetG]
    · rintro ⟨h0,h2⟩
      refine ⟨Core.mkEuc2 (w 0) (w 1),?_⟩
      ext i; fin_cases i <;> simp [parabSheetG,h0,h2]
  rw [hG]
  change p*z 3=0 ∧ lensAmp p (Real.sqrt 2*z 0)*squeeze p (2*z 1-3+2*z 0^2) =
    1-lensX p (Real.sqrt 2*z 0)^2 ↔ _
  rw [mul_eq_zero,lensSquash_upper_eq hp,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  constructor
  · rintro ⟨h0|h0,h1⟩
    · exact (hp.ne' h0).elim
    · exact ⟨by linarith,h0⟩
  · rintro ⟨h1,h0⟩
    exact ⟨Or.inr h0,by linarith⟩

/-- Compact source carrier including the full thick collar and its closure. -/
def whitneyThickCompactCarrier : Set Euc4 :=
  whitneyCollarTubeParam '' (Set.univ ×ˢ Q3Closed (1 + 1/64))

lemma isCompact_whitneyThickCompactCarrier : IsCompact whitneyThickCompactCarrier := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  exact (isCompact_univ.prod (isCompact_Q3Closed _)).image continuous_whitneyCollarTubeParam

lemma closure_whitneyModelOuterThickOpen_sub_compactCarrier :
    closure whitneyModelOuterThickOpen ⊆ whitneyThickCompactCarrier :=
  closure_minimal (Set.image_mono (Set.prod_mono Subset.rfl (fun _ h => le_of_lt (show q3Gauge _ < 1+1/64 from h))))
    isCompact_whitneyThickCompactCarrier.isClosed

private lemma thickCarrier_bounds {z : Euc4} (hz : z ∈ whitneyThickCompactCarrier) :
    |z 0| ≤ 10 ∧ |z 2| ≤ 2 ∧ |z 3| ≤ 2 ∧ (1/32 : ℝ)^2 ≤ z 0^2+(z 1-3/2)^2 := by
  rcases hz with ⟨⟨θ,v⟩,⟨_,hv⟩,rfl⟩
  have hv0 : |v 0| ≤ 1 + 1/64 := (le_max_left _ _).trans hv
  have hv23 : Real.sqrt (v 1 ^ 2+v 2 ^ 2) ≤ 1+1/64 := (le_max_right _ _).trans hv
  have hv23' := Real.sq_sqrt (show 0 ≤ v 1^2+v 2^2 by positivity)
  have hθsq : θ.1 0^2+θ.1 1^2=1 := by
    have h := congrArg (fun t : ℝ => t^2) (norm_eq_one_of_boundaryS1 θ)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs,sq_abs] using h
  have hθ0 : |θ.1 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (θ.1 1)]
  have hr0 : 0 < whitneyCollarRad θ (v 0) := whitneyCollarRad_pos (abs_le.mp hv0).1
  have hrlo : (1/32 : ℝ) ≤ whitneyCollarRad θ (v 0) := by
    unfold whitneyCollarRad
    have hro := whitneyROut_bounds θ
    nlinarith [(abs_le.mp hv0).1,
      mul_nonneg (sub_nonneg.mpr (show 1/8 ≤ whitneyROut θ by linarith [hro.1]))
        (show 0 ≤ v 0+(1+1/64) by linarith [(abs_le.mp hv0).1])]
  have hrhi : whitneyCollarRad θ (v 0) ≤ 10 := by
    unfold whitneyCollarRad
    have hro := whitneyROut_bounds θ
    nlinarith [(abs_le.mp hv0).2,
      mul_nonneg (sub_nonneg.mpr (show 1/8 ≤ whitneyROut θ by linarith [hro.1]))
        (sub_nonneg.mpr (abs_le.mp hv0).2)]
  refine ⟨?_,?_,?_,?_⟩
  · change |whitneyCollarRad θ (v 0)*θ.1 0| ≤ 10
    rw [abs_mul,abs_of_pos hr0]
    exact (mul_le_mul_of_nonneg_left hθ0 hr0.le).trans (by simpa using hrhi)
  · change |v 1| ≤ 2
    rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg (v 1^2+v 2^2),sq_nonneg (v 2)]
  · change |v 2| ≤ 2
    rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg (v 1^2+v 2^2),sq_nonneg (v 1)]
  · change (1/32:ℝ)^2 ≤ (whitneyCollarRad θ (v 0)*θ.1 0)^2+
      (3/2+whitneyCollarRad θ (v 0)*θ.1 1-3/2)^2
    rw [add_sub_cancel_left,mul_pow,mul_pow,← mul_add,hθsq,mul_one]
    nlinarith

private lemma sqrt_sq_add_close {a p : ℝ} (hp : 0 < p) :
    |a| ≤ Real.sqrt (a^2+p^2) ∧ Real.sqrt (a^2+p^2) ≤ |a|+p := by
  have hsq := Real.sq_sqrt (show 0 ≤ a^2+p^2 by positivity)
  have hn := Real.sqrt_nonneg (a^2+p^2)
  refine ⟨?_,?_⟩ <;> nlinarith [sq_abs a,abs_nonneg a,mul_nonneg (abs_nonneg a) hp.le]

private lemma distance_of_coord_bound {x y : Euc4} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i : Fin 4, |x i-y i| ≤ a) : dist x y ≤ 2*a := by
  rw [dist_eq_norm]
  have hs (i : Fin 4) : (x i-y i)^2 ≤ a^2 := by
    rw [← sq_abs]; nlinarith [h i,abs_nonneg (x i-y i)]
  have hs' := EuclideanSpace.norm_sq_eq (x-y)
  simp only [Fin.sum_univ_four,PiLp.sub_apply,Real.norm_eq_abs,sq_abs] at hs'
  nlinarith [norm_nonneg (x-y),hs 0,hs 1,hs 2,hs 3]

set_option maxHeartbeats 1000000 in
private lemma compression_bdry_close {p : ℝ} (hp : 0 < p) (hp_small : p ≤ 1/100000000)
    {z : Euc4} (hz : z ∈ whitneyThickCompactCarrier) :
    ∃ y ∈ parabLensBdry4D, dist (whitneyLensCompression p z) y ≤ 6*p := by
  obtain ⟨hz0,hz2,hz3,hzhole⟩ := thickCarrier_bounds hz
  let s := Real.sqrt 2 * z 0
  let t := 2*z 1-3+2*z 0^2
  let a := 1-s^2
  let X := lensX p s
  let Y := lensAmp p s * squeeze p t
  let R := Real.sqrt (a^2+p^2)
  let d := lensScale p s
  have hssq : s^2=2*z 0^2 := by dsimp [s]; rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hs16 : |s| ≤ 16 := by nlinarith [hssq,sq_abs s,abs_nonneg s,sq_abs (z 0),abs_nonneg (z 0)]
  have hX : 1-X^2=d*a := lensX_identity hp s
  have hY : Y = d*R*squeeze p t := rfl
  have hd0 : 0 ≤ d := (lensScale_pos hp s).le
  have hd1 : d ≤ 1 := lensScale_le_one hp s
  have hR : |a|≤R ∧ R≤|a|+p := sqrt_sq_add_close (a:=a) hp
  have hR0 : 0≤R := Real.sqrt_nonneg (a^2+p^2)
  have hT := squeeze_abs_lt_one hp t
  have hpsq : p^2 ≤ p/100000000 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hp_small)]
  have hY0 : (whitneyLensCompression p z) 0 = p*z 2 := rfl
  have hY3 : (whitneyLensCompression p z) 3 = p*z 3 := rfl
  have hY1 : (whitneyLensCompression p z) 1 = X := rfl
  have hY2 : (whitneyLensCompression p z) 2 = Y := rfl
  have h0 : |(whitneyLensCompression p z) 0 - 0| ≤ 3*p := by
    rw [hY0,sub_zero,abs_mul,abs_of_pos hp]
    nlinarith [mul_le_mul_of_nonneg_left hz2 hp.le]
  have h3 : |(whitneyLensCompression p z) 3 - 0| ≤ 3*p := by
    rw [hY3,sub_zero,abs_mul,abs_of_pos hp]
    nlinarith [mul_le_mul_of_nonneg_left hz3 hp.le]
  by_cases hs : (1/100:ℝ) ≤ |s|
  · have hdsmall : d ≤ 10000*p^2 := by
      have hsq : (1/100:ℝ)^2 ≤ s^2 := by rw [← sq_abs s]; nlinarith only [hs,abs_nonneg s]
      change p^2/(s^2+p^2)≤10000*p^2
      apply (div_le_iff₀ (by positivity : 0 < s^2+p^2)).mpr
      nlinarith [mul_nonneg (sq_nonneg p) (show 0 ≤ s^2-(1/100:ℝ)^2 by linarith)]
    have ha : |a| ≤ 260 := by
      change |1-s^2|≤260; rw [abs_le]; constructor <;> nlinarith only [hs16,sq_abs s,abs_nonneg s,sq_nonneg s]
    have hR260 : R ≤ 261 := by linarith only [hR.2,ha,hp_small]
    have hXa : |1-X^2| ≤ p := by
      rw [hX,abs_mul,abs_of_nonneg hd0]
      have ht1 := mul_le_mul_of_nonneg_left ha hd0
      have ht2 := mul_le_mul_of_nonneg_right hdsmall (show 0 ≤ (260:ℝ) by norm_num)
      nlinarith
    have hYa : |Y| ≤ p := by
      rw [hY,abs_mul,abs_mul,abs_of_nonneg hd0,abs_of_nonneg hR0]
      have ht1 := mul_le_mul_of_nonneg_left hT.le (mul_nonneg hd0 hR0)
      have ht2 := mul_le_mul_of_nonneg_left hR260 hd0
      have ht3 := mul_le_mul_of_nonneg_right hdsmall (show (0:ℝ) ≤ 261 by norm_num)
      nlinarith
    have hXabs : |(|X|-1)| ≤ p := by
      have he : |1-X^2| = |(|X|-1)| * (|X|+1) := by
        rw [← sq_abs X,show 1-|X|^2 = -( (|X|-1)*(|X|+1)) by ring,abs_neg,abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ |X|+1)]
      rw [he] at hXa
      nlinarith [mul_nonneg (abs_nonneg (|X|-1)) (abs_nonneg X)]
    let e : ℝ := if 0 ≤ X then 1 else -1
    have heabs : |e|≤1 := by dsimp [e]; split <;> norm_num
    have hesq : e^2=1 := by dsimp [e]; split <;> norm_num
    have hXX : |X-e|≤3*p := by
      have he : |X-e|=|(|X|-1)| := by
        dsimp [e]; split_ifs with h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg (lt_of_not_ge h),show -X-1=-(X-(-1)) by ring,abs_neg]
      rw [he]; linarith
    refine ⟨Core.mkEuc4 0 e 0 0,⟨rfl,rfl,heabs,Or.inl (by change 0=e^2-1; rw [hesq]; norm_num)⟩,?_⟩
    have hc : ∀ i : Fin 4, |(whitneyLensCompression p z) i-(Core.mkEuc4 0 e 0 0) i|≤3*p := by
      intro i
      fin_cases i
      · exact h0
      · change |(whitneyLensCompression p z) 1-e|≤3*p
        rw [hY1]; exact hXX
      · change |(whitneyLensCompression p z) 2-0|≤3*p
        rw [hY2,sub_zero]; linarith only [hYa,hp]
      · exact h3
    have hh := distance_of_coord_bound (show 0≤3*p by positivity) hc
    linarith only [hh]
  · push_neg at hs
    have ha0 : 0 ≤ a := by change 0≤1-s^2; nlinarith only [hs,sq_abs s,abs_nonneg s]
    have ha1 : a ≤ 1 := by change 1-s^2≤1; nlinarith only [sq_nonneg s]
    have hXa : |X| ≤ 1 := by
      have hh := mul_nonneg hd0 ha0
      nlinarith only [hX,hh,sq_abs X,abs_nonneg X]
    have hzsmall : |z 0| ≤ 1/100 := by nlinarith only [hssq,hs,sq_abs s,sq_abs (z 0),abs_nonneg (z 0),abs_nonneg s]
    have hzc : (1/50:ℝ) ≤ |z 1-3/2| := by
      by_contra! hne
      nlinarith only [hzhole,hne,hzsmall,sq_abs (z 1-3/2),sq_abs (z 0),abs_nonneg (z 1-3/2),abs_nonneg (z 0)]
    have htbig : (1/32:ℝ) ≤ |t| := by
      by_contra! hne
      have ht' : t = 2*(z 1-3/2)+s^2 := by change 2*z 1-3+2*z 0^2=2*(z 1-3/2)+s^2; rw [hssq]; ring
      rcases (le_total (z 1-3/2) 0) with hneg|hpos
      · rw [abs_of_nonpos hneg] at hzc
        nlinarith only [ht',hzc,(abs_lt.mp hne).1,sq_abs s,abs_nonneg s,hs]
      · rw [abs_of_nonneg hpos] at hzc
        nlinarith only [ht',hzc,(abs_lt.mp hne).2,sq_nonneg s]
    have hR2 : R ≤ 2 := by rw [abs_of_nonneg ha0] at hR; linarith only [hR.2,ha1,hp_small]
    have htdev : 1-|squeeze p t| ≤ 1024*p^2 := by
      refine (one_sub_abs_squeeze_le hp t).trans ?_
      apply (div_le_iff₀ (by positivity : 0<t^2+p^2)).mpr
      have htsq : (1/32:ℝ)^2≤t^2 := by rw [← sq_abs t]; nlinarith only [htbig,abs_nonneg t]
      nlinarith [mul_nonneg (sq_nonneg p) (show 0 ≤ t^2-(1/32:ℝ)^2 by linarith)]
    have hYdev : |(|Y|-(1-X^2))| ≤ 3*p := by
      rw [hX,hY,abs_mul,abs_mul,abs_of_nonneg hd0,abs_of_nonneg hR0,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg hd0]
      have hRa0 : 0 ≤ R-a := by rw [abs_of_nonneg ha0] at hR; linarith [hR.1]
      have hRa1 : R-a ≤ p := by rw [abs_of_nonneg ha0] at hR; linarith [hR.2]
      have hRdev0 : 0 ≤ R*(1-|squeeze p t|) := mul_nonneg hR0 (by linarith)
      have hRdev := mul_le_mul_of_nonneg_left htdev hR0
      have hRdev' := mul_le_mul_of_nonneg_right hR2 (show 0 ≤ 1024*p^2 by positivity)
      have hEst : |(R*|squeeze p t| )-a| ≤ 3*p := by
        rw [abs_le]; constructor <;> nlinarith only [hRa0,hRa1,hRdev0,hRdev,hRdev',hpsq,hp]
      exact (mul_le_mul_of_nonneg_left hEst hd0).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hd1) hp.le])
    let e : ℝ := if 0 ≤ Y then 1-X^2 else X^2-1
    have he : e=X^2-1 ∨ e=1-X^2 := by dsimp [e]; split <;> tauto
    have hyclose : |Y-e| ≤ 3*p := by
      have heq : |Y-e|=|(|Y|-(1-X^2))| := by
        dsimp [e]; split_ifs with h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg (lt_of_not_ge h),show -Y-(1-X^2)=-(Y-(X^2-1)) by ring,abs_neg]
      rw [heq]; exact hYdev
    refine ⟨Core.mkEuc4 0 X e 0,⟨rfl,rfl,hXa,he⟩,?_⟩
    have hc : ∀ i : Fin 4, |(whitneyLensCompression p z) i-(Core.mkEuc4 0 X e 0) i|≤3*p := by
      intro i
      fin_cases i
      · exact h0
      · change |(whitneyLensCompression p z) 1-X|≤3*p
        rw [hY1,sub_self,abs_zero]; positivity
      · change |(whitneyLensCompression p z) 2-e|≤3*p
        rw [hY2]; exact hyclose
      · exact h3
    have hh := distance_of_coord_bound (show 0≤3*p by positivity) hc
    linarith only [hh]

/-- The compression maps the original Whitney circle onto the whole parabola lens boundary. -/
lemma parabLensBdry4D_sub_compressedOuterCollar {p : ℝ} (hp : 0 < p) :
    parabLensBdry4D ⊆ whitneyLensCompression p '' whitneyModelOuterCollar := by
  intro w hw
  obtain ⟨hw0,hw3,hw1,hw2⟩ := hw
  have hXcd : Continuous (lensX p) := continuous_const.mul (contDiff_squeeze hp).continuous
  have hIcc : w 1 ∈ Set.Icc (lensX p (-1)) (lensX p 1) := by
    rw [lensX_neg_one hp,lensX_one hp]; exact abs_le.mp hw1
  obtain ⟨s,hs,hX⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ)≤1) hXcd.continuousOn hIcc
  have hsa : |s|≤1 := abs_le.mpr hs
  have hsx : |s/Real.sqrt 2|≤3/2 := by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg 2)]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
  have hssq : (s/Real.sqrt 2)^2=s^2/2 := by rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have heqs : Real.sqrt 2*(s/Real.sqrt 2)=s := by field_simp
  rcases hw2 with hw2|hw2
  · let z := Core.mkEuc4 (s/Real.sqrt 2) 1 0 0
    have hz : z∈whitneyModelOuterCollar := (whitneyModelOuterCollar_inter_flatSheetB_iff (Core.mkEuc2 (s/Real.sqrt 2) 0)).mpr ⟨hsx,by simp⟩
    refine ⟨z,hz,?_⟩
    have hh := (whitneyLensCompression_flat_iff hp z).mpr ⟨rfl,rfl⟩
    obtain ⟨u,hu⟩ := hh
    have he1 : whitneyLensCompression p z 1=w 1 := by
      change lensX p (Real.sqrt 2*(s/Real.sqrt 2))=w 1
      rw [heqs]; exact hX
    ext i; fin_cases i
    · change p*0=w 0; rw [hw0,mul_zero]
    · exact he1
    · change whitneyLensCompression p z 2=w 2
      rw [hw2,←he1,←hu]
      rfl
    · change p*0=w 3; rw [hw3,mul_zero]
  · let z := Core.mkEuc4 (s/Real.sqrt 2) (2-2*(s/Real.sqrt 2)^2) 0 0
    have hz : z∈whitneyModelOuterCollar := (whitneyModelOuterCollar_inter_archSheet_iff (Core.mkEuc2 (s/Real.sqrt 2) 0)).mpr ⟨hsx,by simp⟩
    refine ⟨z,hz,?_⟩
    have hh := (whitneyLensCompression_arch_iff hp z).mpr ⟨rfl,rfl⟩
    obtain ⟨u,hu⟩ := hh
    have he1 : whitneyLensCompression p z 1=w 1 := by
      change lensX p (Real.sqrt 2*(s/Real.sqrt 2))=w 1
      rw [heqs]; exact hX
    ext i; fin_cases i
    · change p*0=w 0; rw [hw0,mul_zero]
    · exact he1
    · change whitneyLensCompression p z 2=w 2
      rw [hw2,←he1,←hu]; rfl
    · change p*0=w 3; rw [hw3,mul_zero]

/-- The thick rectangular Whitney collar and even its compact carrier embed into any
parabolic Whitney-circle neighborhood, with exact membership in both crossing sheets.
The longitudinal and transverse sheet coordinates can simultaneously be made to lie
in the strip of width ρ/4 required by the collar-chart theorem. -/
theorem exists_sheetPreserving_thickCollar_compress_4d {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ f : Euc4 → Euc4,
      ContDiff ℝ ∞ f ∧ Function.Injective f ∧
      (∀ z,Function.Bijective (fderiv ℝ f z)) ∧
      f '' whitneyThickCompactCarrier ⊆ Metric.thickening ρ parabLensBdry4D ∧
      (∀ z, f z ∈ range parabSheetF ↔ z 1=1 ∧ z 2=0) ∧
      (∀ z, f z ∈ range parabSheetG ↔ z 1=2-2*z 0^2 ∧ z 3=0) ∧
      parabLensBdry4D ⊆ f '' whitneyModelOuterCollar ∧
      (∀ z ∈ whitneyThickCompactCarrier, |f z 1|≤1+ρ/4 ∧ |f z 0|<ρ/4 ∧ |f z 3|<ρ/4) := by
  let p : ℝ := min (ρ/100) (1/100000000)
  have hp : 0<p := lt_min (by linarith) (by norm_num)
  have hps : p≤1/100000000 := min_le_right _ _
  have hpρ : p≤ρ/100 := min_le_left _ _
  refine ⟨whitneyLensCompression p,whitneyLensCompression_cd hp,
    whitneyLensCompression_injective hp,whitneyLensCompression_bij hp,?_,
    whitneyLensCompression_flat_iff hp,whitneyLensCompression_arch_iff hp,parabLensBdry4D_sub_compressedOuterCollar hp,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,hd⟩ := compression_bdry_close hp hps hz
    exact Metric.mem_thickening_iff.mpr ⟨y,hy,by linarith⟩
  · intro z hz
    obtain ⟨_,hz2,hz3,_⟩ := thickCarrier_bounds hz
    have hX : |whitneyLensCompression p z 1|≤1+p := by
      change |lensX p (Real.sqrt 2*z 0)|≤1+p
      unfold lensX; rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      have hR := (sqrt_sq_add_close (a:=1) hp).2
      simp only [one_pow,abs_one] at hR
      exact (mul_le_mul_of_nonneg_left (squeeze_abs_lt_one hp _).le (Real.sqrt_nonneg _)).trans (by simpa using hR)
    refine ⟨by linarith,?_,?_⟩
    · change |p*z 2|<ρ/4
      rw [abs_mul,abs_of_pos hp]
      nlinarith [mul_le_mul_of_nonneg_left hz2 hp.le]
    · change |p*z 3|<ρ/4
      rw [abs_mul,abs_of_pos hp]
      nlinarith [mul_le_mul_of_nonneg_left hz3 hp.le]

#print axioms exists_sheetPreserving_thickCollar_compress_4d

end Poincare4DModern.Outer
