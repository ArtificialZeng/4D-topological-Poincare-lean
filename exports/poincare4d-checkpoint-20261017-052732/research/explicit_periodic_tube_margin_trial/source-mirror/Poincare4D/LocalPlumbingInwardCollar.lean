import Poincare4D.LocalPlumbingBoundary
import Poincare4D.LocalPlumbingRetraction
import Poincare4D.GlobalPlumbingRetraction
import Poincare4D.BoundaryPhaseCoordinates

/-! Actual inward radial coordinates for the physical plumbing cross with
outer radius `2*r`. The time, signed lateral radius, and both phases are
recovered from the image. No collar or injectivity is a constructor field. -/

noncomputable section
open Set Metric Topology

namespace Poincare4D.LocalPlumbingInwardCollar

open GlobalSelfPlumbing LocalPlumbingBoundary

abbrev Time := Ico (0:ℝ) 1
abbrev Source (r : ℝ) := Time × Icc (-r) r × Phase × Phase

def lowerRadius (r t : ℝ) : ℝ := (1-t)*r

def firstRadius (r t s : ℝ) : ℝ := lowerRadius r t+(1+t)*max s 0

def secondRadius (r t s : ℝ) : ℝ := lowerRadius r t+(1+t)*max (-s) 0

theorem radius_difference (r t s : ℝ) : firstRadius r t s-secondRadius r t s = (1+t)*s := by
  by_cases hs : 0 ≤ s
  · simp only [firstRadius,secondRadius,max_eq_left hs,max_eq_right (neg_nonpos.mpr hs)]
    ring
  · have hs' := (lt_of_not_ge hs).le
    simp only [firstRadius,secondRadius,max_eq_right hs',max_eq_left (neg_nonneg.mpr hs')]
    ring

theorem min_radius {r t s : ℝ} (ht : 0 ≤ t) :
    min (firstRadius r t s) (secondRadius r t s) = lowerRadius r t := by
  have hd : 0 ≤ 1+t := by linarith
  by_cases hs : 0 ≤ s
  · simp only [firstRadius,secondRadius,max_eq_left hs,max_eq_right (neg_nonpos.mpr hs),mul_zero,add_zero]
    exact min_eq_right (le_add_of_nonneg_right (mul_nonneg hd hs))
  · have hs' := (lt_of_not_ge hs).le
    simp only [firstRadius,secondRadius,max_eq_right hs',max_eq_left (neg_nonneg.mpr hs'),mul_zero,add_zero]
    exact min_eq_left (le_add_of_nonneg_right (mul_nonneg hd (neg_nonneg.mpr hs')))

theorem radii_bounds {r : ℝ} (hr : 0 < r) (p : Source r) :
    0 < firstRadius r p.1 p.2.1 ∧ 0 < secondRadius r p.1 p.2.1 ∧
    min (firstRadius r p.1 p.2.1) (secondRadius r p.1 p.2.1) ≤ r ∧
    firstRadius r p.1 p.2.1 ≤ 2*r ∧ secondRadius r p.1 p.2.1 ≤ 2*r := by
  have ht0 := p.1.2.1
  have ht1 := p.1.2.2
  have hs0 := p.2.1.2.1
  have hs1 := p.2.1.2.2
  have hm : 0 < lowerRadius r p.1 := mul_pos (sub_pos.mpr ht1) hr
  have hd : 0 ≤ 1+(p.1:ℝ) := by linarith
  have hf : max (p.2.1:ℝ) 0 ≤ r := max_le hs1 hr.le
  have hg : max (-(p.2.1:ℝ)) 0 ≤ r := max_le (by linarith) hr.le
  have hfu := mul_le_mul_of_nonneg_left hf hd
  have hgu := mul_le_mul_of_nonneg_left hg hd
  refine ⟨lt_of_lt_of_le hm (le_add_of_nonneg_right (mul_nonneg hd (le_max_right _ _))),
    lt_of_lt_of_le hm (le_add_of_nonneg_right (mul_nonneg hd (le_max_right _ _))),?_,?_,?_⟩
  · rw [min_radius ht0]
    dsimp [lowerRadius]
    nlinarith
  · dsimp [firstRadius,lowerRadius]
    nlinarith
  · dsimp [secondRadius,lowerRadius]
    nlinarith

def collarSet (r : ℝ) : Set Ambient :=
  {p | 0 < ‖p.1‖ ∧ 0 < ‖p.2‖ ∧ min ‖p.1‖ ‖p.2‖ ≤ r ∧
    ‖p.1‖ ≤ 2*r ∧ ‖p.2‖ ≤ 2*r}

def collarMap {r : ℝ} (hr : 0 < r) (p : Source r) : collarSet r :=
  ⟨(firstRadius r p.1 p.2.1 • (p.2.2.1:Plane),secondRadius r p.1 p.2.1 • (p.2.2.2:Plane)),by
    have h := radii_bounds hr p
    have h1 : ‖firstRadius r p.1 p.2.1 • (p.2.2.1:Plane)‖ = firstRadius r p.1 p.2.1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.1,mem_sphere_zero_iff_norm.mp p.2.2.1.2,mul_one]
    have h2 : ‖secondRadius r p.1 p.2.1 • (p.2.2.2:Plane)‖ = secondRadius r p.1 p.2.1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.2.1,mem_sphere_zero_iff_norm.mp p.2.2.2.2,mul_one]
    change 0 < ‖_‖ ∧ 0 < ‖_‖ ∧ min ‖_‖ ‖_‖ ≤ r ∧ ‖_‖ ≤ 2*r ∧ ‖_‖ ≤ 2*r
    rw [h1,h2]
    exact h⟩

theorem norm_collarMap_first {r : ℝ} (hr : 0 < r) (p : Source r) :
    ‖((collarMap hr p:collarSet r):Ambient).1‖ = firstRadius r p.1 p.2.1 := by
  change ‖firstRadius r p.1 p.2.1 • (p.2.2.1:Plane)‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (radii_bounds hr p).1,
    mem_sphere_zero_iff_norm.mp p.2.2.1.2,mul_one]

theorem norm_collarMap_second {r : ℝ} (hr : 0 < r) (p : Source r) :
    ‖((collarMap hr p:collarSet r):Ambient).2‖ = secondRadius r p.1 p.2.1 := by
  change ‖secondRadius r p.1 p.2.1 • (p.2.2.2:Plane)‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (radii_bounds hr p).2.1,
    mem_sphere_zero_iff_norm.mp p.2.2.2.2,mul_one]

def inverseTime (r : ℝ) (p : Ambient) : ℝ := 1-min ‖p.1‖ ‖p.2‖ / r

def inverseSigma (r : ℝ) (p : Ambient) : ℝ :=
  (‖p.1‖-‖p.2‖)/(1+inverseTime r p)

theorem inverseTime_mem {r : ℝ} (hr : 0 < r) (p : collarSet r) : inverseTime r p ∈ Ico 0 1 := by
  have hm : 0 < min ‖(p:Ambient).1‖ ‖(p:Ambient).2‖ := lt_min p.2.1 p.2.2.1
  have hu := p.2.2.2.1
  have hdiv : min ‖(p:Ambient).1‖ ‖(p:Ambient).2‖ /r ≤ 1 := (div_le_one hr).mpr hu
  constructor
  · dsimp [inverseTime]; linarith
  · dsimp [inverseTime]; exact sub_lt_self 1 (div_pos hm hr)

theorem inverseSigma_mem {r : ℝ} (hr : 0 < r) (p : collarSet r) : inverseSigma r p ∈ Icc (-r) r := by
  have ht := (inverseTime_mem hr p).1
  have hd : 0 < 1+inverseTime r p := by linarith
  have he : (1+inverseTime r p)*r = 2*r-min ‖(p:Ambient).1‖ ‖(p:Ambient).2‖ := by
    dsimp [inverseTime]
    field_simp
    ring
  have h1 := p.2.2.2.2.1
  have h2 := p.2.2.2.2.2
  have hm1 := min_le_left ‖(p:Ambient).1‖ ‖(p:Ambient).2‖
  have hm2 := min_le_right ‖(p:Ambient).1‖ ‖(p:Ambient).2‖
  constructor
  · apply (le_div_iff₀ hd).mpr
    rw [neg_mul,mul_comm r,he]
    linarith
  · apply (div_le_iff₀ hd).mpr
    rw [mul_comm r,he]
    linarith

def collarInverse {r : ℝ} (hr : 0 < r) (p : collarSet r) : Source r :=
  (⟨inverseTime r p,inverseTime_mem hr p⟩,⟨inverseSigma r p,inverseSigma_mem hr p⟩,
    phaseOf (p:Ambient).1 p.2.1,phaseOf (p:Ambient).2 p.2.2.1)

theorem inverseTime_collarMap {r : ℝ} (hr : 0 < r) (p : Source r) :
    inverseTime r (collarMap hr p) = (p.1:ℝ) := by
  rw [inverseTime,norm_collarMap_first,norm_collarMap_second,min_radius p.1.2.1]
  dsimp [lowerRadius]
  field_simp
  ring

theorem inverseSigma_collarMap {r : ℝ} (hr : 0 < r) (p : Source r) :
    inverseSigma r (collarMap hr p) = (p.2.1:ℝ) := by
  have hd : 1+(p.1:ℝ) ≠ 0 := ne_of_gt (by linarith [p.1.2.1])
  rw [inverseSigma,norm_collarMap_first,norm_collarMap_second,radius_difference,inverseTime_collarMap]
  exact mul_div_cancel_left₀ _ hd

theorem collarInverse_collarMap {r : ℝ} (hr : 0 < r) (p : Source r) :
    collarInverse hr (collarMap hr p) = p := by
  apply Prod.ext
  · exact Subtype.ext (inverseTime_collarMap hr p)
  · apply Prod.ext
    · exact Subtype.ext (inverseSigma_collarMap hr p)
    · apply Prod.ext <;> apply Subtype.ext
      · change ‖((collarMap hr p:collarSet r):Ambient).1‖⁻¹ •
          (firstRadius r p.1 p.2.1 • (p.2.2.1:Plane)) = _
        rw [norm_collarMap_first,smul_smul,inv_mul_cancel₀ (radii_bounds hr p).1.ne',one_smul]
      · change ‖((collarMap hr p:collarSet r):Ambient).2‖⁻¹ •
          (secondRadius r p.1 p.2.1 • (p.2.2.2:Plane)) = _
        rw [norm_collarMap_second,smul_smul,inv_mul_cancel₀ (radii_bounds hr p).2.1.ne',one_smul]

theorem lowerRadius_inverse {r : ℝ} (hr : 0 < r) (p : Ambient) :
    lowerRadius r (inverseTime r p) = min ‖p.1‖ ‖p.2‖ := by
  dsimp [lowerRadius,inverseTime]
  field_simp
  ring

theorem radii_inverse {r : ℝ} (hr : 0 < r) (p : collarSet r) :
    firstRadius r (inverseTime r p) (inverseSigma r p) = ‖(p:Ambient).1‖ ∧
      secondRadius r (inverseTime r p) (inverseSigma r p) = ‖(p:Ambient).2‖ := by
  have hd : 0 < 1+inverseTime r p := by linarith [(inverseTime_mem hr p).1]
  by_cases hab : ‖(p:Ambient).1‖ ≤ ‖(p:Ambient).2‖
  · have hs : inverseSigma r p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) hd.le
    simp only [firstRadius,secondRadius,max_eq_right hs,max_eq_left (neg_nonneg.mpr hs),
      lowerRadius_inverse hr,min_eq_left hab,mul_zero,add_zero]
    constructor
    · trivial
    · dsimp [inverseSigma]
      field_simp
      ring
  · have hba := (le_of_not_ge hab)
    have hs : 0 ≤ inverseSigma r p := div_nonneg (sub_nonneg.mpr hba) hd.le
    simp only [firstRadius,secondRadius,max_eq_left hs,max_eq_right (neg_nonpos.mpr hs),
      lowerRadius_inverse hr,min_eq_right hba,mul_zero,add_zero]
    constructor
    · dsimp [inverseSigma]
      field_simp
      ring
    · trivial

theorem collarMap_collarInverse {r : ℝ} (hr : 0 < r) (p : collarSet r) :
    collarMap hr (collarInverse hr p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · change firstRadius r (inverseTime r p) (inverseSigma r p) •
      (‖(p:Ambient).1‖⁻¹ • (p:Ambient).1) = _
    rw [(radii_inverse hr p).1,smul_smul,mul_inv_cancel₀ p.2.1.ne',one_smul]
  · change secondRadius r (inverseTime r p) (inverseSigma r p) •
      (‖(p:Ambient).2‖⁻¹ • (p:Ambient).2) = _
    rw [(radii_inverse hr p).2,smul_smul,mul_inv_cancel₀ p.2.2.1.ne',one_smul]

theorem continuous_collarMap {r : ℝ} (hr : 0 < r) : Continuous (collarMap hr) := by
  have ht : Continuous (fun p : Source r => (p.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  have hs : Continuous (fun p : Source r => (p.2.1:ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hφ : Continuous (fun p : Source r => (p.2.2.1:Plane)) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hψ : Continuous (fun p : Source r => (p.2.2.2:Plane)) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  apply Continuous.subtype_mk
  exact (((continuous_const.sub ht).mul continuous_const).add
      ((continuous_const.add ht).mul (hs.max continuous_const))).smul hφ |>.prodMk
    ((((continuous_const.sub ht).mul continuous_const).add
      ((continuous_const.add ht).mul (hs.neg.max continuous_const))).smul hψ)

theorem continuous_collarInverse {r : ℝ} (hr : 0 < r) : Continuous (collarInverse hr) := by
  have h1 : Continuous (fun p : collarSet r => (p:Ambient).1) := continuous_fst.comp continuous_subtype_val
  have h2 : Continuous (fun p : collarSet r => (p:Ambient).2) := continuous_snd.comp continuous_subtype_val
  have ht : Continuous (fun p : collarSet r => inverseTime r p) := by
    unfold inverseTime
    exact continuous_const.sub ((h1.norm.min h2.norm).div_const r)
  have hs : Continuous (fun p : collarSet r => inverseSigma r p) := by
    unfold inverseSigma
    exact (h1.norm.sub h2.norm).div (continuous_const.add ht)
      (fun p => ne_of_gt (by linarith [(inverseTime_mem hr p).1]))
  exact (ht.subtype_mk _).prodMk ((hs.subtype_mk _).prodMk
    ((((h1.norm.inv₀ (fun p => p.2.1.ne')).smul h1).subtype_mk _).prodMk
      (((h2.norm.inv₀ (fun p => p.2.2.1.ne')).smul h2).subtype_mk _)))

/-- A genuine radial homeomorphism, with inverse computed from the image. -/
def collarHomeomorph {r : ℝ} (hr : 0 < r) : Source r ≃ₜ collarSet r where
  toFun := collarMap hr
  invFun := collarInverse hr
  left_inv := collarInverse_collarMap hr
  right_inv := collarMap_collarInverse hr
  continuous_toFun := continuous_collarMap hr
  continuous_invFun := continuous_collarInverse hr

theorem injective_collarMap {r : ℝ} (hr : 0 < r) : Function.Injective (collarMap hr) :=
  (collarHomeomorph hr).injective

theorem collarSet_iff_closedCross (r : ℝ) (p : Ambient) :
    p ∈ collarSet r ↔ p ∈ KinkyPlumbing.closedCrossSet r (2*r) ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  constructor
  · rintro ⟨h1,h2,hm,hu1,hu2⟩
    refine ⟨?_,norm_pos_iff.mp h1,norm_pos_iff.mp h2⟩
    rcases min_le_iff.mp hm with hm | hm
    · exact Or.inr ⟨hm,hu2⟩
    · exact Or.inl ⟨hu1,hm⟩
  · rintro ⟨hc,h1,h2⟩
    rcases hc with hc | hc
    · exact ⟨norm_pos_iff.mpr h1,norm_pos_iff.mpr h2,(min_le_right _ _).trans hc.2,
        hc.1,hc.2.trans (by linarith [norm_nonneg p.2,hc.2])⟩
    · exact ⟨norm_pos_iff.mpr h1,norm_pos_iff.mpr h2,(min_le_left _ _).trans hc.1,
        hc.1.trans (by linarith [norm_nonneg p.1,hc.1]),hc.2⟩


def timeToInterval (t : Time) : unitInterval := ⟨t,t.2.1,t.2.2.le⟩

theorem coefficient_two {r A : ℝ} (hr : 0 < r) (hAr : r ≤ A) (hA : A ≤ 2*r) :
    LocalPlumbingRetraction.coefficient 2 A r = 2*(A-r)/A := by
  have hAp : 0 < A := hr.trans_le hAr
  have h0 : 0 ≤ 2*(A-r)/A := div_nonneg (by linarith) hAp.le
  have h1 : 2*(A-r)/A ≤ 1 := (div_le_one hAp).mpr (by linarith)
  simp only [LocalPlumbingRetraction.coefficient,max_eq_right h0,min_eq_right h1]

theorem homotopy_lateral {r A : ℝ} (hr : 0 < r) (hAr : r ≤ A) (hA : A ≤ 2*r)
    (t : unitInterval) (φ ψ : Phase) :
    LocalPlumbingRetraction.homotopyAmbient 2 (t,(A • (φ:Plane),r • (ψ:Plane))) =
      (((1+(t:ℝ))*A-2*(t:ℝ)*r) • (φ:Plane),((1-(t:ℝ))*r) • (ψ:Plane)) := by
  have hAp : 0 < A := hr.trans_le hAr
  have hz : ‖A • (φ:Plane)‖ = A := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hAp,mem_sphere_zero_iff_norm.mp φ.2,mul_one]
  have hw : ‖r • (ψ:Plane)‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp ψ.2,mul_one]
  have hret : LocalPlumbingRetraction.retractionAmbient 2 (A • (φ:Plane),r • (ψ:Plane)) =
      ((2*(A-r)) • (φ:Plane),0) := by
    apply Prod.ext
    · change LocalPlumbingRetraction.coefficient 2 ‖A • (φ:Plane)‖ ‖r • (ψ:Plane)‖ • (A • (φ:Plane)) = _
      rw [hz,hw,coefficient_two hr hAr hA,smul_smul,div_mul_cancel₀ _ hAp.ne']
    · change LocalPlumbingRetraction.coefficient 2 ‖r • (ψ:Plane)‖ ‖A • (φ:Plane)‖ • (r • (ψ:Plane)) = _
      rw [hz,hw,LocalPlumbingRetraction.coefficient_eq_zero (by norm_num) hr.le hAr,zero_smul]
  rw [LocalPlumbingRetraction.homotopyAmbient,hret,AffineMap.lineMap_apply_module]
  apply Prod.ext
  · change (1-(t:ℝ)) • (A • (φ:Plane)) + (t:ℝ) • ((2*(A-r)) • (φ:Plane)) = _
    rw [smul_smul,smul_smul,← add_smul]
    congr 1
    ring
  · change (1-(t:ℝ)) • (r • (ψ:Plane)) + (t:ℝ) • (0:Plane) = _
    simp only [smul_zero,add_zero,smul_smul]

theorem homotopy_swap (C : ℝ) (t : unitInterval) (p : Ambient) :
    LocalPlumbingRetraction.homotopyAmbient C (t,p.swap) =
      (LocalPlumbingRetraction.homotopyAmbient C (t,p)).swap := by
  apply Prod.ext <;> rfl

def boundaryAmbient (r s : ℝ) (φ ψ : Phase) : Ambient :=
  ((r+max s 0) • (φ:Plane),(r+max (-s) 0) • (ψ:Plane))

theorem homotopy_boundary_formula {r : ℝ} (hr : 0 < r) (s : Icc (-r) r)
    (t : unitInterval) (φ ψ : Phase) :
    LocalPlumbingRetraction.homotopyAmbient 2 (t,boundaryAmbient r s φ ψ) =
      (firstRadius r t s • (φ:Plane),secondRadius r t s • (ψ:Plane)) := by
  by_cases hs : 0 ≤ (s:ℝ)
  · have h := homotopy_lateral hr (show r ≤ r+(s:ℝ) by linarith)
      (show r+(s:ℝ) ≤ 2*r by linarith [s.2.2]) t φ ψ
    simpa only [boundaryAmbient,firstRadius,secondRadius,lowerRadius,max_eq_left hs,
      max_eq_right (neg_nonpos.mpr hs),mul_zero,add_zero,
      show (1+(t:ℝ))*(r+(s:ℝ))-2*(t:ℝ)*r = (1-(t:ℝ))*r+(1+(t:ℝ))*(s:ℝ) by ring] using h
  · have hs' := (le_of_not_ge hs)
    have h := homotopy_lateral hr (show r ≤ r-(s:ℝ) by linarith)
      (show r-(s:ℝ) ≤ 2*r by linarith [s.2.1]) t ψ φ
    have he : boundaryAmbient r s φ ψ = ((r-(s:ℝ)) • (ψ:Plane),r • (φ:Plane)).swap := by
      simp only [boundaryAmbient,max_eq_right hs',max_eq_left (neg_nonneg.mpr hs')]
      apply Prod.ext
      · change (r+0) • (φ:Plane) = r • (φ:Plane)
        rw [add_zero]
      · change (r+(-(s:ℝ))) • (ψ:Plane) = (r-(s:ℝ)) • (ψ:Plane)
        rw [sub_eq_add_neg]
    rw [he,homotopy_swap,h]
    apply Prod.ext <;> simp only [firstRadius,secondRadius,lowerRadius,max_eq_right hs',
      max_eq_left (neg_nonneg.mpr hs'),mul_zero,add_zero,Prod.fst_swap,Prod.snd_swap]
    congr 1
    ring

theorem collarMap_eq_homotopy {r : ℝ} (hr : 0 < r) (p : Source r) :
    (collarMap hr p : Ambient) = LocalPlumbingRetraction.homotopyAmbient 2
      (timeToInterval p.1,boundaryAmbient r p.2.1 p.2.2.1 p.2.2.2) :=
  (homotopy_boundary_formula hr p.2.1 (timeToInterval p.1) p.2.2.1 p.2.2.2).symm


def openSource (r : ℝ) : Set (Source r) :=
  {p | 0 < (p.1:ℝ) ∧ -r < (p.2.1:ℝ) ∧ (p.2.1:ℝ) < r}

def openImage (r : ℝ) : Set Ambient :=
  {p | 0 < ‖p.1‖ ∧ 0 < ‖p.2‖ ∧ min ‖p.1‖ ‖p.2‖ < r ∧
    ‖p.1‖ < 2*r ∧ ‖p.2‖ < 2*r}

theorem isOpen_openImage (r : ℝ) : IsOpen (openImage r) := by
  have h1 := continuous_fst.norm (α:=Ambient)
  have h2 := continuous_snd.norm (α:=Ambient)
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt continuous_const h2).inter
    ((isOpen_lt (h1.min h2) continuous_const).inter ((isOpen_lt h1 continuous_const).inter
      (isOpen_lt h2 continuous_const))))

theorem openImage_subset (r : ℝ) : openImage r ⊆ collarSet r := by
  rintro p ⟨h1,h2,h3,h4,h5⟩
  exact ⟨h1,h2,h3.le,h4.le,h5.le⟩

theorem first_lt_upper {r t s : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    firstRadius r t s < 2*r ↔ s < r := by
  have hd : 0 < 1+t := by linarith
  have he : firstRadius r t s = 2*r-(1+t)*(r-max s 0) := by
    dsimp [firstRadius,lowerRadius]
    ring
  rw [he]
  have hm : max s 0 < r ↔ s < r := max_lt_iff.trans (and_iff_left hr)
  constructor
  · intro h
    apply hm.mp
    by_contra h'
    have hh := mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr (le_of_not_gt h'))
    linarith
  · intro h
    have hh := mul_pos hd (sub_pos.mpr (hm.mpr h))
    linarith

theorem second_lt_upper {r t s : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    secondRadius r t s < 2*r ↔ -r < s := by
  have h := first_lt_upper (s := -s) hr ht
  simpa only [firstRadius,secondRadius,neg_lt] using h

theorem collarMap_mem_openImage {r : ℝ} (hr : 0 < r) (p : Source r) :
    (collarMap hr p:Ambient) ∈ openImage r ↔ p ∈ openSource r := by
  have h := radii_bounds hr p
  have hm : lowerRadius r p.1 < r ↔ 0 < (p.1:ℝ) := by
    dsimp [lowerRadius]
    constructor <;> intro ht <;> nlinarith
  change (0 < ‖_‖ ∧ 0 < ‖_‖ ∧ min ‖_‖ ‖_‖ < r ∧ ‖_‖ < 2*r ∧ ‖_‖ < 2*r) ↔ _
  rw [norm_collarMap_first,norm_collarMap_second,min_radius p.1.2.1,
    first_lt_upper hr p.1.2.1,second_lt_upper hr p.1.2.1,hm]
  exact ⟨fun hh => ⟨hh.2.2.1,hh.2.2.2.2,hh.2.2.2.1⟩,
    fun hh => ⟨h.1,h.2.1,hh.1,hh.2.2,hh.2.1⟩⟩

def openImageInCollar (r : ℝ) : Set (collarSet r) := Subtype.val ⁻¹' openImage r

def openCollarHomeomorph {r : ℝ} (hr : 0 < r) : openSource r ≃ₜ openImageInCollar r :=
  (collarHomeomorph hr).sets (Set.ext (fun p => (collarMap_mem_openImage hr p).symm))

def openImageHomeomorph (r : ℝ) : openImageInCollar r ≃ₜ openImage r where
  toFun p := ⟨p.1,p.2⟩
  invFun p := ⟨⟨p,openImage_subset r p.2⟩,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The open-time, open-lateral restriction has a genuinely open ambient
four-dimensional image, including the physical lateral corner. -/
theorem isOpenEmbedding_openCollar {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding (fun p : openSource r => (collarMap hr p:Ambient)) :=
  (isOpen_openImage r).isOpenEmbedding_subtypeVal.comp
    (((openCollarHomeomorph hr).trans (openImageHomeomorph r)).isOpenEmbedding)

theorem range_openCollar {r : ℝ} (hr : 0 < r) :
    range (fun p : openSource r => (collarMap hr p:Ambient)) = openImage r := by
  let e := (openCollarHomeomorph hr).trans (openImageHomeomorph r)
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    exact (e p).2
  · intro hq
    exact ⟨e.symm ⟨q,hq⟩,congrArg Subtype.val (e.apply_symm_apply ⟨q,hq⟩)⟩


def phaseTwist (negative : Bool) (φ : Phase) : Phase :=
  ⟨KinkyPlumbing.planeTwist negative φ,mem_sphere_zero_iff_norm.mpr
    ((KinkyPlumbing.norm_planeTwist negative φ).trans (mem_sphere_zero_iff_norm.mp φ.2))⟩

def swapSource (negative : Bool) {r : ℝ} (p : Source r) : Source r :=
  (p.1,⟨-(p.2.1:ℝ),by constructor <;> linarith [p.2.1.2.1,p.2.1.2.2]⟩,
    phaseTwist negative p.2.2.2,phaseTwist negative p.2.2.1)

/-- The actual whole inward map commutes with both signed plumbing swaps. -/
theorem collarMap_signedSwap {r : ℝ} (hr : 0 < r) (negative : Bool) (p : Source r) :
    (collarMap hr (swapSource negative p):Ambient) =
      KinkyPlumbing.signedSwap negative (collarMap hr p) := by
  apply Prod.ext
  · change firstRadius r p.1 (-(p.2.1:ℝ)) • KinkyPlumbing.planeTwist negative (p.2.2.2:Plane) =
      KinkyPlumbing.planeTwist negative (secondRadius r p.1 p.2.1 • (p.2.2.2:Plane))
    exact ((KinkyPlumbing.planeTwist negative).map_smul _ _).symm
  · change secondRadius r p.1 (-(p.2.1:ℝ)) • KinkyPlumbing.planeTwist negative (p.2.2.1:Plane) =
      KinkyPlumbing.planeTwist negative (firstRadius r p.1 p.2.1 • (p.2.2.1:Plane))
    simp only [secondRadius,neg_neg,firstRadius]
    exact ((KinkyPlumbing.planeTwist negative).map_smul _ _).symm

theorem collarMap_zero {r : ℝ} (hr : 0 < r) (s : Icc (-r) r) (φ ψ : Phase) :
    (collarMap hr (⟨0,by norm_num⟩,s,φ,ψ):Ambient) = boundaryAmbient r s φ ψ := by
  simp [collarMap,firstRadius,secondRadius,lowerRadius,boundaryAmbient]

/-- On the whole port face the base is fixed and only its normal is
contracted, exactly as on the outside piece. -/
theorem collarMap_port {r : ℝ} (hr : 0 < r) (t : Time) (φ ψ : Phase) :
    (collarMap hr (t,⟨r,by constructor <;> linarith⟩,φ,ψ):Ambient) =
      ((2*r) • (φ:Plane),(1-(t:ℝ)) • (r • (ψ:Plane))) := by
  apply Prod.ext
  · change firstRadius r t r • (φ:Plane) = _
    rw [firstRadius,lowerRadius,max_eq_left hr.le]
    congr 1
    ring
  · change secondRadius r t r • (ψ:Plane) = _
    simp only [secondRadius,lowerRadius,max_eq_right (neg_nonpos.mpr hr.le),mul_zero,add_zero,smul_smul]

theorem collarMap_signedPort {r : ℝ} (hr : 0 < r) (negative : Bool) (t : Time) (φ ψ : Phase) :
    (collarMap hr (swapSource negative (t,⟨r,by constructor <;> linarith⟩,φ,ψ)):Ambient) =
      KinkyPlumbing.signedSwap negative ((2*r) • (φ:Plane),(1-(t:ℝ)) • (r • (ψ:Plane))) := by
  rw [collarMap_signedSwap,collarMap_port]


def localCollar (negative : Bool) (p : Source normalRadius) : LocalPatch negative :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).symm
    ⟨(collarMap (by norm_num : 0 < normalRadius) p : Ambient),by
      have h := ((collarSet_iff_closedCross normalRadius _).mp
        (collarMap (by norm_num : 0 < normalRadius) p).2).1
      convert h using 1
      norm_num [normalRadius,portRadius]⟩

theorem realization_localCollar (negative : Bool) (p : Source normalRadius) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (localCollar negative p) = (collarMap (by norm_num : 0 < normalRadius) p : Ambient) :=
  congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)

theorem continuous_localCollar (negative : Bool) : Continuous (localCollar negative) :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm.continuous.comp
    ((continuous_subtype_val.comp (continuous_collarMap (by norm_num : 0 < normalRadius))).subtype_mk _)

theorem isEmbedding_localCollar (negative : Bool) : IsEmbedding (localCollar negative) := by
  have h := (IsEmbedding.subtypeVal.comp (collarHomeomorph (by norm_num : 0 < normalRadius)).isEmbedding)
  have hg : IsEmbedding (fun p : Source normalRadius =>
      KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
        (localCollar negative p)) := by
    convert h using 1
    exact funext (realization_localCollar negative)
  exact IsEmbedding.of_comp (continuous_localCollar negative)
    (continuous_subtype_val.comp (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).continuous) hg

def localOpenCross (p : openSource normalRadius) : GlobalPlumbingInteriorCharts.localSource :=
  ⟨(collarMap (by norm_num : 0 < normalRadius) p:Ambient),by
    have h := (collarMap_mem_openImage (by norm_num : 0 < normalRadius) p.1).mpr p.2
    rcases min_lt_iff.mp h.2.2.1 with ha | hb
    · exact Or.inr ⟨ha,by convert h.2.2.2.2 using 1; norm_num [normalRadius,portRadius]⟩
    · exact Or.inl ⟨by convert h.2.2.2.1 using 1; norm_num [normalRadius,portRadius],hb⟩⟩

theorem isOpenEmbedding_localOpenCross : IsOpenEmbedding localOpenCross :=
  .of_comp _ GlobalPlumbingInteriorCharts.isOpen_localSource.isOpenEmbedding_subtypeVal
    (isOpenEmbedding_openCollar (by norm_num : 0 < normalRadius))

/-- A genuine four-dimensional inward chart in the whole actual plumbing,
away from the port faces; its image is open in the actual quotient. -/
def localOpenCollar (negative : Bool) : openSource normalRadius → Space negative :=
  GlobalPlumbingInteriorCharts.localChart negative ∘ localOpenCross

theorem isOpenEmbedding_localOpenCollar (negative : Bool) :
    IsOpenEmbedding (localOpenCollar negative) :=
  (GlobalPlumbingInteriorCharts.isOpenEmbedding_localChart negative).comp isOpenEmbedding_localOpenCross

theorem localOpenCollar_eq (negative : Bool) (p : openSource normalRadius) :
    localOpenCollar negative p = localInclusion negative (localCollar negative p) := rfl

abbrev OpenRadialSource (r : ℝ) := Ioo (0:ℝ) 1 × Ioo (-r) r × Phase × Phase

def radialOpenHomeomorph (r : ℝ) : OpenRadialSource r ≃ₜ openSource r where
  toFun p := ⟨(⟨p.1,p.1.2.1.le,p.1.2.2⟩,
    ⟨p.2.1,p.2.1.2.1.le,p.2.1.2.2.le⟩,p.2.2.1,p.2.2.2),p.1.2.1,p.2.1.2.1,p.2.1.2.2⟩
  invFun p := (⟨p.1.1,p.2.1,p.1.1.2.2⟩,⟨p.1.2.1,p.2.2.1,p.2.2.2⟩,p.1.2.2.1,p.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

abbrev AngularSource (r : ℝ) := Ioo (0:ℝ) 1 × Ioo (-r) r ×
  BoundaryPhaseCoordinates.AngleWindow × BoundaryPhaseCoordinates.AngleWindow

def angularCoordinates (r c d : ℝ) : AngularSource r → openSource r :=
  radialOpenHomeomorph r ∘ Prod.map id (Prod.map id
    (Prod.map (BoundaryPhaseCoordinates.phaseWindow c) (BoundaryPhaseCoordinates.phaseWindow d)))

theorem isOpenEmbedding_angularCoordinates (r c d : ℝ) :
    IsOpenEmbedding (angularCoordinates r c d) :=
  (radialOpenHomeomorph r).isOpenEmbedding.comp
    ((Homeomorph.refl _).isOpenEmbedding.prodMap ((Homeomorph.refl _).isOpenEmbedding.prodMap
      ((BoundaryPhaseCoordinates.isOpenEmbedding_phaseWindow c).prodMap
        (BoundaryPhaseCoordinates.isOpenEmbedding_phaseWindow d))))

def angularCollar (negative : Bool) (c d : ℝ) : AngularSource normalRadius → Space negative :=
  localOpenCollar negative ∘ angularCoordinates normalRadius c d

theorem isOpenEmbedding_angularCollar (negative : Bool) (c d : ℝ) :
    IsOpenEmbedding (angularCollar negative c d) :=
  (isOpenEmbedding_localOpenCollar negative).comp (isOpenEmbedding_angularCoordinates normalRadius c d)


def localImage (negative : Bool) : Set (LocalPatch negative) :=
  {p | KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p ∈ collarSet normalRadius}

def localInverse (negative : Bool) (p : localImage negative) : Source normalRadius :=
  collarInverse (by norm_num : 0 < normalRadius)
    ⟨KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p,p.2⟩

theorem localInverse_localCollar (negative : Bool) (p : Source normalRadius) :
    localInverse negative ⟨localCollar negative p,by
      rw [localImage,mem_ofPred_eq,realization_localCollar]
      exact (collarMap (by norm_num : 0 < normalRadius) p).2⟩ = p := by
  unfold localInverse
  have h : (⟨KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (localCollar negative p),by rw [realization_localCollar]; exact (collarMap (by norm_num : 0 < normalRadius) p).2⟩ :
      collarSet normalRadius) = collarMap (by norm_num : 0 < normalRadius) p :=
    Subtype.ext (realization_localCollar negative p)
  rw [h]
  exact collarInverse_collarMap _ p

theorem localCollar_localInverse (negative : Bool) (p : localImage negative) :
    localCollar negative (localInverse negative p) = (p:LocalPatch negative) := by
  apply (Subtype.val_injective.comp (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).injective)
  change KinkyPlumbing.closedRealization negative _ (localCollar negative (localInverse negative p)) = _
  rw [realization_localCollar]
  exact congrArg Subtype.val (collarMap_collarInverse (by norm_num : 0 < normalRadius)
    ⟨KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p,p.2⟩)

def localCollarHomeomorph (negative : Bool) : Source normalRadius ≃ₜ localImage negative where
  toFun p := ⟨localCollar negative p,by
    rw [localImage,mem_ofPred_eq,realization_localCollar]
    exact (collarMap (by norm_num : 0 < normalRadius) p).2⟩
  invFun := localInverse negative
  left_inv := localInverse_localCollar negative
  right_inv p := Subtype.ext (localCollar_localInverse negative p)
  continuous_toFun := (continuous_localCollar negative).subtype_mk _
  continuous_invFun := (continuous_collarInverse (by norm_num : 0 < normalRadius)).comp
    (((continuous_subtype_val.comp (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).continuous).comp continuous_subtype_val).subtype_mk _)


def zeroTime : Time := ⟨0,by norm_num⟩

def initialSource {r : ℝ} (p : Source r) : Source r := (zeroTime,p.2)

/-- The explicit inward collar is the actual original local homotopy on
its actual initial lateral point, rather than an unrelated decoration. -/
theorem localCollar_eq_localHomotopy (negative : Bool) (p : Source normalRadius) :
    localCollar negative p = GlobalPlumbingRetraction.localHomotopy negative
      (timeToInterval p.1,localCollar negative (initialSource p)) := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).injective
  rw [GlobalPlumbingRetraction.localHomotopy,Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative _ (localCollar negative p) =
    LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C
      (timeToInterval p.1,KinkyPlumbing.closedRealization negative _ (localCollar negative (initialSource p)))
  rw [realization_localCollar,realization_localCollar]
  have hc : GlobalPlumbingRetraction.C = 2 := by
    norm_num [GlobalPlumbingRetraction.C,normalRadius,portRadius]
  rw [hc]
  change (collarMap (by norm_num : 0 < normalRadius) p:Ambient) =
    LocalPlumbingRetraction.homotopyAmbient 2
      (timeToInterval p.1,(collarMap (by norm_num : 0 < normalRadius) (zeroTime,p.2):Ambient))
  have h0 : (collarMap (by norm_num : 0 < normalRadius) (zeroTime,p.2):Ambient) =
      boundaryAmbient normalRadius p.2.1 p.2.2.1 p.2.2.2 := by
    convert collarMap_zero (by norm_num : 0 < normalRadius) p.2.1 p.2.2.1 p.2.2.2 using 1
    rcases p with ⟨t,s,φ,ψ⟩
    rfl
  rw [h0]
  exact collarMap_eq_homotopy _ p

theorem localImage_iff_nonzero (negative : Bool) (p : LocalPatch negative) :
    p ∈ localImage negative ↔
      (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).1 ≠ 0 ∧
      (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).2 ≠ 0 := by
  have hc := ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)) p).2
  have he : 2*normalRadius = portRadius := by norm_num [normalRadius,portRadius]
  change _ ∈ collarSet normalRadius ↔ _
  rw [collarSet_iff_closedCross,he]
  exact and_iff_right hc

theorem isOpen_localImage (negative : Bool) : IsOpen (localImage negative) := by
  have hc : Continuous (KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius)) :=
    continuous_subtype_val.comp (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).continuous
  have he : localImage negative =
      {p | (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).1 ≠ 0} ∩
      {p | (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).2 ≠ 0} :=
    Set.ext (localImage_iff_nonzero negative)
  rw [he]
  exact (isOpen_ne_fun (continuous_fst.comp hc) continuous_const).inter
    (isOpen_ne_fun (continuous_snd.comp hc) continuous_const)

theorem isOpenEmbedding_localCollar (negative : Bool) : IsOpenEmbedding (localCollar negative) :=
  (isOpen_localImage negative).isOpenEmbedding_subtypeVal.comp (localCollarHomeomorph negative).isOpenEmbedding


end Poincare4D.LocalPlumbingInwardCollar
