import PCollInj

/-!
# LEAD-CL-PARENT-COLLAR: the corrected corner map is a homeomorphism of slabs (proves `pcollCornerHomeoTarget`)

* `fwd_inv`: `cornerInv negative d` is also a RIGHT inverse of `cornerFwd negative d` (every `d`).
* `phi z r`: the `Re ζ`-output of `cornerInv` at the regularised depth of the candidate `ζ = r + i·Im ζ`.
  For `|Im ζ| ≤ h` it is an `L(1 + 16h)`-contraction in `r` (`phi_lip`, from estimate E and `regDepth_lip`).
* `rStar z`: its fixed point (Banach, `ContractingWith`), continuous on the target slab (`rStar_continuousOn`,
  the standard parameter estimate `|r*(z) − r*(z₀)| ≤ |phi z r*(z₀) − phi z₀ r*(z₀)|/(1 − κ)`).
* `cornerQ z = (cornerInv (regDepth …(z, rStar z)) z.2, z.1)`: continuous inverse; the image of the slab
  `|Im ζ| < h` is exactly the open target slab `|α₂ + ε α₁ − pc| < h`.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

theorem continuous_sq2 (a : ℝ) : Continuous (fun p : ℝ × ℝ => Real.sqrt ((p.2 + a) ^ 2 + p.1 ^ 2)) :=
  Real.continuous_sqrt.comp (((continuous_snd.add continuous_const).pow 2).add (continuous_fst.pow 2))

theorem continuous_weight : Continuous (fun p : ℝ × ℝ => smoothWeight p.1 p.2) := by
  have e : (fun p : ℝ × ℝ => smoothWeight p.1 p.2) = fun p =>
      1 / 2 + (Real.sqrt ((p.2 + -(BoundaryPeriodicLocal.gap / 2)) ^ 2 + p.1 ^ 2) -
        Real.sqrt ((p.2 + BoundaryPeriodicLocal.gap / 2) ^ 2 + p.1 ^ 2)) / (2 * BoundaryPeriodicLocal.gap) := by
    funext p; simp only [smoothWeight, sub_eq_add_neg]
  rw [e]
  exact continuous_const.add (((continuous_sq2 _).sub (continuous_sq2 _)).div_const _)

theorem continuous_graph : Continuous (fun p : ℝ × ℝ => smoothGraph p.1 p.2) := by
  have e : (fun p : ℝ × ℝ => smoothGraph p.1 p.2) = fun p =>
      Real.pi - p.2 + 2 * ((p.2 + -(Real.pi / 2) + Real.sqrt ((p.2 + -(Real.pi / 2)) ^ 2 + p.1 ^ 2)) / 2) -
        2 * ((p.2 + -(3 * Real.pi / 2) + Real.sqrt ((p.2 + -(3 * Real.pi / 2)) ^ 2 + p.1 ^ 2)) / 2) := by
    funext p; simp only [smoothGraph, smoothMax, sub_eq_add_neg]
  rw [e]
  have h1 := continuous_sq2 (-(Real.pi / 2))
  have h2 := continuous_sq2 (-(3 * Real.pi / 2))
  exact ((continuous_const.sub continuous_snd).add (continuous_const.mul
    (((continuous_snd.add continuous_const).add h1).div_const _))).sub
    (continuous_const.mul (((continuous_snd.add continuous_const).add h2).div_const _))

theorem continuous_mk : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous

theorem continuous_imOf (negative : Bool) : Continuous (fun y : ℝ × ℝ × ℝ => imOf negative y) :=
  ((continuous_snd.comp continuous_snd).add
    (continuous_const.mul (continuous_fst.comp continuous_snd))).sub continuous_const

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → ℝ × ℝ × ℝ}

theorem continuous_beta (negative : Bool) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => betaOf negative (f x) (g x)) := by
  have hw : Continuous (fun x => smoothWeight (f x) (g x).1) :=
    continuous_weight.comp (hf.prodMk (continuous_fst.comp hg))
  have hI : Continuous (fun x => imOf negative (g x)) := (continuous_imOf negative).comp hg
  exact (continuous_fst.comp (continuous_snd.comp hg)).sub ((continuous_const.mul hw).mul hI)

theorem continuous_baseInv (negative : Bool) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => collarBaseInv negative (f x) ((g x).1, betaOf negative (f x) (g x))) := by
  have hb := continuous_beta negative hf hg
  have hs : Continuous (fun x => (g x).1) := continuous_fst.comp hg
  cases negative
  · simp only [collarBaseInv, Bool.false_eq_true, ↓reduceIte]
    exact hs.neg.prodMk ((continuous_const.mul hb).sub continuous_const)
  · simp only [collarBaseInv, ↓reduceIte]
    have hgr : Continuous (fun x => smoothGraph (f x) (betaOf true (f x) (g x) - (g x).1)) :=
      continuous_graph.comp (hf.prodMk (hb.sub hs))
    exact (((hb.sub hs).sub (((hb.add hs).sub hgr).div_const _))).prodMk ((hb.add hs).sub hgr)

theorem continuous_cornerInv_comp (negative : Bool) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => cornerInv negative (f x) (g x)) := by
  have hb := continuous_baseInv negative hf hg
  have h1 := continuous_fst.comp hb
  have h2 := continuous_snd.comp hb
  have h3 : Continuous (fun x => imOf negative (g x)) := (continuous_imOf negative).comp hg
  have h4 := continuous_mk.comp (h2.prodMk h3)
  simp only [cornerInv_eq]
  exact ((h1.sub continuous_const).div_const _ |>.div_const _).prodMk h4

theorem continuous_depth_comp (negative : Bool) (lam : ℝ → ℝ) (hlam : Continuous lam)
    {F : X → ℝ × ℝ × ℝ × ℝ} {R : X → ℝ} (hF : Continuous F) (hR : Continuous R) :
    Continuous (fun x => regDepth lam (F x).1 ⟨R x, imOf negative (F x).2⟩) := by
  have h0 : Continuous (fun x => (R x, imOf negative (F x).2)) :=
    hR.prodMk ((continuous_imOf negative).comp (continuous_snd.comp hF))
  have hn := continuous_norm.comp (continuous_mk.comp h0)
  exact Real.continuous_sqrt.comp (((continuous_fst.comp hF).pow 2).add ((hlam.comp hn).pow 2))

theorem continuous_depth (negative : Bool) (lam : ℝ → ℝ) (hlam : Continuous lam) :
    Continuous (fun w : (ℝ × ℝ × ℝ × ℝ) × ℝ => regDepth lam w.1.1 ⟨w.2, imOf negative w.1.2⟩) :=
  continuous_depth_comp negative lam hlam continuous_fst continuous_snd

theorem continuous_psi (negative : Bool) (lam : ℝ → ℝ) (hlam : Continuous lam) :
    Continuous (fun w : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
      cornerInv negative (regDepth lam w.1.1 ⟨w.2, imOf negative w.1.2⟩) w.1.2) :=
  continuous_cornerInv_comp negative (continuous_depth negative lam hlam) (continuous_snd.comp continuous_fst)

/-! ### The right inverse -/

theorem base_base_inv (negative : Bool) (d σ β : ℝ) :
    collarBase negative d (collarBaseInv negative d (σ, β)) = (σ, β) := by
  cases negative
  · simp only [collarBase, collarBaseInv, Bool.false_eq_true, ↓reduceIte]
    ext <;> simp <;> ring
  · set c := collarBaseInv true d (σ, β) with hc
    have h1 : c.1 = β - σ - (β + σ - smoothGraph d (β - σ)) / 2 := by simp [hc, collarBaseInv]
    have h2 : c.2 = β + σ - smoothGraph d (β - σ) := by simp [hc, collarBaseInv]
    have h3 : c.1 + c.2 / 2 = β - σ := by rw [h1, h2]; ring
    simp only [collarBase, ↓reduceIte]
    rw [h3]
    ext
    · simp only; rw [h1, h2]; ring
    · simp only; rw [h1, h2]; ring

theorem angle_inv (negative : Bool) (d : ℝ) (y : ℝ × ℝ × ℝ) :
    collarAngle negative d (y.1, betaOf negative d y, imOf negative y) = y := by
  have he : epsilon negative * epsilon negative = 1 := by
    cases negative <;> simp [BoundaryPeriodicLocal.epsilon]
  simp only [collarAngle, betaOf, imOf]
  ext
  · rfl
  · simp only; ring
  · simp only; linear_combination (smoothWeight d y.1 * (y.2.2 + epsilon negative * y.2.1 - phaseConstant negative)) * he

theorem cornerFwd_eq (negative : Bool) (d : ℝ) (x : ℝ × ℂ) :
    cornerFwd negative d x = collarAngle negative d
      ((collarBase negative d (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1),
        x.2.re)).1,
       (collarBase negative d (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1),
        x.2.re)).2, x.2.im) := rfl

theorem fwd_inv (negative : Bool) (d : ℝ) (y : ℝ × ℝ × ℝ) :
    cornerFwd negative d (cornerInv negative d y) = y := by
  have hp := param_ne negative
  rw [cornerInv_eq, cornerFwd_eq]
  set c := collarBaseInv negative d (y.1, betaOf negative d y) with hc
  have hl : AffineMap.lineMap (leftParameter negative) (rightParameter negative)
      (2 * ((c.1 - leftParameter negative) / (rightParameter negative - leftParameter negative) / 2)) = c.1 := by
    have key : 2 * ((c.1 - leftParameter negative) / (rightParameter negative - leftParameter negative) / 2) =
        (c.1 - leftParameter negative) / (rightParameter negative - leftParameter negative) := by ring
    have hR : (rightParameter negative - leftParameter negative) *
        ((c.1 - leftParameter negative) / (rightParameter negative - leftParameter negative)) =
        c.1 - leftParameter negative := by field_simp
    rw [key, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    linear_combination hR
  have hc' : (c.1, c.2) = c := rfl
  have hbb : collarBase negative d c = (y.1, betaOf negative d y) := by rw [hc]; exact base_base_inv _ _ _ _
  simp only
  rw [hl, hc', hbb]
  exact angle_inv negative d y

/-! ### The contraction and its fixed point -/

/-- The `Re ζ`-output of `cornerInv` at the regularised depth of the candidate `r + i·Im ζ`. -/
def phi (negative : Bool) (lam : ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  (cornerInv negative (regDepth lam z.1 ⟨r, imOf negative z.2⟩) z.2).2.re

theorem phi_lip (negative : Bool) (lam : ℝ → ℝ) {L h : ℝ} (hL : 0 ≤ L)
    (hlam : ∀ s s', |lam s - lam s'| ≤ L * |s - s'|) {z : ℝ × ℝ × ℝ × ℝ} (hz : |imOf negative z.2| ≤ h)
    (r r' : ℝ) : |phi negative lam z r - phi negative lam z r'| ≤ L * (1 + 16 * h) * |r - r'| := by
  have hE := cornerInv_re_lip negative (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) z.2
    (d := regDepth lam z.1 ⟨r, imOf negative z.2⟩) (d' := regDepth lam z.1 ⟨r', imOf negative z.2⟩)
  have hd := regDepth_lip lam L hlam z.1 ⟨r, imOf negative z.2⟩ ⟨r', imOf negative z.2⟩
  have hn : |‖(⟨r, imOf negative z.2⟩ : ℂ)‖ - ‖(⟨r', imOf negative z.2⟩ : ℂ)‖| ≤ |r - r'| :=
    norm_sub_of_im_eq rfl
  have h1 : |regDepth lam z.1 ⟨r, imOf negative z.2⟩ - regDepth lam z.1 ⟨r', imOf negative z.2⟩| ≤
      L * |r - r'| := hd.trans (mul_le_mul_of_nonneg_left hn hL)
  have h2 : 0 ≤ 1 + 16 * |imOf negative z.2| := by positivity
  calc |phi negative lam z r - phi negative lam z r'|
      ≤ (1 + 16 * |imOf negative z.2|) *
        |regDepth lam z.1 ⟨r, imOf negative z.2⟩ - regDepth lam z.1 ⟨r', imOf negative z.2⟩| := hE
    _ ≤ (1 + 16 * h) * (L * |r - r'|) :=
        mul_le_mul (by linarith) h1 (abs_nonneg _) (by linarith [abs_nonneg (imOf negative z.2)])
    _ = L * (1 + 16 * h) * |r - r'| := by ring

theorem exists_fix (negative : Bool) (lam : ℝ → ℝ) {L h : ℝ} (hL : 0 ≤ L) (hK : L * (1 + 16 * h) < 1)
    (hlam : ∀ s s', |lam s - lam s'| ≤ L * |s - s'|) {z : ℝ × ℝ × ℝ × ℝ} (hz : |imOf negative z.2| ≤ h) :
    ∃ r, phi negative lam z r = r := by
  have hh : 0 ≤ h := (abs_nonneg _).trans hz
  have hκ0 : 0 ≤ L * (1 + 16 * h) := by positivity
  have hlip : LipschitzWith (Real.toNNReal (L * (1 + 16 * h))) (phi negative lam z) :=
    LipschitzWith.of_dist_le_mul fun r r' => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hκ0]
      exact phi_lip negative lam hL hlam hz r r'
  have hlt : Real.toNNReal (L * (1 + 16 * h)) < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hκ0, NNReal.coe_one]; exact hK
  have hc : ContractingWith (Real.toNNReal (L * (1 + 16 * h))) (phi negative lam z) := ⟨hlt, hlip⟩
  exact ⟨ContractingWith.fixedPoint _ hc, ContractingWith.fixedPoint_isFixedPt hc⟩

theorem fix_unique (negative : Bool) (lam : ℝ → ℝ) {L h : ℝ} (hL : 0 ≤ L) (hK : L * (1 + 16 * h) < 1)
    (hlam : ∀ s s', |lam s - lam s'| ≤ L * |s - s'|) {z : ℝ × ℝ × ℝ × ℝ} (hz : |imOf negative z.2| ≤ h)
    {r r' : ℝ} (hr : phi negative lam z r = r) (hr' : phi negative lam z r' = r') : r = r' := by
  have h1 := phi_lip negative lam hL hlam hz r r'
  rw [hr, hr'] at h1
  have h2 : |r - r'| ≤ 0 := by nlinarith [abs_nonneg (r - r')]
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _)))

/-- The fixed point. -/
def rStar (negative : Bool) (lam : ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  Classical.epsilon (fun r => phi negative lam z r = r)

theorem rStar_spec (negative : Bool) (lam : ℝ → ℝ) {L h : ℝ} (hL : 0 ≤ L) (hK : L * (1 + 16 * h) < 1)
    (hlam : ∀ s s', |lam s - lam s'| ≤ L * |s - s'|) {z : ℝ × ℝ × ℝ × ℝ} (hz : |imOf negative z.2| ≤ h) :
    phi negative lam z (rStar negative lam z) = rStar negative lam z :=
  Classical.epsilon_spec (exists_fix negative lam hL hK hlam hz)

theorem continuous_phi_comp (negative : Bool) (lam : ℝ → ℝ) (hlam : Continuous lam)
    {F : X → ℝ × ℝ × ℝ × ℝ} {R : X → ℝ} (hF : Continuous F) (hR : Continuous R) :
    Continuous (fun x => phi negative lam (F x) (R x)) :=
  Complex.continuous_re.comp (continuous_snd.comp
    (continuous_cornerInv_comp negative (continuous_depth_comp negative lam hlam hF hR) (continuous_snd.comp hF)))

/-- The target slab. -/
def tSlab (negative : Bool) (h : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) := {z | |imOf negative z.2| < h}

theorem isOpen_tSlab (negative : Bool) (h : ℝ) : IsOpen (tSlab negative h) :=
  isOpen_lt (continuous_abs.comp ((continuous_imOf negative).comp continuous_snd)) continuous_const

theorem rStar_continuousOn (negative : Bool) (lam : ℝ → ℝ) (hlc : Continuous lam) {L h : ℝ} (hL : 0 ≤ L)
    (hK : L * (1 + 16 * h) < 1) (hlam : ∀ s s', |lam s - lam s'| ≤ L * |s - s'|) :
    ContinuousOn (rStar negative lam) (tSlab negative h) := by
  intro z₀ hz₀
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  set s₀ := rStar negative lam z₀
  set κ := L * (1 + 16 * h)
  have hs₀ : phi negative lam z₀ s₀ = s₀ := rStar_spec negative lam hL hK hlam (le_of_lt hz₀)
  have hcont : Continuous (fun z => phi negative lam z s₀) :=
    continuous_phi_comp negative lam hlc continuous_id continuous_const
  have bound : ∀ z ∈ tSlab negative h,
      dist (rStar negative lam z) s₀ ≤ |phi negative lam z s₀ - phi negative lam z₀ s₀| / (1 - κ) := by
    intro z hz
    have hr := rStar_spec negative lam hL hK hlam (le_of_lt hz)
    have hl := phi_lip negative lam hL hlam (le_of_lt hz) (rStar negative lam z) s₀
    rw [hr] at hl
    rw [Real.dist_eq, le_div_iff₀ (by linarith)]
    have e : rStar negative lam z - s₀ = (rStar negative lam z - phi negative lam z s₀) +
        (phi negative lam z s₀ - phi negative lam z₀ s₀) := by rw [hs₀]; ring
    have ht := abs_add_le (rStar negative lam z - phi negative lam z s₀)
      (phi negative lam z s₀ - phi negative lam z₀ s₀)
    rw [← e] at ht
    nlinarith
  have lim : Filter.Tendsto (fun z => |phi negative lam z s₀ - phi negative lam z₀ s₀| / (1 - κ))
      (nhdsWithin z₀ (tSlab negative h)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun z => |phi negative lam z s₀ - phi negative lam z₀ s₀| / (1 - κ))
        (nhds z₀) (nhds (|phi negative lam z₀ s₀ - phi negative lam z₀ s₀| / (1 - κ))) :=
      ((((hcont.sub continuous_const).abs).div_const _).tendsto z₀)
    rw [sub_self, abs_zero, zero_div] at h1
    exact tendsto_nhdsWithin_of_tendsto_nhds h1
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
    (eventually_nhdsWithin_of_forall bound) lim

/-- The point map `(z, r) ↦ cornerInv` at the regularised depth of `r + i·Im ζ`. -/
def psi (negative : Bool) (lam : ℝ → ℝ) (w : (ℝ × ℝ × ℝ × ℝ) × ℝ) : ℝ × ℂ :=
  cornerInv negative (regDepth lam w.1.1 ⟨w.2, imOf negative w.1.2⟩) w.1.2

/-- The inverse of the corrected corner map. -/
def cornerQ (negative : Bool) (lam : ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ) : (ℝ × ℂ) × ℝ :=
  (psi negative lam (z, rStar negative lam z), z.1)

theorem image_slab (negative : Bool) (lam : ℝ → ℝ) {L h : ℝ} (hL : 0 ≤ L) (hK : L * (1 + 16 * h) < 1)
    (hlam : ∀ s s', |lam s - lam s'| ≤ L * |s - s'|) :
    collarCoordR negative lam '' slab h = tSlab negative h := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    show |imOf negative (collarCoordR negative lam p).2| < h
    rw [collarCoordR_eq]
    simp only
    rw [im_fwd]; exact hp
  · intro hz
    have hr := rStar_spec negative lam hL hK hlam (le_of_lt hz)
    set r := rStar negative lam z
    set x := psi negative lam (z, r) with hx
    have hx2 : x.2 = ⟨r, imOf negative z.2⟩ := by
      apply Complex.ext
      · exact hr
      · rfl
    refine ⟨(x, z.1), ?_, ?_⟩
    · show |x.2.im| < h
      rw [hx2]; exact hz
    · rw [collarCoordR_eq]
      simp only
      rw [hx2]
      show (z.1, cornerFwd negative (regDepth lam z.1 ⟨r, imOf negative z.2⟩)
        (cornerInv negative (regDepth lam z.1 ⟨r, imOf negative z.2⟩) z.2)) = z
      rw [fwd_inv]

theorem cornerQ_left (negative : Bool) (lam : ℝ → ℝ) {L h : ℝ} (hL : 0 ≤ L) (hK : L * (1 + 16 * h) < 1)
    (hlam : ∀ s s', |lam s - lam s'| ≤ L * |s - s'|) (p : (ℝ × ℂ) × ℝ) (hp : p ∈ slab h) :
    cornerQ negative lam (collarCoordR negative lam p) = p := by
  set z := collarCoordR negative lam p with hzdef
  have hz1 : z = (p.2, cornerFwd negative (regDepth lam p.2 p.1.2) p.1) := collarCoordR_eq _ _ _
  have him : imOf negative z.2 = p.1.2.im := by rw [hz1]; exact im_fwd _ _ _
  have hzh : |imOf negative z.2| ≤ h := by rw [him]; exact le_of_lt hp
  have hmk : (⟨p.1.2.re, imOf negative z.2⟩ : ℂ) = p.1.2 := by rw [him]
  have hinv : cornerInv negative (regDepth lam p.2 p.1.2) z.2 = p.1 := by
    rw [hz1]; exact cornerInv_fwd _ _ _
  have hfix : phi negative lam z p.1.2.re = p.1.2.re := by
    show (cornerInv negative (regDepth lam z.1 ⟨p.1.2.re, imOf negative z.2⟩) z.2).2.re = p.1.2.re
    rw [hmk, show z.1 = p.2 by rw [hz1], hinv]
  have hu := fix_unique negative lam hL hK hlam hzh (rStar_spec negative lam hL hK hlam hzh) hfix
  show (psi negative lam (z, rStar negative lam z), z.1) = p
  rw [hu]
  show (cornerInv negative (regDepth lam z.1 ⟨p.1.2.re, imOf negative z.2⟩) z.2, z.1) = p
  rw [hmk, show z.1 = p.2 by rw [hz1], hinv]

theorem pcollCornerHomeo_holds : pcollCornerHomeoTarget := by
  intro negative lam L h hL hK hlc hlam
  rw [image_slab negative lam hL hK hlam]
  refine ⟨isOpen_tSlab negative h, cornerQ negative lam, ?_, fun p hp => cornerQ_left negative lam hL hK hlam p hp⟩
  have hr := rStar_continuousOn negative lam hlc hL hK hlam
  have hpsi : Continuous (psi negative lam) := continuous_psi negative lam hlc
  exact (hpsi.comp_continuousOn (continuousOn_id.prodMk hr)).prodMk continuousOn_fst

end Poincare4D.ParentCollarLead

#print axioms Poincare4D.ParentCollarLead.pcollCornerHomeo_holds
