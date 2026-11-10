import HoleProfileLift
import HoleTubeOpen
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

abbrev CollarDomain := Real.Angle × Set.Ioo (-3 : ℝ) 3

theorem normal_ne_zero (u : Real.Angle) : collarNormal u ≠ 0 := by
  intro h
  have hn := norm_collarNormal u
  rw [h, norm_zero] at hn
  norm_num at hn

def normalSection (p : CollarDomain) : TubeDomain :=
  ⟨(p.1, ((p.2.val : ℝ) : ℂ) * collarNormal p.1), by
    change ‖((p.2.val : ℝ) : ℂ) * collarNormal p.1‖ < 3
    rw [norm_mul, norm_collarNormal, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr p.2.property⟩

theorem continuous_normalSection : Continuous normalSection := by
  have hν := continuous_collarNormal
  apply Continuous.subtype_mk
  fun_prop

def kappa (p : CollarDomain) : ℝ × ℝ :=
  (tubeAngleLift (normalSection p),
    ((tubeChart (normalSection p)).2 / WI (tubeAngleLift (normalSection p))).re)

theorem continuous_kappa : Continuous kappa := by
  have hs : Continuous (fun p : CollarDomain => tubeAngleLift (normalSection p)) :=
    tubeAngleLift.continuous.comp continuous_normalSection
  have hw : Continuous (fun p : CollarDomain => (tubeChart (normalSection p)).2) :=
    continuous_snd.comp (continuous_tubeDomain.comp continuous_normalSection)
  have hz := hw.div (continuous_WI.comp hs) (fun p => WI_ne_zero _)
  exact hs.prodMk (Complex.continuous_re.comp hz)

theorem kappa_profile (p : CollarDomain) (P : NormalProfile p.1) :
    kappa p = (P.S p.2.val, P.T p.2.val) := by
  have hx : (normalSection p).val =
      (p.1, ((p.2.val : ℂ) + (0 : ℂ) * Complex.I) * collarNormal p.1) := by simp [normalSection]
  have hs := profile_angleLift P p.2.property.2.le hx
  have hz := profile_complexQuotient P p.2.property.2.le hx
  exact Prod.ext hs (by simpa [kappa] using congrArg Complex.re hz)

theorem span_kappa (p : CollarDomain) : spanMap (kappa p) = tubeChart (normalSection p) := by
  obtain ⟨P⟩ := exists_normalProfile p.1
  rw [kappa_profile p P]
  simpa [normalSection, spanMap_apply, Poincare4D.IdealDesign.HoleFibre.strip3] using
    (P.formula p.2.val p.2.property.2.le 0).symm

theorem injective_kappa : Function.Injective kappa := by
  intro p q hpq
  have ht : tubeChart (normalSection p) = tubeChart (normalSection q) :=
    (span_kappa p).symm.trans ((congrArg spanMap hpq).trans (span_kappa q))
  have hs := open_tubeSpatial.injective ht
  have hu : p.1 = q.1 := congrArg (fun x : TubeDomain => x.val.1) hs
  have hw : (p.2.val : ℂ) * collarNormal p.1 = (q.2.val : ℂ) * collarNormal q.1 :=
    congrArg (fun x : TubeDomain => x.val.2) hs
  rw [← hu] at hw
  exact Prod.ext hu (Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ (normal_ne_zero p.1) hw)))

theorem kappa_edge (u : Real.Angle) : kappa (u, ⟨2, by norm_num⟩) = innerCircleMap 2 u := by
  obtain ⟨P⟩ := exists_normalProfile u
  rw [kappa_profile _ P]
  exact P.edge

def baseParam (x : TubeDomain) : CollarDomain :=
  (x.val.1, ⟨(x.val.2 / collarNormal x.val.1).re, by
    have h : |(x.val.2 / collarNormal x.val.1).re| < 3 :=
      (Complex.abs_re_le_norm _).trans_lt (by
        rw [norm_div, norm_collarNormal, div_one]
        exact x.property)
    exact abs_lt.mp h⟩)

theorem continuous_baseParam : Continuous baseParam := by
  have hν : Continuous (fun x : TubeDomain => collarNormal x.val.1) :=
    continuous_collarNormal.comp (continuous_fst.comp continuous_subtype_val)
  have hw : Continuous (fun x : TubeDomain => x.val.2) := continuous_snd.comp continuous_subtype_val
  apply Continuous.prodMk
  · exact continuous_fst.comp continuous_subtype_val
  · apply Continuous.subtype_mk
    exact Complex.continuous_re.comp (hw.div hν (fun x => normal_ne_zero _))

theorem normal_representation (x : TubeDomain) : x.val =
    (x.val.1, (((baseParam x).2.val : ℂ) + (((x.val.2 / collarNormal x.val.1).im : ℝ) : ℂ) * Complex.I) *
      collarNormal x.val.1) := by
  apply Prod.ext
  · rfl
  change x.val.2 = ((((x.val.2 / collarNormal x.val.1).re : ℝ) : ℂ) +
    (((x.val.2 / collarNormal x.val.1).im : ℝ) : ℂ) * Complex.I) * collarNormal x.val.1
  rw [Complex.re_add_im, div_mul_cancel₀ _ (normal_ne_zero _)]

theorem baseParam_section (p : CollarDomain) : baseParam (normalSection p) = p := by
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change ((((p.2.val : ℝ) : ℂ) * collarNormal p.1) / collarNormal p.1).re = p.2.val
  rw [mul_div_cancel_right₀ _ (normal_ne_zero _), Complex.ofReal_re]

def planarProj (x : Strip) : ℝ × ℝ := (x.1, x.2.2.re)

def planarProjCLM : Strip →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
    (Complex.reCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))))

theorem isOpenMap_planarProj : IsOpenMap planarProj := by
  have hs : Function.Surjective planarProjCLM := by
    intro p
    refine ⟨(p.1, 0, (p.2 : ℂ)), ?_⟩
    simp [planarProjCLM]
  exact planarProjCLM.isOpenMap hs

theorem planarProj_tubeStrip (x : TubeDomain) (h : ℝ) :
    planarProj (tubeStrip (fun _ => 0) x h) = kappa (baseParam x) := by
  obtain ⟨P⟩ := exists_normalProfile x.val.1
  have hx := normal_representation x
  have hs := profile_angleLift P (baseParam x).2.property.2.le hx
  have hz := profile_complexQuotient P (baseParam x).2.property.2.le hx
  rw [kappa_profile _ P]
  apply Prod.ext
  · exact hs
  · change ((tubeChart x).2 / WI (tubeAngleLift x)).re = _
    rw [hz]
    simp

theorem isOpenMap_kappa : IsOpenMap kappa := by
  intro O hO
  let U : Set (TubeDomain × ℝ) := {p | baseParam p.1 ∈ O}
  have hU : IsOpen U := hO.preimage (continuous_baseParam.comp continuous_fst)
  have hi : planarProj '' ((fun p : TubeDomain × ℝ => tubeStrip (fun _ => 0) p.1 p.2) '' U) = kappa '' O := by
    ext v
    constructor
    · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
      rw [planarProj_tubeStrip]
      exact ⟨baseParam p.1, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨tubeStrip (fun _ => 0) (normalSection p) 0, ⟨(normalSection p, 0), ?_, rfl⟩, ?_⟩
      · change baseParam (normalSection p) ∈ O
        rw [baseParam_section]
        exact hp
      · rw [planarProj_tubeStrip, baseParam_section]
  rw [← hi]
  exact isOpenMap_planarProj _ ((open_tubeStrip continuous_const).isOpenMap _ hU)

/-- The planar collar around the truncated disk edge, including both sides. -/
theorem open_kappa : Topology.IsOpenEmbedding kappa :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_kappa injective_kappa isOpenMap_kappa

end Poincare4D.IdealDesign.HoleParam
