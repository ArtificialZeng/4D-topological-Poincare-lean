import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_WideMeridianExit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_20_HighBandFramingClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Radially tapered angular detour for the remaining meridian corridor

The same triangular angular change of coordinates can be tapered to
the identity below the least shell radius. This remains an invertible
smooth chart transform since all radial coordinates are preserved.
It transports disjoint old model corridors and shells simultaneously,
matches the new wide shell on its entire radial band, and is identity
at the low-radius seam exit. Actual old corridor existence and fixed
ambient-obstacle clearance are separate hypotheses.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Smooth radial step, computed from the squared normal radius. -/
def cdxUltra25_meridianTaper (lo hi : ℝ) (v : Euc 2) : ℝ :=
  Real.smoothTransition ((‖v‖^2-lo^2)/(hi^2-lo^2))

theorem cdxUltra25_meridianTaper_smooth (lo hi : ℝ) :
    ContDiff ℝ ∞ (cdxUltra25_meridianTaper lo hi) := by
  unfold cdxUltra25_meridianTaper
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

theorem cdxUltra25_meridianTaper_zero {lo hi : ℝ} (hlo : 0 ≤ lo) (h : lo < hi)
    {v : Euc 2} (hv : ‖v‖ ≤ lo) :
    cdxUltra25_meridianTaper lo hi v = 0 := by
  unfold cdxUltra25_meridianTaper
  apply Real.smoothTransition.zero_of_nonpos
  have hden : 0 < hi^2-lo^2 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < hi+lo by linarith)]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg v]) hden.le

theorem cdxUltra25_meridianTaper_one {lo hi : ℝ} (hlo : 0 ≤ lo) (h : lo < hi)
    {v : Euc 2} (hv : hi ≤ ‖v‖) :
    cdxUltra25_meridianTaper lo hi v = 1 := by
  unfold cdxUltra25_meridianTaper
  apply Real.smoothTransition.one_of_one_le
  have hden : 0 < hi^2-lo^2 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < hi+lo by linarith)]
  rw [le_div_iff₀ hden]
  nlinarith [norm_nonneg v]

/-- Angular twist with coefficient depending only on the normal radius.
The coefficient is invariant under the twist itself. -/
def cdxUltra25_radialTaperTwist (a lo hi : ℝ) (z : Euc4) : Euc4 :=
  cdxUltra25_wideAngularTwist (a * cdxUltra25_meridianTaper lo hi (torusThickInvV z)) z

theorem cdxUltra25_radialTaperTwist_radial (a lo hi : ℝ) (z : Euc4) :
    torusThickInvV (cdxUltra25_radialTaperTwist a lo hi z) = torusThickInvV z :=
  cdxUltra25_wideAngularTwist_radial _ _

theorem cdxUltra25_radialTaperTwist_leftInverse (a lo hi : ℝ) :
    LeftInverse (cdxUltra25_radialTaperTwist (-a) lo hi) (cdxUltra25_radialTaperTwist a lo hi) := by
  intro z
  change cdxUltra25_wideAngularTwist
    (-a * cdxUltra25_meridianTaper lo hi (torusThickInvV (cdxUltra25_radialTaperTwist a lo hi z)))
    (cdxUltra25_radialTaperTwist a lo hi z) = z
  rw [cdxUltra25_radialTaperTwist_radial,neg_mul]
  exact cdxUltra25_wideAngularTwist_leftInverse _ z

theorem cdxUltra25_radialTaperTwist_mapsTo (a lo hi : ℝ) :
    MapsTo (cdxUltra25_radialTaperTwist a lo hi) torusThickOpenDom torusThickOpenDom :=
  fun _ hz => cdxUltra25_wideAngularTwist_mapsTo _ hz

theorem cdxUltra25_radialTaperTwist_smooth (a lo hi : ℝ) :
    ContDiffOn ℝ ∞ (cdxUltra25_radialTaperTwist a lo hi) torusThickOpenDom := by
  have hV : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv
  have hcoef : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      a * cdxUltra25_meridianTaper lo hi (torusThickInvV z)) torusThickOpenDom :=
    contDiffOn_const.mul ((cdxUltra25_meridianTaper_smooth lo hi).comp_contDiffOn hV)
  have hang : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      (a * cdxUltra25_meridianTaper lo hi (torusThickInvV z)) *
        cdxUltra25_wideAngleBump (torusThickInvV z 1)) torusThickOpenDom :=
    hcoef.mul (cdxUltra25_wideAngleBump_smooth.comp_contDiffOn
      ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff.comp_contDiffOn hV))
  have hf : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) torusThickOpenDom :=
    (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) torusThickOpenDom :=
    (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffOn
  unfold cdxUltra25_radialTaperTwist cdxUltra25_wideAngularTwist
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn
    ((contDiff_rotAngle2D.comp_contDiffOn (hang.prodMk hf)).prodMk hs)

theorem cdxUltra25_radialTaperTwist_bijective_fderiv (a lo hi : ℝ) {z : Euc4}
    (hz : z ∈ torusThickOpenDom) :
    Bijective (fderiv ℝ (cdxUltra25_radialTaperTwist a lo hi) z) := by
  have hdz := ((cdxUltra25_radialTaperTwist_smooth a lo hi).contDiffAt
    (isOpen_torusThickOpenDom.mem_nhds hz)).differentiableAt (by simp)
  have hdy := ((cdxUltra25_radialTaperTwist_smooth (-a) lo hi).contDiffAt
    (isOpen_torusThickOpenDom.mem_nhds (cdxUltra25_radialTaperTwist_mapsTo a lo hi hz))).differentiableAt (by simp)
  have hcomp_eq : cdxUltra25_radialTaperTwist (-a) lo hi ∘ cdxUltra25_radialTaperTwist a lo hi = id :=
    funext (cdxUltra25_radialTaperTwist_leftInverse a lo hi)
  have hcomp : (fderiv ℝ (cdxUltra25_radialTaperTwist (-a) lo hi)
    (cdxUltra25_radialTaperTwist a lo hi z)).comp
      (fderiv ℝ (cdxUltra25_radialTaperTwist a lo hi) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hdy hdz,hcomp_eq,fderiv_id]
  have hinj : Injective (fderiv ℝ (cdxUltra25_radialTaperTwist a lo hi) z) := fun x y hxy => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hx hy
    rw [← hx,hxy,hy]
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

theorem cdxUltra25_radialTaperTwist_eq_id (a : ℝ) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (h : lo < hi) {z : Euc4} (hz : ‖torusThickInvV z‖ ≤ lo) :
    cdxUltra25_radialTaperTwist a lo hi z = z := by
  unfold cdxUltra25_radialTaperTwist
  rw [cdxUltra25_meridianTaper_zero hlo h hz,mul_zero]
  unfold cdxUltra25_wideAngularTwist
  rw [zero_mul,rotAngle2D_zero,euc2ProdToEuc4_euc4ToEuc2Prod]

theorem cdxUltra25_radialTaperTwist_eq_wide (a : ℝ) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (h : lo < hi) {z : Euc4} (hz : hi ≤ ‖torusThickInvV z‖) :
    cdxUltra25_radialTaperTwist a lo hi z = cdxUltra25_wideAngularTwist a z := by
  unfold cdxUltra25_radialTaperTwist
  rw [cdxUltra25_meridianTaper_one hlo h hz,mul_one]

/-- Exact transport of all old same-chart disjointness against a
high-radius old shell, while the corridor may enter the taper
region and the low-radius seam region. -/
theorem cdxUltra25_radialTaper_disj_wide_shell
    (a : ℝ) {lo hi : ℝ} (hlo : 0 ≤ lo) (h : lo < hi)
    {C S : Set Euc4} (hCS : Disjoint C S)
    (hS : ∀ z ∈ S, hi ≤ ‖torusThickInvV z‖) :
    Disjoint (cdxUltra25_radialTaperTwist a lo hi '' C) (cdxUltra25_wideAngularTwist a '' S) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  rw [← cdxUltra25_radialTaperTwist_eq_wide a hlo h (hS y hy)] at he
  have hxy := (cdxUltra25_radialTaperTwist_leftInverse a lo hi).injective he
  exact Set.disjoint_left.mp hCS hx (hxy ▸ hy)

/-- The taper is identically the full wide angular twist on the
entire old closed Case-A shell, provided the threshold is below
the least radial shell value. -/
theorem cdxUltra25_oldShell_radial_lower
    {τ φ s ε_s ε_t0 ε_t1 : ℝ} (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (sgn : Bool) :
    ∀ z ∈ s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D,
      1+ε_s-ε_t0 ≤ ‖torusThickInvV z‖ := by
  rw [s2bShellPinched_image_fullThick]
  rintro _ ⟨w,hw,rfl⟩
  have hh := (s2bShellMid_mem_and_leftInv false hp sgn (s2b_fullThick_sub_openDom hw)).2.1
  rw [hh]
  have hw0 : |(tgReflY2D (!sgn) (torusThickInvV w)) 0| ≤ 1 := by
    have he : (tgReflY2D (!sgn) (torusThickInvV w)) 0 = (torusThickInvV w) 0 := by
      cases sgn <;> simp [tgReflY2D]
    rw [he]
    exact (s2b_fullThick_v_le_one hw).1
  nlinarith [(abs_le.mp hw0).1,hp.hεt0_pos]

/-- Whole old shell image transported to exactly its wide replacement,
and old corridor disjointness transported with it. -/
theorem cdxUltra25_radialTaper_transport_caseA
    {lo hi τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hlo : 0 ≤ lo) (h : lo < hi)
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hhi : hi ≤ 1+ε_s-ε_t0)
    {C : Set Euc4}
    (hCS : Disjoint C (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D)) :
    Disjoint (cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi '' C)
      (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
  unfold cdxUltra25_widePinchedA
  rw [Set.image_comp]
  exact cdxUltra25_radialTaper_disj_wide_shell _ hlo h hCS
    (fun z hz => hhi.trans (cdxUltra25_oldShell_radial_lower hp sgn z hz))


/-- The tapered angular motion of the first meridian legs remains
strictly inside the exposed angular region. -/
theorem cdxUltra25_taper_angle_exposed {α β : ℝ}
    (hα : |α| ≤ 1/8) (hβ0 : 0 ≤ β) (hβ : β ≤ Real.pi/2+1/8) :
    1 ≤ ‖rotAngle2D (β+α) torusAntiE0 - torusBaseE0‖^2 := by
  have hab : |β+α| ≤ 2*Real.pi/3 := abs_le.mpr
    ⟨by linarith [(abs_le.mp hα).1,Real.two_le_pi],
     by linarith [(abs_le.mp hα).2,Real.two_le_pi]⟩
  have hc := Real.strictAntiOn_cos.antitoneOn
    (show |β+α| ∈ Icc 0 Real.pi from ⟨abs_nonneg _,hab.trans (by linarith [Real.pi_pos])⟩)
    (show 2*Real.pi/3 ∈ Icc 0 Real.pi from ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩) hab
  rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring,Real.cos_pi_sub,
    Real.cos_pi_div_three,Real.cos_abs] at hc
  rw [rotAngle2D_torusAntiE0,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [PiLp.sub_apply,torusBaseE0,Matrix.cons_val_zero,Matrix.cons_val_one,
    Real.norm_eq_abs,sq_abs,sub_zero]
  nlinarith [Real.cos_sq_add_sin_sq (β+α)]

/-- The actual changed image of the four-leg meridian path lies in the
same enlarged high-band coordinate collar. The later legs and exact
puncture-seam approach are unchanged when their radii are at most lo. -/
theorem cdxUltra25_radialTaper_changed_merTube_mem_highBand
    {lo hi τ φ r_gap r_cross r_seam e margin : ℝ}
    (hlo : 0 ≤ lo) (h : lo < hi) (hτ : |τ| ≤ 1/16)
    (hr1 : 1 < r_seam) (hr2 : r_seam ≤ r_cross) (hr3 : r_cross ≤ r_gap)
    (hrlo : r_cross ≤ lo) (hrGap : r_gap ≤ 1+2*e)
    (he : 0 ≤ e) (he' : e ≤ 1/64) (heMargin : e ≤ margin)
    {z : Euc4} (hz : z ∈ s31cMerTubeModelPath false τ φ r_gap r_cross r_seam)
    (hchanged : cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi z ≠ z) :
    cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi z ∈
      Metric.cthickening margin cdxUltra25_highBandTorus := by
  obtain ⟨α,ψ,r,u,hu,rfl,hCases⟩ := hz
  let θ := rotAngle2D α torusAntiE0
  let Φ := rotAngle2D ψ torusBaseE0
  let v := r • u
  let z₀ := torusThickMap θ Φ v
  have hr : r_seam ≤ r ∧ r ≤ r_gap := by
    rcases hCases with h1 | h2 | h3 | h4 | h5
    · rw [h1.2.2]; exact ⟨hr2.trans hr3,le_rfl⟩
    · exact ⟨hr2.trans h2.2.2.1,h2.2.2.2⟩
    · rw [h3.2.2]; exact ⟨hr2,hr3⟩
    · exact ⟨h4.2.2.1,h4.2.2.2.trans hr3⟩
    · rw [h5.2.2]; exact ⟨le_rfl,hr2.trans hr3⟩
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hv : ‖v‖ = r := by rw [norm_smul,Real.norm_of_nonneg hr0,hu,mul_one]
  have hθ : ‖θ‖ = 1 := by rw [norm_rotAngle2D,norm_torusAntiE0]
  have hΦ : ‖Φ‖ = 1 := by rw [norm_rotAngle2D,norm_torusBaseE0]
  have hvb (i : Fin 2) : |v i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (by rw [hv]; linarith [hr.2])
  have hV := (torusThickInv_leftInverse_open hθ hΦ (hvb 0) (hvb 1)).2.2.1
  have hRnot : ¬ r ≤ lo := by
    intro hR
    apply hchanged
    change cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi z₀ = z₀
    apply cdxUltra25_radialTaperTwist_eq_id _ hlo h
    change ‖torusThickInvV (torusThickMap θ Φ v)‖ ≤ lo
    rw [hV,hv]; exact hR
  have hα : |α| ≤ 1/8 := by
    rcases hCases with h1 | h2 | h3 | h4 | h5
    · exact abs_le.mpr ⟨by linarith [(abs_le.mp hτ).1,h1.1.1],by linarith [h1.1.2]⟩
    · rw [h2.1]; norm_num
    · exact False.elim (hRnot (h3.2.2 ▸ hrlo))
    · exact False.elim (hRnot (h4.2.2.2.trans hrlo))
    · exact False.elim (hRnot (h5.2.2 ▸ hr2.trans hrlo))
  have hHigh : 15/32 < |v 1| := by
    by_contra! hlow
    apply hchanged
    change cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi z₀ = z₀
    unfold cdxUltra25_radialTaperTwist
    apply cdxUltra25_wideAngularTwist_eq_near_axis
    change |torusThickInvV (torusThickMap θ Φ v) 1| ≤ 15/32
    rw [hV]; exact hlow
  let c := cdxUltra25_meridianTaper lo hi v
  let b := cdxUltra25_wideAngleBump (v 1)
  have hc : 0 ≤ c ∧ c ≤ 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hb : 0 ≤ b ∧ b ≤ 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  let β := (Real.pi/2+1/8)*c*b
  have hβ0 : 0 ≤ β := mul_nonneg (mul_nonneg (by linarith [Real.pi_pos]) hc.1) hb.1
  have hβ : β ≤ Real.pi/2+1/8 := by
    exact (mul_le_of_le_one_right (mul_nonneg (by linarith [Real.pi_pos]) hc.1) hb.2).trans
      (mul_le_of_le_one_right (by linarith [Real.pi_pos]) hc.2)
  let Θ : BoundaryS1 := ⟨rotAngle2D (β+α) torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusAntiE0])⟩
  let Φ' : BoundaryS1 := ⟨Φ,mem_sphere_zero_iff_norm.mpr hΦ⟩
  have hQ : (7/16 : ℝ)^2 ≤ ‖Θ.1-torusBaseE0‖^2 + ‖Φ'.1-torusBaseE0‖^2 := by
    have hE := cdxUltra25_taper_angle_exposed hα hβ0 hβ
    change _ ≤ ‖rotAngle2D (β+α) torusAntiE0-torusBaseE0‖^2 + _
    nlinarith [sq_nonneg ‖Φ'.1-torusBaseE0‖]
  have hEq : cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi z₀ = torusThickMap Θ.1 Φ'.1 v := by
    unfold cdxUltra25_radialTaperTwist
    change cdxUltra25_wideAngularTwist ((Real.pi/2+1/8)*cdxUltra25_meridianTaper lo hi
      (torusThickInvV (torusThickMap θ Φ v))) (torusThickMap θ Φ v) = _
    rw [hV,cdxUltra25_wideAngularTwist_on_thick _ hθ hΦ (hvb 0) (hvb 1)]
    change torusThickMap (rotAngle2D β (rotAngle2D α torusAntiE0)) Φ v =
      torusThickMap (rotAngle2D (β+α) torusAntiE0) Φ v
    rw [← rotAngle2D_add]
  change cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi z₀ ∈ _
  rw [hEq]
  exact cdxUltra25_highBand_expanded_mem_cthickening Θ Φ' v he he' heMargin hQ
    (by rw [hv]; exact hr.2.trans hrGap) hHigh


#print axioms cdxUltra25_meridianTaper_smooth
#print axioms cdxUltra25_meridianTaper_zero
#print axioms cdxUltra25_meridianTaper_one
#print axioms cdxUltra25_radialTaperTwist_radial
#print axioms cdxUltra25_radialTaperTwist_leftInverse
#print axioms cdxUltra25_radialTaperTwist_mapsTo
#print axioms cdxUltra25_radialTaperTwist_smooth
#print axioms cdxUltra25_radialTaperTwist_bijective_fderiv
#print axioms cdxUltra25_radialTaperTwist_eq_id
#print axioms cdxUltra25_radialTaperTwist_eq_wide
#print axioms cdxUltra25_radialTaper_disj_wide_shell
#print axioms cdxUltra25_oldShell_radial_lower
#print axioms cdxUltra25_radialTaper_transport_caseA
#print axioms cdxUltra25_taper_angle_exposed
#print axioms cdxUltra25_radialTaper_changed_merTube_mem_highBand
end Poincare4DModern.Core
