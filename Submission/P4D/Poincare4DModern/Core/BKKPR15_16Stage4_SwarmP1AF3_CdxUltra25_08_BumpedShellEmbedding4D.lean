import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_06_AngularBump4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_06B2_SingleStageCorridorPushout4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The angular excursion implemented as a smooth invertible ambient-coordinate
twist. It yields a nondegenerate, injective modification of the complete
Case-A pinched shell, preserving the near-axis collar. These are local
chart results; none asserts the global glued-body or child-cap factories.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma cdxUltra25_twist_rot_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a+b) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma cdxUltra25_twist_rot_smul (a s : ℝ) (u : Euc 2) :
    rotAngle2D a (s • u) = s • rotAngle2D a u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

/-- A genuine triangular change of the ambient torus coordinates:
its rotation angle depends only on the second radial coordinate. -/
def cdxUltra25_angularTwist (a : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (rotAngle2D (a * cdxUltra25_angleBump (torusThickInvV z 1)) (euc4ToEuc2Prod z).1,
      (euc4ToEuc2Prod z).2)

theorem cdxUltra25_angularTwist_radial (a : ℝ) (z : Euc4) :
    torusThickInvV (cdxUltra25_angularTwist a z) = torusThickInvV z := by
  unfold cdxUltra25_angularTwist torusThickInvV
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]

theorem cdxUltra25_angularTwist_leftInverse (a : ℝ) :
    Function.LeftInverse (cdxUltra25_angularTwist (-a)) (cdxUltra25_angularTwist a) := by
  intro z
  unfold cdxUltra25_angularTwist at ⊢
  change euc2ProdToEuc4
    (rotAngle2D ((-a) * cdxUltra25_angleBump (torusThickInvV (cdxUltra25_angularTwist a z) 1))
      (euc4ToEuc2Prod (cdxUltra25_angularTwist a z)).1,
     (euc4ToEuc2Prod (cdxUltra25_angularTwist a z)).2) = z
  rw [cdxUltra25_angularTwist_radial]
  unfold cdxUltra25_angularTwist
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, cdxUltra25_twist_rot_add,
    show -a * cdxUltra25_angleBump (torusThickInvV z 1) +
      a * cdxUltra25_angleBump (torusThickInvV z 1) = 0 by ring,
    rotAngle2D_zero, euc2ProdToEuc4_euc4ToEuc2Prod]

theorem cdxUltra25_angularTwist_mapsTo (a : ℝ) :
    MapsTo (cdxUltra25_angularTwist a) torusThickOpenDom torusThickOpenDom := by
  intro z hz
  change (1/2:ℝ) < ‖(euc4ToEuc2Prod (cdxUltra25_angularTwist a z)).1‖ ∧
    ‖(euc4ToEuc2Prod (cdxUltra25_angularTwist a z)).1‖ < 3/2 ∧
    (1/2:ℝ) < ‖(euc4ToEuc2Prod (cdxUltra25_angularTwist a z)).2‖ ∧
    ‖(euc4ToEuc2Prod (cdxUltra25_angularTwist a z)).2‖ < 3/2
  unfold cdxUltra25_angularTwist
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
  exact hz

theorem cdxUltra25_angularTwist_smooth (a : ℝ) :
    ContDiffOn ℝ ∞ (cdxUltra25_angularTwist a) torusThickOpenDom := by
  have hV : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv
  have hang : ContDiffOn ℝ ∞ (fun z : Euc4 => a * cdxUltra25_angleBump (torusThickInvV z 1))
      torusThickOpenDom :=
    contDiffOn_const.mul (cdxUltra25_angleBump_smooth.comp_contDiffOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hV))
  have hf : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) torusThickOpenDom :=
    (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) torusThickOpenDom :=
    (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffOn
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn
    ((contDiff_rotAngle2D.comp_contDiffOn (hang.prodMk hf)).prodMk hs)

/-- Both the twist and its explicit inverse are smooth on the annular
coordinate domain, so no Jacobian degeneracy is introduced. -/
theorem cdxUltra25_angularTwist_bijective_fderiv (a : ℝ) {z : Euc4}
    (hz : z ∈ torusThickOpenDom) :
    Function.Bijective (fderiv ℝ (cdxUltra25_angularTwist a) z) := by
  have hdz := ((cdxUltra25_angularTwist_smooth a).contDiffAt
    (isOpen_torusThickOpenDom.mem_nhds hz)).differentiableAt (by simp)
  have hdy := ((cdxUltra25_angularTwist_smooth (-a)).contDiffAt
    (isOpen_torusThickOpenDom.mem_nhds (cdxUltra25_angularTwist_mapsTo a hz))).differentiableAt (by simp)
  have hcomp_eq : cdxUltra25_angularTwist (-a) ∘ cdxUltra25_angularTwist a = id :=
    funext (cdxUltra25_angularTwist_leftInverse a)
  have hcomp : (fderiv ℝ (cdxUltra25_angularTwist (-a)) (cdxUltra25_angularTwist a z)).comp
      (fderiv ℝ (cdxUltra25_angularTwist a) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hdy hdz, hcomp_eq, fderiv_id]
  have hi : Function.Injective (fderiv ℝ (cdxUltra25_angularTwist a) z) := fun x y hxy => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, hxy, hy]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

theorem cdxUltra25_angularTwist_eq_near_axis (a : ℝ) {z : Euc4}
    (hz : |torusThickInvV z 1| ≤ 1/4) :
    cdxUltra25_angularTwist a z = z := by
  unfold cdxUltra25_angularTwist
  rw [cdxUltra25_angleBump_zero hz, mul_zero, rotAngle2D_zero,
    euc2ProdToEuc4_euc4ToEuc2Prod]

theorem cdxUltra25_angularTwist_on_thick (a : ℝ) {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    cdxUltra25_angularTwist a (torusThickMap θ φ v) =
      torusThickMap (rotAngle2D (a * cdxUltra25_angleBump (v 1)) θ) φ v := by
  unfold cdxUltra25_angularTwist
  rw [(torusThickInv_leftInverse_open hθ hφ hv0 hv1).2.2.1]
  unfold torusThickMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, cdxUltra25_twist_rot_smul]

/-- Bumped version of the existing Case-A pinched shell. -/
def cdxUltra25_bumpedPinchedA (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) : Euc4 → Euc4 :=
  cdxUltra25_angularTwist (Real.pi/2 + 1/8) ∘ s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn

private lemma cdxUltra25_pinchedA_mem {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool) :
    MapsTo (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn) swarmParTorusOpenDom torusThickOpenDom := by
  intro z hz
  exact (s2bShellMid_mem_and_leftInv false hp sgn (s2bPinchTorus_mapsTo_openDom hz)).1

theorem cdxUltra25_bumpedPinchedA_smooth {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool) :
    ContDiffOn ℝ ∞ (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn) swarmParTorusOpenDom :=
  (cdxUltra25_angularTwist_smooth _).comp (contDiffOn_s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn)
    (cdxUltra25_pinchedA_mem hp sgn)

theorem cdxUltra25_bumpedPinchedA_injOn {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool) :
    Set.InjOn (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn) swarmParTorusOpenDom := by
  intro x hx y hy hxy
  exact s2bShellPinched_injOn false hp sgn hx hy
    ((cdxUltra25_angularTwist_leftInverse _).injective hxy)

theorem cdxUltra25_bumpedPinchedA_bijective_fderiv {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    Function.Bijective (fderiv ℝ (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn) z) := by
  unfold cdxUltra25_bumpedPinchedA
  have hdy := ((cdxUltra25_angularTwist_smooth (Real.pi/2+1/8)).contDiffAt
    (isOpen_torusThickOpenDom.mem_nhds (cdxUltra25_pinchedA_mem hp sgn hz))).differentiableAt (by simp)
  have hdz := ((contDiffOn_s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn).contDiffAt
    (isOpen_swarmParTorusOpenDom.mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_comp z hdy hdz]
  exact (cdxUltra25_angularTwist_bijective_fderiv _ (cdxUltra25_pinchedA_mem hp sgn hz)).comp
    (s2bShellPinched_bijective_fderiv false hp sgn hz)

theorem cdxUltra25_bumpedPinchedA_agrees_near_axis (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {z : Euc4}
    (hz : |torusThickInvV (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z) 1| ≤ 1/4) :
    cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn z =
      s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z :=
  cdxUltra25_angularTwist_eq_near_axis _ hz

/-- Every point of the new thick shell has an actual bumped-coordinate
representation. The extra small angular margin is strict enough to cover
the entire source open chart, not merely its core. -/
theorem cdxUltra25_bumpedPinchedA_repr {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (ha : |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    ∃ (δ : ℝ) (Φ : BoundaryS1) (v : Euc 2),
      |δ| ≤ 1/16 ∧ 1 < ‖v‖ ∧ ‖v‖ < 1+2*ε_s ∧
      cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn z =
        cdxUltra25_bumpedShellCoord δ Φ.1 v := by
  let p := s2bPinchTorus z
  have hpdom : p ∈ swarmParTorusOpenDom := s2bPinchTorus_mapsTo_openDom hz
  let y := s2bShellMid false τ φ s ε_s ε_t0 ε_t1 sgn p
  let δ := τ + ε_t1 * (tgReflY2D (!sgn) (torusThickInvV p)) 1
  have hydata := s2bShellMid_mem_and_leftInv false hp sgn hpdom
  change y ∈ torusThickOpenDom ∧ _ at hydata
  have hy := hydata.1
  obtain ⟨hθ, hφ⟩ := s2b_torusThickInv_unit hy
  let Φ : BoundaryS1 := ⟨torusThickInvPhi y, mem_sphere_zero_iff_norm.mpr hφ⟩
  let v := torusThickInvV y
  have hv1 : 1 < ‖v‖ := hydata.2.2.1
  have hvlim : ‖v‖ < 1+2*ε_s := hydata.2.2.2.1
  have hv0_lt : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt (by linarith only [hvlim,hp.hεs_le])
  have hv1_lt : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt (by linarith only [hvlim,hp.hεs_le])
  have hδ : |δ| ≤ 1/16 := by
    have h1 : |(tgReflY2D (!sgn) (torusThickInvV p)) 1| < 5/4 := by
      cases sgn <;> simpa [tgReflY2D] using hpdom.2.2
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_pos hp.hεt1_pos]
      nlinarith only [ha, mul_le_mul_of_nonneg_left h1.le hp.hεt1_pos.le])
  refine ⟨δ,Φ,v,hδ,hv1,hvlim,?_⟩
  have hθ_eq : torusThickInvTheta y = rotAngle2D δ torusAntiE0 :=
    hydata.2.2.2.2.2.1
  have hy_eq : y = torusThickMap (rotAngle2D δ torusAntiE0) Φ.1 v := by
    rw [← hθ_eq, torusThickMap_torusThickInv hy]
  have hanti : torusAntiE0 = rotAngle2D (-Real.pi) torusBaseE0 := by
    ext i; fin_cases i <;> simp [torusAntiE0,rotAngle2D_torusBaseE0, Real.cos_neg, Real.sin_neg]
  change cdxUltra25_angularTwist (Real.pi/2+1/8) y = _
  rw [hy_eq, cdxUltra25_angularTwist_on_thick _ (by rw [norm_rotAngle2D,norm_torusAntiE0]) hφ hv0_lt hv1_lt]
  unfold cdxUltra25_bumpedShellCoord cdxUltra25_bumpedAngle
  rw [hanti, cdxUltra25_twist_rot_add, cdxUltra25_twist_rot_add]
  congr 1
  congr 1
  ring

/-- In the Case-A shell, the entire first framed basis is unchanged
by the angular correction. Thus formulas for the longitude attachment
can be reused exactly, not merely up to perturbation. -/
theorem cdxUltra25_bumpedPinchedA_basisA_eq {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool) (p : attachingRegion) :
    cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p) =
      s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p) := by
  apply cdxUltra25_bumpedPinchedA_agrees_near_axis
  let u := rotAngle2D ((1/8 : ℝ)*(p.1.2 : Euc 2) 1) torusBaseE0
  let w := tgReflY2D (!sgn) u
  let t := (1/8 : ℝ)*(p.1.2 : Euc 2) 0
  let R := 1+ε_s+ε_t0*w 0
  let Ψ := s+(t-(1/2 : ℝ)*Real.sin t)
  let v := R • rotAngle2D Ψ torusAntiE0
  have hEq := s2bShellPinchedA_at_basisA τ φ s ε_s ε_t0 ε_t1 sgn p
  change s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p) =
      torusThickMap (rotAngle2D (τ+ε_t1*w 1) torusAntiE0)
        (rotAngle2D φ (-p.1.1.1)) v at hEq
  have hu : ‖u‖ = 1 := by rw [show u = rotAngle2D _ torusBaseE0 from rfl,norm_rotAngle2D,norm_torusBaseE0]
  have hw0 : |w 0| < 5/4 := by
    have he : w 0 = u 0 := by cases sgn <;> simp [w,tgReflY2D]
    rw [he]
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt (by rw [hu]; norm_num)
  have hR := hp.rad_bounds hw0
  have hv : ‖v‖ = R := by
    change ‖R • rotAngle2D Ψ torusAntiE0‖ = R
    rw [norm_smul,Real.norm_of_nonneg (by linarith [hR.1]),norm_rotAngle2D,norm_torusAntiE0,mul_one]
  have ht : |t| ≤ 1/8 := by
    change |(1/8:ℝ)*(p.1.2 : Euc 2) 0| ≤ 1/8
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/8)]
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
    linarith
  have hts : |t-(1/2 : ℝ)*Real.sin t| ≤ |t| := by
    have hab := Real.abs_sin_le_abs (x:=t)
    by_cases ht0 : 0 ≤ t
    · have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi ht0
        (by linarith [(abs_le.mp ht).2,Real.two_le_pi] : t ≤ Real.pi)
      rw [abs_of_nonneg ht0, abs_of_nonneg hs0] at hab
      rw [abs_of_nonneg ht0, abs_of_nonneg (by linarith)]
      linarith
    · have htneg : t ≤ 0 := le_of_not_ge ht0
      have hsp := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr htneg)
        (by linarith [(abs_le.mp ht).1,Real.two_le_pi] : -t ≤ Real.pi)
      rw [Real.sin_neg] at hsp
      have hs0 : Real.sin t ≤ 0 := by linarith
      rw [abs_of_nonpos htneg, abs_of_nonpos hs0] at hab
      rw [abs_of_nonpos htneg,abs_of_nonpos (by linarith)]
      linarith
  have hΨ : |Ψ| ≤ 3/16 :=
    (abs_add_le _ _).trans (by linarith only [hp.hs_abs,hts,ht])
  have hv1 : |v 1| ≤ 1/4 := by
    change |R * (rotAngle2D Ψ torusAntiE0) 1| ≤ 1/4
    rw [rotAngle2D_torusAntiE0]
    change |R * (-Real.sin Ψ)| ≤ 1/4
    rw [abs_mul,abs_of_pos (by linarith [hR.1]),abs_neg]
    have hs := Real.abs_sin_le_abs (x:=Ψ)
    have h1 := mul_le_mul_of_nonneg_left (hs.trans hΨ) (show 0 ≤ R by linarith [hR.1])
    linarith [hR.2.2]
  have hv0_lt : |v 0| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt (by rw [hv]; linarith [hR.2.2])
  have hv1_lt : |v 1| < 2 := hv1.trans_lt (by norm_num)
  rw [hEq,(torusThickInv_leftInverse_open
      (by rw [norm_rotAngle2D,norm_torusAntiE0])
      (by rw [norm_rotAngle2D,norm_neg,mem_sphere_zero_iff_norm.mp p.2])
      hv0_lt hv1_lt).2.2.1]
  exact hv1

/-- The modification fixes an exact near-puncture angular patch,
uniformly over the entire normal closed disc. This supplies a local
relative region for neck construction, not the full puncture seam. -/
theorem cdxUltra25_bumpedPinchedA_near_puncture_eq {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    {θ w : Euc 2} {t : ℝ} (hθ : ‖θ‖ = 1) (hw : ‖w‖ ≤ 1)
    (ht : |t| ≤ 1/16) :
    cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn
        (torusThickMap θ (rotAngle2D t torusBaseE0) w) =
      s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
        (torusThickMap θ (rotAngle2D t torusBaseE0) w) := by
  apply cdxUltra25_bumpedPinchedA_agrees_near_axis
  have hw0 : |w 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw).trans_lt (by norm_num)
  have hw1 : |w 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw).trans_lt (by norm_num)
  have hφ : ‖rotAngle2D (s2bPinchAngle t) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D,norm_torusBaseE0]
  unfold s2bShellPinched
  rw [s2bPinchTorus_on_thick hw1, s2bPinch2D_rotAngle2D_base]
  change |torusThickInvV (s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn
    (torusThickMap θ (rotAngle2D (s2bPinchAngle t) torusBaseE0) w)) 1| ≤ 1/4
  rw [s2bShellMidA_on_thick _ _ _ _ _ _ _ hθ hφ hw0 hw1]
  let w' := tgReflY2D (!sgn) w
  let R := 1+ε_s+ε_t0*w' 0
  let Ψ := s+s2bPinchAngle t
  let v := R • rotAngle2D Ψ torusBaseE0
  have hv_eq : (1+ε_s+ε_t0*w' 0) • rotAngle2D s (rotAngle2D (s2bPinchAngle t) torusBaseE0) = v := by
    change _ = R • _
    rw [cdxUltra25_twist_rot_add]
  change |torusThickInvV (torusThickMap (rotAngle2D (τ+ε_t1*w' 1) torusAntiE0)
    (rotAngle2D φ (-θ)) ((1+ε_s+ε_t0*w' 0) • rotAngle2D s (rotAngle2D (s2bPinchAngle t) torusBaseE0))) 1| ≤ 1/4
  rw [hv_eq]
  have hw'0 : |w' 0| < 5/4 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw
    cases sgn <;> simpa [w',tgReflY2D] using h.trans_lt (by norm_num : (1:ℝ)<5/4)
  have hR := hp.rad_bounds hw'0
  have hvn : ‖v‖ = R := by
    change ‖R • rotAngle2D Ψ torusBaseE0‖ = R
    rw [norm_smul,Real.norm_of_nonneg (by linarith [hR.1]),norm_rotAngle2D,norm_torusBaseE0,mul_one]
  have hΨ : |Ψ| ≤ 5/32 := by
    have hs := Real.abs_sin_le_abs (x:=t)
    have ht' : |(1/2:ℝ)*Real.sin t| ≤ 1/32 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      linarith only [hs.trans ht]
    change |s + (t+(1/2:ℝ)*Real.sin t)| ≤ _
    exact (abs_add_le _ _).trans (by linarith only [hp.hs_abs,(abs_add_le t ((1/2:ℝ)*Real.sin t)),ht,ht'])
  have hv0_lt : |v 0| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt (by rw [hvn]; linarith [hR.2.2])
  have hv1_lt : |v 1| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt (by rw [hvn]; linarith [hR.2.2])
  rw [(torusThickInv_leftInverse_open (by rw [norm_rotAngle2D,norm_torusAntiE0])
    (by rw [norm_rotAngle2D,norm_neg,hθ]) hv0_lt hv1_lt).2.2.1]
  change |R * (rotAngle2D Ψ torusBaseE0) 1| ≤ _
  rw [rotAngle2D_torusBaseE0]
  change |R * Real.sin Ψ| ≤ _
  rw [abs_mul,abs_of_pos (by linarith [hR.1])]
  have hprod := mul_le_mul_of_nonneg_left ((Real.abs_sin_le_abs (x:=Ψ)).trans hΨ) (show 0 ≤ R by linarith [hR.1])
  linarith [hR.2.2]

/-- Distinct radial levels of the new thickened Case-A shells remain
disjoint because the common twist is injective. -/
theorem cdxUltra25_bumpedPinchedA_disj_of_eps_sep
    {τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁ τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂ : ℝ}
    (hp₁ : S2BShellParams τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁) (hp₂ : S2BShellParams τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂)
    (sgn₁ sgn₂ : Bool) (hsep : εt0₁+εt0₂ < |εs₁-εs₂|) :
    Disjoint
      (cdxUltra25_bumpedPinchedA τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁ sgn₁ '' swarmFullThickTorus4D)
      (cdxUltra25_bumpedPinchedA τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂ sgn₂ '' swarmFullThickTorus4D) := by
  have h := s2bShellMid_disj_of_eps_sep false false hp₁ hp₂ sgn₁ sgn₂ hsep
  rw [← s2bShellPinched_image_fullThick, ← s2bShellPinched_image_fullThick] at h
  rw [Set.disjoint_left] at h ⊢
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
  have hxy := (cdxUltra25_angularTwist_leftInverse (Real.pi/2+1/8)).injective heq
  exact h ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩

section LiftedEmbedding
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- The actual Stage-1 torus chart contains a modified thick punctured
torus with an open smooth regular embedding chart. The complete shell
(chart domain as well as closed shell) avoids every full B-boundary,
and the closed shell is disjoint from the own Stage-1 torus. -/
theorem cdxUltra25_exists_bumpedPinchedA_lift
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun m l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart m).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j) :
    ∃ a : ℝ, 0 < a ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}
        (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool),
        |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a →
        let S := cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn
        let G := (S1.t k).torusMap j ∘ S
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ G swarmParTorusOpenDom ∧
        (∀ z ∈ swarmParTorusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z)) ∧
        Set.InjOn G swarmParTorusOpenDom ∧
        Disjoint (G '' swarmParTorusOpenDom) (v6StepDKbB Qv) ∧
        Disjoint (G '' swarmParTorusOpenDom) ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
        HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (G '' swarmParTorusOpenDom) ∧
        HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) (G '' swarmParTorusOpenDom) := by
  obtain ⟨m, ε, hε, hclear⟩ :=
    cdxUltra25_bumpedShellCoord_clear_fullB Qv hLift hCorner_pw S1 hKind hExt k j hpar
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  let i : SwarmV5.SwarmStage1ParPunctureIdx S1 := ⟨k,j,hpar⟩
  obtain ⟨d, hd, hsub⟩ := v0_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open
    (V.hVinj_open i) (V.hMod_Vinj i)
  refine ⟨min (ε/2) d, lt_min (half_pos hε) hd, ?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp sgn hτ hsmall
  dsimp only
  let S := cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn
  let G := (S1.t k).torusMap j ∘ S
  have heps : 2*ε_s < ε := by linarith only [hsmall.trans_le (min_le_left _ _)]
  have hdsmall : ε_s < d := hsmall.trans_le (min_le_right _ _)
  have hdata (z : Euc4) (hz : z ∈ swarmParTorusOpenDom) :
      S z ∈ V.V_inj i ∧ S z ∉ modelPuncturedTorus4D ∧
      G z ∉ v6StepDKbB Qv ∧ G z ∈ (Qv.Q.cornerChart m).chart.imgBall := by
    obtain ⟨δ, Φ, v, hδ, hv1, hv2, hEq⟩ := cdxUltra25_bumpedPinchedA_repr hp sgn hτ hz
    have hv : ‖v‖ < min (5/4) (1+ε) :=
      lt_min (by linarith only [hv2,hp.hεs_le]) (by linarith only [hv2,heps])
    have hclear' := hclear δ Φ v hδ hv1 hv
    let Θ : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_bumpedAngle δ v) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
    have hEq' : S z = torusThickMap Θ.1 Φ.1 v := hEq
    have hQ := cdxUltra25_bumpedAngle_exterior hδ Φ.1 v
    have hP : (Θ, Φ) ∈ torusPunctured2D := by
      change (1/16 : ℝ) ≤ _
      exact (show (1/16:ℝ) ≤ (7/16)^2 by norm_num).trans hQ.le
    have hproj : ‖v‖ ≤ 1+2*ε_s := hv2.le
    obtain ⟨v₀,hv₀,hdist⟩ := r2b_torusThickMap_dist_v_proj (θ := Θ) (φ := Φ)
      (v := v) hp.hεs0.le hproj
    have hVin : S z ∈ V.V_inj i := by
      apply hsub
      rw [hEq']
      exact Metric.mem_thickening_iff.mpr
        ⟨torusThickMap Θ.1 Φ.1 v₀,
          ⟨((Θ,Φ),⟨v₀,mem_closedBall_zero_iff.mpr hv₀⟩),⟨hP,trivial⟩,rfl⟩,
          hdist.trans_lt hdsmall⟩
    refine ⟨hVin, ?_, ?_, ?_⟩
    · rw [hEq']
      rintro ⟨⟨⟨θ₀,φ₀⟩,v'⟩,_,heq⟩
      have hlim (a : Fin 2) : |v a| < 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v a).trans_lt ((hv.trans_le (min_le_left _ _)).trans (by norm_num))
      have h := (torusThickInv_leftInverse_open (norm_eq_one_of_boundaryS1 Θ)
        (norm_eq_one_of_boundaryS1 Φ) (hlim 0) (hlim 1)).2.2.1
      have h' := (torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ₀)
        (norm_eq_one_of_boundaryS1 φ₀) (mem_closedBall_zero_iff.mp v'.2)).2.2
      change torusThickMap θ₀.1 φ₀.1 v'.1 = torusThickMap Θ.1 Φ.1 v at heq
      rw [heq,h] at h'
      have hle := mem_closedBall_zero_iff.mp v'.2
      rw [← h'] at hle
      linarith
    · change (S1.t k).torusMap j (S z) ∉ _
      rw [hEq']
      exact hclear'.2.1
    · change (S1.t k).torusMap j (S z) ∈ _
      rw [hEq']
      exact hclear'.2.2
  have hdom : MapsTo S swarmParTorusOpenDom ((S1.t k).torusOpenDom j) :=
    fun z hz => V.hVinj_dom i (hdata z hz).1
  have hS := cdxUltra25_bumpedPinchedA_smooth hp sgn
  have hG : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ G swarmParTorusOpenDom :=
    ((S1.t k).htor_cd j).comp hS.contMDiffOn hdom
  refine ⟨hG, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hEq : chartAt Euc4 (G z) ∘ G = (chartAt Euc4 (G z) ∘ (S1.t k).torusMap j) ∘ S := rfl
    rw [hEq]
    have hGd : DifferentiableAt ℝ (chartAt Euc4 (G z) ∘ (S1.t k).torusMap j) (S z) := by
      have hmd : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞
          (chartAt Euc4 (G z) ∘ (S1.t k).torusMap j) (S z) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 (G z)).open_source.mem_nhds (mem_chart_source Euc4 (G z)))).comp (S z)
          (((S1.t k).htor_cd j).contMDiffAt (((S1.t k).htor_open j).mem_nhds (hdom hz)))
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hSd := (hS.contDiffAt (isOpen_swarmParTorusOpenDom.mem_nhds hz)).differentiableAt (by simp)
    rw [fderiv_comp z hGd hSd]
    exact ((S1.t k).htor_bij j _ (hdom hz)).comp (cdxUltra25_bumpedPinchedA_bijective_fderiv hp sgn hz)
  · intro z hz w hw heq
    exact cdxUltra25_bumpedPinchedA_injOn hp sgn hz hw
      (V.hVinj_inj i (hdata z hz).1 (hdata w hw).1 heq)
  · rw [Set.disjoint_left]
    rintro x ⟨z,hz,rfl⟩ h
    exact (hdata z hz).2.2.1 h
  · rw [Set.disjoint_left]
    rintro x ⟨z,hz,rfl⟩ ⟨w,hw,heq⟩
    have hh := V.hVinj_inj i (V.hMod_Vinj i hw) (hdata z hz).1 heq
    exact (hdata z hz).2.1 (hh ▸ hw)
  · have hsmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (G '' swarmParTorusOpenDom) :=
      (hasControlDiameter_mono_radius (stage4PieceRadius_le_fill _)
        (Qv.Q.cornerChart m).imgBall_small).mono (by rintro _ ⟨z,hz,rfl⟩; exact (hdata z hz).2.2.2)
    exact ⟨hsmall,hasControlDiameter_mono_radius (SwarmV5.swarmGuide_twoRoundEta_le_pieceRadius η_fill) hsmall⟩

end LiftedEmbedding

#print axioms cdxUltra25_angularTwist_radial
#print axioms cdxUltra25_angularTwist_leftInverse
#print axioms cdxUltra25_angularTwist_mapsTo
#print axioms cdxUltra25_angularTwist_smooth
#print axioms cdxUltra25_angularTwist_bijective_fderiv
#print axioms cdxUltra25_angularTwist_eq_near_axis
#print axioms cdxUltra25_angularTwist_on_thick
#print axioms cdxUltra25_bumpedPinchedA_smooth
#print axioms cdxUltra25_bumpedPinchedA_injOn
#print axioms cdxUltra25_bumpedPinchedA_bijective_fderiv
#print axioms cdxUltra25_bumpedPinchedA_agrees_near_axis
#print axioms cdxUltra25_bumpedPinchedA_repr
#print axioms cdxUltra25_bumpedPinchedA_basisA_eq
#print axioms cdxUltra25_bumpedPinchedA_near_puncture_eq
#print axioms cdxUltra25_bumpedPinchedA_disj_of_eps_sep
#print axioms cdxUltra25_exists_bumpedPinchedA_lift

end Poincare4DModern.Core
