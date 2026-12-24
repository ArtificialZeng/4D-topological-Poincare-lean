import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_16_SeamSafeBump4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The widened Case-A shell correction fixes the complete longitude (childA)
attachment and its entire small-angular collar, in addition to the
puncture seam. Exact pointwise equality survives in the source chart,
independent of the normal push-out within the admissible open model.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma cdxUltra25_longitude_rot_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a+b) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

/-- The small second angular component alone ensures the strict fixed-band
bound, even for normal coordinates in the larger open model. -/
theorem cdxUltra25_pinchedA_smallAngularBand_strict
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    {θ Φ w : Euc 2} (hθ : ‖θ‖ = 1) (hΦ : ‖Φ‖ = 1)
    (hw0' : |w 0| < 5/4) (hw1' : |w 1| < 5/4)
    (hΦ1 : |Φ 1| ≤ 1/4) :
    |torusThickInvV (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
        (torusThickMap θ Φ w)) 1| < 15/32 := by
  have hw0 : |w 0| < 2 := hw0'.trans (by norm_num)
  have hw1 : |w 1| < 2 := hw1'.trans (by norm_num)
  have hΦp : ‖s2bPinch2D Φ‖ = 1 := by rw [norm_s2bPinch2D,hΦ]
  unfold s2bShellPinched
  rw [s2bPinchTorus_on_thick hw1]
  change |torusThickInvV (s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn
    (torusThickMap θ (s2bPinch2D Φ) w)) 1| < 15/32
  rw [s2bShellMidA_on_thick _ _ _ _ _ _ _ hθ hΦp hw0 hw1]
  let w' := tgReflY2D (!sgn) w
  let R := 1+ε_s+ε_t0*w' 0
  let v := R • rotAngle2D s (s2bPinch2D Φ)
  change |torusThickInvV (torusThickMap (rotAngle2D (τ+ε_t1*w' 1) torusAntiE0)
    (rotAngle2D φ (-θ)) v) 1| < 15/32
  have hw'0 : |w' 0| < 5/4 := by
    cases sgn <;> simpa [w',tgReflY2D] using hw0' 
  have hR := hp.rad_bounds hw'0
  have hvn : ‖v‖ = R := by
    change ‖R • rotAngle2D s (s2bPinch2D Φ)‖ = R
    rw [norm_smul,Real.norm_of_nonneg (by linarith [hR.1]),norm_rotAngle2D,hΦp,mul_one]
  have hv0_lt : |v 0| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt (by rw [hvn]; linarith [hR.2.2])
  have hv1_lt : |v 1| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt (by rw [hvn]; linarith [hR.2.2])
  rw [(torusThickInv_leftInverse_open (by rw [norm_rotAngle2D,norm_torusAntiE0])
    (by rw [norm_rotAngle2D,norm_neg,hθ]) hv0_lt hv1_lt).2.2.1]
  have hΦ0 : |Φ 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le Φ 0).trans_eq hΦ
  have hpin : s2bPinch2D Φ = rotAngle2D ((1/2 : ℝ)*Φ 1) Φ := by
    unfold s2bPinch2D
    rw [hΦ,div_one]
  let a := s+(1/2 : ℝ)*Φ 1
  have ha : |a| ≤ 3/16 := by
    change |s+(1/2:ℝ)*Φ 1| ≤ _
    have h1 : |(1/2:ℝ)*Φ 1| ≤ 1/8 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      linarith only [hΦ1]
    exact (abs_add_le _ _).trans (by linarith only [hp.hs_abs,h1])
  have hrot : |(rotAngle2D a Φ) 1| ≤ 7/16 := by
    change |Real.sin a * Φ 0 + Real.cos a * Φ 1| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h1 : |Real.sin a| * |Φ 0| ≤ 3/16 := calc
      _ ≤ |Real.sin a| * 1 := mul_le_mul_of_nonneg_left hΦ0 (abs_nonneg _)
      _ ≤ _ := by simpa using ((Real.abs_sin_le_abs (x:=a)).trans ha)
    have h2 : |Real.cos a| * |Φ 1| ≤ 1/4 := calc
      _ ≤ 1*|Φ 1| := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one a) (abs_nonneg _)
      _ ≤ _ := by simpa using hΦ1
    linarith only [h1,h2]
  change |R * (rotAngle2D s (s2bPinch2D Φ)) 1| < _
  rw [hpin,cdxUltra25_longitude_rot_add]
  change |R * (rotAngle2D a Φ) 1| < _
  rw [abs_mul,abs_of_pos (by linarith [hR.1])]
  have hprod := mul_le_mul_of_nonneg_left hrot (show 0 ≤ R by linarith [hR.1])
  linarith [hR.2.2]

/-- Exact equality on both the base and antipodal angular bands, with the
same admissible open normal coordinates. -/
theorem cdxUltra25_widePinchedA_smallAngularBand_eq
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    {θ Φ w : Euc 2} (hθ : ‖θ‖ = 1) (hΦ : ‖Φ‖ = 1)
    (hw0 : |w 0| < 5/4) (hw1 : |w 1| < 5/4)
    (hΦ1 : |Φ 1| ≤ 1/4) :
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ Φ w) =
      s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ Φ w) :=
  cdxUltra25_widePinchedA_agrees_near_axis _ _ _ _ _ _ _
    (cdxUltra25_pinchedA_smallAngularBand_strict hp sgn hθ hΦ hw0 hw1 hΦ1).le

/-- The entire longitude collar, with first angular parameter arbitrary,
second angular distance up to 1/4 from the antipode, and any open normal
coordinates, is literally unchanged by the widened twist. -/
theorem cdxUltra25_widePinchedA_longitudeCollar_eq
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    {θ w : Euc 2} {a : ℝ} (hθ : ‖θ‖ = 1) (ha : |a| ≤ 1/4)
    (hw0 : |w 0| < 5/4) (hw1 : |w 1| < 5/4) :
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
      (torusThickMap θ (rotAngle2D a torusAntiE0) w) =
      s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
        (torusThickMap θ (rotAngle2D a torusAntiE0) w) := by
  apply cdxUltra25_widePinchedA_smallAngularBand_eq hp sgn hθ
    (by rw [norm_rotAngle2D,norm_torusAntiE0]) hw0 hw1
  rw [rotAngle2D_torusAntiE0]
  change |-Real.sin a| ≤ 1/4
  rw [abs_neg]
  exact Real.abs_sin_le_abs.trans ha

/-- Exact equality at every point of the child's framed longitude
attaching region (not just its core circle). -/
theorem cdxUltra25_widePinchedA_basisA_eq
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (p : attachingRegion) :
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p) =
      s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p) := by
  unfold torusBasisAMap
  let w := rotAngle2D ((1/8 : ℝ)*(p.1.2 : Euc 2) 1) torusBaseE0
  have hw : ‖w‖ = 1 := by
    dsimp [w]; rw [norm_rotAngle2D,norm_torusBaseE0]
  have ha : |(1/8 : ℝ)*(p.1.2 : Euc 2) 0| ≤ 1/4 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 1/8)]
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
    linarith
  exact cdxUltra25_widePinchedA_longitudeCollar_eq hp sgn
    (mem_sphere_zero_iff_norm.mp p.2) ha
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (0 : Fin 2)).trans_lt (by rw [hw]; norm_num))
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans_lt (by rw [hw]; norm_num))

#print axioms cdxUltra25_pinchedA_smallAngularBand_strict
#print axioms cdxUltra25_widePinchedA_smallAngularBand_eq
#print axioms cdxUltra25_widePinchedA_longitudeCollar_eq
#print axioms cdxUltra25_widePinchedA_basisA_eq

end Poincare4DModern.Core
