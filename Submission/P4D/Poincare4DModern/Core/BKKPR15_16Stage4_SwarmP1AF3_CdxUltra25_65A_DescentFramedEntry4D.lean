import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_64A_RelativeMeridianThinning4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61A_ActualDescentReserve4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The complete inner framing of the actual relative departure can
enter the reserved radial descent band, without shrinking its outer
seam. A strictly positive normal width is selected by continuity. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private def ev (d : ℝ) (w : Euc 2) : Euc 2 :=
  (1+d) • rotAngle2D ((1/8:ℝ)*w 1) torusAntiE0

private def er (ε_s ε_t0 d : ℝ) (sgn : Bool) (w : Euc 2) : ℝ :=
  1+ε_s+ε_t0*(tgReflY2D (!sgn) (ev d w)) 0

private def ea (ε_t1 d : ℝ) (sgn : Bool) (w : Euc 2) : ℝ :=
  ε_t1*(tgReflY2D (!sgn) (ev d w)) 1

private theorem ev_norm {d : ℝ} (hd : 0 ≤ d) (w : Euc 2) :
    ‖ev d w‖ = 1+d := by
  unfold ev
  rw [norm_smul,Real.norm_of_nonneg (by linarith),norm_rotAngle2D,norm_torusAntiE0,mul_one]

private theorem ev_cont (d : ℝ) : Continuous (ev d) := by
  unfold ev
  exact (continuous_const : Continuous (fun _ : Euc 2 => (1+d:ℝ))).smul
    (s2b_contDiff_rotAngle2D_anti.continuous.comp
    (continuous_const.mul (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous))

private theorem er_zero (ε_s ε_t0 d : ℝ) (sgn : Bool) :
    er ε_s ε_t0 d sgn 0 = 1+ε_s-(1+d)*ε_t0 := by
  unfold er
  have hev : ev d 0 = (1+d) • torusAntiE0 := by simp [ev,rotAngle2D_zero]
  rw [hev]
  cases sgn <;> simp [tgReflY2D,torusAntiE0] <;> ring

private theorem ea_zero (ε_t1 d : ℝ) (sgn : Bool) : ea ε_t1 d sgn 0 = 0 := by
  unfold ea
  have hev : ev d 0 = (1+d) • torusAntiE0 := by simp [ev,rotAngle2D_zero]
  rw [hev]
  cases sgn <;> simp [tgReflY2D,torusAntiE0]

private theorem exit_smallFrame
    {τ φ s ε_s ε_t0 ε_t1 μ d δ : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hμle : μ ≤ ε_s-ε_t0) (hd : 0 < d) (hdle : d ≤ 1/16)
    (hδ : 0 < δ) (sgn : Bool) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∀ w : Euc 2, ‖w‖ ≤ σ →
      1+μ/2 < er ε_s ε_t0 d sgn w ∧
      er ε_s ε_t0 d sgn w < 1+ε_s-ε_t0 ∧
      |ea ε_t1 d sgn w| < δ ∧ |(1/8:ℝ)*w 0| < δ := by
  have hrf : Continuous (fun w : Euc 2 => tgReflY2D (!sgn) (ev d w)) :=
    (tgReflY2D (!sgn)).continuous.comp (ev_cont d)
  have hr : Continuous (er ε_s ε_t0 d sgn) :=
    continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous.comp hrf))
  have hAng : Continuous (ea ε_t1 d sgn) :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.comp hrf)
  have heBound := hp.hεt0_le.trans hp.hεt1_le
  have hradHi : 1+μ/2 < er ε_s ε_t0 d sgn 0 := by
    rw [er_zero]
    nlinarith only [hμle,hp.hεt0_pos,hp.hεs0,heBound,mul_le_mul_of_nonneg_right hdle hp.hεt0_pos.le]
  have hradB : er ε_s ε_t0 d sgn 0 < 1+ε_s-ε_t0 := by
    rw [er_zero]
    nlinarith only [mul_pos hd hp.hεt0_pos]
  let O : Set (Euc 2) := {w | 1+μ/2 < er ε_s ε_t0 d sgn w} ∩
    {w | er ε_s ε_t0 d sgn w < 1+ε_s-ε_t0} ∩
    {w | |ea ε_t1 d sgn w| < δ} ∩ {w | |(1/8:ℝ)*w 0| < δ}
  have hO : IsOpen O :=
    (((isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)).inter
      (isOpen_lt hAng.abs continuous_const)).inter
        (isOpen_lt (continuous_const.mul (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous).abs continuous_const)
  have h0O : (0:Euc 2) ∈ O := by
    refine ⟨⟨⟨hradHi,hradB⟩,?_⟩,?_⟩
    · change |ea ε_t1 d sgn 0| < δ
      rw [ea_zero,abs_zero]
      exact hδ
    · change |(1/8:ℝ)*(0:Euc 2) 0| < δ
      simpa using hδ
  obtain ⟨e,he,hSub⟩ := Metric.isOpen_iff.mp hO 0 h0O
  let σ := min 1 (e/2)
  refine ⟨σ,lt_min zero_lt_one (half_pos he),min_le_left _ _,?_⟩
  intro w hw
  have hwO := hSub (mem_ball_zero_iff.mpr (hw.trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self he))))
  change w ∈ O at hwO
  exact ⟨hwO.1.1.1,hwO.1.1.2,hwO.1.2,hwO.2⟩

private theorem exit_old_formula
    (τ φ s ε_s ε_t0 ε_t1 d : ℝ) (sgn : Bool) (hd : 0 ≤ d) (hdle : d ≤ 1/16)
    (u w : Euc 2) (hu : ‖u‖ = 1) :
    s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
      (torusThickMap (rotAngle2D ((1/8:ℝ)*w 0) torusAntiE0) u (ev d w)) =
        torusThickMap (rotAngle2D (τ+ea ε_t1 d sgn w) torusAntiE0)
          (rotAngle2D (φ+(1/8:ℝ)*w 0) torusBaseE0)
          (er ε_s ε_t0 d sgn w • rotAngle2D s (s2bPinch2D u)) := by
  have hv2 (i : Fin 2) : |ev d w i| < 2 :=
    (Real.norm_eq_abs (ev d w i) ▸ PiLp.norm_apply_le (ev d w) i).trans_lt
      (by rw [ev_norm hd]; linarith only [hdle])
  have hθ : ‖rotAngle2D ((1/8:ℝ)*w 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D,norm_torusAntiE0]
  have hφ : ‖s2bPinch2D u‖ = 1 := by rw [norm_s2bPinch2D,hu]
  have hThetaFlip (x : ℝ) : -rotAngle2D x torusAntiE0 = rotAngle2D x torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0,rotAngle2D_torusBaseE0]
  unfold s2bShellPinched
  rw [s2bPinchTorus_on_thick (hv2 1)]
  change s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn
    (torusThickMap (rotAngle2D ((1/8:ℝ)*w 0) torusAntiE0) (s2bPinch2D u) (ev d w)) = _
  rw [s2bShellMidA_on_thick _ _ _ _ _ _ _ hθ hφ (hv2 0) (hv2 1),
    hThetaFlip,← rotAngle2D_add φ ((1/8:ℝ)*w 0)]
  rfl

private theorem exit_band_geometry
    {τ φ s ε_s ε_t0 ε_t1 μ d δ : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (hμ : 0 < μ)
    (hd : 0 ≤ d) (hdle : d ≤ 1/16) (sgn : Bool)
    (u w : Euc 2) (hu : ‖u‖ = 1)
    (hwHi : 1+μ/2 < er ε_s ε_t0 d sgn w)
    (hwB : er ε_s ε_t0 d sgn w < 1+ε_s-ε_t0)
    (hwAng : |ea ε_t1 d sgn w| < δ) (hwPhi : |(1/8:ℝ)*w 0| < δ) :
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
      (torusThickMap (rotAngle2D ((1/8:ℝ)*w 0) torusAntiE0) u (ev d w)) ∈
      cdxUltra25_radialTaperTwist (Real.pi/2+1/8) (1+μ/4) (1+μ/2) ''
        cdxUltra25_radialDescentBand τ φ δ (1+μ/4) (1+ε_s-ε_t0) := by
  let z := s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
    (torusThickMap (rotAngle2D ((1/8:ℝ)*w 0) torusAntiE0) u (ev d w))
  let v := er ε_s ε_t0 d sgn w • rotAngle2D s (s2bPinch2D u)
  have hz : z = torusThickMap (rotAngle2D (τ+ea ε_t1 d sgn w) torusAntiE0)
      (rotAngle2D (φ+(1/8:ℝ)*w 0) torusBaseE0) v :=
    exit_old_formula τ φ s ε_s ε_t0 ε_t1 d sgn hd hdle u w hu
  have hradPos : 0 < er ε_s ε_t0 d sgn w := by linarith only [hwHi,hμ]
  have hvR : ‖v‖ = er ε_s ε_t0 d sgn w := by
    dsimp only [v]
    rw [norm_smul,Real.norm_of_nonneg hradPos.le,norm_rotAngle2D,norm_s2bPinch2D,hu,mul_one]
  have hA : 1+μ/4 ≤ er ε_s ε_t0 d sgn w := by linarith only [hwHi,hμ]
  have hZband : z ∈ cdxUltra25_radialDescentBand τ φ δ (1+μ/4) (1+ε_s-ε_t0) := by
    refine ⟨τ+ea ε_t1 d sgn w,φ+(1/8:ℝ)*w 0,v,?_,?_,?_,?_,hz⟩
    · rw [add_sub_cancel_left]; exact hwAng.le
    · rw [add_sub_cancel_left]; exact hwPhi.le
    · rwa [hvR]
    · rw [hvR]; exact hwB.le
  have hvlt (i : Fin 2) : |v i| < 2 :=
    (Real.norm_eq_abs (v i) ▸ PiLp.norm_apply_le v i).trans_lt
      (by rw [hvR]; linarith only [hp.hεs_le,hp.hεt0_pos,hwB])
  have hRadZ : ‖torusThickInvV z‖ = er ε_s ε_t0 d sgn w := by
    rw [hz,(torusThickInv_leftInverse_open (by rw [norm_rotAngle2D,norm_torusAntiE0])
      (by rw [norm_rotAngle2D,norm_torusBaseE0]) (hvlt 0) (hvlt 1)).2.2.1,hvR]
  refine ⟨z,hZband,?_⟩
  change cdxUltra25_radialTaperTwist (Real.pi/2+1/8) (1+μ/4) (1+μ/2) z =
    cdxUltra25_wideAngularTwist (Real.pi/2+1/8) z
  exact cdxUltra25_radialTaperTwist_eq_wide _ (by linarith only [hμ])
    (by linarith only [hμ]) (by rw [hRadZ]; exact hwHi.le)

theorem cdxUltra25_exists_exitFrame_in_descentBand
    {τ φ s ε_s ε_t0 ε_t1 μ d δ : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hμ : 0 < μ) (hμle : μ ≤ ε_s-ε_t0)
    (hd : 0 < d) (hdle : d ≤ 1/16) (hδ : 0 < δ) (sgn : Bool) :
    let a := 1+μ/4
    let hi := 1+μ/2
    let b := 1+ε_s-ε_t0
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧
      ∀ (u w : Euc 2), ‖u‖ = 1 → ‖w‖ ≤ σ →
        cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
          (torusThickMap (rotAngle2D ((1/8:ℝ)*w 0) torusAntiE0) u
            ((1+d) • rotAngle2D ((1/8:ℝ)*w 1) torusAntiE0)) ∈
          cdxUltra25_radialTaperTwist (Real.pi/2+1/8) a hi ''
            cdxUltra25_radialDescentBand τ φ δ a b := by
  dsimp only
  obtain ⟨σ,hσ,hσ1,hFit⟩ := exit_smallFrame hp hμle hd hdle hδ sgn
  refine ⟨σ,hσ,hσ1,?_⟩
  intro u w hu hw
  obtain ⟨hh,hb,ha,hp'⟩ := hFit w hw
  exact exit_band_geometry hp hμ hd.le hdle sgn u w hu hh hb ha hp'

#print axioms cdxUltra25_exists_exitFrame_in_descentBand
end Poincare4DModern.Core
