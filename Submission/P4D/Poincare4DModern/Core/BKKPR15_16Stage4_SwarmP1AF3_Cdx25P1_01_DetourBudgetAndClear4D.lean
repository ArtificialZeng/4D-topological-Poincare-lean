import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2A_Obstruction16_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The negative second attaching-coordinate detour has an order obstruction:
the shell has a crossing on the upper side of the Stage-1 B attaching strip.
A detour which changes only the second attaching coordinate cannot move
the upper crossing to the lower end of the full attaching disc while
avoiding the intervening Stage-1 sheet.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- On a fixed attaching-coordinate fiber, a continuous downward motion of a
point above a forbidden level cannot leave the interval through its lower end. -/
theorem cdx25p1_downward_fiber_obstruction
    {c t : ℝ} (hct : c < t) (hc : -(1 / 2 : ℝ) ≤ c) (ht : t ≤ 1 / 2)
    (f : ℝ → ℝ) (hcont : ContinuousOn f (Icc 0 1))
    (hstart : f 0 = t) (hdown : f 1 ≤ t)
    (hclear : ∀ s ∈ Icc (0 : ℝ) 1, f s ≠ c) :
    f 1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  have hgt : c < f 1 := by
    by_contra! hle
    have hmem : c ∈ f '' Icc (0 : ℝ) 1 :=
      intermediate_value_Icc' (by norm_num) hcont ⟨hle, by rw [hstart]; exact hct.le⟩
    obtain ⟨s, hs, heq⟩ := hmem
    exact hclear s hs heq
  exact ⟨hc.trans hgt.le, hdown.trans ht⟩

/-- A positive margin cannot be smaller than every valid radius of a
shrink-stable collar. This is why the shell result uses an existential
choice of a larger collar rather than a universal margin premise. -/
theorem cdx25p1_no_uniform_positive_collar_margin
    (agree : ℝ → Prop) (hshrink : ∀ a b : ℝ, 0 < a → a ≤ b → agree b → agree a)
    (hex : ∃ b : ℝ, 0 < b ∧ agree b) {e : ℝ} (he : 0 < e) :
    ¬ (∀ b : ℝ, 0 < b → agree b → e < b) := by
  intro h
  obtain ⟨b,hb,hagree⟩ := hex
  let a := min e b / 2
  have ha : 0 < a := div_pos (lt_min he hb) (by norm_num)
  have hab : a ≤ b := by dsimp [a]; linarith [min_le_right e b]
  have hae : a ≤ e := by dsimp [a]; linarith [min_le_left e b]
  exact (not_lt_of_ge hae) (h a ha (hshrink a b ha hab hagree))

private lemma cdx25p1_rot_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a+b) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

/-- The negative-normal side of the outgoing shell has an exact crossing of
the original radial circle, with the strip angle strictly below its center. -/
theorem cdx25p1_negative_strip_root {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 64) :
    ∃ ψ ∈ Ioo (Real.pi / 2) Real.pi,
      let v : Euc 2 := (1+e) • rotAngle2D (-ψ) torusBaseE0
      ‖v‖ = 1+e ∧ v 0 * stripDeriv (v 1) = -1 ∧ v 1 < 0 ∧
      v 0 ≤ -(1 / 2 : ℝ) ∧ |stripAngle (v 1)| < 2 := by
  let g : ℝ → ℝ := fun ψ => (1+e) * Real.cos ψ * stripDeriv ((1+e) * Real.sin ψ)
  have hc : ContinuousOn g (Icc (Real.pi/2) Real.pi) :=
    ((continuous_const.mul Real.continuous_cos).mul
      (contDiff_stripDeriv.continuous.comp (continuous_const.mul Real.continuous_sin))).continuousOn
  have hlo : g (Real.pi/2) = 0 := by simp [g, Real.cos_pi_div_two]
  have hhi : g Real.pi = -(1+e) := by
    have h0 : stripDeriv 0 = 1 := by
      rw [stripDeriv_eq_arcsin_deriv (by norm_num : |(0 : ℝ)| ≤ 1/2)]; norm_num
    simp [g, Real.cos_pi, Real.sin_pi, h0]
  obtain ⟨ψ, hψ, hg⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos]) hc
    (show (-1 : ℝ) ∈ Icc (g Real.pi) (g (Real.pi/2)) by rw [hlo, hhi]; constructor <;> linarith)
  have hψlo : Real.pi/2 < ψ := by
    rcases hψ.1.eq_or_lt with h | h
    · rw [← h, hlo] at hg; norm_num at hg
    · exact h
  have hψhi : ψ < Real.pi := by
    rcases hψ.2.eq_or_lt with h | h
    · rw [h, hhi] at hg; linarith
    · exact h
  let v : Euc 2 := (1+e) • rotAngle2D (-ψ) torusBaseE0
  have hn : ‖v‖ = 1+e := by
    rw [show v = (1+e) • rotAngle2D (-ψ) torusBaseE0 from rfl,
      norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have h0 : v 0 = (1+e) * Real.cos ψ := by simp [v, rotAngle2D_torusBaseE0, Real.cos_neg]
  have h1 : v 1 = -((1+e) * Real.sin ψ) := by simp [v, rotAngle2D_torusBaseE0, Real.sin_neg]
  have hsd : stripDeriv (v 1) = stripDeriv ((1+e)*Real.sin ψ) := by
    unfold stripDeriv; rw [h1, neg_sq]
  have hprod : v 0 * stripDeriv (v 1) = -1 := by rw [h0, hsd]; exact hg
  have hy : v 1 < 0 := by
    rw [h1]; exact neg_neg_of_pos (mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hψhi))
  have hs2 : Real.sqrt 2 < 3/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsdpos := (stripDeriv_bounds (v 1)).1
  have hsdle := (stripDeriv_bounds (v 1)).2
  have hx : v 0 ≤ -(1/2 : ℝ) := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h (show 0 < stripDeriv (v 1) by linarith)
    rw [hprod] at hh
    linarith
  have hyv : |v 1| ≤ 1+e := by rw [← hn, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le v 1
  have hang : |stripAngle (v 1)| < 2 := by
    have h := abs_stripAngle_le (v 1)
    nlinarith [mul_le_mul_of_nonneg_left hyv (Real.sqrt_nonneg 2),
      mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg 2)]
  exact ⟨ψ, ⟨hψlo,hψhi⟩, hn, hprod, hy, hx, hang⟩

/-- Full B-cap fiber in lifted model coordinates, using the second attaching
coordinate as the variable; unlike the unit attaching disc this expression
is defined for all real values. -/
def cdx25p1_bFiber {M : Type} (embed : Euc4 → M)
    (u : Euc 2) (w₀ s : ℝ) : M :=
  embed (swarmPsiShift (a4CliffordTwist
    (torusThickMap (rotAngle2D (w₀/8) torusAntiE0) u
      (rotAngle2D (s/8) torusAntiE0))))

/-- Exact boundary-coordinate expression for an exterior normal-strip
crossing on the negative side of the Stage-1 torus. -/
theorem cdx25p1_par_map_at_negative_chord
    (sgn : Bool) {α ρ τ : ℝ} {φ v : Euc 2}
    (hτ : |τ| ≤ 1/16) (hφ : ‖φ‖ = 1)
    (hv : ‖v‖ < 2)
    (hprod : (swarmParFlipV1 sgn v) 0 * stripDeriv ((swarmParFlipV1 sgn v) 1) = -1)
    (hx : (swarmParFlipV1 sgn v) 0 ≤ -(1/2 : ℝ)) :
    swarmParTorusMap sgn α ρ (torusThickMap (rotAngle2D τ torusAntiE0) φ v) =
      cdx25p1_bFiber id (swarmPuncDiskDiffeo2D.toEquiv φ) (8*(ρ*τ))
        (-8*(α+ρ*stripAngle ((swarmParFlipV1 sgn v) 1))) := by
  let θ := rotAngle2D τ torusAntiE0
  let vf := swarmParFlipV1 sgn v
  have hθn : ‖θ‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv0 : |v 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0)).trans_lt hv
  have hv1 : |v 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1)).trans_lt hv
  have hvf : ‖vf‖ < 2 := by rw [norm_swarmParFlipV1]; exact hv
  have hvf0 : |vf 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vf 0)).trans_lt hvf
  have hvf1 : |vf 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vf 1)).trans_lt hvf
  obtain ⟨h1,h2,h3,_⟩ := torusThickInv_leftInverse_open hθn hφ hv0 hv1
  obtain ⟨k1,k2,k3,_⟩ := torusThickInv_leftInverse_open
    (by rw [norm_swarmPuncDiskDiffeo2D,hθn]) (by rw [norm_swarmPuncDiskDiffeo2D,hφ]) hvf0 hvf1
  have hN : normalStripMap α ρ vf =
      rotAngle2D (-(α+ρ*stripAngle (vf 1))) torusAntiE0 := by
    ext i; fin_cases i
    · change vf 0 * Real.cos (α+ρ*stripAngle (vf 1)) * stripDeriv (vf 1) = _
      rw [rotAngle2D_torusAntiE0]
      change _ = -Real.cos (-(α+ρ*stripAngle (vf 1)))
      rw [Real.cos_neg]
      calc _ = (vf 0 * stripDeriv (vf 1)) * Real.cos (α+ρ*stripAngle (vf 1)) := by ring
           _ = _ := by rw [hprod]; ring
    · change Real.sin (α+ρ*stripAngle (vf 1)) = _
      rw [rotAngle2D_torusAntiE0]
      change _ = -Real.sin (-(α+ρ*stripAngle (vf 1)))
      rw [Real.sin_neg, neg_neg]
  change swarmPsiShift (a4CliffordTwist (swarmParStrip4D sgn α ρ (torusThickMap θ φ v))) = _
  unfold swarmParStrip4D swarmNarrowStrip4D swarmParPreMap
  rw [h1,h2,h3,k1,k2,k3]
  change swarmPsiShift (a4CliffordTwist (torusThickMap
      (swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ))
      (swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ))
      (normalStripMap α ρ vf))) = _
  rw [thetaPinchScale_eq_rho hx, phiPinchScale_eq_one (by linarith), swarmNarrowPinchMap_one, hN]
  dsimp only [θ, cdx25p1_bFiber, id_eq]
  rw [swarmPuncDiskDiffeo2D_eq_id_near_anti (hτ.trans (by norm_num)),
      swarmNarrowPinchMap_rotAntiE0 ρ (hτ.trans (by norm_num))]
  rw [show 8*(ρ*τ)/8 = ρ*τ by ring, show -8*(α+ρ*stripAngle ((swarmParFlipV1 sgn v) 1))/8 = -(α+ρ*stripAngle (vf 1)) by dsimp [vf]; ring]

section Lift

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)

/-- On the middle square of a B fiber, the actual frozen full B-cap attaching
region contains every point; no thinning is used. -/
theorem cdx25p1_bFiber_mem_full_bB (hLift : SwarmCliffordModelLiftEq_v5 Qv) (m : Qv.Q.S.κ) {u : Euc 2}
    (hu : ‖u‖ = 1) {w₀ s : ℝ} (hw : |w₀| ≤ 1/2) (hs : |s| ≤ 1/2) :
    cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ s ∈
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  let w : Euc 2 := WithLp.toLp 2 ![w₀,s]
  have hsq : ‖w‖ ^ 2 = w₀ ^ 2 + s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [w, Real.norm_eq_abs, sq_abs]
  have hw' : ‖w‖ ≤ 1 := by
    have hw2 : w₀ ^ 2 ≤ (1/2 : ℝ)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    have hs2 : s ^ 2 ≤ (1/2 : ℝ)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    nlinarith [norm_nonneg w]
  let p : attachingRegion :=
    ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hw'⟩),
      mem_sphere_zero_iff_norm.mpr hu⟩
  refine ⟨p, ?_⟩
  rw [hLift.basisB_map_eq m p]
  change (Qv.Q.cornerChart m).chart.scaledEmbed (swarmPsiShift (a4CliffordTwist (torusBasisBMap p))) = _
  unfold cdx25p1_bFiber
  congr 3
  simp [torusBasisBMap, p, w, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 3000000 in
/-- A Case-A shell has a crossing on the upper side of the fixed Stage-1
strip, on the very same full B-cap fiber. Both witnesses are in the punctured
torus exterior, hence the crossing survives a seam replacement confined to
the complementary region. The collar premise is an existential margin;
requiring the positive shell radius to be below *every* valid collar
radius would be inconsistent, since agreement is preserved under shrinking. -/
theorem cdx25p1_caseA_shell_straddles_fixed_bFiber
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hExt_margin : ∃ ε_ext : ℝ, ε_s < ε_ext ∧
      (∀ (θ φ : BoundaryS1) (v : Euc 2),
        (7/16 : ℝ)^2 < ‖(θ : Euc 2)-torusBaseE0‖^2 + ‖(φ : Euc 2)-torusBaseE0‖^2 →
        ‖v‖ < 1+ε_ext →
        torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 v))) :
    ∃ (u : Euc 2) (w₀ t : ℝ) (z : Euc4), ‖u‖ = 1 ∧ |w₀| ≤ 1/2 ∧
      -8*α < t ∧ |t| ≤ 1/2 ∧
      z ∈ modelPuncturedTorus4D ∧
      1 < ‖torusThickInvTheta z-torusBaseE0‖^2 + ‖torusThickInvPhi z-torusBaseE0‖^2 ∧
      (S1.t k).torusMap j (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z) =
        cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ t ∧
      cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ (-8*α) ∈
        (S1.T k).stage.toThickened.thickening ∧
      (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → f 0 = t → f 1 ≤ t →
        (∃ a ∈ Icc (0 : ℝ) 1,
          cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ (f a) ∈
            (S1.T k).stage.toThickened.thickening) ∨
        cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ (f 1) ∈
          Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
  have hKd := hKind k j
  rw [hk] at hKd
  obtain ⟨hα0,hαsmall,hρsmall,_,_⟩ := hKd
  obtain ⟨ε_ext,hεs,hEq⟩ := hExt_margin
  obtain ⟨ψ, _, hvn, hprod, hvneg, hvx, hvangle⟩ :=
    cdx25p1_negative_strip_root hp.hεs0 hp.hεs_le
  let vf : Euc 2 := (1+ε_s) • rotAngle2D (-ψ) torusBaseE0
  let v := swarmParFlipV1 sgnV1 vf
  have hvflip : swarmParFlipV1 sgnV1 v = vf := swarmParFlipV1_involutive _ _
  have hv : ‖v‖ = 1+ε_s := (norm_swarmParFlipV1 _ _).trans hvn
  let Θ := rotAngle2D τ torusAntiE0
  let Φ := rotAngle2D φ (-torusAntiE0)
  have hΘ : ‖Θ‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hΦ : ‖Φ‖ = 1 := by rw [norm_rotAngle2D, norm_neg, norm_torusAntiE0]
  have hΘdist : 1 ≤ ‖Θ-torusBaseE0‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Θ, PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hc := Real.cos_pos_of_mem_Ioo
      (show τ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
        ⟨by linarith [(abs_le.mp hp.hτ_abs).1, Real.two_le_pi],
         by linarith [(abs_le.mp hp.hτ_abs).2, Real.two_le_pi]⟩)
    nlinarith [Real.cos_sq_add_sin_sq τ]
  have hQ : (7/16 : ℝ)^2 < ‖Θ-torusBaseE0‖^2+‖Φ-torusBaseE0‖^2 := by
    nlinarith [sq_nonneg ‖Φ-torusBaseE0‖]
  let φmid := rotAngle2D ((if sgnV1 then ψ else -ψ)-s) torusBaseE0
  have hmid : ‖φmid‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  obtain ⟨φin, hφin, hpin⟩ := s2bPinch2D_surj_sphere hmid
  let z := torusThickMap torusAntiE0 φin 0
  have hanti : ‖torusAntiE0-torusBaseE0‖^2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [torusAntiE0,torusBaseE0]; norm_num
  have hz : z ∈ modelPuncturedTorus4D := by
    refine ⟨((⟨torusAntiE0,mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩,
      ⟨φin,mem_sphere_zero_iff_norm.mpr hφin⟩), ⟨0,mem_closedBall_self zero_le_one⟩), ⟨?_,trivial⟩,rfl⟩
    change (1/16 : ℝ) ≤ ‖torusAntiE0-torusBaseE0‖^2+‖φin-torusBaseE0‖^2
    rw [hanti]; nlinarith [sq_nonneg ‖φin-torusBaseE0‖]
  have hzfar : 1 < ‖torusThickInvTheta z-torusBaseE0‖^2+‖torusThickInvPhi z-torusBaseE0‖^2 := by
    have hinv := torusThickInv_leftInverse norm_torusAntiE0 hφin (by simp : ‖(0:Euc 2)‖ ≤ 1)
    change 1 < ‖torusThickInvTheta (torusThickMap torusAntiE0 φin 0)-torusBaseE0‖^2+
      ‖torusThickInvPhi (torusThickMap torusAntiE0 φin 0)-torusBaseE0‖^2
    rw [hinv.1,hinv.2.1,hanti]; nlinarith [sq_nonneg ‖φin-torusBaseE0‖]
  have hS : s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z = torusThickMap Θ Φ v := by
    unfold s2bShellPinched
    have hP : s2bPinchTorus z = torusThickMap torusAntiE0 φmid 0 := by
      dsimp only [z]; rw [s2bPinchTorus_on_thick (by simp : |(0:Euc 2) 1|<2),hpin]
    rw [hP]
    change s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap torusAntiE0 φmid 0) = _
    rw [s2bShellMidA_on_thick τ φ s ε_s ε_t0 ε_t1 sgn norm_torusAntiE0 hmid (by simp) (by simp)]
    have hzero : tgReflY2D (!sgn) (0:Euc 2) = 0 := by cases sgn <;> ext i <;> fin_cases i <;> simp [tgReflY2D]
    rw [hzero]
    simp only [PiLp.zero_apply,mul_zero,add_zero, Θ, Φ, φmid]
    rw [cdx25p1_rot_add, show s + ((if sgnV1 then ψ else -ψ)-s) = (if sgnV1 then ψ else -ψ) by ring]
    congr 1
    dsimp only [v,vf]
    cases sgnV1 <;> ext i <;> fin_cases i <;>
      simp [swarmParFlipV1,rotAngle2D_torusBaseE0,Real.cos_neg,Real.sin_neg]
  let u := swarmPuncDiskDiffeo2D.toEquiv Φ
  let w₀ := 8*(ρ*τ)
  let t := -8*(α+ρ*stripAngle (vf 1))
  have hu : ‖u‖ = 1 := by rw [norm_swarmPuncDiskDiffeo2D,hΦ]
  have hw : |w₀| ≤ 1/2 := by
    dsimp only [w₀]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<8),abs_of_pos hρ0]
    nlinarith [mul_le_mul_of_nonneg_left hp.hτ_abs hρ0.le]
  have hneg : stripAngle (vf 1) < 0 := by
    rw [← stripAngle_zero]; exact stripAngle_strictMono hvneg
  have hct : -8*α < t := by dsimp only [t]; nlinarith [mul_neg_of_pos_of_neg hρ0 hneg]
  have ht : |t| ≤ 1/2 := by
    dsimp only [t]; rw [abs_mul,abs_of_neg (by norm_num : (-8:ℝ)<0),neg_neg]
    have ha := abs_add_le α (ρ*stripAngle (vf 1))
    rw [abs_of_pos hα0,abs_mul,abs_of_pos hρ0] at ha
    nlinarith [mul_le_mul_of_nonneg_left hvangle.le hρ0.le]
  have hS_eq : (S1.t k).torusMap j (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z) =
      cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ t := by
    rw [hS, (hEq ⟨Θ,mem_sphere_zero_iff_norm.mpr hΘ⟩ ⟨Φ,mem_sphere_zero_iff_norm.mpr hΦ⟩ v hQ (by rw [hv]; linarith only [hεs])).2,
      (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap_eq]
    have h := cdx25p1_par_map_at_negative_chord sgnV1 (α:=α) (ρ:=ρ) (τ:=τ) (φ:=Φ) (v:=v) hp.hτ_abs hΦ
      (show ‖v‖ < 2 by rw [hv]; linarith [hp.hεs_le])
      (by rw [hvflip]; exact hprod) (by rw [hvflip]; exact hvx)
    rw [← show Θ = rotAngle2D τ torusAntiE0 from rfl, hvflip] at h
    apply congrArg (Qv.Q.cornerChart m).chart.scaledEmbed
    exact h
  -- The fixed point on the same fiber is `v = -e₀` in the Stage-1 torus.
  let vfix : Euc 2 := -torusBaseE0
  let zfix := torusThickMap Θ Φ vfix
  have hvfix : ‖vfix‖ = 1 := by rw [norm_neg,norm_torusBaseE0]
  have hfixmem : zfix ∈ modelPuncturedTorus4D := by
    refine ⟨((⟨Θ,mem_sphere_zero_iff_norm.mpr hΘ⟩,⟨Φ,mem_sphere_zero_iff_norm.mpr hΦ⟩),
      ⟨vfix,mem_closedBall_zero_iff.mpr hvfix.le⟩),⟨?_,trivial⟩,rfl⟩
    change (1/16:ℝ) ≤ ‖Θ-torusBaseE0‖^2+‖Φ-torusBaseE0‖^2
    nlinarith only [hΘdist, sq_nonneg ‖Φ-torusBaseE0‖]
  have hflipfix : swarmParFlipV1 sgnV1 vfix = vfix := by
    cases sgnV1 <;> ext i <;> fin_cases i <;> simp [vfix,swarmParFlipV1,torusBaseE0]
  have hvf0 : vfix 0 = -1 := by simp [vfix,torusBaseE0]
  have hvf1 : vfix 1 = 0 := by simp [vfix,torusBaseE0]
  have hsd0 : stripDeriv 0 = 1 := by
    rw [stripDeriv_eq_arcsin_deriv (by norm_num : |(0:ℝ)|≤1/2)]; norm_num
  have hF : (S1.t k).torusMap j zfix =
      cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ (-8*α) := by
    dsimp only [zfix]
    rw [(hEq ⟨Θ,mem_sphere_zero_iff_norm.mpr hΘ⟩ ⟨Φ,mem_sphere_zero_iff_norm.mpr hΦ⟩ vfix hQ
      (by rw [hvfix]; linarith only [hp.hεs0, hεs])).2,(SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap_eq]
    have h := cdx25p1_par_map_at_negative_chord sgnV1 (α:=α) (ρ:=ρ) (τ:=τ) (φ:=Φ) (v:=vfix) hp.hτ_abs hΦ
      (show ‖vfix‖ < 2 by rw [hvfix]; norm_num)
      (by rw [hflipfix,hvf0,hvf1,hsd0]; norm_num)
      (by rw [hflipfix,hvf0]; norm_num)
    rw [← show Θ = rotAngle2D τ torusAntiE0 from rfl, hflipfix,hvf1,stripAngle_zero,mul_zero,add_zero] at h
    apply congrArg (Qv.Q.cornerChart m).chart.scaledEmbed
    exact h
  have hfixed : cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ (-8*α) ∈
      (S1.T k).stage.toThickened.thickening := by
    rw [← hF,S1.stage1_thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨j,zfix,hfixmem,rfl⟩)
  refine ⟨u,w₀,t,z,hu,hw,hct,ht,hz,hzfar,hS_eq,hfixed,?_⟩
  intro f hf hstart hdown
  by_cases hhit : ∃ a ∈ Icc (0 : ℝ) 1,
      cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ (f a) ∈
        (S1.T k).stage.toThickened.thickening
  · exact Or.inl hhit
  · right
    have havoid : ∀ a ∈ Icc (0 : ℝ) 1, f a ≠ -8*α := by
      intro a ha heq
      exact hhit ⟨a,ha,heq.symm ▸ hfixed⟩
    have hfinal := cdx25p1_downward_fiber_obstruction hct
      (by linarith only [hαsmall]) (abs_le.mp ht).2 f hf hstart hdown havoid
    exact cdx25p1_bFiber_mem_full_bB Qv hLift m hu hw (abs_le.mpr hfinal)

set_option maxHeartbeats 3000000 in
/-- A family of ambient equivalences fixing the relevant Stage-1 thickening
cannot realize a pure downward B-fiber detour on the exterior of a Case-A
shell of an actual frozen Sub2.5 punctured body. The final body is required
to satisfy its literal fields, not an auxiliary thinned-cap formulation.
The exterior equality allows arbitrary neck replacement in the complement. -/
theorem cdx25p1_caseA_fixing_detour_not_puncturedBody
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {η_cap η_pre2 η_sep : ControlRadius}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Extra05ESub25PuncturedBody G x) (i : Fin B.g)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hExt_margin : ∃ ε_ext : ℝ, ε_s < ε_ext ∧
      (∀ (θ φ : BoundaryS1) (v : Euc 2),
        (7/16 : ℝ)^2 < ‖(θ : Euc 2)-torusBaseE0‖^2 + ‖(φ : Euc 2)-torusBaseE0‖^2 →
        ‖v‖ < 1+ε_ext →
        torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 v)))
    (D : ℝ → M ≃ M)
    (hFix : ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ (S1.T k).stage.toThickened.thickening, D a p = p)
    (hFiber : ∀ (u : Euc 2) (w₀ t : ℝ), ‖u‖ = 1 → |w₀| ≤ 1/2 → -8*α < t →
      |t| ≤ 1/2 → ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ f 0 = t ∧ f 1 ≤ t ∧
        ∀ a ∈ Icc (0 : ℝ) 1,
          D a (cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ t) =
            cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ (f a))
    (hBody_eq : ∀ z ∈ modelPuncturedTorus4D,
      1 < ‖torusThickInvTheta z-torusBaseE0‖^2 + ‖torusThickInvPhi z-torusBaseE0‖^2 →
      B.torusMap i z =
        D 1 ((S1.t k).torusMap j (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z))) :
    False := by
  obtain ⟨u,w₀,t,z,hu,hw,hct,ht,hz,hfar,hS_eq,_,hOb⟩ :=
    cdx25p1_caseA_shell_straddles_fixed_bFiber Qv hLift S1 hk hKind hp sgn hExt_margin
  obtain ⟨f,hf,hstart,hdown,hAlong⟩ := hFiber u w₀ t hu hw hct ht
  have hImg : B.torusMap i z ∈ B.torusMap i '' modelPuncturedTorus4D := ⟨z,hz,rfl⟩
  have hStage : Disjoint (B.torusMap i '' modelPuncturedTorus4D)
      (S1.T k).stage.toThickened.thickening := by
    by_cases h : k = x.1
    · rw [h]
      exact B.htor_lower i
    · refine B.hBody_clear_ext.mono (fun p hp' => Or.inr (mem_iUnion.mpr ⟨i,hp'⟩)) ?_
      intro p hp'
      exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨k,h⟩,hp'⟩))
  have hNoStage := Set.disjoint_left.mp hStage hImg
  have hEnd : B.torusMap i z =
      D 1 (cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ t) := by
    rw [hBody_eq z hz hfar,hS_eq]
  have hOne : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  rcases hOb f hf hstart hdown with ⟨a,ha,hhit⟩ | hBdy
  · have hEq : D a (cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ t) =
        D a (cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ (f a)) :=
      (hAlong a ha).trans (hFix a ha _ hhit).symm
    have hSrc : cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed u w₀ t ∈
        (S1.T k).stage.toThickened.thickening := by
      rw [(D a).injective hEq]
      exact hhit
    apply hNoStage
    rw [hEnd,hFix 1 hOne _ hSrc]
    exact hSrc
  · have hFinal : B.torusMap i z ∈
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
      rw [hEnd,hAlong 1 hOne]
      exact hBdy
    exact Set.disjoint_left.mp (B.hOpenBody_clear_bB m)
      (Or.inr (mem_iUnion.mpr ⟨i,hImg⟩)) hFinal

/-- The full, unthinned B attaching region is inside the actual corner
chart, not just an abstract coordinate patch. -/
theorem cdx25p1_full_bB_subset_chart
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) (m : Qv.Q.S.κ) :
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
      (Qv.Q.cornerChart m).chart.imgBall := by
  rintro _ ⟨p,rfl⟩
  rw [hLift.basisB_map_eq m p]
  have h2 := swarmModelStage_thickening_subset_ball2
    (swarmModelStage.toThickened.basisB_subset swarmModelIdx0 ⟨p,rfl⟩)
  exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
    ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4) h2), rfl⟩

/-- The entire corner-chart budget is already strictly below the input
control radius. In particular any subset of it (including a local support)
obeys that strict bound. This does not give geometric clearance. -/
theorem cdx25p1_corner_chart_budget (m : Qv.Q.S.κ) :
    HasControlDiameter r η (Qv.Q.cornerChart m).chart.imgBall :=
  hasControlDiameter_mono_radius (stage4PieceRadius_le_fill η) (Qv.Q.cornerChart m).imgBall_small

end Lift

section CanonicalBudget

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- Both the sprint's stated fine budget and the literal frozen handoff's
branch radius admit any support contained in the corner chart. -/
theorem cdx25p1_corner_chart_budget_v4
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (m : Qv.Q.S.κ) {A : Set M} (hA : A ⊆ (Qv.Q.cornerChart m).chart.imgBall) :
    HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) A ∧
    HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) A := by
  exact ⟨(cdx25p1_corner_chart_budget Qv m).mono hA,
    (hasControlDiameter_mono_radius (SwarmV5.swarmGuide_twoRound_piece_le_pieceRadius η_fill)
      (Qv.Q.cornerChart m).imgBall_small).mono hA⟩

end CanonicalBudget

#print axioms cdx25p1_downward_fiber_obstruction
#print axioms cdx25p1_no_uniform_positive_collar_margin
#print axioms cdx25p1_negative_strip_root
#print axioms cdx25p1_bFiber_mem_full_bB
#print axioms cdx25p1_par_map_at_negative_chord
#print axioms cdx25p1_caseA_shell_straddles_fixed_bFiber
#print axioms cdx25p1_caseA_fixing_detour_not_puncturedBody
#print axioms cdx25p1_full_bB_subset_chart
#print axioms cdx25p1_corner_chart_budget
#print axioms cdx25p1_corner_chart_budget_v4

end Poincare4DModern.Core
