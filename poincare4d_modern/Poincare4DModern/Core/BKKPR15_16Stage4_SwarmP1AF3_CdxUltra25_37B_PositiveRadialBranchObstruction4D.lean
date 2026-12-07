import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_36B_WideChartWinding4D

/-!
The lower-half-plane wall root can be retained in the proof of the
two-parameter winding obstruction. Consequently the only radial
restrictions needed at that root are the positivity of the original
two radial scaling factors, without an upper radial-norm bound.
This is still a chart-local theorem, not a global obstruction for
arbitrary embeddings.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private def sweepAngleClip (t : ℝ) : ℝ :=
  max Real.pi (min (2 * Real.pi) t)

private lemma sweepAngleClip_left {t : ℝ} (ht : t ≤ Real.pi) :
    sweepAngleClip t = Real.pi := by
  unfold sweepAngleClip
  rw [min_eq_right (by linarith [Real.pi_pos]), max_eq_left ht]

private lemma sweepAngleClip_right {t : ℝ} (ht : 2 * Real.pi ≤ t) :
    sweepAngleClip t = 2 * Real.pi := by
  unfold sweepAngleClip
  rw [min_eq_left ht, max_eq_right (by linarith [Real.pi_pos])]

private lemma sweepAngleClip_interior {t : ℝ} (ht1 : Real.pi < t)
    (ht2 : t < 2 * Real.pi) : sweepAngleClip t = t := by
  unfold sweepAngleClip
  rw [min_eq_right ht2.le, max_eq_right ht1.le]

private lemma sweepAngleClip_cont : Continuous sweepAngleClip :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma sweep_normal_wall_bottom (R : ℝ) (hR : 1 < R) :
    let v := R • rotAngle2D Real.pi torusBaseE0
    v 0 * stripDeriv (v 1) < -1 := by
  dsimp only
  have hs : stripDeriv 0 = 1 := by
    rw [stripDeriv_eq_arcsin_deriv (by norm_num : |(0 : ℝ)| ≤ 1/2)]
    norm_num
  simp [rotAngle2D_torusBaseE0, PiLp.smul_apply, hs]
  linarith

private lemma sweep_normal_wall_top (R : ℝ) (hR : 1 < R) :
    let v := R • rotAngle2D (2 * Real.pi) torusBaseE0
    (-1 : ℝ) < v 0 * stripDeriv (v 1) := by
  dsimp only
  have hs : stripDeriv 0 = 1 := by
    rw [stripDeriv_eq_arcsin_deriv (by norm_num : |(0 : ℝ)| ≤ 1/2)]
    norm_num
  simp [rotAngle2D_torusBaseE0, PiLp.smul_apply, hs]
  linarith

set_option maxHeartbeats 2000000 in
/-- A degree-one two-angle lift with bounded deviation from the identity and
arbitrary continuous radius R>1 must meet the antipodal-normal-strip wall.
No smallness of the bounded angular perturbation is required. This is a
lift-space theorem: the domain is the whole parameter plane. Application to
a punctured torus requires a separate extension/localization argument. -/
theorem cdxUltra25_bounded_lift_lower_wall
    (a b R : Euc 2 → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hR : Continuous R)
    (hR_gt : ∀ x, 1 < R x)
    (E : ℝ) (_hE : 0 ≤ E)
    (ha_err : ∀ x, |a x - x 0| ≤ E)
    (hb_err : ∀ x, |b x - x 1| ≤ E) :
    ∃ x, a x = 0 ∧ Real.pi < b x ∧ b x < 2 * Real.pi ∧
      let v := R x • rotAngle2D (b x) torusBaseE0
      v 0 * stripDeriv (v 1) = -1 := by
  let L := 2 * (E + 2 * Real.pi + 1)
  let T : Euc 2 → Euc 2 := fun x => L • x
  have hT : Continuous T := (continuous_const (y := L)).smul continuous_id
  let A := a ∘ T
  let C := fun x => sweepAngleClip (b (T x))
  have hC : Continuous C := sweepAngleClip_cont.comp (hb.comp hT)
  let V : Euc 2 → Euc 2 := fun x => R (T x) • rotAngle2D (C x) torusBaseE0
  have hrot : Continuous (fun t : ℝ => rotAngle2D t torusBaseE0) :=
    contDiff_rotAngle2D.continuous.comp (continuous_id.prodMk continuous_const)
  have hV : Continuous V := (hR.comp hT).smul (hrot.comp hC)
  let G := fun x => V x 0 * stripDeriv (V x 1) + 1
  have hV0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hV
  have hV1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hV
  have hG : Continuous G :=
    (hV0.mul (contDiff_stripDeriv.continuous.comp hV1)).add continuous_const
  have hAL : ∀ x ∈ cdxUltra25SweepBox, x 0 = -(1/2:ℝ) → A x ≤ 0 := by
    intro x _ hx
    have h := (abs_le.mp (ha_err (T x))).2
    change A x - (T x) 0 ≤ E at h
    have heq : (T x) 0 = -(E + 2 * Real.pi + 1) := by
      change L * x 0 = _
      rw [hx]; dsimp [L]; ring
    rw [heq] at h
    linarith [Real.pi_pos]
  have hAR : ∀ x ∈ cdxUltra25SweepBox, x 0 = 1/2 → 0 ≤ A x := by
    intro x _ hx
    have h := (abs_le.mp (ha_err (T x))).1
    change -E ≤ A x - (T x) 0 at h
    have heq : (T x) 0 = E + 2 * Real.pi + 1 := by
      change L * x 0 = _
      rw [hx]; dsimp [L]; ring
    rw [heq] at h
    linarith [Real.pi_pos]
  have hGL : ∀ x ∈ cdxUltra25SweepBox, x 1 = -(1/2:ℝ) → G x ≤ 0 := by
    intro x _ hx
    have h := (abs_le.mp (hb_err (T x))).2
    have heq : (T x) 1 = -(E + 2 * Real.pi + 1) := by
      change L * x 1 = _
      rw [hx]; dsimp [L]; ring
    rw [heq] at h
    have hcl : C x = Real.pi := sweepAngleClip_left (by linarith [Real.pi_pos])
    have hh := sweep_normal_wall_bottom (R (T x)) (hR_gt (T x))
    change V x 0 * stripDeriv (V x 1) + 1 ≤ 0
    unfold V
    rw [hcl]
    dsimp only at hh
    linarith
  have hGH : ∀ x ∈ cdxUltra25SweepBox, x 1 = 1/2 → 0 ≤ G x := by
    intro x _ hx
    have h := (abs_le.mp (hb_err (T x))).1
    have heq : (T x) 1 = E + 2 * Real.pi + 1 := by
      change L * x 1 = _
      rw [hx]; dsimp [L]; ring
    rw [heq] at h
    have hcl : C x = 2 * Real.pi := sweepAngleClip_right (by linarith)
    have hh := sweep_normal_wall_top (R (T x)) (hR_gt (T x))
    change 0 ≤ V x 0 * stripDeriv (V x 1) + 1
    unfold V
    rw [hcl]
    dsimp only at hh
    linarith
  obtain ⟨x,hx,hAx,hGx⟩ := cdxUltra25_sweep_box_simultaneous_zero A G
    (ha.comp hT).continuousOn hG.continuousOn hAL hAR hGL hGH
  have hroot : V x 0 * stripDeriv (V x 1) = -1 := by
    change V x 0 * stripDeriv (V x 1) + 1 = 0 at hGx
    linarith
  have hlo : Real.pi < b (T x) := by
    by_contra! h
    have hh := sweep_normal_wall_bottom (R (T x)) (hR_gt (T x))
    unfold V C at hroot
    rw [sweepAngleClip_left h] at hroot
    dsimp only at hh
    linarith
  have hhi : b (T x) < 2 * Real.pi := by
    by_contra! h
    have hh := sweep_normal_wall_top (R (T x)) (hR_gt (T x))
    unfold V C at hroot
    rw [sweepAngleClip_right h] at hroot
    dsimp only at hh
    linarith
  refine ⟨T x,hAx,hlo,hhi,?_⟩
  unfold V C at hroot
  rw [sweepAngleClip_interior hlo hhi] at hroot
  exact hroot

theorem cdxUltra25_windingLift_lower_wall
    (F : Euc 2 → Euc 2) (hF : Continuous F)
    (L : Euc 2 ≃L[ℝ] Euc 2)
    (hshift : ∀ (x : Euc 2) (n : Fin 2 → ℤ),
      F (x + cdxUltra25_intVec n) = F x + L (cdxUltra25_intVec n))
    (R : Euc 2 → ℝ) (hR : Continuous R)
    (hR_gt : ∀ x, 1 < R x) :
    ∃ x, F x 0 = 0 ∧ Real.pi < F x 1 ∧ F x 1 < 2 * Real.pi ∧
      let v := R x • rotAngle2D (F x 1) torusBaseE0
      v 0 * stripDeriv (v 1) = -1 := by
  obtain ⟨E,hE0,hE⟩ := cdxUltra25_windingLift_bounded_error F hF L hshift
  let G : Euc 2 → Euc 2 := F ∘ L.symm
  have hG : Continuous G := hF.comp L.symm.continuous
  have hGerr (x : Euc 2) (i : Fin 2) : |G x i - x i| ≤ E := by
    have hb := hE (L.symm x)
    rw [L.apply_symm_apply] at hb
    exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (G x-x) i)).trans hb
  obtain ⟨z,hz0,hzlo,hzhi,hz1⟩ := cdxUltra25_bounded_lift_lower_wall
    (fun x => G x 0) (fun x => G x 1) (R ∘ L.symm)
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hG)
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hG)
    (hR.comp L.symm.continuous) (fun x => hR_gt (L.symm x))
    E hE0 (fun x => hGerr x 0) (fun x => hGerr x 1)
  exact ⟨L.symm z,hz0,hzlo,hzhi,hz1⟩

theorem cdxUltra25_par_map_negative_chord_box
    (sgn : Bool) {α ρ τ : ℝ} {φ v : Euc 2}
    (hτ : |τ| ≤ 1/16) (hφ : ‖φ‖ = 1)
    (hv0 : |v 0| < 4) (hv1 : |v 1| < 4)
    (hprod : (swarmParFlipV1 sgn v) 0 * stripDeriv ((swarmParFlipV1 sgn v) 1) = -1)
    (hx : (swarmParFlipV1 sgn v) 0 ≤ -(1/2 : ℝ)) :
    swarmParTorusMap sgn α ρ (torusThickMap (rotAngle2D τ torusAntiE0) φ v) =
      cdx25p1_bFiber id (swarmPuncDiskDiffeo2D.toEquiv φ) (8*(ρ*τ))
        (-8*(α+ρ*stripAngle ((swarmParFlipV1 sgn v) 1))) := by
  let θ := rotAngle2D τ torusAntiE0
  let vf := swarmParFlipV1 sgn v
  have hθn : ‖θ‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hvf0 : |vf 0| < 4 := by rw [swarmParFlipV1_apply0]; exact hv0
  have hvf1 : |vf 1| < 4 := by
    dsimp only [vf]
    rw [swarmParFlipV1_apply1]
    split_ifs <;> simpa using hv1
  obtain ⟨h1,h2,h3⟩ := cdxUltra25_torusInv_wide hθn hφ hv0 hv1
  obtain ⟨k1,k2,k3⟩ := cdxUltra25_torusInv_wide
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


section ActualChart
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

theorem cdxUltra25_box_antipode_hits_full_bB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1/200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α/8)
    {φ v : Euc 2} (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 4) (hv1 : |v 1| < 4)
    (hw : v 0 * stripDeriv (v 1) = -1) :
    (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmParTorusMap sgnV1 α ρ (torusThickMap torusAntiE0 φ v)) ∈
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  let vf := swarmParFlipV1 sgnV1 v
  have h0 : vf 0 = v 0 := swarmParFlipV1_apply0 _ _
  have hsd : stripDeriv (vf 1) = stripDeriv (v 1) := by
    have hsq : (vf 1)^2 = (v 1)^2 := by
      dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> ring
    unfold stripDeriv; rw [hsq]
  have hprod : vf 0 * stripDeriv (vf 1) = -1 := by rw [h0,hsd]; exact hw
  have hs2 : Real.sqrt 2 < 3/2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hx : vf 0 ≤ -(1/2 : ℝ) := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h (show 0 < stripDeriv (vf 1) by
      linarith only [(stripDeriv_bounds (vf 1)).1])
    rw [hprod] at hh
    linarith only [hh,(stripDeriv_bounds (vf 1)).2,hs2]
  have hyv : |vf 1| < 4 := by
    dsimp only [vf]
    rw [swarmParFlipV1_apply1]
    split_ifs <;> simpa using hv1
  have hang : |stripAngle (vf 1)| ≤ 6 := by
    have h := abs_stripAngle_le (vf 1)
    nlinarith only [h,hs2,mul_le_mul_of_nonneg_left hyv.le (Real.sqrt_nonneg 2)]
  have hβ : |-8*(α+ρ*stripAngle (vf 1))| ≤ 1/2 := by
    rw [abs_mul,abs_of_neg (by norm_num : (-8:ℝ)<0),neg_neg]
    have hs := abs_add_le α (ρ*stripAngle (vf 1))
    rw [abs_of_pos hα0,abs_mul,abs_of_pos hρ0] at hs
    have hb := mul_le_mul_of_nonneg_left hang hρ0.le
    linarith only [hs,hb,hρ,hα]
  have heq := cdxUltra25_par_map_negative_chord_box sgnV1 (α:=α) (ρ:=ρ)
    (τ:=0) (φ:=φ) (v:=v) (by norm_num) hφ hv0 hv1 hprod hx
  rw [rotAngle2D_zero] at heq
  rw [heq]
  have hu : ‖swarmPuncDiskDiffeo2D.toEquiv φ‖ = 1 := by rw [norm_swarmPuncDiskDiffeo2D,hφ]
  change cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed
    (swarmPuncDiskDiffeo2D.toEquiv φ) (8*(ρ*0)) (-8*(α+ρ*stripAngle (vf 1))) ∈ _
  exact cdx25p1_bFiber_mem_full_bB Qv hLift m hu (by norm_num) hβ


/-- A nonsingular angular sweep in the positive-radial coordinate branch
hits full B, regardless of its radial-norm upper bound. Positivity of
the original torus radial factors and chart formula agreement are needed
only on antipodal retained points in the lower normal half-plane. -/
theorem cdxUltra25_positive_radial_winding_hits_full_bB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (F : Euc 2 → Euc 2) (hF : Continuous F)
    (L : Euc 2 ≃L[ℝ] Euc 2)
    (hshift : ∀ (x : Euc 2) (n : Fin 2 → ℤ),
      F (x + cdxUltra25_intVec n) = F x + L (cdxUltra25_intVec n))
    (φ : Euc 2 → BoundaryS1) (R : Euc 2 → ℝ) (hR : Continuous R)
    (hR_gt : ∀ x, 1 < R x)
    (D : Set (Euc 2))
    (hRemoved : ∀ x ∉ D, F x 0 ≠ 0 ∨ |(R x • rotAngle2D (F x 1) torusBaseE0) 1| ≤ 1/2)
    (hRadial : ∀ x ∈ D, F x 0 = 0 → Real.pi < F x 1 → F x 1 < 2 * Real.pi →
      let v := R x • rotAngle2D (F x 1) torusBaseE0;
      (-4 : ℝ) < v 0 ∧ (-4 : ℝ) < v 1)
    (hAgree : ∀ x ∈ D, F x 0 = 0 → Real.pi < F x 1 → F x 1 < 2 * Real.pi →
      let z := torusThickMap torusAntiE0 (φ x).1 (R x • rotAngle2D (F x 1) torusBaseE0)
      (S1.t k).torusMap j z = (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap z) :
    ∃ x ∈ D, F x 0 = 0 ∧ Real.pi < F x 1 ∧ F x 1 < 2 * Real.pi ∧
      (S1.t k).torusMap j (torusThickMap
        (rotAngle2D (F x 0) torusAntiE0) (φ x).1 (R x • rotAngle2D (F x 1) torusBaseE0)) ∈
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  have hKd := hKind k j
  rw [hk] at hKd
  obtain ⟨hα0,hαsmall,hρsmall,_,_⟩ := hKd
  obtain ⟨x,hx0,hxlo,hxhi,hw⟩ := cdxUltra25_windingLift_lower_wall F hF L hshift R hR hR_gt
  let v := R x • rotAngle2D (F x 1) torusBaseE0
  have hvn : ‖v‖ = R x := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hR_gt x]), norm_rotAngle2D,
      norm_torusBaseE0, mul_one]
  have hx : x ∈ D := by
    by_contra! hh
    rcases hRemoved x hh with h | h
    · exact h hx0
    · have hvgt : 1 < ‖v‖ := hvn.symm ▸ hR_gt x
      exact (not_lt_of_ge h) (cdxUltra25_strip_root_abs_one_gt_half hvgt hw)
  have hv1neg : v 1 < 0 := by
    have hsin : 0 < Real.sin (F x 1 - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub, Real.cos_pi, Real.sin_pi] at hsin
    have hsin' : Real.sin (F x 1) < 0 := by linarith
    change (R x • rotAngle2D (F x 1) torusBaseE0) 1 < 0
    simp only [PiLp.smul_apply, smul_eq_mul, rotAngle2D_torusBaseE0, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact mul_neg_of_pos_of_neg (by linarith [hR_gt x]) hsin'
  have hv0neg : v 0 < 0 := by
    by_contra! hn
    have hp := mul_nonneg hn (zero_le_one.trans (stripDeriv_bounds (v 1)).1)
    change v 0 * stripDeriv (v 1) = -1 at hw
    rw [hw] at hp
    norm_num at hp
  obtain ⟨hv0lo,hv1lo⟩ := hRadial x hx hx0 hxlo hxhi
  have hv0abs : |v 0| < 4 := abs_lt.mpr ⟨hv0lo, hv0neg.trans (by norm_num)⟩
  have hv1abs : |v 1| < 4 := abs_lt.mpr ⟨hv1lo, hv1neg.trans (by norm_num)⟩
  refine ⟨x,hx,hx0,hxlo,hxhi,?_⟩
  rw [hx0,rotAngle2D_zero,hAgree x hx hx0 hxlo hxhi,
    (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap_eq]
  exact cdxUltra25_box_antipode_hits_full_bB Qv hLift m sgnV1 hα0 hαsmall hρ0 hρsmall
    (mem_sphere_zero_iff_norm.mp (φ x).2) hv0abs hv1abs hw

end ActualChart

#print axioms cdxUltra25_bounded_lift_lower_wall
#print axioms cdxUltra25_windingLift_lower_wall
#print axioms cdxUltra25_par_map_negative_chord_box
#print axioms cdxUltra25_box_antipode_hits_full_bB
#print axioms cdxUltra25_positive_radial_winding_hits_full_bB

end Poincare4DModern.Core
