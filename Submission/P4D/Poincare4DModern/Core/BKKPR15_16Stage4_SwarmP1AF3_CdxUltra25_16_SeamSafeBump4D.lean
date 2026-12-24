import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_08_BumpedShellEmbedding4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Widened angular correction with cutoff zero throughout |v₁| ≤ 15/32,
and one on |v₁| ≥ 1/2. Its narrow transition retains full-B clearance
while preserving the complete original model puncture seam (including
all normal disc parameters). No assertion of completed seam gluing.
-/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Smooth cutoff, identically zero near the shell's negative/positive
normal-axis meridians and identically one outside the wider band. -/
def cdxUltra25_wideAngleBump (y : ℝ) : ℝ :=
  Real.smoothTransition ((1024 / 31 : ℝ) * (y ^ 2 - (15 / 32)^2))

theorem cdxUltra25_wideAngleBump_smooth : ContDiff ℝ ∞ cdxUltra25_wideAngleBump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const))

theorem cdxUltra25_wideAngleBump_zero {y : ℝ} (hy : |y| ≤ 15 / 32) :
    cdxUltra25_wideAngleBump y = 0 := by
  unfold cdxUltra25_wideAngleBump
  apply Real.smoothTransition.zero_of_nonpos
  have hs : y ^ 2 ≤ (15 / 32 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  nlinarith

theorem cdxUltra25_wideAngleBump_one {y : ℝ} (hy : 1 / 2 ≤ |y|) :
    cdxUltra25_wideAngleBump y = 1 := by
  unfold cdxUltra25_wideAngleBump
  apply Real.smoothTransition.one_of_one_le
  have hs : (1 / 2 : ℝ) ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (by norm_num) hy 2
  nlinarith

def cdxUltra25_wideBumpedAngle (δ : ℝ) (v : Euc 2) : ℝ :=
  -Real.pi + (Real.pi / 2 + 1 / 8) * cdxUltra25_wideAngleBump (v 1) + δ

def cdxUltra25_wideBumpedShellCoord (δ : ℝ) (φ v : Euc 2) : Euc4 :=
  torusThickMap (rotAngle2D (cdxUltra25_wideBumpedAngle δ v) torusBaseE0) φ v

/-- The original local chart is unchanged, exactly, on the near-axis
normal band. -/
theorem cdxUltra25_wideBumpedShellCoord_agrees_near_axis
    (δ : ℝ) (φ v : Euc 2) (hv : |v 1| ≤ 15 / 32) :
    cdxUltra25_wideBumpedShellCoord δ φ v =
      torusThickMap (rotAngle2D (-Real.pi + δ) torusBaseE0) φ v := by
  unfold cdxUltra25_wideBumpedShellCoord cdxUltra25_wideBumpedAngle
  rw [cdxUltra25_wideAngleBump_zero hv, mul_zero, add_zero]

theorem cdxUltra25_wideBumpedAngle_smooth (δ : ℝ) :
    ContDiff ℝ ∞ (cdxUltra25_wideBumpedAngle δ) := by
  unfold cdxUltra25_wideBumpedAngle
  have hy : ContDiff ℝ ∞ (fun v : Euc 2 => v 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (contDiff_const.add (contDiff_const.mul (cdxUltra25_wideAngleBump_smooth.comp hy))).add contDiff_const

/-- Even during the smooth angular excursion, the first angular
coordinate stays far enough from e₀ for the entire extended collar,
regardless of the second angular coordinate. -/
theorem cdxUltra25_wideBumpedAngle_exterior
    {δ : ℝ} (hδ : |δ| ≤ 1 / 16) (φ v : Euc 2) :
    (7 / 16 : ℝ) ^ 2 <
      ‖rotAngle2D (cdxUltra25_wideBumpedAngle δ v) torusBaseE0 - torusBaseE0‖ ^ 2 +
      ‖φ - torusBaseE0‖ ^ 2 := by
  let t := cdxUltra25_wideBumpedAngle δ v
  have hb0 : 0 ≤ cdxUltra25_wideAngleBump (v 1) :=
    Real.smoothTransition.nonneg _
  have hb1 : cdxUltra25_wideAngleBump (v 1) ≤ 1 :=
    Real.smoothTransition.le_one _
  have hbmul : 0 ≤ (Real.pi / 2 + 1 / 8) * cdxUltra25_wideAngleBump (v 1) ∧
      (Real.pi / 2 + 1 / 8) * cdxUltra25_wideAngleBump (v 1) ≤ (Real.pi / 2 + 1 / 8) := by
    exact ⟨mul_nonneg (by linarith [Real.pi_pos]) hb0,
      mul_le_of_le_one_right (by linarith [Real.pi_pos]) hb1⟩
  have htp : |t + Real.pi| ≤ 2 * Real.pi / 3 := by
    rw [abs_le]
    dsimp [t, cdxUltra25_wideBumpedAngle]
    constructor <;> linarith [hbmul.1, hbmul.2, (abs_le.mp hδ).1,
      (abs_le.mp hδ).2, Real.two_le_pi]
  have hc' : Real.cos (2 * Real.pi / 3) ≤ Real.cos |t + Real.pi| :=
    Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, htp.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ htp
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three, Real.cos_abs, Real.cos_add] at hc'
  simp at hc'
  change _ < ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 + _
  rw [rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, torusBaseE0,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, sub_zero]
  nlinarith [Real.cos_sq_add_sin_sq t, sq_nonneg ‖φ - torusBaseE0‖]

section WideLiftCoordinates
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Uniform, full-B clearance of the smooth bumped exterior shell
coordinates for arbitrary second angular coordinate, arbitrary small
angular thickness, and every normal coordinate in the exterior collar.
The model point also lies in the actual corner-chart budget. -/
theorem cdxUltra25_wideBumpedShellCoord_clear_fullB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun m l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart m).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j) :
    ∃ m : Qv.Q.S.κ, ∃ ε_ext : ℝ, 0 < ε_ext ∧
      ∀ (δ : ℝ) (φ : BoundaryS1) (v : Euc 2),
        |δ| ≤ 1 / 16 → 1 < ‖v‖ → ‖v‖ < min (5/4) (1 + ε_ext) →
        cdxUltra25_wideBumpedShellCoord δ φ.1 v ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (cdxUltra25_wideBumpedShellCoord δ φ.1 v) ∉ v6StepDKbB Qv ∧
        (S1.t k).torusMap j (cdxUltra25_wideBumpedShellCoord δ φ.1 v) ∈
          (Qv.Q.cornerChart m).chart.imgBall := by
  have hKd := hKind k j
  have hEx := hExt k j
  cases hk : S1.kind k j with
  | localFill =>
    simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus m sg α ρ hα hρ0 hρ hA hB =>
    rw [hk] at hKd hEx
    obtain ⟨hα0, hα200, hρ8, _, _⟩ := hKd
    obtain ⟨ε_ext, hε0, hEq⟩ := hEx
    refine ⟨m, ε_ext, hε0, fun δ φ v hδ hv1 hvbd => ?_⟩
    let t := cdxUltra25_wideBumpedAngle δ v
    let θ : BoundaryS1 := ⟨rotAngle2D t torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have hQ := cdxUltra25_wideBumpedAngle_exterior hδ φ.1 v
    have h1 := hEq θ φ v hQ (hvbd.trans_le (min_le_right _ _))
    have hvb0 : |v 0| < 5 / 4 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt (hvbd.trans_le (min_le_left _ _))
    have hvb1 : |v 1| < 5 / 4 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt (hvbd.trans_le (min_le_left _ _))
    refine ⟨h1.1, ?_, ?_⟩
    · change (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ _
      rw [h1.2, (SwarmV5.swarmLiftParTorus Qv hLift m sg hα hρ0 hρ).torusMap_eq]
      by_cases hy : |v 1| ≤ 1 / 2
      · exact cdxUltra25_parTorus_off_v6KbB_of_wall Qv hLift hCorner_pw hα0 hα200 hρ0 hρ8
          θ φ hvb0 hvb1 (cdxUltra25_v_off_wall_of_norm_gt_one_and_y_le_half hv1 hy)
      · have hT : t = -Real.pi / 2 + 1/8 + δ := by
          dsimp [t, cdxUltra25_wideBumpedAngle]
          rw [cdxUltra25_wideAngleBump_one (le_of_not_ge hy), mul_one]
          ring
        have htlo : -Real.pi / 2 ≤ t := by rw [hT]; linarith [(abs_le.mp hδ).1]
        have hthi : t ≤ 0 := by rw [hT]; linarith [(abs_le.mp hδ).2, Real.two_le_pi]
        exact r2b_parTorus_neg_quad_disj_v6KbB Qv hLift hCorner_pw m sg hα0 hα200 hρ0 hρ8
          htlo hthi φ hvb0 hvb1
    · change (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∈ _
      rw [h1.2, (SwarmV5.swarmLiftParTorus Qv hLift m sg hα hρ0 hρ).torusMap_eq]
      have hball := (v0_cliffRhoSq_swarmParTorusMap sg hα hρ0 hρ
        (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hvb0 hvb1).2
      exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball), rfl⟩


end WideLiftCoordinates

private lemma cdxUltra25_wideTwist_rot_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a+b) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma cdxUltra25_wideTwist_rot_smul (a s : ℝ) (u : Euc 2) :
    rotAngle2D a (s • u) = s • rotAngle2D a u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

/-- A genuine triangular change of the ambient torus coordinates:
its rotation angle depends only on the second radial coordinate. -/
def cdxUltra25_wideAngularTwist (a : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (rotAngle2D (a * cdxUltra25_wideAngleBump (torusThickInvV z 1)) (euc4ToEuc2Prod z).1,
      (euc4ToEuc2Prod z).2)

theorem cdxUltra25_wideAngularTwist_radial (a : ℝ) (z : Euc4) :
    torusThickInvV (cdxUltra25_wideAngularTwist a z) = torusThickInvV z := by
  unfold cdxUltra25_wideAngularTwist torusThickInvV
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]

theorem cdxUltra25_wideAngularTwist_leftInverse (a : ℝ) :
    Function.LeftInverse (cdxUltra25_wideAngularTwist (-a)) (cdxUltra25_wideAngularTwist a) := by
  intro z
  unfold cdxUltra25_wideAngularTwist at ⊢
  change euc2ProdToEuc4
    (rotAngle2D ((-a) * cdxUltra25_wideAngleBump (torusThickInvV (cdxUltra25_wideAngularTwist a z) 1))
      (euc4ToEuc2Prod (cdxUltra25_wideAngularTwist a z)).1,
     (euc4ToEuc2Prod (cdxUltra25_wideAngularTwist a z)).2) = z
  rw [cdxUltra25_wideAngularTwist_radial]
  unfold cdxUltra25_wideAngularTwist
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, cdxUltra25_wideTwist_rot_add,
    show -a * cdxUltra25_wideAngleBump (torusThickInvV z 1) +
      a * cdxUltra25_wideAngleBump (torusThickInvV z 1) = 0 by ring,
    rotAngle2D_zero, euc2ProdToEuc4_euc4ToEuc2Prod]

theorem cdxUltra25_wideAngularTwist_mapsTo (a : ℝ) :
    MapsTo (cdxUltra25_wideAngularTwist a) torusThickOpenDom torusThickOpenDom := by
  intro z hz
  change (1/2:ℝ) < ‖(euc4ToEuc2Prod (cdxUltra25_wideAngularTwist a z)).1‖ ∧
    ‖(euc4ToEuc2Prod (cdxUltra25_wideAngularTwist a z)).1‖ < 3/2 ∧
    (1/2:ℝ) < ‖(euc4ToEuc2Prod (cdxUltra25_wideAngularTwist a z)).2‖ ∧
    ‖(euc4ToEuc2Prod (cdxUltra25_wideAngularTwist a z)).2‖ < 3/2
  unfold cdxUltra25_wideAngularTwist
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
  exact hz

theorem cdxUltra25_wideAngularTwist_smooth (a : ℝ) :
    ContDiffOn ℝ ∞ (cdxUltra25_wideAngularTwist a) torusThickOpenDom := by
  have hV : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv
  have hang : ContDiffOn ℝ ∞ (fun z : Euc4 => a * cdxUltra25_wideAngleBump (torusThickInvV z 1))
      torusThickOpenDom :=
    contDiffOn_const.mul (cdxUltra25_wideAngleBump_smooth.comp_contDiffOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hV))
  have hf : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) torusThickOpenDom :=
    (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) torusThickOpenDom :=
    (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffOn
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn
    ((contDiff_rotAngle2D.comp_contDiffOn (hang.prodMk hf)).prodMk hs)

/-- Both the twist and its explicit inverse are smooth on the annular
coordinate domain, so no Jacobian degeneracy is introduced. -/
theorem cdxUltra25_wideAngularTwist_bijective_fderiv (a : ℝ) {z : Euc4}
    (hz : z ∈ torusThickOpenDom) :
    Function.Bijective (fderiv ℝ (cdxUltra25_wideAngularTwist a) z) := by
  have hdz := ((cdxUltra25_wideAngularTwist_smooth a).contDiffAt
    (isOpen_torusThickOpenDom.mem_nhds hz)).differentiableAt (by simp)
  have hdy := ((cdxUltra25_wideAngularTwist_smooth (-a)).contDiffAt
    (isOpen_torusThickOpenDom.mem_nhds (cdxUltra25_wideAngularTwist_mapsTo a hz))).differentiableAt (by simp)
  have hcomp_eq : cdxUltra25_wideAngularTwist (-a) ∘ cdxUltra25_wideAngularTwist a = id :=
    funext (cdxUltra25_wideAngularTwist_leftInverse a)
  have hcomp : (fderiv ℝ (cdxUltra25_wideAngularTwist (-a)) (cdxUltra25_wideAngularTwist a z)).comp
      (fderiv ℝ (cdxUltra25_wideAngularTwist a) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hdy hdz, hcomp_eq, fderiv_id]
  have hi : Function.Injective (fderiv ℝ (cdxUltra25_wideAngularTwist a) z) := fun x y hxy => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, hxy, hy]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

theorem cdxUltra25_wideAngularTwist_eq_near_axis (a : ℝ) {z : Euc4}
    (hz : |torusThickInvV z 1| ≤ 15/32) :
    cdxUltra25_wideAngularTwist a z = z := by
  unfold cdxUltra25_wideAngularTwist
  rw [cdxUltra25_wideAngleBump_zero hz, mul_zero, rotAngle2D_zero,
    euc2ProdToEuc4_euc4ToEuc2Prod]

theorem cdxUltra25_wideAngularTwist_on_thick (a : ℝ) {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    cdxUltra25_wideAngularTwist a (torusThickMap θ φ v) =
      torusThickMap (rotAngle2D (a * cdxUltra25_wideAngleBump (v 1)) θ) φ v := by
  unfold cdxUltra25_wideAngularTwist
  rw [(torusThickInv_leftInverse_open hθ hφ hv0 hv1).2.2.1]
  unfold torusThickMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, cdxUltra25_wideTwist_rot_smul]

/-- Bumped version of the existing Case-A pinched shell. -/
def cdxUltra25_widePinchedA (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) : Euc4 → Euc4 :=
  cdxUltra25_wideAngularTwist (Real.pi/2 + 1/8) ∘ s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn

private lemma cdxUltra25_widePinchedA_mem {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool) :
    MapsTo (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn) swarmParTorusOpenDom torusThickOpenDom := by
  intro z hz
  exact (s2bShellMid_mem_and_leftInv false hp sgn (s2bPinchTorus_mapsTo_openDom hz)).1

theorem cdxUltra25_widePinchedA_smooth {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool) :
    ContDiffOn ℝ ∞ (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) swarmParTorusOpenDom :=
  (cdxUltra25_wideAngularTwist_smooth _).comp (contDiffOn_s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn)
    (cdxUltra25_widePinchedA_mem hp sgn)

theorem cdxUltra25_widePinchedA_injOn {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool) :
    Set.InjOn (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) swarmParTorusOpenDom := by
  intro x hx y hy hxy
  exact s2bShellPinched_injOn false hp sgn hx hy
    ((cdxUltra25_wideAngularTwist_leftInverse _).injective hxy)

theorem cdxUltra25_widePinchedA_bijective_fderiv {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    Function.Bijective (fderiv ℝ (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) z) := by
  unfold cdxUltra25_widePinchedA
  have hdy := ((cdxUltra25_wideAngularTwist_smooth (Real.pi/2+1/8)).contDiffAt
    (isOpen_torusThickOpenDom.mem_nhds (cdxUltra25_widePinchedA_mem hp sgn hz))).differentiableAt (by simp)
  have hdz := ((contDiffOn_s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn).contDiffAt
    (isOpen_swarmParTorusOpenDom.mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_comp z hdy hdz]
  exact (cdxUltra25_wideAngularTwist_bijective_fderiv _ (cdxUltra25_widePinchedA_mem hp sgn hz)).comp
    (s2bShellPinched_bijective_fderiv false hp sgn hz)

theorem cdxUltra25_widePinchedA_agrees_near_axis (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {z : Euc4}
    (hz : |torusThickInvV (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z) 1| ≤ 15/32) :
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn z =
      s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z :=
  cdxUltra25_wideAngularTwist_eq_near_axis _ hz

/-- Every point of the new thick shell has an actual bumped-coordinate
representation. The extra small angular margin is strict enough to cover
the entire source open chart, not merely its core. -/
theorem cdxUltra25_widePinchedA_repr {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (ha : |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    ∃ (δ : ℝ) (Φ : BoundaryS1) (v : Euc 2),
      |δ| ≤ 1/16 ∧ 1 < ‖v‖ ∧ ‖v‖ < 1+2*ε_s ∧
      cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn z =
        cdxUltra25_wideBumpedShellCoord δ Φ.1 v := by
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
  change cdxUltra25_wideAngularTwist (Real.pi/2+1/8) y = _
  rw [hy_eq, cdxUltra25_wideAngularTwist_on_thick _ (by rw [norm_rotAngle2D,norm_torusAntiE0]) hφ hv0_lt hv1_lt]
  unfold cdxUltra25_wideBumpedShellCoord cdxUltra25_wideBumpedAngle
  rw [hanti, cdxUltra25_wideTwist_rot_add, cdxUltra25_wideTwist_rot_add]
  congr 1
  congr 1
  ring

/-- Distinct radial levels of the new thickened Case-A shells remain
disjoint because the common twist is injective. -/
theorem cdxUltra25_widePinchedA_disj_of_eps_sep
    {τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁ τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂ : ℝ}
    (hp₁ : S2BShellParams τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁) (hp₂ : S2BShellParams τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂)
    (sgn₁ sgn₂ : Bool) (hsep : εt0₁+εt0₂ < |εs₁-εs₂|) :
    Disjoint
      (cdxUltra25_widePinchedA τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁ sgn₁ '' swarmFullThickTorus4D)
      (cdxUltra25_widePinchedA τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂ sgn₂ '' swarmFullThickTorus4D) := by
  have h := s2bShellMid_disj_of_eps_sep false false hp₁ hp₂ sgn₁ sgn₂ hsep
  rw [← s2bShellPinched_image_fullThick, ← s2bShellPinched_image_fullThick] at h
  rw [Set.disjoint_left] at h ⊢
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
  have hxy := (cdxUltra25_wideAngularTwist_leftInverse (Real.pi/2+1/8)).injective heq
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
theorem cdxUltra25_exists_widePinchedA_lift
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun m l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart m).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j) :
    ∃ a : ℝ, 0 < a ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}
        (_hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool),
        |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a →
        let S := cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
        let G := (S1.t k).torusMap j ∘ S
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ G swarmParTorusOpenDom ∧
        (∀ z ∈ swarmParTorusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z)) ∧
        Set.InjOn G swarmParTorusOpenDom ∧
        Disjoint (G '' swarmParTorusOpenDom) (v6StepDKbB Qv) ∧
        Disjoint (G '' swarmParTorusOpenDom) ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
        HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (G '' swarmParTorusOpenDom) ∧
        HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) (G '' swarmParTorusOpenDom) := by
  obtain ⟨m, ε, hε, hclear⟩ :=
    cdxUltra25_wideBumpedShellCoord_clear_fullB Qv hLift hCorner_pw S1 hKind hExt k j hpar
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  let i : SwarmV5.SwarmStage1ParPunctureIdx S1 := ⟨k,j,hpar⟩
  obtain ⟨d, hd, hsub⟩ := v0_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open
    (V.hVinj_open i) (V.hMod_Vinj i)
  refine ⟨min (ε/2) d, lt_min (half_pos hε) hd, ?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp sgn hτ hsmall
  dsimp only
  let S := cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
  let G := (S1.t k).torusMap j ∘ S
  have heps : 2*ε_s < ε := by linarith only [hsmall.trans_le (min_le_left _ _)]
  have hdsmall : ε_s < d := hsmall.trans_le (min_le_right _ _)
  have hdata (z : Euc4) (hz : z ∈ swarmParTorusOpenDom) :
      S z ∈ V.V_inj i ∧ S z ∉ modelPuncturedTorus4D ∧
      G z ∉ v6StepDKbB Qv ∧ G z ∈ (Qv.Q.cornerChart m).chart.imgBall := by
    obtain ⟨δ, Φ, v, hδ, hv1, hv2, hEq⟩ := cdxUltra25_widePinchedA_repr hp sgn hτ hz
    have hv : ‖v‖ < min (5/4) (1+ε) :=
      lt_min (by linarith only [hv2,hp.hεs_le]) (by linarith only [hv2,heps])
    have hclear' := hclear δ Φ v hδ hv1 hv
    let Θ : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_wideBumpedAngle δ v) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
    have hEq' : S z = torusThickMap Θ.1 Φ.1 v := hEq
    have hQ := cdxUltra25_wideBumpedAngle_exterior hδ Φ.1 v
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
  have hS := cdxUltra25_widePinchedA_smooth hp sgn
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
    exact ((S1.t k).htor_bij j _ (hdom hz)).comp (cdxUltra25_widePinchedA_bijective_fderiv hp sgn hz)
  · intro z hz w hw heq
    exact cdxUltra25_widePinchedA_injOn hp sgn hz hw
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


/-- A uniform strict margin in the unmodified near-axis band. -/
theorem cdxUltra25_pinchedA_puncture_band_strict
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    {θ Φ w : Euc 2} (hθ : ‖θ‖ = 1) (hΦ : ‖Φ‖ = 1) (hw : ‖w‖ ≤ 1)
    (hΦnear : ‖Φ-torusBaseE0‖ ≤ 1/4) :
    |torusThickInvV (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
        (torusThickMap θ Φ w)) 1| < 15/32 := by
  have hw0 : |w 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw).trans_lt (by norm_num)
  have hw1 : |w 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw).trans_lt (by norm_num)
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
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw
    cases sgn <;> simpa [w',tgReflY2D] using h.trans_lt (by norm_num : (1:ℝ)<5/4)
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
  have hΦ1 : |Φ 1| ≤ 1/4 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (Φ-torusBaseE0) 1).trans hΦnear
    simpa [torusBaseE0] using h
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
  rw [hpin,cdxUltra25_wideTwist_rot_add]
  change |R * (rotAngle2D a Φ) 1| < _
  rw [abs_mul,abs_of_pos (by linarith [hR.1])]
  have hprod := mul_le_mul_of_nonneg_left hrot (show 0 ≤ R by linarith [hR.1])
  linarith [hR.2.2]

/-- The widened twist fixes all source points with their second angular
coordinate within chord distance 1/4 of e₀. -/
theorem cdxUltra25_widePinchedA_fixes_puncture_band
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    {θ Φ w : Euc 2} (hθ : ‖θ‖ = 1) (hΦ : ‖Φ‖ = 1) (hw : ‖w‖ ≤ 1)
    (hΦnear : ‖Φ-torusBaseE0‖ ≤ 1/4) :
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ Φ w) =
      s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ Φ w) :=
  cdxUltra25_widePinchedA_agrees_near_axis _ _ _ _ _ _ _
    (cdxUltra25_pinchedA_puncture_band_strict hp sgn hθ hΦ hw hΦnear).le

/-- On the complete product puncture seam, not just a central slice,
the widened shell agrees pointwise with the original pinched shell. -/
theorem cdxUltra25_widePinchedA_fixes_full_puncture_seam
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (q : torusPuncturedBdry) (w : ClosedD2) :
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
        (torusThickMap q.1.1.1 q.1.2.1 w.1) =
      s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
        (torusThickMap q.1.1.1 q.1.2.1 w.1) := by
  apply cdxUltra25_widePinchedA_fixes_puncture_band hp sgn
    (norm_eq_one_of_boundaryS1 q.1.1) (norm_eq_one_of_boundaryS1 q.1.2)
    (mem_closedBall_zero_iff.mp w.2)
  have h := q.2
  change ‖(q.1.1 : Euc 2)-torusBaseE0‖^2 + ‖(q.1.2 : Euc 2)-torusBaseE0‖^2 = (1/16:ℝ) at h
  nlinarith only [h,sq_nonneg ‖(q.1.1 : Euc 2)-torusBaseE0‖,
    norm_nonneg ((q.1.2 : Euc 2)-torusBaseE0)]

/-- There is an open neighborhood of the entire thick puncture seam
on which the new chart and the original chart are identical as maps.
This is a relative local equality on ambient source points, stronger
than equality just on the seam carrier. -/
theorem cdxUltra25_widePinchedA_agrees_on_seam_nhd
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool) :
    ∃ U : Set Euc4, IsOpen U ∧ U ⊆ swarmParTorusOpenDom ∧
      (∀ (q : torusPuncturedBdry) (w : ClosedD2),
        torusThickMap q.1.1.1 q.1.2.1 w.1 ∈ U) ∧
      Set.EqOn (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn)
        (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn) U := by
  let S := s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
  let f : Euc4 → ℝ := fun z => |torusThickInvV (S z) 1|
  let U := swarmParTorusOpenDom ∩ f ⁻¹' Set.Iio (15/32 : ℝ)
  have hV : ContinuousOn torusThickInvV torusThickOpenDom :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hcont : ContinuousOn f swarmParTorusOpenDom :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      (hV.comp (contDiffOn_s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn).continuousOn
        (cdxUltra25_widePinchedA_mem hp sgn))).abs)
  have hU : IsOpen U := hcont.isOpen_inter_preimage isOpen_swarmParTorusOpenDom isOpen_Iio
  refine ⟨U,hU,inter_subset_left,?_,?_⟩
  · intro q w
    have hθ := norm_eq_one_of_boundaryS1 q.1.1
    have hΦ := norm_eq_one_of_boundaryS1 q.1.2
    have hw := mem_closedBall_zero_iff.mp w.2
    have h := q.2
    change ‖(q.1.1 : Euc 2)-torusBaseE0‖^2 + ‖(q.1.2 : Euc 2)-torusBaseE0‖^2 = (1/16:ℝ) at h
    have hnear : ‖(q.1.2 : Euc 2)-torusBaseE0‖ ≤ 1/4 := by
      nlinarith only [h,sq_nonneg ‖(q.1.1 : Euc 2)-torusBaseE0‖,
        norm_nonneg ((q.1.2 : Euc 2)-torusBaseE0)]
    exact ⟨torusThickMap_mem_swarmParTorusOpenDom hθ hΦ hw,
      cdxUltra25_pinchedA_puncture_band_strict hp sgn hθ hΦ hw hnear⟩
  · intro z hz
    exact cdxUltra25_widePinchedA_agrees_near_axis _ _ _ _ _ _ _
      (show |torusThickInvV (S z) 1| ≤ 15/32 from hz.2.le)

#print axioms cdxUltra25_wideAngleBump_smooth
#print axioms cdxUltra25_wideAngleBump_zero
#print axioms cdxUltra25_wideAngleBump_one
#print axioms cdxUltra25_wideBumpedShellCoord_agrees_near_axis
#print axioms cdxUltra25_wideBumpedAngle_smooth
#print axioms cdxUltra25_wideBumpedAngle_exterior
#print axioms cdxUltra25_wideBumpedShellCoord_clear_fullB
#print axioms cdxUltra25_wideAngularTwist_radial
#print axioms cdxUltra25_wideAngularTwist_leftInverse
#print axioms cdxUltra25_wideAngularTwist_mapsTo
#print axioms cdxUltra25_wideAngularTwist_smooth
#print axioms cdxUltra25_wideAngularTwist_bijective_fderiv
#print axioms cdxUltra25_wideAngularTwist_eq_near_axis
#print axioms cdxUltra25_wideAngularTwist_on_thick
#print axioms cdxUltra25_widePinchedA_smooth
#print axioms cdxUltra25_widePinchedA_injOn
#print axioms cdxUltra25_widePinchedA_bijective_fderiv
#print axioms cdxUltra25_widePinchedA_agrees_near_axis
#print axioms cdxUltra25_widePinchedA_repr
#print axioms cdxUltra25_widePinchedA_disj_of_eps_sep
#print axioms cdxUltra25_exists_widePinchedA_lift
#print axioms cdxUltra25_pinchedA_puncture_band_strict
#print axioms cdxUltra25_widePinchedA_fixes_puncture_band
#print axioms cdxUltra25_widePinchedA_fixes_full_puncture_seam
#print axioms cdxUltra25_widePinchedA_agrees_on_seam_nhd

end Poincare4DModern.Core
