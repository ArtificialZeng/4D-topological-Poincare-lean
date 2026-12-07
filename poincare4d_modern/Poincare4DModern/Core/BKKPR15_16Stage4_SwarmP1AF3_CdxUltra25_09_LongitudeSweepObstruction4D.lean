import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_04_AngularWindowObstruction4D
import Poincare4DModern.DiffTop.InvarianceOfDomain4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_03_CaseBPuncturedHit4D

/-!
A sweep obstruction with two independent shell parameters. Unlike the
one-dimensional angular-window theorem, the longitude angle need not stay
in any small window on the patch interior. The four face conditions
guarantee simultaneous arrival at the antipodal longitude and the B wall.

This is a relative coordinate-patch obstruction: it does not assert that
every embedded punctured torus has such a patch, or that every admissible
Stage-2 handoff stays in the extension chart.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A square small enough to embed in the closed unit Euclidean ball. -/
def cdxUltra25SweepBox : Set (Euc 2) :=
  {x | -(1/2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1/2 ∧ -(1/2 : ℝ) ≤ x 1 ∧ x 1 ≤ 1/2}

private def sweepClamp (x : ℝ) : ℝ := max (-(1/2 : ℝ)) (min (1/2) x)

private lemma sweepClamp_lo (x : ℝ) : -(1/2 : ℝ) ≤ sweepClamp x := le_max_left _ _

private lemma sweepClamp_hi (x : ℝ) : sweepClamp x ≤ 1/2 := by
  unfold sweepClamp
  exact max_le (by norm_num) (min_le_left _ _)

private lemma sweepClamp_eq {x : ℝ} (h₁ : -(1/2 : ℝ) ≤ x) (h₂ : x ≤ 1/2) :
    sweepClamp x = x := by
  unfold sweepClamp
  rw [min_eq_right h₂, max_eq_right h₁]

private lemma sweepClamp_cont : Continuous sweepClamp :=
  continuous_const.max (continuous_const.min continuous_id)

private def sweepProj (x : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![sweepClamp (x 0), sweepClamp (x 1)]

private lemma sweepProj_mem (x : Euc 2) : sweepProj x ∈ cdxUltra25SweepBox :=
  ⟨sweepClamp_lo _, sweepClamp_hi _, sweepClamp_lo _, sweepClamp_hi _⟩

private lemma sweepProj_eq {x : Euc 2} (hx : x ∈ cdxUltra25SweepBox) : sweepProj x = x := by
  ext i; fin_cases i
  · exact sweepClamp_eq hx.1 hx.2.1
  · exact sweepClamp_eq hx.2.2.1 hx.2.2.2

private lemma sweepProj_cont : Continuous sweepProj := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact sweepClamp_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  · exact sweepClamp_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

private lemma sweepBox_subset_ball : cdxUltra25SweepBox ⊆ closedBall (0 : Euc 2) 1 := by
  intro x hx
  have h0 : |x 0| ≤ 1/2 := abs_le.mpr ⟨hx.1,hx.2.1⟩
  have h1 : |x 1| ≤ 1/2 := abs_le.mpr ⟨hx.2.2.1,hx.2.2.2⟩
  have hs0 : (x 0)^2 ≤ (1/2:ℝ)^2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
  have hs1 : (x 1)^2 ≤ (1/2:ℝ)^2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
  rw [mem_closedBall_zero_iff]
  have hn : ‖x‖^2 = (x 0)^2+(x 1)^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg x]

private lemma sweepClamp_fixed_zero {x a : ℝ}
    (hx : sweepClamp (x-a) = x)
    (hlo : x = -(1/2 : ℝ) → a ≤ 0)
    (hhi : x = 1/2 → 0 ≤ a) : a = 0 := by
  have hx0 := sweepClamp_lo (x-a)
  have hx1 := sweepClamp_hi (x-a)
  rw [hx] at hx0 hx1
  by_cases hlow : x = -(1/2 : ℝ)
  · have ha := hlo hlow
    by_contra! hn
    have hapos : a < 0 := lt_of_le_of_ne ha hn
    have h1 : -(1/2 : ℝ) < min (1/2) (x-a) := lt_min (by norm_num) (by linarith)
    have h2 : -(1/2 : ℝ) < sweepClamp (x-a) := h1.trans_le (le_max_right _ _)
    linarith
  · by_cases hhigh : x = 1/2
    · have ha := hhi hhigh
      by_contra! hn
      have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hn)
      have h1 : min (1/2) (x-a) < (1/2 : ℝ) :=
        (min_le_right _ _).trans_lt (by linarith)
      have h2 : sweepClamp (x-a) < 1/2 := max_lt_iff.mpr ⟨by norm_num,h1⟩
      linarith
    · have hxlo : -(1/2 : ℝ) < x := lt_of_le_of_ne hx0 (Ne.symm hlow)
      have hxhi : x < 1/2 := lt_of_le_of_ne hx1 hhigh
      have hrawlo : -(1/2 : ℝ) < x-a := by
        by_contra! h
        unfold sweepClamp at hx
        rw [min_eq_right (by linarith), max_eq_left h] at hx
        linarith
      have hrawhi : x-a < 1/2 := by
        by_contra! h
        unfold sweepClamp at hx
        rw [min_eq_left h, max_eq_right (by norm_num)] at hx
        linarith
      rw [sweepClamp_eq hrawlo.le hrawhi.le] at hx
      linarith

/-- Two-dimensional Poincare--Miranda, obtained from the repository's
homological Brouwer theorem rather than from an unproved crossing principle. -/
theorem cdxUltra25_sweep_box_simultaneous_zero
    (a b : Euc 2 → ℝ)
    (ha : ContinuousOn a cdxUltra25SweepBox) (hb : ContinuousOn b cdxUltra25SweepBox)
    (ha_left : ∀ x ∈ cdxUltra25SweepBox, x 0 = -(1/2 : ℝ) → a x ≤ 0)
    (ha_right : ∀ x ∈ cdxUltra25SweepBox, x 0 = 1/2 → 0 ≤ a x)
    (hb_low : ∀ x ∈ cdxUltra25SweepBox, x 1 = -(1/2 : ℝ) → b x ≤ 0)
    (hb_high : ∀ x ∈ cdxUltra25SweepBox, x 1 = 1/2 → 0 ≤ b x) :
    ∃ x ∈ cdxUltra25SweepBox, a x = 0 ∧ b x = 0 := by
  let D : Set (Euc 2) := closedBall 0 1
  let F : Euc 2 → Euc 2 := fun x =>
    sweepProj (sweepProj x - WithLp.toLp 2 ![a (sweepProj x), b (sweepProj x)])
  have hF_box : ∀ x, F x ∈ cdxUltra25SweepBox := fun _ => sweepProj_mem _
  have hF_maps : MapsTo F D D := fun x _ => sweepBox_subset_ball (hF_box x)
  have hac : ContinuousOn (fun x => a (sweepProj x)) D :=
    ha.comp sweepProj_cont.continuousOn (fun _ _ => sweepProj_mem _)
  have hbc : ContinuousOn (fun x => b (sweepProj x)) D :=
    hb.comp sweepProj_cont.continuousOn (fun _ _ => sweepProj_mem _)
  have hvec : ContinuousOn (fun x : Euc 2 =>
      (WithLp.toLp 2 ![a (sweepProj x), b (sweepProj x)] : Euc 2)) D := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact hac
    · exact hbc
  have hFc : ContinuousOn F D :=
    sweepProj_cont.comp_continuousOn (sweepProj_cont.continuousOn.sub hvec)
  obtain ⟨x,hx⟩ := brouwer_fixed_point_closedBall
    (hF_maps.restrict F D D) (ContinuousOn.mapsToRestrict hFc hF_maps)
  have hxval : F x.1 = x.1 := congrArg Subtype.val hx
  have hxbox : x.1 ∈ cdxUltra25SweepBox := hxval ▸ hF_box x.1
  have hP := sweepProj_eq hxbox
  have heq : sweepProj (x.1 - WithLp.toLp 2 ![a x.1, b x.1]) = x.1 := by
    simpa only [F, hP] using hxval
  have h0 : sweepClamp (x.1 0-a x.1) = x.1 0 := congrArg (fun y : Euc 2 => y 0) heq
  have h1 : sweepClamp (x.1 1-b x.1) = x.1 1 := congrArg (fun y : Euc 2 => y 1) heq
  exact ⟨x.1,hxbox,
    sweepClamp_fixed_zero h0 (ha_left _ hxbox) (ha_right _ hxbox),
    sweepClamp_fixed_zero h1 (hb_low _ hxbox) (hb_high _ hxbox)⟩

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
theorem cdxUltra25_bounded_lift_sweep_simultaneous_wall
    (a b R : Euc 2 → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hR : Continuous R)
    (hR_gt : ∀ x, 1 < R x)
    (E : ℝ) (_hE : 0 ≤ E)
    (ha_err : ∀ x, |a x - x 0| ≤ E)
    (hb_err : ∀ x, |b x - x 1| ≤ E) :
    ∃ x, a x = 0 ∧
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
  refine ⟨T x,hAx,?_⟩
  unfold V C at hroot
  rw [sweepAngleClip_interior hlo hhi] at hroot
  exact hroot

private lemma sweep_abs_rot_one_le (a : ℝ) {u : Euc 2} (hu : ‖u‖ = 1) :
    |rotAngle2D a u 1| ≤ |a| + |u 1| := by
  have h0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_eq hu
  change |Real.sin a * u 0 + Real.cos a * u 1| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (Real.abs_sin_le_abs) h0 (abs_nonneg _) (abs_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one a) (abs_nonneg (u 1))
  linarith

/-- The deleted Case-B model puncture has a quantitative safe normal
component. Any change of its filled-in normal second coordinate by
at most 1/32 still leaves it below the half-unit strip-root threshold. -/
theorem cdxUltra25_caseB_puncture_normal_margin
    {φin : Euc 2} (hφ : ‖φin‖ = 1) (hNear : ‖φin-torusBaseE0‖ ≤ 1/4)
    {s ε : ℝ} (hs : |s| ≤ 1/16) (he0 : 0 ≤ ε) (he : ε ≤ 1/64)
    (v : Euc 2)
    (hPert : |v 1 - (-(1+ε) • rotAngle2D s (s2bPinch2D φin) : Euc 2) 1| ≤ 1/32) :
    |v 1| ≤ 1/2 := by
  have h1 : |φin 1| ≤ 1/4 := by
    calc
      |φin 1| = ‖(φin-torusBaseE0) 1‖ := by simp [torusBaseE0, Real.norm_eq_abs]
      _ ≤ ‖φin-torusBaseE0‖ := PiLp.norm_apply_le _ _
      _ ≤ 1/4 := hNear
  have hp1 : |s2bPinch2D φin 1| ≤ 3/8 := by
    rw [s2bPinch2D,hφ,div_one]
    have h := sweep_abs_rot_one_le ((1/2:ℝ)*φin 1) hφ
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h
    linarith
  have hpin_norm : ‖s2bPinch2D φin‖ = 1 := (norm_s2bPinch2D _).trans hφ
  have hn : |rotAngle2D s (s2bPinch2D φin) 1| ≤ 7/16 :=
    (sweep_abs_rot_one_le s hpin_norm).trans (by linarith)
  let w : Euc 2 := -(1+ε) • rotAngle2D s (s2bPinch2D φin)
  have hw : |w 1| ≤ 455/1024 := by
    dsimp only [w]
    rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_neg,
      abs_of_pos (by linarith : 0 < 1+ε)]
    have hh := mul_le_mul (show 1+ε ≤ (65/64 : ℝ) by linarith)
      hn (abs_nonneg _) (by norm_num)
    norm_num at hh ⊢
    exact hh
  calc
    |v 1| = |v 1 - w 1 + w 1| := by ring_nf
    _ ≤ |v 1 - w 1| + |w 1| := abs_add_le _ _
    _ ≤ 1/2 := by linarith

section ActualChart

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- A real two-parameter longitude/normal sweep through the agreeing extension
collar necessarily hits full bB if its four faces have the prescribed signs.
Both torus angles and both normal components can vary arbitrarily on the
patch interior; in particular the first angle need not stay in the narrow
antipodal window. A single patch with these face conditions is enough. -/
theorem cdxUltra25_longitude_sweep_hits_full_bB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (a : Euc 2 → ℝ) (φ : Euc 2 → BoundaryS1) (v : Euc 2 → Euc 2)
    (ha : ContinuousOn a cdxUltra25SweepBox)
    (hv : ContinuousOn v cdxUltra25SweepBox)
    (ha_left : ∀ x ∈ cdxUltra25SweepBox, x 0 = -(1/2 : ℝ) → a x ≤ 0)
    (ha_right : ∀ x ∈ cdxUltra25SweepBox, x 0 = 1/2 → 0 ≤ a x)
    (hv_low : ∀ x ∈ cdxUltra25SweepBox, x 1 = -(1/2 : ℝ) →
      v x 0 * stripDeriv (v x 1) ≤ -1)
    (hv_high : ∀ x ∈ cdxUltra25SweepBox, x 1 = 1/2 →
      -1 ≤ v x 0 * stripDeriv (v x 1))
    (hvbd : ∀ x ∈ cdxUltra25SweepBox, ‖v x‖ ≤ 5/4)
    (hExt_margin : ∃ ε_ext : ℝ,
      (∀ x ∈ cdxUltra25SweepBox, ‖v x‖ < 1+ε_ext) ∧
      (∀ (θ φ : BoundaryS1) (w : Euc 2),
        (7/16 : ℝ)^2 < ‖(θ : Euc 2)-torusBaseE0‖^2 + ‖(φ : Euc 2)-torusBaseE0‖^2 →
        ‖w‖ < 1+ε_ext →
        torusThickMap θ.1 φ.1 w ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 w) =
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 w))) :
    ∃ x ∈ cdxUltra25SweepBox,
      (S1.t k).torusMap j (torusThickMap
        (rotAngle2D (a x) torusAntiE0) (φ x).1 (v x)) ∈
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  let b : Euc 2 → ℝ := fun x => v x 0 * stripDeriv (v x 1) + 1
  have hv0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hv
  have hv1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hv
  have hb : ContinuousOn b cdxUltra25SweepBox :=
    (hv0.mul (contDiff_stripDeriv.continuous.comp_continuousOn hv1)).add continuousOn_const
  obtain ⟨x,hx,hax,hbx⟩ := cdxUltra25_sweep_box_simultaneous_zero a b ha hb ha_left ha_right
    (fun y hy h => by dsimp [b]; linarith [hv_low y hy h])
    (fun y hy h => by dsimp [b]; linarith [hv_high y hy h])
  have hw : v x 0 * stripDeriv (v x 1) = -1 := by dsimp [b] at hbx; linarith
  obtain ⟨ε_ext, hvext, hEq⟩ := hExt_margin
  obtain ⟨t,ht,hmem⟩ := cdxUltra25_angular_window_crossing_hits_bB Qv hLift S1 hk hKind
    (fun _ => a x) (fun _ => φ x) (fun _ => v x) continuousOn_const
    (fun _ _ => by rw [hax, abs_zero]; norm_num)
    (fun _ _ => hvbd x hx)
    ⟨ε_ext, fun _ _ => hvext x hx, hEq⟩ hw.le hw.ge
  exact ⟨x,hx,hmem⟩

/-- A whole-plane lift of a deformed longitude/normal torus parameterization
has a full-bB collision even under arbitrarily large bounded angular change.
The retained region D is explicit: on the complement (filled-in puncture),
the normal second coordinate has magnitude at most 1/2, ruling out the
simultaneous wall root there. Thus this witness is genuinely in D, provided
the stated whole-plane extension and puncture-localization premises hold. -/
theorem cdxUltra25_bounded_lift_sweep_hits_full_bB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (a b R : Euc 2 → ℝ) (φ : Euc 2 → BoundaryS1)
    (ha : Continuous a) (hb : Continuous b) (hR : Continuous R)
    (hR_gt : ∀ x, 1 < R x)
    (hR_bd : ∀ x, R x ≤ 5/4)
    (E : ℝ) (hE : 0 ≤ E)
    (ha_err : ∀ x, |a x - x 0| ≤ E)
    (hb_err : ∀ x, |b x - x 1| ≤ E)
    (D : Set (Euc 2))
    (hRemoved : ∀ x ∉ D, |(R x • rotAngle2D (b x) torusBaseE0) 1| ≤ 1/2)
    (hExt_margin : ∃ ε_ext : ℝ,
      (∀ x, R x < 1+ε_ext) ∧
      (∀ (θ φ : BoundaryS1) (w : Euc 2),
        (7/16 : ℝ)^2 < ‖(θ : Euc 2)-torusBaseE0‖^2 + ‖(φ : Euc 2)-torusBaseE0‖^2 →
        ‖w‖ < 1+ε_ext →
        torusThickMap θ.1 φ.1 w ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 w) =
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 w))) :
    ∃ x ∈ D, a x = 0 ∧ (S1.t k).torusMap j (torusThickMap
        (rotAngle2D (a x) torusAntiE0) (φ x).1 (R x • rotAngle2D (b x) torusBaseE0)) ∈
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  obtain ⟨x,hax,hw⟩ := cdxUltra25_bounded_lift_sweep_simultaneous_wall a b R
    ha hb hR hR_gt E hE ha_err hb_err
  let v := R x • rotAngle2D (b x) torusBaseE0
  have hvn : ‖v‖ = R x := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hR_gt x]), norm_rotAngle2D,
      norm_torusBaseE0, mul_one]
  have hx : x ∈ D := by
    by_contra! hh
    have hvgt : 1 < ‖v‖ := hvn.symm ▸ hR_gt x
    exact (not_lt_of_ge (hRemoved x hh))
      (cdxUltra25_strip_root_abs_one_gt_half hvgt hw)
  obtain ⟨ε_ext, hvext, hEq⟩ := hExt_margin
  obtain ⟨t,ht,hmem⟩ := cdxUltra25_angular_window_crossing_hits_bB Qv hLift S1 hk hKind
    (fun _ => a x) (fun _ => φ x) (fun _ => v) continuousOn_const
    (fun _ _ => by rw [hax, abs_zero]; norm_num)
    (fun _ _ => by rw [hvn]; exact hR_bd x)
    ⟨ε_ext, fun _ _ => by rw [hvn]; exact hvext x, hEq⟩ hw.le hw.ge
  exact ⟨x,hx,hax,hmem⟩

/-- Exact V3 exclusion for a candidate handoff whose actual GA or GB open
body contains a sweep patch with the four sign conditions. The conclusion is
an empty witness type for this handoff under that explicit inclusion
premise, not for arbitrary candidate handoffs. -/
theorem cdxUltra25_no_v3_of_longitude_sweep
    {η_branch η_r1 η_body : ControlRadius}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (a : Euc 2 → ℝ) (φ : Euc 2 → BoundaryS1) (v : Euc 2 → Euc 2)
    (ha : ContinuousOn a cdxUltra25SweepBox)
    (hv : ContinuousOn v cdxUltra25SweepBox)
    (ha_left : ∀ x ∈ cdxUltra25SweepBox, x 0 = -(1/2 : ℝ) → a x ≤ 0)
    (ha_right : ∀ x ∈ cdxUltra25SweepBox, x 0 = 1/2 → 0 ≤ a x)
    (hv_low : ∀ x ∈ cdxUltra25SweepBox, x 1 = -(1/2 : ℝ) →
      v x 0 * stripDeriv (v x 1) ≤ -1)
    (hv_high : ∀ x ∈ cdxUltra25SweepBox, x 1 = 1/2 →
      -1 ≤ v x 0 * stripDeriv (v x 1))
    (hvbd : ∀ x ∈ cdxUltra25SweepBox, ‖v x‖ ≤ 5/4)
    (hExt_margin : ∃ ε_ext : ℝ,
      (∀ x ∈ cdxUltra25SweepBox, ‖v x‖ < 1+ε_ext) ∧
      (∀ (θ φ : BoundaryS1) (w : Euc 2),
        (7/16 : ℝ)^2 < ‖(θ : Euc 2)-torusBaseE0‖^2 + ‖(φ : Euc 2)-torusBaseE0‖^2 →
        ‖w‖ < 1+ε_ext →
        torusThickMap θ.1 φ.1 w ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 w) =
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 w)))
    (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (i : Fin (S1.T l).stage.toThickened.genus)
    (isB : Bool)
    (hSub : (fun x => (S1.t k).torusMap j (torusThickMap
          (rotAngle2D (a x) torusAntiE0) (φ x).1 (v x))) '' cdxUltra25SweepBox ⊆
      if isB then
        (S2.GB l i).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB i).map
      else
        (S2.GA l i).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA i).map) :
    IsEmpty (V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) := by
  obtain ⟨x,hx,hh⟩ := cdxUltra25_longitude_sweep_hits_full_bB Qv hLift S1 hk hKind
    a φ v ha hv ha_left ha_right hv_low hv_high hvbd hExt_margin
  let p := (S1.t k).torusMap j (torusThickMap
    (rotAngle2D (a x) torusAntiE0) (φ x).1 (v x))
  have hpm : p ∈ (fun x => (S1.t k).torusMap j (torusThickMap
      (rotAngle2D (a x) torusAntiE0) (φ x).1 (v x))) '' cdxUltra25SweepBox := ⟨x,hx,rfl⟩
  refine ⟨fun W => ?_⟩
  have hp := hSub hpm
  cases isB
  · exact Set.disjoint_left.mp (W.hGA_openBody_clear_bB l i m) (by simpa using hp) hh
  · exact Set.disjoint_left.mp (W.hGB_openBody_clear_bB l i m) (by simpa using hp) hh

end ActualChart

#print axioms cdxUltra25_sweep_box_simultaneous_zero
#print axioms cdxUltra25_longitude_sweep_hits_full_bB
#print axioms cdxUltra25_bounded_lift_sweep_simultaneous_wall
#print axioms cdxUltra25_bounded_lift_sweep_hits_full_bB
#print axioms cdxUltra25_caseB_puncture_normal_margin
#print axioms cdxUltra25_no_v3_of_longitude_sweep

end Poincare4DModern.Core
