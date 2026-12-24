import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_01_Unified3PassInterface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_02_CapSeamPushDown4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_CrossShell_ExteriorTube4D
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Sub1E Part 3D1: Stage-3 Clearing Core Primitives & Dual-Sphere Interface
(`OAI_SwarmP1BDirect_Step3_Sub1E_03D1_Stage3ClearCore4D`)

Exports the shared Stage-3 dual-sphere output packet and all 4 low-level geometric primitives needed by
`Sub1E_03D2_Stage3ClearHits4D` and `Step3_Sub1DClose_03_Stage2DualSphereFactory4D`:
1. **`P1BStep3Stage3DualSpheres`**: exact contract for `N` pairwise-disjoint balanced Stage-3 dual
   2-spheres `(Δ0 q, M0 q, V_seam q)` hitting an embedded Stage-3 planar flat patch `F_patch` at
   unique 4D-transverse points `x_end q`, with `M0 q` outer annulus `{2/3 ≤ ‖p.1‖}` avoiding all of
   `T6.Φ '' r₃.surface.image` and round planar guard balls `closedBall (z_patch (x_end q)) r_z`
   avoiding `K_self` and `z_patch x_safe`.
2. **`p1bStep3_sub1E_restore_collar_germ`**: restores exact `𝓝ˢ attachingCircle` `extMap` germ of
   `D_old` from `∃ R_col < 1, ∀ p, R_col ≤ ‖p.1‖ → D_new.framing p = D_old.framing p`, via an explicit
   globally bounded odd `C^∞` integral clamp `g(x) = ∫_0^x d(t) dt` (`|g(x)| ≤ 5/12`, `g(x) = x` on
   `|x| ≤ 1/4`, `deriv g > 0` everywhere), preserving exact `core`, `discCoreMap4D` on `OpenD2`,
   `range framing` monotonicity, and `openInt` monotonicity.
3. **`p1bStep3_sub1E_outletDisk_compressNormal_open_and_bdy`**: compresses a `SwarmLevel4OutletDisk`
   into open `V ⊇ range core` AND compresses its boundary `range b.map` into open `V_bdy ⊇ core '' ∂D²`,
   preserving `core`, `discCoreMap4D`, `collar`, `balanced`, `transverse`, `no_triple`, `dp_open`.
4. **`p1bStep3_sub1E_eliminate_crossing_coreLoc`**: strengthens
   `swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST` with exact Zone 2+3 core
   localization (`‖x.1 - y_D‖ < ρ₀ → D_out.disc.core x ∈ range D_contr.core ∪ V_seam ∪ ...`).
5. **`p1bStep3_sub1E_planarArc_avoiding_sites_and_balls`**: smooth globally injective regular arc in
   `ball (0 : ℂ) 1 ∩ C.remainingPlane (closedDisk (3/4)) \ ⋃ q, closedBall (z_c q) r_z` avoiding any
   finite set `Z`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Shared Stage-3 Dual-Sphere & Flat-Patch Output Packet -/

section DualSpherePacket

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Stage-3 Balanced Dual-Sphere & Embedded Flat-Patch Packet (`P1BStep3Stage3DualSpheres`)**:
Exact output contract shared between the Stage-2 Mode-I dual-sphere factory (`Sub1E_03C` /
`Sub1DClose_03`) and the Stage-3 hit-clearing engine (`Sub1E_03D2`). -/
structure P1BStep3Stage3DualSpheres
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (K_other K_self : Set M) (N : ℕ) where
  b_F : FramedDiskBoundary M OG.obstacleWExt
  F_patch : CInfFramedDisc b_F
  z_patch : ClosedD2 → ℂ
  b_m : Fin N → FramedDiskBoundary M OG.obstacleWExt
  Δ0 : ∀ q : Fin N, SmoothCap4D (b_m q)
  M0 : ∀ q : Fin N, SmoothCap4D (b_m q)
  V_seam : Fin N → Set M
  x_end : Fin N → Euc2
  r_hit : ℝ
  r_z : ℝ
  -- (1) `F_patch` regularity & Stage-3 plane embedding:
  F_inj : Function.Injective F_patch.framing
  F_bij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p))
  F_range_sub : range F_patch.framing ⊆ T6.Φ '' T6.W \ K_other
  z_cont : Continuous z_patch
  z_inj : Function.Injective z_patch
  z_open_img : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
  z_props : ∀ x : ClosedD2,
    z_patch x ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk (3 / 4)) ∧
    F_patch.core x =
      T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion (z_patch x)))
  -- (2) `N` pairwise-disjoint balanced dual spheres `(Δ0 q, M0 q, V_seam q)`:
  sp_sub : ∀ q, range (Δ0 q).disc.framing ∪ range (M0 q).disc.framing ∪ V_seam q ⊆
    T6.Φ '' T6.W \ (K_other ∪ K_self)
  V_seam_props : ∀ q, IsOpen (V_seam q) ∧ range (b_m q).map ⊆ V_seam q ∧ Disjoint (V_seam q) OG.obstacleWExt
  sp_pw : Pairwise (fun q₁ q₂ : Fin N =>
    Disjoint (range (Δ0 q₁).disc.framing ∪ range (M0 q₁).disc.framing ∪ V_seam q₁)
      (range (Δ0 q₂).disc.framing ∪ range (M0 q₂).disc.framing ∪ V_seam q₂))
  M0_inj : ∀ q, Function.Injective (M0 q).disc.framing
  Δ_open_disj_M : ∀ q, Disjoint ((Δ0 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    ((M0 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
  Δ_sign : ∀ q (x y : ClosedD2), x ≠ y → (Δ0 q).disc.core x = (Δ0 q).disc.core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (Δ0 q).disc) (discCoreMap4D (Δ0 q).disc) x.1 y.1 ≠ 0
  Δ_fin : ∀ q, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ0 q).disc.core p.1 = (Δ0 q).disc.core p.2}.Finite
  Δ_nt : ∀ q (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
    (Δ0 q).disc.core x = (Δ0 q).disc.core y → (Δ0 q).disc.core x ≠ (Δ0 q).disc.core z
  Δ_bal : ∀ q, discSelfInterSignSum P.orient (Δ0 q).disc = 0
  Δ_V_disj_r3 : ∀ q, Disjoint (range (Δ0 q).disc.framing ∪ V_seam q) (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  M_col_disj_r3 : ∀ q, Disjoint ((M0 q).disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
    (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  -- (3) Hit localization, round `z`-balls avoiding `K_self`, & 4D transversality:
  hr_hit : 0 < r_hit
  hr_z : 0 < r_z
  x_end_inj : Function.Injective x_end
  x_end_open : ∀ q, x_end q ∈ OpenD2 ∧ closedBall (x_end q) r_hit ⊆ OpenD2
  x_end_pw : Pairwise (fun q₁ q₂ : Fin N => Disjoint (closedBall (x_end q₁) r_hit) (closedBall (x_end q₂) r_hit))
  M_hit_eq : ∀ q, discCoreMap4D (M0 q).disc 0 = discCoreMap4D F_patch (x_end q)
  M_hit_transv : ∀ q, manifoldTransverseSign4D P.orient (discCoreMap4D F_patch) (discCoreMap4D (M0 q).disc) (x_end q) 0 ≠ 0
  M_hit_uniq : ∀ q (w u : ClosedD2), (M0 q).disc.core w = F_patch.core u → (w : Euc2) = 0 ∧ u.1 = x_end q
  M_r3_loc : ∀ q (p : StandardHandle), (M0 q).disc.framing p ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image →
    (M0 q).disc.framing p ∈ F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ ball (x_end q) r_hit}
  z_ball_sub : ∀ q, closedBall (z_patch ⟨x_end q, ball_subset_closedBall (x_end_open q).1⟩) r_z ⊆
    ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk (3 / 4))
  z_ball_pw : Pairwise (fun q₁ q₂ : Fin N =>
    Disjoint (closedBall (z_patch ⟨x_end q₁, ball_subset_closedBall (x_end_open q₁).1⟩) r_z)
      (closedBall (z_patch ⟨x_end q₂, ball_subset_closedBall (x_end_open q₂).1⟩) r_z))
  z_ball_disj_Kself : ∀ q, Disjoint
    (T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' ((dec.r₃ i₁ i₂).surface.sites.planeInclusion ''
      closedBall (z_patch ⟨x_end q, ball_subset_closedBall (x_end_open q).1⟩) r_z))) K_self
  z_ball_cover : ∀ q, z_patch '' {u : ClosedD2 | (u : Euc2) ∈ ball (x_end q) r_hit} ⊆
    ball (z_patch ⟨x_end q, ball_subset_closedBall (x_end_open q).1⟩) r_z
  x_safe : Euc2
  hx_safe_open : x_safe ∈ OpenD2
  hx_safe_out : ∀ q, z_patch ⟨x_safe, ball_subset_closedBall hx_safe_open⟩ ∉
    closedBall (z_patch ⟨x_end q, ball_subset_closedBall (x_end_open q).1⟩) r_z

end DualSpherePacket

/-! ## Section 2 — Globally Bounded Normal Clamp (`restore_collar_germ` & `compressNormal_open_and_bdy`) -/

section CollarGermAndCompression

private def sub1E_proj4 (i : Fin 4) : Euc4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap

private def sub1E_proj2 (i : Fin 2) : Euc2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

/-- Smooth positive derivative profile: `1` on `|t| ≤ 1/4`, `1 / (1 + 64 * t^2)` on `|t| ≥ 3/8`,
strictly positive and `≤ 1` everywhere. -/
private def sub1E_clampDeriv (t : ℝ) : ℝ :=
  let s := Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2))
  (1 - s) + s / (1 + 64 * t ^ 2)

private lemma sub1E_clampDeriv_contDiff : ContDiff ℝ ∞ sub1E_clampDeriv := by
  unfold sub1E_clampDeriv
  have hs : ContDiff ℝ ∞ (fun t : ℝ =>
      Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2))) :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  have hden : ContDiff ℝ ∞ (fun t : ℝ => (1 : ℝ) + 64 * t ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  exact (contDiff_const.sub hs).add (hs.div hden fun t => by positivity)

private lemma sub1E_clampDeriv_even (t : ℝ) : sub1E_clampDeriv (-t) = sub1E_clampDeriv t := by
  simp [sub1E_clampDeriv]

private lemma sub1E_clampDeriv_pos_le_one (t : ℝ) :
    0 < sub1E_clampDeriv t ∧ sub1E_clampDeriv t ≤ 1 := by
  unfold sub1E_clampDeriv
  set s := Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2))
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  have hd_pos : 0 < (1 : ℝ) + 64 * t ^ 2 := by positivity
  have hd_ge1 : (1 : ℝ) ≤ 1 + 64 * t ^ 2 := by nlinarith [sq_nonneg t]
  have hinv_le : 1 / (1 + 64 * t ^ 2) ≤ 1 := (div_le_one hd_pos).mpr hd_ge1
  have hinv_pos : 0 < 1 / (1 + 64 * t ^ 2) := by positivity
  constructor
  · by_cases hs' : s = 0
    · rw [hs']; norm_num
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs')
      have h1 : 0 ≤ 1 - s := sub_nonneg.mpr hs1
      have h2 : 0 < s / (1 + 64 * t ^ 2) := div_pos hs_pos hd_pos
      linarith
  · have hdiv : s / (1 + 64 * t ^ 2) ≤ s := by
      rw [div_eq_mul_one_div]; exact mul_le_of_le_one_right hs0 hinv_le
    linarith

private lemma sub1E_clampDeriv_eq_one {t : ℝ} (ht : |t| ≤ 1 / 4) :
    sub1E_clampDeriv t = 1 := by
  unfold sub1E_clampDeriv
  have hden : (0 : ℝ) < (3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 := by norm_num
  have hnum : t ^ 2 - (1 / 4 : ℝ) ^ 2 ≤ 0 := by
    rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hs : Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le)
  dsimp only; rw [hs]; ring

private lemma sub1E_clampDeriv_eq_tail {t : ℝ} (ht : 3 / 8 ≤ |t|) :
    sub1E_clampDeriv t = 1 / (1 + 64 * t ^ 2) := by
  unfold sub1E_clampDeriv
  have hden : (0 : ℝ) < (3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 := by norm_num
  have hge : 1 ≤ (t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2) := by
    rw [one_le_div hden, ← sq_abs t]; nlinarith [abs_nonneg t]
  have hs : Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2)) = 1 :=
    Real.smoothTransition.one_of_one_le hge
  dsimp only; rw [hs]; ring

private def sub1E_clamp1D (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, sub1E_clampDeriv t

private lemma sub1E_clamp1D_hasDerivAt (x : ℝ) :
    HasDerivAt sub1E_clamp1D (sub1E_clampDeriv x) x := by
  have hc : Continuous sub1E_clampDeriv := sub1E_clampDeriv_contDiff.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma sub1E_clamp1D_contDiff : ContDiff ℝ ∞ sub1E_clamp1D := by
  rw [contDiff_infty]; intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (sub1E_clamp1D_hasDerivAt x).continuousAt)
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => (sub1E_clamp1D_hasDerivAt x).differentiableAt, ?_⟩
    have hdeq : deriv sub1E_clamp1D = sub1E_clampDeriv :=
      funext fun x => (sub1E_clamp1D_hasDerivAt x).deriv
    rw [hdeq]
    exact ⟨fun h => absurd h (by simp), contDiff_infty.mp sub1E_clampDeriv_contDiff k⟩

private lemma sub1E_clamp1D_strictMono : StrictMono sub1E_clamp1D :=
  strictMono_of_deriv_pos fun x => by
    rw [(sub1E_clamp1D_hasDerivAt x).deriv]; exact (sub1E_clampDeriv_pos_le_one x).1

private lemma sub1E_clamp1D_neg (x : ℝ) : sub1E_clamp1D (-x) = -sub1E_clamp1D x := by
  unfold sub1E_clamp1D
  have h := intervalIntegral.integral_comp_neg sub1E_clampDeriv (a := (0 : ℝ)) (b := x)
  simp only [neg_zero, sub1E_clampDeriv_even] at h
  rw [intervalIntegral.integral_symm 0 (-x)] at h
  linarith

private lemma sub1E_clamp1D_eq_self {x : ℝ} (hx : |x| ≤ 1 / 4) : sub1E_clamp1D x = x := by
  unfold sub1E_clamp1D
  have hcon : EqOn sub1E_clampDeriv (fun _ => (1 : ℝ)) (uIcc (0 : ℝ) x) := by
    intro t ht
    refine sub1E_clampDeriv_eq_one ?_
    rcases le_total 0 x with h0 | h0
    · rw [uIcc_of_le h0] at ht
      rw [abs_of_nonneg ht.1]; exact ht.2.trans ((le_abs_self x).trans hx)
    · rw [uIcc_of_ge h0] at ht
      rw [abs_of_nonpos ht.2]
      have hx' : -x ≤ 1 / 4 := (neg_le_abs x).trans hx
      linarith [ht.1]
  rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

private lemma sub1E_clamp1D_abs_le (x : ℝ) : |sub1E_clamp1D x| ≤ 5 / 12 := by
  have hc : Continuous sub1E_clampDeriv := sub1E_clampDeriv_contDiff.continuous
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 0 ≤ sub1E_clamp1D y ∧ sub1E_clamp1D y ≤ 5 / 12 := by
    intro y hy0
    have hge0 : 0 ≤ sub1E_clamp1D y := by
      simpa [sub1E_clamp1D] using sub1E_clamp1D_strictMono.monotone hy0
    refine ⟨hge0, ?_⟩
    by_cases hy38 : y ≤ 3 / 8
    · have hle : sub1E_clamp1D y ≤ ∫ _ in (0 : ℝ)..y, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hy0 (hc.intervalIntegrable 0 y)
          intervalIntegrable_const (fun t _ => (sub1E_clampDeriv_pos_le_one t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hle
      linarith
    · push Not at hy38
      have hsplit : sub1E_clamp1D y =
          (∫ t in (0 : ℝ)..(3 / 8 : ℝ), sub1E_clampDeriv t) +
          (∫ t in (3 / 8 : ℝ)..y, sub1E_clampDeriv t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 (3 / 8)) (hc.intervalIntegrable (3 / 8) y)).symm
      have h1 : (∫ t in (0 : ℝ)..(3 / 8 : ℝ), sub1E_clampDeriv t) ≤ ∫ _ in (0 : ℝ)..(3 / 8 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable 0 (3 / 8))
          intervalIntegrable_const (fun t _ => (sub1E_clampDeriv_pos_le_one t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
      have htail_cont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (64 * t ^ 2)) (uIcc (3 / 8 : ℝ) y) := by
        refine continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) fun t ht => ?_
        rw [uIcc_of_le hy38.le] at ht
        have : (0 : ℝ) < t := by linarith [ht.1]
        positivity
      have htail_int : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (64 * t ^ 2)) volume (3 / 8 : ℝ) y :=
        htail_cont.intervalIntegrable
      have h2 : (∫ t in (3 / 8 : ℝ)..y, sub1E_clampDeriv t) ≤
          ∫ t in (3 / 8 : ℝ)..y, (1 : ℝ) / (64 * t ^ 2) := by
        refine intervalIntegral.integral_mono_on hy38.le (hc.intervalIntegrable (3 / 8) y) htail_int ?_
        intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        rw [sub1E_clampDeriv_eq_tail (by rw [abs_of_pos ht0]; exact ht.1)]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hftc : (∫ t in (3 / 8 : ℝ)..y, (1 : ℝ) / (64 * t ^ 2)) =
          (-(1 / (64 * y))) - (-(1 / (64 * (3 / 8 : ℝ)))) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -(1 / (64 * t))) (fun t ht => ?_) htail_int
        rw [uIcc_of_le hy38.le] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
        have hsc : HasDerivAt (fun s : ℝ => -(1 / 64 : ℝ) * s⁻¹) (-(1 / 64 : ℝ) * -(t ^ 2)⁻¹) t :=
          hinv.const_mul (-(1 / 64 : ℝ))
        convert hsc using 1
        · funext s; ring
        · field_simp [ht0]
      have hy_pos : 0 < y := by linarith
      have h3 : (-(1 / (64 * y))) - (-(1 / (64 * (3 / 8 : ℝ)))) ≤ 1 / 24 := by
        have hpos : (0 : ℝ) < 1 / (64 * y) := by positivity
        norm_num at *
        linarith
      linarith
  rcases le_total 0 x with h0 | h0
  · have hb := hnonneg x h0
    rw [abs_of_nonneg hb.1]; exact hb.2
  · have hb := hnonneg (-x) (by linarith)
    rw [← neg_neg x, sub1E_clamp1D_neg, abs_neg, abs_of_nonneg hb.1]; exact hb.2

private def sub1E_clamp2D (v : Euc2) : Euc2 :=
  WithLp.toLp 2 ![sub1E_clamp1D (v 0), sub1E_clamp1D (v 1)]

private lemma sub1E_clamp2D_norm_lt_one (v : Euc2) : ‖sub1E_clamp2D v‖ < 1 := by
  have hsq : ‖sub1E_clamp2D v‖ ^ 2 ≤ 2 * (5 / 12 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [sub1E_clamp2D, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 := sub1E_clamp1D_abs_le (v 0)
    have h1 := sub1E_clamp1D_abs_le (v 1)
    nlinarith [abs_nonneg (sub1E_clamp1D (v 0)), abs_nonneg (sub1E_clamp1D (v 1))]
  nlinarith [norm_nonneg (sub1E_clamp2D v)]

private lemma sub1E_clamp2D_zero : sub1E_clamp2D 0 = 0 := by
  ext i; fin_cases i <;>
    simp [sub1E_clamp2D, sub1E_clamp1D_eq_self (show |(0 : ℝ)| ≤ 1 / 4 by norm_num)]

private lemma sub1E_clamp2D_eq_self {v : Euc2} (hv : ‖v‖ ≤ 1 / 4) : sub1E_clamp2D v = v := by
  ext i
  fin_cases i
  · have hi : |v 0| ≤ 1 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv
    simpa [sub1E_clamp2D] using sub1E_clamp1D_eq_self hi
  · have hi : |v 1| ≤ 1 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv
    simpa [sub1E_clamp2D] using sub1E_clamp1D_eq_self hi

private lemma sub1E_clamp2D_inj : Injective sub1E_clamp2D := by
  intro v₁ v₂ h
  ext i; fin_cases i
  · exact sub1E_clamp1D_strictMono.injective (by simpa [sub1E_clamp2D] using congrArg (fun w : Euc2 => w 0) h)
  · exact sub1E_clamp1D_strictMono.injective (by simpa [sub1E_clamp2D] using congrArg (fun w : Euc2 => w 1) h)

private lemma sub1E_clamp2D_contDiff : ContDiff ℝ ∞ sub1E_clamp2D := by
  change ContDiff ℝ ∞ (fun v : Euc2 =>
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![sub1E_clamp1D (v 0), sub1E_clamp1D (v 1)])
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact sub1E_clamp1D_contDiff.comp (sub1E_proj2 0).contDiff
  · exact sub1E_clamp1D_contDiff.comp (sub1E_proj2 1).contDiff

private def sub1E_clamp4D (z : Euc4) : Euc4 :=
  mkEuc4 (z 0) (z 1) (sub1E_clamp1D (z 2)) (sub1E_clamp1D (z 3))

private lemma sub1E_clamp4D_contDiff : ContDiff ℝ ∞ sub1E_clamp4D := by
  change ContDiff ℝ ∞ (fun z : Euc4 =>
    (EuclideanSpace.equiv (Fin 4) ℝ).symm ![z 0, z 1, sub1E_clamp1D (z 2), sub1E_clamp1D (z 3)])
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (sub1E_proj4 0).contDiff
  · exact (sub1E_proj4 1).contDiff
  · exact sub1E_clamp1D_contDiff.comp (sub1E_proj4 2).contDiff
  · exact sub1E_clamp1D_contDiff.comp (sub1E_proj4 3).contDiff

private lemma sub1E_clamp4D_euc2Prod (u v : Euc2) :
    sub1E_clamp4D (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, sub1E_clamp2D v) := by
  ext i; fin_cases i <;> rfl

private lemma sub1E_clamp4D_bij_fderiv (z : Euc4) :
    Function.Bijective (fderiv ℝ sub1E_clamp4D z) := by
  have hd : DifferentiableAt ℝ sub1E_clamp4D z :=
    sub1E_clamp4D_contDiff.differentiable (by decide) z
  have hcoord : ∀ (i : Fin 4) (w : Euc4),
      fderiv ℝ sub1E_clamp4D z w i = fderiv ℝ (fun x : Euc4 => sub1E_clamp4D x i) z w := fun i w => by
    have hcomp := (sub1E_proj4 i).hasFDerivAt.comp z hd.hasFDerivAt
    exact congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) hcomp.fderiv.symm
  have hfd0 : fderiv ℝ (fun x : Euc4 => sub1E_clamp4D x 0) z = sub1E_proj4 0 := (sub1E_proj4 0).hasFDerivAt.fderiv
  have hfd1 : fderiv ℝ (fun x : Euc4 => sub1E_clamp4D x 1) z = sub1E_proj4 1 := (sub1E_proj4 1).hasFDerivAt.fderiv
  have hfd2 : fderiv ℝ (fun x : Euc4 => sub1E_clamp4D x 2) z =
      sub1E_clampDeriv (z 2) • sub1E_proj4 2 := by
    change fderiv ℝ (sub1E_clamp1D ∘ sub1E_proj4 2) z = _
    exact ((sub1E_clamp1D_hasDerivAt (z 2)).comp_hasFDerivAt z (sub1E_proj4 2).hasFDerivAt).fderiv
  have hfd3 : fderiv ℝ (fun x : Euc4 => sub1E_clamp4D x 3) z =
      sub1E_clampDeriv (z 3) • sub1E_proj4 3 := by
    change fderiv ℝ (sub1E_clamp1D ∘ sub1E_proj4 3) z = _
    exact ((sub1E_clamp1D_hasDerivAt (z 3)).comp_hasFDerivAt z (sub1E_proj4 3).hasFDerivAt).fderiv
  have hinj : Injective (fderiv ℝ sub1E_clamp4D z).toLinearMap := by
    intro w₁ w₂ hEq
    have hsub : fderiv ℝ sub1E_clamp4D z (w₁ - w₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hEq
    have hi (i : Fin 4) : fderiv ℝ sub1E_clamp4D z (w₁ - w₂) i = 0 := by rw [hsub]; rfl
    ext i; fin_cases i
    · have := hi 0; rw [hcoord 0, hfd0] at this; exact sub_eq_zero.mp this
    · have := hi 1; rw [hcoord 1, hfd1] at this; exact sub_eq_zero.mp this
    · have := hi 2; rw [hcoord 2, hfd2] at this
      have h0 : sub1E_clampDeriv (z 2) * (w₁ 2 - w₂ 2) = 0 := by simpa [sub1E_proj4] using this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub1E_clampDeriv_pos_le_one _).1.ne')
    · have := hi 3; rw [hcoord 3, hfd3] at this
      have h0 : sub1E_clampDeriv (z 3) * (w₁ 3 - w₂ 3) = 0 := by simpa [sub1E_proj4] using this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub1E_clampDeriv_pos_le_one _).1.ne')
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Collar-Germ Restoration (`p1bStep3_sub1E_restore_collar_germ`)**:
Given `D_old, D_new : SmoothCap4D b` agreeing on `{R_col ≤ ‖p.1‖}` (`R_col < 1`), produces a
normal-clamped `(b_G, D_fixed : SmoothCap4D b_G)` with:
- identical `core` and identical `discCoreMap4D` on `OpenD2` (and same `discSelfInterSignSum`!),
- `range framing ⊆ range D_new.disc.framing` and `openInt ⊆ D_new.openInt`,
- exact `𝓝ˢ attachingCircle` `extMap` germ equal to `D_old.disc.extMap`! -/
theorem p1bStep3_sub1E_restore_collar_germ
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D_old D_new : SmoothCap4D b)
    {R_col : ℝ} (hR_lt : R_col < 1)
    (hCol : ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ → D_new.disc.framing p = D_old.disc.framing p) :
    ∃ (b_G : FramedDiskBoundary M K) (D_fixed : SmoothCap4D b_G),
      range D_fixed.disc.framing ⊆ range D_new.disc.framing ∧
      D_fixed.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D_new.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, D_fixed.disc.core u = D_new.disc.core u) ∧
      (∀ u : Euc2, u ∈ OpenD2 → discCoreMap4D D_fixed.disc =ᶠ[𝓝 u] discCoreMap4D D_new.disc) ∧
      (∀ orient : SmoothOrientation4D M,
        discSelfInterSignSum orient D_fixed.disc = discSelfInterSignSum orient D_new.disc) ∧
      ((D_fixed.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (D_old.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let hMap : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨sub1E_clamp2D p.2.1, mem_closedBall_zero_iff.mpr (sub1E_clamp2D_norm_lt_one _).le⟩)
  have hhMap_cont : Continuous hMap :=
    Continuous.prodMk continuous_fst
      (Continuous.subtype_mk (sub1E_clamp2D_contDiff.continuous.comp (continuous_subtype_val.comp continuous_snd)) _)
  have hhMap_inj : Injective hMap := fun p₁ p₂ h => by
    have h1 : p₁.1 = p₂.1 := by simpa [hMap] using congrArg Prod.fst h
    have h2 : sub1E_clamp2D p₁.2.1 = sub1E_clamp2D p₂.2.1 := by simpa [hMap] using congrArg (fun q : StandardHandle => q.2.1) h
    exact Prod.ext h1 (Subtype.ext (sub1E_clamp2D_inj h2))
  let attMap : attachingRegion → attachingRegion := fun q => ⟨hMap q.1, q.2⟩
  have hatt_emb : Topology.IsEmbedding attMap := by
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
    exact ((Continuous.subtype_mk (hhMap_cont.comp continuous_subtype_val) _).isClosedEmbedding
      (fun _ _ h => Subtype.ext (hhMap_inj (congrArg Subtype.val h)))).isEmbedding
  let b_G : FramedDiskBoundary M K :=
    { map := b.map ∘ attMap
      isEmbedding := b.isEmbedding.comp hatt_emb
      disjoint_obstacle := b.disjoint_obstacle.mono_left (range_comp_subset_range _ _) }
  let r_mid : ℝ := (max R_col 0 + 1) / 2
  have hrm_gt : R_col < r_mid := by dsimp [r_mid]; linarith [le_max_left R_col 0]
  have hrm_lt : r_mid < 1 := by dsimp [r_mid]; linarith [max_lt hR_lt zero_lt_one]
  let F_ext : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ ≤ r_mid then D_new.disc.extMap (sub1E_clamp4D z)
    else D_old.disc.extMap (sub1E_clamp4D z)
  have hAgree : ∀ z : Euc4, R_col ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      D_new.disc.extMap (sub1E_clamp4D z) = D_old.disc.extMap (sub1E_clamp4D z) := by
    intro z hlo hhi
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hhi⟩,
       ⟨sub1E_clamp2D (euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (sub1E_clamp2D_norm_lt_one _).le⟩)
    have harg : sub1E_clamp4D z = handleToEuc4 p := by
      conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      exact sub1E_clamp4D_euc2Prod _ _
    rw [harg, D_new.disc.extMap_eq p, D_old.disc.extMap_eq p]
    exact hCol p hlo
  have hF_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → F_ext z = D_new.disc.extMap (sub1E_clamp4D z) := by
    intro z hle
    dsimp only [F_ext]; split_ifs with h
    · rfl
    · exact (hAgree z (by linarith) hle).symm
  have hF_out : ∀ z : Euc4, R_col ≤ ‖(euc4ToEuc2Prod z).1‖ → F_ext z = D_old.disc.extMap (sub1E_clamp4D z) := by
    intro z hge
    dsimp only [F_ext]; split_ifs with h
    · exact hAgree z hge (h.trans hrm_lt.le)
    · rfl
  have hF_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_ext := by
    intro z
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1
    · have hU : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1} :=
        isOpen_lt (contDiff_fst.comp contDiff_euc4ToEuc2Prod).continuous.norm continuous_const
      have hev : F_ext =ᶠ[𝓝 z] fun w => D_new.disc.extMap (sub1E_clamp4D w) :=
        Filter.eventually_of_mem (hU.mem_nhds hlt) fun w hw => hF_in w (le_of_lt hw)
      exact ((D_new.disc.contMDiff_extMap.comp sub1E_clamp4D_contDiff.contMDiff).contMDiffAt).congr_of_eventuallyEq hev
    · have hgt : R_col < ‖(euc4ToEuc2Prod z).1‖ := lt_of_lt_of_le hR_lt (not_lt.mp hlt)
      have hU : IsOpen {w : Euc4 | R_col < ‖(euc4ToEuc2Prod w).1‖} :=
        isOpen_lt continuous_const (contDiff_fst.comp contDiff_euc4ToEuc2Prod).continuous.norm
      have hev : F_ext =ᶠ[𝓝 z] fun w => D_old.disc.extMap (sub1E_clamp4D w) :=
        Filter.eventually_of_mem (hU.mem_nhds hgt) fun w hw => hF_out w (le_of_lt hw)
      exact ((D_old.disc.contMDiff_extMap.comp sub1E_clamp4D_contDiff.contMDiff).contMDiffAt).congr_of_eventuallyEq hev
  have hF_handle : ∀ p : StandardHandle, F_ext (handleToEuc4 p) = D_new.disc.framing (hMap p) := fun p => by
    rw [hF_in _ (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)]
    have harg : sub1E_clamp4D (handleToEuc4 p) = handleToEuc4 (hMap p) := sub1E_clamp4D_euc2Prod p.1.1 p.2.1
    rw [harg, D_new.disc.extMap_eq]
  let disc_G : CInfFramedDisc b_G :=
    { framing := ContinuousMap.mk (fun p => D_new.disc.framing (hMap p))
        (D_new.disc.framing.continuous.comp hhMap_cont)
      locally_injective := fun p => by
        obtain ⟨U, hUp, hUinj⟩ := D_new.disc.locally_injective (hMap p)
        exact ⟨hMap ⁻¹' U, hhMap_cont.continuousAt.preimage_mem_nhds hUp,
          fun a ha b hb hEq => hhMap_inj (hUinj ha hb hEq)⟩
      agrees_boundary := fun q => (D_new.disc.agrees_boundary (attMap q))
      disjoint_K := D_new.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩)
      extMap := F_ext
      contMDiff_extMap := hF_cd
      extMap_eq := hF_handle }
  have hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (disc_G.extMap (handleToEuc4 p)) ∘ disc_G.extMap) (handleToEuc4 p)) := by
    intro p
    let z := handleToEuc4 p
    have hz_eq : sub1E_clamp4D z = handleToEuc4 (hMap p) := sub1E_clamp4D_euc2Prod p.1.1 p.2.1
    have hFz : disc_G.extMap z = D_new.disc.extMap (sub1E_clamp4D z) := by
      rw [disc_G.extMap_eq p]; change D_new.disc.framing (hMap p) = _
      rw [← D_new.disc.extMap_eq (hMap p), hz_eq]
    have hev : disc_G.extMap =ᶠ[𝓝 z] fun w =>
        (if R_col < ‖(euc4ToEuc2Prod z).1‖ then D_old.disc.extMap else D_new.disc.extMap) (sub1E_clamp4D w) := by
      by_cases hgt : R_col < ‖(euc4ToEuc2Prod z).1‖
      · rw [ite_eq_left hgt]
        have hU : IsOpen {w : Euc4 | R_col < ‖(euc4ToEuc2Prod w).1‖} :=
          isOpen_lt continuous_const (contDiff_fst.comp contDiff_euc4ToEuc2Prod).continuous.norm
        exact Filter.eventually_of_mem (hU.mem_nhds hgt) fun w hw => hF_out w hw.le
      · rw [ite_eq_right hgt]
        have hlt : ‖(euc4ToEuc2Prod z).1‖ < 1 := lt_of_le_of_lt (not_lt.mp hgt) hR_lt
        have hU : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1} :=
          isOpen_lt (contDiff_fst.comp contDiff_euc4ToEuc2Prod).continuous.norm continuous_const
        exact Filter.eventually_of_mem (hU.mem_nhds hlt) fun w hw => hF_in w hw.le
    by_cases hgt : R_col < ‖(euc4ToEuc2Prod z).1‖
    · rw [ite_eq_left hgt] at hev
      have hFz' : disc_G.extMap z = D_old.disc.extMap (handleToEuc4 (hMap p)) := by
        rw [hFz, hz_eq, D_new.disc.extMap_eq, D_old.disc.extMap_eq]
        exact hCol (hMap p) (by simpa [z, handleToEuc4, hMap] using hgt.le)
      have hce : (chartAt Euc4 (disc_G.extMap z) ∘ disc_G.extMap) =ᶠ[𝓝 z]
          (chartAt Euc4 (D_old.disc.extMap (handleToEuc4 (hMap p))) ∘ D_old.disc.extMap) ∘ sub1E_clamp4D := by
        rw [hFz']; exact hev.fun_comp _
      rw [hce.fderiv_eq]
      have hd1 : DifferentiableAt ℝ (chartAt Euc4 (D_old.disc.extMap (handleToEuc4 (hMap p))) ∘ D_old.disc.extMap)
          (sub1E_clamp4D z) := by
        rw [hz_eq]
        exact (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp
            (handleToEuc4 (hMap p)) D_old.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      rw [fderiv_comp z hd1 (sub1E_clamp4D_contDiff.differentiable (by decide) z), hz_eq]
      exact (D_old.bij_fderiv (hMap p)).comp (sub1E_clamp4D_bij_fderiv z)
    · rw [ite_eq_right hgt] at hev
      have hce : (chartAt Euc4 (disc_G.extMap z) ∘ disc_G.extMap) =ᶠ[𝓝 z]
          (chartAt Euc4 (D_new.disc.extMap (handleToEuc4 (hMap p))) ∘ D_new.disc.extMap) ∘ sub1E_clamp4D := by
        rw [hFz, hz_eq]; exact hev.fun_comp _
      rw [hce.fderiv_eq]
      have hd1 : DifferentiableAt ℝ (chartAt Euc4 (D_new.disc.extMap (handleToEuc4 (hMap p))) ∘ D_new.disc.extMap)
          (sub1E_clamp4D z) := by
        rw [hz_eq]
        exact (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp
            (handleToEuc4 (hMap p)) D_new.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      rw [fderiv_comp z hd1 (sub1E_clamp4D_contDiff.differentiable (by decide) z), hz_eq]
      exact (D_new.bij_fderiv (hMap p)).comp (sub1E_clamp4D_bij_fderiv z)
  let D_fixed : SmoothCap4D b_G :=
    { disc := disc_G
      bij_fderiv := hbij
      open_disj_bdy := D_new.open_disj_bdy.mono
        (by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩)
        (range_comp_subset_range attMap b.map) }
  have hcore_eq : ∀ u : ClosedD2, D_fixed.disc.core u = D_new.disc.core u := fun u => by
    change D_new.disc.framing (hMap (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      D_new.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    simp [hMap, sub1E_clamp2D_zero]
  have hcm_open : ∀ u : Euc2, u ∈ OpenD2 → discCoreMap4D D_fixed.disc =ᶠ[𝓝 u] discCoreMap4D D_new.disc := by
    intro u hu
    filter_upwards [isOpen_ball.mem_nhds hu] with w hw
    change F_ext (euc2ProdToEuc4 (w, 0)) = D_new.disc.extMap (euc2ProdToEuc4 (w, 0))
    rw [hF_in _ (by simpa using (mem_ball_zero_iff.mp hw).le), sub1E_clamp4D_euc2Prod, sub1E_clamp2D_zero]
  refine ⟨b_G, D_fixed, (by rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩),
    by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩,
    hcore_eq, hcm_open, fun orient => ?_, ?_⟩
  · -- Exact `discSelfInterSignSum` preservation (identical core & identical germ on `OpenD2`)
    unfold discSelfInterSignSum selfInterSignSum4D
    have hset : orderedDPSet4D (discCoreMap4D D_fixed.disc) = orderedDPSet4D (discCoreMap4D D_new.disc) := by
      ext ⟨u, v⟩
      change (u ∈ ClosedD2 ∧ v ∈ ClosedD2 ∧ u ≠ v ∧ discCoreMap4D D_fixed.disc u = discCoreMap4D D_fixed.disc v) ↔
        (u ∈ ClosedD2 ∧ v ∈ ClosedD2 ∧ u ≠ v ∧ discCoreMap4D D_new.disc u = discCoreMap4D D_new.disc v)
      refine and_congr_right fun hu => and_congr_right fun hv => and_congr_right fun _ => ?_
      have hf1 : discCoreMap4D D_fixed.disc u = D_fixed.disc.core ⟨u, hu⟩ :=
        (D_fixed.disc.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
      have hf2 : discCoreMap4D D_fixed.disc v = D_fixed.disc.core ⟨v, hv⟩ :=
        (D_fixed.disc.extMap_eq (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
      have hn1 : discCoreMap4D D_new.disc u = D_new.disc.core ⟨u, hu⟩ :=
        (D_new.disc.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
      have hn2 : discCoreMap4D D_new.disc v = D_new.disc.core ⟨v, hv⟩ :=
        (D_new.disc.extMap_eq (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [hf1, hf2, hn1, hn2, hcore_eq, hcore_eq]
    change (if h : (orderedDPSet4D (discCoreMap4D D_fixed.disc)).Finite then
        (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D_fixed.disc) (discCoreMap4D D_fixed.disc) p.1 p.2) / 2
      else 0) =
      if h : (orderedDPSet4D (discCoreMap4D D_new.disc)).Finite then
        (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D_new.disc) (discCoreMap4D D_new.disc) p.1 p.2) / 2
      else 0
    by_cases hfin : (orderedDPSet4D (discCoreMap4D D_new.disc)).Finite
    · have hfin' : (orderedDPSet4D (discCoreMap4D D_fixed.disc)).Finite := hset.symm ▸ hfin
      rw [dite_eq_left hfin', dite_eq_left hfin]
      congr 1
      have hfs : hfin'.toFinset = hfin.toFinset := by
        ext p; simp [Set.Finite.mem_toFinset, hset]
      rw [hfs]
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases (hfin.mem_toFinset.mp hp) with ⟨hu, hv, hne, hEq⟩
      have hEq' : D_new.disc.core ⟨p.1, hu⟩ = D_new.disc.core ⟨p.2, hv⟩ :=
        (D_new.disc.extMap_eq (⟨p.1, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans
          (hEq.trans (D_new.disc.extMap_eq (⟨p.2, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩)))
      have hopen : p.1 ∈ OpenD2 ∧ p.2 ∈ OpenD2 := by
        have h1 : ∀ a c : ClosedD2, a ≠ c → D_new.disc.core a = D_new.disc.core c → (a : Euc2) ∈ OpenD2 := by
          intro a c hac he; rw [mem_ball_zero_iff]; by_contra hge
          have ha1 : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt hge)
          exact hac (Subtype.ext (D_new.zeroSheetPush_boundary_unique ha1 c.2
            ((D_new.zeroSheetPush_eq_core a).trans (he.trans (D_new.zeroSheetPush_eq_core c).symm))).symm)
        exact ⟨h1 ⟨p.1, hu⟩ ⟨p.2, hv⟩ (fun h => hne (congrArg Subtype.val h)) hEq',
               h1 ⟨p.2, hv⟩ ⟨p.1, hu⟩ (fun h => hne (congrArg Subtype.val h).symm) hEq'.symm⟩
      exact manifoldTransverseSign4D_congr_nhds orient (hcm_open p.1 hopen.1) (hcm_open p.2 hopen.2)
    · have hfin' : ¬ (orderedDPSet4D (discCoreMap4D D_fixed.disc)).Finite := hset.symm ▸ hfin
      rw [dite_eq_right hfin', dite_eq_right hfin]
  · -- Exact `𝓝ˢ attachingCircle` collar germ equal to `D_old`!
    let O : Set complexTwoSpace :=
      {w : complexTwoSpace | R_col < ‖w.1‖ ∧ ‖w.2‖ < 1 / 4}
    have hO_o : IsOpen O :=
      (isOpen_lt continuous_const continuous_fst.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    have hatt_O : attachingCircle ⊆ O := fun w hw => by
      have ⟨h1, h2⟩ := attachingCircle_iff.mp hw
      exact ⟨by rw [h1]; exact hR_lt, by rw [h2, norm_zero]; norm_num⟩
    refine Filter.eventually_iff_exists_mem.mpr ⟨O, hO_o.mem_nhdsSet.mpr hatt_O, fun w hw => ?_⟩
    change F_ext (complexTwoToEuc4CLE_A8 w) = D_old.disc.extMap (complexTwoToEuc4CLE_A8 w)
    have h1 : R_col ≤ ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).1‖ := by
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm]
      exact hw.1.le
    have h2 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).2‖ ≤ 1 / 4 := by
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm]
      exact hw.2.le
    rw [hF_out _ h1, complexTwoToEuc4CLE_A8_apply, sub1E_clamp4D_euc2Prod,
      sub1E_clamp2D_eq_self (by rw [complexToEuc2CLE_A8_norm]; exact hw.2.le)]

/-- **Simultaneous Open-Interior & Boundary Normal Compression**:
Compresses `SwarmLevel4OutletDisk` `D` so its full framing lies in open `V ⊇ range core` AND its
attaching boundary `range b'.map` lies in open `V_bdy ⊇ core '' ∂D²`, preserving `core`,
`discCoreMap4D`, `collar`, `balanced`, `transverse`, `no_triple`, and `dp_open`. -/
theorem p1bStep3_sub1E_outletDisk_compressNormal_open_and_bdy
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {K : Set M} {g : FramedCircle} {ψ : complexTwoSpace → M}
    {D_o : ambientSelfMap} {U_mod : Set complexTwoSpace}
    (D : SwarmLevel4OutletDisk orient K g ψ D_o U_mod)
    {V V_bdy : Set M} (hVo : IsOpen V) (hV : range D.disc.disc.core ⊆ V)
    (hVbdy_o : IsOpen V_bdy)
    (hVbdy : D.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1} ⊆ V_bdy) :
    ∃ D' : SwarmLevel4OutletDisk orient K g ψ D_o U_mod,
      range D'.disc.disc.framing ⊆ V ∧
      range D'.b.map ⊆ V_bdy ∧
      range D'.disc.disc.framing ⊆ range D.disc.disc.framing ∧
      D'.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      discCoreMap4D D'.disc.disc = discCoreMap4D D.disc.disc ∧
      (∀ u : ClosedD2, D'.disc.disc.core u = D.disc.disc.core u) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  -- First compress into `V` using `p1bStep3_outletDisk_compressNormal_into_open`.
  obtain ⟨D1, hD1_V, hD1_rng, hD1_open, hD1_cm, hD1_core⟩ :=
    p1bStep3_outletDisk_compressNormal_into_open D hVo hV
  let S1 : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc2)‖ = 1}
  have hS1_cpt : IsCompact S1 := (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact
  have hS1_pre : S1 ⊆ D1.disc.disc.core ⁻¹' V_bdy := fun u hu => by
    rw [mem_preimage, hD1_core u]; exact hVbdy ⟨u, hu, rfl⟩
  have hS1_sub_dom : (euc2ProdToEuc4 '' ((Subtype.val '' S1) ×ˢ ({(0 : Euc2)} : Set Euc2))) ⊆
      D1.disc.disc.extMap ⁻¹' V_bdy := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨u', hu', rfl⟩, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    change D1.disc.disc.extMap (handleToEuc4 (u', ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ V_bdy
    rw [D1.disc.disc.extMap_eq]; exact hS1_pre hu'
  have hS1_euc_cpt : IsCompact (euc2ProdToEuc4 '' ((Subtype.val '' S1) ×ˢ ({(0 : Euc2)} : Set Euc2))) :=
    ((hS1_cpt.image continuous_subtype_val).prod isCompact_singleton).image contDiff_euc2ProdToEuc4.continuous
  obtain ⟨a_bdy, hab_pos, hab_sub⟩ := hS1_euc_cpt.exists_thickening_subset_open
    (hVbdy_o.preimage D1.disc.disc.contMDiff_extMap.continuous) hS1_sub_dom
  let a : ℝ := min 1 (a_bdy / 2)
  have ha0 : 0 < a := lt_min zero_lt_one (half_pos hab_pos)
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha_lt : a < a_bdy := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hab_pos)
  let G_a : Euc2 → Euc2 := fun v => a • sub1E_clamp2D (a⁻¹ • v)
  have hGa_norm : ∀ v : Euc2, ‖G_a v‖ < a := fun v => by
    dsimp only [G_a]; rw [norm_smul, Real.norm_of_nonneg ha0.le]
    nlinarith [sub1E_clamp2D_norm_lt_one (a⁻¹ • v)]
  have hGa_zero : G_a 0 = 0 := by simp [G_a, sub1E_clamp2D_zero]
  have hGa_self : ∀ v : Euc2, ‖v‖ ≤ a / 4 → G_a v = v := fun v hv => by
    dsimp only [G_a]
    have h1 : ‖a⁻¹ • v‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha0.le), inv_mul_le_iff₀ ha0]; linarith
    rw [sub1E_clamp2D_eq_self h1, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul]
  have hGa_cd : ContDiff ℝ ∞ G_a :=
    (sub1E_clamp2D_contDiff.comp (contDiff_id.const_smul a⁻¹)).const_smul a
  have hGa_inj : Injective G_a := fun v₁ v₂ h => by
    have h1 : sub1E_clamp2D (a⁻¹ • v₁) = sub1E_clamp2D (a⁻¹ • v₂) := smul_right_injective Euc2 ha0.ne' h
    exact smul_right_injective Euc2 (inv_ne_zero ha0.ne') (sub1E_clamp2D_inj h1)
  let ψ4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, G_a (euc4ToEuc2Prod z).2)
  have hψ4_cd : ContDiff ℝ ∞ ψ4 :=
    contDiff_euc2ProdToEuc4.comp ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
      (hGa_cd.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))
  have hψ4_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ ψ4 z) := fun z => by
    let S_in : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (a⁻¹ • euc4SndCLM))
    let S_out : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (a • euc4SndCLM))
    have hcomp : ψ4 = (S_out : Euc4 → Euc4) ∘ sub1E_clamp4D ∘ (S_in : Euc4 → Euc4) := by
      funext w
      change euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, a • sub1E_clamp2D (a⁻¹ • (euc4ToEuc2Prod w).2)) =
        euc2ProdToEuc4 ((euc4ToEuc2Prod (sub1E_clamp4D (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, a⁻¹ • (euc4ToEuc2Prod w).2)))).1,
          a • (euc4ToEuc2Prod (sub1E_clamp4D (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, a⁻¹ • (euc4ToEuc2Prod w).2)))).2)
      rw [sub1E_clamp4D_euc2Prod, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hLR : ∀ w : Euc4, S_out (S_in w) = w := fun w => by
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, a⁻¹ • (euc4ToEuc2Prod w).2))).1,
        a • (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, a⁻¹ • (euc4ToEuc2Prod w).2))).2) = w
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hRL : ∀ w : Euc4, S_in (S_out w) = w := fun w => by
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, a • (euc4ToEuc2Prod w).2))).1,
        a⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, a • (euc4ToEuc2Prod w).2))).2) = w
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hSin_bij : Function.Bijective S_in := Function.bijective_iff_has_inverse.mpr ⟨S_out, hLR, hRL⟩
    have hSout_bij : Function.Bijective S_out := Function.bijective_iff_has_inverse.mpr ⟨S_in, hRL, hLR⟩
    rw [hcomp]
    have hd1 : DifferentiableAt ℝ (sub1E_clamp4D ∘ (S_in : Euc4 → Euc4)) z :=
      (sub1E_clamp4D_contDiff.differentiable (by decide) _).comp z S_in.differentiableAt
    rw [fderiv_comp z S_out.differentiableAt hd1,
      fderiv_comp z (sub1E_clamp4D_contDiff.differentiable (by decide) _) S_in.differentiableAt,
      S_out.fderiv, S_in.fderiv]
    exact hSout_bij.comp ((sub1E_clamp4D_bij_fderiv _).comp hSin_bij)
  let hMap : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨G_a p.2.1, mem_closedBall_zero_iff.mpr ((hGa_norm p.2.1).le.trans ha1)⟩)
  have hhMap_cont : Continuous hMap :=
    Continuous.prodMk continuous_fst
      (Continuous.subtype_mk (hGa_cd.continuous.comp (continuous_subtype_val.comp continuous_snd)) _)
  have hhMap_inj : Injective hMap := fun p₁ p₂ h => by
    have h1 : p₁.1 = p₂.1 := by simpa [hMap] using congrArg Prod.fst h
    have h2 : G_a p₁.2.1 = G_a p₂.2.1 := by simpa [hMap] using congrArg (fun q : StandardHandle => q.2.1) h
    exact Prod.ext h1 (Subtype.ext (hGa_inj h2))
  let attMap : attachingRegion → attachingRegion := fun q => ⟨hMap q.1, q.2⟩
  have hatt_emb : Topology.IsEmbedding attMap := by
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
    exact ((Continuous.subtype_mk (hhMap_cont.comp continuous_subtype_val) _).isClosedEmbedding
      (fun _ _ h => Subtype.ext (hhMap_inj (congrArg Subtype.val h)))).isEmbedding
  let b' : FramedDiskBoundary M K :=
    { map := D1.b.map ∘ attMap
      isEmbedding := D1.b.isEmbedding.comp hatt_emb
      disjoint_obstacle := D1.b.disjoint_obstacle.mono_left (range_comp_subset_range _ _) }
  let disc' : CInfFramedDisc b' :=
    { framing := ContinuousMap.mk (fun p => D1.disc.disc.framing (hMap p))
        (D1.disc.disc.framing.continuous.comp hhMap_cont)
      locally_injective := fun p => by
        obtain ⟨U, hUp, hUinj⟩ := D1.disc.disc.locally_injective (hMap p)
        exact ⟨hMap ⁻¹' U, hhMap_cont.continuousAt.preimage_mem_nhds hUp,
          fun a ha b hb hEq => hhMap_inj (hUinj ha hb hEq)⟩
      agrees_boundary := fun q => D1.disc.disc.agrees_boundary (attMap q)
      disjoint_K := D1.disc.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩)
      extMap := D1.disc.disc.extMap ∘ ψ4
      contMDiff_extMap := D1.disc.disc.contMDiff_extMap.comp hψ4_cd.contMDiff
      extMap_eq := fun p => by
        change D1.disc.disc.extMap (ψ4 (handleToEuc4 p)) = D1.disc.disc.framing (hMap p)
        have : ψ4 (handleToEuc4 p) = handleToEuc4 (hMap p) := by simp [ψ4, handleToEuc4, hMap]
        rw [this, D1.disc.disc.extMap_eq] }
  let C' : SmoothCap4D b' :=
    { disc := disc'
      bij_fderiv := fun p => by
        let z := handleToEuc4 p
        have hz : ψ4 z = handleToEuc4 (hMap p) := by simp [ψ4, z, handleToEuc4, hMap]
        have hcomp : chartAt Euc4 (disc'.extMap z) ∘ disc'.extMap =
            (chartAt Euc4 (D1.disc.disc.extMap (handleToEuc4 (hMap p))) ∘ D1.disc.disc.extMap) ∘ ψ4 := by
          funext w; simp [disc', hz]
        rw [hcomp]
        have hd1 : DifferentiableAt ℝ
            (chartAt Euc4 (D1.disc.disc.extMap (handleToEuc4 (hMap p))) ∘ D1.disc.disc.extMap) (ψ4 z) := by
          rw [hz]
          exact (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp
              (handleToEuc4 (hMap p)) D1.disc.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
        rw [fderiv_comp z hd1 (hψ4_cd.differentiable (by decide) z), hz]
        exact (D1.disc.bij_fderiv (hMap p)).comp (hψ4_bij z)
      open_disj_bdy := D1.disc.open_disj_bdy.mono
        (by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩)
        (range_comp_subset_range attMap D1.b.map) }
  have hcm' : discCoreMap4D C'.disc = discCoreMap4D D1.disc.disc := by
    funext u; change D1.disc.disc.extMap (ψ4 (euc2ProdToEuc4 (u, 0))) = _
    simp [ψ4, hGa_zero]; rfl
  have hcore' : ∀ u : ClosedD2, C'.disc.core u = D1.disc.disc.core u := fun u => by
    change D1.disc.disc.framing (hMap (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    simp [hMap, hGa_zero]; rfl
  have hgerm' : (C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (D1.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
    let O : Set complexTwoSpace := {w : complexTwoSpace | ‖w.2‖ < a / 4}
    have hO_o : IsOpen O := isOpen_lt continuous_snd.norm continuous_const
    have hatt_O : attachingCircle ⊆ O := fun w hw => by
      change ‖w.2‖ < a / 4; rw [(attachingCircle_iff.mp hw).2, norm_zero]; positivity
    refine Filter.eventually_iff_exists_mem.mpr ⟨O, hO_o.mem_nhdsSet.mpr hatt_O, fun w hw => ?_⟩
    change D1.disc.disc.extMap (ψ4 (complexTwoToEuc4CLE_A8 w)) = D1.disc.disc.extMap (complexTwoToEuc4CLE_A8 w)
    congr 1
    simp only [ψ4, complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hGa_self _ (by rw [complexToEuc2CLE_A8_norm]; exact hw.le)]
  have hbal' : discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient D1.disc.disc := by
    unfold discSelfInterSignSum selfInterSignSum4D; dsimp only
    change (if h : _ then _ else _) = _; rw [show (fun x : Euc2 => C'.disc.extMap (euc2ProdToEuc4 (x, 0))) =
      (fun x : Euc2 => D1.disc.disc.extMap (euc2ProdToEuc4 (x, 0))) from hcm']
  let D' : SwarmLevel4OutletDisk orient K g ψ D_o U_mod :=
    { b := b'
      disc := C'
      dp_open := by simpa [hcm'] using D1.dp_open
      transverse := by simpa [hcm'] using D1.transverse
      no_triple := by simpa [hcm'] using D1.no_triple
      balanced := hbal'.trans D1.balanced
      collar := D1.collar.trans hgerm'.symm
      D_diffeo := D1.D_diffeo
      D_germ := D1.D_germ
      model_open := D1.model_open
      model_disk := D1.model_disk }
  refine ⟨D', (by rintro _ ⟨p, rfl⟩; exact hD1_V ⟨hMap p, rfl⟩), ?_,
    (by rintro _ ⟨p, rfl⟩; exact hD1_rng ⟨hMap p, rfl⟩),
    (by rintro _ ⟨p, hp, rfl⟩; exact hD1_open ⟨hMap p, hp, rfl⟩),
    hcm'.trans hD1_cm, fun u => (hcore' u).trans (hD1_core u)⟩
  rintro _ ⟨q, rfl⟩
  change D1.b.map (attMap q) ∈ V_bdy
  rw [← D1.disc.disc.agrees_boundary (attMap q), ← D1.disc.disc.extMap_eq (hMap q.1)]
  refine hab_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (q.1.1.1, 0),
    ⟨(q.1.1.1, 0), ⟨⟨q.1.1, mem_sphere_zero_iff_norm.mp q.2, rfl⟩, rfl⟩, rfl⟩, ?_⟩)
  rw [dist_eq_norm]
  have hle := norm_euc2ProdToEuc4_sub_le q.1.1.1 (G_a q.1.2.1) q.1.1.1 0
  rw [sub_self, norm_zero, zero_add, sub_zero] at hle
  exact lt_of_le_of_lt hle ((hGa_norm q.1.2.1).trans ha_lt)

end CollarGermAndCompression

/-! ## Section 3 — Core-Localized Balanced Crossing Elimination (`p1bStep3_sub1E_eliminate_crossing_coreLoc`) -/

section CoreLocalizedElim

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma sub1E_cap_dp_in_openD2
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {x y : ClosedD2} (hne : x ≠ y) (heq : D.disc.core x = D.disc.core y) :
    (x : Euc2) ∈ OpenD2 ∧ (y : Euc2) ∈ OpenD2 := by
  suffices h : ∀ a c : ClosedD2, a ≠ c → D.disc.core a = D.disc.core c → (a : Euc2) ∈ OpenD2 from
    ⟨h x y hne heq, h y x hne.symm heq.symm⟩
  intro a c hne' heq'
  rw [mem_ball_zero_iff]; by_contra hge
  have ha : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt hge)
  exact hne' (Subtype.ext (D.zeroSheetPush_boundary_unique ha c.2
    ((D.zeroSheetPush_eq_core a).trans (heq'.trans (D.zeroSheetPush_eq_core c).symm))).symm)

private lemma sub1E_core_eq_discCoreMap4D
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) (x : ClosedD2) :
    D.core x = discCoreMap4D D x.1 :=
  (D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm

set_option maxHeartbeats 1600000 in
/-- **Core-Localized Balanced Exterior Single-Crossing Elimination (`p1bStep3_sub1E_eliminate_crossing_coreLoc`)**:
Strengthens `swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST` by exposing exact
Zone 2+3 core containment on `‖x.1 - y_D‖ < ρ₀`! -/
theorem p1bStep3_sub1E_eliminate_crossing_coreLoc
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D b_merid : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : SmoothCap4D b_D)
    (hD_sign : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0)
    (hD_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite)
    (hD_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z)
    (D_merid : SmoothCap4D b_merid) (hM_inj : Function.Injective D_merid.disc.framing)
    (D_contr : SmoothCap4D b_merid)
    (hC_disj_M : Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (hC_transv : ∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite)
    (hC_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z)
    (hC_bal : discSelfInterSignSum orient D_contr.disc = 0)
    {x_start x_end : Euc 2} (hx_start : x_start ∈ OpenD2) (hx_end : x_end ∈ OpenD2) (hx_ne : x_start ≠ x_end)
    {Z : Set (Euc 2)} (hZ_fin : Z.Finite) (hx_start_Z : x_start ∉ Z) (hx_end_Z : x_end ∉ Z)
    {y_D : Euc 2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D.disc y_D = discCoreMap4D F x_start)
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D F) y_D x_start ≠ 0)
    (hMF_eq : discCoreMap4D D_merid.disc 0 = discCoreMap4D F x_end)
    (hMF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0 ≠ 0)
    (hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z →
      discCoreMap4D F x₁ = discCoreMap4D F x₂ → x₁ = x₂)
    (hF_no_self : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁)
    (hD_avoid_arc : ∀ x : ClosedD2, D.disc.core x ∈ discCoreMap4D F '' (OpenD2 \ Z) → x.1 = y_D)
    (hD_yD_simple : ∀ x : ClosedD2, (x : Euc2) ≠ y_D →
      D.disc.core x ≠ D.disc.core ⟨y_D, ball_subset_closedBall hy_D⟩)
    (hM_only : ∀ w : ClosedD2, D_merid.disc.core w ∈ discCoreMap4D F '' (OpenD2 \ Z) → w.1 = 0)
    (hM_col_avoid_arc : Disjoint (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
      (discCoreMap4D F '' (OpenD2 \ Z)))
    (hC_avoid_arc : Disjoint (range D_contr.disc.core) (discCoreMap4D F '' (OpenD2 \ Z)))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bdy : range b_merid.map ⊆ V_seam) (hVseam_K : Disjoint V_seam K)
    (hBdy_avoid_arc : Disjoint (range b_merid.map) (discCoreMap4D F '' (OpenD2 \ Z)))
    (hD_disj_contr : Disjoint (range D.disc.core) (range D_contr.disc.core))
    (hD_disj_merid : Disjoint (range D.disc.core) (range D_merid.disc.framing))
    (hD_disj_Vseam : Disjoint (range D.disc.core) V_seam)
    (hbD_disj_contr : Disjoint (range b_D.map) (range D_contr.disc.framing))
    (hbD_disj_merid : Disjoint (range b_D.map) (range D_merid.disc.framing))
    (hbD_disj_Vseam : Disjoint (range b_D.map) V_seam)
    (hbD_disj_arc : Disjoint (range b_D.map) (discCoreMap4D F '' (OpenD2 \ Z)))
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_avoid)
    (hBdy_avoid_C : Disjoint (range b_merid.map) C_avoid)
    {U_room : Set M} (hU_open : IsOpen U_room)
    (hD_open_U : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hContr_U : range D_contr.disc.framing ⊆ U_room)
    (hMerid_U : range D_merid.disc.framing ⊆ U_room)
    (hVseam_U : V_seam ⊆ U_room)
    (hFarc_U : discCoreMap4D F '' (OpenD2 \ Z) ⊆ U_room)
    {ρ_max : ℝ} (hρ_max : 0 < ρ_max) :
    ∃ (D_out : SmoothCap4D b_D) (ρ₀ : ℝ),
      0 < ρ₀ ∧ ρ₀ ≤ ρ_max ∧
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ →
        D_out.disc.framing p = D.disc.framing p) ∧
      (∀ x y : ClosedD2, x ≠ y → D_out.disc.core x = D_out.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_out.disc.core x = D_out.disc.core y → D_out.disc.core x ≠ D_out.disc.core z) ∧
      discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D.disc ∧
      (∀ x : ClosedD2, ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → D_out.disc.core x = D.disc.core x) ∧
      (∀ x : ClosedD2, (x : Euc 2) ∈ OpenD2 → ρ₀ < ‖(x : Euc 2) - y_D‖ →
        discCoreMap4D D_out.disc =ᶠ[𝓝 x.1] discCoreMap4D D.disc) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - y_D‖ < ρ₀ →
        D_out.disc.core x ∈
          range D_contr.disc.core ∪ V_seam ∪
            (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) ∪
            (D_merid.disc.core '' {w : ClosedD2 | (w : Euc2) ≠ 0}) ∪
            ((range F.framing \ range F.core) ∩ (U_room \ C_avoid))) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let C_room : Set M := range F.framing \ U_room
  have hCroom_cpt : IsCompact C_room := (isCompact_range F.framing.continuous).diff hU_open
  let C_ext : Set M := C_avoid ∪ range b_D.map ∪ C_room
  have hCext_cpt : IsCompact C_ext :=
    (hC_cpt.union (isCompact_range b_D.isEmbedding.continuous)).union hCroom_cpt
  have hCext_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_ext :=
    (hC_disj.union_right hbD_disj_arc.symm).union_right
      (Set.disjoint_left.mpr fun _ hx hcr => hcr.2 (hFarc_U hx))
  have hBdy_avoid_Cext : Disjoint (range b_merid.map) C_ext :=
    (hBdy_avoid_C.union_right (hbD_disj_Vseam.symm.mono_left hVseam_bdy)).union_right
      (Set.disjoint_left.mpr fun _ hx hcr => hcr.2 (hVseam_U (hVseam_bdy hx)))
  let S_dp : Set (Euc 2) := (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}
  have hSdp_fin : S_dp.Finite := hD_fin.image _
  have hyD_not_Sdp : y_D ∉ S_dp := by
    rintro ⟨⟨a, c⟩, ⟨hac, hEq⟩, rfl⟩
    exact hD_yD_simple c (fun h => hac (Subtype.ext h.symm)) hEq.symm
  obtain ⟨r_dp, hr_dp_pos, hr_dp_sub⟩ :=
    Metric.isOpen_iff.mp hSdp_fin.isClosed.isOpen_compl y_D hyD_not_Sdp
  set ρ_cap : ℝ := min (r_dp / 2) ρ_max
  have hρ_cap_pos : 0 < ρ_cap := lt_min (by positivity) hρ_max
  obtain ⟨D', flip_b, D_cz, _F_cap, ρ₀, δ_s, r_in, r_out, K_arc, U_tube, V_s0,
      hρ₀_pos, hρ₀_le, hBall_open, hδs_pos, hδs_le, _hrin_pos, _hrin_lt, hrout_le,
      _hKarc_cpt, hKarc_sub, _hxs_K, _hxe_K, hUtube_sub, hFtube_disj_Cext,
      _hVs0_open, hVs0_sub_Vseam, _hbdy_Vs0, hVs0_disj_Cext, _hUtube_Vs0, _hFlipSign,
      _hDcz_fr, hDcz_co, hDcz_dp, hDcz_fin, hDcz_nt, hDcz_bal,
      hD'_bij, hZ1_eq, hZ1_nhds, _hZ3_Fcap, hZ3a_eq, hZ3a_nhds,
      hZ3_seam, hZ3_col, hZ3_merid, _hZ3_merid_nhds,
      hZ3b_inj, hZ3a_disj_Z3b, hZ2_inj, hZ2_in_U, hZ2_disj_Z1, hZ2_disj_Z3, hZ2_disj_F,
      _hD'_rng, hD'_open, hD'_col⟩ :=
    disc_tube_along_guiding_arc_into_cap_4d orient F hF_bij D D_merid hM_inj D_contr hC_disj_M
      hC_transv hC_fin hC_nt hC_bal hx_start hx_end hx_ne hZ_fin hx_start_Z hx_end_Z hy_D
      hDF_eq hDF_transv hMF_eq hMF_transv hF_arc_inj hF_no_self hD_avoid_arc hM_only
      hM_col_avoid_arc hC_avoid_arc V_seam hVseam_open hVseam_bdy hVseam_K hBdy_avoid_arc
      hCext_cpt hCext_disj hBdy_avoid_Cext (r_tube_max := 1) (ρ_cap := ρ_cap) zero_lt_one hρ_cap_pos
  have hUtube_in_F : U_tube ⊆ range F.framing := by
    intro x hx
    rcases hUtube_sub hx with ⟨z, ⟨⟨u, v⟩, ⟨huK, hvB⟩, rfl⟩, rfl⟩
    have hv1 : ‖v‖ < r_out := mem_ball_zero_iff.mp hvB
    have hr1 : r_out ≤ 1 := hrout_le.trans (min_le_left _ _)
    exact ⟨(⟨u, ball_subset_closedBall (hKarc_sub huK).1⟩, ⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩),
      (F.extMap_eq _).symm⟩
  have hUtube_disj_Cext : Disjoint U_tube C_ext := hFtube_disj_Cext.mono_left hUtube_sub
  have hUtube_in_U : U_tube ⊆ U_room := fun x hx => by
    by_contra hxU; exact Set.disjoint_left.mp hUtube_disj_Cext hx (Or.inr ⟨hUtube_in_F hx, hxU⟩)
  have hUtube_in_Usdiff : U_tube ⊆ U_room \ C_avoid := fun x hx =>
    ⟨hUtube_in_U hx, fun hC => Set.disjoint_left.mp hUtube_disj_Cext hx (Or.inl (Or.inl hC))⟩
  have hD'_open_disj_bdy : Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range b_D.map) :=
    ((((D.open_disj_bdy.union_left
      (hUtube_disj_Cext.mono_right (subset_union_right.trans subset_union_left))).union_left
      hbD_disj_contr.symm).union_left
      hbD_disj_merid.symm).union_left
      (hVs0_disj_Cext.mono_right (subset_union_right.trans subset_union_left))).mono_left hD'_open
  let D_out : SmoothCap4D b_D := ⟨D', hD'_bij, hD'_open_disj_bdy⟩
  have hρ₀_le_quarter : ρ₀ ≤ 1 / 4 := hρ₀_le.trans (min_le_right _ _)
  have hρ₀_le_cap : ρ₀ ≤ ρ_cap := hρ₀_le.trans (min_le_left _ _)
  have hρ₀_lt_rdp : ρ₀ < r_dp := by have hrc : ρ_cap ≤ r_dp / 2 := min_le_left _ _; linarith
  have hρ₀_le_max : ρ₀ ≤ ρ_max := hρ₀_le_cap.trans (min_le_right _ _)
  have hQuarterSq_lt_inner : (1 / 4 : ℝ) * ρ₀ ^ 2 < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := by
    nlinarith [sq_pos_of_pos hρ₀_pos]
  -- Exact Zone 3 core localization!
  have hZ3_loc : ∀ x : ClosedD2, ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀ →
      D'.core x ∈ range D_contr.disc.core ∪ V_seam ∪
        (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) ∪
        (D_merid.disc.core '' {w : ClosedD2 | (w : Euc2) ≠ 0}) := by
    intro x hx
    by_cases h1 : ‖(x : Euc 2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)
    · left; left; left
      rw [hZ3a_eq x h1, ← hDcz_co]
      let u : Euc 2 := ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D))
      have hu_norm : ‖u‖ ≤ 1 := by
        dsimp only [u]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_inv, abs_inv, abs_of_pos hρ₀_pos, abs_of_pos (by positivity : (0 : ℝ) < ρ₀ / 2)]
        have hEq1 : ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * ‖(x : Euc 2) - y_D‖) = (2 / ρ₀ ^ 2) * ‖(x : Euc 2) - y_D‖ := by field_simp
        rw [hEq1]
        have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / ρ₀ ^ 2 by positivity)
        have hsimp : (2 / ρ₀ ^ 2) * ((1 - δ_s) * (1 / 2 * ρ₀ ^ 2)) = 1 - δ_s := by field_simp
        linarith
      exact ⟨⟨u, mem_closedBall_zero_iff.mpr hu_norm⟩, sub1E_core_eq_discCoreMap4D D_cz.disc _⟩
    · by_cases h2 : ‖(x : Euc 2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2
      · left; left; right; exact hVs0_sub_Vseam (hZ3_seam x (le_of_not_ge h1) h2)
      · by_cases h3 : ‖(x : Euc 2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2
        · left; right; exact hZ3_col x (le_of_not_ge h2) h3
        · right
          rw [hZ3_merid x (le_of_not_ge h3) hx]
          let q : Euc 2 := (ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D)
          let w : Euc 2 := flipEuc2 flip_b (ρ₀ • circleInv2D q)
          have hq_norm : (5 / 4 : ℝ) * ρ₀ ≤ ‖q‖ := by
            dsimp only [q]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < ρ₀ / 2)]
            have hlt : 5 / 8 * ρ₀ ^ 2 < ‖(x : Euc 2) - y_D‖ := lt_of_not_ge h3
            have hEq2 : (ρ₀ / 2)⁻¹ * (5 / 8 * ρ₀ ^ 2) = 5 / 4 * ρ₀ := by field_simp; ring
            have hmul := mul_le_mul_of_nonneg_left hlt.le (show (0 : ℝ) ≤ (ρ₀ / 2)⁻¹ by positivity)
            linarith
          have hq_pos : 0 < ‖q‖ := by nlinarith
          have hw_norm : ‖w‖ = ρ₀ * ‖q‖⁻¹ := by
            dsimp only [w]
            rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos, circleInv2D_norm (norm_pos_iff.mp hq_pos)]
          have hw_le : ‖w‖ ≤ 1 := by
            rw [hw_norm]
            have hmul := mul_le_mul_of_nonneg_left (inv_anti₀ (by nlinarith : 0 < (5 / 4 : ℝ) * ρ₀) hq_norm) hρ₀_pos.le
            have hsimp : ρ₀ * ((5 / 4 : ℝ) * ρ₀)⁻¹ = 4 / 5 := by field_simp
            linarith
          have hw_ne : w ≠ 0 := norm_pos_iff.mp (by rw [hw_norm]; positivity)
          exact ⟨⟨w, mem_closedBall_zero_iff.mpr hw_le⟩, hw_ne, sub1E_core_eq_discCoreMap4D D_merid.disc _⟩
  have hZ3_disj_Dcore : ∀ x₁ x₂ : ClosedD2, ‖(x₁ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ →
      D'.core x₁ ≠ D.disc.core x₂ := by
    intro x₁ x₂ hx₁ hEq
    have hm2 : D'.core x₁ ∈ range D.disc.core := ⟨x₂, hEq.symm⟩
    rcases hZ3_loc x₁ hx₁ with ((hC | hV) | hMc) | ⟨w, _, hwEq⟩
    · exact Set.disjoint_left.mp hD_disj_contr hm2 hC
    · exact Set.disjoint_left.mp hD_disj_Vseam hm2 hV
    · exact Set.disjoint_left.mp hD_disj_merid hm2 (image_subset_range _ _ hMc)
    · exact Set.disjoint_left.mp hD_disj_merid hm2 (D_merid.disc.range_core_subset ⟨w, hwEq⟩)
  -- Exact DP classification & balance preservation (mirroring `swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST`):
  let c : ℝ := 1 / 2 * ρ₀ ^ 2
  have hc_pos : 0 < c := by positivity
  let ψ (q : Euc 2) : Euc 2 := c⁻¹ • (q - y_D)
  let ψ_inv (u : Euc 2) : Euc 2 := y_D + c • u
  have hψ_eq : ∀ q : Euc 2, ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D)) = ψ q := fun q => by
    dsimp only [ψ, c]; rw [smul_smul]; congr 1; field_simp
  have hψ_left : ∀ u : Euc 2, ψ (ψ_inv u) = u := fun u => by
    dsimp only [ψ, ψ_inv]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hψ_right : ∀ q : Euc 2, ψ_inv (ψ q) = q := fun q => by
    dsimp only [ψ, ψ_inv]; rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul, add_sub_cancel]
  have hψ_norm : ∀ q : Euc 2, ‖ψ q‖ = c⁻¹ * ‖q - y_D‖ := fun q => by
    dsimp only [ψ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc_pos]
  have hψinv_dist : ∀ u : Euc 2, ‖ψ_inv u - y_D‖ = c * ‖u‖ := fun u => by
    dsimp only [ψ_inv]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hDP_cases : ∀ x₁ x₂ : ClosedD2, x₁ ≠ x₂ → D'.core x₁ = D'.core x₂ →
      (ρ₀ < ‖(x₁ : Euc 2) - y_D‖ ∧ ρ₀ < ‖(x₂ : Euc 2) - y_D‖ ∧ D.disc.core x₁ = D.disc.core x₂) ∨
      (‖(x₁ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧ ‖(x₂ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧
        ‖ψ x₁.1‖ < 1 / 2 ∧ ‖ψ x₂.1‖ < 1 / 2 ∧
        discCoreMap4D D_cz.disc (ψ x₁.1) = discCoreMap4D D_cz.disc (ψ x₂.1)) := by
    intro x₁ x₂ hne hEq
    have hNotZ2 : ∀ a b : ClosedD2, a ≠ b → D'.core a = D'.core b →
        ¬ (1 / 2 * ρ₀ ≤ ‖(a : Euc 2) - y_D‖ ∧ ‖(a : Euc 2) - y_D‖ < ρ₀) := by
      intro a b hab hE ⟨ha1, ha2⟩
      by_cases hb1 : ρ₀ ≤ ‖(b : Euc 2) - y_D‖
      · exact hZ2_disj_Z1 a b ha1 ha2 hb1 (hE.trans (hZ1_eq b hb1))
      · by_cases hb2 : 1 / 2 * ρ₀ ≤ ‖(b : Euc 2) - y_D‖
        · exact hab (hZ2_inj ⟨ha1, ha2⟩ ⟨hb2, lt_of_not_ge hb1⟩ hE)
        · exact hZ2_disj_Z3 a b ha1 ha2 (lt_of_not_ge hb2) hE
    by_cases h1 : ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖
    · by_cases h2 : ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖
      · left
        have hEqD : D.disc.core x₁ = D.disc.core x₂ := by rw [← hZ1_eq x₁ h1, ← hZ1_eq x₂ h2]; exact hEq
        have hgt1 : ρ₀ < ‖(x₁ : Euc 2) - y_D‖ := by
          have hnotB : (x₁ : Euc 2) ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb ⟨(x₁, x₂), ⟨hne, hEqD⟩, rfl⟩
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        have hgt2 : ρ₀ < ‖(x₂ : Euc 2) - y_D‖ := by
          have hnotB : (x₂ : Euc 2) ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb ⟨(x₂, x₁), ⟨hne.symm, hEqD.symm⟩, rfl⟩
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        exact ⟨hgt1, hgt2, hEqD⟩
      · by_cases h2' : 1 / 2 * ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖
        · exact False.elim (hNotZ2 x₂ x₁ hne.symm hEq.symm ⟨h2', lt_of_not_ge h2⟩)
        · exact False.elim (hZ3_disj_Dcore x₂ x₁ (lt_of_not_ge h2') (hEq.symm.trans (hZ1_eq x₁ h1)))
    · by_cases h1' : 1 / 2 * ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖
      · exact False.elim (hNotZ2 x₁ x₂ hne hEq ⟨h1', lt_of_not_ge h1⟩)
      · have hx1_lt : ‖(x₁ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := lt_of_not_ge h1'
        by_cases h2 : ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖
        · exact False.elim (hZ3_disj_Dcore x₁ x₂ hx1_lt (hEq.trans (hZ1_eq x₂ h2)))
        · by_cases h2' : 1 / 2 * ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖
          · exact False.elim (hNotZ2 x₂ x₁ hne.symm hEq.symm ⟨h2', lt_of_not_ge h2⟩)
          · right
            have hx2_lt : ‖(x₂ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := lt_of_not_ge h2'
            have hx1_q : ‖(x₁ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
              by_contra hge1; push Not at hge1
              by_cases hx2_q : ‖(x₂ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2
              · exact Set.disjoint_left.mp hZ3a_disj_Z3b ⟨x₂, hx2_q, rfl⟩ ⟨x₁, ⟨hge1, hx1_lt⟩, hEq⟩
              · exact hne (hZ3b_inj ⟨hge1, hx1_lt⟩ ⟨le_of_not_gt hx2_q, hx2_lt⟩ hEq)
            have hx2_q : ‖(x₂ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
              by_contra hge2; push Not at hge2
              exact Set.disjoint_left.mp hZ3a_disj_Z3b ⟨x₁, hx1_q, rfl⟩ ⟨x₂, ⟨hge2, hx2_lt⟩, hEq.symm⟩
            have hψ1 : ‖ψ x₁.1‖ < 1 / 2 := by
              rw [hψ_norm]; dsimp only [c]; rw [inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < 1 / 2 * ρ₀ ^ 2)]; linarith
            have hψ2 : ‖ψ x₂.1‖ < 1 / 2 := by
              rw [hψ_norm]; dsimp only [c]; rw [inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < 1 / 2 * ρ₀ ^ 2)]; linarith
            have hEqC : discCoreMap4D D_cz.disc (ψ x₁.1) = discCoreMap4D D_cz.disc (ψ x₂.1) := by
              rw [← hψ_eq x₁.1, ← hψ_eq x₂.1,
                ← hZ3a_eq x₁ (hx1_q.trans hQuarterSq_lt_inner).le,
                ← hZ3a_eq x₂ (hx2_q.trans hQuarterSq_lt_inner).le]; exact hEq
            exact ⟨hx1_q, hx2_q, hψ1, hψ2, hEqC⟩
  have hψ_diff : ∀ q : Euc 2, DifferentiableAt ℝ ψ q := fun q =>
    ((differentiableAt_id.sub (differentiableAt_const y_D)).const_smul c⁻¹)
  have hDcz_diff_at : ∀ u : Euc 2,
      DifferentiableAt ℝ ((chartAt Euc4 (discCoreMap4D D_cz.disc u)) ∘ discCoreMap4D D_cz.disc) u := fun u => by
    have hsm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_cz.disc) :=
      D_cz.disc.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp u
        hsm.contMDiffAt)).differentiableAt (by simp)
  have hψ_det_pos : ∀ q : Euc 2, 0 < LinearMap.det (fderiv ℝ ψ q).toLinearMap := fun q =>
    det_fderiv_affInv2D_pos y_D hc_pos q
  have hZ3a_sign : ∀ x₁ x₂ : Euc 2, ‖x₁ - y_D‖ < 1 / 4 * ρ₀ ^ 2 → ‖x₂ - y_D‖ < 1 / 4 * ρ₀ ^ 2 →
      discCoreMap4D D_cz.disc (ψ x₁) = discCoreMap4D D_cz.disc (ψ x₂) →
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x₁ x₂ =
        manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc) (discCoreMap4D D_cz.disc) (ψ x₁) (ψ x₂) := by
    intro x₁ x₂ hx₁ hx₂ hEq
    have hnh1 : discCoreMap4D D' =ᶠ[𝓝 x₁] (discCoreMap4D D_cz.disc) ∘ ψ := by
      filter_upwards [hZ3a_nhds x₁ (hx₁.trans hQuarterSq_lt_inner)] with q hq; rw [hq, hψ_eq]; rfl
    have hnh2 : discCoreMap4D D' =ᶠ[𝓝 x₂] (discCoreMap4D D_cz.disc) ∘ ψ := by
      filter_upwards [hZ3a_nhds x₂ (hx₂.trans hQuarterSq_lt_inner)] with q hq; rw [hq, hψ_eq]; rfl
    rw [manifoldTransverseSign4D_congr_nhds orient hnh1 hnh2]
    have h1 := manifoldTransverseSign4D_comp_diffeo_left orient
      (α := discCoreMap4D D_cz.disc) (β := discCoreMap4D D_cz.disc ∘ ψ) (h := ψ) (x := x₁) (y := x₂)
      (hDcz_diff_at (ψ x₁)) (hψ_diff x₁) (hψ_det_pos x₁).ne'
    have h2 := manifoldTransverseSign4D_comp_diffeo_right orient
      (α := discCoreMap4D D_cz.disc) (β := discCoreMap4D D_cz.disc) (h := ψ) (x := ψ x₁) (y := x₂)
      (by rw [hEq]; exact hDcz_diff_at (ψ x₂)) (hψ_diff x₂) (hψ_det_pos x₂).ne'
    rw [h1, h2, ite_eq_left (hψ_det_pos x₁), ite_eq_left (hψ_det_pos x₂), one_mul, one_mul]
  have hZ1_sign : ∀ x₁ x₂ : ClosedD2, x₁ ≠ x₂ → D.disc.core x₁ = D.disc.core x₂ →
      ρ₀ < ‖(x₁ : Euc 2) - y_D‖ → ρ₀ < ‖(x₂ : Euc 2) - y_D‖ →
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x₁.1 x₂.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x₁.1 x₂.1 := by
    intro x₁ x₂ hne hEq h1 h2
    obtain ⟨ho1, ho2⟩ := sub1E_cap_dp_in_openD2 D hne hEq
    exact manifoldTransverseSign4D_congr_nhds orient (hZ1_nhds x₁.1 ho1 h1) (hZ1_nhds x₂.1 ho2 h2)
  have hS1_fin : (orderedDPSet4D (discCoreMap4D D.disc)).Finite := by
    apply (hD_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
    rw [sub1E_core_eq_discCoreMap4D, sub1E_core_eq_discCoreMap4D]; exact hEq
  have hS2_fin : (orderedDPSet4D (discCoreMap4D D_cz.disc)).Finite := by
    apply (hDcz_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
    rw [sub1E_core_eq_discCoreMap4D, sub1E_core_eq_discCoreMap4D]; exact hEq
  let toDP : orderedDPSet4D (discCoreMap4D D.disc) ⊕ orderedDPSet4D (discCoreMap4D D_cz.disc) →
      orderedDPSet4D (discCoreMap4D D')
    | Sum.inl p => ⟨p.1, by
        rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D.disc.core ⟨u, hu⟩ = D.disc.core ⟨v, hv⟩ := by
          rw [sub1E_core_eq_discCoreMap4D, sub1E_core_eq_discCoreMap4D]; exact hEq
        have hu_gt : ρ₀ < ‖u - y_D‖ := by
          have hnotB : u ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), hEqC⟩, rfl⟩
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        have hv_gt : ρ₀ < ‖v - y_D‖ := by
          have hnotB : v ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb ⟨(⟨v, hv⟩, ⟨u, hu⟩), ⟨fun h => huv (congrArg Subtype.val h).symm, hEqC.symm⟩, rfl⟩
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        refine ⟨hu, hv, huv, ?_⟩
        rw [← sub1E_core_eq_discCoreMap4D D' ⟨u, hu⟩, ← sub1E_core_eq_discCoreMap4D D' ⟨v, hv⟩,
          hZ1_eq ⟨u, hu⟩ hu_gt.le, hZ1_eq ⟨v, hv⟩ hv_gt.le]; exact hEqC⟩
    | Sum.inr p => ⟨(ψ_inv p.1.1, ψ_inv p.1.2), by
        rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D_cz.disc.core ⟨u, hu⟩ = D_cz.disc.core ⟨v, hv⟩ := by
          rw [sub1E_core_eq_discCoreMap4D, sub1E_core_eq_discCoreMap4D]; exact hEq
        have hbd := hDcz_dp ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC
        have hx1_lt : ‖ψ_inv u - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by rw [hψinv_dist]; dsimp only [c]; nlinarith [hbd.1]
        have hx2_lt : ‖ψ_inv v - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by rw [hψinv_dist]; dsimp only [c]; nlinarith [hbd.2.1]
        have hx1_mem : ψ_inv u ∈ ClosedD2 := ball_subset_closedBall (hBall_open (by rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith))
        have hx2_mem : ψ_inv v ∈ ClosedD2 := ball_subset_closedBall (hBall_open (by rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith))
        refine ⟨hx1_mem, hx2_mem, fun h => huv (by have := congrArg ψ h; rwa [hψ_left, hψ_left] at this), ?_⟩
        rw [← sub1E_core_eq_discCoreMap4D D' ⟨ψ_inv u, hx1_mem⟩, ← sub1E_core_eq_discCoreMap4D D' ⟨ψ_inv v, hx2_mem⟩,
          hZ3a_eq ⟨ψ_inv u, hx1_mem⟩ (hx1_lt.trans hQuarterSq_lt_inner).le,
          hZ3a_eq ⟨ψ_inv v, hx2_mem⟩ (hx2_lt.trans hQuarterSq_lt_inner).le, hψ_eq, hψ_eq, hψ_left, hψ_left]; exact hEq⟩
  let ofDP (p : orderedDPSet4D (discCoreMap4D D')) :
      orderedDPSet4D (discCoreMap4D D.disc) ⊕ orderedDPSet4D (discCoreMap4D D_cz.disc) :=
    if h : ρ₀ ≤ ‖p.1.1 - y_D‖ then
      Sum.inl ⟨p.1, by
        rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D'.core ⟨u, hu⟩ = D'.core ⟨v, hv⟩ := by rw [sub1E_core_eq_discCoreMap4D, sub1E_core_eq_discCoreMap4D]; exact hEq
        rcases hDP_cases ⟨u, hu⟩ ⟨v, hv⟩ (fun h' => huv (congrArg Subtype.val h')) hEqC with ⟨_, _, hD⟩ | ⟨h1, _, _, _, _⟩
        · refine ⟨hu, hv, huv, ?_⟩; rw [← sub1E_core_eq_discCoreMap4D D.disc ⟨u, hu⟩, ← sub1E_core_eq_discCoreMap4D D.disc ⟨v, hv⟩]; exact hD
        · exfalso; dsimp only at h; nlinarith⟩
    else
      Sum.inr ⟨(ψ p.1.1, ψ p.1.2), by
        rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D'.core ⟨u, hu⟩ = D'.core ⟨v, hv⟩ := by rw [sub1E_core_eq_discCoreMap4D, sub1E_core_eq_discCoreMap4D]; exact hEq
        rcases hDP_cases ⟨u, hu⟩ ⟨v, hv⟩ (fun h' => huv (congrArg Subtype.val h')) hEqC with ⟨h1, _, _⟩ | ⟨_, _, hψ1, hψ2, hC⟩
        · exfalso; exact h h1.le
        · refine ⟨mem_closedBall_zero_iff.mpr (by linarith), mem_closedBall_zero_iff.mpr (by linarith),
            fun h' => huv (by have := congrArg ψ_inv h'; rwa [hψ_right, hψ_right] at this), hC⟩⟩
  let eDP : orderedDPSet4D (discCoreMap4D D.disc) ⊕ orderedDPSet4D (discCoreMap4D D_cz.disc) ≃
      orderedDPSet4D (discCoreMap4D D') :=
    { toFun := toDP, invFun := ofDP
      left_inv := fun s => by
        cases s with
        | inl p =>
          rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
          have hEqC : D.disc.core ⟨u, hu⟩ = D.disc.core ⟨v, hv⟩ := by rw [sub1E_core_eq_discCoreMap4D, sub1E_core_eq_discCoreMap4D]; exact hEq
          have hu_gt : ρ₀ < ‖u - y_D‖ := by
            have hnotB : u ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), hEqC⟩, rfl⟩
            rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
          simp only [toDP, ofDP, dite_eq_left hu_gt.le]
        | inr p =>
          rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
          have hEqC : D_cz.disc.core ⟨u, hu⟩ = D_cz.disc.core ⟨v, hv⟩ := by rw [sub1E_core_eq_discCoreMap4D, sub1E_core_eq_discCoreMap4D]; exact hEq
          have hbd := hDcz_dp ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC
          have hlt : ¬ ρ₀ ≤ ‖ψ_inv u - y_D‖ := by rw [hψinv_dist]; dsimp only [c]; nlinarith [hbd.1]
          simp only [toDP, ofDP, dite_eq_right hlt, hψ_left]
      right_inv := fun p => by
        rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        by_cases h : ρ₀ ≤ ‖u - y_D‖
        · simp only [ofDP, dite_eq_left h, toDP]
        · simp only [ofDP, dite_eq_right h, toDP, hψ_right] }
  have hS'_fin : (orderedDPSet4D (discCoreMap4D D')).Finite := by
    have := hS1_fin.to_subtype; have := hS2_fin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ eDP)
  have hD'_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite := by
    have hinj : Injective (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) :=
      fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    refine (hS'_fin.preimage hinj.injOn).subset ?_
    rintro ⟨a, c'⟩ ⟨hac, hEq⟩
    exact ⟨a.2, c'.2, fun h => hac (Subtype.ext h), by rw [← sub1E_core_eq_discCoreMap4D, ← sub1E_core_eq_discCoreMap4D]; exact hEq⟩
  have hBalEq : discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D.disc := by
    have hAdd := discSelfInterSignSum_eq_add_of_equiv_sum orient hS1_fin hS2_fin hS'_fin eDP
      (fun ⟨⟨u, v⟩, hu, hv, huv, hEq⟩ => by
        have hEqC : D.disc.core ⟨u, hu⟩ = D.disc.core ⟨v, hv⟩ := by rw [sub1E_core_eq_discCoreMap4D, sub1E_core_eq_discCoreMap4D]; exact hEq
        have hu_gt : ρ₀ < ‖u - y_D‖ := by
          have hnotB : u ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), hEqC⟩, rfl⟩
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        have hv_gt : ρ₀ < ‖v - y_D‖ := by
          have hnotB : v ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb ⟨(⟨v, hv⟩, ⟨u, hu⟩), ⟨fun h => huv (congrArg Subtype.val h).symm, hEqC.symm⟩, rfl⟩
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; exact hρ₀_lt_rdp.trans_le hnotB
        exact hZ1_sign ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC hu_gt hv_gt)
      (fun ⟨⟨u, v⟩, hu, hv, huv, hEq⟩ => by
        have hEqC : D_cz.disc.core ⟨u, hu⟩ = D_cz.disc.core ⟨v, hv⟩ := by rw [sub1E_core_eq_discCoreMap4D, sub1E_core_eq_discCoreMap4D]; exact hEq
        have hbd := hDcz_dp ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC
        have hx1_lt : ‖ψ_inv u - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by rw [hψinv_dist]; dsimp only [c]; nlinarith [hbd.1]
        have hx2_lt : ‖ψ_inv v - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by rw [hψinv_dist]; dsimp only [c]; nlinarith [hbd.2.1]
        change manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (ψ_inv u) (ψ_inv v) = _
        have hEq' : discCoreMap4D D_cz.disc (ψ (ψ_inv u)) = discCoreMap4D D_cz.disc (ψ (ψ_inv v)) := by rw [hψ_left, hψ_left]; exact hEq
        simpa [hψ_left] using hZ3a_sign (ψ_inv u) (ψ_inv v) hx1_lt hx2_lt hEq')
    change discSelfInterSignSum orient D' = discSelfInterSignSum orient D.disc
    rw [hAdd, hDcz_bal, add_zero]
  refine ⟨D_out, ρ₀, hρ₀_pos, hρ₀_le_max,
    hD'_open.trans (union_subset (union_subset (union_subset (union_subset
      hD_open_U hUtube_in_U) hContr_U) hMerid_U) (hVs0_sub_Vseam.trans hVseam_U)),
    hD'_col, ?_, hD'_fin, ?_, hBalEq, hZ1_eq, fun x hxO hxR => hZ1_nhds x.1 hxO hxR, ?_⟩
  · intro x y hne hEq
    rcases hDP_cases x y hne hEq with ⟨h1, h2, hD⟩ | ⟨h1, h2, hψ1, hψ2, hC⟩
    · rw [hZ1_sign x y hne hD h1 h2]; exact hD_sign x y hne hD
    · rw [hZ3a_sign x.1 y.1 h1 h2 hC]
      let u : ClosedD2 := ⟨ψ x.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
      let v : ClosedD2 := ⟨ψ y.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
      have huv : u ≠ v := fun h => hne (Subtype.ext (by
        have := congrArg ψ_inv (congrArg Subtype.val h); rwa [hψ_right, hψ_right] at this))
      exact (hDcz_dp u v huv (by rw [sub1E_core_eq_discCoreMap4D, sub1E_core_eq_discCoreMap4D]; exact hC)).2.2
  · intro x y z hxy hxz hyz hEq1 hEq2
    rcases hDP_cases x y hxy hEq1 with ⟨h1x, _, hD1⟩ | ⟨h1x, _, hψx, hψy, hC1⟩
    · rcases hDP_cases x z hxz hEq2 with ⟨_, _, hD2⟩ | ⟨h2x, _, _, _, _⟩
      · exact hD_nt x y z hxy hxz hyz hD1 hD2
      · nlinarith
    · rcases hDP_cases x z hxz hEq2 with ⟨h2x, _, _⟩ | ⟨_, _, _, hψz, hC2⟩
      · nlinarith
      · let ux : ClosedD2 := ⟨ψ x.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        let uy : ClosedD2 := ⟨ψ y.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        let uz : ClosedD2 := ⟨ψ z.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        have hne_fn : ∀ a b : ClosedD2, a ≠ b → ψ a.1 ≠ ψ b.1 := fun a b hab h =>
          hab (Subtype.ext (by have := congrArg ψ_inv h; rwa [hψ_right, hψ_right] at this))
        exact hDcz_nt ux uy uz
          (fun h => hne_fn x y hxy (congrArg Subtype.val h))
          (fun h => hne_fn x z hxz (congrArg Subtype.val h))
          (fun h => hne_fn y z hyz (congrArg Subtype.val h))
          (by rw [sub1E_core_eq_discCoreMap4D, sub1E_core_eq_discCoreMap4D]; exact hC1)
          (by rw [sub1E_core_eq_discCoreMap4D, sub1E_core_eq_discCoreMap4D]; exact hC2)
  · intro x hx
    by_cases h2 : 1 / 2 * ρ₀ ≤ ‖(x : Euc 2) - y_D‖
    · right
      have hU := hZ2_in_U x h2 hx
      refine ⟨⟨hUtube_in_F hU, fun ⟨uF, huF⟩ => hZ2_disj_F x uF h2 hx huF.symm⟩, hUtube_in_Usdiff hU⟩
    · left; exact hZ3_loc x (lt_of_not_ge h2)

end CoreLocalizedElim

/-! ## Section 4 — Planar Arc Avoiding Site Disks AND Round Guard Balls -/

section PlanarArcAvoidingBalls

/-- Smooth globally injective regular arc in `ball (0 : ℂ) 1 ∩ C.remainingPlane (closedDisk (3/4))`
avoiding BOTH `N` pairwise-disjoint round closed balls `closedBall (z_c q) r_z ⊆ ball 0 1 ∩ remainingPlane (closedDisk (3/4))`
AND any finite set `Z : Set ℂ`. -/
theorem p1bStep3_sub1E_planarArc_avoiding_sites_and_balls
    (C : HandleSites) {N : ℕ} (z_c : Fin N → ℂ) {r_z : ℝ} (hrz_pos : 0 < r_z)
    (hB_sub : ∀ q : Fin N, closedBall (z_c q) r_z ⊆ ball (0 : ℂ) 1 ∩ C.remainingPlane (closedDisk (3 / 4)))
    (hB_pw : Pairwise fun q₁ q₂ : Fin N => Disjoint (closedBall (z_c q₁) r_z) (closedBall (z_c q₂) r_z))
    {a b : ℂ} (hab : a ≠ b)
    (ha_ball : a ∈ ball (0 : ℂ) 1) (hb_ball : b ∈ ball (0 : ℂ) 1)
    (ha_rem : a ∈ C.remainingPlane (closedDisk (3 / 4)))
    (hb_rem : b ∈ C.remainingPlane (closedDisk (3 / 4)))
    (ha_nB : ∀ q : Fin N, a ∉ closedBall (z_c q) r_z)
    (hb_nB : ∀ q : Fin N, b ∉ closedBall (z_c q) r_z)
    {Z : Set ℂ} (hZ : Z.Finite) (haZ : a ∉ Z) (hbZ : b ∉ Z) :
    ∃ γ : ℝ → Euc2,
      ContDiff ℝ ∞ γ ∧ Injective γ ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
      γ 0 = complexToEuc2CLE_A8 a ∧ γ 1 = complexToEuc2CLE_A8 b ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        complexToEuc2CLE_A8.symm (γ t) ∈ ball (0 : ℂ) 1 ∧
        complexToEuc2CLE_A8.symm (γ t) ∈ C.remainingPlane (closedDisk (3 / 4)) ∧
        (∀ q : Fin N, complexToEuc2CLE_A8.symm (γ t) ∉ closedBall (z_c q) r_z) ∧
        complexToEuc2CLE_A8.symm (γ t) ∉ Z := by
  classical
  have : Fintype C.sites := C.finite.fintype
  let M_s : ℕ := Fintype.card C.sites
  let eSites : Fin M_s ≃ C.sites := (Fintype.equivFin C.sites).symm
  let D : Fin (M_s + N) → EmbeddedDisc2D := fun idx =>
    if h : idx.1 < M_s then
      EmbeddedDisc2D.ofRoundBall (complexToEuc2CLE_A8 (eSites ⟨idx.1, h⟩).1.center)
        (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (eSites ⟨idx.1, h⟩).1.radius_pos)
    else
      EmbeddedDisc2D.ofRoundBall (complexToEuc2CLE_A8 (z_c ⟨idx.1 - M_s, by omega⟩)) hrz_pos
  have hBall_iff : ∀ (c : ℂ) {rad : ℝ} (hrad : 0 < rad) (u : Euc2),
      u ∈ (EmbeddedDisc2D.ofRoundBall (complexToEuc2CLE_A8 c) hrad).disc ↔
        complexToEuc2CLE_A8.symm u ∈ closedBall c rad := by
    intro c rad hrad u
    rw [mem_closedBall, dist_eq_norm]
    constructor
    · rintro ⟨v, hv, rfl⟩
      dsimp only [EmbeddedDisc2D.ofRoundBall]
      rw [map_add, map_smul, complexToEuc2CLE_A8.symm_apply_apply, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hrad.le, complexToEuc2CLE_A8_symm_norm]
      nlinarith [mem_closedBall_zero_iff.mp hv]
    · intro hle
      let v : Euc2 := rad⁻¹ • (u - complexToEuc2CLE_A8 c)
      refine ⟨v, mem_closedBall_zero_iff.mpr ?_, ?_⟩
      · dsimp only [v]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrad.le), inv_mul_le_iff₀ hrad, mul_one]
        have h1 : ‖u - complexToEuc2CLE_A8 c‖ = ‖complexToEuc2CLE_A8.symm u - c‖ := by
          rw [← complexToEuc2CLE_A8_symm_norm, map_sub, complexToEuc2CLE_A8.symm_apply_apply]
        rwa [h1]
      · dsimp only [EmbeddedDisc2D.ofRoundBall, v]
        rw [smul_smul, mul_inv_cancel₀ hrad.ne', one_smul, add_sub_cancel]
  have hSite_iff : ∀ (r : Fin M_s) (u : Euc2),
      u ∈ (EmbeddedDisc2D.ofRoundBall (complexToEuc2CLE_A8 (eSites r).1.center)
          (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (eSites r).1.radius_pos)).disc ↔
        complexToEuc2CLE_A8.symm u ∈ (eSites r).1.parametrize '' closedDisk (3 / 4) := by
    intro r u
    rw [hBall_iff, ScaledDisk.mem_image_iff, closedDisk_mem, mem_closedBall, dist_eq_norm]
    let p := (eSites r).1
    have hinv : p.inverse.parametrize (complexToEuc2CLE_A8.symm u) =
        p.radius⁻¹ • (complexToEuc2CLE_A8.symm u - p.center) := by
      simp only [ScaledDisk.parametrize, ScaledDisk.inverse, smul_sub, neg_smul]; abel
    rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
      inv_mul_le_iff₀ p.radius_pos]
    constructor <;> intro h <;> linarith
  have hD_sub : ∀ idx : Fin (M_s + N), (D idx).disc ⊆ OpenD2 := fun idx u hu => by
    dsimp only [D] at hu
    split_ifs at hu with h
    · have hm := (hSite_iff ⟨idx.1, h⟩ u).mp hu
      have hdd : complexToEuc2CLE_A8.symm u ∈ (eSites ⟨idx.1, h⟩).1.doubleDisk :=
        ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith [closedDisk_mem.mp (ScaledDisk.mem_image_iff.mp hm)]))
      have hlt := C.norm_lt_one_on_doubleDisk (eSites ⟨idx.1, h⟩).2 hdd
      rw [complexToEuc2CLE_A8_symm_norm] at hlt; exact mem_ball_zero_iff.mpr hlt
    · have hm := (hBall_iff _ hrz_pos u).mp hu
      have hlt := mem_ball_zero_iff.mp (hB_sub ⟨idx.1 - M_s, by omega⟩ hm).1
      rw [complexToEuc2CLE_A8_symm_norm] at hlt; exact mem_ball_zero_iff.mpr hlt
  have hD_pw : Pairwise fun i₁ i₂ : Fin (M_s + N) => Disjoint (D i₁).disc (D i₂).disc := by
    intro i₁ i₂ hne; rw [Set.disjoint_left]; intro u hu₁ hu₂
    dsimp only [D] at hu₁ hu₂
    by_cases h1 : i₁.1 < M_s <;> by_cases h2 : i₂.1 < M_s
    · rw [dite_eq_left h1] at hu₁; rw [dite_eq_left h2] at hu₂
      have hm1 := (hSite_iff ⟨i₁.1, h1⟩ u).mp hu₁
      have hm2 := (hSite_iff ⟨i₂.1, h2⟩ u).mp hu₂
      have hd1 : complexToEuc2CLE_A8.symm u ∈ (eSites ⟨i₁.1, h1⟩).1.doubleDisk :=
        ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith [closedDisk_mem.mp (ScaledDisk.mem_image_iff.mp hm1)]))
      have hd2 : complexToEuc2CLE_A8.symm u ∈ (eSites ⟨i₂.1, h2⟩).1.doubleDisk :=
        ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith [closedDisk_mem.mp (ScaledDisk.mem_image_iff.mp hm2)]))
      have heq := eSites.injective (Subtype.ext (C.doubleDisk_eq (eSites ⟨i₁.1, h1⟩).2 (eSites ⟨i₂.1, h2⟩).2 hd1 hd2))
      exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
    · rw [dite_eq_left h1] at hu₁; rw [dite_eq_right h2] at hu₂
      have hm1 := (hSite_iff ⟨i₁.1, h1⟩ u).mp hu₁
      have hm2 := (hBall_iff _ hrz_pos u).mp hu₂
      exact C.remainingPlane_iff.mp (hB_sub ⟨i₂.1 - M_s, by omega⟩ hm2).2
        (eSites ⟨i₁.1, h1⟩).1 (eSites ⟨i₁.1, h1⟩).2 (ScaledDisk.mem_image_iff.mp hm1)
    · rw [dite_eq_right h1] at hu₁; rw [dite_eq_left h2] at hu₂
      have hm1 := (hBall_iff _ hrz_pos u).mp hu₁
      have hm2 := (hSite_iff ⟨i₂.1, h2⟩ u).mp hu₂
      exact C.remainingPlane_iff.mp (hB_sub ⟨i₁.1 - M_s, by omega⟩ hm1).2
        (eSites ⟨i₂.1, h2⟩).1 (eSites ⟨i₂.1, h2⟩).2 (ScaledDisk.mem_image_iff.mp hm2)
    · rw [dite_eq_right h1] at hu₁; rw [dite_eq_right h2] at hu₂
      have hm1 := (hBall_iff _ hrz_pos u).mp hu₁
      have hm2 := (hBall_iff _ hrz_pos u).mp hu₂
      have hne' : (⟨i₁.1 - M_s, by omega⟩ : Fin N) ≠ ⟨i₂.1 - M_s, by omega⟩ := fun h =>
        hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      exact Set.disjoint_left.mp (hB_pw hne') hm1 hm2
  have hD_ab : ∀ idx : Fin (M_s + N), complexToEuc2CLE_A8 a ∉ (D idx).disc ∧ complexToEuc2CLE_A8 b ∉ (D idx).disc := fun idx => by
    constructor <;> (intro hm; dsimp only [D] at hm; split_ifs at hm with h)
    · have h1 := (hSite_iff ⟨idx.1, h⟩ _).mp hm; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact C.remainingPlane_iff.mp ha_rem (eSites ⟨idx.1, h⟩).1 (eSites ⟨idx.1, h⟩).2 (ScaledDisk.mem_image_iff.mp h1)
    · have h1 := (hBall_iff _ hrz_pos _).mp hm; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact ha_nB ⟨idx.1 - M_s, by omega⟩ h1
    · have h1 := (hSite_iff ⟨idx.1, h⟩ _).mp hm; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact C.remainingPlane_iff.mp hb_rem (eSites ⟨idx.1, h⟩).1 (eSites ⟨idx.1, h⟩).2 (ScaledDisk.mem_image_iff.mp h1)
    · have h1 := (hBall_iff _ hrz_pos _).mp hm; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact hb_nB ⟨idx.1 - M_s, by omega⟩ h1
  let Z' : Set Euc2 := complexToEuc2CLE_A8 '' (Z \ ((⋃ p ∈ C.sites, p.parametrize '' closedDisk (3 / 4)) ∪
    ⋃ q : Fin N, closedBall (z_c q) r_z))
  have hZ'_fin : Z'.Finite := (hZ.subset sdiff_subset).image _
  have hD_Z : ∀ idx : Fin (M_s + N), Disjoint (D idx).disc Z' := fun idx => by
    rw [Set.disjoint_left]; rintro u hu ⟨z, ⟨_, hz_out⟩, rfl⟩
    dsimp only [D] at hu; split_ifs at hu with h
    · have h1 := (hSite_iff ⟨idx.1, h⟩ _).mp hu; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact hz_out (Or.inl (mem_iUnion₂.mpr ⟨(eSites ⟨idx.1, h⟩).1, (eSites ⟨idx.1, h⟩).2, h1⟩))
    · have h1 := (hBall_iff _ hrz_pos _).mp hu; rw [complexToEuc2CLE_A8.symm_apply_apply] at h1
      exact hz_out (Or.inr (mem_iUnion.mpr ⟨⟨idx.1 - M_s, by omega⟩, h1⟩))
  obtain ⟨Ψ, y_arc, δ, hδ_pos, hΨ_cd, hΨi_cd, _, hΨa, hΨb, hΨrect⟩ :=
    exists_arc_avoiding_disjoint_closedDiscs_openD2 (complexToEuc2CLE_A8 a) (complexToEuc2CLE_A8 b)
      (fun h => hab (complexToEuc2CLE_A8.injective h))
      (mem_ball_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm]; exact mem_ball_zero_iff.mp ha_ball))
      (mem_ball_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm]; exact mem_ball_zero_iff.mp hb_ball))
      hZ'_fin (fun ⟨z, ⟨hzZ, _⟩, he⟩ => haZ (complexToEuc2CLE_A8.injective he ▸ hzZ))
      (fun ⟨z, ⟨hzZ, _⟩, he⟩ => hbZ (complexToEuc2CLE_A8.injective he ▸ hzZ))
      D hD_sub hD_pw hD_ab hD_Z
  let line : ℝ → Euc2 := fun t => WithLp.toLp 2 ![-(1 / 4 : ℝ) + (1 / 2 : ℝ) * t, y_arc]
  have hline_cd : ContDiff ℝ ∞ line :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.add (contDiff_const.mul contDiff_id)
      · exact contDiff_const)
  have hline_hd (t : ℝ) : HasDerivAt line (WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) t := by
    have h1 : HasDerivAt (fun r : ℝ => ![-(1 / 4 : ℝ) + (1 / 2 : ℝ) * r, y_arc]) ![(1 / 2 : ℝ), 0] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · convert (hasDerivAt_const t (-(1 / 4 : ℝ))).add ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)) using 1
        · funext r; rfl
        · simp
      · exact hasDerivAt_const t y_arc
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t h1
  let γ : ℝ → Euc2 := Ψ ∘ line
  have hΨ_bij (x : Euc2) : Function.Bijective (fderiv ℝ Ψ x) := by
    have hfd : (fderiv ℝ Ψ.symm (Ψ x)).comp (fderiv ℝ Ψ x) = ContinuousLinearMap.id ℝ Euc2 := by
      rw [← fderiv_comp x (hΨi_cd.differentiable (by simp) _) (hΨ_cd.differentiable (by simp) _),
        show (Ψ.symm : Euc2 → Euc2) ∘ Ψ = id from funext Ψ.symm_apply_apply, fderiv_id]
    have hi : Injective (fderiv ℝ Ψ x) := fun u v he => by
      have := congrArg (fun f : Euc2 →L[ℝ] Euc2 => f u) hfd
      have h2 := congrArg (fun f : Euc2 →L[ℝ] Euc2 => f v) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h2
      rw [← this, ← h2, he]
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨γ, hΨ_cd.comp hline_cd, Ψ.injective.comp (fun t₁ t₂ h => by
    have h0 := congrArg (fun u : Euc2 => u 0) h; simp [line] at h0; linarith),
    fun t => by
      have hhd := (hΨ_cd.differentiable (by simp) (line t)).hasFDerivAt.comp_hasDerivAt t (hline_hd t)
      rw [hhd.deriv]; intro h0
      have hv0 : (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc2) = 0 :=
        (hΨ_bij (line t)).1 (h0.trans (map_zero _).symm)
      have := congrArg (fun u : Euc2 => u 0) hv0; simp at this,
    by dsimp [γ, line]; convert hΨa using 2; ext i; fin_cases i <;> simp,
    by dsimp [γ, line]; convert hΨb using 2; ext i; fin_cases i <;> simp; norm_num,
    fun t ht => ?_⟩
  have hrect := hΨrect (line t)
    (by change |-(1 / 4 : ℝ) + 1 / 2 * t| ≤ 1 / 4 + δ; rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
    (by change |y_arc - y_arc| ≤ δ; simp [hδ_pos.le])
  have hball : complexToEuc2CLE_A8.symm (γ t) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, complexToEuc2CLE_A8_symm_norm]; exact mem_ball_zero_iff.mp hrect.1
  have hrem : complexToEuc2CLE_A8.symm (γ t) ∈ C.remainingPlane (closedDisk (3 / 4)) := by
    rw [C.remainingPlane_iff]; intro p hp hmem
    let r : Fin M_s := eSites.symm ⟨p, hp⟩
    let idx : Fin (M_s + N) := ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_right _ _)⟩
    have hnot := hrect.2.2 idx
    apply hnot; dsimp only [D]; rw [dite_eq_left r.2, hSite_iff r]
    have heq : (eSites r).1 = p := congrArg Subtype.val (eSites.apply_symm_apply ⟨p, hp⟩)
    rw [heq]; exact ScaledDisk.mem_image_iff.mpr hmem
  have hnB : ∀ q : Fin N, complexToEuc2CLE_A8.symm (γ t) ∉ closedBall (z_c q) r_z := by
    intro q hm
    let idx : Fin (M_s + N) := ⟨M_s + q.1, by omega⟩
    have hnot := hrect.2.2 idx
    apply hnot; dsimp only [D]; rw [dite_eq_right (by omega : ¬ M_s + q.1 < M_s), hBall_iff _ hrz_pos]
    have hq : (⟨M_s + q.1 - M_s, by omega⟩ : Fin N) = q := Fin.ext (by simp)
    rwa [hq]
  refine ⟨hball, hrem, hnB, fun hZmem => hrect.2.1 ⟨complexToEuc2CLE_A8.symm (γ t), ⟨hZmem, ?_⟩,
    complexToEuc2CLE_A8.apply_symm_apply _⟩⟩
  rintro (h1 | h2)
  · rcases mem_iUnion₂.mp h1 with ⟨p, hp, hm⟩
    exact C.remainingPlane_iff.mp hrem p hp (ScaledDisk.mem_image_iff.mp hm)
  · rcases mem_iUnion.mp h2 with ⟨q, hq⟩
    exact hnB q hq

end PlanarArcAvoidingBalls

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_sub1E_restore_collar_germ
#print axioms Poincare4DModern.Core.p1bStep3_sub1E_outletDisk_compressNormal_open_and_bdy
#print axioms Poincare4DModern.Core.p1bStep3_sub1E_eliminate_crossing_coreLoc
#print axioms Poincare4DModern.Core.p1bStep3_sub1E_planarArc_avoiding_sites_and_balls
