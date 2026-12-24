import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_01_ClosersAndAudit
import Submission.P4D.Poincare4DModern.DiffTop.Smooth4DApproximation

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `v5_canon` Geometric Closer — Module 02A: Euclidean Clifford Radial Push-Out & Model Thickening Geometry
(`BKKPR15_16Stage4_SwarmTorusV5Geom_02A_PolarPushOut4D`)

Builds the pure closed-form Euclidean 4D radial push-out engine around `CliffordTorus 1` (zero ODEs,
zero `atan2` branch cuts, exact ray-direction preservation) and exact model thickening geometry:

1. **`v5geom_eulerStep_is_diffeo` & `v5geom_iterate_diffeo`**: Any compactly supported `C^∞` vector
   field `V : Euc4 → Euc4` generates a global `C^∞` diffeomorphism `z ↦ z + c • V z` (and all its
   iterates) for small `|c| ≤ c₀`.
2. **`exists_clifford_radial_pushOut_diffeo4D`**: Iterated exact radial Euler step around
   `CliffordTorus 1` (`cliffRhoSq z = (‖z₁‖ - 1)² + (‖z₂‖ - 1)²`) preserving `cliffDirPair`
   identically, monotone in `cliffRhoSq`, supported inside `{ρ_min/2 < cliffRho < cliffR0 + δ}`,
   fixing `CliffordTorus 1` and `U_punc` pointwise, and pushing every point with `cliffRho ≥ ρ_min`
   and `cliffDirPair z ∈ K_T` strictly outside `{cliffRhoSq ≤ 2 / 64²}`.
3. **`swarmModelMeridianB_cliffRhoSq_gt`, `swarmModelStage_thickening_norms`, `swarmModelPuncture_norms_and_dir`,
   & `cliffRhoSq_le_mem_stage_union_puncture`**: Exact characterization `{cliffRhoSq ≤ 2 / 64²} = D_thick ∪ puncture`
   and strict outwardness of `swarmModelMeridianB` on all of `OpenD2`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Geom

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: General Compactly-Supported Euler-Step Diffeomorphism in `Euc4` -/

section EulerStepDiffeo

/-- Any compactly supported `C^∞` vector field `V : Euc4 → Euc4` produces a global `C^∞`
diffeomorphism `z ↦ z + c • V z` for all sufficiently small `|c| ≤ c₀`. -/
theorem v5geom_eulerStep_is_diffeo
    (V : Euc4 → Euc4) (hV_cd : ContDiff ℝ ∞ V)
    {R : ℝ} (_hR : 0 < R) (hV_supp : ∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) R → V z = 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, |c| ≤ c₀ →
      let g : Euc4 → Euc4 := fun z => z + c • V z
      ContDiff ℝ ∞ g ∧ Function.Bijective g ∧
        (∀ z : Euc4, Function.Bijective (fderiv ℝ g z)) := by
  have hfd_cont : Continuous (fderiv ℝ V) := hV_cd.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Euc4) R).exists_bound_of_continuousOn hfd_cont.continuousOn
  let M : ℝ := max 1 B
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm_le : ∀ z : Euc4, ‖fderiv ℝ V z‖ ≤ M := fun z => by
    by_cases hz : z ∈ Metric.closedBall (0 : Euc4) R
    · exact (hB z hz).trans (le_max_right _ _)
    · have hopen : IsOpen (Metric.closedBall (0 : Euc4) R)ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hev : V =ᶠ[𝓝 z] fun _ => (0 : Euc4) :=
        Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw =>
          hV_supp w fun hb => hw (Metric.ball_subset_closedBall hb)
      rw [hev.fderiv_eq, fderiv_const_apply (0 : Euc4)]; simp [hM_pos.le]
  refine ⟨1 / (2 * M), by positivity, fun c hc => ?_⟩
  have hcd_g : ContDiff ℝ ∞ (fun z : Euc4 => z + c • V z) :=
    contDiff_id.add (hV_cd.const_smul c)
  have hlip : ∀ z₁ z₂ : Euc4, ‖c • V z₁ - c • V z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := V) (s := Set.univ) (C := M)
      (fun x _ => hV_cd.differentiable (by simp) x)
      (fun x _ => hnorm_le x) convex_univ (mem_univ z₂) (mem_univ z₁)
    have h1 : |c| * ‖V z₁ - V z₂‖ ≤ (1 / (2 * M)) * (M * ‖z₁ - z₂‖) :=
      mul_le_mul hc hmv (norm_nonneg _) (by positivity)
    have h2 : (1 / (2 * M)) * (M * ‖z₁ - z₂‖) = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
      field_simp [hM_pos.ne']
    linarith only [h1, h2]
  have hinj : Function.Injective (fun z : Euc4 => z + c • V z) := by
    intro z₁ z₂ hEq
    have hsub : z₁ - z₂ = c • V z₂ - c • V z₁ :=
      sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hEq)
    have hn : ‖z₁ - z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
      calc ‖z₁ - z₂‖ = ‖c • V z₂ - c • V z₁‖ := by rw [hsub]
        _ ≤ (1 / 2 : ℝ) * ‖z₂ - z₁‖ := hlip z₂ z₁
        _ = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by rw [norm_sub_rev]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hn, norm_nonneg (z₁ - z₂)]))
  have hsurj : Function.Surjective (fun z : Euc4 => z + c • V z) := by
    intro y
    let T : Euc4 → Euc4 := fun z => y - c • V z
    have hT_contr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
      refine ⟨show (1 / 2 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_⟩
      change dist (y - c • V z₁) (y - c • V z₂) ≤ (1 / 2 : ℝ) * dist z₁ z₂
      rw [dist_eq_norm, dist_eq_norm, show (y - c • V z₁) - (y - c • V z₂) = c • V z₂ - c • V z₁ by abel]
      exact (hlip z₂ z₁).trans (by rw [norm_sub_rev])
    obtain ⟨z, hz_fix, -, -⟩ := hT_contr.exists_fixedPoint 0 (by simp)
    refine ⟨z, ?_⟩
    have h1 : y - c • V z = z := hz_fix
    have h2 := congrArg (fun w => w + c • V z) h1
    simpa [sub_add_cancel] using h2.symm
  have hfd_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ (fun w : Euc4 => w + c • V w) z) := by
    intro z
    have hV_diff : HasFDerivAt V (fderiv ℝ V z) z := (hV_cd.differentiable (by simp) z).hasFDerivAt
    have hfd_eq : fderiv ℝ (fun w : Euc4 => w + c • V w) z =
        ContinuousLinearMap.id ℝ Euc4 + c • fderiv ℝ V z :=
      ((hasFDerivAt_id z).add (hV_diff.const_smul c)).fderiv
    have hfd_inj : Function.Injective (fderiv ℝ (fun w : Euc4 => w + c • V w) z) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [hfd_eq] at hv
      simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply] at hv
      have hneg : v = -(c • fderiv ℝ V z v) := eq_neg_of_add_eq_zero_left hv
      have hbd : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
        calc ‖v‖ = ‖-(c • fderiv ℝ V z v)‖ := by conv_lhs => rw [hneg]
          _ = |c| * ‖fderiv ℝ V z v‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
          _ ≤ (1 / (2 * M)) * (M * ‖v‖) := by
              refine mul_le_mul hc ((fderiv ℝ V z).le_opNorm v |>.trans
                (mul_le_mul_of_nonneg_right (hnorm_le z) (norm_nonneg v))) (norm_nonneg _) (by positivity)
          _ = (1 / 2 : ℝ) * ‖v‖ := by field_simp [hM_pos.ne']
      exact norm_eq_zero.mp (by linarith only [hbd, norm_nonneg v])
    exact ⟨hfd_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hfd_inj⟩
  exact ⟨hcd_g, ⟨hinj, hsurj⟩, hfd_bij⟩

/-- Any iterate `g^[N]` of a global `C^∞` diffeomorphism `g : Euc4 → Euc4` is again a global `C^∞`
diffeomorphism fixing every point fixed by `g`. -/
lemma v5geom_iterate_diffeo (g : Euc4 → Euc4)
    (hg_cd : ContDiff ℝ ∞ g) (hg_bij : Function.Bijective g)
    (hg_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ g z)) (N : ℕ) :
    ContDiff ℝ ∞ (g^[N]) ∧ Function.Bijective (g^[N]) ∧
      (∀ z : Euc4, Function.Bijective (fderiv ℝ (g^[N]) z)) ∧
      (∀ z : Euc4, g z = z → g^[N] z = z) := by
  induction N with
  | zero =>
    refine ⟨contDiff_id, Function.bijective_id, fun z => ?_, fun _ _ => rfl⟩
    rw [show (g^[0]) = id from rfl, fderiv_id]; exact Function.bijective_id
  | succ n ih =>
    obtain ⟨hcd, hbij, hfd, hfix⟩ := ih
    rw [Function.iterate_succ]
    refine ⟨hcd.comp hg_cd, hbij.comp hg_bij, fun z => ?_, fun z hz => by simp [hz, hfix z hz]⟩
    rw [fderiv_comp z (hcd.differentiable (by simp) _) (hg_cd.differentiable (by simp) _)]
    exact (hfd (g z)).comp (hg_fd z)

end EulerStepDiffeo

/-! ## Section 2: Clifford Polar Coordinates & Exact Radial Push-Out Diffeomorphism -/

section CliffordPolarRadialPushOut

/-- Squared radial distance from `CliffordTorus 1` in `(‖z₁‖, ‖z₂‖)`-space. -/
def cliffRhoSq (z : Euc4) : ℝ :=
  (‖euc4FstCLM z‖ - 1) ^ 2 + (‖euc4SndCLM z‖ - 1) ^ 2

/-- Radius `√2 / 64` of `swarmModelStage.toThickened.thickening` around `CliffordTorus 1`. -/
def cliffR0 : ℝ := Real.sqrt 2 / 64

lemma cliffR0_pos : 0 < cliffR0 := by unfold cliffR0; positivity

lemma cliffR0_sq : cliffR0 ^ 2 = 2 / 64 ^ 2 := by
  unfold cliffR0; rw [div_pow, Real.sq_sqrt (by norm_num)]

lemma cliffR0_lt_16 : cliffR0 < 1 / 16 := by
  have h : cliffR0 ^ 2 < (1 / 16 : ℝ) ^ 2 := by rw [cliffR0_sq]; norm_num
  nlinarith [cliffR0_pos]

lemma cliffRhoSq_nonneg (z : Euc4) : 0 ≤ cliffRhoSq z := by unfold cliffRhoSq; positivity

lemma continuous_cliffRhoSq : Continuous cliffRhoSq :=
  ((euc4FstCLM.continuous.norm.sub continuous_const).pow 2).add
    ((euc4SndCLM.continuous.norm.sub continuous_const).pow 2)

/-- Unit-direction pair `(z₁ / ‖z₁‖, z₂ / ‖z₂‖) ∈ Euc4` on `{z₁ ≠ 0 ∧ z₂ ≠ 0}`. -/
def cliffDirPair (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z)

lemma cliffDirPair_smul_unit {u₁ u₂ : Euc 2} {r₁ r₂ : ℝ}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    cliffDirPair (euc2ProdToEuc4 (r₁ • u₁, r₂ • u₂)) = euc2ProdToEuc4 (u₁, u₂) := by
  unfold cliffDirPair
  have h1 : euc4FstCLM (euc2ProdToEuc4 (r₁ • u₁, r₂ • u₂)) = r₁ • u₁ := by
    simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have h2 : euc4SndCLM (euc2ProdToEuc4 (r₁ • u₁, r₂ • u₂)) = r₂ • u₂ := by
    simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [h1, h2, norm_smul, norm_smul, hu₁, hu₂, mul_one, mul_one,
    Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂.le,
    smul_smul, smul_smul, inv_mul_cancel₀ hr₁.ne', inv_mul_cancel₀ hr₂.ne', one_smul, one_smul]

lemma eq_of_cliffDirPair_and_norms {z w : Euc4}
    (h1z : euc4FstCLM z ≠ 0) (h2z : euc4SndCLM z ≠ 0)
    (hdir : cliffDirPair z = cliffDirPair w)
    (hn1 : ‖euc4FstCLM z‖ = ‖euc4FstCLM w‖) (hn2 : ‖euc4SndCLM z‖ = ‖euc4SndCLM w‖) :
    z = w := by
  have hf : ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z = ‖euc4FstCLM w‖⁻¹ • euc4FstCLM w := by
    have := congrArg euc4FstCLM hdir
    simpa [cliffDirPair, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  have hs : ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z = ‖euc4SndCLM w‖⁻¹ • euc4SndCLM w := by
    have := congrArg euc4SndCLM hdir
    simpa [cliffDirPair, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  have h1 : euc4FstCLM z = euc4FstCLM w := by
    have hpos : ‖euc4FstCLM z‖ ≠ 0 := norm_ne_zero_iff.mpr h1z
    rw [← hn1] at hf
    have := congrArg (fun v => ‖euc4FstCLM z‖ • v) hf
    simpa [smul_smul, mul_inv_cancel₀ hpos] using this
  have h2 : euc4SndCLM z = euc4SndCLM w := by
    have hpos : ‖euc4SndCLM z‖ ≠ 0 := norm_ne_zero_iff.mpr h2z
    rw [← hn2] at hs
    have := congrArg (fun v => ‖euc4SndCLM z‖ • v) hs
    simpa [smul_smul, mul_inv_cancel₀ hpos] using this
  calc z = euc2ProdToEuc4 (euc4ToEuc2Prod z) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    _ = euc2ProdToEuc4 (euc4ToEuc2Prod w) := by congr 1; exact Prod.ext h1 h2
    _ = w := euc2ProdToEuc4_euc4ToEuc2Prod w

lemma cliffRhoSq_lt_bounds {z : Euc4} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (hz : cliffRhoSq z ≤ r ^ 2) :
    1 - r ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 + r ∧
    1 - r ≤ ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ ≤ 1 + r ∧
    z ∈ Metric.ball (0 : Euc4) 2 := by
  unfold cliffRhoSq at hz
  have h1sq : (‖euc4FstCLM z‖ - 1) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (‖euc4SndCLM z‖ - 1)]
  have h2sq : (‖euc4SndCLM z‖ - 1) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (‖euc4FstCLM z‖ - 1)]
  have h1a : |‖euc4FstCLM z‖ - 1| ≤ r := by
    nlinarith [abs_nonneg (‖euc4FstCLM z‖ - 1), sq_abs (‖euc4FstCLM z‖ - 1)]
  have h2a : |‖euc4SndCLM z‖ - 1| ≤ r := by
    nlinarith [abs_nonneg (‖euc4SndCLM z‖ - 1), sq_abs (‖euc4SndCLM z‖ - 1)]
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1a
  obtain ⟨h2l, h2u⟩ := abs_le.mp h2a
  have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have : ‖z‖ ^ 2 < 2 ^ 2 := by nlinarith [norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
  nlinarith [norm_nonneg z]

lemma contDiffAt_cliffRhoSq {z : Euc4} (h1 : euc4FstCLM z ≠ 0) (h2 : euc4SndCLM z ≠ 0) :
    ContDiffAt ℝ ∞ cliffRhoSq z := by
  have hn1 : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4FstCLM w‖) z :=
    euc4FstCLM.contDiff.contDiffAt.norm ℝ h1
  have hn2 : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4SndCLM w‖) z :=
    euc4SndCLM.contDiff.contDiffAt.norm ℝ h2
  exact ((hn1.sub contDiffAt_const).pow 2).add ((hn2.sub contDiffAt_const).pow 2)

lemma contDiffAt_cliffDirPair {z : Euc4} (h1 : euc4FstCLM z ≠ 0) (h2 : euc4SndCLM z ≠ 0) :
    ContDiffAt ℝ ∞ cliffDirPair z := by
  have hn1 : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4FstCLM w‖) z :=
    euc4FstCLM.contDiff.contDiffAt.norm ℝ h1
  have hn2 : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4SndCLM w‖) z :=
    euc4SndCLM.contDiff.contDiffAt.norm ℝ h2
  exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
    (((hn1.inv (norm_ne_zero_iff.mpr h1)).smul euc4FstCLM.contDiff.contDiffAt).prodMk
     ((hn2.inv (norm_ne_zero_iff.mpr h2)).smul euc4SndCLM.contDiff.contDiffAt))

lemma continuousOn_cliffDirPair :
    ContinuousOn cliffDirPair {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0} := fun _ hz =>
  (contDiffAt_cliffDirPair hz.1 hz.2).continuousAt.continuousWithinAt

/-- 1D `C^∞` plateau bump `= 1` on `[b, c]` and `= 0` on `(-∞, a] ∪ [d, ∞)` (for `a < b ≤ c < d`). -/
def v5geomBump1D (a b c d x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a) / (b - a)) * Real.smoothTransition ((d - x) / (d - c))

lemma contDiff_v5geomBump1D (a b c d : ℝ) : ContDiff ℝ ∞ (v5geomBump1D a b c d) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

lemma v5geomBump1D_bounds (a b c d x : ℝ) :
    0 ≤ v5geomBump1D a b c d x ∧ v5geomBump1D a b c d x ≤ 1 := by
  unfold v5geomBump1D
  have h1 := Real.smoothTransition.nonneg ((x - a) / (b - a))
  have h2 := Real.smoothTransition.le_one ((x - a) / (b - a))
  have h3 := Real.smoothTransition.nonneg ((d - x) / (d - c))
  have h4 := Real.smoothTransition.le_one ((d - x) / (d - c))
  exact ⟨mul_nonneg h1 h3, by nlinarith⟩

lemma v5geomBump1D_eq_one {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hbx : b ≤ x) (hxc : x ≤ c) : v5geomBump1D a b c d x = 1 := by
  unfold v5geomBump1D
  rw [Real.smoothTransition.one_of_one_le (by rw [one_le_div (by linarith)]; linarith),
    Real.smoothTransition.one_of_one_le (by rw [one_le_div (by linarith)]; linarith), mul_one]

lemma v5geomBump1D_eq_zero_of_le {a b c d x : ℝ} (hab : a < b) (hxa : x ≤ a) :
    v5geomBump1D a b c d x = 0 := by
  unfold v5geomBump1D
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    zero_mul]

lemma v5geomBump1D_eq_zero_of_ge {a b c d x : ℝ} (hcd : c < d) (hdx : d ≤ x) :
    v5geomBump1D a b c d x = 0 := by
  unfold v5geomBump1D
  have h0 : Real.smoothTransition ((d - x) / (d - c)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [h0, mul_zero]

/-- Exact radial push-out vector field around `CliffordTorus 1`. -/
def cliffRadField (χ_rad : ℝ → ℝ) (χ_dir : Euc4 → ℝ) (z : Euc4) : Euc4 :=
  (χ_rad (cliffRhoSq z) * χ_dir (cliffDirPair z)) •
    euc2ProdToEuc4
      (((‖euc4FstCLM z‖ - 1) * ‖euc4FstCLM z‖⁻¹) • euc4FstCLM z,
       ((‖euc4SndCLM z‖ - 1) * ‖euc4SndCLM z‖⁻¹) • euc4SndCLM z)

lemma contDiff_cliffRadField {χ_rad : ℝ → ℝ} {χ_dir : Euc4 → ℝ}
    (hχr : ContDiff ℝ ∞ χ_rad) (hχd : ContDiff ℝ ∞ χ_dir)
    {r_lo r_hi : ℝ} (_hlo0 : 0 < r_lo) (hhi0 : 0 < r_hi) (hhi : r_hi ≤ 1 / 4)
    (hsupp_lo : ∀ t : ℝ, t ≤ r_lo ^ 2 → χ_rad t = 0)
    (hsupp_hi : ∀ t : ℝ, r_hi ^ 2 ≤ t → χ_rad t = 0) :
    ContDiff ℝ ∞ (cliffRadField χ_rad χ_dir) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : cliffRhoSq z < r_lo ^ 2 ∨ r_hi ^ 2 < cliffRhoSq z
  · have hopen : IsOpen {w : Euc4 | cliffRhoSq w < r_lo ^ 2 ∨ r_hi ^ 2 < cliffRhoSq w} :=
      (isOpen_lt continuous_cliffRhoSq continuous_const).union
        (isOpen_lt continuous_const continuous_cliffRhoSq)
    have hev : cliffRadField χ_rad χ_dir =ᶠ[𝓝 z] fun _ => (0 : Euc4) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => by
        unfold cliffRadField
        rcases hw with h1 | h2
        · rw [hsupp_lo _ h1.le, zero_mul, zero_smul]
        · rw [hsupp_hi _ h2.le, zero_mul, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hz
    have hbd := cliffRhoSq_lt_bounds hhi0.le hhi hz.2
    have h1 : euc4FstCLM z ≠ 0 := norm_pos_iff.mp (by linarith [hbd.1])
    have h2 : euc4SndCLM z ≠ 0 := norm_pos_iff.mp (by linarith [hbd.2.2.1])
    have hn1 : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4FstCLM w‖) z :=
      euc4FstCLM.contDiff.contDiffAt.norm ℝ h1
    have hn2 : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4SndCLM w‖) z :=
      euc4SndCLM.contDiff.contDiffAt.norm ℝ h2
    have hsc : ContDiffAt ℝ ∞ (fun w : Euc4 => χ_rad (cliffRhoSq w) * χ_dir (cliffDirPair w)) z :=
      (hχr.contDiffAt.comp z (contDiffAt_cliffRhoSq h1 h2)).mul
        (hχd.contDiffAt.comp z (contDiffAt_cliffDirPair h1 h2))
    have hvec : ContDiffAt ℝ ∞ (fun w : Euc4 =>
        euc2ProdToEuc4 (((‖euc4FstCLM w‖ - 1) * ‖euc4FstCLM w‖⁻¹) • euc4FstCLM w,
          ((‖euc4SndCLM w‖ - 1) * ‖euc4SndCLM w‖⁻¹) • euc4SndCLM w)) z :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
        ((((hn1.sub contDiffAt_const).mul (hn1.inv (norm_ne_zero_iff.mpr h1))).smul
            euc4FstCLM.contDiff.contDiffAt).prodMk
         (((hn2.sub contDiffAt_const).mul (hn2.inv (norm_ne_zero_iff.mpr h2))).smul
            euc4SndCLM.contDiff.contDiffAt))
    exact hsc.smul hvec

/-- Exact algebraic invariants of ONE radial Euler step `z ↦ z + c • cliffRadField χ_rad χ_dir z`. -/
lemma cliffRadStep_invariants {χ_rad : ℝ → ℝ} {χ_dir : Euc4 → ℝ}
    {r_lo r_hi c : ℝ} (hlo0 : 0 < r_lo) (hhi0 : 0 < r_hi) (hhi : r_hi ≤ 1 / 4)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4)
    (hχr_bd : ∀ t, 0 ≤ χ_rad t ∧ χ_rad t ≤ 1)
    (hχd_bd : ∀ w, 0 ≤ χ_dir w ∧ χ_dir w ≤ 1)
    (hsupp_lo : ∀ t : ℝ, t ≤ r_lo ^ 2 → χ_rad t = 0)
    (hsupp_hi : ∀ t : ℝ, r_hi ^ 2 ≤ t → χ_rad t = 0)
    (z : Euc4) :
    let s := χ_rad (cliffRhoSq z) * χ_dir (cliffDirPair z)
    let z' := z + c • cliffRadField χ_rad χ_dir z
    (s = 0 → z' = z) ∧
    (0 < s → cliffRhoSq z' = (1 + c * s) ^ 2 * cliffRhoSq z ∧ cliffDirPair z' = cliffDirPair z) ∧
    cliffRhoSq z ≤ cliffRhoSq z' := by
  intro s z'
  have hs0 : 0 ≤ s := mul_nonneg (hχr_bd (cliffRhoSq z)).1 (hχd_bd (cliffDirPair z)).1
  have hs1 : s ≤ 1 := by
    nlinarith [(hχr_bd (cliffRhoSq z)).1, (hχr_bd (cliffRhoSq z)).2,
      (hχd_bd (cliffDirPair z)).1, (hχd_bd (cliffDirPair z)).2]
  have hzero : s = 0 → z' = z := fun h => by
    dsimp only [z', cliffRadField]; change z + c • (s • _) = z; rw [h, zero_smul, smul_zero, add_zero]
  have hpos : 0 < s → cliffRhoSq z' = (1 + c * s) ^ 2 * cliffRhoSq z ∧ cliffDirPair z' = cliffDirPair z := by
    intro hsp
    have hr_lo : r_lo ^ 2 < cliffRhoSq z := by
      by_contra h; push Not at h
      have : s = 0 := by dsimp only [s]; rw [hsupp_lo _ h, zero_mul]
      linarith
    have hr_hi : cliffRhoSq z < r_hi ^ 2 := by
      by_contra h; push Not at h
      have : s = 0 := by dsimp only [s]; rw [hsupp_hi _ h, zero_mul]
      linarith
    have hbd := cliffRhoSq_lt_bounds hhi0.le hhi hr_hi.le
    have hR1 : 0 < ‖euc4FstCLM z‖ := by linarith [hbd.1]
    have hR2 : 0 < ‖euc4SndCLM z‖ := by linarith [hbd.2.2.1]
    have hcs_le : c * s ≤ 1 / 4 := by nlinarith
    have hcs_nn : 0 ≤ c * s := mul_nonneg hc0 hs0
    have hfac1_pos : 0 < 1 + c * s * ((‖euc4FstCLM z‖ - 1) * ‖euc4FstCLM z‖⁻¹) := by
      have hdiv : -1 / 3 ≤ (‖euc4FstCLM z‖ - 1) * ‖euc4FstCLM z‖⁻¹ := by
        rw [le_mul_inv_iff₀ hR1]; linarith [hbd.1]
      nlinarith
    have hfac2_pos : 0 < 1 + c * s * ((‖euc4SndCLM z‖ - 1) * ‖euc4SndCLM z‖⁻¹) := by
      have hdiv : -1 / 3 ≤ (‖euc4SndCLM z‖ - 1) * ‖euc4SndCLM z‖⁻¹ := by
        rw [le_mul_inv_iff₀ hR2]; linarith [hbd.2.2.1]
      nlinarith
    have hz'1 : euc4FstCLM z' =
        (1 + c * s * ((‖euc4FstCLM z‖ - 1) * ‖euc4FstCLM z‖⁻¹)) • euc4FstCLM z := by
      dsimp only [z', cliffRadField]
      rw [map_add, map_smul, map_smul]
      change euc4FstCLM z + c • (s • ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1)) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, smul_smul, add_smul, one_smul]
    have hz'2 : euc4SndCLM z' =
        (1 + c * s * ((‖euc4SndCLM z‖ - 1) * ‖euc4SndCLM z‖⁻¹)) • euc4SndCLM z := by
      dsimp only [z', cliffRadField]
      rw [map_add, map_smul, map_smul]
      change euc4SndCLM z + c • (s • ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2)) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, smul_smul, add_smul, one_smul]
    have hR1' : ‖euc4FstCLM z'‖ = 1 + (1 + c * s) * (‖euc4FstCLM z‖ - 1) := by
      rw [hz'1, norm_smul, Real.norm_of_nonneg hfac1_pos.le]
      field_simp [hR1.ne']; ring
    have hR2' : ‖euc4SndCLM z'‖ = 1 + (1 + c * s) * (‖euc4SndCLM z‖ - 1) := by
      rw [hz'2, norm_smul, Real.norm_of_nonneg hfac2_pos.le]
      field_simp [hR2.ne']; ring
    refine ⟨?_, ?_⟩
    · unfold cliffRhoSq; rw [hR1', hR2']; ring
    · have hd1 : ‖euc4FstCLM z'‖⁻¹ • euc4FstCLM z' = ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z := by
        rw [hz'1, norm_smul, Real.norm_of_nonneg hfac1_pos.le, mul_inv, smul_smul]
        congr 1
        rw [mul_right_comm, inv_mul_cancel₀ hfac1_pos.ne', one_mul]
      have hd2 : ‖euc4SndCLM z'‖⁻¹ • euc4SndCLM z' = ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z := by
        rw [hz'2, norm_smul, Real.norm_of_nonneg hfac2_pos.le, mul_inv, smul_smul]
        congr 1
        rw [mul_right_comm, inv_mul_cancel₀ hfac2_pos.ne', one_mul]
      unfold cliffDirPair; rw [hd1, hd2]
  refine ⟨hzero, hpos, ?_⟩
  rcases eq_or_lt_of_le hs0 with h0 | hsp
  · rw [hzero h0.symm]
  · rw [(hpos hsp).1]
    have hcs_nn : 0 ≤ c * s := mul_nonneg hc0 hs0
    have hge1 : (1 : ℝ) ≤ (1 + c * s) ^ 2 := by nlinarith
    nlinarith [cliffRhoSq_nonneg z]

/-- **Pure 1D Clifford Radial Push-Out Diffeomorphism (`exists_clifford_radial_pushOut_diffeo4D`)**:
Constructs a global `C^∞` diffeomorphism `Ψ : Euc4 → Euc4` supported inside
`{ρ_min/2 < cliffRho < cliffR0 + δ} ⊆ Metric.ball 0 2`, fixing `CliffordTorus 1` and `U_punc`
pointwise, monotone in `cliffRhoSq`, and pushing every point with `ρ_min ≤ cliffRho` and
`cliffDirPair z ∈ K_T` strictly outside `{cliffRhoSq ≤ 2 / 64²}`! -/
theorem exists_clifford_radial_pushOut_diffeo4D
    {ρ_min δ : ℝ} (hρ0 : 0 < ρ_min) (hρlt : ρ_min < cliffR0)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16)
    {K_T U_T U_punc : Set Euc4} (hKT_cpt : IsCompact K_T)
    (hUT_open : IsOpen U_T) (hKT_sub : K_T ⊆ U_T) (hU_disj : Disjoint U_T U_punc) :
    ∃ Ψ : Euc4 → Euc4,
      ContDiff ℝ ∞ Ψ ∧ Function.Bijective Ψ ∧ (∀ z : Euc4, Function.Bijective (fderiv ℝ Ψ z)) ∧
      (∀ z : Euc4, (cliffR0 + δ) ^ 2 ≤ cliffRhoSq z → Ψ z = z) ∧
      (∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) 2 → Ψ z = z) ∧
      (∀ z : Euc4, cliffRhoSq z ≤ (ρ_min / 2) ^ 2 → Ψ z = z) ∧
      (∀ z : Euc4, cliffDirPair z ∈ U_punc → Ψ z = z) ∧
      (∀ z : Euc4, cliffRhoSq z ≤ cliffRhoSq (Ψ z)) ∧
      (∀ z : Euc4, ρ_min ^ 2 ≤ cliffRhoSq z → cliffDirPair z ∈ K_T →
        cliffR0 ^ 2 < cliffRhoSq (Ψ z)) := by
  obtain ⟨χ_dir, hχd_cd, hχd_bd, hχd_one, hχd_zero⟩ :=
    exists_smooth_cutoff_between_compact_open hKT_cpt hUT_open hKT_sub
  let r_lo : ℝ := ρ_min / 2
  let r_hi : ℝ := cliffR0 + δ
  let r_mid : ℝ := cliffR0 + δ / 2
  have hlo0 : 0 < r_lo := half_pos hρ0
  have hhi0 : 0 < r_hi := by dsimp only [r_hi]; linarith [cliffR0_pos]
  have hhi_le : r_hi ≤ 1 / 4 := by dsimp only [r_hi]; linarith [cliffR0_lt_16]
  have hlo_sq : r_lo ^ 2 < ρ_min ^ 2 := by dsimp only [r_lo]; nlinarith
  have hmid_sq : r_mid ^ 2 < r_hi ^ 2 := by dsimp only [r_mid, r_hi]; nlinarith [cliffR0_pos]
  let χ_rad : ℝ → ℝ := v5geomBump1D (r_lo ^ 2) (ρ_min ^ 2) (r_mid ^ 2) (r_hi ^ 2)
  have hχr_cd : ContDiff ℝ ∞ χ_rad := contDiff_v5geomBump1D _ _ _ _
  have hχr_bd : ∀ t, 0 ≤ χ_rad t ∧ χ_rad t ≤ 1 := fun t => v5geomBump1D_bounds _ _ _ _ t
  have hsupp_lo : ∀ t, t ≤ r_lo ^ 2 → χ_rad t = 0 := fun _ h => v5geomBump1D_eq_zero_of_le hlo_sq h
  have hsupp_hi : ∀ t, r_hi ^ 2 ≤ t → χ_rad t = 0 := fun _ h => v5geomBump1D_eq_zero_of_ge hmid_sq h
  let V : Euc4 → Euc4 := cliffRadField χ_rad χ_dir
  have hV_cd : ContDiff ℝ ∞ V := contDiff_cliffRadField hχr_cd hχd_cd hlo0 hhi0 hhi_le hsupp_lo hsupp_hi
  have hV_supp : ∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) 2 → V z = 0 := fun z hz => by
    have hge : r_hi ^ 2 ≤ cliffRhoSq z := by
      by_contra hlt; push Not at hlt
      exact hz (cliffRhoSq_lt_bounds hhi0.le hhi_le hlt.le).2.2.2.2
    unfold V cliffRadField; rw [hsupp_hi _ hge, zero_mul, zero_smul]
  obtain ⟨c₀, hc0_pos, hc0_diffeo⟩ := v5geom_eulerStep_is_diffeo V hV_cd (by norm_num : (0 : ℝ) < 2) hV_supp
  let c : ℝ := min c₀ (1 / 4)
  have hc_pos : 0 < c := lt_min hc0_pos (by norm_num)
  have hc_le4 : c ≤ 1 / 4 := min_le_right _ _
  have hc_abs : |c| ≤ c₀ := by rw [abs_of_pos hc_pos]; exact min_le_left _ _
  obtain ⟨hg_cd, hg_bij, hg_fd⟩ := hc0_diffeo c hc_abs
  let g : Euc4 → Euc4 := fun z => z + c • V z
  have hstep := fun z => cliffRadStep_invariants hlo0 hhi0 hhi_le hc_pos.le hc_le4 hχr_bd hχd_bd hsupp_lo hsupp_hi z
  obtain ⟨N, hN⟩ : ∃ N : ℕ, cliffR0 ^ 2 < (1 + c) ^ N * ρ_min ^ 2 := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (cliffR0 ^ 2 / ρ_min ^ 2) (by linarith : (1 : ℝ) < 1 + c)
    exact ⟨N, (div_lt_iff₀ (sq_pos_of_pos hρ0)).mp hN⟩
  obtain ⟨hΨ_cd, hΨ_bij, hΨ_fd, hΨ_fix⟩ := v5geom_iterate_diffeo g hg_cd hg_bij hg_fd N
  have hmono : ∀ n : ℕ, ∀ z : Euc4, cliffRhoSq z ≤ cliffRhoSq (g^[n] z) := by
    intro n; induction n with
    | zero => intro z; exact le_rfl
    | succ k ih =>
      intro z; rw [Function.iterate_succ_apply']
      exact (ih z).trans (hstep (g^[k] z)).2.2
  have hgrow : ∀ n : ℕ, ∀ z : Euc4, ρ_min ^ 2 ≤ cliffRhoSq z → cliffDirPair z ∈ K_T →
      cliffR0 ^ 2 < cliffRhoSq (g^[n] z) ∨
      ((1 + c) ^ n * ρ_min ^ 2 ≤ cliffRhoSq (g^[n] z) ∧ cliffDirPair (g^[n] z) ∈ K_T) := by
    intro n; induction n with
    | zero => intro z hρ hT; right; simpa using ⟨hρ, hT⟩
    | succ k ih =>
      intro z hρ hT
      rcases ih z hρ hT with hdone | ⟨hgk, hTk⟩
      · left; rw [Function.iterate_succ_apply']; exact hdone.trans_le (hstep _).2.2
      · rw [Function.iterate_succ_apply']
        set w := g^[k] z
        by_cases hgt : cliffR0 ^ 2 < cliffRhoSq w
        · left; exact hgt.trans_le (hstep w).2.2
        · push Not at hgt
          have hw_lo : ρ_min ^ 2 ≤ cliffRhoSq w := hρ.trans (hmono k z)
          have hw_hi : cliffRhoSq w ≤ r_mid ^ 2 := hgt.trans (by dsimp only [r_mid]; nlinarith [cliffR0_pos])
          have hs_eq : χ_rad (cliffRhoSq w) * χ_dir (cliffDirPair w) = 1 := by
            dsimp only [χ_rad]
            rw [v5geomBump1D_eq_one hlo_sq hmid_sq hw_lo hw_hi, hχd_one _ hTk, mul_one]
          have hst := (hstep w).2.1 (by rw [hs_eq]; exact zero_lt_one)
          rw [hs_eq, mul_one] at hst
          right
          refine ⟨?_, by rw [hst.2]; exact hTk⟩
          rw [hst.1, pow_succ', mul_assoc]
          have h1c : (1 + c) ≤ (1 + c) ^ 2 := by nlinarith
          have hpow_nn : 0 ≤ (1 + c) ^ k * ρ_min ^ 2 := by positivity
          calc (1 + c) * ((1 + c) ^ k * ρ_min ^ 2)
              ≤ (1 + c) ^ 2 * ((1 + c) ^ k * ρ_min ^ 2) := mul_le_mul_of_nonneg_right h1c hpow_nn
            _ ≤ (1 + c) ^ 2 * cliffRhoSq w := mul_le_mul_of_nonneg_left hgk (by positivity)
  refine ⟨g^[N], hΨ_cd, hΨ_bij, hΨ_fd, ?_, ?_, ?_, ?_, hmono N, ?_⟩
  · intro z hz; exact hΨ_fix z ((hstep z).1 (by rw [hsupp_hi _ hz, zero_mul]))
  · intro z hz; exact hΨ_fix z (by dsimp only [g]; rw [hV_supp z hz, smul_zero, add_zero])
  · intro z hz; exact hΨ_fix z ((hstep z).1 (by rw [hsupp_lo _ hz, zero_mul]))
  · intro z hz; exact hΨ_fix z ((hstep z).1 (by rw [hχd_zero _ (Set.disjoint_right.mp hU_disj hz), mul_zero]))
  · intro z hρ hT
    rcases hgrow N z hρ hT with hgt | ⟨hge, _⟩
    · exact hgt
    · linarith

end CliffordPolarRadialPushOut

/-! ## Section 3: Exact Thickening Characterization & Meridian-B Outwardness -/

section MeridianBOutwardAndThickening

/-- Exact `(R₁, R₂)` norms on `swarmModelMeridianB.framing`. -/
lemma swarmModelMeridianB_norms (p : StandardHandle) :
    ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ =
      1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 ∧
    ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ =
      (1 - (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) * ‖(p.1 : Euc 2)‖ := by
  have hc := Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8)
  have hs := Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8)
  have hp1 : 0 ≤ 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
    linarith [(abs_le.mp hc).2, (abs_le.mp hs).2]
  have hp2 : 0 ≤ 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
    linarith [(abs_le.mp hc).2, (abs_le.mp hs).1]
  have hrot : ‖rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  constructor
  · change ‖euc4FstCLM (swarmMeridianBExt (handleToEuc4 p))‖ = _
    unfold swarmMeridianBExt
    have h1 : euc4FstCLM (euc2ProdToEuc4
        ((1 - (Real.cos ((euc4SndCLM (handleToEuc4 p)) 1 / 8) +
            Real.sin ((euc4SndCLM (handleToEuc4 p)) 1 / 8)) / 64) •
          rotAngle2D (swarmShiftAngle ((euc4SndCLM (handleToEuc4 p)) 0 / 8)) torusBaseE0,
         (1 - (Real.cos ((euc4SndCLM (handleToEuc4 p)) 1 / 8) -
            Real.sin ((euc4SndCLM (handleToEuc4 p)) 1 / 8)) / 64) •
          swarmDiskShift2D (-euc4FstCLM (handleToEuc4 p)))) =
        (1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) •
          rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0 := by
      simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1, norm_smul, Real.norm_of_nonneg hp1, hrot, mul_one]
  · change ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 p))‖ = _
    unfold swarmMeridianBExt
    have h2 : euc4SndCLM (euc2ProdToEuc4
        ((1 - (Real.cos ((euc4SndCLM (handleToEuc4 p)) 1 / 8) +
            Real.sin ((euc4SndCLM (handleToEuc4 p)) 1 / 8)) / 64) •
          rotAngle2D (swarmShiftAngle ((euc4SndCLM (handleToEuc4 p)) 0 / 8)) torusBaseE0,
         (1 - (Real.cos ((euc4SndCLM (handleToEuc4 p)) 1 / 8) -
            Real.sin ((euc4SndCLM (handleToEuc4 p)) 1 / 8)) / 64) •
          swarmDiskShift2D (-euc4FstCLM (handleToEuc4 p)))) =
        (1 - (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) •
          swarmDiskShift2D (-p.1.1) := by
      simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h2, norm_smul, Real.norm_of_nonneg hp2, norm_swarmDiskShift2D, norm_neg]

/-- **Strict Outwardness of `swarmModelMeridianB`**: for EVERY `p` with `p.1 ∈ OpenD2` (and ALL
`p.2 ∈ ClosedD2`), `2 / 64² < cliffRhoSq (swarmModelMeridianB.framing p)`! -/
lemma swarmModelMeridianB_cliffRhoSq_gt {p : StandardHandle} (hp : (p.1 : Euc 2) ∈ OpenD2) :
    2 / 64 ^ 2 < cliffRhoSq (swarmModelMeridianB.framing p) := by
  obtain ⟨hn1, hn2⟩ := swarmModelMeridianB_norms p
  set β := (p.2 : Euc 2) 1 / 8
  have hβ : |β| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp p.2.2)
    dsimp only [β]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hsin_le := (abs_le.mp (Real.abs_sin_le_abs.trans hβ)).2
  have hcos_ge : 1 - β ^ 2 / 2 ≤ Real.cos β := Real.one_sub_sq_div_two_le_cos
  have hβ2 : β ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
  have hsub_pos : 0 < Real.cos β - Real.sin β := by linarith
  have hfac_pos : 0 < 1 - (Real.cos β - Real.sin β) / 64 := by
    have := (abs_le.mp (Real.abs_cos_le_one β)).2
    have := (abs_le.mp (Real.abs_sin_le_one β)).1; linarith
  have hu_lt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp
  have hR2_lt : ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ < 1 - (Real.cos β - Real.sin β) / 64 := by
    rw [hn2]; nlinarith
  have hcs := Real.cos_sq_add_sin_sq β
  unfold cliffRhoSq; rw [hn1]
  have h1 : ((1 - (Real.cos β + Real.sin β) / 64) - 1) ^ 2 + ((Real.cos β - Real.sin β) / 64) ^ 2 =
      2 / 64 ^ 2 := by
    have : ((1 - (Real.cos β + Real.sin β) / 64) - 1) ^ 2 + ((Real.cos β - Real.sin β) / 64) ^ 2 =
        2 * (Real.cos β ^ 2 + Real.sin β ^ 2) / 64 ^ 2 := by ring
    rw [this, hcs, mul_one]
  have h2 : ((Real.cos β - Real.sin β) / 64) ^ 2 < (‖euc4SndCLM (swarmModelMeridianB.framing p)‖ - 1) ^ 2 := by
    nlinarith
  linarith

/-- On `{‖u‖ ≤ 3 / 5}`, `swarmModelMeridianB` lies far outside `D_thick` (`1 / 10 < cliffRhoSq`). -/
lemma swarmModelMeridianB_cliffRhoSq_inner_gt {p : StandardHandle} (hp : ‖(p.1 : Euc 2)‖ ≤ 3 / 5) :
    (1 / 10 : ℝ) < cliffRhoSq (swarmModelMeridianB.framing p) := by
  obtain ⟨_, hn2⟩ := swarmModelMeridianB_norms p
  set β := (p.2 : Euc 2) 1 / 8
  have hβ : |β| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp p.2.2)
    dsimp only [β]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hsin_le := (abs_le.mp (Real.abs_sin_le_abs.trans hβ)).2
  have hcos_ge : 1 - β ^ 2 / 2 ≤ Real.cos β := Real.one_sub_sq_div_two_le_cos
  have hβ2 : β ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
  have hR2_le : ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ ≤ 3 / 5 := by
    rw [hn2]; nlinarith [norm_nonneg (p.1 : Euc 2)]
  unfold cliffRhoSq
  nlinarith [sq_nonneg (‖euc4FstCLM (swarmModelMeridianB.framing p)‖ - 1)]

/-- Every point of `swarmModelStage.toThickened.thickening` has exact normal-parameterization norms
`(1 + (v 0 + v 1)/64, 1 + (v 0 - v 1)/64)` for some `v ∈ ClosedD2`, hence `cliffRhoSq z ≤ 2 / 64²`. -/
lemma swarmModelStage_thickening_norms {z : Euc4}
    (hz : z ∈ swarmModelStage.toThickened.thickening) :
    ∃ v : ClosedD2,
      ‖euc4FstCLM z‖ = 1 + ((v : Euc 2) 0 + (v : Euc 2) 1) / 64 ∧
      ‖euc4SndCLM z‖ = 1 + ((v : Euc 2) 0 - (v : Euc 2) 1) / 64 := by
  rcases hz with ⟨z₀, hz₀, rfl⟩
  rw [a4ModelStage.thickening_eq] at hz₀
  have hpn := swarmPsiShift_norms z₀
  rcases hz₀ with ⟨_, ⟨q, hq, rfl⟩, rfl⟩ | hU
  · have hq1_le : ‖(q.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
    have hq1_ge : (1 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
      have h0 := hq (0 : Fin 1)
      have hc : punctureCenter 1 (0 : Fin 1) = 0 := by ext i; fin_cases i <;> simp [punctureCenter]
      have hr : punctureRadius 1 = 1 / 16 := by unfold punctureRadius; norm_num
      simpa [hc, hr] using h0
    have hv := mem_closedBall_zero_iff.mp q.2.2
    have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.2 : Euc 2) 0).trans hv)
    have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.2 : Euc 2) 1).trans hv)
    let invq := EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (q.1 : Euc 2)
    have hinv_norm : ‖invq‖ = (1 / 64 : ℝ) / ‖(q.1 : Euc 2)‖ := by
      dsimp only [invq]
      have h := EuclideanGeometry.dist_inversion_center (0 : Euc2) (q.1 : Euc 2) (1 / 8 : ℝ)
      rw [dist_zero_right, dist_zero_right, show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num] at h
      exact h
    have hinv_le : ‖invq‖ ≤ 1 / 4 := by rw [hinv_norm, div_le_iff₀ (by linarith)]; linarith
    have hi0 : |invq 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 0).trans (by linarith)
    have hi1 : |invq 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 1).trans (by linarith)
    have hbm : a4ModelStage.baseMap (handleToEuc4 q) =
        euc2ProdToEuc4
          ((1 + ((q.2 : Euc 2) 0 + (q.2 : Euc 2) 1) / 64) • (-(chordS1 (invq 0))),
           (1 + ((q.2 : Euc 2) 0 - (q.2 : Euc 2) 1) / 64) • (-(chordS1 (invq 1)))) := by
      have hraw : a4ModelStage.baseMap (handleToEuc4 q) =
          a4CliffordTwist (torusChordMap (euc2ProdToEuc4 (invq, q.2.1))) := by
        change a4CliffordTwist (torusChordMap (euc2ProdToEuc4
          (EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (euc4FstCLM (euc2ProdToEuc4 (q.1.1, q.2.1))),
           euc4SndCLM (euc2ProdToEuc4 (q.1.1, q.2.1))))) = _
        simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      rw [hraw]; unfold torusChordMap
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact a4CliffordTwist_torusThickMap (norm_chordS1 hi0) (norm_chordS1 hi1)
        (abs_lt.mpr ⟨by linarith [hv0.1], by linarith [hv0.2]⟩)
        (abs_lt.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩)
    refine ⟨q.2, ?_, ?_⟩
    · change ‖euc4FstCLM (swarmPsiShift (a4ModelStage.baseMap (handleToEuc4 q)))‖ = _
      rw [hpn.1, hbm]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, norm_chordS1 hi0, mul_one,
        Real.norm_of_nonneg (by linarith [hv0.1, hv1.1])]
    · change ‖euc4SndCLM (swarmPsiShift (a4ModelStage.baseMap (handleToEuc4 q)))‖ = _
      rw [hpn.2, hbm]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, norm_chordS1 hi1, mul_one,
        Real.norm_of_nonneg (by linarith [hv0.1, hv1.2])]
  · rcases mem_iUnion.mp hU with ⟨_, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, _⟩, rfl⟩, rfl⟩
    have hv := mem_closedBall_zero_iff.mp v.2
    have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 0).trans hv)
    have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 1).trans hv)
    have hθ1 : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ1 : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have htw := a4CliffordTwist_torusThickMap hθ1 hφ1
      (abs_lt.mpr ⟨by linarith [hv0.1], by linarith [hv0.2]⟩)
      (abs_lt.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩)
    refine ⟨v, ?_, ?_⟩
    · change ‖euc4FstCLM (swarmPsiShift _)‖ = _
      rw [hpn.1]; change ‖euc4FstCLM (a4CliffordTwist (torusThickMap θ.1 φ.1 v.1))‖ = _
      rw [htw]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, hθ1, mul_one,
        Real.norm_of_nonneg (by linarith [hv0.1, hv1.1])]
    · change ‖euc4SndCLM (swarmPsiShift _)‖ = _
      rw [hpn.2]; change ‖euc4SndCLM (a4CliffordTwist (torusThickMap θ.1 φ.1 v.1))‖ = _
      rw [htw]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, hφ1, mul_one,
        Real.norm_of_nonneg (by linarith [hv0.1, hv1.2])]

lemma swarmModelStage_thickening_cliffRhoSq_le {z : Euc4}
    (hz : z ∈ swarmModelStage.toThickened.thickening) : cliffRhoSq z ≤ 2 / 64 ^ 2 := by
  obtain ⟨v, hn1, hn2⟩ := swarmModelStage_thickening_norms hz
  have hvsq : (v : Euc 2) 0 ^ 2 + (v : Euc 2) 1 ^ 2 ≤ 1 := by
    have h := EuclideanSpace.norm_sq_eq (v : Euc 2); rw [Fin.sum_univ_two] at h
    have hv := mem_closedBall_zero_iff.mp v.2
    simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith [norm_nonneg (v : Euc 2)]
  unfold cliffRhoSq; rw [hn1, hn2]; nlinarith

/-- Exact norms and `p.2`-independent `cliffDirPair` of `swarmModelPuncture.framing p`. -/
lemma swarmModelPuncture_norms_and_dir (p : StandardHandle) :
    ‖euc4FstCLM (swarmModelPuncture.framing p)‖ = 1 + ((p.2 : Euc 2) 0 + (p.2 : Euc 2) 1) / 64 ∧
    ‖euc4SndCLM (swarmModelPuncture.framing p)‖ = 1 + ((p.2 : Euc 2) 0 - (p.2 : Euc 2) 1) / 64 ∧
    cliffDirPair (swarmModelPuncture.framing p) =
      euc2ProdToEuc4
        (swarmAngleShift2D (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 0))),
         swarmAngleShift2D (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 1)))) := by
  have hu := mem_closedBall_zero_iff.mp p.1.2
  have hv := mem_closedBall_zero_iff.mp p.2.2
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans hv)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans hv)
  have hq0 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 0| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hu
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hq1 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 1| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 1).trans hu
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hu2 : ‖(p.1 : Euc 2)‖ ^ 2 ≤ 2 := by nlinarith [hu, norm_nonneg (p.1 : Euc 2)]
  have hv2 : ‖(p.2 : Euc 2)‖ ^ 2 ≤ 3 := by nlinarith [hv, norm_nonneg (p.2 : Euc 2)]
  have hr1 : 0 < 1 + ((p.2 : Euc 2) 0 + (p.2 : Euc 2) 1) / 64 := by linarith [hv0.1, hv1.1]
  have hr2 : 0 < 1 + ((p.2 : Euc 2) 0 - (p.2 : Euc 2) 1) / 64 := by linarith [hv0.1, hv1.2]
  have hfp : swarmModelPuncture.framing p =
      euc2ProdToEuc4
        ((1 + ((p.2 : Euc 2) 0 + (p.2 : Euc 2) 1) / 64) •
            swarmAngleShift2D (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 0))),
         (1 + ((p.2 : Euc 2) 0 - (p.2 : Euc 2) 1) / 64) •
            swarmAngleShift2D (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 1)))) := by
    change swarmModelPunctureExt (handleToEuc4 p) = _
    rw [swarmModelPunctureExt_eq_a4]
    have ha4 : a4ModelPuncture.framing p = euc2ProdToEuc4
        ((1 + ((p.2 : Euc 2) 0 + (p.2 : Euc 2) 1) / 64) • (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 0))),
         (1 + ((p.2 : Euc 2) 0 - (p.2 : Euc 2) 1) / 64) • (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 1)))) := by
      have ha4e : a4ModelPuncture.framing p = a4ModelPunctureExt (handleToEuc4 p) := rfl
      rw [ha4e, a4ModelPunctureExt_eq_twist p]
      unfold torusChordMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
      exact a4CliffordTwist_torusThickMap (norm_chordS1 hq0) (norm_chordS1 hq1)
        (abs_lt.mpr ⟨by linarith [hv0.1], by linarith [hv0.2]⟩)
        (abs_lt.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩)
    rw [ha4]; unfold swarmPsiShift
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [swarmAngleShift2D_smul_pos hr1, swarmAngleShift2D_smul_pos hr2]
  have hu1 : ‖swarmAngleShift2D (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 0)))‖ = 1 := by
    rw [norm_swarmAngleShift2D, norm_neg, norm_chordS1 hq0]
  have hu2' : ‖swarmAngleShift2D (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 1)))‖ = 1 := by
    rw [norm_swarmAngleShift2D, norm_neg, norm_chordS1 hq1]
  rw [hfp]
  refine ⟨?_, ?_, cliffDirPair_smul_unit hu1 hu2' hr1 hr2⟩
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, hu1, mul_one, Real.norm_of_nonneg hr1.le]
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, hu2', mul_one, Real.norm_of_nonneg hr2.le]

/-- Every point `w : Euc4` with `cliffRhoSq w ≤ cliffR0²` lies in
`swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing`! -/
lemma cliffRhoSq_le_mem_stage_union_puncture {w : Euc4} (hw : cliffRhoSq w ≤ cliffR0 ^ 2) :
    w ∈ swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing := by
  have hbd := cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hw
  set R1 := ‖euc4FstCLM w‖
  set R2 := ‖euc4SndCLM w‖
  have hR1 : 0 < R1 := by linarith [cliffR0_lt_16]
  have hR2 : 0 < R2 := by linarith [cliffR0_lt_16]
  obtain ⟨u₁, _, hu₁⟩ := swarmAngleShift2D_surjOn (norm_pos_iff.mp hR1)
  obtain ⟨u₂, _, hu₂⟩ := swarmAngleShift2D_surjOn (norm_pos_iff.mp hR2)
  have hnu1 : ‖u₁‖ = R1 := by rw [← norm_swarmAngleShift2D u₁, hu₁]
  have hnu2 : ‖u₂‖ = R2 := by rw [← norm_swarmAngleShift2D u₂, hu₂]
  let θ : Euc 2 := -(R1⁻¹ • u₁)
  let φ : Euc 2 := -(R2⁻¹ • u₂)
  have hθ : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR1.le), hnu1,
      inv_mul_cancel₀ hR1.ne']
  have hφ : ‖φ‖ = 1 := by
    dsimp only [φ]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR2.le), hnu2,
      inv_mul_cancel₀ hR2.ne']
  let v : Euc 2 := WithLp.toLp 2 ![32 * (R1 + R2 - 2), 32 * (R1 - R2)]
  have hv_le : ‖v‖ ≤ 1 := by
    have hsq : ‖v‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      rw [cliffR0_sq] at hw; unfold cliffRhoSq at hw; nlinarith
    nlinarith [norm_nonneg v]
  have hv0 : |v 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le).trans_lt (by norm_num)
  have hv1 : |v 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le).trans_lt (by norm_num)
  have hEq : swarmPsiShift (a4CliffordTwist (torusThickMap θ φ v)) = w := by
    rw [a4CliffordTwist_torusThickMap hθ hφ hv0 hv1]
    have h1 : (1 + (v 0 + v 1) / 64) • (-θ) = u₁ := by
      have hsc : 1 + (v 0 + v 1) / 64 = R1 := by simp [v]; ring
      rw [hsc]; dsimp only [θ]; rw [neg_neg, smul_smul, mul_inv_cancel₀ hR1.ne', one_smul]
    have h2 : (1 + (v 0 - v 1) / 64) • (-φ) = u₂ := by
      have hsc : 1 + (v 0 - v 1) / 64 = R2 := by simp [v]; ring
      rw [hsc]; dsimp only [φ]; rw [neg_neg, smul_smul, mul_inv_cancel₀ hR2.ne', one_smul]
    rw [h1, h2]; unfold swarmPsiShift
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hu₁, hu₂]
    exact euc2ProdToEuc4_euc4ToEuc2Prod w
  rw [← hEq]
  by_cases h16 : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2
  · left
    rw [swarmModelStage.thickening_eq]; right
    refine mem_iUnion.mpr ⟨swarmModelIdx0, torusThickMap θ φ v, ?_, rfl⟩
    exact ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
      ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩), ⟨h16, trivial⟩, rfl⟩
  · push Not at h16
    have hgt_neg1 : ∀ u : Euc 2, ‖u‖ = 1 → ‖u - torusBaseE0‖ ^ 2 < 1 / 16 → -1 < u 0 := by
      intro u hu hd
      have hcoord : |(u - torusBaseE0) 0| ≤ ‖u - torusBaseE0‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
      have hnorm : ‖u - torusBaseE0‖ < 1 / 4 := by nlinarith [norm_nonneg (u - torusBaseE0)]
      have hl := (abs_lt.mp (hcoord.trans_lt hnorm)).1
      change -(1 / 4 : ℝ) < u 0 - 1 at hl; linarith
    have hθ0 : -1 < θ 0 := hgt_neg1 θ hθ (by nlinarith [sq_nonneg ‖φ - torusBaseE0‖])
    have hφ0 : -1 < φ 0 := hgt_neg1 φ hφ (by nlinarith [sq_nonneg ‖θ - torusBaseE0‖])
    have hchord_sq : ∀ u : Euc 2, ‖u‖ = 1 → -1 < u 0 → chordInv u ^ 2 = ‖u - torusBaseE0‖ ^ 2 := by
      intro u hu h0
      have hunit := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at hunit
      simp only [Real.norm_eq_abs, sq_abs] at hunit
      have hPos : 0 < (1 + u 0) / 2 := by linarith
      have hu1' : u 1 ^ 2 = (1 - u 0) * (1 + u 0) := by nlinarith
      rw [chordInv, div_pow, Real.sq_sqrt hPos.le, hu1', EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
        Real.norm_eq_abs, sq_abs]
      have hDiv : (1 - u 0) * (1 + u 0) / ((1 + u 0) / 2) = 2 * (1 - u 0) := by
        field_simp [show 1 + u 0 ≠ 0 by linarith]
      rw [hDiv]; nlinarith
    let q : Euc 2 := WithLp.toLp 2 ![chordInv θ, chordInv φ]
    have hqn_sq : ‖q‖ ^ 2 < 1 / 16 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      rw [hchord_sq θ hθ hθ0, hchord_sq φ hφ hφ0]; exact h16
    have hqn_lt : ‖q‖ < 1 / 4 := by nlinarith [norm_nonneg q]
    by_cases hq64 : ‖q‖ ≤ 1 / 64
    · right
      let p : StandardHandle :=
        (⟨(64 : ℝ) • q, by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith⟩,
         ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
      refine ⟨p, ?_⟩
      change swarmModelPunctureExt (handleToEuc4 p) = _
      rw [swarmModelPunctureExt_eq_a4]
      congr 1
      have ha4e : a4ModelPuncture.framing p = a4ModelPunctureExt (handleToEuc4 p) := rfl
      rw [ha4e, a4ModelPunctureExt_eq_twist p]
      congr 1; unfold torusChordMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
      have h0 : (1 / 64 : ℝ) * (p.1 : Euc 2) 0 = chordInv θ := by
        change (1 / 64 : ℝ) * (64 * chordInv θ) = _; ring
      have h1 : (1 / 64 : ℝ) * (p.1 : Euc 2) 1 = chordInv φ := by
        change (1 / 64 : ℝ) * (64 * chordInv φ) = _; ring
      rw [h0, h1, chordS1_chordInv hθ hθ0, chordS1_chordInv hφ hφ0]
    · push Not at hq64
      left
      rw [swarmModelStage.thickening_eq]; left
      let u : Euc 2 := EuclideanGeometry.inversion (0 : Euc 2) (1 / 8) q
      have hu_norm : ‖u‖ = (1 / 64 : ℝ) / ‖q‖ := by
        dsimp only [u]
        have h := EuclideanGeometry.dist_inversion_center (0 : Euc 2) q (1 / 8 : ℝ)
        rw [dist_zero_right, dist_zero_right, show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num] at h
        exact h
      have hu_le1 : ‖u‖ ≤ 1 := by rw [hu_norm, div_le_one (by linarith)]; linarith
      have hu_ge16 : (1 / 16 : ℝ) ≤ ‖u‖ := by
        rw [hu_norm, le_div_iff₀ (by linarith)]; linarith
      let s : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
      have hs_mem : s ∈ puncturedDiscBase swarmModelStage.toThickened.genus swarmModelStage.genus_pos := by
        intro j
        have hj0 : j.1 = 0 := by have h := j.2; change j.1 < 1 at h; omega
        have hrad : punctureRadius swarmModelStage.toThickened.genus = 1 / 16 := by
          unfold punctureRadius; rw [swarmModelStage_genus]; norm_num
        have hctr : punctureCenter swarmModelStage.toThickened.genus j = 0 := by
          ext i; fin_cases i
          · change -(1 / 8 : ℝ) + (2 * (j.1 : ℝ) + 1) / (8 * (swarmModelStage.toThickened.genus : ℝ)) = 0
            rw [hj0, swarmModelStage_genus]; norm_num
          · rfl
        change punctureRadius swarmModelStage.toThickened.genus ≤
          ‖u - punctureCenter swarmModelStage.toThickened.genus j‖
        rw [hrad, hctr, sub_zero]; linarith
      refine ⟨handleToEuc4 s, ⟨s, hs_mem, rfl⟩, ?_⟩
      change swarmPsiShift (a4CliffordTwist (a4RawBaseMap (handleToEuc4 s))) = _
      have hbase_eq : a4RawBaseMap (handleToEuc4 s) = torusThickMap θ φ v := by
        change torusChordMap (euc2ProdToEuc4
          (EuclideanGeometry.inversion (0 : Euc 2) (1 / 8) (euc4FstCLM (handleToEuc4 s)),
           euc4SndCLM (handleToEuc4 s))) = _
        have hf : euc4FstCLM (handleToEuc4 s) = u := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (handleToEuc4 s) = v := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf, hs]
        have hinv_u : EuclideanGeometry.inversion (0 : Euc 2) (1 / 8) u = q :=
          EuclideanGeometry.inversion_inversion _ (by norm_num : (1 / 8 : ℝ) ≠ 0) q
        rw [hinv_u]; unfold torusChordMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
        change torusThickMap (chordS1 (chordInv θ)) (chordS1 (chordInv φ)) v = _
        rw [chordS1_chordInv hθ hθ0, chordS1_chordInv hφ hφ0]
      rw [hbase_eq]

end MeridianBOutwardAndThickening

end SwarmV5Geom

end Poincare4DModern.Core
