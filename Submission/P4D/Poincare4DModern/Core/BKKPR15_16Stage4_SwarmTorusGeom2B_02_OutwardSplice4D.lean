import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_02B_SpliceRegularity
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04D_SmoothHandleReparam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Genuine 4D Geometric Producer — Module 02: Manifold Outward A-Cap Collar Re-Bend
(`BKKPR15_16Stage4_SwarmTorusGeom2B_02_OutwardSplice4D`)

Completely resolves **Obstruction 5A & 5B** on ANY manifold smooth A-cap `C : SmoothCap4D (basisA k)`
matching `swarmModelMeridianA` on `{1/2 ≤ ‖p.1‖}`:

- Constructs a `C^∞` collar-thinning & radial-splicing map `spOutA_spliceExtMap` gluing
  `C.disc.extMap (u, λ(‖u‖) • flipW1 (vCl w))` (on `‖u‖ < 11/16`) with
  `(Qv.Q.cornerChart k).chart.scaledEmbed (a4BallClamp (spOutA_ext ε (u, λ(‖u‖) • vCl w)))`
  (on `‖u‖ > 1/2`) across the open 4D overlap annulus `1/2 < ‖u‖ < 11/16`, using ONLY `hColA` on
  `StandardHandle` (zero extra `extMap` collar assumptions!).
- **`swarm_geom2B_rebend_capA_outward`**: for ANY closed obstacle `Z_extra` disjoint from
  `(Qv.Q.transverseSurface k).body.thickening ∪ C.disc.framing '' {1/2 ≤ ‖p.1‖}`, chooses `ε ∈ (0, 1/128]`
  via compactness and `spOutA_ext_near_stage_or_meridianA` to emit `C_out : SmoothCap4D (basisA k)` that:
  1. Preserves the inner 2D core `C_out.disc.core u = C.disc.core u` pointwise on `{‖u‖ ≤ 1/2}`;
  2. Keeps `C_out.disc.framing p ∈ Set.range C.disc.framing` on `{‖p.1‖ ≤ 1/2}`;
  3. Unconditionally avoids `stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_extra` on `{1/2 ≤ ‖p.1‖}`;
  4. Unconditionally clears own `(Qv.Q.transverseSurface k).body.thickening`, EVERY lifted parallel
     Clifford torus `(swarmLiftParTorus Qv hLift k sgn' α ρ).torusMap '' swarmFullThickTorus4D`, AND
     `swarmRound2ModelExactNeckAndSlab Qv k` on `{1/2 ≤ ‖p.1‖ < 1}` for BOTH `C_out` AND EVERY
     parallel subcap `C_out.swarmParSubCap`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section OutwardSpliceHelpers

/-- Smooth normal-fiber radial ramp: `3/4` on `r ≤ 11/16`, rising smoothly to `1` on `r ≥ 3/4`. -/
def spOutA_lambda (r : ℝ) : ℝ :=
  3 / 4 + (1 / 4) * Real.smoothTransition ((r - 11 / 16) / (1 / 16))

lemma spOutA_lambda_eq_inner {r : ℝ} (hr : r ≤ 11 / 16) : spOutA_lambda r = 3 / 4 := by
  unfold spOutA_lambda
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

lemma spOutA_lambda_eq_one {r : ℝ} (hr : 3 / 4 ≤ r) : spOutA_lambda r = 1 := by
  unfold spOutA_lambda
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 1 / 16)).mpr (by linarith))]
  ring

lemma spOutA_lambda_bounds (r : ℝ) : 3 / 4 ≤ spOutA_lambda r ∧ spOutA_lambda r ≤ 1 := by
  unfold spOutA_lambda
  constructor
  · linarith [Real.smoothTransition.nonneg ((r - 11 / 16) / (1 / 16))]
  · linarith [Real.smoothTransition.le_one ((r - 11 / 16) / (1 / 16))]

lemma contDiff_spOutA_lambda : ContDiff ℝ ∞ spOutA_lambda :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (1 / 16))))

lemma contDiff_spOutA_lambda_norm : ContDiff ℝ ∞ (fun u : Euc 2 => spOutA_lambda ‖u‖) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : ‖u‖ < 11 / 16
  · have hev : (fun x : Euc 2 => spOutA_lambda ‖x‖) =ᶠ[𝓝 u] (fun _ => (3 / 4 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with x hx
      exact spOutA_lambda_eq_inner (le_of_lt hx)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hu
    have hne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    exact contDiff_spOutA_lambda.contDiffAt.comp u (contDiffAt_norm ℝ hne)

/-- Tight radial squash `Euc 2 → Euc 2`: identity on `‖w‖ ≤ 11/10`, globally `< 4/3`. -/
def spOutA_vCl (w : Euc 2) : Euc 2 := swarmW04DSqR (11 / 10) (1 / 5) w

lemma contDiff_spOutA_vCl : ContDiff ℝ ∞ spOutA_vCl :=
  swarmW04D_contDiff_sqR (by norm_num)

lemma spOutA_vCl_eq_self {w : Euc 2} (hw : ‖w‖ ≤ 11 / 10) : spOutA_vCl w = w :=
  swarmW04D_sqR_eq (by norm_num) (by norm_num) hw

lemma spOutA_vCl_norm_lt (w : Euc 2) : ‖spOutA_vCl w‖ < 4 / 3 := by
  have hsq : ‖spOutA_vCl w‖ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 * (1 + 1 / 5) :=
    swarmW04D_sqR_normSq_le (by norm_num) (by norm_num) w
  nlinarith [norm_nonneg (spOutA_vCl w)]

/-- Global `C^∞` normal-scaling diffeomorphism `(u, w) ↦ (u, λ(‖u‖) • w)` on `Euc4`. -/
def spOutA_thinMap (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, spOutA_lambda ‖euc4FstCLM z‖ • euc4SndCLM z)

def spOutA_thinMapInv (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, (spOutA_lambda ‖euc4FstCLM z‖)⁻¹ • euc4SndCLM z)

def spOutA_thinCl (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, spOutA_lambda ‖euc4FstCLM z‖ • spOutA_vCl (euc4SndCLM z))

def spOutA_qThin (p : StandardHandle) : StandardHandle :=
  (p.1, ⟨spOutA_lambda ‖(p.1 : Euc 2)‖ • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg
      (le_trans (by norm_num : (0 : ℝ) ≤ 3 / 4) (spOutA_lambda_bounds _).1)]
    nlinarith [(spOutA_lambda_bounds ‖(p.1 : Euc 2)‖).2, mem_closedBall_zero_iff.mp p.2.2,
      norm_nonneg (p.2 : Euc 2)]⟩)

lemma contDiff_spOutA_thinMap : ContDiff ℝ ∞ spOutA_thinMap :=
  euc2ProdToEuc4CLM.contDiff.comp
    (euc4FstCLM.contDiff.prodMk ((contDiff_spOutA_lambda_norm.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))

lemma contDiff_spOutA_thinMapInv : ContDiff ℝ ∞ spOutA_thinMapInv :=
  euc2ProdToEuc4CLM.contDiff.comp
    (euc4FstCLM.contDiff.prodMk
      (((contDiff_spOutA_lambda_norm.comp euc4FstCLM.contDiff).inv fun z =>
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) (spOutA_lambda_bounds _).1).ne').smul
        euc4SndCLM.contDiff))

lemma contDiff_spOutA_thinCl : ContDiff ℝ ∞ spOutA_thinCl :=
  euc2ProdToEuc4CLM.contDiff.comp
    (euc4FstCLM.contDiff.prodMk
      ((contDiff_spOutA_lambda_norm.comp euc4FstCLM.contDiff).smul
        (contDiff_spOutA_vCl.comp euc4SndCLM.contDiff)))

lemma spOutA_thinCl_eq_thin {z : Euc4} (hz : ‖euc4SndCLM z‖ ≤ 11 / 10) :
    spOutA_thinCl z = spOutA_thinMap z := by
  unfold spOutA_thinCl spOutA_thinMap; rw [spOutA_vCl_eq_self hz]

lemma spOutA_thinCl_handle (p : StandardHandle) :
    spOutA_thinCl (handleToEuc4 p) = handleToEuc4 (spOutA_qThin p) := by
  have hw : ‖euc4SndCLM (handleToEuc4 p)‖ ≤ 11 / 10 := by
    have h1 : euc4SndCLM (handleToEuc4 p) = (p.2 : Euc 2) := by
      simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1]; linarith [mem_closedBall_zero_iff.mp p.2.2]
  rw [spOutA_thinCl_eq_thin hw]
  simp [spOutA_thinMap, handleToEuc4, spOutA_qThin, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma spOutA_thinMapInv_thinMap (z : Euc4) : spOutA_thinMapInv (spOutA_thinMap z) = z := by
  unfold spOutA_thinMapInv spOutA_thinMap
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
  have hne : spOutA_lambda ‖(euc4ToEuc2Prod z).1‖ ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) (spOutA_lambda_bounds _).1).ne'
  rw [inv_mul_cancel₀ hne, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma spOutA_thinMap_bij (z : Euc4) : Function.Bijective (fderiv ℝ spOutA_thinMap z) := by
  have hfd : (fderiv ℝ spOutA_thinMapInv (spOutA_thinMap z)).comp (fderiv ℝ spOutA_thinMap z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (contDiff_spOutA_thinMapInv.differentiable (by simp) _)
      (contDiff_spOutA_thinMap.differentiable (by simp) _),
      show spOutA_thinMapInv ∘ spOutA_thinMap = id from funext spOutA_thinMapInv_thinMap, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ spOutA_thinMap z) := fun x y h => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
    calc x = fderiv ℝ spOutA_thinMapInv (spOutA_thinMap z) (fderiv ℝ spOutA_thinMap z x) := by simpa using hx.symm
      _ = fderiv ℝ spOutA_thinMapInv (spOutA_thinMap z) (fderiv ℝ spOutA_thinMap z y) := by rw [h]
      _ = y := by simpa using hy
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Global `C^∞` involution `(u, w) ↦ (u, (w₀, -w₁))` on `Euc4`. -/
def spOutA_flipW1_4D (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, spOutA_flipW1 (euc4SndCLM z))

lemma contDiff_spOutA_flipW1_4D : ContDiff ℝ ∞ spOutA_flipW1_4D := by
  have hfl : ContDiff ℝ ∞ spOutA_flipW1 := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
  exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (hfl.comp euc4SndCLM.contDiff))

lemma spOutA_flipW1_4D_invol (z : Euc4) : spOutA_flipW1_4D (spOutA_flipW1_4D z) = z := by
  unfold spOutA_flipW1_4D
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, spOutA_flipW1_invol]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma spOutA_flipW1_4D_bij (z : Euc4) : Function.Bijective (fderiv ℝ spOutA_flipW1_4D z) := by
  have hfd : (fderiv ℝ spOutA_flipW1_4D (spOutA_flipW1_4D z)).comp (fderiv ℝ spOutA_flipW1_4D z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (contDiff_spOutA_flipW1_4D.differentiable (by simp) _)
      (contDiff_spOutA_flipW1_4D.differentiable (by simp) _),
      show spOutA_flipW1_4D ∘ spOutA_flipW1_4D = id from funext spOutA_flipW1_4D_invol, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ spOutA_flipW1_4D z) := fun x y h => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
    calc x = fderiv ℝ spOutA_flipW1_4D (spOutA_flipW1_4D z) (fderiv ℝ spOutA_flipW1_4D z x) := by simpa using hx.symm
      _ = fderiv ℝ spOutA_flipW1_4D (spOutA_flipW1_4D z) (fderiv ℝ spOutA_flipW1_4D z y) := by rw [h]
      _ = y := by simpa using hy
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Compact-set positive-distance separation in `Euc4`. -/
private lemma spOutA_exists_eps_avoid_closed {K₁ F₂ : Set Euc4}
    (hK₁ : IsCompact K₁) (hF₂ : IsClosed F₂) (hDisj : Disjoint K₁ F₂) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 128 ∧ ∀ x ∈ K₁, ∀ y : Euc4, ‖y - x‖ ≤ ε → y ∉ F₂ := by
  classical
  have hCover : ∀ x ∈ K₁, ∃ r : ℝ, 0 < r ∧ Metric.ball x (2 * r) ⊆ F₂ᶜ := fun x hx => by
    have hnot : x ∈ F₂ᶜ := fun hxF => Set.disjoint_left.mp hDisj hx hxF
    obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp hF₂.isOpen_compl x hnot
    exact ⟨δ / 2, by linarith, by simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hball⟩
  choose r hr0 hrsub using fun x : K₁ => hCover x.1 x.2
  have hOpenCov : K₁ ⊆ ⋃ x : K₁, Metric.ball x.1 (r x) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr0 ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hK₁.elim_finite_subcover (fun x : K₁ => Metric.ball x.1 (r x))
    (fun _ => Metric.isOpen_ball) hOpenCov
  let ε : ℝ := t.fold min (1 / 128 : ℝ) fun x => r x / 2
  have hε_pos : 0 < ε := by
    have hgen : ∀ (s : Finset K₁), 0 < s.fold min (1 / 128 : ℝ) (fun x => r x / 2) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (by linarith [hr0 a]) ih
    exact hgen t
  have hε_le128 : ε ≤ 1 / 128 := by
    have hgen : ∀ (s : Finset K₁), s.fold min (1 / 128 : ℝ) (fun x => r x / 2) ≤ 1 / 128 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
    exact hgen t
  have hε_le_mem : ∀ x ∈ t, ε ≤ r x / 2 := fun x hx => by
    have hgen : ∀ (s : Finset K₁), x ∈ s → s.fold min (1 / 128 : ℝ) (fun a => r a / 2) ≤ r x / 2 := by
      intro s hs; induction s using Finset.induction_on with
      | empty => exact (Finset.notMem_empty _ hs).elim
      | @insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hs')
    exact hgen t hx
  refine ⟨ε, hε_pos, hε_le128, fun x hx y hyx hyF => ?_⟩
  rcases Set.mem_iUnion₂.mp (ht hx) with ⟨a, ha, hxa⟩
  have hya : y ∈ Metric.ball a.1 (2 * r a) := by
    rw [Metric.mem_ball] at hxa ⊢
    have hdist : dist y x ≤ ε := by simpa [dist_eq_norm] using hyx
    have hle := hε_le_mem a ha
    calc dist y a.1 ≤ dist y x + dist x a.1 := dist_triangle y x a.1
      _ < ε + r a := by linarith
      _ < 2 * r a := by linarith [hr0 a]
  exact hrsub a hya hyF

end OutwardSpliceHelpers

section ManifoldOutwardRebend

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Top-level spliced extension map `Euc4 → M` gluing `C.disc.extMap` (inner) with
`ch.map ∘ a4BallClamp ∘ spOutA_ext ε` (outer) across `1/2 < ‖u‖ < 11/16`. -/
def spOutA_spliceExtMap {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (ch : OpenChart4D_A4 M) (ε : ℝ) (z : Euc4) : M :=
  if ‖euc4FstCLM z‖ ≤ 5 / 8 then C.disc.extMap (spOutA_flipW1_4D (spOutA_thinCl z))
  else ch.map (a4BallClamp (spOutA_ext ε (spOutA_thinCl z)))

omit [SecondCountableTopology M] in
private lemma spOutA_spliceExtMap_overlap {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (ch : OpenChart4D_A4 M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = ch.map (swarmModelMeridianA.framing p))
    {z : Euc4} (hlo : 1 / 2 < ‖euc4FstCLM z‖) (hhi : ‖euc4FstCLM z‖ < 11 / 16) :
    C.disc.extMap (spOutA_flipW1_4D (spOutA_thinCl z)) =
      ch.map (a4BallClamp (spOutA_ext ε (spOutA_thinCl z))) := by
  have hlam : spOutA_lambda ‖euc4FstCLM z‖ = 3 / 4 := spOutA_lambda_eq_inner hhi.le
  have hw_lt : ‖spOutA_lambda ‖euc4FstCLM z‖ • spOutA_vCl (euc4SndCLM z)‖ < 1 := by
    rw [hlam, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    linarith [spOutA_vCl_norm_lt (euc4SndCLM z)]
  have hu_le : ‖euc4FstCLM z‖ ≤ 1 := by linarith
  let qPos : StandardHandle :=
    (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hu_le⟩,
     ⟨spOutA_lambda ‖euc4FstCLM z‖ • spOutA_vCl (euc4SndCLM z), mem_closedBall_zero_iff.mpr hw_lt.le⟩)
  let q : StandardHandle :=
    (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hu_le⟩,
     ⟨spOutA_flipW1 (spOutA_lambda ‖euc4FstCLM z‖ • spOutA_vCl (euc4SndCLM z)), by
        rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact hw_lt.le⟩)
  have hth_eq_qPos : spOutA_thinCl z = handleToEuc4 qPos := rfl
  have harg_in : spOutA_flipW1_4D (spOutA_thinCl z) = handleToEuc4 q := by
    simp [spOutA_flipW1_4D, spOutA_thinCl, handleToEuc4, q, euc4FstCLM, euc4SndCLM,
      euc4ToEuc2Prod_euc2ProdToEuc4]
  have hsp_eq : spOutA_ext ε (spOutA_thinCl z) = swarmModelMeridianA.framing q := by
    have hth_fst : euc4FstCLM (spOutA_thinCl z) = euc4FstCLM z := by
      simp [spOutA_thinCl, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hth_snd : euc4SndCLM (spOutA_thinCl z) = spOutA_lambda ‖euc4FstCLM z‖ • spOutA_vCl (euc4SndCLM z) := by
      simp [spOutA_thinCl, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [spOutA_ext_eq_inner ε (by rw [hth_fst]; linarith), hth_fst, hth_snd]
    rfl
  have hcl_eq : a4BallClamp (spOutA_ext ε (spOutA_thinCl z)) = spOutA_ext ε (spOutA_thinCl z) :=
    a4BallClamp_eq_self (Metric.ball_subset_closedBall (hth_eq_qPos ▸ spOutA_ext_mem_ball2 hε0 hε1 qPos))
  rw [harg_in, C.disc.extMap_eq q, hColA q hlo.le, hcl_eq, hsp_eq]

omit [SecondCountableTopology M] in
private lemma spOutA_spliceExtMap_eq_in {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (ch : OpenChart4D_A4 M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = ch.map (swarmModelMeridianA.framing p))
    {z : Euc4} (hz : ‖euc4FstCLM z‖ < 11 / 16) :
    spOutA_spliceExtMap C ch ε z = C.disc.extMap (spOutA_flipW1_4D (spOutA_thinCl z)) := by
  unfold spOutA_spliceExtMap; split_ifs with h
  · rfl
  · exact (spOutA_spliceExtMap_overlap C ch hε0 hε1 hColA (by linarith) hz).symm

omit [SecondCountableTopology M] in
private lemma spOutA_spliceExtMap_eq_sp {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (ch : OpenChart4D_A4 M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = ch.map (swarmModelMeridianA.framing p))
    {z : Euc4} (hz : 1 / 2 < ‖euc4FstCLM z‖) :
    spOutA_spliceExtMap C ch ε z = ch.map (a4BallClamp (spOutA_ext ε (spOutA_thinCl z))) := by
  unfold spOutA_spliceExtMap; split_ifs with h
  · exact spOutA_spliceExtMap_overlap C ch hε0 hε1 hColA hz (by linarith)
  · rfl

omit [SecondCountableTopology M] in
private lemma spOutA_spliceExtMap_outer_handle {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (ch : OpenChart4D_A4 M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = ch.map (swarmModelMeridianA.framing p))
    (p : StandardHandle) (hp : 1 / 2 ≤ ‖(p.1 : Euc 2)‖) :
    spOutA_spliceExtMap C ch ε (handleToEuc4 p) = ch.map (spOutA_ext ε (handleToEuc4 (spOutA_qThin p))) := by
  by_cases hgt : 1 / 2 < ‖(p.1 : Euc 2)‖
  · rw [spOutA_spliceExtMap_eq_sp C ch hε0 hε1 hColA
      (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hgt),
      spOutA_thinCl_handle p, a4BallClamp_eq_self (Metric.ball_subset_closedBall (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p)))]
  · have heq_half : ‖(p.1 : Euc 2)‖ = 1 / 2 := le_antisymm (le_of_not_gt hgt) hp
    rw [spOutA_spliceExtMap_eq_in C ch hε0 hε1 hColA
      (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, heq_half] using (by norm_num : (1 / 2 : ℝ) < 11 / 16)),
      spOutA_thinCl_handle p]
    let qf : StandardHandle :=
      (p.1, ⟨spOutA_flipW1 (spOutA_qThin p).2.1, by
        rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact mem_closedBall_zero_iff.mp (spOutA_qThin p).2.2⟩)
    have hf_eq : spOutA_flipW1_4D (handleToEuc4 (spOutA_qThin p)) = handleToEuc4 qf := by
      simp [spOutA_flipW1_4D, handleToEuc4, spOutA_qThin, qf, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf_eq, C.disc.extMap_eq qf, hColA qf hp]
    congr 1
    rw [spOutA_ext_eq_inner ε (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, spOutA_qThin, heq_half] using (by norm_num : (1 / 2 : ℝ) ≤ 25 / 32))]
    simp [swarmModelMeridianA, spOutA_qThin, qf, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]

omit [SecondCountableTopology M] in
private lemma spOutA_spliceExtMap_contMDiff {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (ch : OpenChart4D_A4 M) (hBall3 : Metric.ball (0 : Euc4) 3 ⊆ ch.dom)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = ch.map (swarmModelMeridianA.framing p)) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (spOutA_spliceExtMap C ch ε) := by
  have hIn_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (fun z => C.disc.extMap (spOutA_flipW1_4D (spOutA_thinCl z))) :=
    C.disc.contMDiff_extMap.comp (contDiff_spOutA_flipW1_4D.comp contDiff_spOutA_thinCl).contMDiff
  have hSp_inner : ContDiff ℝ ∞ (fun w : Euc4 => a4BallClamp (spOutA_ext ε (spOutA_thinCl w))) :=
    contDiff_a4BallClamp.comp ((contDiff_spOutA_ext ε).comp contDiff_spOutA_thinCl)
  have hSp_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (fun z => ch.map (a4BallClamp (spOutA_ext ε (spOutA_thinCl z)))) :=
    contMDiffOn_univ.mp (ch.smooth_on.comp hSp_inner.contMDiff.contMDiffOn
      (fun _ _ => hBall3 (a4BallClamp_mem_ball3 _)))
  intro z
  by_cases hz : ‖euc4FstCLM z‖ < 11 / 16
  · have hev : spOutA_spliceExtMap C ch ε =ᶠ[𝓝 z] (fun w => C.disc.extMap (spOutA_flipW1_4D (spOutA_thinCl w))) := by
      filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hz] with w hw
      exact spOutA_spliceExtMap_eq_in C ch hε0 hε1 hColA hw
    exact (hIn_cd z).congr_of_eventuallyEq hev
  · push Not at hz
    have hgt : 1 / 2 < ‖euc4FstCLM z‖ := by linarith
    have hev : spOutA_spliceExtMap C ch ε =ᶠ[𝓝 z] (fun w => ch.map (a4BallClamp (spOutA_ext ε (spOutA_thinCl w)))) := by
      filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hgt] with w hw
      exact spOutA_spliceExtMap_eq_sp C ch hε0 hε1 hColA hw
    exact (hSp_cd z).congr_of_eventuallyEq hev

omit [SecondCountableTopology M] in
private lemma spOutA_spliceExtMap_bij {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (ch : OpenChart4D_A4 M) (hBall2 : Metric.ball (0 : Euc4) 2 ⊆ ch.dom)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = ch.map (swarmModelMeridianA.framing p))
    (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (spOutA_spliceExtMap C ch ε (handleToEuc4 p)) ∘ spOutA_spliceExtMap C ch ε)
        (handleToEuc4 p)) := by
  let z₀ := handleToEuc4 p
  have hw_lt : ‖euc4SndCLM z₀‖ < 11 / 10 := by
    have h1 : euc4SndCLM z₀ = (p.2 : Euc 2) := by
      simp [z₀, handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1]; linarith [mem_closedBall_zero_iff.mp p.2.2]
  have hThin_ev : spOutA_thinCl =ᶠ[𝓝 z₀] spOutA_thinMap := by
    filter_upwards [(isOpen_lt euc4SndCLM.continuous.norm continuous_const).mem_nhds hw_lt] with w hw
    exact spOutA_thinCl_eq_thin hw.le
  by_cases hp : ‖(p.1 : Euc 2)‖ < 11 / 16
  · have hp_z : ‖euc4FstCLM z₀‖ < 11 / 16 := by
      simpa [z₀, handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hp
    have hev : spOutA_spliceExtMap C ch ε =ᶠ[𝓝 z₀] (C.disc.extMap ∘ (spOutA_flipW1_4D ∘ spOutA_thinMap)) := by
      filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hp_z, hThin_ev] with w hw1 hw2
      rw [spOutA_spliceExtMap_eq_in C ch hε0 hε1 hColA hw1]; dsimp only [Function.comp_apply]; rw [hw2]
    let qf : StandardHandle :=
      (p.1, ⟨spOutA_flipW1 (spOutA_qThin p).2.1, by
        rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact mem_closedBall_zero_iff.mp (spOutA_qThin p).2.2⟩)
    have harg : (spOutA_flipW1_4D ∘ spOutA_thinMap) z₀ = handleToEuc4 qf := by
      dsimp only [Function.comp_apply]
      rw [← spOutA_thinCl_eq_thin hw_lt.le, spOutA_thinCl_handle p]
      simp [spOutA_flipW1_4D, handleToEuc4, spOutA_qThin, qf, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hval : spOutA_spliceExtMap C ch ε z₀ = C.disc.extMap (handleToEuc4 qf) := by
      rw [hev.eq_of_nhds]; dsimp only [Function.comp_apply]; exact congrArg C.disc.extMap harg
    have hev_ch : (chartAt Euc4 (spOutA_spliceExtMap C ch ε z₀) ∘ spOutA_spliceExtMap C ch ε) =ᶠ[𝓝 z₀]
        ((chartAt Euc4 (C.disc.extMap (handleToEuc4 qf)) ∘ C.disc.extMap) ∘
          (spOutA_flipW1_4D ∘ spOutA_thinMap)) := by
      filter_upwards [hev] with w hw; simp only [Function.comp_apply, hw, hval]
    rw [hev_ch.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 qf)) ∘ C.disc.extMap)
        ((spOutA_flipW1_4D ∘ spOutA_thinMap) z₀) := by
      rw [harg]
      have hch := (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
          (C.disc.extMap (handleToEuc4 qf)))).contMDiffAt
        ((chartAt Euc4 (C.disc.extMap (handleToEuc4 qf))).open_source.mem_nhds (mem_chart_source _ _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (spOutA_flipW1_4D ∘ spOutA_thinMap) z₀ :=
      (contDiff_spOutA_flipW1_4D.comp contDiff_spOutA_thinMap).differentiable (by simp) z₀
    rw [fderiv_comp z₀ hd1 hd2]
    have hb1 : Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 qf)) ∘ C.disc.extMap)
        ((spOutA_flipW1_4D ∘ spOutA_thinMap) z₀)) := by rw [harg]; exact C.bij_fderiv qf
    have hb2 : Function.Bijective (fderiv ℝ (spOutA_flipW1_4D ∘ spOutA_thinMap) z₀) := by
      rw [fderiv_comp z₀ (contDiff_spOutA_flipW1_4D.differentiable (by simp) _)
        (contDiff_spOutA_thinMap.differentiable (by simp) _)]
      exact (spOutA_flipW1_4D_bij _).comp (spOutA_thinMap_bij z₀)
    exact hb1.comp hb2
  · push Not at hp
    have hp_gt : 1 / 2 < ‖euc4FstCLM z₀‖ := by
      have h1 : ‖euc4FstCLM z₀‖ = ‖(p.1 : Euc 2)‖ := by
        simp [z₀, handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith
    have harg : spOutA_thinMap z₀ = handleToEuc4 (spOutA_qThin p) := by
      rw [← spOutA_thinCl_eq_thin hw_lt.le, spOutA_thinCl_handle p]
    have hball2_nhds : ∀ᶠ w in 𝓝 z₀, spOutA_ext ε (spOutA_thinMap w) ∈ Metric.ball (0 : Euc4) 2 :=
      (((contDiff_spOutA_ext ε).continuous.comp contDiff_spOutA_thinMap.continuous).isOpen_preimage _
        Metric.isOpen_ball).mem_nhds (by simpa [harg] using spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p))
    have hev : spOutA_spliceExtMap C ch ε =ᶠ[𝓝 z₀] (ch.map ∘ (spOutA_ext ε ∘ spOutA_thinMap)) := by
      filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hp_gt,
        hThin_ev, hball2_nhds] with w hw1 hw2 hw3
      rw [spOutA_spliceExtMap_eq_sp C ch hε0 hε1 hColA hw1]; dsimp only [Function.comp_apply]
      rw [hw2, a4BallClamp_eq_self (Metric.ball_subset_closedBall hw3)]
    have hval : spOutA_spliceExtMap C ch ε z₀ = ch.map ((spOutA_ext ε ∘ spOutA_thinMap) z₀) := hev.eq_of_nhds
    have hev_ch : (chartAt Euc4 (spOutA_spliceExtMap C ch ε z₀) ∘ spOutA_spliceExtMap C ch ε) =ᶠ[𝓝 z₀]
        (chartAt Euc4 (ch.map ((spOutA_ext ε ∘ spOutA_thinMap) z₀)) ∘ (ch.map ∘ (spOutA_ext ε ∘ spOutA_thinMap))) := by
      filter_upwards [hev] with w hw; simp only [Function.comp_apply, hw, hval]
    rw [hev_ch.fderiv_eq]
    have hsp_bij : Function.Bijective (fderiv ℝ (spOutA_ext ε ∘ spOutA_thinMap) z₀) := by
      rw [fderiv_comp z₀ ((contDiff_spOutA_ext ε).differentiable (by simp) _)
        (contDiff_spOutA_thinMap.differentiable (by simp) _), harg]
      exact (spOutA_ext_bijective_fderiv hε0 hε1 (spOutA_qThin p) (by change 1 / 2 ≤ ‖(p.1 : Euc 2)‖; linarith)).comp
        (spOutA_thinMap_bij z₀)
    have hmem_dom : (spOutA_ext ε ∘ spOutA_thinMap) z₀ ∈ ch.dom := by
      dsimp only [Function.comp_apply]; rw [harg]
      exact hBall2 (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p))
    exact ch.comp_regular ((contDiff_spOutA_ext ε).comp contDiff_spOutA_thinMap).contDiffAt hmem_dom hsp_bij

/-- Model body-thickening slice bounded strictly away from `ModelWhitneyQuarter` (`z 3 = 0`). -/
def spOutA_modelBodyPosZ3 : Set Euc4 :=
  {z ∈ swarmModelStage.toThickened.thickening | (1 / 256 : ℝ) ≤ z 3}

lemma spOutA_ext_z3_gt {ε : ℝ} (hε0 : 0 < ε) (p : StandardHandle) :
    (1 / 64 : ℝ) < spOutA_ext ε (handleToEuc4 p) 3 := by
  have hr1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have hw0 : |(p.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hval : spOutA_ext ε (handleToEuc4 p) 3 =
      spOutA_R2 ε ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) * Real.sin (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
    unfold spOutA_ext
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
  rw [hval]
  have hR2 : 1 < spOutA_R2 ε ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8) := by
    unfold spOutA_R2
    have hρ : 0 < spOutA_rhoEff ε ‖(p.1 : Euc 2)‖ :=
      lt_of_lt_of_le (by linarith [spOutA_sqrt2_bounds.1]) (spOutA_rhoEff_bounds hε0 hr1).1
    linarith [mul_pos hρ (spOutA_sin_theta_sub_pos (r := ‖(p.1 : Euc 2)‖) hw1)]
  obtain ⟨hlo, hhi⟩ := swarmShiftAngle_bounds_on_eighth hw0
  have hsin_gt : (1 / 64 : ℝ) < Real.sin (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
    set θ := swarmShiftAngle ((p.2 : Euc 2) 0 / 8)
    have hcube := Real.sin_gt_sub_cube (by linarith : 0 < θ)
    have hθ2 : θ ^ 2 < (1 / 12 : ℝ) ^ 2 := by nlinarith
    have hθ3 : θ ^ 3 < (1 / 12 : ℝ) ^ 3 := by nlinarith
    linarith
  nlinarith

lemma spOutA_ext_near_posZ3_or_meridianA {ε : ℝ} (hε0 : 0 < ε) (hε256 : ε ≤ 1 / 256)
    (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    ∃ z₀ ∈ spOutA_modelBodyPosZ3 ∪
        swarmModelMeridianA.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖},
      ‖spOutA_ext ε (handleToEuc4 p) - z₀‖ ≤ ε := by
  obtain ⟨z₀, hz₀, hdist⟩ := spOutA_ext_near_stage_or_meridianA hε0 (by linarith) p hp
  rcases hz₀ with hB | hM
  · refine ⟨z₀, Or.inl ⟨hB, ?_⟩, hdist⟩
    have hz3 := spOutA_ext_z3_gt hε0 p
    have habs : |spOutA_ext ε (handleToEuc4 p) 3 - z₀ 3| ≤ ‖spOutA_ext ε (handleToEuc4 p) - z₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (spOutA_ext ε (handleToEuc4 p) - z₀) 3
    linarith [(abs_le.mp (habs.trans hdist)).2]
  · exact ⟨z₀, Or.inr hM, hdist⟩

/-- **Manifold-Level Outward A-Cap Collar Re-Bend (`swarm_geom2B_rebend_capA_outward`)**:
Given ANY manifold smooth A-cap `C : SmoothCap4D (basisA k)` matching `swarmModelMeridianA` on
`{1/2 ≤ ‖p.1‖}`, and ANY closed obstacle `Z_extra` disjoint from the `z 3 ≥ 1/256` body slice
`(Qv.Q.cornerChart k).chart.scaledEmbed '' spOutA_modelBodyPosZ3` AND from
`C.disc.framing '' {1/2 ≤ ‖p.1‖}`, constructs a genuine `C^∞` outward-rebent cap
`C_out : SmoothCap4D (basisA k)` solving Obstructions 5A & 5B! -/
theorem swarm_geom2B_rebend_capA_outward
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (k : Qv.Q.S.κ)
    (C : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing p))
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_disj_bodyPos : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' spOutA_modelBodyPosZ3) Z_extra)
    (hZ_disj_collar : Disjoint
      (C.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) Z_extra) :
    ∃ C_out : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))),
      (∀ u : ClosedD2, ‖(u : Euc 2)‖ ≤ 1 / 2 → C_out.disc.core u = C.disc.core u) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 1 / 2 → C_out.disc.framing p ∈ Set.range C.disc.framing) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        C_out.disc.framing p ∈ (Qv.Q.cornerChart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2) ∧
      Disjoint (C_out.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_extra) ∧
      Disjoint (C_out.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2})
        (Qv.Q.transverseSurface k).body.thickening ∧
      Disjoint (C_out.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2})
        (swarmRound2ModelExactNeckAndSlab Qv k) ∧
      (∀ (sgn sgn' : Bool) {offset ρ₀ α ρ : ℝ}
        (ho : |offset| ≤ 1 / 2) (hρ₀0 : 0 < ρ₀) (hρ₀ : ρ₀ ≤ 1 / 32)
        (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        Disjoint
          ((C_out.swarmParSubCap sgn ho hρ₀0 hρ₀).disc.framing ''
            {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2})
          ((swarmLiftParTorus Qv hLift k sgn' hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)) := by
  classical
  let bA := preparedCapBoundary (Qv.Q.transverseSurface k)
    (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))
  let ch := OpenChart4D_A4.ofSmoothChart4D (Qv.Q.cornerChart k).chart (Qv.Q.cornerChart k).scale_four
  have hInj4 := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
  -- Step 1: Compactness selection of `ε ∈ (0, 1/256]` avoiding `stage3WhitneyObstacle ∪ Z_extra`.
  let K_ref : Set Euc4 :=
    spOutA_modelBodyPosZ3 ∪
    swarmModelMeridianA.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}
  have hK_ref_cpt : IsCompact K_ref := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖} :=
      isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).norm)
    have hpos_cpt : IsCompact spOutA_modelBodyPosZ3 :=
      swarmModelStage.toThickened.isCompact_thickening.inter_right
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous)
    exact hpos_cpt.union (hcl.isCompact.image swarmModelMeridianA.framing.continuous)
  let Z_all : Set M := stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_extra
  have hObs_cl : IsClosed (stage3WhitneyObstacle P Qv.Q.S.F') :=
    P.isClosed_K_union_bdy.union
      ((Qv.Q.S.FG'_lf.subset fun l => (Qv.Q.S.F' l).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
        fun l => (isCompact_range (Qv.Q.S.F' l).core.continuous).isClosed)
  have hZ_all_cl : IsClosed Z_all := hObs_cl.union hZ_cl
  let F_pre : Set Euc4 :=
    Metric.closedBall (0 : Euc4) 3 ∩ (Qv.Q.cornerChart k).chart.scaledEmbed ⁻¹' Z_all
  have hF_pre_cl : IsClosed F_pre := by
    have hcont : ContinuousOn (Qv.Q.cornerChart k).chart.scaledEmbed (Metric.closedBall (0 : Euc4) 3) :=
      ch.smooth_on.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 4))
    exact hcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hZ_all_cl
  have hK_ref_disj : Disjoint K_ref F_pre := by
    rw [Set.disjoint_left]; rintro z hz ⟨_, hzZ⟩
    rcases hz with hB | ⟨q, hq_half, rfl⟩
    · rcases hzZ with hObs | hEx
      · have hmem : (Qv.Q.cornerChart k).chart.scaledEmbed z ∈ (Qv.Q.transverseSurface k).body.thickening := by
          rw [hLift.body_thickening_eq k]; exact ⟨z, hB.1, rfl⟩
        exact Set.disjoint_left.mp (Qv.Q.transverseSurface k).body.disjoint_K hmem hObs
      · exact Set.disjoint_left.mp hZ_disj_bodyPos ⟨z, hB, rfl⟩ hEx
    · have hmem : (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing q) = C.disc.framing q :=
        (hColA q hq_half).symm
      rcases hzZ with hObs | hEx
      · rw [hmem] at hObs; exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, rfl⟩ hObs
      · rw [hmem] at hEx; exact Set.disjoint_left.mp hZ_disj_collar ⟨q, hq_half, rfl⟩ hEx
  obtain ⟨ε₀, hε₀0, _, hε₀_avoid⟩ := spOutA_exists_eps_avoid_closed hK_ref_cpt hF_pre_cl hK_ref_disj
  let ε : ℝ := min ε₀ (1 / 256)
  have hε0 : 0 < ε := lt_min hε₀0 (by norm_num)
  have hε256 : ε ≤ 1 / 256 := min_le_right _ _
  have hε1 : ε ≤ 1 / 128 := by linarith
  have hε_avoid : ∀ z₀ ∈ K_ref, ∀ w : Euc4, ‖w - z₀‖ ≤ ε → w ∉ F_pre :=
    fun z₀ hz₀ w hw => hε₀_avoid z₀ hz₀ w (hw.trans (min_le_left _ _))
  have hBall3 : Metric.ball (0 : Euc4) 3 ⊆ ch.dom := Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4)
  have hBall2 : Metric.ball (0 : Euc4) 2 ⊆ ch.dom := Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
  have hext_cd := spOutA_spliceExtMap_contMDiff C ch hBall3 hε0 hε1 hColA
  have hBij := spOutA_spliceExtMap_bij C ch hBall2 hε0 hε1 hColA
  have hExt_outer := spOutA_spliceExtMap_outer_handle C ch hε0 hε1 hColA
  have hOuter_avoid_Z : Disjoint
      ((fun p : StandardHandle => spOutA_spliceExtMap C ch ε (handleToEuc4 p)) ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) Z_all := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hZ
    dsimp only at hZ; rw [hExt_outer p hp] at hZ
    obtain ⟨z₀, hz₀, hdist⟩ := spOutA_ext_near_posZ3_or_meridianA hε0 hε256 (spOutA_qThin p) hp
    have hmem3 : spOutA_ext ε (handleToEuc4 (spOutA_qThin p)) ∈ Metric.closedBall (0 : Euc4) 3 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)
        (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p)))
    exact hε_avoid z₀ hz₀ (spOutA_ext ε (handleToEuc4 (spOutA_qThin p))) hdist ⟨hmem3, hZ⟩
  have hInner_in_C (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2) :
      spOutA_spliceExtMap C ch ε (handleToEuc4 p) ∈ Set.range C.disc.framing := by
    rw [spOutA_spliceExtMap_eq_in C ch hε0 hε1 hColA
      (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(p.1 : Euc 2)‖ < 11 / 16)),
      spOutA_thinCl_handle p]
    let qf : StandardHandle :=
      (p.1, ⟨spOutA_flipW1 (spOutA_qThin p).2.1, by
        rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact mem_closedBall_zero_iff.mp (spOutA_qThin p).2.2⟩)
    have hf_eq : spOutA_flipW1_4D (handleToEuc4 (spOutA_qThin p)) = handleToEuc4 qf := by
      simp [spOutA_flipW1_4D, handleToEuc4, spOutA_qThin, qf, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf_eq, C.disc.extMap_eq qf]; exact ⟨qf, rfl⟩
  have hDisj_K : Disjoint (Set.range (fun p : StandardHandle => spOutA_spliceExtMap C ch ε (handleToEuc4 p)))
      (stage3WhitneyObstacle P Qv.Q.S.F') := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
    by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · exact Set.disjoint_left.mp hOuter_avoid_Z ⟨p, hp, rfl⟩ (Or.inl hK)
    · push Not at hp; exact Set.disjoint_left.mp C.disc.disjoint_K (hInner_in_C p hp.le) hK
  have hBdry_eq : ∀ p : attachingRegion, spOutA_spliceExtMap C ch ε (handleToEuc4 p.1) = bA.map p := by
    intro p
    have hnorm : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    rw [hExt_outer p.1 (by rw [hnorm]; norm_num)]
    have hq_eq : spOutA_qThin p.1 = p.1 := by
      refine Prod.ext rfl (Subtype.ext ?_)
      change spOutA_lambda ‖(p.1.1 : Euc 2)‖ • (p.1.2 : Euc 2) = (p.1.2 : Euc 2)
      rw [hnorm, spOutA_lambda_eq_one (by norm_num), one_smul]
    rw [hq_eq, spOutA_ext_eq_boundary ε (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hnorm)]
    have h1 := hColA p.1 (by rw [hnorm]; norm_num)
    rw [C.disc.agrees_boundary p] at h1; exact h1.symm
  have hOuter_open_disj_body : Disjoint
      ((fun p : StandardHandle => spOutA_spliceExtMap C ch ε (handleToEuc4 p)) ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp_half, hp_open⟩, rfl⟩ hy
    dsimp only at hy; rw [hExt_outer p hp_half, hLift.body_thickening_eq k] at hy
    rcases hy with ⟨z, hz, hEq⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelStage_thickening_subset_ball2 hz))
    have hp4 : spOutA_ext ε (handleToEuc4 (spOutA_qThin p)) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p)))
    have hzeq := hInj4 hz4 hp4 hEq
    have hle := swarm_oblig2B_modelStage_thickening_norm_sq_le (hzeq ▸ hz)
    have hgt := spOutA_ext_open_norm_sq_gt hε0 hε1 (spOutA_qThin p) (mem_ball_zero_iff.mp hp_open)
    linarith
  have hOpen_disj_bdy : Disjoint
      ((fun p : StandardHandle => spOutA_spliceExtMap C ch ε (handleToEuc4 p)) '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Set.range bA.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hb
    by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · exact Set.disjoint_left.mp hOuter_open_disj_body ⟨p, ⟨hp, hp_open⟩, rfl⟩
        ((Qv.Q.transverseSurface k).body.basisA_subset ((0 : Fin 1).cast (Qv.Q.genus_one k).symm) hb)
    · push Not at hp; dsimp only at hb
      rw [spOutA_spliceExtMap_eq_in C ch hε0 hε1 hColA
        (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(p.1 : Euc 2)‖ < 11 / 16)),
        spOutA_thinCl_handle p] at hb
      let qf : StandardHandle :=
        (p.1, ⟨spOutA_flipW1 (spOutA_qThin p).2.1, by
          rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact mem_closedBall_zero_iff.mp (spOutA_qThin p).2.2⟩)
      have hf_eq : spOutA_flipW1_4D (handleToEuc4 (spOutA_qThin p)) = handleToEuc4 qf := by
        simp [spOutA_flipW1_4D, handleToEuc4, spOutA_qThin, qf, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hmem : C.disc.extMap (spOutA_flipW1_4D (handleToEuc4 (spOutA_qThin p))) ∈
          C.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} := by
        rw [hf_eq, C.disc.extMap_eq qf]; exact ⟨qf, hp_open, rfl⟩
      exact Set.disjoint_left.mp C.open_disj_bdy hmem hb
  let C_out : SmoothCap4D bA :=
    { disc :=
        { framing := ⟨fun p => spOutA_spliceExtMap C ch ε (handleToEuc4 p),
            hext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := hBdry_eq
          disjoint_K := hDisj_K
          locally_injective := locally_injective_of_bij_fderiv_disc hext_cd hBij
          extMap := spOutA_spliceExtMap C ch ε
          contMDiff_extMap := hext_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := hBij
      open_disj_bdy := hOpen_disj_bdy }
  refine ⟨C_out, ?_, hInner_in_C, ?_, hOuter_avoid_Z, hOuter_open_disj_body, ?_, ?_⟩
  · intro u hu
    change spOutA_spliceExtMap C ch ε (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [spOutA_spliceExtMap_eq_in C ch hε0 hε1 hColA
      (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(u : Euc 2)‖ < 11 / 16)),
      spOutA_thinCl_handle (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
    have hz : spOutA_flipW1_4D (handleToEuc4 (spOutA_qThin (u, ⟨0, mem_closedBall_self zero_le_one⟩))) =
        handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [spOutA_flipW1_4D, handleToEuc4, spOutA_qThin, euc4FstCLM, euc4SndCLM,
        euc4ToEuc2Prod_euc2ProdToEuc4, spOutA_flipW1_zero]
    rw [hz, C.disc.extMap_eq]; rfl
  · intro p hp
    change spOutA_spliceExtMap C ch ε (handleToEuc4 p) ∈ _
    rw [hExt_outer p hp]
    exact ⟨spOutA_ext ε (handleToEuc4 (spOutA_qThin p)), spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p), rfl⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp_half, hp_open⟩, rfl⟩ hEx
    change spOutA_spliceExtMap C ch ε (handleToEuc4 p) ∈ swarmRound2ModelExactNeckAndSlab Qv k at hEx
    rw [hExt_outer p hp_half] at hEx
    have hp4 : spOutA_ext ε (handleToEuc4 (spOutA_qThin p)) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p)))
    rcases hEx with ⟨u, hu_neck, hEq⟩ | ⟨_, ⟨q, _, rfl⟩, hEq⟩
    · rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu_neck with hB | ⟨qP, hP⟩
      · have hz4 : swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelStage_thickening_subset_ball2 hB))
        have hzeq := hInj4 hz4 hp4 hEq
        have hle := swarm_oblig2B_modelStage_thickening_norm_sq_le (hzeq ▸ hB)
        have hgt := spOutA_ext_open_norm_sq_gt hε0 hε1 (spOutA_qThin p) (mem_ball_zero_iff.mp hp_open)
        linarith
      · have hz4 : swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
          rw [← hP]
          have htub := swarmModelPuncture_framing_subset_tubNhd ⟨qP, rfl⟩
          rw [mem_closedBall_zero_iff]
          set zP := swarmModelPuncture.framing qP
          have h1 : (Real.sqrt (zP 0 ^ 2 + zP 1 ^ 2) - 1) ^ 2 +
              (Real.sqrt (zP 2 ^ 2 + zP 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
            simpa [DiffTop.cliffordTubularNhd] using htub
          have hs1 : Real.sqrt (zP 0 ^ 2 + zP 1 ^ 2) < 3 / 2 := by
            nlinarith [sq_nonneg (Real.sqrt (zP 2 ^ 2 + zP 3 ^ 2) - 1)]
          have hs2 : Real.sqrt (zP 2 ^ 2 + zP 3 ^ 2) < 3 / 2 := by
            nlinarith [sq_nonneg (Real.sqrt (zP 0 ^ 2 + zP 1 ^ 2) - 1)]
          have hsq1 : zP 0 ^ 2 + zP 1 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
            rw [← Real.sq_sqrt (by positivity : 0 ≤ zP 0 ^ 2 + zP 1 ^ 2)]
            nlinarith [Real.sqrt_nonneg (zP 0 ^ 2 + zP 1 ^ 2)]
          have hsq2 : zP 2 ^ 2 + zP 3 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
            rw [← Real.sq_sqrt (by positivity : 0 ≤ zP 2 ^ 2 + zP 3 ^ 2)]
            nlinarith [Real.sqrt_nonneg (zP 2 ^ 2 + zP 3 ^ 2)]
          have hzn : ‖zP‖ ^ 2 = zP 0 ^ 2 + zP 1 ^ 2 + zP 2 ^ 2 + zP 3 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg zP]
        have hzeq := hInj4 hz4 hp4 hEq
        have hpos := (spOutA_ext_snd_pos hε0 hε1 (spOutA_qThin p)).1
        have hneg := (swarmModelPuncture_framing_neg qP).2
        rw [hP, hzeq] at hneg; linarith
    · have hq4 : swarmModelMeridianB.framing q ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩))
      have hzeq := hInj4 hq4 hp4 hEq
      have hlt := swarmModelMeridianB_snd_norm_lt_one q
      have hβ : |((spOutA_qThin p).2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
        have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((spOutA_qThin p).2 : Euc 2) 1).trans
          (mem_closedBall_zero_iff.mp (spOutA_qThin p).2.2)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hgt : 1 < ‖euc4SndCLM (spOutA_ext ε (handleToEuc4 (spOutA_qThin p)))‖ := by
        rw [(spOutA_ext_norms hε0 hε1 (spOutA_qThin p)).2]
        exact (spOutA_R1_R2_pos hε0 hε1 (norm_nonneg _) (mem_closedBall_zero_iff.mp (spOutA_qThin p).1.2) hβ).2.1
      rw [hzeq] at hlt
      change ‖euc4SndCLM (spOutA_ext ε (handleToEuc4 (spOutA_qThin p)))‖ < 1 at hlt
      linarith
  · intro sgn sgn' offset ρ₀ α ρ ho hρ₀0 hρ₀ hα hρ0 hρ
    rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp_half, hp_open⟩, rfl⟩ ⟨z, hz, hEq⟩
    obtain ⟨e, _, he, hn, _, _⟩ := C_out.swarmParSubCap_handle_control sgn ho hρ₀0 hρ₀
    have hep_half : (1 / 2 : ℝ) ≤ ‖((e p).1 : Euc 2)‖ := by rw [hn p]; exact hp_half
    have hep_open : ((e p).1 : Euc 2) ∈ OpenD2 :=
      mem_ball_zero_iff.mpr (by rw [hn p]; exact mem_ball_zero_iff.mp hp_open)
    rw [he p] at hEq
    change (Qv.Q.cornerChart k).chart.scaledEmbed (swarmParTorusMap sgn' α ρ z) =
      spOutA_spliceExtMap C ch ε (handleToEuc4 (e p)) at hEq
    rw [hExt_outer (e p) hep_half] at hEq
    have hz4 : swarmParTorusMap sgn' α ρ z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgn' hα hρ0 hρ hz)
    have hp4 : spOutA_ext ε (handleToEuc4 (spOutA_qThin (e p))) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin (e p))))
    have hpeq := hInj4 hz4 hp4 hEq
    have hgt := spOutA_ext_open_norm_sq_gt hε0 hε1 (spOutA_qThin (e p)) (mem_ball_zero_iff.mp hep_open)
    have hle := swarm_geom2B_parTorusMap_norm_sq_le sgn' hα hρ0 hρ hz
    rw [hpeq] at hle
    linarith

end ManifoldOutwardRebend

#print axioms swarm_geom2B_rebend_capA_outward

end Poincare4DModern.Core
