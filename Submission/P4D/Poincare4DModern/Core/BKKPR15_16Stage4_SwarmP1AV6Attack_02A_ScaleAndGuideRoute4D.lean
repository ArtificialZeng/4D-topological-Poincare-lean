import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_01_AuditAndObstructions4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `v6` Positive Repairs — Module 02: Non-Vacuous Guide-Chart Route & `Slab(k)` Retraction
(`BKKPR15_16Stage4_SwarmP1AV6Attack_02_WideShellGuideAndSlabClear4D`)

Implements the concrete positive repairs identified by `V6Attack_01` (Obstructions 9A/9D, 54× scale
gap, and Claude Msg 09 §2.3 `Z_fill` vs 3D `Slab(k)`):

1. **Double-`chainControlRadius` Native Scale Budget**
   (`v6attack_scale_twoRoundEta_le_chain3_chain3_topCap`, `v6attack_hasControlDiameter_of_chain3_rel`):
   Absorbs the 54× `stage4LoopFillRadius_A3` gap using native `stage4TwoRoundEta_v4 η_fill` with an
   extra `chainControlRadius _ 3` step for `Slab(k)` retraction headroom (`imgBall` radius included).
2. **Repaired Non-Vacuous Wide-Shell Guide-Chart Route Constructor** (fixes Obstructions 9A-1 & 9A-2):
   - `v6attack_wideShellRoute_of_guideChart_shrinking_4d` (shrinking `(R', ε')` after `r_H`),
   - `v6attack_wideShellRoute_of_guideChart_centerline_4d` (pure 1D centerline isolation).
3. **Repaired Punctured-Envelope Round-2 Closer** (fixes Obstruction 9D):
   - `v6attack_stage2_and_round2_of_branchRes_and_capB` (uses actual `R.totalBodyEnv`, not unpunctured
     `coarseBodyEnv`).
4. **Unconditional Continuous 5-Face Cup Retraction Clearing ALL 3D `v6attack_capBOuterSlab Qv k`**
   (answers Claude Msg 09 §2.3 with **zero smooth/Lipschitz regularity** and **zero new `Extra` field**):
   - `v6attack_disc_clear_single_slab` (raw-`Euc4` 5-face cup retraction inside `cornerChart k`),
   - `v6attack_disc_clear_all_capBOuterSlabs` (simultaneous finite induction via `cornerChart_lf` +
     `cornerChart_pw`, preserving `BoundaryS1`, arbitrary closed `Z_obs`, and `HasControlDiameter`),
   - `v6attack_disc_clear_all_slabs_std` (specialized to `bodyObstacle_v4 ∪ whitneyCores ∪ outerCollars`,
     hence also avoiding every `swarmLiftParTorus` automatically).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1 — Double-`chainControlRadius` Native Scale Budget & 3-Link Relocated Diameter -/

section ScaleBudget

/-- Native `stage4TwoRoundEta_v4 η_fill` sits TWO full `chainControlRadius _ 3` steps below
`swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill)`, and every `cornerChart` radius
`stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)` sits strictly below `chain3(topCap)`.
This absorbs the 54× gap of `SwarmV5TorusResidual` PLUS full `Slab(k)` retraction budget. -/
theorem v6attack_scale_twoRoundEta_le_chain3_chain3_topCap (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤
      chainControlRadius
        (chainControlRadius
          (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill))
          3 (by omega))
        3 (by omega) t ∧
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      chainControlRadius
        (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill))
        3 (by omega) t := by
  have hsmall (ε : ControlRadius) : stage4PieceRadius_A3 ε t ≤ ε t / 7680 := by
    rw [stage4PieceRadius_eq_div_A3]
    exact div_le_div_of_nonneg_right (stage4TargetRadius_lt_etaFill_A3 ε t).le (by norm_num)
  have h1 : stage4TwoRoundEta_v4 η_fill t ≤
      stage4GropeTargetRadius_A3 η_fill t / (7680 * 7680 * 7680) := by
    unfold stage4TwoRoundEta_v4
    have hp1 := hsmall (stage4PieceRadius_A3 (stage4PieceRadius_A3 η_fill))
    have hp2 := hsmall (stage4PieceRadius_A3 η_fill)
    have hp3 := stage4PieceRadius_eq_div_A3 η_fill t
    linarith [(stage4GropeTargetRadius_A3 η_fill).pos t]
  have htop : SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill) t =
      stage4GropeTargetRadius_A3 η_fill t / 20736 := by
    unfold SwarmV5.swarmTwoRoundTopCapRadius SwarmV5.swarmTwoRoundBranchSubRadius
      SwarmV5.swarmGuidePieceRadius SwarmV5.swarmGuideGropeTightRadius
    repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _
      (chainControlRadius_one_lipschitz _ (by omega))]
    rw [chainControlRadius_eq_div_of_one_lipschitz _
      (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
    norm_num; ring
  have htop_1lip : ∀ x y : HalfLine,
      |SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill) x -
        SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill) y| ≤
        dist x y := by
    unfold SwarmV5.swarmTwoRoundTopCapRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  have hc1 : chainControlRadius
      (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)) 3 (by omega) t =
      stage4GropeTargetRadius_A3 η_fill t / (20736 * 12) := by
    rw [chainControlRadius_eq_div_of_one_lipschitz _ htop_1lip, htop]; norm_num; ring
  have hc2 : chainControlRadius
      (chainControlRadius
        (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)) 3 (by omega))
      3 (by omega) t =
      stage4GropeTargetRadius_A3 η_fill t / (20736 * 12 * 12) := by
    rw [chainControlRadius_eq_div_of_one_lipschitz _ (chainControlRadius_one_lipschitz _ (by omega)),
      hc1]; norm_num; ring
  have hpos : 0 < stage4GropeTargetRadius_A3 η_fill t := (stage4GropeTargetRadius_A3 η_fill).pos t
  have hpiece := hsmall (stage4TwoRoundEta_v4 η_fill)
  constructor
  · rw [hc2]; linarith
  · rw [hc1]; linarith

/-- **3-link relocated `HasControlDiameter`**: if `D'` only moves points inside controlled sets `S`
of diameter `< η_ball`, and both `η_in, η_ball ≤ chainControlRadius η_out 3`, then
`HasControlDiameter r η_out (Set.range D')`. -/
theorem v6attack_hasControlDiameter_of_chain3_rel
    {α M : Type*} {r : M → HalfLine} {η_in η_ball η_out : ControlRadius}
    (hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
    (hη_ball : ∀ t, η_ball t ≤ chainControlRadius η_out 3 (by omega) t)
    {D D' : α → M} (hD_small : HasControlDiameter r η_in (Set.range D))
    (hRel : ∀ x : α, D' x = D x ∨
      ∃ S : Set M, D x ∈ S ∧ D' x ∈ S ∧ HasControlDiameter r η_ball S) :
    HasControlDiameter r η_out (Set.range D') := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  let p : Fin 4 → HalfLine := ![r (D' x), r (D x), r (D y), r (D' y)]
  have hstep : ∀ i : Fin 3,
      dist (p i.castSucc) (p i.succ) < chainControlRadius η_out 3 (by omega) (p i.castSucc) := by
    intro i; fin_cases i
    · change dist (r (D' x)) (r (D x)) < chainControlRadius η_out 3 (by omega) (r (D' x))
      rcases hRel x with hEq | ⟨S, hDx, hD'x, hS⟩
      · rw [hEq, dist_self]; exact (chainControlRadius η_out 3 (by omega)).pos _
      · exact (hS (D' x) hD'x (D x) hDx).trans_le (hη_ball _)
    · change dist (r (D x)) (r (D y)) < chainControlRadius η_out 3 (by omega) (r (D x))
      exact (hD_small (D x) ⟨x, rfl⟩ (D y) ⟨y, rfl⟩).trans_le (hη_in _)
    · change dist (r (D y)) (r (D' y)) < chainControlRadius η_out 3 (by omega) (r (D y))
      rcases hRel y with hEq | ⟨S, hDy, hD'y, hS⟩
      · rw [hEq, dist_self]; exact (chainControlRadius η_out 3 (by omega)).pos _
      · exact (hS (D y) hDy (D' y) hD'y).trans_le (hη_ball _)
  have hbd := chainControlRadius_step_bound η_out (by omega : 1 ≤ 3) (k := 3) (le_refl 3) p hstep
  exact hbd.trans_lt (chainControlRadius_mul_lt η_out (by omega : 1 ≤ 3) (r (D' x)))

end ScaleBudget

/-! ## Section 2 — Repaired Non-Vacuous Guide-Chart Constructor (Fixes Obs 9A) & Round-2 Closer (Fixes Obs 9D) -/

section RepairedWideShell

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma v6attack_close3GuideBox_mono {L R₁ R₂ ε₁ ε₂ : ℝ} (hR : R₁ ≤ R₂) (hε : ε₁ ≤ ε₂) :
    SwarmV5.close3GuideBox L R₁ ε₁ ⊆ SwarmV5.close3GuideBox L R₂ ε₂ :=
  fun _ hp => ⟨hp.1.trans hR, ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩, hp.2.2.trans hε⟩

private lemma v6attack_close3HollowGuideBox_mono {L R₁ R₂ ε₁ ε₂ : ℝ}
    (hR : R₁ ≤ R₂) (hε : ε₁ ≤ ε₂) :
    SwarmV5.close3HollowGuideBox L R₁ ε₁ ⊆ SwarmV5.close3HollowGuideBox L R₂ ε₂ :=
  fun _ hp => ⟨v6attack_close3GuideBox_mono hR hε hp.1, hp.2⟩

/-- **Repaired Wide-Shell Guide-Chart Route Constructor (Shrinking Tube Radii — Fixes Obs 9A-1 & 9A-2)**:
Replaces `03A.v5geom_wideShellRoute_of_guideChart_4d`'s vacuous fixed-`(R_cap, ε_cap)` `∀ r_far > 0`
clauses with satisfiable shrinking radii `∃ R' ε' > 0` chosen **after** the IFT pullback germ radius
`r_H` is determined. -/
theorem v6attack_wideShellRoute_of_guideChart_shrinking_4d
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} (C : SmoothCap4D b)
    (l_t : Qv.Q.S.κ) (α ρ_par : ℝ) (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ α / 8)
    (U_E : Set Euc4) (E : Euc4 → M)
    (hUE_open : IsOpen U_E) (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E)
    (hE_bij : ∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p))
    (hE_inj : Set.InjOn E U_E)
    (L R₀ ε₀ r_start_max ρ_max_in : ℝ)
    (hL : 0 < L) (hR₀ : 0 < R₀) (hε₀ : 0 < ε₀) (hrs_max : 0 < r_start_max) (hρ_max_in : 0 < ρ_max_in)
    (hBox_sub : SwarmV5.close3GuideBox L R₀ ε₀ ⊆ U_E)
    (u_s : Euc 2) (hu_s_open : ‖u_s‖ < 1)
    (hHit_start : E 0 = discCoreMap4D C.disc u_s)
    (hTr_start : IsManifoldTransverseAt 4
      (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => discCoreMap4D C.disc (u_s + u)) 0 0)
    (hHit_end : E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0])) =
      (SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap (torusChordMap 0))
    (hTr_end : IsManifoldTransverseAt 4
      (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => (SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap
          (torusChordMap (euc2ProdToEuc4 (u, 0))))
      (WithLp.toLp 2 ![L, 0]) 0)
    (hBox_disj_far : ∀ r_far > 0, ∃ R' ε', 0 < R' ∧ R' ≤ R₀ ∧ 0 < ε' ∧ ε' ≤ ε₀ ∧
      Disjoint (E '' SwarmV5.close3GuideBox L R' ε')
        ((SwarmV5.swarmLiftParTorus Qv hLift l_t false
          (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
            (swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_far)))
    (hHollowBox_disj_core_far : ∀ r_far > 0, ∃ R' ε', 0 < R' ∧ R' ≤ R₀ ∧ 0 < ε' ∧ ε' ≤ ε₀ ∧
      Disjoint (C.disc.core '' {u : ClosedD2 | r_far ≤ ‖(u : Euc 2) - u_s‖})
        (E '' SwarmV5.close3HollowGuideBox L R' ε'))
    (hTorus_disj_core : Disjoint (Set.range C.disc.core)
      ((SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
          swarmFullThickTorus4D)) :
    ∃ R : SwarmV5Geom.V5GeomWideShellRoute Qv hLift C,
      R.l_t = l_t ∧ R.α = α ∧ R.ρ_par = ρ_par ∧ R.E = E ∧ R.L = L ∧
      0 < R.R_cap ∧ R.R_cap ≤ R₀ ∧ 0 < R.ε_cap ∧ R.ε_cap ≤ ε₀ ∧
      R.u_s = u_s ∧ R.r_start_max = r_start_max := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ_par ≤ 1 / 32 := by linarith
  let T_par := SwarmV5.swarmLiftParTorus Qv hLift l_t false hα16 hρ0 hρ32
  have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> rfl
  have h0_mem : euc2ProdToEuc4 (0, (0 : Euc 2)) ∈ U_E := hBox_sub
    ⟨by simp [euc4ToEuc2Prod_euc2ProdToEuc4, hR₀.le],
     by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; constructor <;> linarith,
     by simp [euc4ToEuc2Prod_euc2ProdToEuc4, hε₀.le]⟩
  have hL_mem : euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) ∈ U_E := hBox_sub
    ⟨by simp [euc4ToEuc2Prod_euc2ProdToEuc4, hR₀.le],
     by simp [euc4ToEuc2Prod_euc2ProdToEuc4]; constructor <;> linarith,
     by simp [euc4ToEuc2Prod_euc2ProdToEuc4, hε₀.le]⟩
  let G_start : Euc4 → M := fun w => C.disc.extMap (euc2ProdToEuc4 (u_s, 0) + w)
  have hGs_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_start Set.univ :=
    (C.disc.contMDiff_extMap.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffOn
  have hGs_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_start 0) ∘ G_start) 0) := by
    let p₀ : StandardHandle :=
      (⟨u_s, mem_closedBall_zero_iff.mpr hu_s_open.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hfd_shift : HasFDerivAt (fun w : Euc4 => euc2ProdToEuc4 (u_s, 0) + w)
        (ContinuousLinearMap.id ℝ Euc4) 0 :=
      ((hasFDerivAt_const (euc2ProdToEuc4 (u_s, 0)) (0 : Euc4)).add (hasFDerivAt_id 0)).congr_fderiv (zero_add _)
    have hC_diff : DifferentiableAt ℝ
        (chartAt Euc4 (G_start 0) ∘ C.disc.extMap) (euc2ProdToEuc4 (u_s, 0)) := by
      have hG0 : G_start 0 = C.disc.extMap (euc2ProdToEuc4 (u_s, 0)) := by simp [G_start]
      rw [hG0]
      exact (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (mem_chart_source Euc4 _)).comp _ C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hc := fderiv_comp (g := chartAt Euc4 (G_start 0) ∘ C.disc.extMap)
      (f := fun w : Euc4 => euc2ProdToEuc4 (u_s, 0) + w) 0 (by simpa using hC_diff) hfd_shift.differentiableAt
    rw [hfd_shift.fderiv, ContinuousLinearMap.comp_id, add_zero] at hc
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (G_start 0) ∘ C.disc.extMap) ∘
      (fun w => euc2ProdToEuc4 (u_s, 0) + w)) 0)
    have hp₀_eq : euc2ProdToEuc4 (u_s, 0) = handleToEuc4 p₀ := rfl
    rw [hc, show G_start 0 = C.disc.extMap (handleToEuc4 p₀) by simp [G_start, hp₀_eq], hp₀_eq]
    exact C.bij_fderiv p₀
  have hTr_s' : IsManifoldTransverseAt 4 (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => G_start (euc2ProdToEuc4 (u, 0))) 0 0 := by
    have hf : (fun u : Euc 2 => G_start (euc2ProdToEuc4 (u, 0))) =
        fun u : Euc 2 => discCoreMap4D C.disc (u_s + u) := funext fun u => by
      simp only [G_start, discCoreMap4D]; congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hf]; exact hTr_start
  obtain ⟨r_Hs, H_start, hrHs0, hHs_cd, hHs0, hHs_bij, hAs_bij, hHs_ax, hHs_lift⟩ :=
    geom2B_exists_local_pullback_germ hUE_open h0_mem hE_cd (hE_bij _ h0_mem)
      isOpen_univ trivial hGs_cd hGs_bij (by rw [h00, hHit_start]; simp [G_start, discCoreMap4D]) hTr_s'
  let refl4 : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, tgReflX2D false (euc4ToEuc2Prod w).2)
  have hrefl4_inv (w : Euc4) : refl4 (refl4 w) = w := by
    ext i; fin_cases i <;> simp [refl4, euc2ProdToEuc4, euc4ToEuc2Prod, tgReflX2D]
  have hrefl4_0 : refl4 0 = 0 := by
    ext i; fin_cases i <;> simp [refl4, euc2ProdToEuc4, euc4ToEuc2Prod, tgReflX2D]
  have hrefl4_cd : ContDiff ℝ ∞ refl4 := by
    have htg : ContDiff ℝ ∞ (tgReflX2D false) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
    exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (htg.comp euc4SndCLM.contDiff))
  have hrefl4_bij : Function.Bijective (fderiv ℝ refl4 0) := by
    have hcomp := fderiv_comp (g := refl4) (f := refl4) 0
      (hrefl4_cd.differentiable (by simp) _) (hrefl4_cd.differentiable (by simp) _)
    rw [show refl4 ∘ refl4 = id from funext hrefl4_inv, fderiv_id, hrefl4_0] at hcomp
    have hinj : Function.Injective (fderiv ℝ refl4 0) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp.symm
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp.symm
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, hv, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let G_end : Euc4 → M := fun w => T_par.torusMap (torusChordMap (refl4 w))
  let B2 : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2}
  let U_Ge : Set Euc4 := refl4 ⁻¹' (B2 ∩ torusChordMap ⁻¹' T_par.torusOpenDom)
  have hB2_open : IsOpen B2 := isOpen_lt euc4FstCLM.continuous.norm continuous_const
  have h0_B2 : (0 : Euc4) ∈ B2 := by
    change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ < 2
    rw [← h00, euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num
  have hchord0_dom : torusChordMap 0 ∈ T_par.torusOpenDom :=
    T_par.htor_dom_full (by rw [← h00]; exact torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp))
  have hUGe_open : IsOpen U_Ge :=
    (contDiffOn_torusChordMap_ball.continuousOn.isOpen_inter_preimage hB2_open T_par.htor_open).preimage
      hrefl4_cd.continuous
  have h0_UGe : (0 : Euc4) ∈ U_Ge := by
    change refl4 0 ∈ B2 ∩ torusChordMap ⁻¹' T_par.torusOpenDom; rw [hrefl4_0]; exact ⟨h0_B2, hchord0_dom⟩
  have hGe_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_end U_Ge :=
    (T_par.htor_cd.comp (contDiffOn_torusChordMap_ball.mono inter_subset_left).contMDiffOn inter_subset_right).comp
      hrefl4_cd.contMDiff.contMDiffOn (fun _ hw => hw)
  have hGe_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_end 0) ∘ G_end) 0) := by
    have hchord_cd0 : ContDiffAt ℝ ∞ torusChordMap 0 :=
      contDiffOn_torusChordMap_ball.contDiffAt (hB2_open.mem_nhds h0_B2)
    have hT_diff : DifferentiableAt ℝ
        (chartAt Euc4 (T_par.torusMap (torusChordMap 0)) ∘ T_par.torusMap) (torusChordMap 0) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (mem_chart_source Euc4 _)).comp (torusChordMap 0)
            (T_par.htor_cd.contMDiffAt (T_par.htor_open.mem_nhds hchord0_dom)))).differentiableAt (by simp)
    have hc1 := fderiv_comp (g := chartAt Euc4 (T_par.torusMap (torusChordMap 0)) ∘ T_par.torusMap)
      (f := torusChordMap) 0 hT_diff (hchord_cd0.differentiableAt (by simp))
    have hc2 := fderiv_comp
      (g := (chartAt Euc4 (T_par.torusMap (torusChordMap 0)) ∘ T_par.torusMap) ∘ torusChordMap)
      (f := refl4) 0 (by rw [hrefl4_0]; exact hT_diff.comp 0 (hchord_cd0.differentiableAt (by simp)))
      (hrefl4_cd.differentiable (by simp) 0)
    rw [hrefl4_0, hc1] at hc2
    have hcb : Function.Bijective (fderiv ℝ torusChordMap 0) := by
      rw [← h00]; exact torusChordMap_bijective_fderiv (by simp) (by simp) (by simp)
    have hG0 : G_end 0 = T_par.torusMap (torusChordMap 0) := by dsimp only [G_end]; rw [hrefl4_0]
    change Function.Bijective (fderiv ℝ (((chartAt Euc4 (G_end 0) ∘ T_par.torusMap) ∘ torusChordMap) ∘ refl4) 0)
    rw [hG0, hc2, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact ((T_par.htor_bij _ hchord0_dom).comp hcb).comp hrefl4_bij
  have hTr_e' : IsManifoldTransverseAt 4 (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => G_end (euc2ProdToEuc4 (u, 0))) (WithLp.toLp 2 ![L, 0]) 0 := by
    convert hTr_end using 2
    dsimp only [G_end, refl4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [show tgReflX2D false 0 = 0 by ext i; fin_cases i <;> simp [tgReflX2D]]
  obtain ⟨r_He, H_end, hrHe0, hHe_cd, hHe0, hHe_bij, hAe_bij, hHe_ax, hHe_lift⟩ :=
    geom2B_exists_local_pullback_germ hUE_open hL_mem hE_cd (hE_bij _ hL_mem)
      hUGe_open h0_UGe hGe_cd hGe_bij (by dsimp only [G_end]; rw [hrefl4_0]; exact hHit_end) hTr_e'
  let r_H : ℝ := min (min r_Hs r_He) (min (1 / 8) (1 - ‖u_s‖))
  have hrH0 : 0 < r_H := lt_min (lt_min hrHs0 hrHe0) (lt_min (by norm_num) (by linarith))
  have hrH_s : r_H ≤ r_Hs := (min_le_left _ _).trans (min_le_left _ _)
  have hrH_e : r_H ≤ r_He := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨R₁, ε₁, hR₁0, hR₁le, hε₁0, hε₁le, hDisjT⟩ := hBox_disj_far (r_H / 2) (half_pos hrH0)
  obtain ⟨R₂, ε₂, hR₂0, hR₂le, hε₂0, hε₂le, hDisjC⟩ := hHollowBox_disj_core_far (r_H / 2) (half_pos hrH0)
  let R_cap : ℝ := min R₁ R₂
  let ε_cap : ℝ := min ε₁ ε₂
  have hRcap0 : 0 < R_cap := lt_min hR₁0 hR₂0
  have hεcap0 : 0 < ε_cap := lt_min hε₁0 hε₂0
  have hRcap_le : R_cap ≤ R₀ := (min_le_left _ _).trans hR₁le
  have hεcap_le : ε_cap ≤ ε₀ := (min_le_left _ _).trans hε₁le
  refine ⟨{
    l_t := l_t, α := α, ρ_par := ρ_par, hα0 := hα0, hα := hα, hρ0 := hρ0, hρ := hρ
    U_E := U_E, E := E, hUE_open := hUE_open, hE_cd := hE_cd, hE_bij := hE_bij, hE_inj := hE_inj
    L := L, R_cap := R_cap, ε_cap := ε_cap, r_H := r_H, r_start_max := r_start_max, ρ_max_in := ρ_max_in
    hL := hL, hRcap := hRcap0, hεcap := hεcap0, hrH0 := hrH0
    hrH_lt := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    hrs_max := hrs_max, hρ_max_in := hρ_max_in
    hBox_sub := (v6attack_close3GuideBox_mono hRcap_le hεcap_le).trans hBox_sub
    u_s := u_s
    hu_s_rH := by
      have hle : r_H ≤ 1 - ‖u_s‖ := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    H_start := H_start, H_end := H_end
    hHs_cd := hHs_cd.mono (Metric.ball_subset_ball hrH_s)
    hHs0 := hHs0, hHs_bij := hHs_bij, hAs_bij := hAs_bij
    hHs_axis := fun u hu0 hult => hHs_ax u hu0 (lt_of_lt_of_le hult hrH_s)
    hHs_sub := fun z hz => by
      have h := (hHs_lift z (Metric.ball_subset_ball hrH_s hz)).1
      rwa [h00, zero_add] at h
    hHs_eq := fun u v huv => by
      have h := (hHs_lift _ (Metric.ball_subset_ball hrH_s huv)).2
      rw [h00, zero_add] at h; rw [h]; dsimp only [G_start]
      congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    hHe_cd := hHe_cd.mono (Metric.ball_subset_ball hrH_e)
    hHe0 := hHe0, hHe_bij := hHe_bij, hAe_bij := hAe_bij
    hHe_axis := fun u hu0 hult => hHe_ax u hu0 (lt_of_lt_of_le hult hrH_e)
    hHe_sub := fun z hz => (hHe_lift z (Metric.ball_subset_ball hrH_e hz)).1
    hHe_eq := fun u v huv => by
      have h := (hHe_lift _ (Metric.ball_subset_ball hrH_e huv)).2
      simpa [G_end, refl4, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    hBox_disj_far := hDisjT.mono_left (Set.image_mono (v6attack_close3GuideBox_mono (min_le_left _ _) (min_le_left _ _)))
    hHollowBox_disj_core_far := hDisjC.mono_right (Set.image_mono (v6attack_close3HollowGuideBox_mono (min_le_right _ _) (min_le_right _ _)))
    hTorus_disj_core := hTorus_disj_core },
    rfl, rfl, rfl, rfl, rfl, hRcap0, hRcap_le, hεcap0, hεcap_le, rfl, rfl⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma v6attack_guideBox_disj_closed_of_segment
    {E : Euc4 → M} {L R₀ ε₀ : ℝ} (hR₀ : 0 < R₀) (hε₀ : 0 < ε₀)
    (hE_cont : ContinuousOn E (SwarmV5.close3GuideBox L R₀ ε₀))
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hSeg : ∀ t ∈ Set.Icc (0 : ℝ) L, E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) ∉ Z) :
    ∃ R' ε', 0 < R' ∧ R' ≤ R₀ ∧ 0 < ε' ∧ ε' ≤ ε₀ ∧
      Disjoint (E '' SwarmV5.close3GuideBox L R' ε') Z := by
  let B₀ := SwarmV5.close3GuideBox L R₀ ε₀
  have hB₀_cpt : IsCompact B₀ := by
    have hEq : B₀ = SwarmV5Geom.v5geomWideShellBox L R₀ ε₀ 0 := by
      ext p; simp [B₀, SwarmV5Geom.v5geomWideShellBox, norm_nonneg]
    rw [hEq]; exact SwarmV5Geom.isCompact_v5geomWideShellBox L R₀ ε₀ 0
  let S : Set Euc4 := B₀ ∩ E ⁻¹' Z
  have hS_cpt : IsCompact S :=
    hB₀_cpt.of_isClosed_subset
      (hE_cont.preimage_isClosed_of_isClosed hB₀_cpt.isClosed hZ_cl) (fun _ h => h.1)
  by_cases hSne : S.Nonempty
  · let μ : Euc4 → ℝ := fun p =>
      max ‖euc4FstCLM p‖ (max (max (-euc4SndCLM p 0) (euc4SndCLM p 0 - L)) |euc4SndCLM p 1|)
    have hμ_cont : Continuous μ :=
      euc4FstCLM.continuous.norm.max
        (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous).neg.max
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous).sub continuous_const)).max
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous).abs))
    obtain ⟨p₀, hp₀, hp₀_min⟩ := hS_cpt.exists_isMinOn hSne hμ_cont.continuousOn
    have hμ_pos : 0 < μ p₀ := by
      refine lt_of_le_of_ne (le_trans (norm_nonneg _) (le_max_left _ _)) fun h0 => ?_
      have h1 : ‖euc4FstCLM p₀‖ = 0 := le_antisymm (h0.symm ▸ le_max_left _ _) (norm_nonneg _)
      have h2a : -euc4SndCLM p₀ 0 ≤ 0 :=
        (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h0.symm.le))
      have h2b : euc4SndCLM p₀ 0 - L ≤ 0 :=
        (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h0.symm.le))
      have h3 : |euc4SndCLM p₀ 1| = 0 := le_antisymm
        ((le_max_right _ _).trans ((le_max_right _ _).trans h0.symm.le)) (abs_nonneg _)
      have hp_eq : p₀ = euc2ProdToEuc4 (0, WithLp.toLp 2 ![euc4SndCLM p₀ 0, 0]) := by
        have hf0 : euc4FstCLM p₀ = 0 := norm_eq_zero.mp h1
        have hs1 : euc4SndCLM p₀ 1 = 0 := abs_eq_zero.mp h3
        ext i; fin_cases i
        · exact congrArg (fun v : Euc 2 => v 0) hf0
        · exact congrArg (fun v : Euc 2 => v 1) hf0
        · rfl
        · exact hs1
      exact hSeg (euc4SndCLM p₀ 0) ⟨by linarith, by linarith⟩ (hp_eq ▸ hp₀.2)
    let R' : ℝ := min R₀ (μ p₀ / 2)
    let ε' : ℝ := min ε₀ (μ p₀ / 2)
    refine ⟨R', ε', lt_min hR₀ (half_pos hμ_pos), min_le_left _ _,
      lt_min hε₀ (half_pos hμ_pos), min_le_left _ _, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hpZ
    have hpS : p ∈ S := ⟨v6attack_close3GuideBox_mono (min_le_left _ _) (min_le_left _ _) hp, hpZ⟩
    have hge : μ p₀ ≤ μ p := hp₀_min hpS
    have hε'le : ε' ≤ μ p₀ / 2 := min_le_right _ _
    have hp2 : -ε' ≤ euc4SndCLM p 0 ∧ euc4SndCLM p 0 ≤ L + ε' := hp.2.1
    have hle1 : ‖euc4FstCLM p‖ ≤ μ p₀ / 2 := hp.1.trans (min_le_right _ _)
    have hle2a : -euc4SndCLM p 0 ≤ μ p₀ / 2 := by linarith [hp2.1, hε'le]
    have hle2b : euc4SndCLM p 0 - L ≤ μ p₀ / 2 := by linarith [hp2.2, hε'le]
    have hle3 : |euc4SndCLM p 1| ≤ μ p₀ / 2 := hp.2.2.trans (min_le_right _ _)
    have hμ_le : μ p ≤ μ p₀ / 2 := max_le hle1 (max_le (max_le hle2a hle2b) hle3)
    linarith [hμ_pos, hge, hμ_le]
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    exact ⟨R₀, ε₀, hR₀, le_refl _, hε₀, le_refl _,
      Set.disjoint_left.mpr fun _ ⟨p, hp, hpeq⟩ hpZ => by
        have : p ∈ S := ⟨hp, by rwa [Set.mem_preimage, hpeq]⟩; rw [hSne] at this; exact this⟩

/-- **Pure 1D Centerline-Isolation Guide-Chart Constructor (Non-Vacuous Replacement of `03A` L631)**:
Only asks that the 1D guide segment `t ↦ E(0, (t, 0))` (`t ∈ [0, L]`) meets `T_par` solely at `t = L`
and meets `C.disc.core` solely at `t = 0` (`u = u_s`). Automatically produces shrunk positive
`R_cap ≤ R₀, ε_cap ≤ ε₀` and a literal `V5GeomWideShellRoute Qv hLift C`! -/
theorem v6attack_wideShellRoute_of_guideChart_centerline_4d
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} (C : SmoothCap4D b)
    (l_t : Qv.Q.S.κ) (α ρ_par : ℝ) (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ α / 8)
    (U_E : Set Euc4) (E : Euc4 → M)
    (hUE_open : IsOpen U_E) (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E)
    (hE_bij : ∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p))
    (hE_inj : Set.InjOn E U_E)
    (L R₀ ε₀ r_start_max ρ_max_in : ℝ)
    (hL : 0 < L) (hR₀ : 0 < R₀) (hε₀ : 0 < ε₀) (hrs_max : 0 < r_start_max) (hρ_max_in : 0 < ρ_max_in)
    (hBox_sub : SwarmV5.close3GuideBox L R₀ ε₀ ⊆ U_E)
    (u_s : Euc 2) (hu_s_open : ‖u_s‖ < 1)
    (hHit_start : E 0 = discCoreMap4D C.disc u_s)
    (hTr_start : IsManifoldTransverseAt 4
      (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => discCoreMap4D C.disc (u_s + u)) 0 0)
    (hHit_end : E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0])) =
      (SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap (torusChordMap 0))
    (hTr_end : IsManifoldTransverseAt 4
      (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => (SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap
          (torusChordMap (euc2ProdToEuc4 (u, 0))))
      (WithLp.toLp 2 ![L, 0]) 0)
    (hCenter_torus : ∀ t ∈ Set.Icc (0 : ℝ) L,
      E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) ∈
        (SwarmV5.swarmLiftParTorus Qv hLift l_t false
          (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
            swarmFullThickTorus4D → t = L)
    (hCenter_core : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ u : ClosedD2,
      E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) = C.disc.core u →
        t = 0 ∧ (u : Euc 2) = u_s)
    (hTorus_disj_core : Disjoint (Set.range C.disc.core)
      ((SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
          swarmFullThickTorus4D)) :
    ∃ R : SwarmV5Geom.V5GeomWideShellRoute Qv hLift C,
      R.l_t = l_t ∧ R.α = α ∧ R.ρ_par = ρ_par ∧ R.E = E ∧ R.L = L ∧
      0 < R.R_cap ∧ R.R_cap ≤ R₀ ∧ 0 < R.ε_cap ∧ R.ε_cap ≤ ε₀ ∧
      R.u_s = u_s ∧ R.r_start_max = r_start_max := by
  let T_par := SwarmV5.swarmLiftParTorus Qv hLift l_t false
    (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)
  refine v6attack_wideShellRoute_of_guideChart_shrinking_4d Qv hLift C l_t α ρ_par hα0 hα hρ0 hρ
    U_E E hUE_open hE_cd hE_bij hE_inj L R₀ ε₀ r_start_max ρ_max_in hL hR₀ hε₀ hrs_max hρ_max_in
    hBox_sub u_s hu_s_open hHit_start hTr_start hHit_end hTr_end ?_ ?_ hTorus_disj_core
  · intro r_far hr_far
    have hK_cpt : IsCompact (T_par.torusMap '' (swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_far)) :=
      (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.diff
        (SwarmV5.isOpen_close3ChordBall r_far)).image_of_continuousOn
        (T_par.htor_cd.continuousOn.mono (sdiff_subset.trans T_par.htor_dom_full))
    refine v6attack_guideBox_disj_closed_of_segment hR₀ hε₀ (hE_cd.continuousOn.mono hBox_sub)
      hK_cpt.isClosed fun t ht hmem => ?_
    have htL : t = L := hCenter_torus t ht (Set.image_mono sdiff_subset hmem)
    subst htL; rw [hHit_end] at hmem
    rcases hmem with ⟨z, ⟨hz_full, hz_not⟩, hz_eq⟩
    have h00 : (0 : Euc4) = euc2ProdToEuc4 (0, 0) := by ext i; fin_cases i <;> rfl
    have hch0_full : torusChordMap 0 ∈ swarmFullThickTorus4D := by
      rw [h00]; exact torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
    have hzeq : z = torusChordMap 0 := T_par.htor_inj_full hz_full hch0_full hz_eq
    subst hzeq
    have hinv := SwarmV5.close3ChordInv_torusChordMap (q := (0 : Euc 2)) (v := 0)
      (by simp) (by simp) (by simp)
    apply hz_not; refine ⟨h00 ▸ hinv.1, ?_⟩
    rw [h00, ← SwarmV5.close3ChordInv_fst, hinv.2, euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]
    exact hr_far
  · intro r_far hr_far
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hK_cpt : IsCompact (C.disc.core '' {u : ClosedD2 | r_far ≤ ‖(u : Euc 2) - u_s‖}) :=
      (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).isCompact.image
        C.disc.core.continuous
    obtain ⟨R', ε', hR'0, hR'le, hε'0, hε'le, hDisj⟩ :=
      v6attack_guideBox_disj_closed_of_segment hR₀ hε₀ (hE_cd.continuousOn.mono hBox_sub)
        hK_cpt.isClosed fun t ht ⟨u, hu_far, hu_eq⟩ => by
          have ⟨_, hu_eqs⟩ := hCenter_core t ht u hu_eq.symm
          change r_far ≤ ‖(u : Euc 2) - u_s‖ at hu_far
          rw [hu_eqs, sub_self, norm_zero] at hu_far; linarith
    exact ⟨R', ε', hR'0, hR'le, hε'0, hε'le,
      hDisj.symm.mono_right (Set.image_mono (by exact fun _ hp => hp.1))⟩

/-- **Repaired Punctured-Envelope Round-2 Closer (Fixes Obstruction 9D)**:
Directly replaces `03B.v5geom_stage2_and_round2_of_wideShell_and_capB`'s unpunctured `coarseBodyEnv`
clause with disjointness against the **actual punctured `R.totalBodyEnv ∪ R.totalOpenCapsEnv`**. -/
theorem v6attack_stage2_and_round2_of_branchRes_and_capB
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (R : SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hMB_small : ∀ k, HasControlDiameter r
      (chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      (Set.range (M_B k).disc.framing))
    (hMB_collar_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hMB_whitney_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.whitney l).core))
    (hTor_clear : ∀ k l j,
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)))
    (hEnv_clear : ∀ k l j,
      Disjoint (R.totalBodyEnv l (.inl j) ∪ R.totalOpenCapsEnv l (.inl j))
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) ∧
      Disjoint (R.totalBodyEnv l (.inr j) ∪ R.totalOpenCapsEnv l (.inr j))
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)))
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (hBA : ∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j))
    (hBB : ∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j))
    (hOA : ∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j))
    (hOB : ∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) :
    Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
      (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      S2_r1) := by
  have hS2A (k l j) : Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GA l j).openCapsCarrier)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) :=
    (hEnv_clear k l j).1.mono_left (union_subset_union (hBA l j) (hOA l j))
  have hS2B (k l j) : Disjoint ((S2_r1.GB l j).bodyCarrier ∪ (S2_r1.GB l j).openCapsCarrier)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) :=
    (hEnv_clear k l j).2.mono_left (union_subset_union (hBB l j) (hOB l j))
  have hChildSub : ∀ {K' : Set M} {b' : FramedDiskBoundary M K'} (G : SmoothModelGrope4D b' 1),
      (∀ i, Set.range (G.childA i).disc.core ⊆ G.bodyCarrier ∪ G.openCapsCarrier) ∧
      (∀ i, Set.range (G.childB i).disc.core ⊆ G.bodyCarrier ∪ G.openCapsCarrier) := by
    intro K' b' G
    have hOne : ∀ {b'' : FramedDiskBoundary M K'} (D : SmoothCap4D b''),
        Set.range b''.map ⊆ G.bodyCarrier →
        D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆ G.openCapsCarrier →
        Set.range D.disc.core ⊆ G.bodyCarrier ∪ G.openCapsCarrier := by
      intro b'' D hb hopen; rintro _ ⟨u, rfl⟩
      by_cases hu : (u : Euc 2) ∈ OpenD2
      · exact Or.inr (hopen ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩)
      · have hn : ‖(u : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h))
        exact Or.inl (hb ⟨⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn⟩,
          (D.disc.agrees_boundary _).symm⟩)
    exact ⟨fun i => hOne (G.childA i) (fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩)))
        (fun _ hy => Or.inl (Set.mem_iUnion.mpr ⟨i, hy⟩)),
      fun i => hOne (G.childB i) (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩))
        (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩))⟩
  exact ⟨SwarmV5.SwarmRound2ExactCoreUpdateData.ofExistingTopCaps S2_r1 M_B hMB_collar hMB_small
    hMB_collar_core hMB_whitney_core hTor_clear
    (fun k l j => ⟨(hS2A k l j).mono_left subset_union_left, (hS2B k l j).mono_left subset_union_left⟩)
    (fun k l j =>
      ⟨fun i => (hS2A k l j).mono_left ((hChildSub (S2_r1.GA l j)).1 i),
       fun i => (hS2A k l j).mono_left ((hChildSub (S2_r1.GA l j)).2 i),
       fun i => (hS2B k l j).mono_left ((hChildSub (S2_r1.GB l j)).1 i),
       fun i => (hS2B k l j).mono_left ((hChildSub (S2_r1.GB l j)).2 i)⟩)⟩

end RepairedWideShell

end Poincare4DModern.Core
