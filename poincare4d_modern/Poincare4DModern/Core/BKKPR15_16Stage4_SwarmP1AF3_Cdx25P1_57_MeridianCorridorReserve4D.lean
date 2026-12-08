import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A1_ModelTaperSetup4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_36_SelectedLimitGlobalPlan4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61A_ActualDescentReserve4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_45_FarTorusBodyClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D

/-!
# Frontier #3 `Sub2.5` Joint Same-Body Closure — Module `Cdx25P1_57`: Joint ChildA + ChildB Meridian Corridor Reservation
(`BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_57_MeridianCorridorReserve4D`)

Constructs **ONE** concrete selected wide Case-A body `D : CdxUltra25SelectedWideBodyData Sel`
(chosen globally outside `∀ x j`, on the original `(G, Sel)`, under literal `V0Stage1ClearV3_ClosedLoc`)
that simultaneously carries:
1. Full `Nonempty (R2BSub25ChildAShellSpecV3 D.Body)` (hence `Nonempty (Extra05ESub25ChildAData D.Body)`), AND
2. Full pre-body reservation in `D.W.Z` and `D.B` for ALL THREE compact ChildB meridian-corridor boxes on every
   active Stage-1 torus:
   - `K_rise p`: `α ∈ [1/4, 5/2], |ψ| ≤ 1/8, 1 ≤ ‖v‖ ≤ 1 + μ/4` (covers `GlideMid` rise + Zone 2),
   - `K_shelf p`: `α ∈ [τ_m/2, 1/4], |ψ| ≤ 1/8, 1 + μ/8 ≤ ‖v‖ ≤ 1 + μ/4` (covers `GlideMid` Zone 3 + `Turn4`),
   - `K_des p`: `cdxUltra25_selectedDescentReserve D.W p τ_m` (covers `Ascent` up to `1 + ε_s - ε_t0`),
   so that every `K_rise p`, `K_shelf p`, and strict `K_des p` clears `⋃ x, (D.B.branch x).bodyEnv`,
   `cdxUltra25_fixedShellObs`, every `S1.B.swarmRetainedBase`, and every `SwarmV5.swarmRound2ExactDualCore`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Compact 4D Meridian Box & Elementary Trig/Radial Clearances -/

section MeridianBoxPrims

/-- Compact 4D meridian box in Stage-1 torus coordinates:
`α ∈ [α_lo, α_hi]`, `|ψ| ≤ ψ_rad`, `‖v‖ ∈ [r_lo, r_hi]`. -/
def cdx25p1_meridianBox4D (α_lo α_hi ψ_rad r_lo r_hi : ℝ) : Set Euc4 :=
  {z | ∃ (α ψ : ℝ) (v : Euc 2),
    α_lo ≤ α ∧ α ≤ α_hi ∧ |ψ| ≤ ψ_rad ∧ r_lo ≤ ‖v‖ ∧ ‖v‖ ≤ r_hi ∧
    z = torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v}

lemma cdx25p1_meridianBox4D_isCompact (α_lo α_hi ψ_rad r_lo r_hi : ℝ) :
    IsCompact (cdx25p1_meridianBox4D α_lo α_hi ψ_rad r_lo r_hi) := by
  let K_dom : Set ((ℝ × ℝ) × Euc 2) :=
    (Icc α_lo α_hi ×ˢ Icc (-ψ_rad) ψ_rad) ×ˢ
      (Metric.closedBall (0 : Euc 2) r_hi ∩ {v : Euc 2 | r_lo ≤ ‖v‖})
  have hv : IsCompact (Metric.closedBall (0 : Euc 2) r_hi ∩ {v : Euc 2 | r_lo ≤ ‖v‖}) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm)) inter_subset_left
  have hK : IsCompact K_dom := (isCompact_Icc.prod isCompact_Icc).prod hv
  let F (p : (ℝ × ℝ) × Euc 2) : Euc4 :=
    torusThickMap (rotAngle2D p.1.1 torusAntiE0) (rotAngle2D p.1.2 torusBaseE0) p.2
  have hF : Continuous F :=
    s32c_torusThickMap_continuous.comp
      (((contDiff_rotAngle2D.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const)).prodMk
        (contDiff_rotAngle2D.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const))).prodMk
        continuous_snd)
  have hEq : F '' K_dom = cdx25p1_meridianBox4D α_lo α_hi ψ_rad r_lo r_hi := by
    ext z; constructor
    · rintro ⟨⟨⟨α, ψ⟩, v⟩, ⟨⟨hα, hψ⟩, hv1, hv2⟩, rfl⟩
      exact ⟨α, ψ, v, hα.1, hα.2, abs_le.mpr hψ, hv2, mem_closedBall_zero_iff.mp hv1, rfl⟩
    · rintro ⟨α, ψ, v, hα1, hα2, hψ, hr1, hr2, rfl⟩
      exact ⟨((α, ψ), v), ⟨⟨⟨hα1, hα2⟩, abs_le.mp hψ⟩, mem_closedBall_zero_iff.mpr hr2, hr1⟩, rfl⟩
  rw [← hEq]
  exact hK.image hF

lemma cdx25p1_meridianBox4D_coords {α_lo α_hi ψ_rad r_lo r_hi : ℝ}
    (hr_hi : r_hi < 2) {z : Euc4} (hz : z ∈ cdx25p1_meridianBox4D α_lo α_hi ψ_rad r_lo r_hi) :
    z ∈ torusThickOpenDom ∧ r_lo ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ ≤ r_hi := by
  obtain ⟨α, ψ, v, _, _, _, hr1, hr2, rfl⟩ := hz
  have hθ : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hv (i : Fin 2) : |v i| < 2 := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le v i).trans_lt (hr2.trans_lt hr_hi)
  have hI := torusThickInv_leftInverse_open hθ hφ (hv 0) (hv 1)
  exact ⟨hI.2.2.2, hI.2.2.1.symm ▸ hr1, hI.2.2.1.symm ▸ hr2⟩

/-- Elementary trigonometric bounds on `[0, 5/2]`:
1. `(7/16)^2 ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖^2` for all `α ∈ [0, 5/2]`.
2. `1/8 < Real.sin (1/4)` and `Real.sin θ_min ≤ Real.sin α` for `0 < θ_min ≤ 1/4`, `α ∈ [θ_min, 5/2]`. -/
lemma cdx25p1_exposed_angle_of_le_five_halves {α : ℝ} (h0 : 0 ≤ α) (hhi : α ≤ 5 / 2) :
    (7 / 16 : ℝ) ^ 2 ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 := by
  have h56 : (5 / 2 : ℝ) ≤ 5 * Real.pi / 6 := by linarith [Real.pi_gt_three]
  have hc := Real.strictAntiOn_cos.antitoneOn
    (show α ∈ Icc 0 Real.pi from ⟨h0, hhi.trans (by linarith [Real.pi_gt_three])⟩)
    (show 5 * Real.pi / 6 ∈ Icc 0 Real.pi from ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    (hhi.trans h56)
  rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six] at hc
  have hsqrt3 : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [rotAngle2D_torusAntiE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, sub_zero]
  nlinarith [Real.cos_sq_add_sin_sq α, hc, hsqrt3]

lemma cdx25p1_sin_one_fourth_gt : (1 / 8 : ℝ) < Real.sin (1 / 4) := by
  have h := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 4 by norm_num)
  linarith

lemma cdx25p1_sin_ge_of_Icc_five_halves {θ_min α : ℝ} (hθ0 : 0 < θ_min) (hθhi : θ_min ≤ 1 / 4)
    (hα1 : θ_min ≤ α) (hα2 : α ≤ 5 / 2) :
    Real.sin θ_min ≤ Real.sin α := by
  rcases le_total α (Real.pi / 2) with hle | hge
  · exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_pos], hle⟩ hα1
  · rw [← Real.sin_pi_sub α]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_gt_three], by linarith⟩
      (by linarith [Real.pi_gt_three])

/-- Any point in `cdx25p1_meridianBox4D` with `r_hi ≤ 1 + μ/4` and `μ ≤ ε_s - ε_t0` is completely disjoint
from the wide pinched shell `cdxUltra25_widePinchedA ... '' swarmFullThickTorus4D`! -/
lemma cdx25p1_meridianBox4D_disj_wideShell
    {α_lo α_hi ψ_rad r_lo r_hi μ τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ : 0 < μ) (hμ_le : μ ≤ ε_s - ε_t0) (hr_hi : r_hi ≤ 1 + μ / 4) :
    Disjoint (cdx25p1_meridianBox4D α_lo α_hi ψ_rad r_lo r_hi)
      (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
  have hr_hi_lt2 : r_hi < 2 := by linarith [hp.hεs_le, hp.hεt0_pos]
  have hC_old : Disjoint (cdx25p1_meridianBox4D α_lo α_hi ψ_rad r_lo r_hi)
      (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
    rw [Set.disjoint_left]; intro z hz hsh
    have hu := (cdx25p1_meridianBox4D_coords hr_hi_lt2 hz).2.2
    have hl := cdxUltra25_oldShell_radial_lower hp sgn z hsh
    linarith
  have hTr := cdxUltra25_radialTaper_transport_caseA (lo := 1 + μ / 4) (hi := 1 + μ / 2)
    (by linarith) (by linarith) hp sgn (by linarith) hC_old
  refine hTr.mono_left fun z hz => ?_
  have hr_le := (cdx25p1_meridianBox4D_coords hr_hi_lt2 hz).2.2.trans hr_hi
  exact ⟨z, hz, cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith) hr_le⟩

private lemma cdx25p1_farFoot_no_A (θ : ℝ) (q : attachingRegion) :
    torusBasisAMap q ∉ cdxUltra25_lowDescentFoot θ := by
  intro h
  have hφ : 0 ≤ (torusThickInvPhi (torusBasisAMap q)) 0 := h.2.2
  have hInv := torusThickInv_leftInverse (θ := q.1.1.1)
    (φ := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0)
    (v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0)
    (mem_sphere_zero_iff_norm.mp q.2)
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_rotAngle2D, norm_torusBaseE0])
  unfold torusBasisAMap at hφ
  rw [hInv.2.1, rotAngle2D_torusAntiE0] at hφ
  have hq0 : |(q.1.2 : Euc 2) 0| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (q.1.2 : Euc 2) (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hq0).1, Real.pi_gt_three],
      by linarith [(abs_le.mp hq0).2, Real.pi_gt_three]⟩
  simp at hφ; linarith

private lemma cdx25p1_farFoot_no_B {θ : ℝ} (hθ : 1 / 8 < Real.sin θ) (q : attachingRegion) :
    torusBasisBMap q ∉ cdxUltra25_lowDescentFoot θ := by
  intro h
  have hθ1 : (torusThickInvTheta (torusBasisBMap q)) 1 ≤ -Real.sin θ := h.2.1
  have hInv := torusThickInv_leftInverse
    (θ := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0)
    (φ := q.1.1.1)
    (v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0)
    (by rw [norm_rotAngle2D, norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp q.2)
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
  unfold torusBasisBMap at hθ1
  rw [hInv.1, rotAngle2D_torusAntiE0] at hθ1
  have hq0 : |(q.1.2 : Euc 2) 0| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (q.1.2 : Euc 2) (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  have hn : |Real.sin ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0)| ≤ 1 / 8 :=
    Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith)
  simp at hθ1; linarith [(abs_le.mp hn).2]

/-- On a far foot with `1/8 < Real.sin θ`, the Stage-1 torus image clears the ENTIRE
`cdxUltra25_genericCoreSeamUnion G` (both cores AND attaching seams!). -/
lemma cdx25p1_farFoot_clear_genericCoreSeamUnion
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) {θ : ℝ} (hθ : 1 / 8 < Real.sin θ) :
    Disjoint ((S1.t k).torusMap j '' cdxUltra25_lowDescentFoot θ)
      (cdxUltra25_genericCoreSeamUnion G) := by
  rw [Set.disjoint_left]
  rintro y ⟨z, hz, rfl⟩ hU
  obtain ⟨x, hx⟩ := mem_iUnion.mp hU
  rcases hx with hCore | ⟨q, hq⟩
  · exact Set.disjoint_left.mp (cdxUltra25_lowDescentFoot_clear_generic_cores G k j (by linarith))
      ⟨z, hz, rfl⟩ (mem_iUnion.mpr ⟨x, hCore⟩)
  · have hBdy : (s2bParBdry x).map q = (S1.t k).torusMap j z := hq
    have hpTor := cdxUltra25_parallel_seam_subset_own_torus x ⟨q, hBdy⟩
    by_cases hk : x.1 = k
    · obtain ⟨k', ⟨i, hi⟩⟩ := x; dsimp only at hk; subst k'
      rcases i with i | i
      · let j' := i.cast (sep.hG_eq k)
        have hMap : (S1.t k).torusMap j' (torusBasisAMap q) = (S1.t k).torusMap j z := hBdy
        have hMem := s2bCollarOutPt_mem_model false q
        by_cases hj : j' = j
        · subst j
          have heq := (S1.t k).htor_inj j' hMem hz.1 hMap
          have heq' : torusBasisAMap q = z := by simpa using heq
          exact cdx25p1_farFoot_no_A θ q (heq'.symm ▸ hz)
        · exact Set.disjoint_left.mp ((S1.t k).htor_pw hj) ⟨_, hMem, hMap⟩ ⟨_, hz.1, rfl⟩
      · let j' := i.cast (sep.hG_eq k)
        have hMap : (S1.t k).torusMap j' (torusBasisBMap q) = (S1.t k).torusMap j z := hBdy
        have hMem := s2bCollarOutPt_mem_model true q
        by_cases hj : j' = j
        · subst j
          have heq := (S1.t k).htor_inj j' hMem hz.1 hMap
          have heq' : torusBasisBMap q = z := by simpa using heq
          exact cdx25p1_farFoot_no_B hθ q (heq'.symm ▸ hz)
        · exact Set.disjoint_left.mp ((S1.t k).htor_pw hj) ⟨_, hMem, hMap⟩ ⟨_, hz.1, rfl⟩
    · have htx : (S1.t k).torusMap j z ∈ (S1.T x.1).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1, hpTor⟩)
      have htk : (S1.t k).torusMap j z ∈ (S1.T k).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, z, hz.1, rfl⟩)
      exact Set.disjoint_left.mp (S1.stage1_pw hk) htx htk

/-- Pre-`W` uniform positive radius margin for BOTH `K_rise` (`α ∈ [1/4, 5/2], 1 ≤ ‖v‖ ≤ 1 + μ/4`)
and `K_shelf` (`α ∈ [θ_min, 1/4], 1 + μ/8 ≤ ‖v‖ ≤ 1 + μ/4`) on a single Stage-1 torus `t`. -/
lemma cdx25p1_exists_meridianBox_preMargins
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {θ_min : ℝ} (hθ0 : 0 < θ_min) (hθhi : θ_min ≤ 1 / 4) :
    ∃ lim : ℝ, 0 < lim ∧
      ∀ {μ : ℝ}, 0 < μ → μ < lim →
        let B_rise := cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + μ / 4)
        let B_shelf := cdx25p1_meridianBox4D θ_min (1 / 4) (1 / 8) (1 + μ / 8) (1 + μ / 4)
        B_rise ⊆ V.V_inj t ∧ B_shelf ⊆ V.V_inj t ∧
        (S1.t t.1).torusMap t.2.1 '' B_rise ⊆ V.U_tor t ∧
        (S1.t t.1).torusMap t.2.1 '' B_shelf ⊆ V.U_tor t ∧
        Disjoint ((S1.t t.1).torusMap t.2.1 '' B_rise) (cdxUltra25_genericCoreSeamUnion G) ∧
        Disjoint ((S1.t t.1).torusMap t.2.1 '' B_shelf) (cdxUltra25_genericCoreSeamUnion G) ∧
        Disjoint ((S1.t t.1).torusMap t.2.1 '' B_rise) (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
        Disjoint ((S1.t t.1).torusMap t.2.1 '' B_shelf) (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
        Disjoint ((S1.t t.1).torusMap t.2.1 '' B_shelf) (⋃ l, (S1.T l).stage.toThickened.thickening) ∧
        (∀ z ∈ B_rise, 1 < ‖torusThickInvV z‖ →
          (S1.t t.1).torusMap t.2.1 z ∉ ⋃ l, (S1.T l).stage.toThickened.thickening) := by
  -- 1. Thickening margin into `V.V_inj t`:
  obtain ⟨a_V, haV0, hV_th⟩ :=
    s2b_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open (V.hVinj_open t) (V.hMod_Vinj t)
  -- 2. Fixed-obstacle exterior margin (`cdxUltra25_exists_exterior_fixed_clear`):
  obtain ⟨a_fix, hafix0, hFix_cl⟩ :=
    cdxUltra25_exists_exterior_fixed_clear hFull hCr hClear sep t.1 t.2.1 t.2.2
  -- 3. `K_rise` core+seam margin around `cdxUltra25_lowDescentFoot (1/4)`:
  let U_farCore : Set Euc4 :=
    (S1.t t.1).torusOpenDom t.2.1 ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' (cdxUltra25_genericCoreSeamUnion G)ᶜ
  have hUfc_open : IsOpen U_farCore :=
    ((S1.t t.1).htor_cd t.2.1).continuousOn.isOpen_inter_preimage ((S1.t t.1).htor_open t.2.1)
      (cdxUltra25_genericCoreSeamUnion_closed G).isOpen_compl
  have hFfar_sub : cdxUltra25_lowDescentFoot (1 / 4) ⊆ U_farCore := fun z hz =>
    ⟨(S1.t t.1).htor_dom t.2.1 hz.1, fun h =>
      Set.disjoint_left.mp (cdx25p1_farFoot_clear_genericCoreSeamUnion G t.1 t.2.1 cdx25p1_sin_one_fourth_gt)
        ⟨z, hz, rfl⟩ h⟩
  obtain ⟨a_fc, hafc0, hFc_th⟩ :=
    (cdxUltra25_lowDescentFoot_compact (1 / 4)).exists_thickening_subset_open hUfc_open hFfar_sub
  -- 4. `K_shelf` generic-core margin around `cdxUltra25_lowDescentFoot θ_min`:
  let Z_cores : Set M := ⋃ x, Set.range (G.C x).disc.core
  have hZcores_cl : IsClosed Z_cores :=
    (G.lf.subset fun x => (G.C x).disc.range_core_subset).isClosed_iUnion
      fun x => (isCompact_range (G.C x).disc.core.continuous).isClosed
  let U_shCore : Set Euc4 := (S1.t t.1).torusOpenDom t.2.1 ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' Z_coresᶜ
  have hUsc_open : IsOpen U_shCore :=
    ((S1.t t.1).htor_cd t.2.1).continuousOn.isOpen_inter_preimage ((S1.t t.1).htor_open t.2.1)
      hZcores_cl.isOpen_compl
  have hsin_θ : 0 < Real.sin θ_min :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_gt_three])
  have hFsh_sub : cdxUltra25_lowDescentFoot θ_min ⊆ U_shCore := fun z hz =>
    ⟨(S1.t t.1).htor_dom t.2.1 hz.1, fun h =>
      Set.disjoint_left.mp (cdxUltra25_lowDescentFoot_clear_generic_cores G t.1 t.2.1 hsin_θ)
        ⟨z, hz, rfl⟩ h⟩
  obtain ⟨a_sc, hasc0, hSc_th⟩ :=
    (cdxUltra25_lowDescentFoot_compact θ_min).exists_thickening_subset_open hUsc_open hFsh_sub
  let lim : ℝ := min (min a_V a_fix) (min (min a_fc a_sc) (1 / 4))
  refine ⟨lim, lt_min (lt_min haV0 hafix0) (lt_min (lt_min hafc0 hasc0) (by norm_num)), ?_⟩
  intro μ hμ0 hμ_lt B_rise B_shelf
  have hμ_V : μ < a_V := hμ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hμ_fix : μ < a_fix := hμ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hμ_fc : μ < a_fc := hμ_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hμ_sc : μ < a_sc := hμ_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hμ_14 : μ < 1 / 4 := hμ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpt_proj : ∀ {θ_lo α ψ : ℝ} {v : Euc 2},
      0 < θ_lo → θ_lo ≤ 1 / 4 → θ_lo ≤ α → α ≤ 5 / 2 → |ψ| ≤ 1 / 8 → ‖v‖ ≤ 1 + μ / 4 →
      ∃ z₀ ∈ cdxUltra25_lowDescentFoot θ_lo,
        dist (torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v) z₀ < μ ∧
        (7 / 16 : ℝ) ^ 2 ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2 := by
    intro θ_lo α ψ v hlo0 hlohi hα1 hα2 hψ hv
    let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    obtain ⟨v₀, hv₀, hd⟩ := r2b_torusThickMap_dist_v_proj (θ := Θ) (φ := Φ) (v := v) (ε := μ / 8)
      (by linarith) (by linarith)
    have hQ0 := cdx25p1_exposed_angle_of_le_five_halves (by linarith) hα2
    have hQ : (7 / 16 : ℝ) ^ 2 ≤ ‖Θ.1 - torusBaseE0‖ ^ 2 + ‖Φ.1 - torusBaseE0‖ ^ 2 := by
      change (7 / 16 : ℝ) ^ 2 ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 + _
      linarith [sq_nonneg ‖Φ.1 - torusBaseE0‖]
    have hSin := cdx25p1_sin_ge_of_Icc_five_halves hlo0 hlohi hα1 hα2
    have hCos : 0 ≤ Real.cos ψ := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_le.mp hψ).1, Real.pi_gt_three],
        by linarith [(abs_le.mp hψ).2, Real.pi_gt_three]⟩).le
    have hFoot : torusThickMap Θ.1 Φ.1 v₀ ∈ cdxUltra25_lowDescentFoot θ_lo := by
      refine ⟨(cdxUltra25_thickMap_mem_exposedTorus Θ Φ ⟨v₀, mem_closedBall_zero_iff.mpr hv₀⟩ hQ).1, ?_⟩
      have hI := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 Θ) (norm_eq_one_of_boundaryS1 Φ) hv₀
      change (torusThickInvTheta _) 1 ≤ _ ∧ 0 ≤ (torusThickInvPhi _) 0
      rw [hI.1, hI.2.1]
      exact ⟨by simpa [Θ, rotAngle2D_torusAntiE0] using neg_le_neg hSin,
        by simpa [Φ, rotAngle2D_torusBaseE0] using hCos⟩
    exact ⟨torusThickMap Θ.1 Φ.1 v₀, hFoot, hd.trans_lt (by linarith), hQ⟩
  have hBr_V : B_rise ⊆ V.V_inj t := fun z hz => by
    obtain ⟨α, ψ, v, hα1, hα2, hψ, _, hr2, rfl⟩ := hz
    obtain ⟨z₀, hz₀, hd, _⟩ := hpt_proj (by norm_num) le_rfl hα1 hα2 hψ hr2
    exact hV_th (Metric.mem_thickening_iff.mpr ⟨z₀, hz₀.1, hd.trans hμ_V⟩)
  have hBs_V : B_shelf ⊆ V.V_inj t := fun z hz => by
    obtain ⟨α, ψ, v, hα1, hα2, hψ, _, hr2, rfl⟩ := hz
    obtain ⟨z₀, hz₀, hd, _⟩ := hpt_proj hθ0 hθhi hα1 (hα2.trans (by norm_num)) hψ hr2
    exact hV_th (Metric.mem_thickening_iff.mpr ⟨z₀, hz₀.1, hd.trans hμ_V⟩)
  have hBr_U : (S1.t t.1).torusMap t.2.1 '' B_rise ⊆ V.U_tor t :=
    (Set.image_mono hBr_V).trans (V.hVinj_Utor t)
  have hBs_U : (S1.t t.1).torusMap t.2.1 '' B_shelf ⊆ V.U_tor t :=
    (Set.image_mono hBs_V).trans (V.hVinj_Utor t)
  have hBr_fix : Disjoint ((S1.t t.1).torusMap t.2.1 '' B_rise) (cdxUltra25_fixedShellObs sep t.1 t.2.1) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, v, hα1, hα2, hψ, _, hr2, rfl⟩ := hz
    obtain ⟨_, _, _, hQ⟩ := hpt_proj (by norm_num) le_rfl hα1 hα2 hψ hr2
    exact (hFix_cl ⟨rotAngle2D α torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      ⟨rotAngle2D ψ torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      v (μ / 8) (by linarith) (by linarith) hQ (by linarith)).2
  have hBs_fix : Disjoint ((S1.t t.1).torusMap t.2.1 '' B_shelf) (cdxUltra25_fixedShellObs sep t.1 t.2.1) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, v, hα1, hα2, hψ, _, hr2, rfl⟩ := hz
    obtain ⟨_, _, _, hQ⟩ := hpt_proj hθ0 hθhi hα1 (hα2.trans (by norm_num)) hψ hr2
    exact (hFix_cl ⟨rotAngle2D α torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      ⟨rotAngle2D ψ torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      v (μ / 8) (by linarith) (by linarith) hQ (by linarith)).2
  have hGt1_stage1 : ∀ {z : Euc4}, z ∈ V.V_inj t →
      (S1.t t.1).torusMap t.2.1 z ∉ cdxUltra25_fixedShellObs sep t.1 t.2.1 →
      1 < ‖torusThickInvV z‖ →
      (S1.t t.1).torusMap t.2.1 z ∉ ⋃ l, (S1.T l).stage.toThickened.thickening := by
    intro z hzV hnoFix hgt1 hmem
    obtain ⟨l, hl⟩ := mem_iUnion.mp hmem
    by_cases hlk : l = t.1
    · subst hlk
      rw [S1.stage1_thickening_eq] at hl
      rcases hl with hBase | hTor
      · exact hnoFix (Or.inl (Or.inl (Or.inl (Or.inr hBase))))
      · obtain ⟨j', z', hz'M, hEq⟩ := mem_iUnion.mp hTor
        by_cases hj : j' = t.2.1
        · subst hj
          have hzz' : z = z' := V.hVinj_inj t hzV (V.hMod_Vinj t hz'M) hEq.symm
          rw [hzz'] at hgt1
          rcases hz'M with ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
          have hv := mem_closedBall_zero_iff.mp v.2
          have hI := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hv
          change 1 < ‖torusThickInvV (torusThickMap θ.1 φ.1 v.1)‖ at hgt1
          rw [hI.2.2] at hgt1; linarith
        · exact hnoFix (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j', hj⟩, z', hz'M, hEq⟩))))))
    · exact hnoFix (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩))))))))
  have hBs_stage1 : Disjoint ((S1.t t.1).torusMap t.2.1 '' B_shelf)
      (⋃ l, (S1.T l).stage.toThickened.thickening) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
    have hr1 : 1 < ‖torusThickInvV z‖ := by
      have := (cdx25p1_meridianBox4D_coords (by linarith : 1 + μ / 4 < 2) hz).2.1; linarith
    exact hGt1_stage1 (hBs_V hz) (fun h => Set.disjoint_left.mp hBs_fix ⟨z, hz, rfl⟩ h) hr1
  have hBr_core : Disjoint ((S1.t t.1).torusMap t.2.1 '' B_rise) (cdxUltra25_genericCoreSeamUnion G) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, v, hα1, hα2, hψ, _, hr2, rfl⟩ := hz
    obtain ⟨z₀, hz₀, hd, _⟩ := hpt_proj (by norm_num) le_rfl hα1 hα2 hψ hr2
    exact (hFc_th (Metric.mem_thickening_iff.mpr ⟨z₀, hz₀, hd.trans hμ_fc⟩)).2
  have hBs_core : Disjoint ((S1.t t.1).torusMap t.2.1 '' B_shelf) (cdxUltra25_genericCoreSeamUnion G) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hbad
    obtain ⟨x, hx⟩ := mem_iUnion.mp hbad
    rcases hx with hCore | hSeam
    · obtain ⟨α, ψ, v, hα1, hα2, hψ, _, hr2, rfl⟩ := hz
      obtain ⟨z₀, hz₀, hd, _⟩ := hpt_proj hθ0 hθhi hα1 (hα2.trans (by norm_num)) hψ hr2
      exact (hSc_th (Metric.mem_thickening_iff.mpr ⟨z₀, hz₀, hd.trans hμ_sc⟩)).2 (mem_iUnion.mpr ⟨x, hCore⟩)
    · have hTor := cdxUltra25_parallel_seam_subset_own_torus x hSeam
      have hST : (S1.t t.1).torusMap t.2.1 z ∈ (S1.T x.1).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1, hTor⟩)
      exact Set.disjoint_left.mp hBs_stage1 ⟨z, hz, rfl⟩ (mem_iUnion.mpr ⟨x.1, hST⟩)
  exact ⟨hBr_V, hBs_V, hBr_U, hBs_U, hBr_core, hBs_core, hBr_fix, hBs_fix, hBs_stage1,
    fun z hz hgt => hGt1_stage1 (hBr_V hz) (fun h => Set.disjoint_left.mp hBr_fix ⟨z, hz, rfl⟩ h) hgt⟩

end MeridianBoxPrims

/-! ## Section 2: Jointly-Reserved Selected Wide Case-A Body with `R2BSub25ChildAShellSpecV3` & Meridian Corridors -/

section JointReservedBody

private def cdx25p1_57_trOpp
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    (TG : ∀ y (hyA : y.2.1.isRight = false), Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel V y hyA)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
      (V.V_inj (s2bParBranchTorusIdx y))
      (G.C (s2bOppBranch y))
      (!y.2.1.isRight) :=
  match y with
  | ⟨k, ⟨.inl i, hi⟩⟩ => (TG ⟨k, ⟨.inl i, hi⟩⟩ rfl).tr_opp
  | ⟨k, ⟨.inr i, hi⟩⟩ =>
      Classical.choice (s2b_exists_parBranch_collarTransition G V ⟨k, ⟨.inl i, hi⟩⟩)

private def cdx25p1_57_castEntryBundle
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    (TG : ∀ y (hyA : y.2.1.isRight = false), Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel V y hyA)
    {y₀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hEq : y = y₀) (hy₀ : y₀.2.1.isRight = false)
    {τ φ s ε_s ε_t0 ε_t1 r_n r_hi tol₁ tol₂ : ℝ} {sgn : Bool}
    (htol : tol₁ = tol₂)
    (E : R2BChildAEntryBundle (isB := false) (TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₁) :
    R2BChildAEntryBundle (isB := y.2.1.isRight) (cdx25p1_57_trOpp TG y)
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₂ := by
  subst hEq; subst htol
  rcases y with ⟨k, ⟨i | i, hi⟩⟩
  · exact E
  · exact absurd hy₀ (by simp [Sum.isRight])

private lemma cdx25p1_57_castEntryBundle_cLam
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    (TG : ∀ y (hyA : y.2.1.isRight = false), Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel V y hyA)
    {y₀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hEq : y = y₀) (hy₀ : y₀.2.1.isRight = false)
    {τ φ s ε_s ε_t0 ε_t1 r_n r_hi tol₁ tol₂ : ℝ} {sgn : Bool}
    (htol : tol₁ = tol₂)
    (E : R2BChildAEntryBundle (isB := false) (TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₁) :
    (cdx25p1_57_castEntryBundle TG hEq hy₀ htol E).c_Lam = E.c_Lam := by
  subst hEq; subst htol
  rcases y with ⟨k, ⟨i | i, hi⟩⟩
  · rfl
  · exact absurd hy₀ (by simp [Sum.isRight])

private lemma cdx25p1_57_castEntryBundle_straightMap
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    (TG : ∀ y (hyA : y.2.1.isRight = false), Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel V y hyA)
    {y₀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hEq : y = y₀) (hy₀ : y₀.2.1.isRight = false)
    {τ φ s ε_s ε_t0 ε_t1 r_n r_hi tol₁ tol₂ : ℝ} {sgn : Bool}
    (htol : tol₁ = tol₂)
    (E : R2BChildAEntryBundle (isB := false) (TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi tol₁) (z : Euc4) :
    r2b_09b_straightEntryMap (isB := y.2.1.isRight) (cdx25p1_57_trOpp TG y)
      τ φ s ε_s ε_t0 ε_t1 sgn (cdx25p1_57_castEntryBundle TG hEq hy₀ htol E).c_Lam z =
    r2b_09b_straightEntryMap (isB := false) (TG y₀ hy₀).tr_opp
      τ φ s ε_s ε_t0 ε_t1 sgn E.c_Lam z := by
  subst hEq; subst htol
  rcases y with ⟨k, ⟨i | i, hi⟩⟩
  · rfl
  · exact absurd hy₀ (by simp [Sum.isRight])

private lemma cdx25p1_57_Mopp_framing_of_false
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) {isB : Bool} (his : isB = false) :
    (r2bChildAMOppCap sep l isB).disc.framing = (sep.M_B1 l).disc.framing := by
  subst his; rfl

private lemma cdx25p1_57_shellPinched_eq_of_idx_eq
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {y y₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (hEq : y = y₀)
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (u : Euc4) :
    (S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1
      (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn u) =
    (S1.t (s2bParBranchTorusIdx y₀).1).torusMap (s2bParBranchTorusIdx y₀).2.1
      (s2bShellPinched y₀.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn u) := by
  subst hEq; rfl

private lemma cdx25p1_57_oppExtMap_eq_of_idx_eq
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    {y y₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (hEq : y = y₀) (q : Euc4) :
    (G.C (s2bOppBranch y)).disc.extMap q = (G.C (s2bOppBranch y₀)).disc.extMap q := by
  subst hEq; rfl

/-- Jointly-reserved selected wide Case-A body contract carrying BOTH `R2BSub25ChildAShellSpecV3 D.Body`
AND full compact meridian-corridor reservations (`K_rise`, `K_shelf`, `K_des`) for every puncture `p`. -/
structure Cdx25p1JointMeridianReservedBodyProps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (D : CdxUltra25SelectedWideBodyData Sel) : Prop where
  hSpecV3 : Nonempty (R2BSub25ChildAShellSpecV3 D.Body)
  hSlab : Sub25ChildAGlueSlabSepProps D.W.old
  hEps_tau : ∀ p, D.W.old.ε_s p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2
  hWideV : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
    cdxUltra25_widePinchedA (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
      (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
      D.V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
  hKrise_sub_Vinj : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := D.W.old.ε_min_tor t
    cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + μ / 4) ⊆ D.V.V_inj t
  hKshelf_sub_Vinj : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let μ := D.W.old.ε_min_tor t
    let τ_m := sub25ChildAGlue_tauMin Sel y
    cdx25p1_meridianBox4D (τ_m / 2) (1 / 4) (1 / 8) (1 + μ / 8) (1 + μ / 4) ⊆ D.V.V_inj t
  hKdes_sub_Vinj : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let μ := D.W.old.ε_min_tor t
    let τ_m := sub25ChildAGlue_tauMin Sel y
    cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
      cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p) (τ_m / 64)
        (1 + μ / 4) (1 + D.W.old.ε_s p - D.W.old.ε_t0 p) ⊆ D.V.V_inj t
  hKrise_cpt : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := D.W.old.ε_min_tor t
    IsCompact ((S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + μ / 4))
  hKshelf_cpt : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let μ := D.W.old.ε_min_tor t
    let τ_m := sub25ChildAGlue_tauMin Sel y
    IsCompact ((S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (τ_m / 2) (1 / 4) (1 / 8) (1 + μ / 8) (1 + μ / 4))
  hKdes_cpt : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    IsCompact (cdxUltra25_selectedDescentReserve D.W p (sub25ChildAGlue_tauMin Sel y))
  hKrise_sub_Utor : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := D.W.old.ε_min_tor t
    (S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + μ / 4) ⊆ D.V.U_tor t
  hKshelf_sub_Utor : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let μ := D.W.old.ε_min_tor t
    let τ_m := sub25ChildAGlue_tauMin Sel y
    (S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (τ_m / 2) (1 / 4) (1 / 8) (1 + μ / 8) (1 + μ / 4) ⊆ D.V.U_tor t
  hKdes_sub_Utor : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    cdxUltra25_selectedDescentReserve D.W p (sub25ChildAGlue_tauMin Sel y) ⊆ D.V.U_tor t
  hKrise_fixed : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := D.W.old.ε_min_tor t
    Disjoint ((S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + μ / 4))
      (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hKshelf_fixed : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let μ := D.W.old.ε_min_tor t
    let τ_m := sub25ChildAGlue_tauMin Sel y
    Disjoint ((S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (τ_m / 2) (1 / 4) (1 / 8) (1 + μ / 8) (1 + μ / 4))
      (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hKdes_fixed : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    Disjoint (cdxUltra25_selectedDescentReserve D.W p (sub25ChildAGlue_tauMin Sel y))
      (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hKshelf_stage1 : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let μ := D.W.old.ε_min_tor t
    let τ_m := sub25ChildAGlue_tauMin Sel y
    Disjoint ((S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (τ_m / 2) (1 / 4) (1 / 8) (1 + μ / 8) (1 + μ / 4))
      (⋃ l, (S1.T l).stage.toThickened.thickening)
  hKdes_stage1 : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    Disjoint (cdxUltra25_selectedDescentReserve D.W p (sub25ChildAGlue_tauMin Sel y))
      (⋃ l, (S1.T l).stage.toThickened.thickening)
  hKrise_stage1_gt1 : ∀ (p : S2BPuncIdx Sel) (z : Euc4),
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := D.W.old.ε_min_tor t
    z ∈ cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + μ / 4) →
    1 < ‖torusThickInvV z‖ →
    (S1.t t.1).torusMap t.2.1 z ∉ ⋃ l, (S1.T l).stage.toThickened.thickening
  hKrise_body : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := D.W.old.ε_min_tor t
    Disjoint ((S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + μ / 4))
      (⋃ x, (D.B.branch x).bodyEnv)
  hKshelf_body : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let μ := D.W.old.ε_min_tor t
    let τ_m := sub25ChildAGlue_tauMin Sel y
    Disjoint ((S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (τ_m / 2) (1 / 4) (1 / 8) (1 + μ / 8) (1 + μ / 4))
      (⋃ x, (D.B.branch x).bodyEnv)
  hKdes_strict_body : ∀ (p : S2BPuncIdx Sel) (z_pre : Euc4),
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let μ := D.W.old.ε_min_tor t
    let τ_m := sub25ChildAGlue_tauMin Sel y
    z_pre ∈ cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p) (τ_m / 64)
      (1 + μ / 4) (1 + D.W.old.ε_s p - D.W.old.ε_t0 p) →
    ‖torusThickInvV z_pre‖ < 1 + D.W.old.ε_s p - D.W.old.ε_t0 p →
    (S1.t t.1).torusMap t.2.1
      (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) z_pre) ∉
      ⋃ x, (D.B.branch x).bodyEnv

/-- Helper: any set disjoint from `cdxUltra25_fixedShellObs sep k j` automatically clears
`S1.B.swarmRetainedBase S1.ρ l` for EVERY `l` and `SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)` for EVERY `m`. -/
lemma cdx25p1_disj_retBase_and_dualCore_of_fixedShellObs
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} {S : Set M}
    (hFix : Disjoint S (cdxUltra25_fixedShellObs sep k j)) :
    (∀ l : Qv.Q.S.κ, Disjoint S (S1.B.swarmRetainedBase S1.ρ l)) ∧
    (∀ m : Qv.Q.S.κ, Disjoint S (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) := by
  refine ⟨fun l => ?_, fun m => ?_⟩
  · by_cases hlk : l = k
    · subst hlk; exact hFix.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact hFix.mono_right fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (mem_iUnion.mpr ⟨⟨l, hlk⟩, S1.stage1_thickening_eq l ▸ Or.inl h⟩)))))))
  · exact hFix.mono_right fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr h⟩))

/-- Private factored Step 8: inhabit `R2BSub25ChildAShellSpecV3 D.Body` with opaque `D`, `Z_res`, `Z_obs`. -/
private lemma cdx25p1_57_build_specV3
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hS1_clear : P1AStage4Stage1Clear ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (TG : ∀ y (hyA : y.2.1.isRight = false), Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel D.V y hyA)
    (Z_res Z_obs : Set M)
    (hRes_sub : ∀ y (hyA : y.2.1.isRight = false),
      (TG y hyA).KC_res ∪ (TG y hyA).KSlab (1 - (TG y hyA).c_Lam / 64) ⊆ Z_res)
    (hSlab : Sub25ChildAGlueSlabSepProps D.W.old)
    (hEps_tau : ∀ p : S2BPuncIdx Sel, D.W.old.ε_s p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2)
    (hWideV : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
      cdxUltra25_widePinchedA (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
        (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
        D.V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
    (hZres_disj_body : Disjoint Z_res (⋃ z, (D.B.branch z).bodyEnv))
    (hClear_Zobs : ∀ {y : M}, y ∈ Z_obs →
      (∀ q : S2BPuncIdx Sel, y ∉ D.GN.outerShell q) → y ∉ ⋃ z, (D.B.branch z).bodyEnv)
    (B_both : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
      R2BChildAEntryBundle (isB := false) (TG (Sel.partner p.1 p.2).1 (hCaseA p)).tr_opp
        (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
        (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn
        (TG (Sel.partner p.1 p.2).1 (hCaseA p)).r_near (TG (Sel.partner p.1 p.2).1 (hCaseA p)).r_cor_hi
        (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 4))
    (hBboth_cLam : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
      (B_both p sgn).c_Lam = (TG (Sel.partner p.1 p.2).1 (hCaseA p)).c_Lam)
    (hEntry_sub_Zobs : ∀ (p : S2BPuncIdx Sel) (z : Euc4),
      29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
      let y := (Sel.partner p.1 p.2).1
      let T := TG y (hCaseA p)
      (G.C (s2bOppBranch y)).disc.extMap
        (r2b_09b_straightEntryMap (isB := false) T.tr_opp
          (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
          (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) (D.GN.glued p).sgnV1
          (B_both p (D.GN.glued p).sgnV1).c_Lam z) ∈ Z_obs) :
    Nonempty (R2BSub25ChildAShellSpecV3 D.Body) := by
  have hZbody_eq : (⋃ z, (D.Body.branch z).bodyEnv) = ⋃ z, (D.B.branch z).bodyEnv := Set.iUnion_congr D.hEnv
  let p_xj : ∀ x, Fin (D.Body.branch x).genus → S2BPuncIdx Sel :=
    fun x j => ⟨x, (D.B.branch x).puncEquiv (D.f x j)⟩
  let y_p : ∀ x, Fin (D.Body.branch x).genus → SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq :=
    fun x j => (Sel.partner (p_xj x j).1 (p_xj x j).2).1
  let T_xj : ∀ x (j : Fin (D.Body.branch x).genus),
      Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel D.V (y_p x j) (hCaseA (p_xj x j)) :=
    fun x j => TG (y_p x j) (hCaseA (p_xj x j))
  let δ_τ_xj : ∀ x, Fin (D.Body.branch x).genus → ℝ :=
    fun x j => sub25ChildAGlue_tauMin Sel (y_p x j) / 2 + 8 * D.W.old.ε_t1 (p_xj x j)
  have htol_eq : ∀ x (j : Fin (D.Body.branch x).genus),
      sub25ChildAGlue_tauMin Sel (y_p x j) / 4 =
        (δ_τ_xj x j - 8 * D.W.old.ε_t1 (p_xj x j)) / 2 := fun x j => by
    dsimp only [δ_τ_xj]; ring
  let entryB_xj : ∀ x (j : Fin (D.Body.branch x).genus),
      let y := (D.Body.branch x).target j
      R2BChildAEntryBundle (cdx25p1_57_trOpp TG y)
        (D.W.old.τ_star (p_xj x j)) (D.W.old.φ_star (p_xj x j)) (D.W.old.s_star (p_xj x j))
        (D.W.old.ε_s (p_xj x j)) (D.W.old.ε_t0 (p_xj x j)) (D.W.old.ε_t1 (p_xj x j))
        (D.GN.glued (p_xj x j)).sgnV1
        (T_xj x j).r_near (T_xj x j).r_cor_hi ((δ_τ_xj x j - 8 * D.W.old.ε_t1 (p_xj x j)) / 2) :=
    fun x j =>
      cdx25p1_57_castEntryBundle TG (D.hSelected x j).2.2.1 (hCaseA (p_xj x j)) (htol_eq x j)
        (B_both (p_xj x j) (D.GN.glued (p_xj x j)).sgnV1)
  exact ⟨{
    hBody_union_cl := cdxUltra25_selectedWideBody_union_closed D
    V_inj := D.V.V_inj
    hVinj_open := D.V.hVinj_open
    hMod_Vinj := D.V.hMod_Vinj
    hVinj_dom := D.V.hVinj_dom
    hVinj_inj := D.V.hVinj_inj
    tr_opp := cdx25p1_57_trOpp TG
    τ_star := fun x j => D.W.old.τ_star (p_xj x j)
    φ_star := fun x j => D.W.old.φ_star (p_xj x j)
    s_star := fun x j => D.W.old.s_star (p_xj x j)
    ε_s := fun x j => D.W.old.ε_s (p_xj x j)
    ε_t0 := fun x j => D.W.old.ε_t0 (p_xj x j)
    ε_t1 := fun x j => D.W.old.ε_t1 (p_xj x j)
    sgn := fun x j => (D.GN.glued (p_xj x j)).sgnV1
    hp_params := fun x j => D.W.old.hp_params (p_xj x j)
    hτ_pos := fun x j => hSlab.hτ_pos (p_xj x j)
    hτ_tight := fun x j => hSlab.hτ_tight (p_xj x j)
    hφ_tight := fun x j => hSlab.hφ_tight (p_xj x j)
    hs_tight := fun x j => hSlab.hs_tight (p_xj x j)
    hbA_shell := fun x j q => by
      dsimp only
      have hy_eq : (D.Body.branch x).target j = y_p x j := (D.hSelected x j).2.2.1
      rw [(D.hSelected x j).1, (D.B.branch x).hbA_eq (D.f x j) q,
        cdxUltra25_wideGlued_basisA_old_eq D.W D.GN (p_xj x j) (hCaseA (p_xj x j))
          (D.B.branch x).hρx0 ((D.B.branch x).hρx_le (D.f x j)) q]
      unfold s2bPlanTEnd
      exact (cdx25p1_57_shellPinched_eq_of_idx_eq sep hy_eq _ _ _ _ _ _ _ _).symm
    r_near := fun x j => (T_xj x j).r_near
    r_cor_hi := fun x j => (T_xj x j).r_cor_hi
    c_bound := fun _ _ => 3 / 4
    c₀ := fun _ _ => 3 / 8
    δ_t_max := fun x j => (T_xj x j).δ_t_max
    δ_τ := δ_τ_xj
    hr_near_bounds := fun x j => by
      dsimp only; rw [(D.hSelected x j).2.2.1]
      exact ⟨(T_xj x j).hrn_ge, (T_xj x j).hrn_lt_cor.trans (T_xj x j).hrcor_lt1⟩
    hr_cor_hi := fun x j => ⟨(T_xj x j).hrn_lt_cor, (T_xj x j).hrcor_lt1⟩
    hc_bounds := fun x j => by
      dsimp only
      have hyA : ((D.Body.branch x).target j).2.1.isRight = false := (D.hSelected x j).2.2.2.1
      simp only [hyA, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by norm_num, by norm_num, le_rfl, (T_xj x j).hδtmax0, (T_xj x j).hδtmax4⟩
    hδτ_gt := fun x j => by dsimp only [δ_τ_xj]; linarith [(sub25ChildAGlue_tauMin_bounds Sel (y_p x j)).1]
    hv0_lt_c0 := fun x j => by
      dsimp only; rw [(D.hSelected x j).2.2.1]
      let t_y := s2bParBranchTorusIdx (y_p x j)
      have hS1_ty := hS1_clear.1 t_y
      have hρ0 : 0 < S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2 := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
      exact (sub25ChildAGlue_caseA_Apar_bounds (S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2)
        hS1_ty.1 hS1_ty.2.1 hρ0 hS1_ty.2.2.1
        (hSlab.hτ_tight (p_xj x j)) (hSlab.hs_tight (p_xj x j))).2.2.2.2
    hNear_clear_inner := fun x j => by
      dsimp only
      have hy_eq : (D.Body.branch x).target j = y_p x j := (D.hSelected x j).2.2.1
      have hyA : ((D.Body.branch x).target j).2.1.isRight = false := (D.hSelected x j).2.2.2.1
      rw [cdx25p1_57_Mopp_framing_of_false sep _ hyA, hy_eq]
      exact ⟨(T_xj x j).hNear_MB1, (T_xj x j).δ_in, (T_xj x j).hδin0, (T_xj x j).hNear_self⟩
    entryBundle := entryB_xj
    hParRoom := fun x j => by
      dsimp only
      have hy_eq : (D.Body.branch x).target j = y_p x j := (D.hSelected x j).2.2.1
      have hyA : ((D.Body.branch x).target j).2.1.isRight = false := (D.hSelected x j).2.2.2.1
      simp only [hyA, Bool.false_eq_true, ↓reduceIte]; rw [hy_eq]
      let t_y := s2bParBranchTorusIdx (y_p x j)
      have hS1_ty := hS1_clear.1 t_y
      have hρ0 : 0 < S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2 := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
      have hApar := sub25ChildAGlue_caseA_Apar_bounds (S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2)
        hS1_ty.1 hS1_ty.2.1 hρ0 hS1_ty.2.2.1
        (hSlab.hτ_tight (p_xj x j)) (hSlab.hs_tight (p_xj x j))
      refine ⟨hApar.1, fun _ => hApar.2.1, ?_⟩
      have hv1_le : |-(8 * S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2) +
          (if S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2 then -S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
            else S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2) * (8 * D.W.old.s_star (p_xj x j))| ≤ 1 / 4 := by
        linarith [hApar.2.2.1, hS1_ty.2.1, hS1_ty.2.2.1]
      have hv1_sq : (-(8 * S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2) +
          (if S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2 then -S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
            else S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2) * (8 * D.W.old.s_star (p_xj x j))) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        nlinarith [abs_le.mp hv1_le]
      have hδ_sq : (T_xj x j).δ_t_max ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [(T_xj x j).hδtmax0, (T_xj x j).hδtmax4]
      have hmax_le : max _ ((T_xj x j).δ_t_max ^ 2) ≤ (1 / 4 : ℝ) ^ 2 := max_le hv1_sq hδ_sq
      linarith
    hCorridor_uniform := fun x j δ_t hδt0 hδt_lt => by
      dsimp only
      have hy_eq : (D.Body.branch x).target j = y_p x j := (D.hSelected x j).2.2.1
      have hyA : ((D.Body.branch x).target j).2.1.isRight = false := (D.hSelected x j).2.2.2.1
      rw [hZbody_eq, cdx25p1_57_Mopp_framing_of_false sep _ hyA]
      simp only [hyA, Bool.false_eq_true, ↓reduceIte]; rw [hy_eq]
      let p := p_xj x j; let y := y_p x j; let t_y := s2bParBranchTorusIdx y
      let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
      let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
      let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
      have hS1_ty := hS1_clear.1 t_y
      have hα0 : 0 < α_y := hS1_ty.1; have hα200 : α_y ≤ 1 / 200 := hS1_ty.2.1
      have hρ8 : ρ_y ≤ α_y / 8 := hS1_ty.2.2.1
      have hρ0 : 0 < ρ_y := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
      have hτmin0 : 0 < sub25ChildAGlue_tauMin Sel y := (sub25ChildAGlue_tauMin_bounds Sel y).1
      have hv0_pos : 0 < ρ_y * (4 * sub25ChildAGlue_tauMin Sel y) := by positivity
      have hv0_le : ρ_y * (4 * sub25ChildAGlue_tauMin Sel y) ≤ ρ_y * (8 * D.W.old.τ_star p) := by
        have hlo := hSlab.hτ_lower p; nlinarith [hρ0, hτmin0, hlo]
      have hs_abs : |(if sgn_y then -ρ_y else ρ_y) * (8 * D.W.old.s_star p)| ≤ ρ_y / 8 := by
        have hsgn : |if sgn_y then -ρ_y else ρ_y| = ρ_y := by cases sgn_y <;> simp [abs_of_pos hρ0]
        rw [abs_mul, hsgn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        nlinarith [hSlab.hs_tight p, hρ0]
      exact sub25ChildAGlue_corridor_thickening_clear_body_of_wide_disj
        (sep.M_B1 (r2bChildATargetLabel sep y)) D.B.hBody_union_cl
        hv0_pos hv0_le (by linarith [hα200, hρ8])
        (by linarith [(abs_le.mp hs_abs).1]) (by linarith [(abs_le.mp hs_abs).2])
        (by linarith [hα0, hρ8]) hδt0 hδt_lt (T_xj x j).hδtmax4
        (hZres_disj_body.mono_left (subset_union_left.trans (hRes_sub y (hCaseA p))))
    hCompactSlab_clear_body := fun x j q hq_lo hq_hi hq_snd hq_slab => by
      change (G.C (s2bOppBranch ((D.Body.branch x).target j))).disc.extMap q ∉ ⋃ z, (D.Body.branch z).bodyEnv
      rw [hZbody_eq, cdx25p1_57_oppExtMap_eq_of_idx_eq G (D.hSelected x j).2.2.1]
      let p := p_xj x j; let y := y_p x j
      have hcLam_eq : (entryB_xj x j).c_Lam = (T_xj x j).c_Lam :=
        (cdx25p1_57_castEntryBundle_cLam TG (D.hSelected x j).2.2.1 (hCaseA p) (htol_eq x j)
          (B_both p (D.GN.glued p).sgnV1)).trans (hBboth_cLam p (D.GN.glued p).sgnV1)
      rw [hcLam_eq] at hq_hi
      have hτmin0 : 0 < sub25ChildAGlue_tauMin Sel y := (sub25ChildAGlue_tauMin_bounds Sel y).1
      have hτ_lo : 6 * sub25ChildAGlue_tauMin Sel y < 8 * D.W.old.τ_star p := by linarith [hSlab.hτ_lower p]
      have h8ε : 8 * D.W.old.ε_t1 p ≤ sub25ChildAGlue_tauMin Sel y := by linarith [hSlab.hεt1_le_tau p]
      have hq0 : 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM q) 0 := by
        dsimp only [δ_τ_xj] at hq_slab; linarith [(abs_lt.mp hq_slab).1, hτ_lo, h8ε, hτmin0]
      have hInRes : (G.C (s2bOppBranch y)).disc.extMap q ∈ Z_res :=
        (subset_union_right.trans (hRes_sub y (hCaseA p)))
          ⟨q, ⟨hq_lo.le, hq_hi, hq_snd.le, hq0⟩, rfl⟩
      exact Set.disjoint_left.mp hZres_disj_body hInRes
    hEntryImg_clear_body := fun x j z hz59 hz1 hzv => by
      change (G.C (s2bOppBranch ((D.Body.branch x).target j))).disc.extMap
        (r2b_09b_straightEntryMap (cdx25p1_57_trOpp TG ((D.Body.branch x).target j))
          (D.W.old.τ_star (p_xj x j)) (D.W.old.φ_star (p_xj x j)) (D.W.old.s_star (p_xj x j))
          (D.W.old.ε_s (p_xj x j)) (D.W.old.ε_t0 (p_xj x j)) (D.W.old.ε_t1 (p_xj x j))
          (D.GN.glued (p_xj x j)).sgnV1 (entryB_xj x j).c_Lam z) ∉ ⋃ z, (D.Body.branch z).bodyEnv
      rw [hZbody_eq, cdx25p1_57_oppExtMap_eq_of_idx_eq G (D.hSelected x j).2.2.1,
        cdx25p1_57_castEntryBundle_straightMap TG (D.hSelected x j).2.2.1 (hCaseA (p_xj x j))
          (htol_eq x j) (B_both (p_xj x j) (D.GN.glued (p_xj x j)).sgnV1) z]
      let p := p_xj x j; let y := y_p x j; let T := T_xj x j
      let EB := B_both p (D.GN.glued p).sgnV1; let sgn := (D.GN.glued p).sgnV1
      let Q := r2b_09b_straightEntryMap (isB := false) T.tr_opp
        (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
        (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn EB.c_Lam
      have hz29 : (29 / 32 : ℝ) ≤ ‖euc4FstCLM z‖ := by linarith
      have hQb := EB.hQ_bounds z hz29 hz1.le hzv
      have hInObs : (G.C (s2bOppBranch y)).disc.extMap (Q z) ∈ Z_obs := hEntry_sub_Zobs p z hz29 hz1.le hzv
      have hτ_slab : |(euc4SndCLM (Q z)) 0 - 8 * D.W.old.τ_star p| < sub25ChildAGlue_tauMin Sel y :=
        sub25ChildAGlue_entry_tauSlab_bound (D.W.old.hp_params p).hεt1_pos
          (by linarith [(D.W.old.hp_params p).hεt1_le, hEps_tau p])
          (sub25ChildAGlue_tauMin_bounds Sel y).1 hQb.2.2.2.1
      have hNotShell : ∀ p' : S2BPuncIdx Sel, (G.C (s2bOppBranch y)).disc.extMap (Q z) ∉ D.GN.outerShell p' := by
        intro p' hOut
        have hInWide := D.GN.hOuter_sub_shell p' hOut
        have hProx := T.hTheta_prox (Q z) hQb.1 hQb.2.1.le (by linarith only [hQb.2.2.1])
        exact sub25ChildAGlue_verticalSlab_clear_shell hSlab hCaseA hEps_tau hWideV
          p sgn T.tr_opp (Q z) hProx.1 hProx.2.1.le hProx.2.2 hQb.2.2.1 hτ_slab
          ((hQb.2.2.2.2 hz1).1 hz59).2 p' (D.GN.glued p').sgnV1 (fun heq => by subst heq; rfl) hInWide
      exact hClear_Zobs hInObs hNotShell
  }⟩

/-- Private factored Step 9: Stage-2 body clearance of `K_rise`, `K_shelf`, and strict `K_des` with opaque `D`, `Z_obs`. -/
private lemma cdx25p1_57_meridian_clear_body
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Z_obs : Set M)
    (hSlab : Sub25ChildAGlueSlabSepProps D.W.old)
    (hEps_tau : ∀ p : S2BPuncIdx Sel, D.W.old.ε_s p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2)
    (hWideV : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
      cdxUltra25_widePinchedA (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
        (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
        D.V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
    (hClear_Zobs : ∀ {y : M}, y ∈ Z_obs →
      (∀ q : S2BPuncIdx Sel, y ∉ D.GN.outerShell q) → y ∉ ⋃ z, (D.B.branch z).bodyEnv)
    (hKrise_Vinj : ∀ p : S2BPuncIdx Sel,
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + D.W.old.ε_min_tor t / 4) ⊆ D.V.V_inj t)
    (hKshelf_Vinj : ∀ p : S2BPuncIdx Sel,
      let y := (Sel.partner p.1 p.2).1
      let t := s2bParBranchTorusIdx y
      cdx25p1_meridianBox4D (sub25ChildAGlue_tauMin Sel y / 2) (1 / 4) (1 / 8)
        (1 + D.W.old.ε_min_tor t / 8) (1 + D.W.old.ε_min_tor t / 4) ⊆ D.V.V_inj t)
    (hKdes_Vinj : ∀ p : S2BPuncIdx Sel,
      let y := (Sel.partner p.1 p.2).1
      let t := s2bParBranchTorusIdx y
      let μ := D.W.old.ε_min_tor t
      cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
        cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p) (sub25ChildAGlue_tauMin Sel y / 64)
          (1 + μ / 4) (1 + D.W.old.ε_s p - D.W.old.ε_t0 p) ⊆ D.V.V_inj t)
    (hKrise_Utor : ∀ p : S2BPuncIdx Sel,
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      (S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + D.W.old.ε_min_tor t / 4) ⊆ D.V.U_tor t)
    (hKshelf_Utor : ∀ p : S2BPuncIdx Sel,
      let y := (Sel.partner p.1 p.2).1
      let t := s2bParBranchTorusIdx y
      (S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (sub25ChildAGlue_tauMin Sel y / 2) (1 / 4) (1 / 8)
        (1 + D.W.old.ε_min_tor t / 8) (1 + D.W.old.ε_min_tor t / 4) ⊆ D.V.U_tor t)
    (hKdes_Utor : ∀ p : S2BPuncIdx Sel,
      let y := (Sel.partner p.1 p.2).1
      let t := s2bParBranchTorusIdx y
      cdxUltra25_selectedDescentReserve D.W p (sub25ChildAGlue_tauMin Sel y) ⊆ D.V.U_tor t)
    (hKrise_in_Zobs : ∀ p : S2BPuncIdx Sel,
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      (S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + D.W.old.ε_min_tor t / 4) ⊆ Z_obs)
    (hKshelf_in_Zobs : ∀ p : S2BPuncIdx Sel,
      let y := (Sel.partner p.1 p.2).1
      let t := s2bParBranchTorusIdx y
      (S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (sub25ChildAGlue_tauMin Sel y / 2) (1 / 4) (1 / 8)
        (1 + D.W.old.ε_min_tor t / 8) (1 + D.W.old.ε_min_tor t / 4) ⊆ Z_obs)
    (hKdes_in_Zobs : ∀ p : S2BPuncIdx Sel,
      let y := (Sel.partner p.1 p.2).1
      cdxUltra25_selectedDescentReserve D.W p (sub25ChildAGlue_tauMin Sel y) ⊆ Z_obs) :
    (∀ p : S2BPuncIdx Sel,
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      let μ := D.W.old.ε_min_tor t
      Disjoint ((S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + μ / 4))
        (⋃ x, (D.B.branch x).bodyEnv)) ∧
    (∀ p : S2BPuncIdx Sel,
      let y := (Sel.partner p.1 p.2).1
      let t := s2bParBranchTorusIdx y
      let μ := D.W.old.ε_min_tor t
      let τ_m := sub25ChildAGlue_tauMin Sel y
      Disjoint ((S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (τ_m / 2) (1 / 4) (1 / 8) (1 + μ / 8) (1 + μ / 4))
        (⋃ x, (D.B.branch x).bodyEnv)) ∧
    (∀ (p : S2BPuncIdx Sel) (z_pre : Euc4),
      let y := (Sel.partner p.1 p.2).1
      let t := s2bParBranchTorusIdx y
      let μ := D.W.old.ε_min_tor t
      let τ_m := sub25ChildAGlue_tauMin Sel y
      z_pre ∈ cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p) (τ_m / 64)
        (1 + μ / 4) (1 + D.W.old.ε_s p - D.W.old.ε_t0 p) →
      ‖torusThickInvV z_pre‖ < 1 + D.W.old.ε_s p - D.W.old.ε_t0 p →
      (S1.t t.1).torusMap t.2.1
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) z_pre) ∉
        ⋃ x, (D.B.branch x).bodyEnv) := by
  have hy_eq_tor (p : S2BPuncIdx Sel) :
      (Sel.partner p.1 p.2).1 = s2bBranchOfTor sep.hG_eq (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) false := by
    have h1 := s2b_eq_branchOfTor_of_torusIdx (y := (Sel.partner p.1 p.2).1) rfl
    rw [hCaseA p] at h1; exact h1
  have hOuter_sub_Utor (q : S2BPuncIdx Sel) :
      D.GN.outerShell q ⊆ D.V.U_tor (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1) := by
    refine (D.GN.hOuter_sub_shell q).trans ?_
    unfold cdxUltra25_widePlanTEnd
    rw [Set.image_comp]
    exact (Set.image_mono (hWideV q (D.GN.glued q).sgnV1)).trans (D.V.hVinj_Utor _)
  refine ⟨?_, ?_, ?_⟩
  · intro p t μ
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
    refine hClear_Zobs (hKrise_in_Zobs p ⟨z, hz, rfl⟩) fun q hOut => ?_
    by_cases hqt : s2bParBranchTorusIdx (Sel.partner q.1 q.2).1 = t
    · obtain ⟨w, hw, hEq⟩ := D.GN.hOuter_sub_shell q hOut
      change (S1.t (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1).1).torusMap
          (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1).2.1
          (cdxUltra25_widePinchedA (D.W.old.τ_star q) (D.W.old.φ_star q) (D.W.old.s_star q)
            (D.W.old.ε_s q) (D.W.old.ε_t0 q) (D.W.old.ε_t1 q) (D.GN.glued q).sgnV1 w) = _ at hEq
      have hInV_q : cdxUltra25_widePinchedA (D.W.old.τ_star q) (D.W.old.φ_star q) (D.W.old.s_star q)
            (D.W.old.ε_s q) (D.W.old.ε_t0 q) (D.W.old.ε_t1 q) (D.GN.glued q).sgnV1 w ∈ D.V.V_inj t :=
        hqt ▸ hWideV q (D.GN.glued q).sgnV1 ⟨w, hw, rfl⟩
      have hMap_eq : (S1.t t.1).torusMap t.2.1
          (cdxUltra25_widePinchedA (D.W.old.τ_star q) (D.W.old.φ_star q) (D.W.old.s_star q)
            (D.W.old.ε_s q) (D.W.old.ε_t0 q) (D.W.old.ε_t1 q) (D.GN.glued q).sgnV1 w) =
          (S1.t t.1).torusMap t.2.1 z := by
        revert hEq; generalize s2bParBranchTorusIdx (Sel.partner q.1 q.2).1 = t' at hqt ⊢
        subst hqt; exact id
      have hz_eq := D.V.hVinj_inj t hInV_q (hKrise_Vinj p hz) hMap_eq
      exact Set.disjoint_left.mp
        (cdx25p1_meridianBox4D_disj_wideShell (D.W.old.hp_params q) (D.GN.glued q).sgnV1
          (D.W.old.hεmin_pos t) (hqt ▸ D.W.old.hεmin_le q) le_rfl)
        hz (hz_eq ▸ ⟨w, hw, rfl⟩)
    · exact Set.disjoint_left.mp (D.V.hUtor_pw hqt) (hOuter_sub_Utor q hOut) (hKrise_Utor p ⟨z, hz, rfl⟩)
  · intro p y t μ τ_m
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
    refine hClear_Zobs (hKshelf_in_Zobs p ⟨z, hz, rfl⟩) fun q hOut => ?_
    by_cases hqt : s2bParBranchTorusIdx (Sel.partner q.1 q.2).1 = t
    · obtain ⟨w, hw, hEq⟩ := D.GN.hOuter_sub_shell q hOut
      change (S1.t (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1).1).torusMap
          (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1).2.1
          (cdxUltra25_widePinchedA (D.W.old.τ_star q) (D.W.old.φ_star q) (D.W.old.s_star q)
            (D.W.old.ε_s q) (D.W.old.ε_t0 q) (D.W.old.ε_t1 q) (D.GN.glued q).sgnV1 w) = _ at hEq
      have hInV_q : cdxUltra25_widePinchedA (D.W.old.τ_star q) (D.W.old.φ_star q) (D.W.old.s_star q)
            (D.W.old.ε_s q) (D.W.old.ε_t0 q) (D.W.old.ε_t1 q) (D.GN.glued q).sgnV1 w ∈ D.V.V_inj t :=
        hqt ▸ hWideV q (D.GN.glued q).sgnV1 ⟨w, hw, rfl⟩
      have hMap_eq : (S1.t t.1).torusMap t.2.1
          (cdxUltra25_widePinchedA (D.W.old.τ_star q) (D.W.old.φ_star q) (D.W.old.s_star q)
            (D.W.old.ε_s q) (D.W.old.ε_t0 q) (D.W.old.ε_t1 q) (D.GN.glued q).sgnV1 w) =
          (S1.t t.1).torusMap t.2.1 z := by
        revert hEq; generalize s2bParBranchTorusIdx (Sel.partner q.1 q.2).1 = t' at hqt ⊢
        subst hqt; exact id
      have hz_eq := D.V.hVinj_inj t hInV_q (hKshelf_Vinj p hz) hMap_eq
      exact Set.disjoint_left.mp
        (cdx25p1_meridianBox4D_disj_wideShell (D.W.old.hp_params q) (D.GN.glued q).sgnV1
          (D.W.old.hεmin_pos t) (hqt ▸ D.W.old.hεmin_le q) le_rfl)
        hz (hz_eq ▸ ⟨w, hw, rfl⟩)
    · exact Set.disjoint_left.mp (D.V.hUtor_pw hqt) (hOuter_sub_Utor q hOut) (hKshelf_Utor p ⟨z, hz, rfl⟩)
  · intro p z_pre y t μ τ_m hz_pre hrad_lt
    let z_tw := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) z_pre
    have hInDes : (S1.t t.1).torusMap t.2.1 z_tw ∈ cdxUltra25_selectedDescentReserve D.W p τ_m :=
      ⟨z_tw, ⟨z_pre, hz_pre, rfl⟩, rfl⟩
    refine hClear_Zobs (hKdes_in_Zobs p hInDes) fun q hOut => ?_
    by_cases hqt : s2bParBranchTorusIdx (Sel.partner q.1 q.2).1 = t
    · obtain ⟨w, hw, hEq⟩ := D.GN.hOuter_sub_shell q hOut
      change (S1.t (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1).1).torusMap
          (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1).2.1
          (cdxUltra25_widePinchedA (D.W.old.τ_star q) (D.W.old.φ_star q) (D.W.old.s_star q)
            (D.W.old.ε_s q) (D.W.old.ε_t0 q) (D.W.old.ε_t1 q) (D.GN.glued q).sgnV1 w) = _ at hEq
      have hInV_q : cdxUltra25_widePinchedA (D.W.old.τ_star q) (D.W.old.φ_star q) (D.W.old.s_star q)
            (D.W.old.ε_s q) (D.W.old.ε_t0 q) (D.W.old.ε_t1 q) (D.GN.glued q).sgnV1 w ∈ D.V.V_inj t :=
        hqt ▸ hWideV q (D.GN.glued q).sgnV1 ⟨w, hw, rfl⟩
      have hMap_eq : (S1.t t.1).torusMap t.2.1
          (cdxUltra25_widePinchedA (D.W.old.τ_star q) (D.W.old.φ_star q) (D.W.old.s_star q)
            (D.W.old.ε_s q) (D.W.old.ε_t0 q) (D.W.old.ε_t1 q) (D.GN.glued q).sgnV1 w) =
          (S1.t t.1).torusMap t.2.1 z_tw := by
        revert hEq; generalize s2bParBranchTorusIdx (Sel.partner q.1 q.2).1 = t' at hqt ⊢
        subst hqt; exact id
      have hz_eq := D.V.hVinj_inj t hInV_q (hKdes_Vinj p ⟨z_pre, hz_pre, rfl⟩) hMap_eq
      let b_pt : ℝ := ‖torusThickInvV z_pre‖
      have hμ0 : 0 < μ := D.W.old.hεmin_pos t
      have hlo_lt : 1 < 1 + μ / 4 := by linarith
      have hb_lt54 : b_pt < 5 / 4 := by linarith [(D.W.old.hp_params p).hεs_le, (D.W.old.hp_params p).hεt0_pos]
      have hz_sub : z_pre ∈ cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p) (τ_m / 64)
          (1 + μ / 4) b_pt := by
        obtain ⟨α, ψ, v, hα, hψ, hv1, hv2, rfl⟩ := hz_pre
        have hv_eq : ‖v‖ = b_pt := by
          have hθ : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
          have hφ : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
          have hvlt (i : Fin 2) : |v i| < 2 := by
            rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le v i).trans_lt
              (by linarith [hv2, (D.W.old.hp_params p).hεs_le, (D.W.old.hp_params p).hεt0_pos])
          dsimp only [b_pt]; rw [(torusThickInv_leftInverse_open hθ hφ (hvlt 0) (hvlt 1)).2.2.1]
        exact ⟨α, ψ, v, hα, hψ, hv1, hv_eq.le, rfl⟩
      have hDisj_q : Disjoint (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
            cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p) (τ_m / 64) (1 + μ / 4) b_pt)
          (cdxUltra25_widePinchedA (D.W.old.τ_star q) (D.W.old.φ_star q) (D.W.old.s_star q)
            (D.W.old.ε_s q) (D.W.old.ε_t0 q) (D.W.old.ε_t1 q) (D.GN.glued q).sgnV1 '' swarmFullThickTorus4D) := by
        refine cdxUltra25_radialTaper_transport_caseA (by linarith) (by linarith) (D.W.old.hp_params q)
          (D.GN.glued q).sgnV1 (by have := hqt ▸ D.W.old.hεmin_le q; linarith) ?_
        by_cases hpq : p = q
        · subst hpq; exact cdxUltra25_radialDescentBand_clear_own (D.W.old.hp_params p) hlo_lt hb_lt54 hrad_lt _
        · have hyq_eq : (Sel.partner q.1 q.2).1 = y := by
            rw [hy_eq_tor q, hqt]; exact (hy_eq_tor p).symm
          have hsep_pq : τ_m / 2 < |D.W.old.τ_star p - D.W.old.τ_star q| :=
            hSlab.hτ_sep p q hyq_eq.symm hpq
          have hεt1_q : D.W.old.ε_t1 q ≤ τ_m / 32 := by
            have := (D.W.old.hp_params q).hεt1_le
            have h2 := hEps_tau q; rw [hyq_eq] at h2; linarith
          have hτm_b := sub25ChildAGlue_tauMin_bounds Sel y
          exact cdxUltra25_radialDescentBand_clear_foreign (D.W.old.hp_params q) hlo_lt hb_lt54
            (D.W.old.hp_params p).hτ_abs (by linarith [hτm_b.1])
            (by linarith [hτm_b.2]) (by linarith [hτm_b.1]) _
      exact Set.disjoint_left.mp hDisj_q ⟨z_pre, hz_sub, rfl⟩ (hz_eq ▸ ⟨w, hw, rfl⟩)
    · exact Set.disjoint_left.mp (D.V.hUtor_pw hqt) (hOuter_sub_Utor q hOut) (hKdes_Utor p hInDes)

/-- **Master Joint Reservation Builder (`cdx25p1_exists_jointMeridianReservedBody`)**:
Under literal `V0Stage1ClearV3_ClosedLoc` and all-Case-A `Sel`, builds ONE concrete selected wide
Case-A body `D` carrying BOTH `R2BSub25ChildAShellSpecV3 D.Body` AND full `ChildB` meridian-corridor
reservations (`K_rise`, `K_shelf`, `K_des`). -/
theorem cdx25p1_exists_jointMeridianReservedBody
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel,
      Cdx25p1JointMeridianReservedBodyProps Qv hLift S1 sep G Sel D := by
  classical
  have hCr : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv :=
    subset_union_right
  have hS1_clear := hClear.1.1
  have hExt := hClear.1.2.1
  have hGuard : cdxUltra25_selectedLimitClear Sel :=
    cdxUltra25_selectedLimitClear_of_closedLoc hClear.2
  -- Step 1: Voronoi neighborhoods `V`, thin `b_B` radius `ρ_B`, and pre-`W` ChildA geometry `TG` & `Z_res`.
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨ρ_B, _, hρB_cl, hρB_disj⟩ := s2b_exists_bB_thin_rho Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hS1_clear
  have hTG_ex (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false) :=
    sub25ChildAGlue_exists_caseATargetGeom Qv hLift hFull outCaps probe S1 hS1_clear sep G Sel V y hyA
  let TG (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false) :=
    Classical.choice (hTG_ex y hyA)
  let S_res (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) : Set M :=
    (TG y.1 y.2).KC_res ∪ (TG y.1 y.2).KSlab (1 - (TG y.1 y.2).c_Lam / 64)
  have hSres_props (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) :
      IsCompact (S_res y) ∧
      S_res y ⊆ Set.range (sep.M_B1 (r2bChildATargetLabel sep y.1)).disc.framing ∧
      (∀ z, Disjoint (S_res y) (Set.range (G.C z).disc.core)) ∧
      (∀ k, Disjoint (S_res y) (S1.T k).stage.toThickened.thickening) := by
    have h1 := sub25ChildAGlue_KC_res_props hS1_clear (TG y.1 y.2)
    have h2 := sub25ChildAGlue_KSlab_props hS1_clear (TG y.1 y.2)
      (by linarith [(TG y.1 y.2).hcLam0] : 1 - (TG y.1 y.2).c_Lam / 64 < 1)
    exact ⟨h1.1.union h2.1, union_subset h1.2.1 h2.2.1,
      fun z => Disjoint.union_left (h1.2.2.1 z) (h2.2.2.1 z),
      fun k => Disjoint.union_left (h1.2.2.2 k) (h2.2.2.2 k)⟩
  let Z_res : Set M := ⋃ y, S_res y
  have hZres_all := sub25ChildAGlue_caseA_union_closed_and_clear S_res
    (fun y => (hSres_props y).1) (fun y => (hSres_props y).2.1)
    (fun y z => (hSres_props y).2.2.1 z) (fun y k => (hSres_props y).2.2.2 k)
  -- Step 2: ALL per-torus ceilings chosen BEFORE `W0`!
  let TIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  let yOfTor (t : TIdx) := s2bBranchOfTor sep.hG_eq t false
  have hyOfTor_A (t : TIdx) : (yOfTor t).2.1.isRight = false := s2bBranchOfTor_isRight sep.hG_eq t false
  let τ_tor (t : TIdx) : ℝ := sub25ChildAGlue_tauMin Sel (yOfTor t)
  have hτtor_bd (t : TIdx) : 0 < τ_tor t ∧ τ_tor t ≤ 1 / 64 := sub25ChildAGlue_tauMin_bounds Sel (yOfTor t)
  choose a_res ha_res hAvoid_res using
    fun t : TIdx => cdx25p1_wide_shell_reserve_closed_off_stage1 Z_res hZres_all.1 hZres_all.2.1 t
  choose a_V ha_V hWide_V using
    fun t : TIdx => cdx25p1_wide_shell_ceiling_in_open (V.V_inj t) (V.hVinj_open t) (V.hMod_Vinj t)
  have hLimMargins (t : TIdx) : ∃ a : ℝ, 0 < a ∧
      (∀ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t →
        ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        ∀ sgn : Bool, |τ| + (5 / 4 : ℝ) * ε_t1 ≤ 1 / 16 → ε_s < a →
        Disjoint (((S1.t t.1).torusMap t.2.1 ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
          swarmParTorusOpenDom) (SwarmV5Close.v5cStage1ExtObstacle S1 t.1)) := by
    by_cases he : ∃ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t
    · obtain ⟨p, hp⟩ := he
      have h := cdxUltra25_selectedLimit_clear_ext hGuard p
      dsimp only at h; rw [hp] at h
      obtain ⟨a, ha, hS⟩ := cdxUltra25_wideCaseA_clear_limit_guard t.1 t.2.1
        (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 t.1) h
      exact ⟨a, ha, fun _ _ => hS⟩
    · exact ⟨1, one_pos, fun p hp => (he ⟨p, hp⟩).elim⟩
  choose a_lim ha_lim hLimSpec using hLimMargins
  choose a_des ha_des hDes_margin using fun t : TIdx =>
    cdxUltra25_exists_descent_reserve_margin G hFull hCr hS1_clear V t
      (thetaMin := τ_tor t / 2) (half_pos (hτtor_bd t).1) (by linarith [(hτtor_bd t).2])
  choose a_box ha_box hBox_margin using fun t : TIdx =>
    cdx25p1_exists_meridianBox_preMargins hFull hCr hS1_clear G V t
      (θ_min := τ_tor t / 2) (half_pos (hτtor_bd t).1) (by linarith [(hτtor_bd t).2])
  let b_all (t : TIdx) : ℝ :=
    min (min (min (a_res t) (a_V t)) (min (a_lim t) (min (a_des t) (a_box t))))
      (min ((16 / 19 : ℝ) * (TG (yOfTor t) (hyOfTor_A t)).δ_entry) (τ_tor t / 2))
  have hb_all_pos (t : TIdx) : 0 < b_all t :=
    lt_min (lt_min (lt_min (ha_res t) (ha_V t)) (lt_min (ha_lim t) (lt_min (ha_des t) (ha_box t))))
      (lt_min (mul_pos (by norm_num) (TG (yOfTor t) (hyOfTor_A t)).hδent0) (half_pos (hτtor_bd t).1))
  -- Step 3: Build slab-separated base plan `W0` with all pre-`W` ceilings enforced!
  obtain ⟨W0, hW0_small, hSlab⟩ := sub25ChildAGlue_exists_wideGlobalPlan_slabSep Qv hLift hFull hCr
    outCaps S1 hS1_clear hExt sep G Sel V hρB_cl hρB_disj hCaseA b_all hb_all_pos
  have hy_eq_tor (p : S2BPuncIdx Sel) :
      (Sel.partner p.1 p.2).1 = yOfTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := by
    have h1 := s2b_eq_branchOfTor_of_torusIdx (y := (Sel.partner p.1 p.2).1) rfl
    rw [hCaseA p] at h1; exact h1
  have hEps_res (p : S2BPuncIdx Sel) : W0.old.ε_s p < a_res (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hW0_small p).trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hEps_V (p : S2BPuncIdx Sel) : W0.old.ε_s p < a_V (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hW0_small p).trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hEps_lim (p : S2BPuncIdx Sel) : W0.old.ε_s p < a_lim (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hW0_small p).trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hEps_des (p : S2BPuncIdx Sel) : W0.old.ε_s p < a_des (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hW0_small p).trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hEps_box (p : S2BPuncIdx Sel) : W0.old.ε_s p < a_box (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hW0_small p).trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hEps_entry (p : S2BPuncIdx Sel) :
      W0.old.ε_s p + 3 * W0.old.ε_t0 p < (TG (Sel.partner p.1 p.2).1 (hCaseA p)).δ_entry := by
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have h1 : W0.old.ε_s p < (16 / 19 : ℝ) * (TG (yOfTor t) (hyOfTor_A t)).δ_entry :=
      (hW0_small p).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : W0.old.ε_t0 p ≤ W0.old.ε_s p / 16 := (W0.old.hp_params p).hεt0_le.trans (W0.old.hp_params p).hεt1_le
    have hEq_δ : (TG (yOfTor t) (hyOfTor_A t)).δ_entry = (TG (Sel.partner p.1 p.2).1 (hCaseA p)).δ_entry := by
      have hcongr : ∀ {a b : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
          (ha : a.2.1.isRight = false) (hb : b.2.1.isRight = false), a = b →
          (TG a ha).δ_entry = (TG b hb).δ_entry := by rintro a _ ha hb rfl; rfl
      exact hcongr _ _ (hy_eq_tor p).symm
    rw [hEq_δ] at h1; linarith
  have hEps_tau (p : S2BPuncIdx Sel) : W0.old.ε_s p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2 := by
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have h1 : W0.old.ε_s p < τ_tor t / 2 := (hW0_small p).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    dsimp only [τ_tor] at h1; rwa [← hy_eq_tor p] at h1
  -- Step 4: Build `Z_slabW` (ChildA outer-entry slabs, identical to `Sub25ChildAGlue_02B`).
  have hEnt_both (p : S2BPuncIdx Sel) (sgn : Bool) :=
    (TG (Sel.partner p.1 p.2).1 (hCaseA p)).hEntry_inst
      (W0.old.hp_params p) (hSlab.hτ_tight p) (hSlab.hφ_tight p) (hSlab.hs_tight p) (hEps_entry p) sgn
  choose B_both hBboth_cLam using hEnt_both
  let K_ent_dom : Set Euc4 := {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hKent_cpt : IsCompact K_ent_dom := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset ?_ (fun z hz => ?_)
    · exact (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    · rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [hsq, hz.2.1, hz.2.2, norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
  have hKent_ne : K_ent_dom.Nonempty := ⟨euc2ProdToEuc4 (torusBaseE0, 0), by
    refine ⟨?_, ?_, ?_⟩
    · change (29 / 32 : ℝ) ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0]; norm_num
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0]
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩
  have hrMax_ex (p : S2BPuncIdx Sel) (sgn : Bool) :
      ∃ r_m : ℝ, r_m < 1 ∧ ∀ z ∈ K_ent_dom,
        ‖euc4FstCLM (r2b_09b_straightEntryMap (isB := false) (TG (Sel.partner p.1 p.2).1 (hCaseA p)).tr_opp
          (W0.old.τ_star p) (W0.old.φ_star p) (W0.old.s_star p)
          (W0.old.ε_s p) (W0.old.ε_t0 p) (W0.old.ε_t1 p) sgn (B_both p sgn).c_Lam z)‖ ≤ r_m := by
    let Q := r2b_09b_straightEntryMap (isB := false) (TG (Sel.partner p.1 p.2).1 (hCaseA p)).tr_opp
      (W0.old.τ_star p) (W0.old.φ_star p) (W0.old.s_star p)
      (W0.old.ε_s p) (W0.old.ε_t0 p) (W0.old.ε_t1 p) sgn (B_both p sgn).c_Lam
    have hcont : ContinuousOn (fun z => ‖euc4FstCLM (Q z)‖) K_ent_dom :=
      (euc4FstCLM.continuous.norm.comp_continuousOn ((B_both p sgn).hQ_cd.continuousOn.mono (B_both p sgn).hKent_UQ))
    obtain ⟨z₀, hz₀, hmax⟩ := hKent_cpt.exists_isMaxOn hKent_ne hcont
    exact ⟨‖euc4FstCLM (Q z₀)‖, ((B_both p sgn).hQ_bounds z₀ hz₀.1 hz₀.2.1 hz₀.2.2).2.1, fun z hz => hmax hz⟩
  choose r_max hrMax_lt1 hrMax_le using hrMax_ex
  let r_hi_W (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) : ℝ :=
    let F := (s2b_inPunc_finite Sel y.1).toFinset
    if hne : F.Nonempty then max ((TG y.1 y.2).r_cor_hi) (F.sup' hne fun p => max (r_max p false) (r_max p true))
    else (TG y.1 y.2).r_cor_hi
  have hrhiW_lt1 (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) :
      r_hi_W y < 1 := by
    dsimp only [r_hi_W]; split_ifs with hne
    · exact max_lt (TG y.1 y.2).hrcor_lt1 ((Finset.sup'_lt_iff hne).mpr fun p _ => max_lt (hrMax_lt1 p false) (hrMax_lt1 p true))
    · exact (TG y.1 y.2).hrcor_lt1
  let S_slabW (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) : Set M :=
    (TG y.1 y.2).KSlab (r_hi_W y)
  have hSslabW_props (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) :=
    sub25ChildAGlue_KSlab_props hS1_clear (TG y.1 y.2) (hrhiW_lt1 y)
  let Z_slabW : Set M := ⋃ y, S_slabW y
  have hZslabW_all := sub25ChildAGlue_caseA_union_closed_and_clear S_slabW
    (fun y => (hSslabW_props y).1) (fun y => (hSslabW_props y).2.1)
    (fun y z => (hSslabW_props y).2.2.1 z) (fun y k => (hSslabW_props y).2.2.2 k)
  -- Step 5: Build `Z_mer` (locally-finite closed union of `K_rise`, `K_shelf`, and `K_des` across active tori!).
  have hDes_props (p : S2BPuncIdx Sel) :
      let y := (Sel.partner p.1 p.2).1
      let t := s2bParBranchTorusIdx y
      let μ := W0.old.ε_min_tor t
      let τ_m := sub25ChildAGlue_tauMin Sel y
      (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
        cdxUltra25_radialDescentBand (W0.old.τ_star p) (W0.old.φ_star p) (τ_m / 64)
          (1 + μ / 4) (1 + W0.old.ε_s p - W0.old.ε_t0 p) ⊆ V.V_inj t) ∧
      cdxUltra25_selectedDescentReserve W0 p τ_m ⊆ V.U_tor t ∧
      IsCompact (cdxUltra25_selectedDescentReserve W0 p τ_m) ∧
      Disjoint (cdxUltra25_selectedDescentReserve W0 p τ_m) (cdxUltra25_genericCoreSeamUnion G) ∧
      Disjoint (cdxUltra25_selectedDescentReserve W0 p τ_m) (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
      Disjoint (cdxUltra25_selectedDescentReserve W0 p τ_m) (⋃ l, (S1.T l).stage.toThickened.thickening) := by
    intro y t μ τ_m
    have hτm_eq : τ_m = τ_tor t := by dsimp only [τ_m, τ_tor]; rw [← hy_eq_tor p]
    have hμ0 : 0 < μ := W0.old.hεmin_pos t
    have hτlo : τ_tor t / 2 ≤ W0.old.τ_star p - τ_m / 64 := by
      have := hSlab.hτ_lower p; rw [← hτm_eq]; linarith [(sub25ChildAGlue_tauMin_bounds Sel y).1]
    have hτhi : |W0.old.τ_star p| + τ_m / 64 ≤ 1 / 16 := by
      linarith [hSlab.hτ_tight p, (sub25ChildAGlue_tauMin_bounds Sel y).2]
    have hφhi : |W0.old.φ_star p| + τ_m / 64 ≤ 1 / 8 := by
      linarith [hSlab.hφ_tight p, (sub25ChildAGlue_tauMin_bounds Sel y).2]
    have hRes := hDes_margin t
      (τ := W0.old.τ_star p) (φ := W0.old.φ_star p) (δ := τ_m / 64)
      (a := 1 + μ / 4) (b := 1 + W0.old.ε_s p - W0.old.ε_t0 p)
      (lo := 1 + μ / 4) (hi := 1 + μ / 2) (e := W0.old.ε_s p)
      hτlo hτhi hφhi (by linarith) le_rfl (by linarith) (by linarith)
      (by linarith [(W0.old.hp_params p).hεs0, (W0.old.hp_params p).hεt0_pos])
      (W0.old.hp_params p).hεs0.le (hEps_des p)
    exact ⟨hRes.1, hRes.2.1, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2.1⟩
  have hBox_props (p : S2BPuncIdx Sel) :
      let y := (Sel.partner p.1 p.2).1
      let t := s2bParBranchTorusIdx y
      let μ := W0.old.ε_min_tor t
      let τ_m := sub25ChildAGlue_tauMin Sel y
      let B_rise := cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + μ / 4)
      let B_shelf := cdx25p1_meridianBox4D (τ_m / 2) (1 / 4) (1 / 8) (1 + μ / 8) (1 + μ / 4)
      B_rise ⊆ V.V_inj t ∧ B_shelf ⊆ V.V_inj t ∧
      (S1.t t.1).torusMap t.2.1 '' B_rise ⊆ V.U_tor t ∧
      (S1.t t.1).torusMap t.2.1 '' B_shelf ⊆ V.U_tor t ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 '' B_rise) (cdxUltra25_genericCoreSeamUnion G) ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 '' B_shelf) (cdxUltra25_genericCoreSeamUnion G) ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 '' B_rise) (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 '' B_shelf) (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 '' B_shelf) (⋃ l, (S1.T l).stage.toThickened.thickening) ∧
      (∀ z ∈ B_rise, 1 < ‖torusThickInvV z‖ →
        (S1.t t.1).torusMap t.2.1 z ∉ ⋃ l, (S1.T l).stage.toThickened.thickening) := by
    intro y t μ τ_m B_rise B_shelf
    have hτm_eq : τ_m = τ_tor t := by dsimp only [τ_m, τ_tor]; rw [← hy_eq_tor p]
    have hμ0 : 0 < μ := W0.old.hεmin_pos t
    have hμ_lt : μ < a_box t := by
      have h1 : μ ≤ W0.old.ε_s p - W0.old.ε_t0 p := W0.old.hεmin_le p
      linarith [(W0.old.hp_params p).hεt0_pos, hEps_box p]
    have hB := hBox_margin t hμ0 hμ_lt
    dsimp only [B_rise, B_shelf]; rw [hτm_eq]; exact hB
  let S_mer_tor (t : TIdx) : Set M :=
    if hne : ∃ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t then
      let μ := W0.old.ε_min_tor t
      ((S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + μ / 4)) ∪
      ((S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (τ_tor t / 2) (1 / 4) (1 / 8) (1 + μ / 8) (1 + μ / 4)) ∪
      ⋃ p ∈ (s2b_inPunc_finite Sel (yOfTor t)).toFinset, cdxUltra25_selectedDescentReserve W0 p (τ_tor t)
    else ∅
  have hSmer_props (t : TIdx) :
      IsCompact (S_mer_tor t) ∧ S_mer_tor t ⊆ V.U_tor t ∧
      Disjoint (S_mer_tor t) (cdxUltra25_genericCoreSeamUnion G) := by
    dsimp only [S_mer_tor]; split_ifs with hne
    · obtain ⟨p₀, hp₀⟩ := hne
      have hμ0 : 0 < W0.old.ε_min_tor t := W0.old.hεmin_pos t
      have hμ_lt : W0.old.ε_min_tor t < a_box t := by
        have h1 : W0.old.ε_min_tor t ≤ W0.old.ε_s p₀ - W0.old.ε_t0 p₀ := hp₀ ▸ W0.old.hεmin_le p₀
        have h2 : W0.old.ε_s p₀ < a_box t := hp₀ ▸ hEps_box p₀
        linarith [(W0.old.hp_params p₀).hεt0_pos]
      have hB0 := hBox_margin t hμ0 hμ_lt
      have hBr_cpt : IsCompact ((S1.t t.1).torusMap t.2.1 ''
          cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + W0.old.ε_min_tor t / 4)) :=
        (cdx25p1_meridianBox4D_isCompact _ _ _ _ _).image_of_continuousOn
          (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (hB0.1.trans (V.hVinj_dom t)))
      have hBs_cpt : IsCompact ((S1.t t.1).torusMap t.2.1 ''
          cdx25p1_meridianBox4D (τ_tor t / 2) (1 / 4) (1 / 8) (1 + W0.old.ε_min_tor t / 8)
            (1 + W0.old.ε_min_tor t / 4)) :=
        (cdx25p1_meridianBox4D_isCompact _ _ _ _ _).image_of_continuousOn
          (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (hB0.2.1.trans (V.hVinj_dom t)))
      have hU_cpt : IsCompact (⋃ p ∈ (s2b_inPunc_finite Sel (yOfTor t)).toFinset,
          cdxUltra25_selectedDescentReserve W0 p (τ_tor t)) :=
        (s2b_inPunc_finite Sel (yOfTor t)).toFinset.finite_toSet.isCompact_biUnion fun p hp => by
          have hy : (Sel.partner p.1 p.2).1 = yOfTor t := (s2b_inPunc_finite Sel (yOfTor t)).mem_toFinset.mp hp
          have hD := (hDes_props p).2.2.1
          rwa [hy] at hD
      have hU_sub : (⋃ p ∈ (s2b_inPunc_finite Sel (yOfTor t)).toFinset,
          cdxUltra25_selectedDescentReserve W0 p (τ_tor t)) ⊆ V.U_tor t :=
        iUnion₂_subset fun p hp => by
          have hy : (Sel.partner p.1 p.2).1 = yOfTor t := (s2b_inPunc_finite Sel (yOfTor t)).mem_toFinset.mp hp
          have ht : s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t := by
            rw [hy]; exact s2bParBranchTorusIdx_branchOfTor sep.hG_eq t false
          have hD := (hDes_props p).2.1
          dsimp only at hD
          rw [ht, hy] at hD
          exact hD
      have hU_core : Disjoint (⋃ p ∈ (s2b_inPunc_finite Sel (yOfTor t)).toFinset,
          cdxUltra25_selectedDescentReserve W0 p (τ_tor t)) (cdxUltra25_genericCoreSeamUnion G) :=
        disjoint_iUnion₂_left.mpr fun p hp => by
          have hy : (Sel.partner p.1 p.2).1 = yOfTor t := (s2b_inPunc_finite Sel (yOfTor t)).mem_toFinset.mp hp
          have hD := (hDes_props p).2.2.2.1
          rwa [hy] at hD
      refine ⟨(hBr_cpt.union hBs_cpt).union hU_cpt,
        union_subset (union_subset hB0.2.2.1 hB0.2.2.2.1) hU_sub,
        Disjoint.union_left (Disjoint.union_left hB0.2.2.2.2.1 hB0.2.2.2.2.2.1) hU_core⟩
    · exact ⟨isCompact_empty, empty_subset _, Set.disjoint_empty_left _⟩
  have hUtor_lf : LocallyFinite V.U_tor := by
    refine s2b_lf_of_finite_fiber_and_control P.continuous_r P.proper_r
      (fun t : TIdx => t.1) (fun k => ?_) (s2b_stage1_thickening_lf S1) (fun t => ?_) V.hUtor_small
    · let f : {j : Fin (S1.C k).g // S1.isParTorus k j} → TIdx := fun p => ⟨k, p⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨k', p⟩ hk'; change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩
    · refine ⟨(S1.t t.1).torusMap t.2.1 (torusBasisAMap extra05E_baseAttPt),
        V.hUtor_sub t ⟨_, extra05E_torusBasisAMap_baseAtt_mem, rfl⟩,
        by rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, _, extra05E_torusBasisAMap_baseAtt_mem, rfl⟩)⟩
  let Z_mer : Set M := ⋃ t : TIdx, S_mer_tor t
  have hZmer_cl : IsClosed Z_mer :=
    (hUtor_lf.subset fun t => (hSmer_props t).2.1).isClosed_iUnion fun t => (hSmer_props t).1.isClosed
  have hZmer_core : Disjoint Z_mer (cdxUltra25_genericCoreSeamUnion G) :=
    disjoint_iUnion_left.mpr fun t => (hSmer_props t).2.2
  -- Step 6: Reserve `Z_obs := Z_res ∪ Z_slabW ∪ Z_mer` in `W`, build `GN` and `B`, then assemble `D`!
  let Z_obs : Set M := Z_res ∪ Z_slabW ∪ Z_mer
  have hZobs_cl : IsClosed Z_obs := (hZres_all.1.union hZslabW_all.1).union hZmer_cl
  have hZobs_core : Disjoint Z_obs (cdxUltra25_genericCoreSeamUnion G) :=
    Disjoint.union_left (Disjoint.union_left hZres_all.2.2 hZslabW_all.2.2) hZmer_core
  let W : CdxUltra25WideGlobalPlan Sel V ρ_B := cdx25p1_widePlan_reserve W0 Z_obs hZobs_cl hZobs_core
  have hZobs_WZ : Z_obs ⊆ W.Z := subset_union_right
  have hWideV : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
      cdxUltra25_widePinchedA (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
        (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
        V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := fun p sgn =>
    hWide_V (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W0.old.hp_params p) (W0.tilt p) (hEps_V p) sgn
  have hRaw_disj_Zres : ∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom) Z_res :=
    fun p s => hAvoid_res (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W0.old.hp_params p) s (W0.tilt p) (hEps_res p)
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  obtain ⟨B, hBase_obs⟩ := sub25ChildAGlue_exists_wideBodyData_clear_obs Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hFull hCr outCaps S1 hS1_clear hExt sep G Sel
    V hρB_cl hρB_disj W GN hCaseA Z_obs hZobs_cl hZobs_core
  have hZres_disj_body : Disjoint Z_res (⋃ z, (B.branch z).bodyEnv) :=
    sub25ChildAGlue_wideBody_disj_Zres B (subset_union_left.trans subset_union_left) hZobs_WZ hRaw_disj_Zres hBase_obs
  -- Step 7: Assemble `D : CdxUltra25SelectedWideBodyData Sel`.
  have hTight : ∀ p : S2BPuncIdx Sel,
      0 < W.old.τ_star p ∧ |W.old.τ_star p| ≤ 1 / 32 ∧
      |W.old.φ_star p| ≤ 1 / 64 ∧ |W.old.s_star p| ≤ 1 / 64 :=
    fun p => ⟨hSlab.hτ_pos p, hSlab.hτ_tight p, hSlab.hφ_tight p, hSlab.hs_tight p⟩
  have hOpenExt : ∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom)
      (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) := by
    intro p s
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let F := cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom
    have hTarget : Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) :=
      hLimSpec t p rfl (W0.old.hp_params p) s (W0.tilt p) (hEps_lim p)
    have hStage (l : Qv.Q.S.κ) : Disjoint F (S1.T l).stage.toThickened.thickening :=
      (W.regular p s).2.2.2.1.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩)))
    have hCollar (l : Qv.Q.S.κ) :
        Disjoint F ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) := by
      by_cases hl : l = t.1
      · rw [hl]; exact hTarget.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 t.1)
      · exact hTarget.mono_right ((Set.image_subset_range _ _).trans
          (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 (Ne.symm hl)))
    exact cdxUltra25_ext_clear_transfer t.1 hTarget hStage hCollar p.1.1
  have hOuterExt (p : S2BPuncIdx Sel) :
      Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) :=
    (hOpenExt p (GN.glued p).sgnV1).mono_left
      ((GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))
  obtain ⟨Body, hEnv, f, hSel⟩ := cdxUltra25_literal_wide_body_with_longitude_contained hCaseA hOuterExt B
    (fun p => (hTight p).2.1) (fun p => (hTight p).2.2.2)
  let D : CdxUltra25SelectedWideBodyData Sel := {
    V := V, ρ_B := ρ_B, W := W, hTight := hTight, hOpenExt := hOpenExt
    GN := GN, hOuterExt := hOuterExt, B := B, Body := Body, hEnv := hEnv, f := f, hSelected := hSel
  }
  have hZbody_eq : (⋃ z, (D.Body.branch z).bodyEnv) = ⋃ z, (B.branch z).bodyEnv := Set.iUnion_congr hEnv
  -- Step 8: Inhabit `R2BSub25ChildAShellSpecV3 D.Body` (verbatim from `ChildALead_03`).
  have hEntry_sub_Zobs : ∀ (p : S2BPuncIdx Sel) (z : Euc4),
      29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
      let y := (Sel.partner p.1 p.2).1
      let T := TG y (hCaseA p)
      (G.C (s2bOppBranch y)).disc.extMap
        (r2b_09b_straightEntryMap (isB := false) T.tr_opp
          (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
          (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) (GN.glued p).sgnV1 (B_both p (GN.glued p).sgnV1).c_Lam z) ∈ Z_obs := by
    intro p z hz1 hz2 hz3
    let y := (Sel.partner p.1 p.2).1
    let sgn := (GN.glued p).sgnV1
    let EB := B_both p sgn
    let Q := r2b_09b_straightEntryMap (isB := false) (TG y (hCaseA p)).tr_opp
      (W0.old.τ_star p) (W0.old.φ_star p) (W0.old.s_star p)
      (W0.old.ε_s p) (W0.old.ε_t0 p) (W0.old.ε_t1 p) sgn EB.c_Lam
    have hQb := EB.hQ_bounds z hz1 hz2 hz3
    have hr_le : ‖euc4FstCLM (Q z)‖ ≤ r_hi_W ⟨y, hCaseA p⟩ := by
      have h1 : ‖euc4FstCLM (Q z)‖ ≤ r_max p sgn := hrMax_le p sgn z ⟨hz1, hz2, hz3⟩
      have hp_in : p ∈ (s2b_inPunc_finite Sel y).toFinset := (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
      have h2 : r_max p sgn ≤ r_hi_W ⟨y, hCaseA p⟩ := by
        dsimp only [r_hi_W]; rw [dite_eq_left ⟨p, hp_in⟩]
        refine le_trans ?_ (le_max_right _ _)
        refine le_trans ?_ (Finset.le_sup' (fun q => max (r_max q false) (r_max q true)) hp_in)
        cases sgn <;> [exact le_max_left _ _; exact le_max_right _ _]
      exact h1.trans h2
    have hsnd0_ge : 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM (Q z)) 0 := by
      have hdiff1 : |(euc4SndCLM (Q z)) 0 - (childA_wIn (W0.old.τ_star p) (W0.old.s_star p)
          (W0.old.ε_t1 p) sgn (euc4SndCLM z)) 0| < sub25ChildAGlue_tauMin Sel y / 4 := by
        have hnorm : ‖euc4SndCLM (Q z) - childA_wIn (W0.old.τ_star p) (W0.old.s_star p)
            (W0.old.ε_t1 p) sgn (euc4SndCLM z)‖ < sub25ChildAGlue_tauMin Sel y / 4 := by
          have h3 : ‖euc4SndCLM (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
              (W0.old.s_star p) (W0.old.ε_t1 p) sgn EB.c_Lam z)‖ ≤
              ‖Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                (W0.old.s_star p) (W0.old.ε_t1 p) sgn EB.c_Lam z‖ := by
            have hsq : ‖Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                (W0.old.s_star p) (W0.old.ε_t1 p) sgn EB.c_Lam z‖ ^ 2 =
                ‖euc4FstCLM (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                  (W0.old.s_star p) (W0.old.ε_t1 p) sgn EB.c_Lam z)‖ ^ 2 +
                ‖euc4SndCLM (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                  (W0.old.s_star p) (W0.old.ε_t1 p) sgn EB.c_Lam z)‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
                Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
              simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
                euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
              ring
            nlinarith [hsq, norm_nonneg (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                (W0.old.s_star p) (W0.old.ε_t1 p) sgn EB.c_Lam z),
              norm_nonneg (euc4SndCLM (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                (W0.old.s_star p) (W0.old.ε_t1 p) sgn EB.c_Lam z)),
              sq_nonneg ‖euc4FstCLM (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                (W0.old.s_star p) (W0.old.ε_t1 p) sgn EB.c_Lam z)‖]
          rw [map_sub] at h3
          have hPs : euc4SndCLM (r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
              (W0.old.s_star p) (W0.old.ε_t1 p) sgn EB.c_Lam z) =
              childA_wIn (W0.old.τ_star p) (W0.old.s_star p) (W0.old.ε_t1 p) sgn (euc4SndCLM z) := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hPs] at h3; exact h3.trans_lt hQb.2.2.2.1
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (euc4SndCLM (Q z) - childA_wIn (W0.old.τ_star p) (W0.old.s_star p)
          (W0.old.ε_t1 p) sgn (euc4SndCLM z)) 0).trans_lt hnorm
      have hdiff2 : |(childA_wIn (W0.old.τ_star p) (W0.old.s_star p) (W0.old.ε_t1 p) sgn (euc4SndCLM z)) 0 -
          8 * W0.old.τ_star p| ≤ 8 * W0.old.ε_t1 p := by
        rw [childA_wIn_apply0]
        have heq : 8 * (W0.old.τ_star p + W0.old.ε_t1 p * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
            else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1))) - 8 * W0.old.τ_star p =
            8 * W0.old.ε_t1 p * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
              else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)) := by ring
        rw [heq, abs_mul, abs_of_pos (by have := (W0.old.hp_params p).hεt1_pos; positivity)]
        have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
            else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)| ≤ 1 := by
          split_ifs <;> simpa [abs_neg] using Real.abs_sin_le_one _
        nlinarith [h1, (W0.old.hp_params p).hεt1_pos]
      have hεt1_lt : 8 * W0.old.ε_t1 p < sub25ChildAGlue_tauMin Sel y / 4 := by
        linarith [(W0.old.hp_params p).hεt1_le, hEps_tau p]
      have hτ_lo : 6 * sub25ChildAGlue_tauMin Sel y < 8 * W0.old.τ_star p := by
        have := hSlab.hτ_lower p; linarith
      linarith [(abs_lt.mp hdiff1).1, (abs_le.mp hdiff2).1, hεt1_lt, hτ_lo,
        (sub25ChildAGlue_tauMin_bounds Sel y).1]
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨y, hCaseA p⟩, Q z, ⟨hQb.1.le, hr_le, hQb.2.2.1.le, hsnd0_ge⟩, rfl⟩))
  have hClear_Zobs : ∀ {y : M}, y ∈ Z_obs →
      (∀ q : S2BPuncIdx Sel, y ∉ D.GN.outerShell q) → y ∉ ⋃ z, (D.B.branch z).bodyEnv :=
    fun hIn hNot => sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell B hZobs_WZ hBase_obs hIn hNot
  have hSpecV3 : Nonempty (R2BSub25ChildAShellSpecV3 D.Body) :=
    cdx25p1_57_build_specV3 Qv hLift S1 hS1_clear sep G Sel hCaseA D TG Z_res Z_obs
      (fun y hyA => Set.subset_iUnion S_res ⟨y, hyA⟩) hSlab hEps_tau hWideV
      hZres_disj_body hClear_Zobs B_both hBboth_cLam hEntry_sub_Zobs
  -- Step 9: Prove full Stage-2 body clearance of `K_rise`, `K_shelf`, and strict `K_des`!
  have hKrise_in_Zobs : ∀ p : S2BPuncIdx Sel,
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      (S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + D.W.old.ε_min_tor t / 4) ⊆ Z_obs := by
    intro p t _ hz
    refine Or.inr (mem_iUnion.mpr ⟨t, ?_⟩)
    dsimp only [S_mer_tor]; rw [dite_eq_left ⟨p, rfl⟩]
    exact Or.inl (Or.inl hz)
  have hKshelf_in_Zobs : ∀ p : S2BPuncIdx Sel,
      let y := (Sel.partner p.1 p.2).1
      let t := s2bParBranchTorusIdx y
      (S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (sub25ChildAGlue_tauMin Sel y / 2) (1 / 4) (1 / 8)
        (1 + D.W.old.ε_min_tor t / 8) (1 + D.W.old.ε_min_tor t / 4) ⊆ Z_obs := by
    intro p y t; rintro _ ⟨z, hz, rfl⟩
    have hτ_eq : sub25ChildAGlue_tauMin Sel y = τ_tor t := by dsimp only [τ_tor, y]; rw [hy_eq_tor p]
    refine Or.inr (mem_iUnion.mpr ⟨t, ?_⟩)
    dsimp only [S_mer_tor]; rw [dite_eq_left ⟨p, rfl⟩]
    exact Or.inl (Or.inr ⟨z, hτ_eq ▸ hz, rfl⟩)
  have hKdes_in_Zobs : ∀ p : S2BPuncIdx Sel,
      let y := (Sel.partner p.1 p.2).1
      cdxUltra25_selectedDescentReserve D.W p (sub25ChildAGlue_tauMin Sel y) ⊆ Z_obs := by
    intro p y _ hz
    let t := s2bParBranchTorusIdx y
    have hτ_eq : sub25ChildAGlue_tauMin Sel y = τ_tor t := by dsimp only [τ_tor, y]; rw [hy_eq_tor p]
    refine Or.inr (mem_iUnion.mpr ⟨t, ?_⟩)
    dsimp only [S_mer_tor]; rw [dite_eq_left ⟨p, rfl⟩]
    refine Or.inr (mem_iUnion₂.mpr ⟨p, (s2b_inPunc_finite Sel (yOfTor t)).mem_toFinset.mpr (hy_eq_tor p), ?_⟩)
    rwa [← hτ_eq]
  obtain ⟨hKrise_body, hKshelf_body, hKdes_strict_body⟩ :=
    cdx25p1_57_meridian_clear_body hCaseA D Z_obs hSlab hEps_tau hWideV hClear_Zobs
      (fun p => (hBox_props p).1) (fun p => (hBox_props p).2.1) (fun p => (hDes_props p).1)
      (fun p => (hBox_props p).2.2.1) (fun p => (hBox_props p).2.2.2.1) (fun p => (hDes_props p).2.1)
      hKrise_in_Zobs hKshelf_in_Zobs hKdes_in_Zobs
  refine ⟨D, {
    hSpecV3 := hSpecV3
    hSlab := hSlab
    hEps_tau := hEps_tau
    hWideV := hWideV
    hKrise_sub_Vinj := fun p => (hBox_props p).1
    hKshelf_sub_Vinj := fun p => (hBox_props p).2.1
    hKdes_sub_Vinj := fun p => (hDes_props p).1
    hKrise_cpt := fun p => (cdx25p1_meridianBox4D_isCompact _ _ _ _ _).image_of_continuousOn
      (((S1.t _).htor_cd _).continuousOn.mono ((hBox_props p).1.trans (V.hVinj_dom _)))
    hKshelf_cpt := fun p => (cdx25p1_meridianBox4D_isCompact _ _ _ _ _).image_of_continuousOn
      (((S1.t _).htor_cd _).continuousOn.mono ((hBox_props p).2.1.trans (V.hVinj_dom _)))
    hKdes_cpt := fun p => (hDes_props p).2.2.1
    hKrise_sub_Utor := fun p => (hBox_props p).2.2.1
    hKshelf_sub_Utor := fun p => (hBox_props p).2.2.2.1
    hKdes_sub_Utor := fun p => (hDes_props p).2.1
    hKrise_fixed := fun p => (hBox_props p).2.2.2.2.2.2.1
    hKshelf_fixed := fun p => (hBox_props p).2.2.2.2.2.2.2.1
    hKdes_fixed := fun p => (hDes_props p).2.2.2.2.1
    hKshelf_stage1 := fun p => (hBox_props p).2.2.2.2.2.2.2.2.1
    hKdes_stage1 := fun p => (hDes_props p).2.2.2.2.2
    hKrise_stage1_gt1 := fun p => (hBox_props p).2.2.2.2.2.2.2.2.2
    hKrise_body := hKrise_body
    hKshelf_body := hKshelf_body
    hKdes_strict_body := hKdes_strict_body
  }⟩

end JointReservedBody

#print axioms Poincare4DModern.Core.cdx25p1_meridianBox4D_isCompact
#print axioms Poincare4DModern.Core.cdx25p1_meridianBox4D_disj_wideShell
#print axioms Poincare4DModern.Core.cdx25p1_farFoot_clear_genericCoreSeamUnion
#print axioms Poincare4DModern.Core.cdx25p1_exists_meridianBox_preMargins
#print axioms Poincare4DModern.Core.cdx25p1_disj_retBase_and_dualCore_of_fixedShellObs
#print axioms Poincare4DModern.Core.cdx25p1_exists_jointMeridianReservedBody

end Poincare4DModern.Core
