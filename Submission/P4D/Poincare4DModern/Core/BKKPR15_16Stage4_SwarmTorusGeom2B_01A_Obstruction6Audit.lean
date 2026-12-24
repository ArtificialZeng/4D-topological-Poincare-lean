import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Geom2B — Module 01A: Formal Obstruction 6 Audit of `SwarmOblig2BPushedRoutedSpec`
(`BKKPR15_16Stage4_SwarmTorusGeom2B_01A_Obstruction6Audit`)

Formally proves (with 0 `sorry`) that AGY #52's `SwarmOblig2BPushedRoutedSpec` (`03A`/`03B`/`04A`)
still carries **Obstruction 6A, 6B, and 6C**, while `SwarmOblig2BBranchResolution`
(`swarm_oblig2B_torus_v4_canon_of_repaired_oblig2B`) is free of Obstruction 6:

1. **Obstruction 6A (`swarm_geom2B_pushedPunctureRoute_not_doublePoint`,
   `swarm_geom2B_pushedCapRouteChoice_core_injective`,
   `swarm_geom2B_pushedRoutedSpec_forces_embedded_disjoint_caps`)**:
   Even after replacing `close3GuideBox` with `close3HollowGuideBox` (`(euc4ToEuc2Prod p).1 ≠ 0`),
   `0` remains a limit point of `close3HollowGuideBox`. At any self-double-point
   `C.disc.core u₁ = C.disc.core u₂` (`u₁ ≠ u₂`), the 4D Inverse Function Theorem (`C.bij_fderiv`
   at `(u₂, 0)`) produces an open 4-ball around `C.disc.core u₂ = R.E 0` inside
   `C.disc.framing '' {p | r_H / 2 < ‖p.1 - u₁‖}`, which `R.E '' close3HollowGuideBox` must enter
   by continuity at `0` — directly contradicting `R.hHollowBox_disj_cap_far`!
   Hence `SwarmOblig2BPushedRoutedSpec` STILL forces globally embedded, pairwise-disjoint smooth
   caps on every `.parallelTorus` branch.
2. **Obstruction 6B (`swarm_geom2B_pushedCapRouteChoice_no_interior_lower_hit`)**:
   Because `SwarmOblig2BPushedCapRouteChoice.routedPunctured.hC_punc_lower` only removes finitely
   many isolated points `(p.1 : Euc 2) ≠ (R j).u_s`, continuity of `C.disc.core` forces
   `C.disc.core u ∉ interior S_lower` for EVERY `u ∈ OpenD2` (including `u = (R j).u_s`),
   blocking all interior own-Stage-1 push-downs.
3. **Obstruction 6C (`swarm_geom2B_pushedRoutedSpec_no_foreign_stage1_hit`)**:
   Because `SwarmOblig2BPushedCapRouteChoice.bodyEnv` uses the unpunctured `Set.range C.disc.framing`,
   `parBody_disj_foreign_stage1` blocks every foreign-Stage-1 push-down.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Geom2BEucHelpers

lemma geom2B_norm_euc2Prod_right_zero (u : Euc 2) :
    ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ = ‖u‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, (0 : Euc 2))), norm_nonneg u]

lemma geom2B_euc2Prod_zero_zero :
    euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
  ext i; fin_cases i <;> simp [euc2ProdToEuc4]

private lemma geom2B_zero_mem_close3GuideBox {L R_cap ε_cap : ℝ}
    (hL : 0 < L) (hR : 0 < R_cap) (hε : 0 < ε_cap) :
    (0 : Euc4) ∈ close3GuideBox L R_cap ε_cap := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have h1 : (euc4ToEuc2Prod (0 : Euc4)).1 = 0 := by ext i; fin_cases i <;> simp [euc4ToEuc2Prod]
    rw [h1, norm_zero]; exact hR.le
  · have h2 : (euc4ToEuc2Prod (0 : Euc4)).2 0 = 0 := by simp [euc4ToEuc2Prod]
    rw [h2]; linarith
  · have h2 : (euc4ToEuc2Prod (0 : Euc4)).2 0 = 0 := by simp [euc4ToEuc2Prod]
    rw [h2]; linarith
  · have h3 : (euc4ToEuc2Prod (0 : Euc4)).2 1 = 0 := by simp [euc4ToEuc2Prod]
    rw [h3, abs_zero]; exact hε.le

private lemma geom2B_hollowGuideBox_meets_ball {L R_cap ε_cap δ : ℝ}
    (hL : 0 < L) (hR : 0 < R_cap) (hε : 0 < ε_cap) (hδ : 0 < δ) :
    ∃ z : Euc4, z ∈ Metric.ball (0 : Euc4) δ ∧ z ∈ close3HollowGuideBox L R_cap ε_cap := by
  let t : ℝ := min (δ / 2) (R_cap / 2)
  have ht0 : 0 < t := lt_min (half_pos hδ) (half_pos hR)
  have ht_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have ht_R : t ≤ R_cap := (min_le_right _ _).trans (by linarith)
  let z : Euc4 := euc2ProdToEuc4 (t • torusBaseE0, 0)
  have hz_fst : (euc4ToEuc2Prod z).1 = t • torusBaseE0 := by
    simp [z, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hz_snd : (euc4ToEuc2Prod z).2 = 0 := by
    simp [z, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hnorm_t : ‖t • torusBaseE0‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_torusBaseE0, mul_one]
  refine ⟨z, ?_, ⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff, geom2B_norm_euc2Prod_right_zero, hnorm_t]; exact ht_δ
  · rw [hz_fst, hnorm_t]; exact ht_R
  · rw [hz_snd]; simp; linarith
  · rw [hz_snd]; simp; linarith
  · rw [hz_snd]; simp; exact hε.le
  · rw [hz_fst]; intro h0; rw [h0, norm_zero] at hnorm_t; linarith

end Geom2BEucHelpers

section Obstruction6Audit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
private lemma geom2B_open_nhds_image_of_bij {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {u₂ : ClosedD2} (hu₂ : ‖(u₂ : Euc 2)‖ < 1)
    {r_min : ℝ} {u_s : Euc 2} (hfar : r_min < ‖(u₂ : Euc 2) - u_s‖) :
    C.disc.core u₂ ∈ interior (C.disc.framing '' {p : StandardHandle | r_min < ‖(p.1 : Euc 2) - u_s‖}) := by
  let p₂ : StandardHandle := (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)
  let z₂ : Euc4 := handleToEuc4 p₂
  let e := chartAt Euc4 (C.disc.extMap z₂)
  have hcd : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) z₂ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₂
        C.disc.contMDiff_extMap.contMDiffAt)
  let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ C.disc.extMap) z₂)
    (LinearMap.ker_eq_bot.mpr (C.bij_fderiv p₂).1)
    (LinearMap.range_eq_top.mpr (C.bij_fderiv p₂).2)
  have hfd : HasFDerivAt (e ∘ C.disc.extMap) (L : Euc4 →L[ℝ] Euc4) z₂ :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  let φ := hcd.toOpenPartialHomeomorph (e ∘ C.disc.extMap) hfd (by simp)
  have hz₂_φ : z₂ ∈ φ.source := hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  let U_dom : Set Euc4 :=
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 ∧
      r_min < ‖(euc4ToEuc2Prod z).1 - u_s‖} ∩
    (C.disc.extMap ⁻¹' e.source) ∩ φ.source
  have hUdom_open : IsOpen U_dom := by
    have h1 : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 ∧
        r_min < ‖(euc4ToEuc2Prod z).1 - u_s‖} :=
      (isOpen_lt (contDiff_fst.comp contDiff_euc4ToEuc2Prod).continuous.norm continuous_const).inter
        ((isOpen_lt (contDiff_snd.comp contDiff_euc4ToEuc2Prod).continuous.norm continuous_const).inter
          (isOpen_lt continuous_const (((contDiff_fst.comp contDiff_euc4ToEuc2Prod).continuous.sub continuous_const).norm)))
    exact (h1.inter (e.open_source.preimage C.disc.contMDiff_extMap.continuous)).inter φ.open_source
  have hz₂_Udom : z₂ ∈ U_dom := by
    refine ⟨⟨⟨?_, ?_, ?_⟩, mem_chart_source Euc4 _⟩, hz₂_φ⟩
    · simpa [z₂, p₂, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hu₂
    · simp [z₂, p₂, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    · simpa [z₂, p₂, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hfar
  have hImg_open : IsOpen (φ '' U_dom) :=
    φ.isOpen_image_of_subset_source hUdom_open inter_subset_right
  let V : Set M := e.source ∩ e ⁻¹' (φ '' U_dom)
  have hV_open : IsOpen V := e.isOpen_inter_preimage hImg_open
  have hp₂_V : C.disc.core u₂ ∈ V := by
    have heq : C.disc.core u₂ = C.disc.extMap z₂ := (C.disc.extMap_eq p₂).symm
    rw [heq]
    exact ⟨mem_chart_source Euc4 _, ⟨z₂, hz₂_Udom, rfl⟩⟩
  refine mem_interior.mpr ⟨V, ?_, hV_open, hp₂_V⟩
  rintro y ⟨hy_src, ⟨z, hz_U, hz_eq⟩⟩
  have hφ_z : φ z = e (C.disc.extMap z) := rfl
  rw [hφ_z] at hz_eq
  have hy_eq : C.disc.extMap z = y := e.injOn hz_U.1.2 hy_src hz_eq
  let q : StandardHandle :=
    (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz_U.1.1.1.le⟩,
     ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz_U.1.1.2.1.le⟩)
  refine ⟨q, hz_U.1.1.2.2, ?_⟩
  rw [← C.disc.extMap_eq q]
  have hqz : handleToEuc4 q = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  rw [hqz, hy_eq]

/-- **Obstruction 6A (`swarm_geom2B_pushedPunctureRoute_not_doublePoint`)**:
Even with `close3HollowGuideBox`, NO `SwarmOblig2BPushedPunctureRoute Qv hLift C` can place
`R.u_s` at ANY self-intersection `u₁` of `C.disc.core` (`u₁ ≠ u₂`, `C.disc.core u₁ = C.disc.core u₂`)! -/
theorem swarm_geom2B_pushedPunctureRoute_not_doublePoint
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmOblig2BPushedPunctureRoute Qv hLift C)
    {u₁ u₂ : ClosedD2} (hne : u₁ ≠ u₂) (hHit : C.disc.core u₁ = C.disc.core u₂) :
    R.u_s ≠ (u₁ : Euc 2) := by
  intro hu_eq
  have h0_ball : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) ∈ Metric.ball (0 : Euc4) R.r_H := by
    rw [geom2B_euc2Prod_zero_zero]; exact mem_ball_self R.hrH0
  have hE0 : R.E 0 = C.disc.core u₁ := by
    have h1 := R.hHs_eq 0 0 h0_ball
    rw [geom2B_euc2Prod_zero_zero, R.hHs0, add_zero, hu_eq] at h1
    exact h1.trans (C.disc.extMap_eq (u₁, ⟨0, mem_closedBall_self zero_le_one⟩))
  by_cases hfar : R.r_H / 2 < ‖(u₂ : Euc 2) - R.u_s‖
  · have hu₁_lt : ‖(u₁ : Euc 2)‖ < 1 := by rw [← hu_eq]; linarith [R.hu_s_rH, R.hrH0]
    have hu₂_lt : ‖(u₂ : Euc 2)‖ < 1 := by
      by_contra hge; push Not at hge
      have hu₂_1 : ‖(u₂ : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u₂.2) hge
      let ar : attachingRegion := ⟨(u₂, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu₂_1⟩
      exact Set.disjoint_left.mp C.open_disj_bdy
        ⟨(u₁, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu₁_lt, rfl⟩
        ⟨ar, (C.disc.agrees_boundary ar).symm.trans hHit.symm⟩
    have hmem_int := geom2B_open_nhds_image_of_bij C hu₂_lt hfar
    rw [← hHit, ← hE0] at hmem_int
    have h0_UE : (0 : Euc4) ∈ R.U_E := R.hBox_sub (geom2B_zero_mem_close3GuideBox R.hL R.hRcap R.hεcap)
    have hE_cont : ContinuousAt R.E 0 := R.hE_cd.continuousOn.continuousAt (R.hUE_open.mem_nhds h0_UE)
    have hpre : R.E ⁻¹' interior (C.disc.framing '' {p : StandardHandle | R.r_H / 2 < ‖(p.1 : Euc 2) - R.u_s‖}) ∈
        𝓝 (0 : Euc4) :=
      hE_cont.preimage_mem_nhds (isOpen_interior.mem_nhds hmem_int)
    obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
    obtain ⟨z, hz_ball, hz_hol⟩ := geom2B_hollowGuideBox_meets_ball R.hL R.hRcap R.hεcap hδ0
    exact Set.disjoint_left.mp R.hHollowBox_disj_cap_far (interior_subset (hδ_sub hz_ball)) ⟨z, hz_hol, rfl⟩
  · push Not at hfar
    let u : Euc 2 := (u₂ : Euc 2) - R.u_s
    have hu_ne : u ≠ 0 := by
      intro h0
      have hval : (u₂ : Euc 2) = (u₁ : Euc 2) := by
        have := sub_eq_zero.mp h0; rwa [hu_eq] at this
      exact hne (Subtype.ext hval.symm)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hu_lt : ‖u‖ < R.r_H := by linarith [R.hrH0]
    have hz_ball : euc2ProdToEuc4 (u, (0 : Euc 2)) ∈ Metric.ball (0 : Euc4) R.r_H := by
      rw [mem_ball_zero_iff, geom2B_norm_euc2Prod_right_zero]; exact hu_lt
    have hEz : R.E (R.H_start (euc2ProdToEuc4 (u, (0 : Euc 2)))) = R.E (R.H_start 0) := by
      rw [R.hHs0, hE0, R.hHs_eq u 0 hz_ball]
      have hadd : R.u_s + u = (u₂ : Euc 2) := add_sub_cancel R.u_s (u₂ : Euc 2)
      rw [hadd]
      exact (C.disc.extMap_eq (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hHit.symm
    have hHz0 : R.H_start (euc2ProdToEuc4 (u, (0 : Euc 2))) = 0 :=
      (R.hE_inj (R.hHs_sub _ hz_ball) (R.hHs_sub 0 (mem_ball_self R.hrH0)) hEz).trans R.hHs0
    have hfst0 : (euc4ToEuc2Prod (R.H_start (euc2ProdToEuc4 (u, (0 : Euc 2))))).1 = 0 := by
      rw [hHz0]; ext i; fin_cases i <;> simp [euc4ToEuc2Prod]
    exact R.hHs_axis u hu_pos hu_lt hfst0

/-- Extract the underlying base cap `C : SmoothCap4D b` from `SwarmOblig2BPushedCapRouteChoice`. -/
def SwarmOblig2BPushedCapRouteChoice.baseCap
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    (ch : SwarmOblig2BPushedCapRouteChoice Qv hLift S_lower (b := b) η_branch) : SmoothCap4D b :=
  match ch with
  | .embedded C .. => C
  | .routedPunctured C .. => C

/-- **Obstruction 6A Corollary (`swarm_geom2B_pushedCapRouteChoice_core_injective`)**:
EVERY `SwarmOblig2BPushedCapRouteChoice` — including `.routedPunctured`! — STILL unconditionally
forces `Function.Injective ch.baseCap.disc.core` (`doublePoints = ∅`)! -/
theorem swarm_geom2B_pushedCapRouteChoice_core_injective
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    (ch : SwarmOblig2BPushedCapRouteChoice Qv hLift S_lower (b := b) η_branch) :
    Function.Injective ch.baseCap.disc.core ∧ ch.baseCap.disc.doublePoints = ∅ := by
  have hInj : Function.Injective ch.baseCap.disc.core := by
    cases ch with
    | embedded C hInj _ _ =>
      intro u₁ u₂ hEq
      exact congrArg Prod.fst (hInj (show C.disc.framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) =
        C.disc.framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩) from hEq))
    | routedPunctured C g _ R _ hCore_inj_off _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro u₁ u₂ hEq
      by_contra hne
      have hu1_off : ∀ j : Fin g, (u₁ : Euc 2) ≠ (R j).u_s := fun j h =>
        swarm_geom2B_pushedPunctureRoute_not_doublePoint (R j) hne hEq h.symm
      have hu2_off : ∀ j : Fin g, (u₂ : Euc 2) ≠ (R j).u_s := fun j h =>
        swarm_geom2B_pushedPunctureRoute_not_doublePoint (R j) (Ne.symm hne) hEq.symm h.symm
      exact hne (hCore_inj_off hu1_off hu2_off hEq)
  refine ⟨hInj, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro ⟨u₁, u₂⟩ ⟨hne, hEq⟩
  exact hne (hInj hEq)

/-- **Obstruction 6B (`swarm_geom2B_pushedCapRouteChoice_no_interior_lower_hit`)**:
Because `hC_punc_lower` only removes finitely many isolated points `(R j).u_s`, continuity of
`C.disc.core` forces EVERY open core point `C.disc.core u` (`u ∈ OpenD2`, including `u = (R j).u_s`!)
to miss `interior S_lower` — blocking all interior own-Stage-1 push-downs! -/
theorem swarm_geom2B_pushedCapRouteChoice_no_interior_lower_hit
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    (ch : SwarmOblig2BPushedCapRouteChoice Qv hLift S_lower (b := b) η_branch)
    {u : ClosedD2} (hu : (u : Euc 2) ∈ OpenD2) :
    ch.baseCap.disc.core u ∉ interior S_lower := by
  intro hmem
  cases ch with
  | embedded C _ hOpen _ =>
    exact Set.disjoint_left.mp hOpen
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ (interior_subset hmem)
  | routedPunctured C g _ R _ _ _ _ hC_punc _ _ _ _ _ _ _ _ _ _ _ =>
    have hpre : C.disc.core ⁻¹' interior S_lower ∈ 𝓝 u :=
      C.disc.core.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hmem)
    obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
    have hu_lt : ‖(u : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hu
    let r_lim : ℝ := min (δ / 2) ((1 - ‖(u : Euc 2)‖) / 2)
    have hrlim0 : 0 < r_lim := lt_min (half_pos hδ0) (half_pos (sub_pos.mpr hu_lt))
    let badT : Set ℝ := (fun j : Fin g => ((R j).u_s - (u : Euc 2)) 0) '' Set.univ
    have hbad_fin : badT.Finite := Set.finite_univ.image _
    have hIoo_inf : (Set.Ioo (0 : ℝ) r_lim).Infinite := Set.Ioo_infinite hrlim0
    obtain ⟨t, ht_mem, ht_not⟩ := (hIoo_inf.sdiff hbad_fin).nonempty
    let v : Euc 2 := (u : Euc 2) + t • torusBaseE0
    have hv_norm_lt : ‖v‖ < 1 := by
      have htri := norm_add_le (u : Euc 2) (t • torusBaseE0)
      rw [norm_smul, Real.norm_of_nonneg ht_mem.1.le, norm_torusBaseE0, mul_one] at htri
      have : t < (1 - ‖(u : Euc 2)‖) / 2 := ht_mem.2.trans_le (min_le_right _ _)
      linarith
    let vD : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv_norm_lt.le⟩
    have hv_ball : vD ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      change ‖(u : Euc 2) + t • torusBaseE0 - (u : Euc 2)‖ < δ
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_mem.1.le, norm_torusBaseE0, mul_one]
      exact lt_trans (ht_mem.2.trans_le (min_le_left _ _)) (half_lt_self hδ0)
    have hv_ne : ∀ j : Fin g, (vD : Euc 2) ≠ (R j).u_s := by
      intro j hEq
      apply ht_not
      refine ⟨j, trivial, ?_⟩
      have h0 : ((u : Euc 2) + t • torusBaseE0) 0 = (R j).u_s 0 := congrArg (fun x : Euc 2 => x 0) hEq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusBaseE0, Matrix.cons_val_zero, mul_one] at h0
      change (R j).u_s 0 - (u : Euc 2) 0 = t
      linarith
    exact Set.disjoint_left.mp hC_punc
      ⟨(vD, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨mem_ball_zero_iff.mpr hv_norm_lt, hv_ne⟩, rfl⟩
      (interior_subset (hδ_sub hv_ball))

/-- **Obstruction 6C (`swarm_geom2B_pushedRoutedSpec_no_foreign_stage1_hit`)**:
Because `SwarmOblig2BPushedCapRouteChoice.bodyEnv` includes the unpunctured
`Set.range C.disc.framing`, `parBody_disj_foreign_stage1` forbids EVERY foreign Stage-1 hit! -/
theorem swarm_geom2B_pushedRoutedSpec_no_foreign_stage1_hit
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (sp : SwarmOblig2BPushedRoutedSpec S1 η_branch)
    {k l : Qv.Q.S.κ} (hkl : k ≠ l) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sp.hG_eq k))) :
    Disjoint (Set.range (sp.choiceA k j h).baseCap.disc.framing) (S1.T l).stage.toThickened.thickening ∧
    Disjoint (Set.range (sp.choiceB k j h).baseCap.disc.framing) (S1.T l).stage.toThickened.thickening := by
  have hsub : ∀ {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
      (ch : SwarmOblig2BPushedCapRouteChoice Qv hLift S_lower (b := b) η_branch),
      Set.range ch.baseCap.disc.framing ⊆ ch.bodyEnv := fun ch => by
    cases ch with
    | embedded => exact Subset.rfl
    | routedPunctured => exact subset_union_left
  exact ⟨(sp.parBody_disj_foreign_stage1 k l hkl j h).1.mono_left (hsub _),
         (sp.parBody_disj_foreign_stage1 k l hkl j h).2.mono_left (hsub _)⟩

/-- **Obstruction 6 Master Summary (`swarm_geom2B_pushedRoutedSpec_forces_embedded_disjoint_caps`)**:
Any `sp : SwarmOblig2BPushedRoutedSpec S1 η_branch` STILL unconditionally implies the existence of
globally embedded, pairwise-disjoint smooth caps on every `.parallelTorus` branch of `S1`, whose
open cores miss `interior (S1.T k).thickening` and whose full framings miss every foreign
`(S1.T l).thickening`! -/
theorem swarm_geom2B_pushedRoutedSpec_forces_embedded_disjoint_caps
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (sp : SwarmOblig2BPushedRoutedSpec S1 η_branch) :
    ∃ (CA : ∀ k j, S1.isParTorus k (j.cast (sp.hG_eq k)) →
          SmoothCap4D ((S1.T k).stage.toThickened.basisA j))
      (CB : ∀ k j, S1.isParTorus k (j.cast (sp.hG_eq k)) →
          SmoothCap4D ((S1.T k).stage.toThickened.basisB j)),
      (∀ k j h, Function.Injective (CA k j h).disc.framing ∧
        Function.Injective (CB k j h).disc.framing) ∧
      (∀ k j h, Set.range (CA k j h).disc.framing ⊆ (sp.choiceA k j h).bodyEnv ∧
        Set.range (CB k j h).disc.framing ⊆ (sp.choiceB k j h).bodyEnv) ∧
      (∀ k j h (u : ClosedD2), (u : Euc 2) ∈ OpenD2 →
        (CA k j h).disc.core u ∉ interior (S1.T k).stage.toThickened.thickening ∧
        (CB k j h).disc.core u ∉ interior (S1.T k).stage.toThickened.thickening) ∧
      Pairwise (fun (x y : SwarmOblig2BParBranchIdx S1 sp.hG_eq) =>
        Disjoint
          (match x.2.1, x.2.2 with
            | .inl j, h => Set.range (CA x.1 j h).disc.framing
            | .inr j, h => Set.range (CB x.1 j h).disc.framing)
          (match y.2.1, y.2.2 with
            | .inl j, h => Set.range (CA y.1 j h).disc.framing
            | .inr j, h => Set.range (CB y.1 j h).disc.framing)) := by
  classical
  have hThinOne : ∀ {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      {S_lower : Set M} (ch : SwarmOblig2BPushedCapRouteChoice Qv hLift S_lower (b := b) η_branch),
      ∃ C' : SmoothCap4D b,
        Function.Injective C'.disc.framing ∧
        Set.range C'.disc.framing ⊆ ch.bodyEnv ∧
        (∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C'.disc.core u ∉ interior S_lower) := by
    intro b S_lower ch
    let C := ch.baseCap
    have hCoreInj : Set.InjOn C.disc.core (Set.univ : Set ClosedD2) :=
      (swarm_geom2B_pushedCapRouteChoice_core_injective ch).1.injOn
    obtain ⟨r_inj, ρ_inj, hrinj0, hrinj1, hρinj0, hρinj1, hInj⟩ :=
      C.exists_thinNormal_injOn_punctured isClosed_univ hCoreInj
    let C' := C.thinNormal hρinj0 hρinj1 hrinj0 hrinj1
    have hC'_inj : Function.Injective C'.disc.framing := fun p q hEq => by
      have hExt : C'.disc.extMap (handleToEuc4 p) = C'.disc.extMap (handleToEuc4 q) := by
        rw [C'.disc.extMap_eq p, C'.disc.extMap_eq q]; exact hEq
      exact isEmbedding_handleToEuc4.injective
        (hInj hρinj0 hρinj1 hrinj0 hrinj1 le_rfl le_rfl ⟨p, trivial, rfl⟩ ⟨q, trivial, rfl⟩ hExt)
    have hBaseSub : Set.range C.disc.framing ⊆ ch.bodyEnv := by
      cases ch with
      | embedded => exact Subset.rfl
      | routedPunctured => exact subset_union_left
    have hSub : Set.range C'.disc.framing ⊆ ch.bodyEnv :=
      (C.thinNormal_range_subset hρinj0 hρinj1 hrinj0 hrinj1).trans hBaseSub
    have hCoreEq : ∀ u : ClosedD2, C'.disc.core u = C.disc.core u := fun u => by
      change C.disc.framing (u, ⟨thinNormalScale ρ_inj r_inj ‖(u : Euc 2)‖ • (0 : Euc 2), _⟩) =
        C.disc.framing (u, ⟨0, _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _))
    exact ⟨C', hC'_inj, hSub, fun u hu => by
      rw [hCoreEq u]; exact swarm_geom2B_pushedCapRouteChoice_no_interior_lower_hit ch hu⟩
  choose CA hCA_inj hCA_sub hCA_open using fun k j h => hThinOne (sp.choiceA k j h)
  choose CB hCB_inj hCB_sub hCB_open using fun k j h => hThinOne (sp.choiceB k j h)
  refine ⟨CA, CB, fun k j h => ⟨hCA_inj k j h, hCB_inj k j h⟩,
    fun k j h => ⟨hCA_sub k j h, hCB_sub k j h⟩,
    fun k j h u hu => ⟨hCA_open k j h u hu, hCB_open k j h u hu⟩, fun x y hxy => ?_⟩
  have hpw := sp.parBodies_pw hxy
  rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩ <;> rcases y with ⟨ky, ⟨jy | jy, hy⟩⟩ <;> dsimp only at hpw ⊢
  · exact hpw.mono (hCA_sub kx jx hx) (hCA_sub ky jy hy)
  · exact hpw.mono (hCA_sub kx jx hx) (hCB_sub ky jy hy)
  · exact hpw.mono (hCB_sub kx jx hx) (hCA_sub ky jy hy)
  · exact hpw.mono (hCB_sub kx jx hx) (hCB_sub ky jy hy)

end Obstruction6Audit

#print axioms swarm_geom2B_pushedPunctureRoute_not_doublePoint
#print axioms swarm_geom2B_pushedCapRouteChoice_core_injective
#print axioms swarm_geom2B_pushedCapRouteChoice_no_interior_lower_hit
#print axioms swarm_geom2B_pushedRoutedSpec_no_foreign_stage1_hit
#print axioms swarm_geom2B_pushedRoutedSpec_forces_embedded_disjoint_caps

end Poincare4DModern.Core
