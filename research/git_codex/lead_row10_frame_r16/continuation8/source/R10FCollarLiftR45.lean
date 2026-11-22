import R10FSmoothSourceR45
import R10FMarkedRangeR42

/-!
# R4.5 Collar Lift from Closed-Range Containment (`Poincare4D.R10F.R45`)

Proves that closed-collar range containment (`range CF.map ⊆ range S.source.intoTower`)
automatically implies full `R41.LiftConditions CF S.source` (`open_avoids_frontier`
follows on the root torus via `inducedFullMark_open_iff` + `finite_positive_iff_norm`,
and on the interior of the collar via invariance of domain `open_ball_image_in_interior`).
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology TopologicalSpace Function
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R45

open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius)
open GlobalSelfPlumbing (normalRadius)
open PlacementContractR3
open ActualStableStage (definingData)
open JointAssociationR4 (finiteInKR4)
open R41 R42 R43 R44

local notation "E₄" => EuclideanSpace ℝ (Fin 4)

/-- Auxiliary 4-ball embedding centered at an interior point of `OpenCollar Q cut`. -/
private theorem collar_interior_ball_in_range {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {F : RepairedFramedTower N Q} (CF : ClosedFrameLeafR45 F)
    (x : ThreadingContract.OpenCollar Q F.base.cut)
    (hlt : ‖x.val.1.val‖ < outerRadius (rootKinks Q)) :
    letI := (ActualExplicitSeam.smoothStage Q 5).charts
    CF.map (CF.restrict x) ∈ interior (range CF.map) := by
  letI := (ActualExplicitSeam.smoothStage Q 5).charts
  let R := outerRadius (rootKinks Q)
  let m := min (min (‖x.val.1.val‖ - F.base.cut) (R - ‖x.val.1.val‖))
    (normalRadius - ‖x.val.2.val‖)
  let δ := (1 / 2 : ℝ) * m
  have h1 : 0 < ‖x.val.1.val‖ - F.base.cut := sub_pos.mpr x.property
  have h2 : 0 < R - ‖x.val.1.val‖ := sub_pos.mpr hlt
  have h3 : 0 < normalRadius - ‖x.val.2.val‖ := sub_pos.mpr (mem_ball_zero_iff.mp x.val.2.property)
  have hm_pos : 0 < m := lt_min (lt_min h1 h2) h3
  have hδ : 0 < δ := mul_pos (by norm_num) hm_pos
  have hδm : δ < m := by dsimp [δ]; linarith
  have hδ1 : δ < ‖x.val.1.val‖ - F.base.cut :=
    hδm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ < R - ‖x.val.1.val‖ :=
    hδm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : δ < normalRadius - ‖x.val.2.val‖ :=
    hδm.trans_le (min_le_right _ _)
  let c1 (v : E₄) : ℂ := Complex.equivRealProdCLM.symm (v 0, v 1)
  let c2 (v : E₄) : ℂ := Complex.equivRealProdCLM.symm (v 2, v 3)
  let z1 (v : E₄) : ℂ := x.val.1.val + δ * c1 v
  let z2 (v : E₄) : ℂ := x.val.2.val + δ * c2 v
  have hnorm_pair (v : FourBall) : ‖c1 v.val‖ ≤ 1 ∧ ‖c2 v.val‖ ≤ 1 := by
    have hv : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.mp v.property
    have hsq : ∑ i : Fin 4, (v.val i) ^ 2 ≤ 1 := by
      have h1' : ‖v.val‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v.val]
      simpa [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v.val i)),
        Real.norm_eq_abs, sq_abs] using h1'
    have hsum : (v.val 0) ^ 2 + (v.val 1) ^ 2 + (v.val 2) ^ 2 + (v.val 3) ^ 2 ≤ 1 := by
      simpa [Fin.sum_univ_four, add_assoc] using hsq
    constructor
    · rw [Complex.norm_def]
      apply Real.sqrt_le_one.mpr
      simp only [c1, Complex.normSq_apply, Complex.equivRealProdCLM_symm_apply_re,
        Complex.equivRealProdCLM_symm_apply_im]
      nlinarith [sq_nonneg (v.val 2), sq_nonneg (v.val 3)]
    · rw [Complex.norm_def]
      apply Real.sqrt_le_one.mpr
      simp only [c2, Complex.normSq_apply, Complex.equivRealProdCLM_symm_apply_re,
        Complex.equivRealProdCLM_symm_apply_im]
      nlinarith [sq_nonneg (v.val 0), sq_nonneg (v.val 1)]
  let b : FourBall → ClosedCollar Q CF.closedCut := fun v =>
    ⟨(⟨z1 v.val, mem_closedBall_zero_iff.mpr (by
        have h := norm_add_le x.val.1.val ((δ : ℂ) * c1 v.val)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at h
        nlinarith [(hnorm_pair v).1])⟩,
      ⟨z2 v.val, mem_closedBall_zero_iff.mpr (by
        have h := norm_add_le x.val.2.val ((δ : ℂ) * c2 v.val)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at h
        nlinarith [(hnorm_pair v).2])⟩),
     by
      change CF.closedCut ≤ ‖z1 v.val‖
      have h := norm_sub_norm_le x.val.1.val (z1 v.val)
      have hsub : x.val.1.val - z1 v.val = -((δ : ℂ) * c1 v.val) := by dsimp [z1]; ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at h
      have hcut := CF.closedCut_lt
      nlinarith [(hnorm_pair v).1]⟩
  have hb_cont : Continuous b := by
    have hcoord (i : Fin 4) : Continuous fun v : FourBall => v.val i :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_subtype_val
    have hc0 : Continuous fun v : FourBall => c1 v.val :=
      Complex.equivRealProdCLM.symm.continuous.comp ((hcoord 0).prodMk (hcoord 1))
    have hc1 : Continuous fun v : FourBall => c2 v.val :=
      Complex.equivRealProdCLM.symm.continuous.comp ((hcoord 2).prodMk (hcoord 3))
    exact (((continuous_const.add (continuous_const.mul hc0)).subtype_mk _).prodMk
      ((continuous_const.add (continuous_const.mul hc1)).subtype_mk _)).subtype_mk _
  have hb_inj : Injective b := by
    intro u v huv
    have h1eq : z1 u.val = z1 v.val := congrArg (fun p => p.val.1.val) huv
    have h2eq : z2 u.val = z2 v.val := congrArg (fun p => p.val.2.val) huv
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have hp1 : c1 u.val = c1 v.val := mul_left_cancel₀ hδc (add_left_cancel h1eq)
    have hp2 : c2 u.val = c2 v.val := mul_left_cancel₀ hδc (add_left_cancel h2eq)
    have hq1 := congrArg Complex.equivRealProdCLM hp1
    have hq2 := congrArg Complex.equivRealProdCLM hp2
    simp only [c1, c2, ContinuousLinearEquiv.apply_symm_apply] at hq1 hq2
    apply Subtype.ext; ext i; fin_cases i
    · exact congrArg Prod.fst hq1
    · exact congrArg Prod.snd hq1
    · exact congrArg Prod.fst hq2
    · exact congrArg Prod.snd hq2
  let z0 : FourBall := ⟨0, mem_closedBall_self zero_le_one⟩
  have hb0 : b z0 = CF.restrict x := by
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · change x.val.1.val + δ * Complex.equivRealProdCLM.symm (0, 0) = x.val.1.val; simp
    · change x.val.2.val + δ * Complex.equivRealProdCLM.symm (0, 0) = x.val.2.val; simp
  have hint := open_ball_image_in_interior (f := CF.map ∘ b)
    (CF.map.continuous.comp hb_cont) (CF.embedding.injective.comp hb_inj)
    (show ‖z0.val‖ < 1 by simp [z0])
  have hsub : range (CF.map ∘ b) ⊆ range CF.map := range_comp_subset_range _ _
  have hfz : (CF.map ∘ b) z0 = CF.map (CF.restrict x) := congrArg CF.map hb0
  exact hfz ▸ interior_mono hsub hint

/-- Closed-collar range containment automatically implies `LiftConditions`. -/
theorem liftConditions_of_closed_range_R45 {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {hQ : NoTerminalVertices Q} {F : RepairedFramedTower N Q} (CF : ClosedFrameLeafR45 F)
    (S : R41.SourceChoice Q hQ) (hc : range CF.map ⊆ range S.source.intoTower) :
    R41.LiftConditions CF S.source := by
  refine ⟨hc, fun x hx => ?_⟩
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp x.val.1.property) with hlt | heq
  · exact hx.2 (interior_mono hc (collar_interior_ball_in_range CF x hlt))
  · let a : CoreCassonTarget.OpenAttachingRegion Q :=
      (⟨x.val.1.val, mem_sphere_zero_iff_norm.mpr heq⟩, x.val.2)
    have hroot : CF.map (CF.restrict x) = rootMark Q 5 (fullParameter _ a) :=
      CF.root_eq (fullParameter _ a) (CF.restrict x) (Prod.ext rfl rfl)
    let b := inducedFullMark S.source S.defining_actual (fullParameter _ a)
    have hread : S.source.intoTower (S.source.defining.closedAttaching b) = CF.map (CF.restrict x) :=
      (inducedFullMark_reads S.source S.defining_actual (fullParameter _ a)).trans hroot.symm
    have hopen : ‖b.2.val‖ < normalRadius :=
      (inducedFullMark_open_iff S.source S.defining_actual (fullParameter _ a)).mpr
        (mem_ball_zero_iff.mp x.val.2.property)
    rw [S.source.stage_frontier, ← hread] at hx
    obtain ⟨w, hw, hew⟩ := hx
    have hbw : w = S.source.defining.closedAttaching b := S.source.embedding.injective hew
    rw [hbw] at hw
    have hD : S.source.defining = definingData S.source.tree S.source.defining.infinite :=
      S.defining_actual
    have hpos : finiteInKR4 (definingData S.source.tree S.source.defining.infinite) 5
        (rootMark S.source.tree 5 b) ∈
        (definingData S.source.tree S.source.defining.infinite).positiveFrontier := by
      have hm : finiteInKR4 S.source.defining 5 (rootMark S.source.tree 5 b) =
          S.source.defining.closedAttaching b :=
        congrArg S.source.defining.q (S.source.defining.finite_root 5 b)
      rw [← hD, hm]
      exact hw
    have hnorm := (finite_positive_iff_norm S.source.defining.infinite 5
      (rootMark S.source.tree 5 b)).mp hpos
    have hval : (rootMark S.source.tree 5 b).val = standardMark (rootKinks S.source.tree) b :=
      (definingData S.source.tree S.source.defining.infinite).finite_root 5 b
    rw [hval] at hnorm
    exact hopen.ne hnorm

/-- Canonical `MarkedLiftLeaf` produced from `CF` and `J` (no post-hoc lift leaf needed). -/
def markedLift_of_repaired_iteration_R45 {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {hQ : NoTerminalVertices Q} {F : RepairedFramedTower N Q}
    {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P) (CF : ClosedFrameLeafR45 F)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF) :
    MarkedLiftLeaf F.base (sourceOfRepairedIterationR45 U J) where
  frame := CF
  covers := liftConditions_of_closed_range_R45 CF (sourceOfRepairedIterationR45 U J) J.covers_collar

end Poincare4D.R10F.R45
