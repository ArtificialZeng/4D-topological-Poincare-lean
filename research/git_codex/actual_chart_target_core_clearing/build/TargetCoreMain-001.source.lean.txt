import TargetCoreRaw
import SmoothPieceLocalization

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualChartTargetCoreClearing
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric unitInterval
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualSupportedTranslation ActualSupportedCutoffIsotopy
open ActualFiniteChartRelativeAvoidance
open ActualTerminalCompactChartCover (nativeBand)

/-- The original inverse chart marking and a strict displacement margin rule
out ALL incoming shell points, not merely points selected before the move. -/
theorem targetCoreClearingTarget_holds : targetCoreClearingTarget := by
  intro n sign k r s hr hrs hs ι _ c D f i z a b R ε P
    hD hf hfs ha hab hbR hε hball hP hneq
  have hbsource : closedBall z b ⊆ sourceSet i :=
    (closedBall_subset_closedBall hbR.le).trans hball
  have hasource : closedBall z a ⊆ sourceSet i :=
    (closedBall_subset_closedBall hab.le).trans hbsource
  obtain ⟨D',g,hD',hgsource,hDc,hgeq,hgC,hgK,hgexact,hgmark,hgimage⟩ :=
    ActualSmoothPieceLocalizationProof.smoothPieceLocalizationTarget_holds
      ℝ ι n sign c D f i (closedBall z b) hD hf hfs (isCompact_closedBall z b) hbsource
  obtain ⟨m,J,B,θ,hBsource,hJ,hBC,hθ,hθform,hBK,hparam,hBmark,hBimage⟩ :=
    ActualAnnulusOneChartLocalizationProof.block_local sign k r s hr hrs hs
      i (closedBall z a) (isCompact_closedBall z a) hasource
  have hgS : ∀ j, g j '' D' j ⊆ sourceSet i := fun j => (hgK j).trans hbsource
  have hBS : ∀ j, B j '' J j ⊆ sourceSet i := fun j => (hBK j).trans hasource
  have hloc : (⋃ j, g j '' D' j) ∩ (⋃ l, B l '' J l) ⊆ ball z b := by
    intro x hx
    obtain ⟨l,hl⟩ := mem_iUnion.mp hx.2
    exact mem_ball.mpr ((mem_closedBall.mp (hBK l hl)).trans_lt hab)
  obtain ⟨ρ,v,h,hmem,hmem',H,hρ,hv,hiso,hmark,hmark',hcont,hcont',hzero,
    htail,hcomp,hfix,hclosure,hbd,himage,hprotect,hsmooth,havoid⟩ :=
    finiteChartRegularAvoidanceTarget_holds n sign i ι (Fin m) g D' B J z b R
      (min ε (b-a)) P hP hneq (ha.trans hab) hbR (lt_min hε (sub_pos.mpr hab))
      hball hDc hJ
      (fun j => ((hgC j).differentiable (by simp)).differentiableOn)
      (fun j => ((hBC j).differentiable (by simp)).differentiableOn) hgS hBS hloc
  have hsize (t : ℝ) : ‖Real.smoothTransition t • v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)
  have hsmall (t : ℝ) (x : Ambient) :
      dist (h t x) x < min ε (b-a) ∧ dist ((h t).symm x) x < min ε (b-a) := by
    exact ⟨((hiso.1 t).2.2.2.2.2.1 x |>.trans (hsize t)).trans_lt hv,
      ((hiso.1 t).2.2.2.2.2.2 x |>.trans (hsize t)).trans_lt hv⟩
  refine ⟨ρ,v,h,hmem,hmem',H,hρ,hv,hiso,hmark,hmark',hcont,hcont',hzero,
    htail,hcomp,hfix,hclosure,hbd,hprotect,hsmooth,hsmall,?_⟩
  apply Set.disjoint_left.mpr
  intro y hyA hyB
  obtain ⟨x,hxA,hxy⟩ := hyA
  obtain ⟨q,hqa,hqy⟩ := hyB.2
  let p : sourceSet i := ⟨(h 1).symm (q : Ambient), hmem' 1 q⟩
  have hpx : chartMap sign i p = x := by
    change chartMap sign i ⟨(h 1).symm (q : Ambient), hmem' 1 q⟩ = x
    rw [← hmark' 1 q, hqy, ← hxy]
    exact (H 1).symm_apply_apply x
  have hpball : (p : Ambient) ∈ closedBall z b := by
    apply mem_closedBall.mpr
    have hd := (hsmall 1 (q : Ambient)).2.trans_le (min_le_right ε (b-a))
    have hqa' : dist (q : Ambient) z ≤ a := mem_closedBall.mp hqa
    have ht := dist_triangle ((h 1).symm (q : Ambient)) (q : Ambient) z
    change dist ((h 1).symm (q : Ambient)) z ≤ b
    linarith
  have hxlocal : x ∈ ⋃ j, chartMap sign i '' (Subtype.val ⁻¹' (g j '' D' j)) := by
    rw [hgimage]
    exact ⟨hxA, p, hpball, hpx⟩
  have hylocal : y ∈ ⋃ l, chartMap sign i '' (Subtype.val ⁻¹' (B l '' J l)) := by
    rw [hBimage]
    exact hyB
  obtain ⟨j,hxj⟩ := mem_iUnion.mp hxlocal
  obtain ⟨l,hyl⟩ := mem_iUnion.mp hylocal
  exact (Set.disjoint_left.mp (havoid j l)) ⟨x,hxj,hxy⟩ hyl

theorem exact_consumer : targetCoreClearingTarget := exactRaw targetCoreClearingTarget_holds

end Poincare4D.ActualChartTargetCoreClearing
