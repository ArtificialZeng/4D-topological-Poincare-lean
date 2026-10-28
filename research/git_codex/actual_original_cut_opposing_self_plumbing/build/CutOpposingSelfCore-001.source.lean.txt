import CutOpposingSelfTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalCutOpposingSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalInteriorSelfPlumbing ActualOriginalOpposingCleanRadius

/-- The actual cut-circle condition gives BOTH true interior witnesses,
without assuming the old expanded boundary clean or rescaling the source map. -/
theorem cut_pair_interior {X : Type} (g : ℂ → X) (r : ℝ) (hr : 0<r)
    (K : Set ℂ) (hSub : closedBall (0:ℂ) r⊆K) (hClean : CutBoundaryClean g r K)
    (x y : ℂ) (hx : x∈closedBall (0:ℂ) r) (hy : y∈closedBall (0:ℂ) r)
    (hxy : x≠y) (heq : g x=g y) :
    x∈interior (closedBall (0:ℂ) r) ∧ y∈interior (closedBall (0:ℂ) r) := by
  have hxN : ‖x‖<r := by
    by_contra hn
    have he : ‖x‖=r := le_antisymm (mem_closedBall_zero_iff.mp hx) (not_lt.mp hn)
    exact hxy (hClean x (mem_sphere_zero_iff_norm.mpr he) y (hSub hy) heq)
  have hyN : ‖y‖<r := by
    by_contra hn
    have he : ‖y‖=r := le_antisymm (mem_closedBall_zero_iff.mp hy) (not_lt.mp hn)
    exact hxy (hClean y (mem_sphere_zero_iff_norm.mpr he) x (hSub hx) heq.symm).symm
  rw [interior_closedBall _ (ne_of_gt hr)]
  exact ⟨mem_ball_zero_iff.mpr hxN,mem_ball_zero_iff.mpr hyN⟩

/-- SAME actual g: restrict old native/triple-free facts to its genuine cut
disk, then supply actual interiority for EVERY self-pair and use genuine
whole-source self-plumbing, without an extra successful model assumption. -/
theorem cutFullSelfPlumbingTarget_holds : cutFullSelfPlumbingTarget := by
  intro X _ _ _ _ g hg r hr K hSub hInt hT hNo hClean
  let C := closedBall (0:ℂ) r
  have hTC : NativeSelfTransverse g C :=
    fun x hx y hy hne heq => hT x (hSub hx) y (hSub hy) hne heq
  have hNC : selfTriples g C=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hOld : p∈selfTriples g K :=
      ⟨hSub hp.1,hSub hp.2.1,hSub hp.2.2.1,hp.2.2.2⟩
    rw [hNo] at hOld
    exact hOld
  have hP := interiorSelfPlumbingTarget_holds X g hg C (isCompact_closedBall _ _)
    (fun z hz => hInt z (hSub hz)) hTC hNC
  intro x hx y hy hxy heq
  obtain ⟨hxI,hyI⟩ := cut_pair_interior g r hr K hSub hClean x y hx hy hxy heq
  exact hP x hxI y hyI hxy heq

end Poincare4D.ActualOriginalCutOpposingSelfPlumbing
#print axioms Poincare4D.ActualOriginalCutOpposingSelfPlumbing.cutFullSelfPlumbingTarget_holds
