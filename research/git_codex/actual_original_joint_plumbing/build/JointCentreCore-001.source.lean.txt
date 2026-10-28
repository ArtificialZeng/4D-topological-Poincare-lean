import JointPlumbingTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalFiniteSelfPlumbing ActualOriginalCutOpposingSelfPlumbing

/-- Supply cross-kind distinctness from whole-source axis laws and ENTIRE cap
avoidance. Within self kinds physical-image indices remove source-order duplicates. -/
theorem jointCentersInjectiveTarget_holds : jointCentersInjectiveTarget := by
  intro X _ _ _ _ cap g S C Q Ac Ag
  have hMC (p : MixedPairs cap g S C) (q : SelfCenters cap S) :
      cap p.val.1≠q.val := by
    intro heq
    apply self_image_not_mem_mixed_neighborhood (Q.localData p) q.val q.property
    rw [←heq]
    exact (Q.localData p).center_mem
  have hMG (p : MixedPairs cap g S C) (q : SelfCenters g C) :
      cap p.val.1≠q.val := by
    intro heq
    apply right_self_image_not_mem_mixed (Q.localData p) q.val q.property
    rw [←heq]
    exact (Q.localData p).center_mem
  have hCG (qc : SelfCenters cap S) (qg : SelfCenters g C) : qc.val≠qg.val := by
    intro heq
    have hm : qc.val∈cap '' S := ⟨Ac.leftPoint qc,Ac.left_mem qc,Ac.left_value qc⟩
    rw [heq] at hm
    exact Set.disjoint_left.mp (Ag.avoids_obstacle qg) (Ag.localData qg).localData.center_mem hm
  intro i j heq
  rcases i with p|qc|qg <;> rcases j with p'|qc'|qg'
  · exact congrArg (fun p : MixedPairs cap g S C => (Sum.inl p : JointIndex cap g S C))
      (Q.physical_image_injective heq)
  · exact False.elim (hMC p qc' heq)
  · exact False.elim (hMG p qg' heq)
  · exact False.elim (hMC p' qc heq.symm)
  · exact congrArg (fun q : SelfCenters cap S => (Sum.inr (Sum.inl q) : JointIndex cap g S C))
      (Subtype.ext heq)
  · exact False.elim (hCG qc qg' heq)
  · exact False.elim (hMG p' qg heq.symm)
  · exact False.elim (hCG qc' qg heq.symm)
  · exact congrArg (fun q : SelfCenters g C => (Sum.inr (Sum.inr q) : JointIndex cap g S C))
      (Subtype.ext heq)

end Poincare4D.ActualOriginalJointPlumbing
#print axioms Poincare4D.ActualOriginalJointPlumbing.jointCentersInjectiveTarget_holds
