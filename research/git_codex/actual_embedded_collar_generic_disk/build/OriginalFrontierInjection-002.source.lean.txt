import EmbeddedGenericDiskTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualEmbeddedCollarGenericDisk
open WholeWhitneyCollar CollarFillingInsertion ManifoldRelativeImmersion
open ActualWhitneyCircle SmoothDisjointSphereArcs
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Transport the EXISTING circle injection through the EXISTING explicit
source comparison. No circle quotient or injection case split is rebuilt. -/
theorem original_frontier_injOn (A : TubeArcData O T Q S a b)
    (C : WholeCollar O T Q S a b A) : InjOn C.map (frontier lens) := by
  obtain ⟨E,hE⟩ := sourceComparisonTarget_holds
  have hmatch : ∀ z∈frontier lens, ∃ l : Lens, l.val=z ∧
      ∃ w : Circle, E l=⟨w.val,sphere_subset_closedBall w.property⟩ ∧
        C.map z=circleMap A.arcs.pair w := by
    intro z hz
    obtain ⟨t,ht|ht⟩ := frontier_lens_edges hz
    · obtain ⟨w,hw,hwt,hws⟩ := hE.1 t
      refine ⟨lensDiam t,ht.symm,w,hw,?_⟩
      rw [ht]
      change C.map (WholeWhitneyCollar.diam t)=circleMap A.arcs.pair w
      rw [C.left t t.property]
      change A.arcs.leftExtension t=(if 0≤w.val.im then
        A.arcs.pair.left (circleTime w) else A.arcs.pair.right (circleTime w))
      rw [ite_eq_left hws,hwt,A.arcs.left_agrees]
    · obtain ⟨w,hw,hwt,hws⟩ := hE.2 t
      refine ⟨lensUpper t,ht.symm,w,hw,?_⟩
      rw [ht]
      change C.map (upper t)=circleMap A.arcs.pair w
      rw [C.right t t.property,circleMap_lower A.arcs.pair w hws,hwt,A.arcs.right_agrees]
  intro x hx y hy hxy
  obtain ⟨l,hl,z,hz,hCz⟩ := hmatch x hx
  obtain ⟨m,hm,w,hw,hCw⟩ := hmatch y hy
  have hzw := circleMap_injective A.arcs.pair (hCz.symm.trans (hxy.trans hCw))
  have hlm : l=m := E.injective (hz.trans ((congrArg
    (fun v : Circle=>(⟨v.val,sphere_subset_closedBall v.property⟩ : ClosedDisk)) hzw).trans hw.symm))
  exact hl.symm.trans ((congrArg Subtype.val hlm).trans hm)

end Poincare4D.ActualEmbeddedCollarGenericDisk
