import ImmersedPairsTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualImmersedCrossPairFiniteness
open Set Function Metric Filter Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour)

theorem compactImmersedCrossPairsTarget_holds : compactImmersedCrossPairsTarget := by
  intro X _ _ _ _ g hg K hK hRank hInt
  obtain ⟨ε,hε,hSep⟩ :=
    ActualImmersionSelfPairs.uniformSeparationTarget_holds X g hg K hK hRank hInt
  have hFib (x : X) : {z : ℂ | z∈K ∧ g z=x}.Finite := by
    apply TransverseSphereIntersections.finite_compact_of_local_unique
    · exact hK.inter_right (isClosed_eq hg.continuous continuous_const)
    · intro z hz
      refine ⟨ball z ε,Metric.ball_mem_nhds z hε,?_⟩
      intro w hw hwK
      exact hSep w hwK.1 z hz.1 (mem_ball.mp hw) (hwK.2.trans hz.2.symm)
  refine ⟨hFib,?_⟩
  intro Y f A hHits
  let B : Y → Set (Y × ℂ) := fun y => {y} ×ˢ {z : ℂ | z∈K ∧ g z=f y}
  have hUnion : (⋃ y∈{y : Y | y∈A ∧ f y∈g '' K}, B y).Finite :=
    hHits.biUnion (fun y _ => (finite_singleton y).prod (hFib (f y)))
  apply hUnion.subset
  intro p hp
  have hy : p.1∈{y : Y | y∈A ∧ f y∈g '' K} :=
    ⟨hp.1,⟨p.2,hp.2.1,hp.2.2.symm⟩⟩
  exact mem_iUnion_of_mem p.1 (mem_iUnion_of_mem hy ⟨rfl,hp.2.1,hp.2.2.symm⟩)
end Poincare4D.ActualImmersedCrossPairFiniteness
#print axioms Poincare4D.ActualImmersedCrossPairFiniteness.compactImmersedCrossPairsTarget_holds
