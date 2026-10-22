import MixedMasterStabilityTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedMasterStability
open ManifoldRelativeImmersion ActualFixedSheetTransverseStep DifferentialGeometry.Topology

/-- Apply genuine compact native coincidence stability to the actual left joint
map f(v,q.1) and the parameter-independent original right map g(q.2). -/
theorem mixedMasterStabilityTarget_holds : mixedMasterStabilityTarget := by
  intro P _ _ _ X _ _ _ _ f g C hC hg hf hreg
  have hK:IsCompact (C ×ˢ (univ:Set (CellBoundary 3))) := hC.prod isCompact_univ
  have hleft:∀q∈C ×ˢ (univ:Set (CellBoundary 3)),
      ContMDiffAt (𝓘(ℝ,P).prod MixedModel) JFour 1
        (uncurry (fun (v:P) (q:MixedSpace)=>f v q.1)) ((0:P),q) := by
    intro q hq
    have hm:ContMDiffAt (𝓘(ℝ,P).prod MixedModel) (𝓘(ℝ,P).prod IPlane) 1
        (fun z:P × MixedSpace=>(z.1,z.2.1)) (0,q) :=
      contMDiffAt_fst.prodMk contMDiffAt_snd.fst
    exact (hf q.1 hq.1).comp (0,q) hm
  have hright:∀q∈C ×ˢ (univ:Set (CellBoundary 3)),
      ContMDiffAt (𝓘(ℝ,P).prod MixedModel) JFour 1
        (uncurry (fun (_v:P) (q:MixedSpace)=>g q.2)) ((0:P),q) := by
    intro q _
    exact (hg.of_le (by norm_num : (1:ℕ∞)≤∞)).contMDiffAt.comp (0,q)
      contMDiffAt_snd.snd
  exact eventually_surjective_mfderiv_sub_at_coincidences_on_isCompact
    (by simp [MixedVector,Module.finrank_prod]) hK hleft hright hreg

/-- A real positive radius, produced from the eventual statement. -/
theorem mixed_stability_ball
    (P:Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (X:Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f:P→ℂ→X) (g:CellBoundary 3→X) (C:Set ℂ)
    (hC:IsCompact C) (hg:ContMDiff SphereModel JFour ∞ g)
    (hf:∀z∈C,ContMDiffAt (𝓘(ℝ,P).prod IPlane) JFour 1 (uncurry f) ((0:P),z))
    (hreg:NativeMixedSurjectiveOn (f 0) g (C ×ˢ univ)) :
    ∃η:ℝ,0<η ∧ ∀v:P,‖v‖<η → NativeMixedSurjectiveOn (f v) g (C ×ˢ univ) := by
  obtain ⟨η,hη,hall⟩:=Metric.eventually_nhds_iff.mp
    (mixedMasterStabilityTarget_holds P X f g C hC hg hf hreg)
  exact ⟨η,hη,fun v hv=>hall (by simpa only [dist_zero_right] using hv)⟩

/-- The open gate contains zero and controls every parameter in it; it is not
an assumed successful later parameter or an arbitrary prescribed neighborhood. -/
theorem mixedMasterOpenGateTarget_holds : mixedMasterOpenGateTarget := by
  intro P _ _ _ X _ _ _ _ f g C hC hg hf hreg
  obtain ⟨η,hη,hall⟩:=mixed_stability_ball P X f g C hC hg hf hreg
  refine ⟨ball 0 η,isOpen_ball,by simpa only [mem_ball,dist_self] using hη,?_⟩
  intro v hv
  exact hall v (by simpa only [mem_ball,dist_zero_right] using hv)
end Poincare4D.ActualMixedMasterStability
#print axioms Poincare4D.ActualMixedMasterStability.mixedMasterStabilityTarget_holds
#print axioms Poincare4D.ActualMixedMasterStability.mixedMasterOpenGateTarget_holds
