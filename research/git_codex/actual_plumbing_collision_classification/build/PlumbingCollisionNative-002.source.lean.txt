import PlumbingCollisionLocal
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPlumbingCollisionClassification
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

variable {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

/-- SAME H is locally injective at every original compact zero point. -/
theorem native_zero_injection_room (G : CompatiblePlumbingData d S P) (z : ℂ) (hz : z∈S) :
    ∃ U : Set Ambient,U∈𝓝 (z,0) ∧ InjOn G.H U := by
  have hp : (z,(0:ℂ))∈G.Omega ×ˢ ball (0:ℂ) G.rho := ⟨G.source_sub hz,mem_ball_self G.rho_pos⟩
  let D : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv (IPlane.prod IPlane) JFour G.H (z,0)
  have hD : Injective D := G.rank (z,0) hp
  have hdim : Module.finrank ℝ Ambient=Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [Ambient,Module.finrank_prod]
  let L : Ambient ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (D.toLinearMap.linearEquivOfInjective hD hdim).toContinuousLinearEquiv
  have hL : mfderiv (IPlane.prod IPlane) JFour G.H (z,0)=L.toContinuousLinearMap := by
    ext v
    rfl
  have hint : JFour.IsInteriorPoint (G.H (z,0)) := by
    rw [G.zero z (G.source_sub hz)]
    exact G.jets.free.source_interior z (G.jets.free.source_sub hz)
  obtain ⟨C,hpC,hEq,_⟩ := ActualEmbeddedNormalNeighborhood.native_local_inverse
    G.H _ (G.open_Omega.prod isOpen_ball) G.smooth (z,0) hp hint L hL
  exact ActualEmbeddedNormalNeighborhood.local_diffeomorph_injection_room G.H (z,0) ⟨C,hpC,hEq⟩

end Poincare4D.ActualPlumbingCollisionClassification
