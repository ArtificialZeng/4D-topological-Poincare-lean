import PrescribedGlobalCollisionTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedGlobalCollisions
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPrescribedThickeningNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}


open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing

open ActualPrescribedGlobalCollisionNextSpec ActualEmbeddedNormalNeighborhood
set_option linter.style.haveILetI false

/-- SAME H is locally injective at every original compact zero point. -/
theorem native_zero_injection_room (Tn : PrescribedThickening d S O u) (hi : ∀ z∈S,JFour.IsInteriorPoint (d z)) (z : ℂ) (hz : z∈S) :
    ∃ U : Set Ambient,U∈𝓝 (z,0) ∧ InjOn Tn.H U := by
  have hp : (z,(0:ℂ))∈Tn.omega ×ˢ ball (0:ℂ) Tn.radius := ⟨Tn.contains hz,mem_ball_self Tn.radius_pos⟩
  let D : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv (IPlane.prod IPlane) JFour Tn.H (z,0)
  have hD : Injective D := Tn.rank (z,0) hp
  have hdim : Module.finrank ℝ Ambient=Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [Ambient,Module.finrank_prod]
  let L : Ambient ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (D.toLinearMap.linearEquivOfInjective hD hdim).toContinuousLinearEquiv
  have hL : mfderiv (IPlane.prod IPlane) JFour Tn.H (z,0)=L.toContinuousLinearMap := by
    ext v
    rfl
  have hint : JFour.IsInteriorPoint (Tn.H (z,0)) := by
    rw [Tn.zero z (Tn.contains hz)]
    exact hi z hz
  obtain ⟨C,hpC,hEq,_⟩ := ActualEmbeddedNormalNeighborhood.native_local_inverse
    Tn.H _ (Tn.omega_open.prod isOpen_ball) Tn.smooth (z,0) hp hint L hL
  exact ActualEmbeddedNormalNeighborhood.local_diffeomorph_injection_room Tn.H (z,0) ⟨C,hpC,hEq⟩

end Poincare4D.ActualPrescribedGlobalCollisions
