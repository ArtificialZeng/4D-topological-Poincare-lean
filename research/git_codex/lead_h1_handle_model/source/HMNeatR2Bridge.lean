import HMNeatR21

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The additional producer that would extend this proof to every frozen R2 model. -/
def R2ModelInverseProvider (U : Opens P) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ)
    (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U)) (M : HandleModel X N S O),
    HM.HasSmoothModelInverse M

/-- R2 HA1 follows if the missing smooth inverses are constructed for all R2 models. -/
theorem handleNeatModelTarget_of_model_inverses (U : Opens P)
    (hi : R2ModelInverseProvider U) : handleNeatModelTarget U := by
  intro X N j S O M
  let hv := hi X N j S O M
  let M21 : HandleModelR21 X N S O := {
    toHandleModel := M
    inv := fun i => Classical.choose (hv i)
    inv_smooth := fun i => (Classical.choose_spec (hv i)).1
    left_inv := fun i => (Classical.choose_spec (hv i)).2 }
  exact handleNeatModelTargetR21_holds U X N j S O M21

end Poincare4D.H1.Handle
