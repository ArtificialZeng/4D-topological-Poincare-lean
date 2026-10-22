import PlumbingCollisionMain
import PlumbingCollisionRawTarget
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

theorem exact_collision_target : actualPlumbingCollisionTarget := actualPlumbingCollisionTarget_holds

theorem rawPlumbingCollisionTarget_holds : rawPlumbingCollisionTarget := by
  intro X _ _ _ _ d hd S hS _ hr hi P hcenters
  obtain ⟨G⟩ := ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds X d hd S hS hr hi P hcenters
  exact ⟨G,actualPlumbingCollisionTarget_holds X d S hS P G⟩

theorem expanded_original_raw_collision_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (hr : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z)) (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives, i.val.val.1∈interior S ∧ i.val.val.2∈interior S),
    ∃ G : CompatiblePlumbingData d S P,
      ∃ O : Set ℂ, IsOpen O ∧ S⊆O ∧ O⊆G.Omega ∧
      ∃ r : ℝ,0<r ∧ r<G.rho ∧
        ∀ p∈O ×ˢ ball (0:ℂ) r,∀ q∈O ×ˢ ball (0:ℂ) r,
          (G.H p=G.H q ↔ p=q ∨ originalPlumbingStep G p q ∨ originalPlumbingStep G q p) := rawPlumbingCollisionTarget_holds

end Poincare4D.ActualPlumbingCollisionClassification
