import PlumbingPastingFamily
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingPasting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
/-- Exact equality of the new alias with the OLD FULL raw proposition.
This is a TYPE IDENTITY, not a proof that the full proposition holds. -/
theorem exact_old_target_type : actualGlobalPlumbingPastingTarget=
    ActualGlobalPlumbingCompatibility.actualGlobalPlumbingCompatibilityTarget := rfl

/-- Literal raw d/S/P consumer for the ACTUALLY proved supported-piece
checkpoint. No H, frame, interpolation rank or successful paste is an input.
The exact full old target remains separate and open. -/
theorem expanded_supported_family_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (hr : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z)) (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives, i.val.val.1∈interior S ∧ i.val.val.2∈interior S),
    ∃ W : SupportedFamily d S P,
      (∀ (i : P.representatives) (u : ℂ), i.val.val.1+u∈W.J.free.Omega →
        Injective (mfderiv (IPlane.prod IPlane) JFour (W.left i).H (u,0))) ∧
      (∀ (i : P.representatives) (u : ℂ), i.val.val.2+u∈W.J.free.Omega →
        Injective (mfderiv (IPlane.prod IPlane) JFour (W.right i).H (u,0))) := by
  intro X _ _ _ _ d hd S hS _ hr hi P hcenters
  obtain ⟨W⟩ := actual_supported_family d hd S hS hr hi P hcenters
  exact ⟨W,fun i u hu=>supported_piece_native_rank W.J.free _ _ _ (W.left i) u hu,
    fun i u hu=>supported_piece_native_rank W.J.free _ _ _ (W.right i) u hu⟩

end Poincare4D.ActualGlobalPlumbingPasting
