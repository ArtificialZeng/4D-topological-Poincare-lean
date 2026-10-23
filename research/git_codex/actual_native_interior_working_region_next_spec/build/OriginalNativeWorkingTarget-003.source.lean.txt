import NativeCompactDiskWorkingTarget
import OriginalInteriorMaps

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar SameRichCollarGenericDisk

/-- Literal original beta / actual round source / SAME whole normal sphere.
Their native interiority is derived, not supplied. Original ambient X has no
second-countability or full-space-model assumption. -/
def originalNativeDiskWorkingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O Q : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (C : WholeCollar O T Q S a b A)
    (F : C(Lens,X)) (N : Set WholeWhitneyCollar.Plane)
    (B : ProtectedGenericDisk C F N)
    (h : (closedBall (0 : ℂ) 1) ≃ₜ Lens)
    (_hh : ∀ z, (h z).val = ActualRoundLensSource.roundLensFormula z.val)
    (α : ℂ → WholeWhitneyCollar.Plane) (_hcα : Continuous α)
    (_hα : EqOn α ActualRoundLensSource.roundLensFormula (closedBall (0 : ℂ) 1))
    (E : Set ℂ) (_hE : E.Finite) (_hEsub : E ⊆ closedBall (0 : ℂ) 1)
    (_hs : ContMDiffOn IPlane JFour ∞
      (ActualRoundMixedTransport.roundDiskMap B.beta α) Eᶜ),
    let δ := ActualRoundMixedTransport.roundDiskMap B.beta α
    letI := nativeInteriorAtlas X
    letI := nativeInteriorIsManifold X
    ∃ V : Opens (nativeInteriorOpen X),
      SecondCountableTopology V ∧
      Nonempty (DifferentialGeometry.SmoothRiemannianMetric IFour V) ∧
      CompactlyCoherentSpace V ∧
      IsLocalDiffeomorph IFour JFour ∞ (fun v : V => v.val.val) ∧
      ∃ (δV : C(ℂ,V)) (fV : C(CellBoundary 3,V)),
        ContMDiffOn IPlane IFour ∞ δV Eᶜ ∧
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) IFour ∞ fV ∧
        (∀ u, (fV u).val.val = NormalTubeParallelTransversality.normalSlice O T a u) ∧
        EqOn (fun z => (δV z).val.val) δ (closedBall (0 : ℂ) 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          (fun w => (δV w).val.val) =ᶠ[𝓝 z] δ) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, z ∉ E →
          (Injective (mfderiv IPlane IFour δV z) ↔
            Injective (mfderiv IPlane JFour δ z))) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
          δV w = δV z ↔ δ w = δ z)

end Poincare4D.NativeInteriorWorkingRegion
