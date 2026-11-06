import OriginalNativeWorkingMain
import NativeInteriorLiftCore
import NativeAuxiliaryDiskMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar SameRichCollarGenericDisk

/-- Exact expanded frozen target, without a target abbreviation. -/
theorem nativeInteriorWorkingRegionTarget_expanded :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X],
    letI := nativeInteriorAtlas X
    letI := nativeInteriorIsManifold X
    Nonempty (DifferentialGeometry.SmoothRiemannianMetric IFour (nativeInteriorOpen X)) ∧
    CompactlyCoherentSpace (nativeInteriorOpen X) ∧
    IsLocalDiffeomorph IFour JFour ∞ (Subtype.val : nativeInteriorOpen X → X) :=
  nativeInteriorWorkingRegionTarget_holds

#print axioms nativeInteriorWorkingRegionTarget_expanded

/-- Exact expanded frozen target, without a target abbreviation. -/
theorem nativeInteriorLiftTarget_expanded :
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (E H Z : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace Z] [ChartedSpace H Z]
    (I : ModelWithCorners ℝ E H) (f : Z → X) (_hf : ContMDiff I JFour ∞ f)
    (hinterior : ∀ z, JFour.IsInteriorPoint (f z)),
    letI := nativeInteriorAtlas X
    let fI := nativeInteriorLift f hinterior
    ContMDiff I IFour ∞ fI ∧
    (∀ z, Injective (mfderiv I IFour fI z) ↔ Injective (mfderiv I JFour f z)) ∧
    (∀ z, IsDiffImmersionAt I IFour fI z ↔ IsDiffImmersionAt I JFour f z) ∧
    (IsProperMap f → IsProperMap fI) :=
  nativeInteriorLiftTarget_holds

#print axioms nativeInteriorLiftTarget_expanded

/-- Exact expanded frozen target, without a target abbreviation. -/
theorem nativeAuxiliaryDiskLiftTarget_expanded :
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (δ : ℂ → X) (_hδ : Continuous δ) (E : Set ℂ) (_hE : E.Finite)
    (_hEsub : E ⊆ closedBall (0 : ℂ) 1)
    (_hs : ContMDiffOn IPlane JFour ∞ δ Eᶜ)
    (_hint : ∀ z ∈ closedBall (0 : ℂ) 1, JFour.IsInteriorPoint (δ z)),
    letI := nativeInteriorAtlas X
    ∃ δI : C(ℂ, nativeInteriorOpen X),
      ContMDiffOn IPlane IFour ∞ δI Eᶜ ∧
      EqOn (Subtype.val ∘ δI) δ (closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (Subtype.val ∘ δI) =ᶠ[𝓝 z] δ) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, z ∉ E →
        (Injective (mfderiv IPlane IFour δI z) ↔
          Injective (mfderiv IPlane JFour δ z))) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
        δI w = δI z ↔ δ w = δ z) :=
  nativeAuxiliaryDiskLiftTarget_holds

#print axioms nativeAuxiliaryDiskLiftTarget_expanded

/-- Exact expanded frozen target, without a target abbreviation. -/
theorem nativeFiniteWorkingRegionTarget_expanded :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X],
    letI := nativeInteriorAtlas X
    letI := nativeInteriorIsManifold X
    ∀ (K : Set (nativeInteriorOpen X)), IsCompact K →
    ∃ V : Opens (nativeInteriorOpen X),
      K ⊆ V ∧ SecondCountableTopology V ∧
      Nonempty (DifferentialGeometry.SmoothRiemannianMetric IFour V) ∧
      CompactlyCoherentSpace V ∧
      IsLocalDiffeomorph IFour JFour ∞ (fun v : V => v.val.val) :=
  nativeFiniteWorkingRegionTarget_holds

#print axioms nativeFiniteWorkingRegionTarget_expanded

/-- Exact expanded frozen target, without a target abbreviation. -/
theorem nativeCompactDiskWorkingTarget_expanded :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (N : Type) [TopologicalSpace N] [CompactSpace N]
    (f : C(N, X)) (_hf : ∀ u, JFour.IsInteriorPoint (f u))
    (δ : ℂ → X) (_hδ : Continuous δ) (E : Set ℂ) (_hE : E.Finite)
    (_hEsub : E ⊆ closedBall (0 : ℂ) 1)
    (_hs : ContMDiffOn IPlane JFour ∞ δ Eᶜ)
    (_hint : ∀ z ∈ closedBall (0 : ℂ) 1, JFour.IsInteriorPoint (δ z)),
    letI := nativeInteriorAtlas X
    letI := nativeInteriorIsManifold X
    ∃ V : Opens (nativeInteriorOpen X),
      SecondCountableTopology V ∧
      Nonempty (DifferentialGeometry.SmoothRiemannianMetric IFour V) ∧
      CompactlyCoherentSpace V ∧
      IsLocalDiffeomorph IFour JFour ∞ (fun v : V => v.val.val) ∧
      ∃ (δV : C(ℂ, V)) (fV : C(N, V)),
        ContMDiffOn IPlane IFour ∞ δV Eᶜ ∧
        (∀ u, (fV u).val.val = f u) ∧
        EqOn (fun z => (δV z).val.val) δ (closedBall (0 : ℂ) 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          (fun w => (δV w).val.val) =ᶠ[𝓝 z] δ) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, z ∉ E →
          (Injective (mfderiv IPlane IFour δV z) ↔
            Injective (mfderiv IPlane JFour δ z))) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
          δV w = δV z ↔ δ w = δ z) :=
  nativeCompactDiskWorkingTarget_holds

#print axioms nativeCompactDiskWorkingTarget_expanded

/-- Exact expanded frozen target, without a target abbreviation. -/
theorem originalNativeDiskWorkingTarget_expanded :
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
          δV w = δV z ↔ δ w = δ z) :=
  originalNativeDiskWorkingTarget_holds

#print axioms originalNativeDiskWorkingTarget_expanded

/-- Exact expanded frozen target, without a target abbreviation. -/
theorem sourceSaturationTarget_expanded :
  ∀ R : ℝ, 1 < R → ∃ σ : ℂ → ℂ,
    ContDiff ℝ ∞ σ ∧ Continuous σ ∧
    (∀ z : ℂ, ‖σ z‖ < R) ∧
    ∃ ε : ℝ, 0 < ε ∧ EqOn σ id (ball (0 : ℂ) (1 + ε)) ∧
      (∀ z : ℂ, 1 < ‖z‖ → 1 < ‖σ z‖) :=
  sourceSaturationTarget_holds

#print axioms sourceSaturationTarget_expanded

end Poincare4D.NativeInteriorWorkingRegion
