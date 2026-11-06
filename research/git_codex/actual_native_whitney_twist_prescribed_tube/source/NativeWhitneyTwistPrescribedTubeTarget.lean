import NativeWhitneyTwistCoordinateTubeTarget
import NativeWhitneyTwistNormalFrameTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistPrescribedTube
open ManifoldRelativeImmersion (IPlane JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyTwistCoordinateTube (CorrectedWhitneyCoordinateTube)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualNormalQuotientBundle (NormalTotal)

variable {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {E : ι ≃ expandedSphereHits S g R} {i j : ι}
    {D : ProtectedOriginalSignedBoundaryData S g R E i j}
    {C : CorrectedOriginalWhitneyData D}

/-- The physical native tube evaluated at the actual prescribed-frame coordinates. -/
def prescribedTubeParameter
    (F : WhitneyContinuousNormalFrame C.coordinates C.extension)
    (p : complexLens × ℂ) : ℂ × ℂ := (p.1,F.complexChange p.1 p.2)

def prescribedTubeMap (T : CorrectedWhitneyCoordinateTube C)
    (F : WhitneyContinuousNormalFrame C.coordinates C.extension)
    (p : complexLens × ℂ) : X := T.map (prescribedTubeParameter F p)

/-- The relative product room uses the closed source lens with its original
topology. The derivative is that of each actual complex fiber curve. -/
structure CorrectedWhitneyPrescribedTube (T : CorrectedWhitneyCoordinateTube C)
    (F : WhitneyContinuousNormalFrame C.coordinates C.extension) where
  radius : ℝ
  radius_pos : 0 < radius
  reparam : (complexLens × ℂ) ≃ₜ (complexLens × ℂ)
  reparam_exact : ∀ p, reparam p = (p.1,F.complexChange p.1 p.2)
  inside_native : ∀ p ∈ univ ×ˢ ball (0 : ℂ) radius,
    prescribedTubeParameter F p ∈ T.room ×ˢ ball 0 T.radius
  continuous_on : ContinuousOn (prescribedTubeMap T F) (univ ×ˢ ball 0 radius)
  local_embedding : ∀ p ∈ univ ×ˢ ball (0 : ℂ) radius,
    ∃ U : Set (complexLens × ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ univ ×ˢ ball 0 radius ∧
      IsEmbedding (fun q : U => prescribedTubeMap T F q.val)
  core_exact : ∀ z : complexLens,
    prescribedTubeMap T F (z,0) = lowerTwistActualDisk D.β C.Ψ C.δ C.m z
  vertical_exact : ∀ (z : complexLens) (w : ℂ),
    Submodule.Quotient.mk (mfderiv IPlane JFour (fun a => prescribedTubeMap T F (z,a)) 0 w) =
      F.fiber z w
  frontier_first : ∀ p : Frontier,
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    (⟨frontierBase p, Submodule.Quotient.mk
      (mfderiv IPlane JFour (fun a => prescribedTubeMap T F (frontierBase p,a)) 0 (1 : ℂ))⟩ :
        NormalTotal d complexLens) =
      ⟨frontierBase p, Submodule.Quotient.mk
        (tangentSpaceCast JFour (D.β (frontierBase p)) (d (frontierBase p)) (D.lift p))⟩

def nativeWhitneyTwistPrescribedTubeTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D)
    (T : CorrectedWhitneyCoordinateTube C)
    (F : WhitneyContinuousNormalFrame C.coordinates C.extension),
    Nonempty (CorrectedWhitneyPrescribedTube T F)

end Poincare4D.ActualNativeWhitneyTwistPrescribedTube
#print axioms Poincare4D.ActualNativeWhitneyTwistPrescribedTube.nativeWhitneyTwistPrescribedTubeTarget
