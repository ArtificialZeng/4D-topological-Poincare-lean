import OriginalAnnularOverlapForget
import NormalTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalAnnularNormalTransition
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ManifoldRelativeCompletion
open ActualImmersionSelfPairs ActualImmersionNormalFrame ActualNormalTransition ActualImmersedNormalThickening
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Only OUTPUT is swapped on a right branch. Original source labels stay fixed. -/
def outputNormalization (right : Bool) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  if right then ContinuousLinearEquiv.prodComm ℝ ℂ ℂ else ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)

def actualAnnularCoordinate (right : Bool)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (H : ℂ × ℂ → X) :
    ℂ × ℂ → ℂ × ℂ := fun p => outputNormalization right (e (H p))

/-- The derivative is the actual derivative of SAME normalized chart composed
with SAME H. REAL normal plane equivalence; no complex-linearity or zero class. -/
structure AnnularNormalTransition {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
    {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
    {N : Set X} {r coordRadius : ℝ} {right : Bool}
    (center : ℂ) (A : AnnularOverlap F T e N center r coordRadius right) where
  derivative : ∀ _z : sourceAnnulus center r A.width, (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)
  derivative_eq : ∀ z, (derivative z).toContinuousLinearMap =
    fderiv ℝ (actualAnnularCoordinate right e F.H) (z.val,0)
  horizontal : ∀ z (a : ℂ), derivative z (a,0)=(a,0)
  normal : ∀ _z : sourceAnnulus center r A.width, ℂ ≃L[ℝ] ℂ
  normal_eq : ∀ z (w : ℂ), normal z w=(derivative z (0,w)).2
  inverse_eq : ∀ z (w : ℂ), (normal z).symm w=((derivative z).symm (0,w)).2
  derivative_continuous : Continuous (fun z => (derivative z).toContinuousLinearMap)
  normal_continuous : Continuous (fun z => (normal z).toContinuousLinearMap)
  inverse_continuous : Continuous (fun z => (normal z).symm.toContinuousLinearMap)

/-- Actual native complete zero jet and SAME genuine normal quotient coordinates.
The formula holds for EVERY native tangent vector; not unrelated copies of R2. -/
def NativeNormalComparison {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
    {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
    {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
    (A : AnnularOverlap F T e N center r coordRadius right)
    (D : AnnularNormalTransition center A) : Prop :=
  ∀ z : sourceAnnulus center r A.width,
    ∃ (L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z.val))
      (hTan : ∀ a : ℂ, L (a,0)=mfderiv IPlane JFour d z.val a),
      mfderiv (IPlane.prod IPlane) JFour F.H (z.val,0)=L.toContinuousLinearMap ∧
      (∀ w : ℂ, L (0,w)=frameColumn (fun i => F.frame i z.val) w) ∧
      (∀ v : TangentSpace JFour (d z.val),
        D.normal z (trueNormalQuotientEquiv
          (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d z.val)
          (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from L) hTan
          (Submodule.Quotient.mk v)) =
        (outputNormalization right (mfderiv JFour ICoord e (F.H (z.val,0))
          (tangentTransport (T.zero z.val (A.annulus_base z.property)).symm v))).2)

def annularNormalTransitionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S R : Set ℂ) (U : Set X)
    (F : FullDiskNormalFamily d S) (T : SubcoreTube F R U)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (N : Set X) (center : ℂ) (r coordRadius : ℝ) (right : Bool)
    (A : AnnularOverlap F T e N center r coordRadius right),
    Nonempty (AnnularNormalTransition center A)

def annularNativeNormalComparisonTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S R : Set ℂ) (U : Set X)
    (F : FullDiskNormalFamily d S) (T : SubcoreTube F R U)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (N : Set X) (center : ℂ) (r coordRadius : ℝ) (right : Bool)
    (A : AnnularOverlap F T e N center r coordRadius right),
    ∃ D : AnnularNormalTransition center A, NativeNormalComparison A D

end Poincare4D.ActualOriginalAnnularNormalTransition
#print axioms Poincare4D.ActualOriginalAnnularNormalTransition.annularNormalTransitionTarget
#print axioms Poincare4D.ActualOriginalAnnularNormalTransition.annularNativeNormalComparisonTarget
