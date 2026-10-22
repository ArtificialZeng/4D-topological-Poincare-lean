import GenericMatchedCollar
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOpenEdgeWhitney
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch

abbrev VFour := EuclideanSpace ℝ (Fin 4)
abbrev Edge := Ioo (0 : ℝ) 1

def quotientSheetImage (D : WholeWhitneyCollar.Plane →L[ℝ] VFour)
    (P : Submodule ℝ VFour) : Submodule ℝ (VFour ⧸ D.range) :=
  P.map D.range.mkQ

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The literal actual sphere tangent plane, at its original sphere point. -/
def originalSheetTangent (u : CellBoundary 3) : Submodule ℝ VFour :=
  (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u).range

/-- Full RAW open-edge intersection/line target. WholeCollar is OUTPUT,
not an arbitrary collar whose rank alone would imply transversality.
The actual source remains the polynomial lens and both original arcs.
No opposite-sign, successful line, frame or all-real rank is a premise.
The two sheet images below are intersection/quotient-rank facts. The UPPER
sheet-tangent image is NOT the prescribed Whitney normal line: the actual
upper normal-quarter-turn class is a distinct subsequent leaf. Nonzero
continuous chosen vectors and matching the original corner column remain
subsequent geometric leaves; this target asserts necessary literal geometry. -/
def originalOpenEdgeLineTarget : Prop :=
  ∀ A : TubeArcData O T Q S a b,
    ∃ (γL γR : ℝ → CellBoundary 3),
      (∀ t, normalSlice O T a (γL t) = A.arcs.leftExtension t) ∧
      (∀ t, normalSlice Q S b (γR t) = A.arcs.rightExtension t) ∧
      ∃ C : WholeCollar O T Q S a b A,
        ∀ t ∈ Ioo (0 : ℝ) 1,
          let DL := mfderiv planeModel (𝓡∂ 4) C.map (diam t)
          let PL := originalSheetTangent O T a (γL t)
          let DU := mfderiv planeModel (𝓡∂ 4) C.map (upper t)
          let PU := originalSheetTangent Q S b (γR t)
          (DL.range ⊓ PL = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1)) ∧
          Module.finrank ℝ (quotientSheetImage DL PL) = 1 ∧
          (DU.range ⊓ PU = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.rightExtension t 1)) ∧
          Module.finrank ℝ (quotientSheetImage DU PU) = 1

/-- Necessary ACTUAL join leaf, with its exact original map. It is weaker
than the whole target only in domain coverage; not a result assumed by it. -/
def JoinSheetLine {r : ℝ} {last : Bool} {η : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
    {a : NormalBall r} {γ : ℝ → CellBoundary 3} {u v : E2}
    {P : IntervalBridgeRibbon O T a γ u v} {hw : η ≤ P.width}
    {K : WholeWhitneyCollar.Plane → X} {params : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    {f : ℝ → E2} {ν : E2}
    (J : ActualTubeJoin last η O T a γ P hw K params f ν) (d : X) (t : ℝ) : Prop :=
  let D := mfderiv planeModel (𝓡∂ 4) (joinExtension J d) (0,t)
  let L := originalSheetTangent O T a (γ t)
  D.range ⊓ L = ℝ ∙ (D (0,1)) ∧
    Module.finrank ℝ (quotientSheetImage D L) = 1

end Poincare4D.ActualOpenEdgeWhitney
