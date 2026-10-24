import CapPairingIncidence
import ActualIntersectionSignAlgebra

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCompressionCapSign
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Actual inclusion derivative in the existing canonical sphere atlas. -/
def inclusionD (p : CellBoundary 3) : E2 →L[ℝ] E3 :=
  mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) p

/-- Outward-normal-first orientation in the original ambient E3 coordinates. -/
def outwardDet (p : CellBoundary 3) (u v : E3) : ℝ :=
  (!![p.val 0,u 0,v 0; p.val 1,u 1,v 1; p.val 2,u 2,v 2]).det

def positiveFrame (p : CellBoundary 3) (u v : E2) : Prop :=
  0 < outwardDet p (inclusionD p u) (inclusionD p v)

/-- Ordered columns of the actual native derivative on the given source frame. -/
def frameMatrix (A : E2 →L[ℝ] E4) (u v : E2) : ActualIntersectionSign.SheetMatrix :=
  Matrix.of fun i => ![A u i,A v i]

/-- Opposite signs on the SAME actual rounded sphere's OPEN deep cap region.
The actual source frames are proved positive for outward orientation, rather
than supplying a negative basis-change certificate. Collar/seam incidence and
transverse separation remain separate obligations. -/
def actualOpenCapSignTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ : ℝ), 0<δ → δ<Real.pi →
      ∃ (d : ℂ → ieSet T v) (ε a b : ℝ) (θ ell : ℝ → ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ 0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p:CellBoundary 3, Injective (mfderiv 𝓘(ℝ,E2) JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (∃ p:CellBoundary 3, CompressionSphere.sh p < -1/2 ∧
          ‖CompressionSphere.capCoord p‖ < 1-ε/2) ∧
        ∀ p:CellBoundary 3, CompressionSphere.sh p < -1/2 →
          ‖CompressionSphere.capCoord p‖ < 1-ε/2 →
          let S := roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
          let D := mfderiv 𝓘(ℝ,E2) JFour S
          ∃ u w u' w' : E2,
            positiveFrame p u w ∧ positiveFrame (capReflect p) u' w' ∧
            S (capReflect p)=S p ∧
            D (capReflect p) u'=D p u ∧ D (capReflect p) w'= -(D p w) ∧
            ∀ B : ActualIntersectionSign.SheetMatrix,
              ActualIntersectionSign.localSign (frameMatrix (D (capReflect p)) u' w') B =
                -ActualIntersectionSign.localSign (frameMatrix (D p) u w) B

end Poincare4D.ActualCompressionCapSign
