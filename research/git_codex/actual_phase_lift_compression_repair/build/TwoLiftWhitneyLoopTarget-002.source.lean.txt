import TwoLiftOpposingTransverseMain
import IncomingMarkedCut

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Every path on the ACTUAL source sphere joining reflected cap points maps
to a null loop in the SAME ambient space. This is the unperturbed group-label
obligation; it does not assert general position or an embedded Whitney disk. -/
def CapPairPathsNull {X : Type} [TopologicalSpace X]
    (S : C(CellBoundary 3,X)) (ε : ℝ) : Prop :=
  ∀ q,q∈lowerCore ε → ∀ γ : Path q (capReflect q),
    ∃ h : S q=S (capReflect q),
      Path.Homotopic ((γ.map S.continuous).cast rfl h) (Path.refl (S q))

/-- Original-data target, retaining the corrected native map literally. No
Whitney-loop nullity or torus nullity is supplied as an input. -/
def twoLiftWhitneyLoopTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ ρ : ℝ),
      0<δ → δ<Real.pi/4 → 0<ρ →
      ∃ (d : ℂ→ieSet T v) (ε a b : ℝ) (θ ell : ℝ→ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ ε<ρ ∧
        0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff IPlane JFour ∞ d ∧
        (let S:=twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
         ∃ hS : ContMDiff 𝓘(ℝ,E2) JFour ∞ S,
           (∀ p,Injective (mfderiv 𝓘(ℝ,E2) JFour S p)) ∧
           (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
           (∀ q,q∈lowerCore ε → SignedPair S q) ∧
           CapPairPathsNull ⟨S,hS.continuous⟩ ε)

theorem twoLiftWhitneyLoopExactRaw (h : twoLiftWhitneyLoopTarget) :
    twoLiftWhitneyLoopTarget := h
end Poincare4D.ActualPhaseLiftCompression
