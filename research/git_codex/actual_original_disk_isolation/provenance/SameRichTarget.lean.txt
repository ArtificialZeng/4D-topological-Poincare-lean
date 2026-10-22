import OriginalOpenEdgeFinal
import OpenEqOnRestrictions
import BoundaryCleanStep
import InteriorSelfPairs
import FiniteIsolatedDoublePoints
import EmbeddedGenericDiskConsumers
import GenericMatchedCollar

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.SameRichCollarGenericDisk
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualImmersionSelfPairs
open ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open NormalTubeParallelTransversality ActualWhitneyCircle ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
abbrev Plane := WholeWhitneyCollar.Plane
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

/-- Native differential and range in explicitly transported target fibers. -/
def NativeComparison {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : V → X) (p : V) : Prop :=
  f p = g p ∧
  mfderiv 𝓘(ℝ,V) JFour f p =
    (tangentSpaceCast JFour (g p) (f p) :
      TangentSpace JFour (g p) →L[ℝ] TangentSpace JFour (f p)) ∘L mfderiv 𝓘(ℝ,V) JFour g p ∧
  (mfderiv 𝓘(ℝ,V) JFour f p).range =
    (mfderiv 𝓘(ℝ,V) JFour g p).range.map
      (tangentSpaceCast JFour (g p) (f p) :
        TangentSpace JFour (g p) →L[ℝ] TangentSpace JFour (f p)).toLinearMap

/-- SAME rich collar, including the genuine sheet lines and upper normal class. -/
def RichBoundaryGeometry {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
    {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
    (W : OpenWholeCollar O T Q S a b E) : Prop :=
      (∀ t, normalSlice O T a (γL t) = A.arcs.leftExtension t) ∧
      (∀ t, normalSlice Q S b (γR t) = A.arcs.rightExtension t) ∧
      Continuous (fun t : ℝ =>
        (⟨normalSlice Q S b (γR t),tubeCoordinateLift Q S b (γR t)
          (normalQuarterTurn (E.edges.F.V.normal t))⟩ : TangentBundle (𝓡∂ 4) X)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1,
        let DL := mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)
        let PL := originalSheetTangent O T a (γL t)
        let DU := mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)
        let PU := originalSheetTangent Q S b (γR t)
        (DL.range ⊓ PL = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1)) ∧
        Module.finrank ℝ (quotientSheetImage DL PL) = 1 ∧
        (DU.range ⊓ PU = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.rightExtension t 1)) ∧
        Module.finrank ℝ (quotientSheetImage DU PU) = 1 ∧
        (Submodule.Quotient.mk
          (tangentSpaceCast (𝓡∂ 4) (normalSlice Q S b (γR t)) (W.collar.map (upper t))
            (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t)))) :
            TangentSpace (𝓡∂ 4) (W.collar.map (upper t)) ⧸ DU.range) ≠ 0

/-- Genuine protected generic disk for a FIXED collar and inserted filling.
All source sets use the literal real coordinate equivalence, and K is retained
through BOTH relative replacements. No embedding/framing/DET claim is made. -/
structure ProtectedGenericDisk {A : TubeArcData O T Q S a b}
    (C : WholeCollar O T Q S a b A) (F : C(Lens,X)) (N : Set Plane) where
  beta : ℂ → X
  smooth : ContMDiff IPlane JFour ∞ beta
  rank : ∀ z∈planeCoordinates⁻¹'lens, Injective (mfderiv IPlane JFour beta z)
  interior_target : ∀ z∈planeCoordinates⁻¹'lens, JFour.IsInteriorPoint (beta z)
  transverse : NativeSelfTransverse beta (planeCoordinates⁻¹'lens)
  no_triples : selfTriples beta (planeCoordinates⁻¹'lens)=∅
  pairs_finite : (selfPairs beta (planeCoordinates⁻¹'lens)).Finite
  pair_swap : ActualPairInvolution beta (planeCoordinates⁻¹'lens)
  images_finite : (doublePointImages beta (planeCoordinates⁻¹'lens)).Finite
  boundary_clean : ∀ z∈planeCoordinates⁻¹'frontier lens, ∀ y∈planeCoordinates⁻¹'lens,
    beta z=beta y → z=y
  pairs_interior : selfPairs beta (planeCoordinates⁻¹'lens) ⊆
    (planeCoordinates⁻¹'interior lens) ×ˢ (planeCoordinates⁻¹'interior lens)
  points : IsolatedDoublePointPacket beta (planeCoordinates⁻¹'lens)
  centers_interior : ∀ i : points.representatives,
    i.val.val.1∈interior (planeCoordinates⁻¹'lens) ∧
    i.val.val.2∈interior (planeCoordinates⁻¹'lens)
  K : Set Plane
  compact_K : IsCompact K
  frontier_K : frontier lens ⊆ interior K
  K_sub : K ⊆ N ∩ C.neighborhood
  embedded_K : IsClosedEmbedding (fun z : K => C.map z.val)
  eq_K : ∀ z∈K, beta (planeCoordinates.symm z)=C.map z
  eq_open : EqOn (beta ∘ planeCoordinates.symm) C.map (interior K)
  left : ∀ t : unitInterval,
    beta (planeCoordinates.symm (WholeWhitneyCollar.diam t))=A.arcs.leftExtension t
  right : ∀ t : unitInterval,
    beta (planeCoordinates.symm (upper t))=A.arcs.rightExtension t
  homotopy : C(unitInterval×Lens,X)
  homotopy_ends : ∀ z : Lens,
    homotopy (0,z)=F z ∧ homotopy (1,z)=beta (planeCoordinates.symm z.val)
  homotopy_fixed : ∀ t (z : Lens), z.val∈interior K → homotopy (t,z)=F z
  native_plane : ∀ p∈interior K, NativeComparison (beta ∘ planeCoordinates.symm) C.map p
  native_complex : ∀ p∈interior K,
    NativeComparison beta (C.map ∘ planeCoordinates) (planeCoordinates.symm p)

/-- ORIGINAL A/D-only target. SAME E/W/C flows into F, K, beta, P and H.
The W record retains all four whole-map identities and both triples of
open-edge identities. Its final disk agrees on the OPEN whole frontier germ. -/
def sameRichCollarGenericDiskTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (D : C(ClosedDisk,X)),
    (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap A.arcs.pair z) →
    ∃ (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
      (W : OpenWholeCollar O T Q S a b E),
      RichBoundaryGeometry W ∧ ∃ e : Lens ≃ₜ ClosedDisk,
      BoundaryComparison e ∧ ∃ F : C(Lens,X),
      (∀ t : unitInterval, F (lensDiam t)=A.arcs.leftExtension t) ∧
      (∀ t : unitInterval, F (lensUpper t)=A.arcs.rightExtension t) ∧
      ∃ N : Set Plane, IsOpen N ∧ frontier lens⊆N ∧ N⊆W.collar.neighborhood ∧
      (∀ z : Lens, z.val∈N → F z=W.collar.map z.val) ∧
      Nonempty (ProtectedGenericDisk W.collar F N)

end Poincare4D.SameRichCollarGenericDisk
