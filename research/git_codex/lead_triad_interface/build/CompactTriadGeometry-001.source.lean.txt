import OriginalCountableMorseDecomposition
import DifferentialGeometry.Topology.Attachment.Union
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps

/-! One-triad design interface. No relative-handle producer is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.CompactTriadInterface
open ProperCobordism NativeComparisonTransport OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology
abbrev Corner5 := ModelProd (EuclideanHalfSpace 4) (EuclideanHalfSpace 1)
abbrev triadModel := (𝓡∂ 4).prod (𝓡∂ 1)
def collarZero : EuclideanHalfSpace 1 := ⟨0, by simp⟩

/-- A smooth embedded four-face and an actual smooth collar, including its edge.
Both collar directions are smooth on their specified partial-homeomorphism domains. -/
structure CollaredFace (X : Type) [TopologicalSpace X] [ChartedSpace Corner5 X]
    (A : Set X) where
  charts : ChartedSpace (EuclideanHalfSpace 4) A
  manifold : letI := charts; IsManifold (𝓡∂ 4) ∞ A
  smooth : letI := charts; ContMDiff (𝓡∂ 4) triadModel ∞ (Subtype.val : A → X)
  tangent_injective : letI := charts;
    ∀ x : A, Injective (mfderiv (𝓡∂ 4) triadModel (Subtype.val : A → X) x)
  collar : OpenPartialHomeomorph X (A × EuclideanHalfSpace 1)
  zero_in : ∀ a : A, (a, collarZero) ∈ collar.target
  zero_eq : ∀ a : A, collar.symm (a, collarZero) = (a : X)
  face_iff : ∀ x ∈ collar.source, x ∈ A ↔ (collar x).2.val 0 = 0
  forward_smooth : letI := charts;
    ContMDiffOn triadModel triadModel ∞ collar collar.source
  inverse_smooth : letI := charts;
    ContMDiffOn triadModel triadModel ∞ collar.symm collar.target

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
abbrev W (U : Opens P) := CappedCylinder (U : Set P)

/-- A compact codimension-zero smooth triad in the SAME W. The product of two
half-space models allows genuine codimension-two corners, not a fictitious
boundaryless ambient instance. Face equations hold on full chart neighborhoods. -/
structure CompactTriad (U : Opens P) where
  carrier : Set (W U)
  compact : IsCompact carrier
  charts : ChartedSpace Corner5 carrier
  manifold : letI := charts; IsManifold triadModel ∞ carrier
  inclusion_smooth : letI := charts;
    ContMDiff triadModel nativeModel ∞ (Subtype.val : carrier → W U)
  inclusion_tangent : letI := charts;
    ∀ x : carrier, Injective (mfderiv triadModel nativeModel (Subtype.val : carrier → W U) x)
  lower : Set carrier
  upper : Set carrier
  side : Set carrier
  lower_closed : IsClosed lower
  upper_closed : IsClosed upper
  side_closed : IsClosed side
  lower_upper : Disjoint lower upper
  boundary_eq : letI := charts; triadModel.boundary carrier = lower ∪ upper ∪ side
  face_normal_form : letI := charts; ∀ x : carrier, ∃ topChart : Bool,
    ∀ y ∈ (chartAt Corner5 x).source,
      (y ∈ lower ↔ topChart = false ∧ (chartAt Corner5 x y).2.val 0 = 0) ∧
      (y ∈ upper ↔ topChart = true ∧ (chartAt Corner5 x y).2.val 0 = 0) ∧
      (y ∈ side ↔ (chartAt Corner5 x y).1.val 0 = 0)
  lower_face : letI := charts; CollaredFace carrier lower
  upper_face : letI := charts; CollaredFace carrier upper
  side_face : letI := charts; CollaredFace carrier side
  side_product : side ≃ₜ (side ∩ lower : Set carrier) × unitInterval
  side_lower : ∀ x : side, x.val ∈ lower ↔ (side_product x).2 = 0
  side_upper : ∀ x : side, x.val ∈ upper ↔ (side_product x).2 = 1

/-- Literal subspace inclusion, used for both attachments and homology. -/
def inc {X : Type} [TopologicalSpace X] (A B : Set X) (h : A ⊆ B) : C(A, B) :=
  ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩
abbrev Handle (k : ℕ) := Disk k × Disk (5-k)
def Foot (k : ℕ) : Set (Handle k) := {q | ‖q.1.val‖ = 1}
def FreeFace (k : ℕ) : Set (Handle k) := {q | ‖q.2.val‖ = 1}
abbrev Sphere2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Standard disk-product smooth structure and its two intrinsic faces.
The inclusion into Euclidean coordinates fixes the intended smooth structure. -/
structure StandardHandleSmooth (k : ℕ) where
  charts : ChartedSpace Corner5 (Handle k)
  manifold : letI := charts; IsManifold triadModel ∞ (Handle k)
  euclidean_smooth : letI := charts; ContMDiff triadModel
    𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (5-k))) ∞
    (fun q : Handle k => (q.1.val,q.2.val))
  euclidean_tangent : letI := charts; ∀ q : Handle k, Injective
    (mfderiv triadModel 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (5-k)))
      (fun q : Handle k => (q.1.val,q.2.val)) q)
  boundary_eq : letI := charts; triadModel.boundary (Handle k) = Foot k ∪ FreeFace k
  foot_collar : letI := charts; CollaredFace (Handle k) (Foot k)
  free_collar : letI := charts; CollaredFace (Handle k) (FreeFace k)

/-- Exact compatibility of chosen collar coordinates under an inclusion. -/
def CollarsAgree {U : Opens P} (A B : CompactTriad U)
    (h : A.carrier ⊆ B.carrier) (FA : Set A.carrier) (FB : Set B.carrier)
    (CA : letI := A.charts; CollaredFace A.carrier FA)
    (CB : letI := B.charts; CollaredFace B.carrier FB)
    (hf : MapsTo (inc A.carrier B.carrier h) FA FB) : Prop :=
  letI := A.charts; letI := B.charts;
  ∀ (a : FA) r, (a,r) ∈ CA.collar.target →
    (⟨inc A.carrier B.carrier h a.val, hf a.property⟩,r) ∈ CB.collar.target ∧
    inc A.carrier B.carrier h (CA.collar.symm (a,r)) =
      CB.collar.symm (⟨inc A.carrier B.carrier h a.val, hf a.property⟩,r)

/-- The exact face API missing from CommonFiniteData: attaching feet land in
intrinsic outgoing faces, and the NEW outgoing face is old face minus open
feet plus the free handle faces. All equations are on actual maps. -/
structure RelativeLayer {U : Opens P} (A B : CompactTriad U) (k n : ℕ) where
  inclusion : A.carrier ⊆ B.carrier
  attach : C(Fin n × Foot k, A.upper)
  attach_embedding : IsClosedEmbedding attach
  attach_interior : ∀ q, (attach q).val ∉ A.side
  cells : C(Fin n × Handle k, B.carrier)
  cells_embedding : IsClosedEmbedding cells
  handle_smooth : StandardHandleSmooth k
  cells_smooth : letI := handle_smooth.charts; letI := B.charts;
    ∀ j, ContMDiff triadModel triadModel ∞ (fun q : Handle k => cells (j,q))
  cells_tangent : letI := handle_smooth.charts; letI := B.charts;
    ∀ j (q : Handle k), Injective
      (mfderiv triadModel triadModel (fun q : Handle k => cells (j,q)) q)
  quotient : AdjunctionSpace
    (fun q : Fin n × Foot k => (q.1, q.2.val))
    ((singularSubspaceInclusion A.upper).comp attach) ≃ₜ B.carrier
  old_eq : ∀ x : A.carrier, quotient
    (adjunctionLower ((singularSubspaceInclusion A.upper).comp attach) x) =
      inc A.carrier B.carrier inclusion x
  cell_eq : ∀ q : Fin n × Handle k, quotient
    (adjunctionCell (fun q : Fin n × Foot k => (q.1, q.2.val))
      ((singularSubspaceInclusion A.upper).comp attach) q) = cells q
  seam : ∀ q : Fin n × Foot k,
    cells (q.1, q.2.val) = inc A.carrier B.carrier inclusion (attach q).val
  lower_eq : B.lower = inc A.carrier B.carrier inclusion '' A.lower
  side_eq : B.side = inc A.carrier B.carrier inclusion '' A.side
  lower_collar : CollarsAgree A B inclusion A.lower B.lower A.lower_face B.lower_face
    (by intro x hx; rw [lower_eq]; exact ⟨x,hx,rfl⟩)
  side_collar : CollarsAgree A B inclusion A.side B.side A.side_face B.side_face
    (by intro x hx; rw [side_eq]; exact ⟨x,hx,rfl⟩)
  upper_eq : B.upper =
    inc A.carrier B.carrier inclusion ''
      (A.upper \ ((singularSubspaceInclusion A.upper).comp attach ''
        {q | ‖q.2.val.2.val‖ < 1})) ∪ cells '' {q | q.2 ∈ FreeFace k}

/-- A finite relative 2/3 filtration, grouped into its two disjoint attachment
layers. Intrinsic stage triads and face maps are data, not inferred from g. -/
structure RelativeFiltration {U : Opens P} (Z : CompactTriad U) where
  initial : CompactTriad U
  afterTwo : CompactTriad U
  two : ℕ
  three : ℕ
  twoLayer : RelativeLayer initial afterTwo 2 two
  threeLayer : RelativeLayer afterTwo Z 3 three
  initial_collar : initial.carrier ≃ₜ Z.lower × unitInterval
  initial_lower : ∀ x : initial.carrier,
    x ∈ initial.lower ↔ (initial_collar x).2 = 0
  initial_upper : ∀ x : initial.carrier,
    x ∈ initial.upper ↔ (initial_collar x).2 = 1
  initial_bottom : ∀ x : initial.lower,
    ((initial_collar x.val).1.val.val : W U) = x.val.val
  lower_in_middle : ∀ x ∈ afterTwo.lower,
    inc afterTwo.carrier Z.carrier threeLayer.inclusion x ∈ Z.lower

end Poincare4D.CompactTriadInterface
