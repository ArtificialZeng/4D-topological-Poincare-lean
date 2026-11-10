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


noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.CompactTriadInterface
open ProperCobordism NativeComparisonTransport OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse CountableBufferedAttachments
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The old stage as the actual image in its successor. -/
def Old {U : Opens P} {A B : CompactTriad U} {k n : ℕ} (L : RelativeLayer A B k n) :
    Set B.carrier := range (inc A.carrier B.carrier L.inclusion)

def oldPull {U : Opens P} {A B : CompactTriad U} {k n : ℕ}
    (L : RelativeLayer A B k n) : C(Old L, A.carrier) :=
  { toFun := fun x => ⟨x.val.val, by
      obtain ⟨a, ha⟩ := x.property
      have hv : x.val.val = a.val := (congrArg Subtype.val ha).symm
      rw [hv]
      exact a.property⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_subtype_val }


/-- Actual handle pair map, induced by the same attaching-quotient cell map. -/
def cellHomology {U : Opens P} {A B : CompactTriad U} {k n : ℕ}
    (L : RelativeLayer A B k n) (j : Fin n) :
    integralRelativeHomology k (Foot k) →ₗ[ℤ] integralRelativeHomology k (Old L) :=
  integralRelativeHomologyMap k
    (L.cells.comp ⟨fun q => (j, q), continuous_const.prodMk continuous_id⟩)
    (by
      intro q hq
      exact ⟨(L.attach (j, ⟨q, hq⟩)).val, (L.seam (j, ⟨q, hq⟩)).symm⟩)

/-- Oriented handle generators are their actual pair-map images. The bases
cannot be changed while these equations and orientations are retained. -/
structure HandleHomology {U : Opens P} {Z : CompactTriad U} (D : RelativeFiltration Z) where
  orientationTwo : Fin D.two → Module.Basis (Fin 1) ℤ (integralRelativeHomology 2 (Foot 2))
  orientationThree : Fin D.three → Module.Basis (Fin 1) ℤ (integralRelativeHomology 3 (Foot 3))
  twoBasis : (Fin D.two → ℤ) ≃ₗ[ℤ] integralRelativeHomology 2 (Old D.twoLayer)
  threeBasis : (Fin D.three → ℤ) ≃ₗ[ℤ] integralRelativeHomology 3 (Old D.threeLayer)
  two_generator : ∀ j, twoBasis (Pi.single j 1) =
    cellHomology D.twoLayer j (orientationTwo j 0)
  three_generator : ∀ j, threeBasis (Pi.single j 1) =
    cellHomology D.threeLayer j (orientationThree j 0)

/-- DEFINED from the filtration's actual pair connecting map, pullback of the
old-stage image, and quotient to the preceding pair. There is no boundary field. -/
def incidence {U : Opens P} {Z : CompactTriad U} {D : RelativeFiltration Z}
    (H : HandleHomology D) : (Fin D.three → ℤ) →ₗ[ℤ] (Fin D.two → ℤ) :=
  H.twoBasis.symm.toLinearMap.comp
    ((integralAbsoluteToRelative 2 (Old D.twoLayer)).comp
      ((integralSingularHomologyMap 2 (oldPull D.threeLayer)).comp
        ((integralRelativeConnecting 2 (Old D.threeLayer)).comp H.threeBasis.toLinearMap)))

/-- Canonical change of relative subspace: lower face to the whole middle stage. -/
def lowerToMiddle {U : Opens P} {Z : CompactTriad U} (D : RelativeFiltration Z) :
    integralRelativeHomology 3 Z.lower →ₗ[ℤ] integralRelativeHomology 3 (Old D.threeLayer) :=
  integralRelativeHomologyMap 3 (ContinuousMap.id Z.carrier) (by
    intro x hx
    rw [D.threeLayer.lower_eq] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact ⟨a, rfl⟩)

/-- Explicit homology lift on C3 cycles, with a canonical commuting square and
uniqueness. It is not a basis of an unrelated module or a map on noncycles.
Constructing this lift from the finite attachment chain model is OPEN. -/
structure RelativeClassLift {U : Opens P} {Z : CompactTriad U} {D : RelativeFiltration Z}
    (H : HandleHomology D) where
  classes : LinearMap.ker (incidence H) →ₗ[ℤ] integralRelativeHomology 3 Z.lower
  square : ∀ c, lowerToMiddle D (classes c) = H.threeBasis c.val
  faithful : Injective (lowerToMiddle D)

/-- Zero and sphere inclusions used in the literal handle-coordinate marks. -/
def zeroDisk (k : ℕ) : Disk k := ⟨0, by simp⟩
def sphereDisk (s : Sphere2) : Disk 3 := ⟨s.val, by
  exact Metric.mem_closedBall.mpr (le_of_eq s.property)⟩
def sphereFoot (s : Sphere2) (a : Disk 2) : Foot 3 :=
  ⟨(sphereDisk s, a), by simpa only [Foot, mem_setOf_eq, sphereDisk, Metric.mem_sphere, dist_zero_right] using s.property⟩

/-- Actual tubes at the intrinsic outgoing face after all 2-handles. The belt
and attaching marks are forced to be the same layer cell/foot maps. -/
structure MarkedMiddle {U : Opens P} {Z : CompactTriad U} (D : RelativeFiltration Z) where
  ascendingTube : Fin D.two → C(Sphere2 × Disk 2, D.afterTwo.upper)
  descendingTube : Fin D.three → C(Sphere2 × Disk 2, D.afterTwo.upper)
  ascending_emb : ∀ j, IsClosedEmbedding (ascendingTube j)
  descending_emb : ∀ j, IsClosedEmbedding (descendingTube j)
  belt_eq : ∀ j s a, (ascendingTube j (s,a)).val =
    D.twoLayer.cells (j, (a, sphereDisk s))
  attaching_eq : ∀ j s a, descendingTube j (s,a) = D.threeLayer.attach (j, sphereFoot s a)

/-- Revised sphere record is indexed by the same filtration and oriented
homology comparisons; it has no independently erasable matrix. -/
structure RevisedSphereRecord {U : Opens P} {Z : CompactTriad U}
    (D : RelativeFiltration Z) (H : HandleHomology D) where
  marks : MarkedMiddle D
  relativeClasses : RelativeClassLift H

def RevisedSphereRecord.ascending {U : Opens P} {Z : CompactTriad U}
    {D : RelativeFiltration Z} {H : HandleHomology D} (S : RevisedSphereRecord D H)
    (j : Fin D.two) : C(Sphere2, D.afterTwo.upper) :=
  (S.marks.ascendingTube j).comp ⟨fun s => (s, zeroDisk 2), continuous_id.prodMk continuous_const⟩
def RevisedSphereRecord.descending {U : Opens P} {Z : CompactTriad U}
    {D : RelativeFiltration Z} {H : HandleHomology D} (S : RevisedSphereRecord D H)
    (j : Fin D.three) : C(Sphere2, D.afterTwo.upper) :=
  (S.marks.descendingTube j).comp ⟨fun s => (s, zeroDisk 2), continuous_id.prodMk continuous_const⟩
def RevisedSphereRecord.boundary {U : Opens P} {Z : CompactTriad U}
    {D : RelativeFiltration Z} {H : HandleHomology D} (_S : RevisedSphereRecord D H) := incidence H

def RevisedSphereRecord.handleToRelativeHomology {U : Opens P} {Z : CompactTriad U}
    {D : RelativeFiltration Z} {H : HandleHomology D} (S : RevisedSphereRecord D H) :=
  S.relativeClasses.classes

abbrev OriginalStage {U : Opens P} (R : OriginalRealization U) (n : ℕ) :=
  (stages R.inputs R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline n).carrier

def twoCenter {U : Opens P} {Z : CompactTriad U} (D : RelativeFiltration Z) (j : Fin D.two) :
    Z.carrier := inc D.afterTwo.carrier Z.carrier D.threeLayer.inclusion
      (D.twoLayer.cells (j, (zeroDisk 2, zeroDisk 3)))
def threeCenter {U : Opens P} {Z : CompactTriad U} (D : RelativeFiltration Z) (j : Fin D.three) :
    Z.carrier := D.threeLayer.cells (j, (zeroDisk 3, zeroDisk 2))

/-- A relative function can be changed or parity-inverted. It is compared to
one R on the same carrier, never declared to be its exhaustion restriction. -/
structure RelativeModification {U : Opens P} (R : OriginalRealization U)
    (Z : CompactTriad U) (D : RelativeFiltration Z) where
  function : C(Z.carrier, ℝ)
  smooth : letI := Z.charts; ContMDiff triadModel 𝓘(ℝ,ℝ) ∞ function
  lower : ∀ x ∈ Z.lower, function x = 0
  upper : ∀ x ∈ Z.upper, function x = 1
  side : ∀ x : Z.side, function x.val = ((Z.side_product x).2 : ℝ)
  cuts : Fin 2 → ℝ
  cut_order : 0 < cuts 0 ∧ cuts 0 < cuts 1 ∧ cuts 1 < 1
  initial_sublevel : range (fun x : D.initial.carrier =>
    inc D.afterTwo.carrier Z.carrier D.threeLayer.inclusion
      (inc D.initial.carrier D.afterTwo.carrier D.twoLayer.inclusion x)) =
    {x | function x ≤ cuts 0}
  middle_sublevel : Old D.threeLayer = {x | function x ≤ cuts 1}
  critical_exact : letI := Z.charts; ∀ x : Z.carrier,
    IsCriticalPointAt triadModel function x ↔
      x ∈ range (twoCenter D) ∨ x ∈ range (threeCenter D)
  nondegenerate : letI := Z.charts; ∀ x : Z.carrier,
    IsCriticalPointAt triadModel function x →
      IsNondegenerateCriticalPointAt triadModel function x
  two_index : letI := Z.charts; ∀ j,
    sigNeg (chartHessianAt (fun y => function ((extChartAt triadModel (twoCenter D j)).symm y))
      (extChartAt triadModel (twoCenter D j) (twoCenter D j))) = 2
  three_index : letI := Z.charts; ∀ j,
    sigNeg (chartHessianAt (fun y => function ((extChartAt triadModel (threeCenter D j)).symm y))
      (extChartAt triadModel (threeCenter D j) (threeCenter D j))) = 3
  protectedSet : Set Z.carrier
  comparison : C(unitInterval × Z.carrier, ℝ)
  original_end : ∀ x, comparison (0,x) = R.function x.val
  relative_end : ∀ x, comparison (1,x) = function x
  fixed : ∀ t x, x ∈ protectedSet → comparison (t,x) = R.function x.val
  originalIndex : ℕ
  toOriginal : C(Z.carrier, OriginalStage R originalIndex)
  same_point : ∀ x, R.realization
    (colimitInclusion R.inputs R.data.smooth R.data.sublevels R.bottom_baseline
      R.top_baseline originalIndex (toOriginal x)) = x.val

/-- An explicit output contract for ONE relative modification. No instance or
existence theorem for this record is supplied by OriginalRealization alone. -/
structure ActualRelativePresentation {U : Opens P} (R : OriginalRealization U) where
  triad : CompactTriad U
  filtration : RelativeFiltration triad
  homology : HandleHomology filtration
  classes : RelativeClassLift homology
  middle : MarkedMiddle filtration
  modification : RelativeModification R triad filtration

/-- The only frozen theorem target is the conditional projection retaining
actual sphere marks, the defined incidence and the tied relative classes. -/
def triadSphereProjectionTarget : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
    (A : ActualRelativePresentation R),
    ∃ S : RevisedSphereRecord A.filtration A.homology,
      S.marks = A.middle ∧ S.relativeClasses = A.classes

end Poincare4D.CompactTriadInterface
