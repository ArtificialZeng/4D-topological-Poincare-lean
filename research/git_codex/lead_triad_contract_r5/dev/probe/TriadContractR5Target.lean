import TriadR5Sanity

/-! R5: intrinsic compact triad with a product side and D2' horizontal
compatibility. Algebra and actual adjunctions are retained from R3/R4. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5
open DifferentialGeometry.Topology CompactTriadInterface TriadContractR3
open TriadContractR4 (Corner OpenFoot OpenFree)

variable {A B X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
variable [ChartedSpace Corner5 X]

structure EndCollar (L : Type) [TopologicalSpace L] [ChartedSpace (EuclideanHalfSpace 4) L]
    (F : Set X) where
  face : C(L,X)
  embedding : IsClosedEmbedding face
  range_eq : range face = F
  smooth : ContMDiff (𝓡∂ 4) triadModel ∞ face
  collar : OpenPartialHomeomorph X (L × EuclideanHalfSpace 1)
  zero_target : ∀ p, (p,collarZero) ∈ collar.target
  zero_eq : ∀ p, collar.symm (p,collarZero) = face p
  face_iff : ∀ x ∈ collar.source, x ∈ F ↔ (collar x).2.val 0 = 0
  forward_smooth : ContMDiffOn triadModel triadModel ∞ collar collar.source
  inverse_smooth : ContMDiffOn triadModel triadModel ∞ collar.symm collar.target

/-- A compact four-manifold with boundary parametrizing a regular level. -/
structure BoundaryFour where
  carrier : Type
  topology : TopologicalSpace carrier
  charts : ChartedSpace (EuclideanHalfSpace 4) carrier
  compact : CompactSpace carrier
  hausdorff : T2Space carrier
  manifold : IsManifold (𝓡∂ 4) ∞ carrier

attribute [instance] BoundaryFour.topology BoundaryFour.charts BoundaryFour.compact
  BoundaryFour.hausdorff BoundaryFour.manifold

structure LevelCollar (height : C(X,ℝ)) (c : ℝ) where
  base : BoundaryFour
  collar : OpenPartialHomeomorph X (base.carrier × ℝ)
  level_source : ∀ x, height x = c → x ∈ collar.source
  level_target : ∀ p, (p,c) ∈ collar.target
  height_eq : ∀ x ∈ collar.source, (collar x).2 = height x
  forward_smooth : ContMDiffOn triadModel ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞ collar collar.source
  inverse_smooth : ContMDiffOn ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) triadModel ∞ collar.symm collar.target

/-- Regular realizations have their own maps. In particular middle_start is
not equated to the characteristic inclusion threeLayer.inclusion. -/
structure Regular {FX : Faces X} (D : Filtration (A := A) (B := B) FX) where
  height : C(X,ℝ)
  smooth : ContMDiff triadModel 𝓘(ℝ,ℝ) ∞ height
  lower : ∀ x ∈ FX.lower, height x = 0
  upper : ∀ x ∈ FX.upper, height x = 1
  cuts : Fin 2 → ℝ
  cut_order : 0 < cuts 0 ∧ cuts 0 < cuts 1 ∧ cuts 1 < 1
  regular : ∀ i x, height x = cuts i → Surjective (mfderiv triadModel 𝓘(ℝ,ℝ) height x)
  collars : ∀ i, LevelCollar height (cuts i)
  initial : A ≃ₜ {x : X | height x ≤ cuts 0}
  middle : B ≃ₜ {x : X | height x ≤ cuts 1}
  initial_upper : ∀ x, x ∈ D.initialFaces.upper ↔ height (initial x).val = cuts 0
  middle_upper : ∀ x, x ∈ D.middleFaces.upper ↔ height (middle x).val = cuts 1
  initial_transport : C(unitInterval × A,X)
  middle_transport : C(unitInterval × B,X)
  initial_start : ∀ x, initial_transport (0,x) = (initial x).val
  initial_end : ∀ x, initial_transport (1,x) = D.threeLayer.inclusion (D.twoLayer.inclusion x)
  middle_start : ∀ x, middle_transport (0,x) = (middle x).val
  middle_end : ∀ x, middle_transport (1,x) = D.threeLayer.inclusion x
  initial_fixed : ∀ t x, x ∈ D.initialFaces.lower →
    initial_transport (t,x) = (initial x).val
  middle_fixed : ∀ t x, x ∈ D.middleFaces.lower → middle_transport (t,x) = (middle x).val


/-- Characteristic-stage side products have one common horizontal base.
The two side_eq equations preserve the side under handle adjunctions. -/
structure Sides {FX : Faces X} (D : Filtration (A := A) (B := B) FX) where
  side : Set X
  closed : IsClosed side
  product : side ≃ₜ (side ∩ FX.lower : Set X) × unitInterval
  lower : ∀ x : side, x.val ∈ FX.lower ↔ (product x).2 = 0
  upper : ∀ x : side, x.val ∈ FX.upper ↔ (product x).2 = 1
  initialSide : Set A
  middleSide : Set B
  initial_closed : IsClosed initialSide
  middle_closed : IsClosed middleSide
  initialProduct : initialSide ≃ₜ (side ∩ FX.lower : Set X) × unitInterval
  middleProduct : middleSide ≃ₜ (side ∩ FX.lower : Set X) × unitInterval
  initial_lower : ∀ x : initialSide, x.val ∈ D.initialFaces.lower ↔ (initialProduct x).2 = 0
  initial_upper : ∀ x : initialSide, x.val ∈ D.initialFaces.upper ↔ (initialProduct x).2 = 1
  middle_lower : ∀ x : middleSide, x.val ∈ D.middleFaces.lower ↔ (middleProduct x).2 = 0
  middle_upper : ∀ x : middleSide, x.val ∈ D.middleFaces.upper ↔ (middleProduct x).2 = 1
  two_side : middleSide = D.twoLayer.inclusion '' initialSide
  three_side : side = D.threeLayer.inclusion '' middleSide
  two_attach_interior : ∀ q, D.twoLayer.attach q ∉ initialSide
  three_attach_interior : ∀ q, D.threeLayer.attach q ∉ middleSide
  initial_in_side : ∀ a ∈ initialSide,
    D.threeLayer.inclusion (D.twoLayer.inclusion a) ∈ side
  middle_in_side : ∀ b ∈ middleSide, D.threeLayer.inclusion b ∈ side
  initial_horizontal : ∀ a : initialSide,
    (product ⟨D.threeLayer.inclusion (D.twoLayer.inclusion a.val),
      initial_in_side a.val a.property⟩).1 = (initialProduct a).1
  middle_horizontal : ∀ b : middleSide,
    (product ⟨D.threeLayer.inclusion b.val,middle_in_side b.val b.property⟩).1 =
      (middleProduct b).1

/-- A stage-side collar, without imposing a smooth structure on R4's
abstract characteristic stages A and B. -/
structure SideTube (Y : Type) [TopologicalSpace Y] (S : Set Y) where
  collar : OpenPartialHomeomorph Y (S × EuclideanHalfSpace 1)
  zero_target : ∀ a : S, (a,collarZero) ∈ collar.target
  zero_eq : ∀ a : S, collar.symm (a,collarZero) = a.val
  face_iff : ∀ x ∈ collar.source, x ∈ S ↔ (collar x).2.val 0 = 0

def SideTubesAgree {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {S : Set Y} {T : Set Z} (f : C(Y,Z))
    (hf : ∀ x ∈ S, f x ∈ T) (C : SideTube Y S) (E : SideTube Z T) : Prop :=
  ∀ (a : S) r, (a,r) ∈ C.collar.target →
    (⟨f a.val,hf a.val a.property⟩,r) ∈ E.collar.target ∧
    f (C.collar.symm (a,r)) = E.collar.symm (⟨f a.val,hf a.val a.property⟩,r)

structure SideCollars {FX : Faces X} {D : Filtration (A := A) (B := B) FX}
    (S : Sides D) (C : CollaredFace X S.side) where
  initial : SideTube A S.initialSide
  middle : SideTube B S.middleSide
  two_in_side : ∀ a ∈ S.initialSide, D.twoLayer.inclusion a ∈ S.middleSide
  two_agree : SideTubesAgree D.twoLayer.inclusion two_in_side initial middle
  three_agree : SideTubesAgree D.threeLayer.inclusion S.middle_in_side middle
    ⟨C.collar,C.zero_in,C.zero_eq,C.face_iff⟩

/-- D2': images lie in the side and keep the horizontal product coordinate.
The regular realizations may compress the vertical interval. -/
structure Horizontal {FX : Faces X} {D : Filtration (A := A) (B := B) FX}
    (S : Sides D) (R : Regular D) where
  initial_side : ∀ a ∈ S.initialSide, (R.initial a).val ∈ S.side
  middle_side : ∀ b ∈ S.middleSide, (R.middle b).val ∈ S.side
  initial_horizontal : ∀ a : S.initialSide,
    (S.product ⟨(R.initial a.val).val,initial_side a.val a.property⟩).1 =
      (S.initialProduct a).1
  middle_horizontal : ∀ b : S.middleSide,
    (S.product ⟨(R.middle b.val).val,middle_side b.val b.property⟩).1 =
      (S.middleProduct b).1
  initial_transport_side : ∀ t a, a ∈ S.initialSide → R.initial_transport (t,a) ∈ S.side
  middle_transport_side : ∀ t b, b ∈ S.middleSide → R.middle_transport (t,b) ∈ S.side
  initial_transport_horizontal : ∀ t (a : S.initialSide),
    (S.product ⟨R.initial_transport (t,a.val),initial_transport_side t a.val a.property⟩).1 =
      (S.initialProduct a).1
  middle_transport_horizontal : ∀ t (b : S.middleSide),
    (S.product ⟨R.middle_transport (t,b.val),middle_transport_side t b.val b.property⟩).1 =
      (S.middleProduct b).1

variable (A B X L U : Type) [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace L] [TopologicalSpace U]
  [ChartedSpace Corner5 X] [ChartedSpace (EuclideanHalfSpace 4) L]
  [ChartedSpace (EuclideanHalfSpace 4) U]

structure OneTriad5 where
  compact : CompactSpace X
  hausdorff : T2Space X
  manifold : IsManifold triadModel ∞ X
  lower_manifold : IsManifold (𝓡∂ 4) ∞ L
  upper_manifold : IsManifold (𝓡∂ 4) ∞ U
  faces : Faces X
  lowerCollar : EndCollar L faces.lower
  upperCollar : EndCollar U faces.upper
  resident : L
  filtration : Filtration (A := A) (B := B) faces
  sides : Sides filtration
  boundary_eq : triadModel.boundary X = faces.lower ∪ faces.upper ∪ sides.side
  face_normal_form : ∀ x : X, ∃ topChart : Bool,
    ∀ y ∈ (chartAt Corner5 x).source,
      (y ∈ faces.lower ↔ topChart = false ∧ (chartAt Corner5 x y).2.val 0 = 0) ∧
      (y ∈ faces.upper ↔ topChart = true ∧ (chartAt Corner5 x y).2.val 0 = 0) ∧
      (y ∈ sides.side ↔ (chartAt Corner5 x y).1.val 0 = 0)
  sideCollar : CollaredFace X sides.side
  sideCollars : SideCollars sides sideCollar
  lower_edge : (𝓡∂ 4).boundary L = lowerCollar.face ⁻¹' sides.side
  upper_edge : (𝓡∂ 4).boundary U = upperCollar.face ⁻¹' sides.side
  homology : Homology filtration
  classes : Classes homology
  marks : Marks filtration
  regular : Regular filtration
  horizontal : Horizontal sides regular
  twoSmooth : Fin filtration.two → StandardHandleSmooth 2
  threeSmooth : Fin filtration.three → StandardHandleSmooth 3
  two_cells_smooth : ∀ j, letI := (twoSmooth j).charts;
    ContMDiffOn triadModel triadModel ∞
      (fun q : Handle 2 => filtration.threeLayer.inclusion (filtration.twoLayer.cells (j,q))) (Corner 2)ᶜ
  three_cells_smooth : ∀ j, letI := (threeSmooth j).charts;
    ContMDiffOn triadModel triadModel ∞
      (fun q : Handle 3 => filtration.threeLayer.cells (j,q)) (Corner 3)ᶜ
  two_cells_tangent : ∀ j, letI := (twoSmooth j).charts; ∀ q : Handle 2, q ∉ Corner 2 →
    Injective (mfderiv triadModel triadModel
      (fun q : Handle 2 => filtration.threeLayer.inclusion (filtration.twoLayer.cells (j,q))) q)
  three_cells_tangent : ∀ j, letI := (threeSmooth j).charts; ∀ q : Handle 3, q ∉ Corner 3 →
    Injective (mfderiv triadModel triadModel (fun q : Handle 3 => filtration.threeLayer.cells (j,q)) q)
  two_attach_smooth : ∀ j, letI := (twoSmooth j).charts;
    letI := (twoSmooth j).foot_collar.charts;
    ContMDiffOn (𝓡∂ 4) triadModel ∞
      (fun q : Foot 2 => (regular.initial (filtration.twoLayer.attach (j,q))).val)
      (OpenFoot 2)
  three_attach_smooth : ∀ j, letI := (threeSmooth j).charts;
    letI := (threeSmooth j).foot_collar.charts;
    ContMDiffOn (𝓡∂ 4) triadModel ∞
      (fun q : Foot 3 => (regular.middle (filtration.threeLayer.attach (j,q))).val)
      (OpenFoot 3)

  two_foot_smooth : ∀ j, letI := (twoSmooth j).charts;
    letI := (twoSmooth j).foot_collar.charts;
    ContMDiffOn (𝓡∂ 4) triadModel ∞
      (fun q : Foot 2 => filtration.threeLayer.inclusion (filtration.twoLayer.cells (j,q.val))) (OpenFoot 2)
  two_free_smooth : ∀ j, letI := (twoSmooth j).charts;
    letI := (twoSmooth j).free_collar.charts;
    ContMDiffOn (𝓡∂ 4) triadModel ∞
      (fun q : FreeFace 2 => filtration.threeLayer.inclusion (filtration.twoLayer.cells (j,q.val))) (OpenFree 2)
  three_foot_smooth : ∀ j, letI := (threeSmooth j).charts;
    letI := (threeSmooth j).foot_collar.charts;
    ContMDiffOn (𝓡∂ 4) triadModel ∞
      (fun q : Foot 3 => filtration.threeLayer.cells (j,q.val)) (OpenFoot 3)
  three_free_smooth : ∀ j, letI := (threeSmooth j).charts;
    letI := (threeSmooth j).free_collar.charts;
    ContMDiffOn (𝓡∂ 4) triadModel ∞
      (fun q : FreeFace 3 => filtration.threeLayer.cells (j,q.val)) (OpenFree 3)

variable {A B X L U}

def OneTriad5.boundary (T : OneTriad5 A B X L U) := incidence T.homology

def OneTriad5.handleToRelativeHomology (T : OneTriad5 A B X L U) := T.classes.map

def OneTriad5.twoTrace (T : OneTriad5 A B X L U) (j : Fin T.filtration.two) : Set X :=
  range (fun q : Handle 2 => T.filtration.threeLayer.inclusion
    (T.filtration.twoLayer.cells (j,q)))

def OneTriad5.threeTrace (T : OneTriad5 A B X L U) (j : Fin T.filtration.three) : Set X :=
  range (fun q : Handle 3 => T.filtration.threeLayer.cells (j,q))

theorem OneTriad5.threeTrace_nonempty (T : OneTriad5 A B X L U) (j : Fin T.filtration.three) :
    (T.threeTrace j).Nonempty := ⟨_,(zeroDisk 3,zeroDisk 2),rfl⟩

structure CoefficientExport (T : OneTriad5 A B X L U) where
  map : (Fin T.filtration.three → ℤ) →ₗ[ℤ] (Fin T.filtration.two → ℤ)
  canonical : map = T.boundary

def canonicalExport (T : OneTriad5 A B X L U) : CoefficientExport T := ⟨T.boundary,rfl⟩

end Poincare4D.TriadContractR5
