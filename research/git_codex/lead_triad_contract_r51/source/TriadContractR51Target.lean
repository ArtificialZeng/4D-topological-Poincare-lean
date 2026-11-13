import TriadContractR5Target

/-! R5.1: sided §10 contract, not a general triad contract.
R5's geometric, characteristic and homological data are reused unchanged.
The sole new field normalizes the total side product on its lower edge. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR51
open DifferentialGeometry.Topology CompactTriadInterface TriadContractR3
open TriadContractR4 (Corner OpenFoot OpenFree)
open TriadContractR5 (EndCollar Regular)

variable {A B X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
variable [ChartedSpace Corner5 X]

/-- R5 side data with the identity base coordinate at height zero. -/
structure Sides {FX : Faces X} (D : Filtration (A := A) (B := B) FX)
    extends TriadContractR5.Sides D where
  product_bottom : ∀ x : (side ∩ FX.lower : Set X),
    product ⟨x.val,x.property.1⟩ = (x,0)

variable (A B X L U : Type) [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace L] [TopologicalSpace U]
  [ChartedSpace Corner5 X] [ChartedSpace (EuclideanHalfSpace 4) L]
  [ChartedSpace (EuclideanHalfSpace 4) U]

/-- A sided §10 contract, not a general triad contract. Faces are separated by
a nonempty product side; literal meeting-face chunks require collar equivalence. -/
structure OneTriad51 where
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
  sideCollars : TriadContractR5.SideCollars sides.toSides sideCollar
  lower_edge : (𝓡∂ 4).boundary L = lowerCollar.face ⁻¹' sides.side
  upper_edge : (𝓡∂ 4).boundary U = upperCollar.face ⁻¹' sides.side
  homology : Homology filtration
  classes : Classes homology
  marks : Marks filtration
  regular : Regular filtration
  horizontal : TriadContractR5.Horizontal sides.toSides regular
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

def OneTriad51.boundary (T : OneTriad51 A B X L U) := incidence T.homology

def OneTriad51.handleToRelativeHomology (T : OneTriad51 A B X L U) := T.classes.map

def OneTriad51.twoTrace (T : OneTriad51 A B X L U) (j : Fin T.filtration.two) : Set X :=
  range (fun q : Handle 2 => T.filtration.threeLayer.inclusion
    (T.filtration.twoLayer.cells (j,q)))

def OneTriad51.threeTrace (T : OneTriad51 A B X L U) (j : Fin T.filtration.three) : Set X :=
  range (fun q : Handle 3 => T.filtration.threeLayer.cells (j,q))

theorem OneTriad51.threeTrace_nonempty (T : OneTriad51 A B X L U) (j : Fin T.filtration.three) :
    (T.threeTrace j).Nonempty := ⟨_,(zeroDisk 3,zeroDisk 2),rfl⟩

structure CoefficientExport (T : OneTriad51 A B X L U) where
  map : (Fin T.filtration.three → ℤ) →ₗ[ℤ] (Fin T.filtration.two → ℤ)
  canonical : map = T.boundary

def canonicalExport (T : OneTriad51 A B X L U) : CoefficientExport T := ⟨T.boundary,rfl⟩

end Poincare4D.TriadContractR51
