import TriadContractR3Target

/-! R4 retains the R3 topological, regular and homological records by import.
Only characteristic/attachment regularity at Foot ∩ FreeFace is relaxed. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR4
open DifferentialGeometry.Topology CompactTriadInterface TriadContractR3

/-- The full codimension-two corner locus in the standard handle. -/
def Corner (k : ℕ) : Set (Handle k) := Foot k ∩ FreeFace k

/-- The relative interior of the attaching face. -/
def OpenFoot (k : ℕ) : Set (Foot k) := {q | q.val ∉ FreeFace k}

/-- The relative interior of the outgoing free face. -/
def OpenFree (k : ℕ) : Set (FreeFace k) := {q | q.val ∉ Foot k}

variable (A B X L U : Type) [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace L] [TopologicalSpace U]
  [ChartedSpace H X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]

structure OneTriad4 where
  compact : CompactSpace X
  hausdorff : T2Space X
  manifold : IsManifold Model ∞ X
  lower_manifold : IsManifold (𝓡 4) ∞ L
  upper_manifold : IsManifold (𝓡 4) ∞ U
  faces : Faces X
  boundary_eq : Model.boundary X = faces.lower ∪ faces.upper
  lowerCollar : EndCollar L faces.lower
  upperCollar : EndCollar U faces.upper
  resident : L
  filtration : Filtration (A := A) (B := B) faces
  homology : Homology filtration
  classes : Classes homology
  marks : Marks filtration
  regular : Regular filtration
  twoSmooth : Fin filtration.two → StandardHandleSmooth 2
  threeSmooth : Fin filtration.three → StandardHandleSmooth 3
  two_cells_smooth : ∀ j, letI := (twoSmooth j).charts;
    ContMDiffOn triadModel Model ∞
      (fun q : Handle 2 => filtration.threeLayer.inclusion (filtration.twoLayer.cells (j,q))) (Corner 2)ᶜ
  three_cells_smooth : ∀ j, letI := (threeSmooth j).charts;
    ContMDiffOn triadModel Model ∞
      (fun q : Handle 3 => filtration.threeLayer.cells (j,q)) (Corner 3)ᶜ
  two_cells_tangent : ∀ j, letI := (twoSmooth j).charts; ∀ q : Handle 2, q ∉ Corner 2 →
    Injective (mfderiv triadModel Model
      (fun q : Handle 2 => filtration.threeLayer.inclusion (filtration.twoLayer.cells (j,q))) q)
  three_cells_tangent : ∀ j, letI := (threeSmooth j).charts; ∀ q : Handle 3, q ∉ Corner 3 →
    Injective (mfderiv triadModel Model (fun q : Handle 3 => filtration.threeLayer.cells (j,q)) q)
  two_attach_smooth : ∀ j, letI := (twoSmooth j).charts;
    letI := (twoSmooth j).foot_collar.charts;
    ContMDiffOn (𝓡∂ 4) Model ∞
      (fun q : Foot 2 => (regular.initial (filtration.twoLayer.attach (j,q))).val)
      (OpenFoot 2)
  three_attach_smooth : ∀ j, letI := (threeSmooth j).charts;
    letI := (threeSmooth j).foot_collar.charts;
    ContMDiffOn (𝓡∂ 4) Model ∞
      (fun q : Foot 3 => (regular.middle (filtration.threeLayer.attach (j,q))).val)
      (OpenFoot 3)

  two_foot_smooth : ∀ j, letI := (twoSmooth j).charts;
    letI := (twoSmooth j).foot_collar.charts;
    ContMDiffOn (𝓡∂ 4) Model ∞
      (fun q : Foot 2 => filtration.threeLayer.inclusion (filtration.twoLayer.cells (j,q.val))) (OpenFoot 2)
  two_free_smooth : ∀ j, letI := (twoSmooth j).charts;
    letI := (twoSmooth j).free_collar.charts;
    ContMDiffOn (𝓡∂ 4) Model ∞
      (fun q : FreeFace 2 => filtration.threeLayer.inclusion (filtration.twoLayer.cells (j,q.val))) (OpenFree 2)
  three_foot_smooth : ∀ j, letI := (threeSmooth j).charts;
    letI := (threeSmooth j).foot_collar.charts;
    ContMDiffOn (𝓡∂ 4) Model ∞
      (fun q : Foot 3 => filtration.threeLayer.cells (j,q.val)) (OpenFoot 3)
  three_free_smooth : ∀ j, letI := (threeSmooth j).charts;
    letI := (threeSmooth j).free_collar.charts;
    ContMDiffOn (𝓡∂ 4) Model ∞
      (fun q : FreeFace 3 => filtration.threeLayer.cells (j,q.val)) (OpenFree 3)

variable {A B X L U}

def OneTriad4.boundary (T : OneTriad4 A B X L U) := incidence T.homology

def OneTriad4.handleToRelativeHomology (T : OneTriad4 A B X L U) := T.classes.map

def OneTriad4.twoTrace (T : OneTriad4 A B X L U) (j : Fin T.filtration.two) : Set X :=
  range (fun q : Handle 2 => T.filtration.threeLayer.inclusion
    (T.filtration.twoLayer.cells (j,q)))

def OneTriad4.threeTrace (T : OneTriad4 A B X L U) (j : Fin T.filtration.three) : Set X :=
  range (fun q : Handle 3 => T.filtration.threeLayer.cells (j,q))

theorem OneTriad4.threeTrace_nonempty (T : OneTriad4 A B X L U) (j : Fin T.filtration.three) :
    (T.threeTrace j).Nonempty := ⟨_,(zeroDisk 3,zeroDisk 2),rfl⟩

structure CoefficientExport (T : OneTriad4 A B X L U) where
  map : (Fin T.filtration.three → ℤ) →ₗ[ℤ] (Fin T.filtration.two → ℤ)
  canonical : map = T.boundary

def canonicalExport (T : OneTriad4 A B X L U) : CoefficientExport T := ⟨T.boundary,rfl⟩

end Poincare4D.TriadContractR4
