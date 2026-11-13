import TriadPresentation
import Mathlib.Geometry.Manifold.Instances.Icc

/-! One side-free compact smooth triad. Characteristic attachment inclusions
and regular-cut realizations are connected by lower-fixed transports. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR3
open DifferentialGeometry.Topology CompactTriadInterface
abbrev Model := (𝓡 4).prod (𝓡∂ 1)
abbrev H := ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)

structure Faces (X : Type) [TopologicalSpace X] where
  lower : Set X
  upper : Set X
  lower_closed : IsClosed lower
  upper_closed : IsClosed upper
  disjoint : Disjoint lower upper

variable {A B X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

/-- Faces are characteristic faces. The full free face includes its corners. -/
structure Layer (FA : Faces A) (FB : Faces B) (k n : ℕ) where
  inclusion : C(A,B)
  inclusion_embedding : IsClosedEmbedding inclusion
  attach : C(Fin n × Foot k,A)
  attach_embedding : IsClosedEmbedding attach
  attach_upper : ∀ q, attach q ∈ FA.upper
  cells : C(Fin n × Handle k,B)
  cells_embedding : IsClosedEmbedding cells
  quotient : AdjunctionSpace (fun q : Fin n × Foot k => (q.1,q.2.val)) attach ≃ₜ B
  old_eq : ∀ x, quotient (adjunctionLower attach x) = inclusion x
  cell_eq : ∀ q, quotient (adjunctionCell
    (fun q : Fin n × Foot k => (q.1,q.2.val)) attach q) = cells q
  seam : ∀ q : Fin n × Foot k, cells (q.1,q.2.val) = inclusion (attach q)
  lower_eq : FB.lower = inclusion '' FA.lower
  upper_eq : FB.upper = inclusion ''
    (FA.upper \ (attach '' {q | ‖q.2.val.2.val‖ < 1})) ∪
      cells '' {q | q.2 ∈ FreeFace k}

def Layer.old {FA : Faces A} {FB : Faces B} {k n : ℕ} (D : Layer FA FB k n) : Set B :=
  range D.inclusion

def Layer.oldPull {FA : Faces A} {FB : Faces B} {k n : ℕ}
    (D : Layer FA FB k n) : C(D.old,A) :=
  ⟨D.inclusion_embedding.isEmbedding.toHomeomorph.symm,
    D.inclusion_embedding.isEmbedding.toHomeomorph.symm.continuous⟩

def Layer.cellHomology {FA : Faces A} {FB : Faces B} {k n : ℕ}
    (D : Layer FA FB k n) (j : Fin n) :
    integralRelativeHomology k (Foot k) →ₗ[ℤ] integralRelativeHomology k D.old :=
  integralRelativeHomologyMap k
    (D.cells.comp ⟨fun q => (j,q),continuous_const.prodMk continuous_id⟩)
    (by intro q hq; exact ⟨D.attach (j,⟨q,hq⟩),(D.seam (j,⟨q,hq⟩)).symm⟩)

structure Filtration (FX : Faces X) where
  initialFaces : Faces A
  middleFaces : Faces B
  two : ℕ
  three : ℕ
  twoLayer : Layer initialFaces middleFaces 2 two
  threeLayer : Layer middleFaces FX 3 three
  initialProduct : A ≃ₜ FX.lower × unitInterval
  initial_lower : ∀ x, x ∈ initialFaces.lower ↔ (initialProduct x).2 = 0
  initial_upper : ∀ x, x ∈ initialFaces.upper ↔ (initialProduct x).2 = 1
  initial_bottom : ∀ x, x ∈ initialFaces.lower →
    threeLayer.inclusion (twoLayer.inclusion x) = (initialProduct x).1.val

structure Homology {FX : Faces X} (D : Filtration (A := A) (B := B) FX) where
  orientationTwo : Fin D.two → Module.Basis (Fin 1) ℤ (integralRelativeHomology 2 (Foot 2))
  orientationThree : Fin D.three → Module.Basis (Fin 1) ℤ (integralRelativeHomology 3 (Foot 3))
  twoBasis : (Fin D.two → ℤ) ≃ₗ[ℤ] integralRelativeHomology 2 D.twoLayer.old
  threeBasis : (Fin D.three → ℤ) ≃ₗ[ℤ] integralRelativeHomology 3 D.threeLayer.old
  two_generator : ∀ j, twoBasis (Pi.single j 1) =
    D.twoLayer.cellHomology j (orientationTwo j 0)
  three_generator : ∀ j, threeBasis (Pi.single j 1) =
    D.threeLayer.cellHomology j (orientationThree j 0)

def incidence {FX : Faces X} {D : Filtration (A := A) (B := B) FX} (G : Homology D) :
    (Fin D.three → ℤ) →ₗ[ℤ] (Fin D.two → ℤ) :=
  G.twoBasis.symm.toLinearMap.comp ((integralAbsoluteToRelative 2 D.twoLayer.old).comp
    ((integralSingularHomologyMap 2 D.threeLayer.oldPull).comp
      ((integralRelativeConnecting 2 D.threeLayer.old).comp G.threeBasis.toLinearMap)))

def lowerToMiddle {FX : Faces X} (D : Filtration (A := A) (B := B) FX) :
    integralRelativeHomology 3 FX.lower →ₗ[ℤ] integralRelativeHomology 3 D.threeLayer.old :=
  integralRelativeHomologyMap 3 (ContinuousMap.id X) (by
    intro x hx
    rw [D.threeLayer.lower_eq] at hx
    obtain ⟨a,_,rfl⟩ := hx
    exact ⟨a,rfl⟩)

structure Classes {FX : Faces X} {D : Filtration (A := A) (B := B) FX} (G : Homology D) where
  map : LinearMap.ker (incidence G) →ₗ[ℤ] integralRelativeHomology 3 FX.lower
  square : ∀ c, lowerToMiddle D (map c) = G.threeBasis c.val
  faithful : Injective (lowerToMiddle D)

structure Marks {FX : Faces X} (D : Filtration (A := A) (B := B) FX) where
  ascending : Fin D.two → C(Sphere2 × Disk 2,D.middleFaces.upper)
  descending : Fin D.three → C(Sphere2 × Disk 2,D.middleFaces.upper)
  ascending_embedding : ∀ j, IsClosedEmbedding (ascending j)
  descending_embedding : ∀ j, IsClosedEmbedding (descending j)
  belt_eq : ∀ j s a, (ascending j (s,a)).val = D.twoLayer.cells (j,(a,sphereDisk s))
  foot_eq : ∀ j s a, (descending j (s,a)).val = D.threeLayer.attach (j,sphereFoot s a)

variable [ChartedSpace H X]

/-- An actual smooth collar, parametrized by its smooth closed four-face. -/
structure EndCollar (L : Type) [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
    (F : Set X) where
  face : C(L,X)
  embedding : IsClosedEmbedding face
  range_eq : range face = F
  smooth : ContMDiff (𝓡 4) Model ∞ face
  collar : OpenPartialHomeomorph X (L × EuclideanHalfSpace 1)
  zero_target : ∀ p, (p,collarZero) ∈ collar.target
  zero_eq : ∀ p, collar.symm (p,collarZero) = face p
  face_iff : ∀ x ∈ collar.source, x ∈ F ↔ (collar x).2.val 0 = 0
  forward_smooth : ContMDiffOn Model Model ∞ collar collar.source
  inverse_smooth : ContMDiffOn Model Model ∞ collar.symm collar.target

/-- The closed four-manifold parametrizing one regular level. -/
structure ClosedFour where
  carrier : Type
  topology : TopologicalSpace carrier
  charts : ChartedSpace (EuclideanSpace ℝ (Fin 4)) carrier
  compact : CompactSpace carrier
  hausdorff : T2Space carrier
  manifold : IsManifold (𝓡 4) ∞ carrier

attribute [instance] ClosedFour.topology ClosedFour.charts ClosedFour.compact
  ClosedFour.hausdorff ClosedFour.manifold

structure LevelCollar (height : C(X,ℝ)) (c : ℝ) where
  base : ClosedFour
  collar : OpenPartialHomeomorph X (base.carrier × ℝ)
  level_source : ∀ x, height x = c → x ∈ collar.source
  level_target : ∀ p, (p,c) ∈ collar.target
  height_eq : ∀ x ∈ collar.source, (collar x).2 = height x
  forward_smooth : ContMDiffOn Model ((𝓡 4).prod 𝓘(ℝ,ℝ)) ∞ collar collar.source
  inverse_smooth : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ,ℝ)) Model ∞ collar.symm collar.target

/-- Regular realizations have their own maps. In particular middle_start is
not equated to the characteristic inclusion threeLayer.inclusion. -/
structure Regular {FX : Faces X} (D : Filtration (A := A) (B := B) FX) where
  height : C(X,ℝ)
  smooth : ContMDiff Model 𝓘(ℝ,ℝ) ∞ height
  lower : ∀ x ∈ FX.lower, height x = 0
  upper : ∀ x ∈ FX.upper, height x = 1
  cuts : Fin 2 → ℝ
  cut_order : 0 < cuts 0 ∧ cuts 0 < cuts 1 ∧ cuts 1 < 1
  regular : ∀ i x, height x = cuts i → Surjective (mfderiv Model 𝓘(ℝ,ℝ) height x)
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

variable (A B X) (L U : Type) [TopologicalSpace L] [TopologicalSpace U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]

structure OneTriad where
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
    ContMDiff triadModel Model ∞
      (fun q : Handle 2 => filtration.threeLayer.inclusion (filtration.twoLayer.cells (j,q)))
  three_cells_smooth : ∀ j, letI := (threeSmooth j).charts;
    ContMDiff triadModel Model ∞ (fun q : Handle 3 => filtration.threeLayer.cells (j,q))
  two_cells_tangent : ∀ j, letI := (twoSmooth j).charts; ∀ q : Handle 2,
    Injective (mfderiv triadModel Model
      (fun q : Handle 2 => filtration.threeLayer.inclusion (filtration.twoLayer.cells (j,q))) q)
  three_cells_tangent : ∀ j, letI := (threeSmooth j).charts; ∀ q : Handle 3,
    Injective (mfderiv triadModel Model (fun q : Handle 3 => filtration.threeLayer.cells (j,q)) q)
  two_attach_smooth : ∀ j, letI := (twoSmooth j).charts;
    letI := (twoSmooth j).foot_collar.charts;
    ContMDiff (𝓡∂ 4) Model ∞
      (fun q : Foot 2 => (regular.initial (filtration.twoLayer.attach (j,q))).val)
  three_attach_smooth : ∀ j, letI := (threeSmooth j).charts;
    letI := (threeSmooth j).foot_collar.charts;
    ContMDiff (𝓡∂ 4) Model ∞
      (fun q : Foot 3 => (regular.middle (filtration.threeLayer.attach (j,q))).val)

variable {A B X L U}

def OneTriad.boundary (T : OneTriad A B X L U) := incidence T.homology

def OneTriad.handleToRelativeHomology (T : OneTriad A B X L U) := T.classes.map

def OneTriad.twoTrace (T : OneTriad A B X L U) (j : Fin T.filtration.two) : Set X :=
  range (fun q : Handle 2 => T.filtration.threeLayer.inclusion
    (T.filtration.twoLayer.cells (j,q)))

def OneTriad.threeTrace (T : OneTriad A B X L U) (j : Fin T.filtration.three) : Set X :=
  range (fun q : Handle 3 => T.filtration.threeLayer.cells (j,q))

theorem OneTriad.threeTrace_nonempty (T : OneTriad A B X L U) (j : Fin T.filtration.three) :
    (T.threeTrace j).Nonempty := ⟨_,(zeroDisk 3,zeroDisk 2),rfl⟩

structure CoefficientExport (T : OneTriad A B X L U) where
  map : (Fin T.filtration.three → ℤ) →ₗ[ℤ] (Fin T.filtration.two → ℤ)
  canonical : map = T.boundary

def canonicalExport (T : OneTriad A B X L U) : CoefficientExport T := ⟨T.boundary,rfl⟩

theorem model_dimension :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1)) = 5 := by simp

theorem predecessor_transport {FX : Faces X} {D : Filtration (A := A) (B := B) FX}
    (R : Regular D) (j : Fin D.three) (q : Handle 3)
    (hf : q ∈ Foot 3) (hg : q ∈ FreeFace 3) :
    (R.middle (D.threeLayer.attach (j,⟨q,hf⟩))).val ≠ D.threeLayer.cells (j,q) := by
  have hm := (R.middle_upper _).mp (D.threeLayer.attach_upper (j,⟨q,hf⟩))
  have ht : D.threeLayer.cells (j,q) ∈ FX.upper := by
    rw [D.threeLayer.upper_eq]
    exact Or.inr ⟨(j,q),hg,rfl⟩
  intro he
  have hh := R.upper _ ht
  rw [← he,hm] at hh
  linarith [R.cut_order.2.2]

end Poincare4D.TriadContractR3
