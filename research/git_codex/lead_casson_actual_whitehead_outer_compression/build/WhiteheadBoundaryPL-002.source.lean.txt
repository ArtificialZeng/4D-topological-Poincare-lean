import WhiteheadBoundaryGeometry
import DifferentialGeometry.Topology.PiecewiseLinear.ComponentComplex
import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
import DifferentialGeometry.Topology.LoopSpace.BasedNaturality
import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum
open Set Metric Topology DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

local instance (priority := 2000) {N : ℕ} : DecidableEq (EuclideanSpace ℝ (Fin N)) :=
  Classical.decEq _
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)

-- Source: DifferentialGeometry/Topology/PiecewiseLinear/MoiseChain.lean, Moise252.
-- Kept as a premise until the producer itself has a pinned, audited object.
open Classical in
def BoundaryLoop252 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (_ : Finite K.faces),
    IsCombinatorialManifoldWithBoundary 3 K → IsOrientable 3 K →
    ∀ c : ConnectedComponents (boundaryComplex 3 K).space,
    ∀ hsub : (connectedComponentComplex (boundaryComplex 3 K) c).space ⊆ K.space,
    ∀ γ : freeLoop (connectedComponentComplex (boundaryComplex 3 K) c).space,
      (∃ x : K.space, ((⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
        C((connectedComponentComplex (boundaryComplex 3 K) c).space, K.space)).comp γ).Homotopic
          (ContinuousMap.const _ x)) →
      ¬ (∃ x, γ.Homotopic (ContinuousMap.const _ x)) →
      ∃ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧
        Δ ⊆ K.space ∧
        Δ ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2 ∧
        ∃ hboundary : r '' stdSimplexBoundary 2 ⊆
            (connectedComponentComplex (boundaryComplex 3 K) c).space,
          ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
            C(r '' stdSimplexBoundary 2,
              (connectedComponentComplex (boundaryComplex 3 K) c).space)).Nullhomotopic

/-- The geometric input is a triangulation of the full literal exterior,
preserving the total boundary. The actual outer component is derived. -/
structure WhiteheadExteriorTriangulation (b : Bool) where
  N : ℕ
  K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))
  finite_faces : Finite K.faces
  manifold : IsCombinatorialManifoldWithBoundary 3 K
  orientable : IsOrientable 3 K
  homeo : K.space ≃ₜ prototypeExterior b
  boundary : ∀ x : K.space, (x : EuclideanSpace ℝ (Fin N)) ∈ (boundaryComplex 3 K).space ↔
    homeo x ∈ prototypeBoundaryFaces b

abbrev WhiteheadExteriorTriangulation.Bd {b : Bool} (T : WhiteheadExteriorTriangulation b) :=
  boundaryComplex 3 T.K

def WhiteheadExteriorTriangulation.markedComponent {b : Bool} (T : WhiteheadExteriorTriangulation b) :
    ConnectedComponents T.Bd.space :=
  ConnectedComponents.mk ⟨T.homeo.symm (actualOuterBase b), (T.boundary _).mpr (by
    rw [T.homeo.apply_symm_apply]
    exact Or.inl ((range_actualOuterBoundary b).subset (mem_range_self innerPeripheralPhaseBase)))⟩

abbrev WhiteheadExteriorTriangulation.Outer {b : Bool} (T : WhiteheadExteriorTriangulation b) :=
  (connectedComponentComplex T.Bd T.markedComponent).space

theorem WhiteheadExteriorTriangulation.outer_subset {b : Bool} (T : WhiteheadExteriorTriangulation b) :
    T.Outer ⊆ T.K.space := by
  change (connectedComponentComplex T.Bd T.markedComponent).space ⊆ T.K.space
  rw [connectedComponentComplex_space]
  rintro _ ⟨p, -, rfl⟩
  exact boundaryComplex_space_subset 3 T.K p.property

theorem WhiteheadExteriorTriangulation.outer_iff {b : Bool} (T : WhiteheadExteriorTriangulation b)
    (x : T.K.space) : (x : EuclideanSpace ℝ (Fin T.N)) ∈ T.Outer ↔ T.homeo x ∈ prototypeOuterFace b := by
  let Kbd : Set T.K.space := Subtype.val ⁻¹' T.Bd.space
  let x₀ := T.homeo.symm (actualOuterBase b)
  have hx₀ : x₀ ∈ Kbd := (T.boundary _).mpr (by
    dsimp [x₀]
    rw [T.homeo.apply_symm_apply]
    exact Or.inl ((range_actualOuterBoundary b).subset (mem_range_self innerPeripheralPhaseBase)))
  have hbd : T.homeo '' Kbd = prototypeBoundaryFaces b := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (T.boundary z).mp hz
    · intro hy
      exact ⟨T.homeo.symm y, (T.boundary _).mpr (by simpa using hy), T.homeo.apply_symm_apply y⟩
  have hcmp := T.homeo.image_connectedComponentIn hx₀
  rw [hbd, show T.homeo x₀ = actualOuterBase b from T.homeo.apply_symm_apply _,
    prototypeOuterFace_component] at hcmp
  have hmem : T.homeo x ∈ prototypeOuterFace b ↔ x ∈ connectedComponentIn Kbd x₀ := by
    rw [← hcmp]
    exact T.homeo.injective.mem_set_image
  rw [hmem]
  let val : T.K.space → EuclideanSpace ℝ (Fin T.N) := Subtype.val
  have himg : val '' Kbd = T.Bd.space := by
    refine subset_antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz) ?_
    intro y hy
    exact ⟨⟨y, boundaryComplex_space_subset 3 T.K hy⟩, hy, rfl⟩
  have hcomp : val '' connectedComponentIn Kbd x₀ = connectedComponentIn T.Bd.space (val x₀) := by
    refine subset_antisymm ?_ ?_
    · rw [← himg]
      exact continuous_subtype_val.continuousOn.image_connectedComponentIn_subset hx₀
    · let C := val ⁻¹' connectedComponentIn T.Bd.space (val x₀)
      have hC : val '' C = connectedComponentIn T.Bd.space (val x₀) :=
        image_preimage_eq_of_subset (by rw [← himg]; exact (connectedComponentIn_subset _ _).trans (image_subset_range _ _))
      have hpre : IsPreconnected C := IsInducing.subtypeVal.isPreconnected_image.mp
        (by rw [hC]; exact isPreconnected_connectedComponentIn)
      have hCsub : C ⊆ Kbd := fun z hz =>
        connectedComponentIn_subset T.Bd.space (val x₀) (show val z ∈ _ from hz)
      have hxC : x₀ ∈ C := mem_connectedComponentIn (show val x₀ ∈ T.Bd.space from hx₀)
      rw [← hC]
      exact image_mono (hpre.subset_connectedComponentIn hxC hCsub)
  have hequiv : val x ∈ connectedComponentIn T.Bd.space (val x₀) ↔
      x ∈ connectedComponentIn Kbd x₀ := by
    rw [← hcomp]
    exact Subtype.val_injective.mem_set_image
  rw [← hequiv]
  change (x : EuclideanSpace ℝ (Fin T.N)) ∈
    (connectedComponentComplex T.Bd (ConnectedComponents.mk ⟨(x₀ : EuclideanSpace ℝ (Fin T.N)), hx₀⟩)).space ↔ _
  rw [connectedComponentComplex_mk, restrict_connectedComponentIn_space]

def WhiteheadExteriorTriangulation.outerMark {b : Bool} (T : WhiteheadExteriorTriangulation b) :
    OuterPhases ≃ₜ T.Outer := by
  let f : OuterPhases → T.Outer := fun q => ⟨T.homeo.symm (actualOuterBoundary b q),
    (T.outer_iff _).mpr (by rw [T.homeo.apply_symm_apply, ← range_actualOuterBoundary]; exact mem_range_self _)⟩
  have hf : Continuous f := (continuous_subtype_val.comp
    (T.homeo.symm.continuous.comp (actualOuterBoundary b).continuous)).subtype_mk _
  apply hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro a c hac
    apply actualOuterBoundary_injective b
    exact T.homeo.symm.injective (Subtype.ext (congrArg (Subtype.val : T.Outer → EuclideanSpace ℝ (Fin T.N)) hac))
  · intro y
    let k : T.K.space := ⟨y, T.outer_subset y.property⟩
    obtain ⟨q, hq⟩ := (range_actualOuterBoundary b).superset ((T.outer_iff k).mp y.property)
    exact ⟨q, Subtype.ext (congrArg (Subtype.val : T.K.space → EuclideanSpace ℝ (Fin T.N))
      ((congrArg T.homeo.symm hq).trans (T.homeo.symm_apply_apply k)))⟩

theorem WhiteheadExteriorTriangulation.outerMark_read {b : Bool} (T : WhiteheadExteriorTriangulation b)
    (q : OuterPhases) : T.homeo ⟨T.outerMark q, T.outer_subset (T.outerMark q).property⟩ =
      actualOuterBoundary b q := T.homeo.apply_symm_apply _

def outerBoundaryLoopClass (γ : freeLoop OuterPhases) : FundamentalGroup OuterPhases (γ 0) :=
  FundamentalGroup.fromPath ⟦circleToPath (⟨γ, rfl⟩ : basedCircleLoop (γ 0))⟧

def parentDiskInclusion (b : Bool) : C(prototypeExterior b, Parameters) := ⟨Subtype.val, continuous_subtype_val⟩

/-- A PL disk in the relative presentation, with the full boundary incidence
and both original winding readings retained in the literal parent. -/
def IsActualOuterCompression (b : Bool) (T : WhiteheadExteriorTriangulation b)
    (d : C(closedDisk, prototypeExterior b)) : Prop :=
  IsEmbedding ((parentDiskInclusion b).comp d) ∧
  (∀ z : closedDisk, d z ∈ prototypeBoundaryFaces b ↔ ‖(z : ℂ)‖ = 1) ∧
  (∀ z : closedDisk, d z ∈ prototypeOuterFace b ↔ ‖(z : ℂ)‖ = 1) ∧
  (∀ z : closedDisk, (d z).val ∉ range (signedTubeParam₀ b)) ∧
  IsPLBall 2 (Subtype.val '' (T.homeo ⁻¹' range d)) ∧
  ∃ γ : freeLoop OuterPhases, Function.Injective γ ∧
    (actualOuterBoundary b).comp γ = diskTrace d ∧
    firstPhaseWind (γ 0) (outerBoundaryLoopClass γ) = 1 ∧
    secondPhaseWind (γ 0) (outerBoundaryLoopClass γ) ≠ 1

end Poincare4D.ActualDesignDatum
