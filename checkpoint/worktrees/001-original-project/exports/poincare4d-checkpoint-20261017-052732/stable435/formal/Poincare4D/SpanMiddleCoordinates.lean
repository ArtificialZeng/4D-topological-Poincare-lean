import Poincare4D.SpanHeightCover
import Mathlib.Analysis.Convex.PathConnected

/-! Coordinates on the actual overlap of the two height stars. Both
attaching maps may be noninjective: the middle cylinder avoids both seams.
The interval and the overlap carry their actual subspace topologies. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.SpanMiddleCoordinates
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open SpanOpenCover

abbrev MiddleTime := {t : I | (1 : ℝ) / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3}

theorem isOpen_middleTime :
    IsOpen {t : I | (1 : ℝ) / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3} :=
  (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

instance middleTimePathConnected : PathConnectedSpace MiddleTime := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  change IsPathConnected (((↑) : I → ℝ) ⁻¹' Ioo ((1 : ℝ) / 3) (2 / 3))
  apply ((convex_Ioo ((1 : ℝ) / 3) (2 / 3)).isPathConnected
    ⟨1 / 2, by norm_num⟩).preimage_coe
  intro t ht
  constructor <;> linarith [ht.1, ht.2]

variable {A B P : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P]

def zeroSection (a : A) : A × I := (a, 0)

omit [TopologicalSpace A] in
theorem range_zeroSection : range (zeroSection (A := A)) = {p : A × I | p.2 = 0} := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro hp
    exact ⟨p.1, Prod.ext rfl hp.symm⟩

theorem isClosed_range_zeroSection : IsClosed (range (zeroSection (A := A))) := by
  rw [range_zeroSection]
  exact isClosed_eq continuous_snd continuous_const

def middleToAway (p : A × MiddleTime) : AdjunctionOffTrace.CellAway (zeroSection (A := A)) :=
  ⟨(p.1, p.2.val), by
    rintro ⟨a, ha⟩
    have ht : (0 : I) = p.2.val := congrArg Prod.snd ha
    have hr := congrArg Subtype.val ht
    have hp := p.2.property.1
    change (0 : ℝ) = (p.2.val : ℝ) at hr
    linarith⟩

theorem isOpenEmbedding_middleToAway : IsOpenEmbedding (middleToAway (A := A)) := by
  apply IsOpenEmbedding.of_comp (middleToAway (A := A))
    isClosed_range_zeroSection.isOpen_compl.isOpenEmbedding_subtypeVal
  exact IsOpenEmbedding.id.prodMap isOpen_middleTime.isOpenEmbedding_subtypeVal

variable (i : C(A, B)) (f : C(A, P))

def middleCylinderMap (p : A × MiddleTime) : MappingCylinder i :=
  mappingCylinderProduct i (p.1, p.2.val)

theorem isOpenEmbedding_middleCylinderMap : IsOpenEmbedding (middleCylinderMap i) :=
  (Away.isOpenEmbedding_cellAwayMap (zeroSection (A := A)) i
    isClosed_range_zeroSection).comp isOpenEmbedding_middleToAway

def middleToLow (p : A × MiddleTime) : Low i :=
  ⟨middleCylinderMap i p, p.2.property.2⟩

theorem isOpenEmbedding_middleToLow : IsOpenEmbedding (middleToLow i) := by
  apply IsOpenEmbedding.of_comp (middleToLow i) (isOpen_low i).isOpenEmbedding_subtypeVal
  exact isOpenEmbedding_middleCylinderMap i

def middleMap (p : A × MiddleTime) : Span i f :=
  cell i f (mappingCylinderProduct i (p.1, p.2.val))

theorem middleMap_product (a : A) (t : MiddleTime) :
    middleMap i f (a, t) = cell i f (mappingCylinderProduct i (a, t.val)) := rfl

theorem height_middleMap (p : A × MiddleTime) : height i f (middleMap i f p) = p.2.val := rfl

theorem isOpenEmbedding_middleMap : IsOpenEmbedding (middleMap i f) :=
  (isOpenEmbedding_lowMap i f).comp (isOpenEmbedding_middleToLow i)

theorem middleMap_mem_intersection (p : A × MiddleTime) :
    middleMap i f p ∈ parentRegion i f ∩ childRegion i f := p.2.property

theorem range_middleMap : range (middleMap i f) = parentRegion i f ∩ childRegion i f := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact middleMap_mem_intersection i f p
  · intro hz
    induction z using Quot.ind with
    | mk z =>
      cases z with
      | inl x =>
        induction x using Quot.ind with
        | mk x =>
          cases x with
          | inl p => exact ⟨(p.1, ⟨p.2, hz⟩), rfl⟩
          | inr b =>
            have hh : (1 : ℝ) / 3 < 0 := hz.1
            norm_num at hh
      | inr p =>
        have hh : (1 : ℝ) < 2 / 3 := hz.2
        norm_num at hh

def middleToRegion (p : A × MiddleTime) : ↥(parentRegion i f ∩ childRegion i f) :=
  ⟨middleMap i f p, middleMap_mem_intersection i f p⟩

theorem isOpenEmbedding_middleToRegion : IsOpenEmbedding (middleToRegion i f) := by
  apply IsOpenEmbedding.of_comp (middleToRegion i f)
    ((isOpen_parentRegion i f).inter (isOpen_childRegion i f)).isOpenEmbedding_subtypeVal
  exact isOpenEmbedding_middleMap i f

theorem surjective_middleToRegion : Surjective (middleToRegion i f) := by
  intro x
  obtain ⟨p, hp⟩ : x.val ∈ range (middleMap i f) := by
    rw [range_middleMap]
    exact x.property
  exact ⟨p, Subtype.ext hp⟩

def middleHomeomorph : (A × MiddleTime) ≃ₜ ↥(parentRegion i f ∩ childRegion i f) :=
  (Equiv.ofBijective (middleToRegion i f)
    ⟨(isOpenEmbedding_middleToRegion i f).injective, surjective_middleToRegion i f⟩).toHomeomorphOfContinuousOpen
      (isOpenEmbedding_middleToRegion i f).continuous
      (isOpenEmbedding_middleToRegion i f).isOpenMap

theorem middleHomeomorph_apply (p : A × MiddleTime) :
    (middleHomeomorph i f p).val = middleMap i f p := rfl

theorem pathConnected_intersection [PathConnectedSpace A] :
    PathConnectedSpace ↥(parentRegion i f ∩ childRegion i f) :=
  (middleHomeomorph i f).pathConnectedSpace

end Poincare4D.SpanMiddleCoordinates
