import NativeIntervalCompression

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.NativeSmoothEndCollar
open ProperCobordism
local notation "I4" => 𝓘(ℝ,Euclidean4)
abbrev endModel := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold I4 ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def cappedSubtype (U : Opens P) (u : U) :
    PartialDiffeomorph endModel endModel (CappedCylinder (U:Set P)) (P×unitInterval) ∞ :=
  DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (CappedBoundary.cappedOpen U)
    ⟨bottom (U:Set P) u.val⟩

@[simp] theorem cappedSubtype_target (U : Opens P) (u : U) :
    (cappedSubtype U u).target=CappedCylinder (U:Set P) := by
  change ((CappedBoundary.cappedOpen U).openPartialHomeomorphSubtypeCoe
    ⟨bottom (U:Set P) u.val⟩).target= (CappedBoundary.cappedOpen U : Set (P×unitInterval))
  exact TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target _ _

def bottomRawChart (U : Opens P) (u : U) (c : ℝ) (hc : 0<c) (hc1 : c<1) :
    PartialDiffeomorph endModel endModel (P×unitInterval) (CappedCylinder (U:Set P)) ∞ :=
  (DifferentialGeometry.Topology.PartialDiffeomorph.prod
    (Diffeomorph.refl I4 P ∞).toPartialDiffeomorph (timeCompression c hc hc1)).trans
      (cappedSubtype U u).symm

def topRawChart (U : Opens P) (u : U) (c : ℝ) (hc : 0<c) (hc1 : c<1) :
    PartialDiffeomorph endModel endModel (U×unitInterval) (CappedCylinder (U:Set P)) ∞ :=
  (DifferentialGeometry.Topology.PartialDiffeomorph.prod
    (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal U ⟨u⟩)
    ((timeCompression c hc hc1).trans
      DifferentialGeometry.Topology.Manifold.unitIntervalReflection.toPartialDiffeomorph)).trans
        (cappedSubtype U u).symm

theorem bottomRawChart_coordinates (U : Opens P) (u : U) (c : ℝ)
    (hc : 0<c) (hc1 : c<1) (q : P×unitInterval) :
    (bottomRawChart U u c hc hc1 q).val.1=q.1 ∧
      ((bottomRawChart U u c hc hc1 q).val.2:ℝ)=c*(q.2:ℝ) := by
  have hm : (q.1,compressedTime c hc hc1 q.2)∈(cappedSubtype U u).target := by
    rw [cappedSubtype_target]
    refine Or.inl ?_
    change c*(q.2:ℝ)<1
    exact (mul_le_of_le_one_right hc.le q.2.property.2).trans_lt hc1
  have heq : (bottomRawChart U u c hc hc1 q).val=
      (q.1,compressedTime c hc hc1 q.2) := (cappedSubtype U u).right_inv hm
  have hb := congrArg (fun z:P×unitInterval=>z.1) heq
  have ht := congrArg (fun z:P×unitInterval=>(z.2:ℝ)) heq
  exact ⟨hb,ht⟩

theorem topRawChart_coordinates (U : Opens P) (u : U) (c : ℝ)
    (hc : 0<c) (hc1 : c<1) (q : U×unitInterval) :
    (topRawChart U u c hc hc1 q).val.1=q.1.val ∧
      ((topRawChart U u c hc hc1 q).val.2:ℝ)=1-c*(q.2:ℝ) := by
  have hm : (q.1.val,unitInterval.symm (compressedTime c hc hc1 q.2))∈
      (cappedSubtype U u).target := by
    rw [cappedSubtype_target]
    exact Or.inr q.1.property
  have heq : (topRawChart U u c hc hc1 q).val=
      (q.1.val,unitInterval.symm (compressedTime c hc hc1 q.2)) :=
    (cappedSubtype U u).right_inv hm
  have hb := congrArg (fun z:P×unitInterval=>z.1) heq
  have ht := congrArg (fun z:P×unitInterval=>(z.2:ℝ)) heq
  exact ⟨hb,ht⟩

theorem bottomRawChart_source (U : Opens P) (u : U) (c : ℝ)
    (hc : 0<c) (hc1 : c<1) (q : P×unitInterval) :
    q∈(bottomRawChart U u c hc hc1).source ↔ (q.2:ℝ)<1 := by
  change ((True ∧ (q.2:ℝ)<1) ∧
    (q.1,compressedTime c hc hc1 q.2)∈(cappedSubtype U u).target) ↔ _
  rw [cappedSubtype_target]
  constructor
  · exact fun h => h.1.2
  · intro hs
    refine ⟨⟨trivial,hs⟩,Or.inl ?_⟩
    change c*(q.2:ℝ)<1
    exact (mul_le_of_le_one_right hc.le q.2.property.2).trans_lt hc1

theorem topRawChart_source (U : Opens P) (u : U) (c : ℝ)
    (hc : 0<c) (hc1 : c<1) (q : U×unitInterval) :
    q∈(topRawChart U u c hc hc1).source ↔ (q.2:ℝ)<1 := by
  change ((True ∧ ((q.2:ℝ)<1 ∧ True)) ∧
    (q.1.val,unitInterval.symm (compressedTime c hc hc1 q.2))∈(cappedSubtype U u).target) ↔ _
  rw [cappedSubtype_target]
  constructor
  · exact fun h => h.1.2.1
  · intro hs
    exact ⟨⟨trivial,hs,trivial⟩,Or.inr q.1.property⟩

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) M]
  [ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) N]

/-- Restrict a TRUE native partial diffeomorphism by an open target, keeping
its entire forward map and the actual inverse, without a global smoothness claim. -/
def restrictNativeTarget (A : PartialDiffeomorph endModel endModel M N ∞)
    (O : Set N) (hO : IsOpen O) : PartialDiffeomorph endModel endModel M N ∞ :=
  (DifferentialGeometry.Topology.PartialDiffeomorph.restrict A.symm O hO).symm

@[simp] theorem restrictNativeTarget_apply
    (A : PartialDiffeomorph endModel endModel M N ∞) (O : Set N) (hO : IsOpen O) (q : M) :
    restrictNativeTarget A O hO q=A q := rfl

@[simp] theorem restrictNativeTarget_source
    (A : PartialDiffeomorph endModel endModel M N ∞) (O : Set N) (hO : IsOpen O) (q : M) :
    q∈(restrictNativeTarget A O hO).source ↔ q∈A.source ∧ A q∈O := Iff.rfl

end Poincare4D.NativeSmoothEndCollar
