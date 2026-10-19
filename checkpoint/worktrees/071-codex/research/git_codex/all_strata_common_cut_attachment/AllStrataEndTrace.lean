import AllStrataAdjunction

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.AllStrataCommonCut
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open HCCommonEndCutContract CommonEndCutProducer
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

def originalCenter (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    Index F c → CappedCylinder (U:Set P)
  | .inl p => p.val.val
  | .inr (.inl p) => bottom (U:Set P) p.val.val
  | .inr (.inr p) => top (U:Set P) p.val.val

def cellOrigin (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    (i : Index F c) → cellSpace F c i
  | .inl p => (origin (F.interior.k p.val) (5-F.interior.k p.val)).1
  | .inr (.inl p) => origin (F.bottom.k p.val) (4-F.bottom.k p.val)
  | .inr (.inr p) => origin (F.top.k p.val) (4-F.top.k p.val)

namespace CutFamily
variable (T : CutFamily F c ε)

theorem cellMap_origin (i : Index F c) :
    T.cellMap i (cellOrigin F c i) = originalCenter F c i := by
  rcases i with p | (p | p)
  · change closedHandle (F.interior.D p.val)
      (interiorParameters _ (origin _ _).1) = p.val.val
    rw [interiorParameters_origin, closedHandle_origin, F.interior.center]
  · change bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
      (parameters _ (origin _ _)) = bottom (U:Set P) p.val.val
    rw [parameters_origin]
    change bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
      ((origin _ _).1,0) = _
    rw [F.bottom.zero,closedHandle_origin,F.bottom.center]
  · change topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
      (parameters _ (origin _ _)) = top (U:Set P) p.val.val
    rw [parameters_origin]
    change topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
      ((origin _ _).1,0) = _
    rw [F.top.zero,closedHandle_origin,F.top.center]

theorem interior_cell_avoids_ends (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (q : cellSpace F c (.inl p)) :
    T.cellMap (.inl p) q ∉ range (bottom (U:Set P)) ∪ range (top (U:Set P)) := by
  have hi := F.interior.interior p.val _
    (closedHandle_mem_target (F.interior.D p.val) (T.reparam (.inl p) q))
  rw [← CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
  exact (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp hi

theorem bottom_cell_mem_bottom_iff (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (q : cellSpace F c (.inr (.inl p))) :
    T.cellMap (.inr (.inl p)) q ∈ range (bottom (U:Set P)) ↔ q.2=0 := by
  constructor
  · rintro ⟨x,hx⟩
    have ht := congrArg (fun z : CappedCylinder (U:Set P) => (z.val.2:ℝ)) hx
    change 0=(F.bottom.e p.val:ℝ)*((parameters (T.d (.inr (.inl p))) q).2:ℝ)/2 at ht
    have hz : (parameters (T.d (.inr (.inl p))) q).2=0 := by
      apply Subtype.ext
      change ((parameters (T.d (.inr (.inl p))) q).2:ℝ)=0
      have he:=F.bottom.positive p.val
      nlinarith
    exact (parameters_zero_time_iff _ q).mp hz
  · intro h
    have hz := (parameters_zero_time_iff (T.d (.inr (.inl p))) q).mpr h
    refine ⟨(closedHandle (F.bottom.D p.val)
      (parameters (T.d (.inr (.inl p))) q).1 : P), ?_⟩
    change bottom (U:Set P) _ = bottomHalf U _ _ _
    have he : parameters (T.d (.inr (.inl p))) q =
        ((parameters (T.d (.inr (.inl p))) q).1,0) := Prod.ext rfl hz
    dsimp only [reparam]
    rw [he,F.bottom.zero]

theorem top_cell_mem_top_iff (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (q : cellSpace F c (.inr (.inr p))) :
    T.cellMap (.inr (.inr p)) q ∈ range (top (U:Set P)) ↔ q.2=0 := by
  constructor
  · rintro ⟨x,hx⟩
    have ht := congrArg (fun z : CappedCylinder (U:Set P) => (z.val.2:ℝ)) hx
    change 1=1-(F.top.e p.val:ℝ)*((parameters (T.d (.inr (.inr p))) q).2:ℝ)/2 at ht
    have hz : (parameters (T.d (.inr (.inr p))) q).2=0 := by
      apply Subtype.ext
      change ((parameters (T.d (.inr (.inr p))) q).2:ℝ)=0
      have he:=F.top.positive p.val
      nlinarith
    exact (parameters_zero_time_iff _ q).mp hz
  · intro h
    have hz := (parameters_zero_time_iff (T.d (.inr (.inr p))) q).mpr h
    refine ⟨(closedHandle (F.top.D p.val)
      (parameters (T.d (.inr (.inr p))) q).1 : U), ?_⟩
    change top (U:Set P) _ = topHalf U _ _ _
    have he : parameters (T.d (.inr (.inr p))) q =
        ((parameters (T.d (.inr (.inr p))) q).1,0) := Prod.ext rfl hz
    dsimp only [reparam]
    rw [he,F.top.zero]

theorem bottom_cell_not_top (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (q : cellSpace F c (.inr (.inl p))) :
    T.cellMap (.inr (.inl p)) q ∉ range (top (U:Set P)) := by
  rintro ⟨x,hx⟩
  have ht := congrArg (fun z : CappedCylinder (U:Set P) => (z.val.2:ℝ)) hx
  change 1=(F.bottom.e p.val:ℝ)*((parameters (T.d (.inr (.inl p))) q).2:ℝ)/2 at ht
  have hb := mul_le_of_le_one_right (F.bottom.e p.val).property.1
    (parameters (T.d (.inr (.inl p))) q).2.property.2
  have he:=F.bottom.small p.val
  linarith

theorem top_cell_not_bottom (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (q : cellSpace F c (.inr (.inr p))) :
    T.cellMap (.inr (.inr p)) q ∉ range (bottom (U:Set P)) := by
  rintro ⟨x,hx⟩
  have ht := congrArg (fun z : CappedCylinder (U:Set P) => (z.val.2:ℝ)) hx
  change 0=1-(F.top.e p.val:ℝ)*((parameters (T.d (.inr (.inr p))) q).2:ℝ)/2 at ht
  have hb := mul_le_of_le_one_right (F.top.e p.val).property.1
    (parameters (T.d (.inr (.inr p))) q).2.property.2
  have he:=F.top.small p.val
  linarith

/-- The upper bottom trace contains the original lower bottom and the zero-time
faces of the actual bottom half-cells; neither other stratum contributes. -/
theorem unionHomeomorph_bottom_trace [T2Space P] (hg : Continuous g) (z : T.adjunction) :
    (T.unionHomeomorph hg z).val ∈ range (bottom (U:Set P)) ↔
      (∃x : T.lowerSet,x.val∈range (bottom (U:Set P)) ∧ z=T.lowerCopy x) ∨
      (∃p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c,
        ∃q : cellSpace F c (.inr (.inl p)),q.2=0 ∧ z=T.cellCopy ⟨.inr (.inl p),q⟩) := by
  rw [T.unionHomeomorph_trace]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨⟨i,q⟩,hq,hz⟩
    rcases i with p | (p | p)
    · exact False.elim (T.interior_cell_avoids_ends p q (Or.inl hq))
    · exact ⟨p,q,(T.bottom_cell_mem_bottom_iff p q).mp hq,hz⟩
    · exact False.elim (T.top_cell_not_bottom p q hq)
  · rintro ⟨p,q,hq,hz⟩
    exact ⟨⟨.inr (.inl p),q⟩,(T.bottom_cell_mem_bottom_iff p q).mpr hq,hz⟩

theorem unionHomeomorph_top_trace [T2Space P] (hg : Continuous g) (z : T.adjunction) :
    (T.unionHomeomorph hg z).val ∈ range (top (U:Set P)) ↔
      (∃x : T.lowerSet,x.val∈range (top (U:Set P)) ∧ z=T.lowerCopy x) ∨
      (∃p : TopAt (f₁:=f₁) (u:=u) (v:=v) c,
        ∃q : cellSpace F c (.inr (.inr p)),q.2=0 ∧ z=T.cellCopy ⟨.inr (.inr p),q⟩) := by
  rw [T.unionHomeomorph_trace]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨⟨i,q⟩,hq,hz⟩
    rcases i with p | (p | p)
    · exact False.elim (T.interior_cell_avoids_ends p q (Or.inr hq))
    · exact False.elim (T.bottom_cell_not_top p q hq)
    · exact ⟨p,q,(T.top_cell_mem_top_iff p q).mp hq,hz⟩
  · rintro ⟨p,q,hq,hz⟩
    exact ⟨⟨.inr (.inr p),q⟩,(T.top_cell_mem_top_iff p q).mpr hq,hz⟩

end CutFamily
#print axioms CutFamily.cellMap_origin
#print axioms CutFamily.interior_cell_avoids_ends
#print axioms CutFamily.bottom_cell_mem_bottom_iff
#print axioms CutFamily.top_cell_mem_top_iff
end Poincare4D.AllStrataCommonCut
