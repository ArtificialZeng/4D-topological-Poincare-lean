import BufferedFiniteIteration

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.BufferedFiniteCriticalAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open RegularCollarAttachment FiniteCommonCriticalAttachments ProtectedFiniteCriticalAttachments

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {s v a : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ s v N} {Y : Type} [TopologicalSpace Y]
  {e : Y≃ₜSublevelSpace g a}
namespace BufferedFiniteData
variable (D : BufferedFiniteData F a e)

theorem initial_bottomTrace : (D.stages 0 (Nat.zero_le _)).bottomTrace=
    collarTrace e D.finite.low_initial (range (bottom (U:Set P))) := rfl

theorem initial_topTrace : (D.stages 0 (Nat.zero_le _)).topTrace=
    collarTrace e D.finite.low_initial (range (top (U:Set P))) := rfl

theorem stages_succ_carrier (i : Fin D.pieces.n) :
    (D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).carrier=
      AdjunctionSpace (D.pieces.crossing i).scales.cut.inclusion (D.attachingAt i) := rfl

theorem attachingAt_original_point (i : Fin D.pieces.n) (q : (D.pieces.crossing i).scales.cut.face) :
    ((D.pieces.crossing i).beforeHomeo (D.before i) (D.attachingAt i q)).val=
      (D.pieces.crossing i).scales.cut.allCellMap q.val :=
  (D.pieces.crossing i).attaching_original_point (D.before i) q

theorem stage_seam (i : Fin D.pieces.n) (q : (D.pieces.crossing i).scales.cut.face) :
    adjunctionLower (i:=(D.pieces.crossing i).scales.cut.inclusion) (D.attachingAt i) (D.attachingAt i q)=
      adjunctionCell (D.pieces.crossing i).scales.cut.inclusion (D.attachingAt i)
        ((D.pieces.crossing i).scales.cut.inclusion q) :=
  (D.pieces.crossing i).model_seam (D.before i) q

theorem stages_succ_lower (i : Fin D.pieces.n) (x : (D.before i).carrier) :
    ((D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).homeo
      (adjunctionLower (D.attachingAt i) x))=
        (D.pieces.crossing i).homeo ((D.pieces.crossing i).scales.cut.lowerCopy
          ((D.pieces.crossing i).beforeHomeo (D.before i) x)) := rfl

theorem stages_succ_cell (i : Fin D.pieces.n) (q : (D.pieces.crossing i).scales.cut.cells) :
    ((D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).homeo
      (adjunctionCell (D.pieces.crossing i).scales.cut.inclusion (D.attachingAt i) q))=
        (D.pieces.crossing i).homeo ((D.pieces.crossing i).scales.cut.cellCopy q) := rfl

/-- The literal growing transition adds only successive original lower copies. -/
theorem lower_succ (i : Fin D.pieces.n) (x : Y) :
    D.lower (i.val+1) (Nat.succ_le_of_lt i.isLt) x=
      adjunctionLower (D.attachingAt i) (D.lower i.val i.isLt.le x) := rfl

/-- Whole old trace plus every NEW original endpoint cell, retaining the
already attached entire product collar at stage0. -/
theorem stages_succ_bottomTrace (i : Fin D.pieces.n) :
    (D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).bottomTrace=
      adjunctionLower (D.attachingAt i) '' (D.before i).bottomTrace ∪
        adjunctionCell (D.pieces.crossing i).scales.cut.inclusion (D.attachingAt i) ''
          {q | (D.pieces.crossing i).scales.cut.allCellMap q∈range (bottom (U:Set P))} := rfl

theorem stages_succ_topTrace (i : Fin D.pieces.n) :
    (D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).topTrace=
      adjunctionLower (D.attachingAt i) '' (D.before i).topTrace ∪
        adjunctionCell (D.pieces.crossing i).scales.cut.inclusion (D.attachingAt i) ''
          {q | (D.pieces.crossing i).scales.cut.allCellMap q∈range (top (U:Set P))} := rfl

theorem before_bottomTrace (i : Fin D.pieces.n) :
    (D.before i).bottomTrace=(D.stages i.val i.isLt.le).bottomTrace := rfl

theorem before_topTrace (i : Fin D.pieces.n) :
    (D.before i).topTrace=(D.stages i.val i.isLt.le).topTrace := rfl

/-- A genuine NEW FINAL-source point exists outside the entire literal old
transition image whenever the original lower level has a resident. The inverse
is only used to exhibit this point, never to define the transition. -/
theorem new_point (hsv : s≤v) (q : level g a) :
    ∃z : D.model, z∉range D.transition ∧ g (D.homeomorph z).val=s := by
  let p := D.collar.product.homeo (q,⟨s,D.finite.low_initial.le,le_rfl⟩)
  have hp : g p.val=s := D.collar.product.level_value _
  let y : SublevelSpace g v := ⟨p.val,by change g p.val≤v; rw [hp]; exact hsv⟩
  let z := D.homeomorph.symm y
  have hz : g (D.homeomorph z).val=s := by
    change g (D.homeomorph (D.homeomorph.symm y)).val=s
    rw [Homeomorph.apply_symm_apply]
    exact hp
  refine ⟨z,?_,hz⟩
  rintro ⟨x,hx⟩
  have hsle : s≤a := by
    rw [←hz,←hx,D.transition_point]
    exact (e x).property
  exact (not_le_of_gt D.finite.low_initial) hsle

/-- The literal old-source transition is a genuine CLOSED embedding, from
actual compact original lower sublevels and the actual realized topology. -/
theorem transition_closedEmbedding [T2Space P] (hc : IsCompact {x | g x≤a}) :
    Topology.IsClosedEmbedding D.transition := by
  let : CompactSpace (SublevelSpace g a) := isCompact_iff_compactSpace.mp hc
  let : CompactSpace Y := e.symm.compactSpace
  let : T2Space D.model := D.homeomorph.symm.t2Space
  exact D.transition_continuous.isClosedEmbedding D.transition_injective

end BufferedFiniteData
end Poincare4D.BufferedFiniteCriticalAttachments
