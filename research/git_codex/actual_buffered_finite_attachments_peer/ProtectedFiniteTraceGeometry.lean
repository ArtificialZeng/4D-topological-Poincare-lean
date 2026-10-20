import ProtectedFiniteSequence

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProtectedFiniteCriticalAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open FiniteCommonCriticalAttachments

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v a b d : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}
namespace ProtectedFiniteData
variable (D : ProtectedFiniteData F a b d)

/-- The prescribed-depth recursion attaches the SAME complete original cell
family, including endpoint strata, through the literal original seam map. -/
theorem stages_succ_carrier (i : Fin D.data.n) :
    (D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).carrier=
      AdjunctionSpace (D.data.crossing i).scales.cut.inclusion (D.attachingAt i) := rfl

theorem attachingAt_original_point (i : Fin D.data.n) (q : (D.data.crossing i).scales.cut.face) :
    ((D.data.crossing i).beforeHomeo (D.before i) (D.attachingAt i q)).val=
      (D.data.crossing i).scales.cut.allCellMap q.val :=
  (D.data.crossing i).attaching_original_point (D.before i) q

theorem stage_seam (i : Fin D.data.n) (q : (D.data.crossing i).scales.cut.face) :
    adjunctionLower (i:=(D.data.crossing i).scales.cut.inclusion) (D.attachingAt i) (D.attachingAt i q)=
      adjunctionCell (D.data.crossing i).scales.cut.inclusion (D.attachingAt i)
        ((D.data.crossing i).scales.cut.inclusion q) :=
  (D.data.crossing i).model_seam (D.before i) q

theorem stages_succ_lower (i : Fin D.data.n) (x : (D.before i).carrier) :
    ((D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).homeo
      (adjunctionLower (D.attachingAt i) x))=
        (D.data.crossing i).homeo ((D.data.crossing i).scales.cut.lowerCopy
          ((D.data.crossing i).beforeHomeo (D.before i) x)) := rfl

theorem stages_succ_cell (i : Fin D.data.n) (q : (D.data.crossing i).scales.cut.cells) :
    ((D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).homeo
      (adjunctionCell (D.data.crossing i).scales.cut.inclusion (D.attachingAt i) q))=
        (D.data.crossing i).homeo ((D.data.crossing i).scales.cut.cellCopy q) := rfl

/-- Real accumulated provenance: the previous trace plus EVERY original new
end cell, not a preimage invented from the desired realization. -/
theorem stages_succ_bottomTrace (i : Fin D.data.n) :
    (D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).bottomTrace=
      adjunctionLower (D.attachingAt i) '' (D.before i).bottomTrace ∪
        adjunctionCell (D.data.crossing i).scales.cut.inclusion (D.attachingAt i) ''
          {q | (D.data.crossing i).scales.cut.allCellMap q∈range (bottom (U:Set P))} := rfl

theorem stages_succ_topTrace (i : Fin D.data.n) :
    (D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).topTrace=
      adjunctionLower (D.attachingAt i) '' (D.before i).topTrace ∪
        adjunctionCell (D.data.crossing i).scales.cut.inclusion (D.attachingAt i) ''
          {q | (D.data.crossing i).scales.cut.allCellMap q∈range (top (U:Set P))} := rfl

theorem before_bottomTrace (i : Fin D.data.n) :
    (D.before i).bottomTrace=(D.stages i.val i.isLt.le).bottomTrace := rfl

theorem before_topTrace (i : Fin D.data.n) :
    (D.before i).topTrace=(D.stages i.val i.isLt.le).topTrace := rfl

theorem model_resident_from_original_upper (x : CappedCylinder (U:Set P)) (hx : g x≤b) :
    Nonempty D.model := ⟨D.homeomorph.symm ⟨x,hx⟩⟩

end ProtectedFiniteData
end Poincare4D.ProtectedFiniteCriticalAttachments
