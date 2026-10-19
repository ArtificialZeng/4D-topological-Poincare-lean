import CommonFiniteSequence

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteCommonCriticalAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}
namespace CommonFiniteData
variable (D : CommonFiniteData F a b)

/-- One literal full original sigma-adjunction at each finite stage. Actual
regular gaps retain the carrier; new cell copies are added only by attachment. -/
def stages (k : ℕ) : (hk : k≤D.n)→CommonStage U g a (D.gapStart ⟨k,Nat.lt_succ_of_le hk⟩) :=
  Nat.rec (motive := fun k => (hk : k≤D.n)→CommonStage U g a (D.gapStart ⟨k,Nat.lt_succ_of_le hk⟩))
    (fun _ => (CommonStage.initial U g a).recast D.gapStart_zero.symm)
    (fun k ih hk =>
      let i : Fin D.n := ⟨k,by omega⟩
      let prev := ih (by omega)
      let before := (prev.transport (D.gap i.castSucc)).recast (D.gapEnd_castSucc i)
      ((D.crossing i).attach before).recast (D.gapStart_succ i).symm) k

def before (i : Fin D.n) : CommonStage U g a (D.crossing i).lowerCut :=
  ((D.stages i.val i.isLt.le).transport (D.gap i.castSucc)).recast (D.gapEnd_castSucc i)

def attachingAt (i : Fin D.n) : (D.crossing i).scales.cut.face→(D.before i).carrier :=
  (D.crossing i).attaching (D.before i)

theorem attachingAt_original_point (i : Fin D.n) (q : (D.crossing i).scales.cut.face) :
    ((D.crossing i).beforeHomeo (D.before i) (D.attachingAt i q)).val=
      (D.crossing i).scales.cut.allCellMap q.val :=
  (D.crossing i).attaching_original_point (D.before i) q

/-- The successor carrier really is the original full attaching quotient,
including all interior and both endpoint strata at that value. -/
theorem stages_succ_carrier (i : Fin D.n) :
    (D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).carrier=
      AdjunctionSpace (D.crossing i).scales.cut.inclusion (D.attachingAt i) := rfl

theorem stage_seam (i : Fin D.n) (q : (D.crossing i).scales.cut.face) :
    adjunctionLower (i:=(D.crossing i).scales.cut.inclusion) (D.attachingAt i) (D.attachingAt i q)=
      adjunctionCell (D.crossing i).scales.cut.inclusion (D.attachingAt i)
        ((D.crossing i).scales.cut.inclusion q) :=
  ((D.crossing i).model_seam (D.before i) q)

theorem stages_succ_lower (i : Fin D.n) (x : (D.before i).carrier) :
    ((D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).homeo
      (adjunctionLower (D.attachingAt i) x))=
        (D.crossing i).homeo ((D.crossing i).scales.cut.lowerCopy
          ((D.crossing i).beforeHomeo (D.before i) x)) := rfl

theorem stages_succ_cell (i : Fin D.n) (q : (D.crossing i).scales.cut.cells) :
    ((D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).homeo
      (adjunctionCell (D.crossing i).scales.cut.inclusion (D.attachingAt i) q))=
        (D.crossing i).homeo ((D.crossing i).scales.cut.cellCopy q) := rfl

/-- Actual recursive end provenance. The old-stage term is retained and every
original new end cell is added at EACH value, with no interior-only shortcut. -/
theorem stages_succ_bottomTrace (i : Fin D.n) :
    (D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).bottomTrace=
      adjunctionLower (D.attachingAt i) '' (D.before i).bottomTrace ∪
        adjunctionCell (D.crossing i).scales.cut.inclusion (D.attachingAt i) ''
          {q | (D.crossing i).scales.cut.allCellMap q∈range (bottom (U:Set P))} := rfl

theorem stages_succ_topTrace (i : Fin D.n) :
    (D.stages (i.val+1) (Nat.succ_le_of_lt i.isLt)).topTrace=
      adjunctionLower (D.attachingAt i) '' (D.before i).topTrace ∪
        adjunctionCell (D.crossing i).scales.cut.inclusion (D.attachingAt i) ''
          {q | (D.crossing i).scales.cut.allCellMap q∈range (top (U:Set P))} := rfl

/-- Genuine regular gaps do not change previously accumulated provenance. -/
theorem before_bottomTrace (i : Fin D.n) :
    (D.before i).bottomTrace=(D.stages i.val i.isLt.le).bottomTrace := rfl

theorem before_topTrace (i : Fin D.n) :
    (D.before i).topTrace=(D.stages i.val i.isLt.le).topTrace := rfl

def terminal : CommonStage U g a b :=
  ((D.stages D.n le_rfl).transport (D.gap (Fin.last D.n))).recast D.gapEnd_last
abbrev model := D.terminal.carrier

def homeomorph : D.model≃ₜSublevelSpace g b := D.terminal.homeo
def originalLower : SublevelSpace g a→D.model := D.terminal.base
abbrev bottomTrace : Set D.model := D.terminal.bottomTrace
abbrev topTrace : Set D.model := D.terminal.topTrace

theorem homeomorph_ends (z : D.model) :
    ((D.homeomorph z).val∈range (bottom (U:Set P)) ↔ z∈D.bottomTrace) ∧
    ((D.homeomorph z).val∈range (top (U:Set P)) ↔ z∈D.topTrace) := D.terminal.ends z

theorem deep_fixed (x : SublevelSpace g a) (hx : g x.val≤D.terminal.depth) :
    (D.homeomorph (D.originalLower x)).val=x.val := D.terminal.deep_fixed x hx

theorem inverse_deep (y : SublevelSpace g b) (hy : g y.val≤D.terminal.depth) :
    ∃hx : g y.val≤a, D.homeomorph.symm y=D.originalLower ⟨y.val,hx⟩ := by
  have hx : g y.val≤a := hy.trans D.terminal.depth_lt.le
  refine ⟨hx,?_⟩
  apply D.homeomorph.injective
  rw [Homeomorph.apply_symm_apply]
  exact (Subtype.ext (D.deep_fixed ⟨y.val,hx⟩ hy)).symm

theorem model_nonempty_iff : Nonempty D.model ↔ Nonempty (SublevelSpace g b) := D.terminal.nonempty_iff

theorem model_resident_from_original_upper (x : CappedCylinder (U:Set P)) (hx : g x≤b) :
    Nonempty D.model := ⟨D.homeomorph.symm ⟨x,hx⟩⟩

theorem model_of_no_values (h : D.n=0) : D.model=SublevelSpace g a := by
  unfold model terminal
  change (D.stages D.n le_rfl).carrier=_
  have hz (k : ℕ) (hk : k≤D.n) (he : k=0) : (D.stages k hk).carrier=SublevelSpace g a := by
    subst k
    rfl
  exact hz _ _ h
end CommonFiniteData
end Poincare4D.FiniteCommonCriticalAttachments
