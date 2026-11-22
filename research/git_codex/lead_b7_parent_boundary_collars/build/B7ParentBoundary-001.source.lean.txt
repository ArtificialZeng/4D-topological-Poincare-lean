import B7BBranchBoundary

/-! Boundary readout in the original embedded parent block. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.B7Parent
open FiniteBranchingPlumbingTower (LevelTree rootVertex rootVertex_unique)
open PlacementContractR3 (Stage Block blockIn blockBoundary physicalBoundary rootMark)
open SmoothStageLead
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (normalRadius)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (adjacent_block_equal_iff)

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m}

abbrev ParentBlock (s : SeamIndex Q m) := Block (Q.sign s.d s.parent)
abbrev ParentBoundary (s : SeamIndex Q m) := FiniteKinkBoundary.boundarySet (Q.sign s.d s.parent)

/-- The original parent block inclusion at the seam. -/
def parentIn (s : SeamIndex Q m) : C(ParentBlock s, Stage Q m) :=
  blockIn Q m s.d (le_of_lt s.hd) s.parent

def boundaryIn (s : SeamIndex Q m) : C(ParentBoundary s, Stage Q m) :=
  ⟨fun b => parentIn s b.val, (parentIn s).continuous.comp continuous_subtype_val⟩

theorem isEmbedding_parentIn (s : SeamIndex Q m) : IsEmbedding (parentIn s) :=
  isEmbedding_blockIn Q m s.d (le_of_lt s.hd) s.parent

theorem isEmbedding_boundaryIn (s : SeamIndex Q m) : IsEmbedding (boundaryIn s) :=
  (isEmbedding_parentIn s).comp IsEmbedding.subtypeVal

/-- Actual inclusion of the original full marked disk into the parent block. -/
def attach (s : SeamIndex Q m) (a : FiniteKinkPorts.OuterTorus s.count) : ParentBlock s :=
  CoreFramedTubeBridge.explicitAttachMap (Q.sign s.d s.parent) (fun _ => s.count) s.port a

theorem attach_mem_boundary (s : SeamIndex Q m) (a : FiniteKinkPorts.OuterTorus s.count) :
    attach s a ∈ ParentBoundary s :=
  ExplicitFiniteGeneratorTubes.tube_mem_boundary (Q.sign s.d s.parent) s.port _

theorem attach_strict_positive (s : SeamIndex Q m) (a : FiniteKinkPorts.OuterTorus s.count) :
    attach s a ∈ PlacementContract.positiveFace (Q.sign s.d s.parent) \
      PlacementContract.negativeFace (Q.sign s.d s.parent) :=
  ⟨B7A.explicit_positive (Q.sign s.d s.parent) (fun _ => s.count) s.port a,
    FiniteSpinesAssembly.actualMap_not_negative _ _⟩

theorem parentIn_attach (s : SeamIndex Q m) (a : FiniteKinkPorts.OuterTorus s.count) :
    parentIn s (attach s a) = s.childMark a :=
  (SSLeafCarrier.childMark_eq_parentMark Q m s a).symm

/-- Continuous lift of the actual nonpositive collar into the original parent block. -/
def parentLift (C : SeamCollar B s)
    (q : ↑(seamModel s.delta C.ε ∩ {q | q.1.im ≤ 0})) : ParentBlock s :=
  (C.parent q q.property.1 q.property.2).choose

theorem parentIn_parentLift (C : SeamCollar B s)
    (q : ↑(seamModel s.delta C.ε ∩ {q | q.1.im ≤ 0})) :
    parentIn s (parentLift C q) = C.Γ q :=
  (C.parent q q.property.1 q.property.2).choose_spec

theorem continuousOn_gamma (C : SeamCollar B s) :
    ContinuousOn C.Γ (seamModel s.delta C.ε) := by
  intro q hq
  have hwin : q ∈ phaseWindow q.1.re := by
    change |q.1.re - q.1.re| < 1 / 4
    norm_num
  have hopen : IsOpen (phaseWindow q.1.re) :=
    isOpen_lt ((Complex.continuous_re.comp continuous_fst).sub continuous_const).abs continuous_const
  have hc : ContinuousOn C.Γ (seamModel s.delta C.ε ∩ phaseWindow q.1.re) :=
    continuousOn_iff_continuous_domRestrict.mpr (C.emb _).continuous
  exact (hc q ⟨hq, hwin⟩).mono_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hwin)))

theorem continuous_parentLift (C : SeamCollar B s) : Continuous (parentLift C) := by
  apply (isEmbedding_parentIn s).continuous_iff.mpr
  have he : (parentIn s) ∘ parentLift C = fun q => C.Γ q.val :=
    funext (parentIn_parentLift C)
  rw [he]
  exact continuousOn_iff_continuous_domRestrict.mp
    ((continuousOn_gamma C).mono inter_subset_left)

/-- The parent block meets the collar exactly in its nonpositive half. -/
theorem gamma_mem_parent_iff (C : SeamCollar B s)
    {q : ℂ × ℂ} (hq : q ∈ seamModel s.delta C.ε) :
    C.Γ q ∈ range (parentIn s) ↔ q.1.im ≤ 0 := by
  refine ⟨fun hx => le_of_not_gt (fun ht => ?_), C.parent q hq⟩
  obtain ⟨p, hp⟩ := hx
  obtain ⟨o, _, ho⟩ := C.child q hq ht
  have he := congrArg Subtype.val (hp.trans ho)
  obtain ⟨a, ha, _⟩ := (adjacent_block_equal_iff Q s.d s.w p _).1 he
  have hy : C.Γ q ∈ closedSeam Q m s :=
    ⟨a, (parentIn_attach s a).symm.trans ((congrArg (parentIn s) ha).symm.trans hp)⟩
  exact ht.ne' (C.off_seams q hq (mem_iUnion.mpr ⟨s, hy⟩)).1

/-- The parent-side depth-zero disk reads as the literal original attaching map. -/
theorem parentLift_mark (C : SeamCollar B s)
    (q : ↑(seamModel s.delta C.ε ∩ {q | q.1.im ≤ 0}))
    (ht : q.val.1.im = 0) (hn : ‖q.val.2‖ ≤ s.delta) :
    ∃ a : FiniteKinkPorts.OuterTorus s.count,
      a.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm (q.val.1.re : loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / s.delta) • q.val.2 ∧ parentLift C q = attach s a := by
  obtain ⟨a, ha, hn', he⟩ := C.seam q q.property.1 ht hn
  exact ⟨a, ha, hn', (isEmbedding_parentIn s).injective
    ((parentIn_parentLift C q).trans (he.trans (parentIn_attach s a).symm))⟩

/-- The actual parent block boundary is exactly depth zero in the model, also beyond the rim. -/
theorem gamma_mem_parentBoundary_iff (C : SeamCollar B s)
    {q : ℂ × ℂ} (hq : q ∈ seamModel s.delta C.ε) :
    C.Γ q ∈ range (boundaryIn s) ↔ q.1.im = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    have hnp := (gamma_mem_parent_iff C hq).1 ⟨p.val, hp⟩
    apply le_antisymm hnp
    by_contra! ht
    have hb : C.Γ q ∈ blockBoundary Q m :=
      mem_iUnion.mpr ⟨⟨s.d, Nat.lt_succ_of_le (le_of_lt s.hd)⟩, mem_iUnion.mpr ⟨s.parent, p.val, p.property, hp⟩⟩
    have ho : C.Γ q ∉ PlacementContractR3.openSeams Q m := by
      intro ho
      exact ht.ne (C.off_seams q hq (SBA5.BaseR2.openSeams_subset_seams Q m ho)).1
    rcases (C.boundary q hq).1 ⟨hb, ho⟩ with hz | hpos
    · exact ht.ne hz.1
    · exact (not_le.mpr ht) hpos.1
  · intro ht
    by_cases hn : ‖q.2‖ ≤ s.delta
    · obtain ⟨a, _, _, he⟩ := C.seam q hq ht hn
      exact ⟨⟨attach s a, attach_mem_boundary s a⟩, (parentIn_attach s a).trans he.symm⟩
    · obtain ⟨p, hp⟩ := C.parent q hq ht.le
      have hb := (C.boundary q hq).2 (Or.inl ⟨ht, le_of_not_ge hn⟩)
      have hp' : p ∈ ParentBoundary s := by
        by_contra h
        exact interiorImage_not_physicalBoundary Q m s.d (le_of_lt s.hd) s.parent
          ⟨p, h, hp⟩ hb
      exact ⟨⟨p, hp'⟩, hp⟩

theorem parentLift_boundary_iff (C : SeamCollar B s)
    (q : ↑(seamModel s.delta C.ε ∩ {q | q.1.im ≤ 0})) :
    parentLift C q ∈ ParentBoundary s ↔ q.val.1.im = 0 := by
  have he : parentLift C q ∈ ParentBoundary s ↔ C.Γ q ∈ range (boundaryIn s) := by
    constructor
    · intro hp
      exact ⟨⟨parentLift C q, hp⟩, parentIn_parentLift C q⟩
    · rintro ⟨p, hp⟩
      have heq : parentLift C q = p.val := (isEmbedding_parentIn s).injective
        ((parentIn_parentLift C q).trans hp.symm)
      exact heq ▸ p.property
  exact he.trans (gamma_mem_parentBoundary_iff C q.property.1)

/-- In each actual open phase image the parent boundary has the exact zero-depth slice. -/
theorem phaseWindow_parentBoundary (C : SeamCollar B s) (t : ℝ) :
    range (boundaryIn s) ∩ (C.Γ '' (seamModel s.delta C.ε ∩ phaseWindow t)) =
      C.Γ '' (seamModel s.delta C.ε ∩ phaseWindow t ∩ {q | q.1.im = 0}) := by
  ext y
  constructor
  · rintro ⟨hp, q, hq, rfl⟩
    exact ⟨q, ⟨hq, (gamma_mem_parentBoundary_iff C hq.1).1 hp⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hz⟩, rfl⟩
    exact ⟨(gamma_mem_parentBoundary_iff C hq.1).2 hz, ⟨q, hq, rfl⟩⟩

end Poincare4D.B7Parent
