import SBA5Injectivity
import PCollStatementsR2
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.SBA5.R2
open GlobalSelfPlumbing (Ambient normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage blockIn)
open SmoothStageLead ParentCollarLead
variable {T : LevelTree} {m : ℕ} (s : SeamIndex T m)
abbrev Parent := ParentCollarR2 (T.sign s.d s.parent) s.port s.count
abbrev Child := ChildHalf (T.sign (s.d+1) s.w) s.delta

structure Halves where
  P : Parent s
  C : Child s
  width_le : P.ε ≤ C.ε

theorem halves_of_leaves (h4 : SBase.A4) (h2 : pcollA2TargetR2) : Nonempty (Halves s) := by
  obtain ⟨C⟩ := childHalf_of_A4 h4 (T.sign (s.d+1) s.w) (ExplicitFiniteGeneratorTubes.radius_pos _ _)
  obtain ⟨P,hP⟩ := h2 _ (T.sign s.d s.parent) s.port s.count C.ε C.ε_pos
  exact ⟨⟨P,C,hP⟩⟩

def glued (H : Halves s) (q : Ambient) : Stage T m :=
  if q.1.im ≤ 0 then blockIn T m s.d (le_of_lt s.hd) s.parent (H.P.G q)
  else blockIn T m (s.d+1) s.hd s.w (H.C.G q)

theorem model_child (H : Halves s) {q : Ambient}
    (hq : q ∈ seamModel s.delta H.P.ε) (hi : 0 < q.1.im) :
    q ∈ SBase.childClosed s.delta H.C.ε :=
  ⟨hi.le,lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self _) hq.1) H.width_le,
    hq.2.2.resolve_left (not_le_of_gt hi)⟩

theorem glued_parent_eq (H : Halves s) {q : Ambient} (hi : q.1.im ≤ 0) :
    glued s H q = blockIn T m s.d (le_of_lt s.hd) s.parent (H.P.G q) := by simp [glued,hi]

theorem glued_parent (H : Halves s) {q : Ambient} (hi : q.1.im ≤ 0) :
    glued s H q ∈ range (blockIn T m s.d (le_of_lt s.hd) s.parent) :=
  ⟨_,(glued_parent_eq s H hi).symm⟩

theorem glued_child (H : Halves s) {q : Ambient}
    (hq : q ∈ seamModel s.delta H.P.ε) (hi : 0 < q.1.im) :
    ∃ o : FiniteKinkPorts.Outside s.count,
      ((o.1 : ℂ),(o.2 : ℂ)) = childCoord s.count s.twist s.delta q ∧
      glued s H q = blockIn T m (s.d+1) s.hd s.w
        (FiniteKinkPlumbing.outsideInclusion (T.sign (s.d+1) s.w) o) := by
  obtain ⟨o,ho,hG⟩ := H.C.coordinates.1 q (model_child s H hq hi)
  exact ⟨o,ho,by simp [glued,not_le_of_gt hi,hG]⟩

theorem glued_child_interior (H : Halves s) {q : Ambient}
    (hq : q ∈ seamModel s.delta H.P.ε) (hi : 0 < q.1.im) (hz : ‖q.2‖ < s.delta) :
    ∃ h : childCoord s.count s.twist s.delta q ∈
      ThreeStageSmoothAtlas.blockSrc (none : Option (FiniteKinkPorts.Label s.count)),
      glued s H q = stageBlockMap T m (s.d+1) s.hd s.w none ⟨_,h⟩ := by
  obtain ⟨h,hG⟩ := H.C.coordinates.2 q (model_child s H hq hi) hi hz
  exact ⟨h,by simp only [glued,ite_eq_right (not_le_of_gt hi),hG,stageBlockMap]; rfl⟩

theorem glued_seam (H : Halves s) {q : Ambient}
    (hq : q ∈ seamModel s.delta H.P.ε) (hi : q.1.im = 0) (hz : ‖q.2‖ ≤ s.delta) :
    ∃ a : FiniteKinkPorts.OuterTorus s.count,
      a.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm
        ((q.1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / s.delta) • q.2 ∧ glued s H q = s.childMark a := by
  obtain ⟨a,ha,hz',hG⟩ := H.P.trace q ⟨hq,le_of_eq hi⟩ hi hz
  refine ⟨a,ha,hz',?_⟩
  rw [SSLeafCarrier.childMark_eq_parentMark T m]
  simp [glued,le_of_eq hi,SeamIndex.parentMark,hG]

theorem glued_periodic (H : Halves s) {q : Ambient}
    (hq : q ∈ seamModel s.delta H.P.ε) : glued s H (q.1+1,q.2) = glued s H q := by
  by_cases hi : q.1.im ≤ 0
  · have hp := H.P.periodic q ⟨hq,hi⟩
    simpa [glued,hi] using congrArg (blockIn T m s.d (le_of_lt s.hd) s.parent) hp
  · have hc := child_periodic _ H.C (model_child s H hq (lt_of_not_ge hi))
    simpa [glued,hi] using congrArg (blockIn T m (s.d+1) s.hd s.w) hc

theorem cross_ne (H : Halves s) {q q' : Ambient}
    (hq' : q' ∈ seamModel s.delta H.P.ε) (hi : q.1.im ≤ 0) (hi' : 0 < q'.1.im) :
    glued s H q ≠ glued s H q' := by
  intro he
  have hh := congrArg Subtype.val he
  simp only [glued,ite_eq_left hi,ite_eq_right (not_le_of_gt hi')] at hh
  obtain ⟨a,_,hC⟩ := (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff
    T s.d s.w (H.P.G q) (H.C.G q')).mp hh
  exact child_ne_mark _ H.C (model_child s H hq' hi') hi' a hC

theorem glued_inj (H : Halves s) {q q' : Ambient}
    (hq : q ∈ seamModel s.delta H.P.ε) (hq' : q' ∈ seamModel s.delta H.P.ε)
    (he : glued s H q = glued s H q') :
    q'.2 = q.2 ∧ q'.1.im = q.1.im ∧ ∃ z : ℤ, q'.1.re = q.1.re + z := by
  by_cases hi : q.1.im ≤ 0
  · by_cases hi' : q'.1.im ≤ 0
    · apply H.P.inj q ⟨hq,hi⟩ q' ⟨hq',hi'⟩
      apply blockIn_injective T m s.d (le_of_lt s.hd) s.parent
      simpa [glued,hi,hi'] using he
    · exact False.elim (cross_ne s H hq' hi (lt_of_not_ge hi') he)
  · by_cases hi' : q'.1.im ≤ 0
    · exact False.elim (cross_ne s H hq hi' (lt_of_not_ge hi) he.symm)
    · apply child_inj_mod _ (ExplicitFiniteGeneratorTubes.radius_pos _ _) H.C
        (model_child s H hq (lt_of_not_ge hi)) (model_child s H hq' (lt_of_not_ge hi'))
      apply blockIn_injective T m (s.d+1) s.hd s.w
      simpa [glued,hi,hi'] using he

theorem parentPiece_nonpos (H : Halves s) {q : Ambient} (hq : q ∈ parentPiece s.delta H.P.ε) :
    q.1.im ≤ 0 := by
  rcases hq.1.2.2 with hi | hz
  · exact hi
  · rcases hq.2 with hi | hz'
    · exact hi.le
    · exact False.elim (not_lt_of_ge hz hz')

structure ParentCharts (H : Halves s) where
  chart : ℝ → OpenPartialHomeomorph (Stage T m) H4
  source : ∀ τ, (chart τ).source = glued s H '' (parentPiece s.delta H.P.ε ∩ phaseWindow τ)
  apply : ∀ τ, ∀ q ∈ parentPiece s.delta H.P.ε ∩ phaseWindow τ,
    (chart τ (glued s H q)).val = !₂[-q.1.im,q.1.re,q.2.re,q.2.im]

theorem parentCharts_of_plug (H : Halves s) (hplug : pcollParentHalfTargetR2) :
    Nonempty (ParentCharts s H) := by
  obtain ⟨_,_,hch⟩ := hplug T m s H.P
  choose e hsrc happ using hch
  refine ⟨⟨e,?_,?_⟩⟩
  · intro τ
    rw [hsrc τ]
    apply image_congr
    intro q hq
    exact (glued_parent_eq s H (parentPiece_nonpos s H hq.1)).symm
  · intro τ q hq
    rw [glued_parent_eq s H (parentPiece_nonpos s H hq.1)]
    exact happ τ q hq
end Poincare4D.SBA5.R2
