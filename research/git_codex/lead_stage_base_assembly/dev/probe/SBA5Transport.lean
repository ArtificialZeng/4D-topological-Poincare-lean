import SBaseChildOpen
import PCollStatements
import SSLeafCarrier

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.SBA5
open GlobalSelfPlumbing (Ambient normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage blockIn)
open SmoothStageLead
open ParentCollarLead

/-- A witness extracted from the literal frozen A4, with every conjunct retained. -/
structure ChildHalf {n : ℕ} (sign : Fin n → Bool) (δ : ℝ) where
  ε : ℝ
  ε_pos : 0 < ε
  ε_lt : ε < δ
  ε_small : ε < 1 / 16
  G : Ambient → SBase.Block sign
  coordinates : SBase.ChildCoordinates sign δ ε G
  emb : ∀ τ, IsOpenEmbedding (fun q : SBase.childPositive δ ε τ => G q)
  trace : SBase.ChildTrace sign δ ε G
  boundary : SBase.ChildBoundary sign δ ε G
  charts : ∀ τ θ, ∃ e : SBase.Chart sign,
    e.source = G '' (childPiece δ ε θ ∩ phaseWindow τ) ∧
    (∀ q ∈ childPiece δ ε θ ∩ phaseWindow τ,
      (e (G q)).val = !₂[δ - ‖q.2‖, q.1.re, q.1.im, argNear θ q.2]) ∧
    SBase.GoodChart sign e ∧
    ∀ c θ' η (e' : SBase.Chart sign), 0 < η → η < normalRadius →
      SBase.NormalChart sign c θ' η e' → Compat e e'

theorem childHalf_of_A4 (h : SBase.A4) {n : ℕ} (sign : Fin n → Bool)
    {δ : ℝ} (hδ : 0 < δ) : Nonempty (ChildHalf sign δ) := by
  obtain ⟨ε,hp,hl,hs,G,hc,he,ht,hb,hch⟩ := h n sign δ hδ
  exact ⟨⟨ε,hp,hl,hs,G,hc,he,ht,hb,hch⟩⟩

variable {T : LevelTree} {m : ℕ} (s : SeamIndex T m)
abbrev Parent := ParentCollar (T.sign s.d s.parent) s.port s.count
abbrev Child := ChildHalf (T.sign (s.d + 1) s.w) s.delta

def width (P : Parent s) (C : Child s) : ℝ := min P.ε C.ε

theorem width_pos (P : Parent s) (C : Child s) : 0 < width s P C :=
  lt_min P.ε_pos C.ε_pos

theorem width_lt (P : Parent s) (C : Child s) : width s P C < s.delta :=
  lt_of_le_of_lt (min_le_right _ _) C.ε_lt

/-- The literal adjacent-block gluing; the parent owns depth zero. -/
def glued (P : Parent s) (C : Child s) (q : Ambient) : Stage T m :=
  if q.1.im ≤ 0 then blockIn T m s.d (le_of_lt s.hd) s.parent (P.G q)
  else blockIn T m (s.d + 1) s.hd s.w (C.G q)

theorem model_parent (P : Parent s) (C : Child s) {q : Ambient}
    (hq : q ∈ seamModel s.delta (width s P C)) (hi : q.1.im ≤ 0) :
    q ∈ parentSide s.delta P.ε := by
  exact ⟨⟨lt_of_lt_of_le hq.1 (min_le_left _ _),
    lt_of_lt_of_le hq.2.1 (by dsimp [width]; linarith [min_le_left P.ε C.ε]), hq.2.2⟩,hi⟩

theorem model_child (P : Parent s) (C : Child s) {q : Ambient}
    (hq : q ∈ seamModel s.delta (width s P C)) (hi : 0 < q.1.im) :
    q ∈ SBase.childClosed s.delta C.ε := by
  refine ⟨le_of_lt hi, lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self _) hq.1) (min_le_right _ _), ?_⟩
  exact hq.2.2.resolve_left (not_le_of_gt hi)

theorem glued_parent (P : Parent s) (C : Child s) {q : Ambient} (hi : q.1.im ≤ 0) :
    glued s P C q ∈ range (blockIn T m s.d (le_of_lt s.hd) s.parent) := by
  exact ⟨P.G q, by simp [glued, hi]⟩

theorem glued_child (P : Parent s) (C : Child s) {q : Ambient}
    (hq : q ∈ seamModel s.delta (width s P C)) (hi : 0 < q.1.im) :
    ∃ o : FiniteKinkPorts.Outside s.count,
      ((o.1 : ℂ), (o.2 : ℂ)) = childCoord s.count s.twist s.delta q ∧
      glued s P C q = blockIn T m (s.d + 1) s.hd s.w
        (FiniteKinkPlumbing.outsideInclusion (T.sign (s.d + 1) s.w) o) := by
  obtain ⟨o,ho,hG⟩ := C.coordinates.1 q (model_child s P C hq hi)
  exact ⟨o,ho,by simp [glued,not_le_of_gt hi,hG]⟩

theorem glued_child_interior (P : Parent s) (C : Child s) {q : Ambient}
    (hq : q ∈ seamModel s.delta (width s P C)) (hi : 0 < q.1.im) (hz : ‖q.2‖ < s.delta) :
    ∃ h : childCoord s.count s.twist s.delta q ∈
        ThreeStageSmoothAtlas.blockSrc (none : Option (FiniteKinkPorts.Label s.count)),
      glued s P C q = stageBlockMap T m (s.d + 1) s.hd s.w none ⟨_,h⟩ := by
  obtain ⟨h,hG⟩ := C.coordinates.2 q (model_child s P C hq hi) hi hz
  exact ⟨h,by simp only [glued, if_neg (not_le_of_gt hi), hG, stageBlockMap]; rfl⟩

theorem glued_seam (P : Parent s) (C : Child s) {q : Ambient}
    (hq : q ∈ seamModel s.delta (width s P C)) (hi : q.1.im = 0) (hz : ‖q.2‖ ≤ s.delta) :
    ∃ a : FiniteKinkPorts.OuterTorus s.count,
      a.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm
        ((q.1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / s.delta) • q.2 ∧ glued s P C q = s.childMark a := by
  obtain ⟨a,ha,hz',hG⟩ := P.trace q (model_parent s P C hq (le_of_eq hi)) hi hz
  refine ⟨a,ha,hz',?_⟩
  rw [SSLeafCarrier.childMark_eq_parentMark T m]
  simp [glued, le_of_eq hi, SeamIndex.parentMark, hG]

theorem trace_agrees (P : Parent s) (C : Child s) {q : Ambient}
    (hq : q ∈ seamModel s.delta (width s P C)) (hi : q.1.im = 0) (hz : ‖q.2‖ ≤ s.delta) :
    blockIn T m s.d (le_of_lt s.hd) s.parent (P.G q) =
      blockIn T m (s.d+1) s.hd s.w (C.G q) := by
  have hc : q ∈ SBase.childClosed s.delta C.ε :=
    ⟨by rw [hi], by rw [hi]; exact C.ε_pos, hz⟩
  obtain ⟨a,ha,haz,hP⟩ := P.trace q (model_parent s P C hq (le_of_eq hi)) hi hz
  obtain ⟨b,hb,hbz,hC⟩ := C.trace q hc hi
  have hab : a = b := Prod.ext (ha.trans hb.symm) (Subtype.ext (haz.trans hbz.symm))
  subst b
  rw [hP,hC]
  exact (SSLeafCarrier.childMark_eq_parentMark T m s a).symm

end Poincare4D.SBA5
