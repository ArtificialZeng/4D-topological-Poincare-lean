import Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps

/-! Literal finite corrected windows on an arbitrary LevelTree. The recursive
carrier is an adjunction of actual child windows to the original parent. Only
the terminal level has zero-kink caps. Standard coordinates are proved later;
they are not a field of the recursive construction. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization.ArbitraryTree.Windows
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge
open FiniteBranchingPlumbingTower
open ArbitraryFinite (Filled CompactHandle finitePair finitePair_outer parentIn outerIn)

/-- Construction data only: no embedding or standardness field. -/
structure Piece {n : ℕ} (sign : Fin n → Bool) where
  Carrier : Type
  [topology : TopologicalSpace Carrier]
  parent : C(FiniteKinkPlumbing.Space sign,Carrier)
attribute [instance] Piece.topology

namespace Piece
variable {n : ℕ} {sign : Fin n → Bool}

def mark (W : Piece sign) : C(FiniteKinkPorts.OuterTorus n,W.Carrier) :=
  W.parent.comp ⟨FiniteCorrectedOuterMark.correctedMark sign,
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark sign).continuous⟩

def familyMark (count : Fin n → ℕ) (childSign : ∀ k,Fin (count k) → Bool)
    (W : ∀ k,Piece (childSign k)) :
    FiniteKinkMarkedAttachment.Trace count → Σ k,(W k).Carrier :=
  fun a => ⟨a.1,(W a.1).mark a.2⟩

/-- Literal quotient, with the original complete explicit parent attachments. -/
def join (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k,Fin (count k) → Bool) (W : ∀ k,Piece (childSign k)) : Piece sign where
  Carrier := AdjunctionSpace (familyMark count childSign W)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))
  parent := ⟨adjunctionLower (i := familyMark count childSign W)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count)),
    continuous_adjunctionLower _ _⟩

def childIn (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k,Fin (count k) → Bool) (W : ∀ k,Piece (childSign k)) (k : Fin n) :
    C((W k).Carrier,(join sign count childSign W).Carrier) :=
  ⟨fun x => adjunctionCell (familyMark count childSign W)
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count)) ⟨k,x⟩,
    (continuous_adjunctionCell _ _).comp continuous_sigmaMk⟩

/-- An output of an induction, not a premise of the window definition. -/
abbrev Collapse (W : Piece sign) :=
  {H : W.Carrier ≃ₜ Filled sign // ∀ p,H (W.parent p) = parentIn sign p}

private def familyHomeomorph (count : Fin n → ℕ) (childSign : ∀ k,Fin (count k) → Bool)
    (W : ∀ k,Piece (childSign k)) (H : ∀ k,Collapse (W k)) :
    (Σ k,(W k).Carrier) ≃ₜ CassonGeneralConsumer.FilledFamily childSign where
  toFun x := ⟨x.1,(H x.1).val x.2⟩
  invFun x := ⟨x.1,(H x.1).val.symm x.2⟩
  left_inv := by rintro ⟨k,x⟩; exact congrArg (Sigma.mk k) ((H k).val.symm_apply_apply x)
  right_inv := by rintro ⟨k,x⟩; exact congrArg (Sigma.mk k) ((H k).val.apply_symm_apply x)
  continuous_toFun := continuous_sigma fun k => continuous_sigmaMk.comp (H k).val.continuous
  continuous_invFun := continuous_sigma fun k => continuous_sigmaMk.comp (H k).val.symm.continuous

/-- Replace the actual child windows inside the literal quotient. -/
def joinCollapse (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k,Fin (count k) → Bool) (W : ∀ k,Piece (childSign k))
    (H : ∀ k,Collapse (W k)) : Collapse (join sign count childSign W) := by
  let e : (join sign count childSign W).Carrier ≃ₜ
      CassonMarkedFamily.Arbitrary.CappedChildrenSource sign count childSign :=
    adjunctionHomeomorph (familyMark count childSign W)
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))
      (CassonGeneralConsumer.filledFamilyMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))
      (Equiv.refl _) (familyHomeomorph count childSign W H) (Homeomorph.refl _)
      (by
        rintro ⟨k,a⟩
        exact congrArg (Sigma.mk k)
          ((H k).property (FiniteCorrectedOuterMark.correctedMark (childSign k) a)))
      (fun _ => rfl)
  refine ⟨e.trans (CassonMarkedFamily.Arbitrary.markedCappedChildrenReplacement
    sign count childSign),?_⟩
  intro p
  rfl

/-- Pointwise compatibility with each complete child, not only its marking. -/
theorem joinCollapse_child (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k,Fin (count k) → Bool) (W : ∀ k,Piece (childSign k))
    (H : ∀ k,Collapse (W k)) (k : Fin n) (x : (W k).Carrier) :
    (joinCollapse sign count childSign W H).val (childIn sign count childSign W k x) =
      childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
        ⟨k,CassonMarkedFamily.Arbitrary.childReplacement (childSign k) ((H k).val x)⟩ := rfl
end Piece

/-- The actual global successor selected by the existing tree incidence. -/
def childVertex (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : Fin (T.kinkCount d v)) :
    Vertex T (d+1) := (T.children d).symm ⟨v,k⟩

def piece (T : LevelTree) : (height d : ℕ) → (v : Vertex T d) → Piece (T.sign d v)
  | 0,d,v => { Carrier := Filled (T.sign d v), parent := parentIn (T.sign d v) }
  | h+1,d,v => Piece.join (T.sign d v)
    (fun k => T.kinkCount (d+1) (childVertex T d v k))
    (fun k => T.sign (d+1) (childVertex T d v k))
    (fun k => piece T h (d+1) (childVertex T d v k))

abbrev Window (T : LevelTree) (height d : ℕ) (v : Vertex T d) :=
  (piece T height d v).Carrier

def parentInclusion (T : LevelTree) (height d : ℕ) (v : Vertex T d) :
    C(FiniteKinkPlumbing.Space (T.sign d v),Window T height d v) :=
  (piece T height d v).parent

def outerMark (T : LevelTree) (height d : ℕ) (v : Vertex T d) :
    C(FiniteKinkPorts.OuterTorus (T.kinkCount d v),Window T height d v) :=
  (piece T height d v).mark

def childInclusion (T : LevelTree) (height d : ℕ) (v : Vertex T d)
    (k : Fin (T.kinkCount d v)) :
    C(Window T height (d+1) (childVertex T d v k),Window T (height+1) d v) :=
  Piece.childIn (T.sign d v)
    (fun k => T.kinkCount (d+1) (childVertex T d v k))
    (fun k => T.sign (d+1) (childVertex T d v k))
    (fun k => piece T height (d+1) (childVertex T d v k)) k

/-- All standardness here is proved from the actual finite-pair theorem. -/
def collapse (T : LevelTree) : (height d : ℕ) → (v : Vertex T d) → Piece.Collapse (piece T height d v)
  | 0,_d,_v => ⟨Homeomorph.refl _,fun _ => rfl⟩
  | h+1,d,v => Piece.joinCollapse (T.sign d v)
    (fun k => T.kinkCount (d+1) (childVertex T d v k))
    (fun k => T.sign (d+1) (childVertex T d v k))
    (fun k => piece T h (d+1) (childVertex T d v k))
    (fun k => collapse T h (d+1) (childVertex T d v k))

def coordinates (T : LevelTree) (height d : ℕ) (v : Vertex T d) :
    Window T height d v ≃ₜ CompactHandle (T.kinkCount d v) :=
  (collapse T height d v).val.trans (finitePair (T.sign d v))

theorem coordinates_parent (T : LevelTree) (height d : ℕ) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    coordinates T height d v (parentInclusion T height d v p) = block (T.sign d v) p :=
  congrArg (finitePair (T.sign d v)) ((collapse T height d v).property p)

theorem coordinates_outer (T : LevelTree) (height d : ℕ) (v : Vertex T d)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount d v)) :
    coordinates T height d v (outerMark T height d v a) =
      (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2) := by
  change coordinates T height d v (parentInclusion T height d v
    (FiniteCorrectedOuterMark.correctedMark (T.sign d v) a)) = _
  rw [coordinates_parent,block_outer]

theorem coordinates_child (T : LevelTree) (height d : ℕ) (v : Vertex T d)
    (k : Fin (T.kinkCount d v)) (x : Window T height (d+1) (childVertex T d v k)) :
    coordinates T (height+1) d v (childInclusion T height d v k x) =
      cap (T.sign d v) k (T.kinkCount (d+1) (childVertex T d v k))
        (coordinates T height (d+1) (childVertex T d v k) x) := by
  change finitePair (T.sign d v) ((collapse T (height+1) d v).val
    (childInclusion T height d v k x)) = _
  have hc := Piece.joinCollapse_child (T.sign d v)
    (fun k => T.kinkCount (d+1) (childVertex T d v k))
    (fun k => T.sign (d+1) (childVertex T d v k))
    (fun k => piece T height (d+1) (childVertex T d v k))
    (fun k => collapse T height (d+1) (childVertex T d v k)) k x
  change (collapse T (height+1) d v).val (childInclusion T height d v k x) = _ at hc
  rw [hc]
  rfl


/-- A literal earlier original block, identified by a finite chain of native
child inclusions. Its original global node and source type remain indices. -/
inductive Occurrence (T : LevelTree) :
    (height d : ℕ) → Vertex T d → (e : ℕ) → Vertex T e → Type where
  | root (height d : ℕ) (v : Vertex T d) : Occurrence T height d v d v
  | child {height d : ℕ} {v : Vertex T d} {e : ℕ} {w : Vertex T e}
      (k : Fin (T.kinkCount d v))
      (a : Occurrence T height (d+1) (childVertex T d v k) e w) :
      Occurrence T (height+1) d v e w

variable {T : LevelTree} {height d e : ℕ} {v : Vertex T d} {w : Vertex T e}

/-- The actual composition of quotient inclusions of the original block. -/
def occurrenceIn (a : Occurrence T height d v e w) :
    C(FiniteKinkPlumbing.Space (T.sign e w),Window T height d v) := by
  induction a with
  | root height d v => exact parentInclusion T height d v
  | @child height d v e w k a ih => exact (childInclusion T height d v k).comp ih

/-- Its placement is composed only from the already proved actual cap maps. -/
def occurrencePlacement (a : Occurrence T height d v e w) :
    C(CompactHandle (T.kinkCount e w),CompactHandle (T.kinkCount d v)) := by
  induction a with
  | root => exact ContinuousMap.id _
  | @child height d v e w k a ih =>
    exact (cap (T.sign d v) k (T.kinkCount (d+1) (childVertex T d v k))).comp ih

theorem isClosedEmbedding_occurrencePlacement (a : Occurrence T height d v e w) :
    IsClosedEmbedding (occurrencePlacement a) := by
  induction a with
  | root => exact (Homeomorph.refl _).isClosedEmbedding
  | @child height d v e w k a ih => exact (isClosedEmbedding_cap _ _ _).comp ih

/-- Every point of every earlier original block has its exact original placement. -/
theorem coordinates_occurrence (a : Occurrence T height d v e w)
    (p : FiniteKinkPlumbing.Space (T.sign e w)) :
    coordinates T height d v (occurrenceIn a p) =
      occurrencePlacement a (block (T.sign e w) p) := by
  induction a with
  | root height d v => exact coordinates_parent T height d v p
  | @child height d v e w k a ih =>
    change coordinates T (height+1) d v (childInclusion T height d v k (occurrenceIn a p)) = _
    rw [coordinates_child,ih]
    rfl

theorem isClosedEmbedding_occurrenceIn (a : Occurrence T height d v e w) :
    IsClosedEmbedding (occurrenceIn a) := by
  have he : (occurrenceIn a : _ → _) = (coordinates T height d v).symm ∘
      occurrencePlacement a ∘ block (T.sign e w) := by
    funext p
    exact (coordinates T height d v).injective (by
      rw [coordinates_occurrence]
      exact ((coordinates T height d v).apply_symm_apply _).symm)
  rw [he]
  exact (coordinates T height d v).symm.isClosedEmbedding.comp
    ((isClosedEmbedding_occurrencePlacement a).comp (isClosedEmbedding_block _))

/-- Increase the terminal depth while retaining the exact same earlier block. -/
def Occurrence.extend (a : Occurrence T height d v e w) :
    Occurrence T (height+1) d v e w := by
  induction a with
  | root height d v => exact .root (height+1) d v
  | @child height d v e w k a ih => exact .child k ih

theorem occurrencePlacement_extend (a : Occurrence T height d v e w) :
    occurrencePlacement a.extend = occurrencePlacement a := by
  induction a with
  | root => rfl
  | @child height d v e w k a ih =>
    change (cap (T.sign d v) k _).comp (occurrencePlacement a.extend) =
      (cap (T.sign d v) k _).comp (occurrencePlacement a)
    rw [ih]

/-- Exact same-prefix commutation, retaining all points, not only traces. -/
theorem same_prefix_coordinates (a : Occurrence T height d v e w)
    (p : FiniteKinkPlumbing.Space (T.sign e w)) :
    coordinates T (height+1) d v (occurrenceIn a.extend p) =
      coordinates T height d v (occurrenceIn a p) := by
  rw [coordinates_occurrence,coordinates_occurrence,occurrencePlacement_extend]

/-- Relative expansion between two capped windows, not an unfilled tower step. -/
def expansion (T : LevelTree) (height d : ℕ) (v : Vertex T d) :
    Window T height d v ≃ₜ Window T (height+1) d v :=
  (coordinates T height d v).trans (coordinates T (height+1) d v).symm

theorem expansion_occurrence (a : Occurrence T height d v e w)
    (p : FiniteKinkPlumbing.Space (T.sign e w)) :
    expansion T height d v (occurrenceIn a p) = occurrenceIn a.extend p := by
  apply (coordinates T (height+1) d v).injective
  change coordinates T (height+1) d v ((coordinates T (height+1) d v).symm
    (coordinates T height d v (occurrenceIn a p))) = _
  rw [Homeomorph.apply_symm_apply]
  exact (same_prefix_coordinates a p).symm

theorem expansion_outer (T : LevelTree) (height d : ℕ) (v : Vertex T d)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount d v)) :
    expansion T height d v (outerMark T height d v a) = outerMark T (height+1) d v a := by
  apply (coordinates T (height+1) d v).injective
  change coordinates T (height+1) d v ((coordinates T (height+1) d v).symm
    (coordinates T height d v (outerMark T height d v a))) = _
  rw [Homeomorph.apply_symm_apply,coordinates_outer,coordinates_outer]

end Poincare4D.CassonDesignRealization.ArbitraryTree.Windows
