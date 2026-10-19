import Poincare4D.NextCoreRetraction

/-!
Actual finite single-kink core towers, built by recursive adjunctions. The raw
stage package stores only topological data and an embedded terminal core.
Retractions, homotopies, and successor nullity are constructed afterwards.
These compact core stages are not asserted to form an open-embedding system.
-/

noncomputable section

namespace Poincare4D.FiniteKinkCoreTower

open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open ActualKinkLoop

variable (d : CoreData)

section Gluing

variable {X : Type} [TopologicalSpace X] (j : C(d.Image, X))

abbrev Next := AdjunctionSpace d.childBoundary (j.comp d.boundaryLoop)

def lower : C(X, Next d j) :=
  ⟨adjunctionLower (j.comp d.boundaryLoop),
    continuous_adjunctionLower d.childBoundary (j.comp d.boundaryLoop)⟩

def child : C(d.Image, Next d j) :=
  ⟨adjunctionCell d.childBoundary (j.comp d.boundaryLoop),
    continuous_adjunctionCell d.childBoundary (j.comp d.boundaryLoop)⟩

variable (r : C(X, d.Image)) (hr : ∀ x, r (j x) = x)

private def collapseRep : d.Image ⊕ X → d.Next :=
  Sum.elim (NextCoreRetraction.childInclusion d) (d.oldInclusion ∘ r)

include hr in
private theorem collapseRep_rel (x y : d.Image ⊕ X)
    (h : adjunctionRel d.childBoundary (j.comp d.boundaryLoop) x y) :
    collapseRep d r x = collapseRep d r y := by
  rcases h with ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · change NextCoreRetraction.childInclusion d (d.childBoundary s) =
      d.oldInclusion (r (j (d.boundaryLoop s)))
    rw [hr]
    exact adjunction_coherence d.childBoundary d.boundaryLoop s
  · change d.oldInclusion (r (j (d.boundaryLoop s))) =
      NextCoreRetraction.childInclusion d (d.childBoundary s)
    rw [hr]
    exact (adjunction_coherence d.childBoundary d.boundaryLoop s).symm

/-- The actual quotient map reducing the old parent to its terminal core. -/
def collapse : C(Next d j, d.Next) :=
  ⟨Quot.lift (collapseRep d r) (collapseRep_rel d j r hr),
    continuous_adjunction_lift d.childBoundary (j.comp d.boundaryLoop)
      (collapseRep_rel d j r hr)
      (Continuous.sumElim (NextCoreRetraction.childInclusion d).continuous
        (d.oldInclusion.continuous.comp r.continuous))⟩

@[simp] theorem collapse_child (x : d.Image) :
    collapse d j r hr (child d j x) = NextCoreRetraction.childInclusion d x := rfl

@[simp] theorem collapse_lower (x : X) :
    collapse d j r hr (lower d j x) = d.oldInclusion (r x) := rfl

private def expandRep : d.Image ⊕ d.Image → Next d j :=
  Sum.elim (child d j) (lower d j ∘ j)

private theorem expandRep_rel (x y : d.Image ⊕ d.Image)
    (h : adjunctionRel d.childBoundary d.boundaryLoop x y) :
    expandRep d j x = expandRep d j y := by
  rcases h with ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact adjunction_coherence d.childBoundary (j.comp d.boundaryLoop) s
  · exact (adjunction_coherence d.childBoundary (j.comp d.boundaryLoop) s).symm

/-- The actual quotient map inserting the old terminal core into the parent. -/
def expand : C(d.Next, Next d j) :=
  ⟨Quot.lift (expandRep d j) (expandRep_rel d j),
    continuous_adjunction_lift d.childBoundary d.boundaryLoop (expandRep_rel d j)
      (Continuous.sumElim (child d j).continuous ((lower d j).continuous.comp j.continuous))⟩

@[simp] theorem expand_child (x : d.Image) :
    expand d j (NextCoreRetraction.childInclusion d x) = child d j x := rfl

@[simp] theorem expand_old (x : d.Image) :
    expand d j (d.oldInclusion x) = lower d j (j x) := rfl

variable (H : (ContinuousMap.id X).Homotopy (j.comp r))
    (hfix : ∀ t x, H (t, j x) = j x)

private def parentHomotopyRep (t : I) : d.Image ⊕ X → Next d j :=
  Sum.elim (child d j) (fun x => lower d j (H (t, x)))

include hfix in
private theorem parentHomotopyRep_rel (t : I) (x y : d.Image ⊕ X)
    (h : adjunctionRel d.childBoundary (j.comp d.boundaryLoop) x y) :
    parentHomotopyRep d j r H t x = parentHomotopyRep d j r H t y := by
  rcases h with ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · change child d j (d.childBoundary s) = lower d j (H (t, j (d.boundaryLoop s)))
    rw [hfix]
    exact adjunction_coherence d.childBoundary (j.comp d.boundaryLoop) s
  · change lower d j (H (t, j (d.boundaryLoop s))) = child d j (d.childBoundary s)
    rw [hfix]
    exact (adjunction_coherence d.childBoundary (j.comp d.boundaryLoop) s).symm

private def parentHomotopyFun (p : I × Next d j) : Next d j :=
  Quot.lift (parentHomotopyRep d j r H p.1) (parentHomotopyRep_rel d j r H hfix p.1) p.2

private theorem parentHomotopyFun_continuous : Continuous (parentHomotopyFun d j r H hfix) := by
  apply (isQuotientMap_adjunctionMk d.childBoundary (j.comp d.boundaryLoop)).continuous_lift_prod_right
  have heq : (fun p : I × (d.Image ⊕ X) => parentHomotopyFun d j r H hfix
      (p.1, adjunctionMk d.childBoundary (j.comp d.boundaryLoop) p.2)) =
      (Sum.elim (fun p : I × d.Image => child d j p.2)
        (fun p : I × X => lower d j (H p))) ∘
        (Homeomorph.prodSumDistrib (X := I) (Y := d.Image) (Z := X)) := by
    funext p
    rcases p with ⟨t, x | x⟩ <;> rfl
  rw [heq]
  exact (Continuous.sumElim ((child d j).continuous.comp continuous_snd)
    ((lower d j).continuous.comp H.continuous)).comp Homeomorph.prodSumDistrib.continuous

/-- Extend the actual parent homotopy to the adjunction, fixing the child. -/
def parentHomotopy : (ContinuousMap.id (Next d j)).Homotopy
    ((expand d j).comp (collapse d j r hr)) where
  toFun := parentHomotopyFun d j r H hfix
  continuous_toFun := parentHomotopyFun_continuous d j r H hfix
  map_zero_left := by
    apply Quot.ind
    intro x
    cases x with
    | inl x => rfl
    | inr x =>
      change lower d j (H (0, x)) = lower d j x
      rw [H.apply_zero]
      rfl
  map_one_left := by
    apply Quot.ind
    intro x
    cases x with
    | inl x => rfl
    | inr x =>
      change lower d j (H (1, x)) = lower d j (j (r x))
      rw [H.apply_one]
      rfl

@[simp] theorem parentHomotopy_child (t : I) (x : d.Image) :
    parentHomotopy d j r hr H hfix (t, child d j x) = child d j x := rfl

include r hr H hfix in
/-- A derived relative gluing step: an actual parent retraction yields an
actual retraction and child-fixed homotopy after the actual child attachment. -/
theorem exists_next_retraction :
    ∃ R : C(Next d j, d.Image), (∀ x, R (child d j x) = x) ∧
      ∃ G : (ContinuousMap.id (Next d j)).Homotopy ((child d j).comp R),
        ∀ t x, G (t, child d j x) = child d j x := by
  let R := (NextCoreRetraction.retraction d).comp (collapse d j r hr)
  let G₂ : ((expand d j).comp (collapse d j r hr)).Homotopy ((child d j).comp R) :=
    ((ContinuousMap.Homotopy.refl (expand d j)).comp
      ((NextCoreRetraction.homotopy d).compContinuousMap (collapse d j r hr))).cast
        rfl (by ext y; rfl)
  have hG₂ (t : I) (x : d.Image) : G₂ (t, child d j x) = child d j x := by
    change expand d j (NextCoreRetraction.homotopy d
      (t, collapse d j r hr (child d j x))) = child d j x
    rw [collapse_child, NextCoreRetraction.homotopy_child, expand_child]
  let G := (parentHomotopy d j r hr H hfix).trans G₂
  refine ⟨R, fun x => NextCoreRetraction.retraction_child d x, G, ?_⟩
  intro t x
  dsimp only [G]
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact parentHomotopy_child d j r hr H hfix _ x
  · exact hG₂ _ x

include r hr H hfix in
/-- The actual successor inclusion of the whole parent is nullhomotopic. -/
theorem lower_nullhomotopic : (lower d j).Nullhomotopic := by
  obtain ⟨y, hy⟩ := ((KinkCoreCircle.oldInclusion_nullhomotopic d).comp_left r).comp_right (expand d j)
  refine ⟨y, ?_⟩
  have hparent := (parentHomotopy d j r hr H hfix).compContinuousMap (lower d j)
  exact (show (lower d j).Homotopic
    ((expand d j).comp (d.oldInclusion.comp r)) from ⟨hparent⟩).trans hy

end Gluing

/-- Raw actual stage data. Retractions, homotopy types, and nullity are
deliberately absent: the recursive gluing proofs below derive them. -/
structure RawStage where
  space : Type
  [topology : TopologicalSpace space]
  [compact : CompactSpace space]
  [hausdorff : T2Space space]
  terminal : C(d.Image, space)
  terminal_closed : IsClosedEmbedding terminal

attribute [instance] RawStage.topology RawStage.compact RawStage.hausdorff

instance : CoeSort (RawStage d) Type := ⟨RawStage.space⟩

def initial : RawStage d where
  space := d.Image
  terminal := ContinuousMap.id _
  terminal_closed := IsClosedEmbedding.id

def next (s : RawStage d) : RawStage d := by
  let φ := s.terminal.comp d.boundaryLoop
  have hφ := s.terminal_closed.comp d.boundaryLoop_isClosedEmbedding
  let Y := AdjunctionSpace d.childBoundary φ
  let : T2Space Y := Manifold.Attachment.adjunction_t2Space d.childBoundary φ
    d.childBoundary_isClosedEmbedding.injective hφ.injective d.childBoundary.continuous φ.continuous
  exact {
    space := Y
    terminal := ⟨adjunctionCell d.childBoundary φ, continuous_adjunctionCell d.childBoundary φ⟩
    terminal_closed := Manifold.Attachment.isClosedEmbedding_adjunctionCell d.childBoundary φ
      d.childBoundary_isClosedEmbedding.injective hφ.injective d.childBoundary.continuous φ.continuous
  }

/-- The actual finite tower, recursively adjoining a new singular child core
along its boundary and the actual terminal marked double-point circle. -/
def stage : ℕ → RawStage d
  | 0 => initial d
  | n + 1 => next d (stage n)

/-- Every actual stage strongly retracts onto its actual terminal child copy.
This is proved by induction from the actual gluing construction. -/
theorem stage_retraction (n : ℕ) :
    ∃ r : C(stage d n, d.Image),
      (∀ x, r ((stage d n).terminal x) = x) ∧
      ∃ H : (ContinuousMap.id (stage d n)).Homotopy ((stage d n).terminal.comp r),
        ∀ t x, H (t, (stage d n).terminal x) = (stage d n).terminal x := by
  induction n with
  | zero => exact ⟨ContinuousMap.id _, fun _ => rfl, ContinuousMap.Homotopy.refl _, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨r, hr, H, hH⟩ := ih
    exact exists_next_retraction d (stage d n).terminal r hr H hH

def terminalRetraction (n : ℕ) : C(stage d n, d.Image) := (stage_retraction d n).choose

def terminalHomotopy (n : ℕ) : (ContinuousMap.id (stage d n)).Homotopy
    ((stage d n).terminal.comp (terminalRetraction d n)) :=
  (stage_retraction d n).choose_spec.2.choose

@[simp] theorem terminalRetraction_terminal (n : ℕ) (x : d.Image) :
    terminalRetraction d n ((stage d n).terminal x) = x :=
  (stage_retraction d n).choose_spec.1 x

@[simp] theorem terminalHomotopy_terminal (n : ℕ) (t : I) (x : d.Image) :
    terminalHomotopy d n (t, (stage d n).terminal x) = (stage d n).terminal x :=
  (stage_retraction d n).choose_spec.2.choose_spec t x

def strongDeformationRetractTerminal (n : ℕ) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
      (Set.range (stage d n).terminal) where
  retraction :=
    ⟨fun x => ⟨(stage d n).terminal (terminalRetraction d n x), ⟨_, rfl⟩⟩,
      ((stage d n).terminal.continuous.comp (terminalRetraction d n).continuous).subtype_mk _⟩
  homotopy := {
    toHomotopy := terminalHomotopy d n
    prop' := by
      intro t x hx
      obtain ⟨y, rfl⟩ := hx
      exact terminalHomotopy_terminal d n t y
  }

def homotopyEquivTerminal (n : ℕ) : stage d n ≃ₕ d.Image where
  toFun := terminalRetraction d n
  invFun := (stage d n).terminal
  left_inv := ⟨(terminalHomotopy d n).symm⟩
  right_inv := by
    have heq : (terminalRetraction d n).comp (stage d n).terminal = ContinuousMap.id _ :=
      ContinuousMap.ext (terminalRetraction_terminal d n)
    rw [heq]

def homotopyEquivCircle (n : ℕ) : stage d n ≃ₕ loopCircle :=
  (homotopyEquivTerminal d n).trans (KinkCoreCircle.homotopyEquivCircle d)

def successorInclusion (n : ℕ) : C(stage d n, stage d (n + 1)) := lower d (stage d n).terminal

theorem successorInclusion_nullhomotopic (n : ℕ) : (successorInclusion d n).Nullhomotopic :=
  lower_nullhomotopic d (stage d n).terminal (terminalRetraction d n)
    (terminalRetraction_terminal d n) (terminalHomotopy d n) (terminalHomotopy_terminal d n)

theorem successor_kills_all_classes (n : ℕ) (x : stage d n) (g : FundamentalGroup (stage d n) x) :
    FundamentalGroup.map (successorInclusion d n) x g = 1 :=
  fundamentalGroup_map_eq_one_of_nullhomotopic (successorInclusion d n)
    (successorInclusion_nullhomotopic d n) x g

end Poincare4D.FiniteKinkCoreTower
