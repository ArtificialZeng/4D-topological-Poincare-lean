import Poincare4D.BranchingData

/-! Actual finite levels of a branching plumbing tower. The recursion stores
only a TopCat quotient and its continuous entire-frontier map. Separation,
compactness and embeddings are derived from the recursion. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteBranchingPlumbingTower
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
variable (T:LevelTree)

def presentation : (d:ℕ)→ΣY:TopCat,C(Frontier T d,Y)
  | 0=>⟨TopCat.of (Frontier T 0),ContinuousMap.id _⟩
  | d+1=>
    let p:=presentation d
    let f:=fun a:PortIndex T d=>p.2.comp (attachingFamily T d a)
    ⟨TopCat.of (FiniteKinkMarkedAttachment.Space (childSign T d) f),
      (FiniteKinkMarkedAttachment.childrenInclusion (childSign T d) f).comp
        (childFrontierHomeomorph T d).symm⟩

abbrev Stage (d:ℕ) : Type := (presentation T d).1
def frontierInclusion (d:ℕ) : C(Frontier T d,Stage T d) := (presentation T d).2
def attachingMap (d:ℕ) (a:PortIndex T d) : C(FiniteKinkPorts.OuterTorus (childCount T d a),Stage T d) :=
  (frontierInclusion T d).comp (attachingFamily T d a)
def step (d:ℕ) : C(Stage T d,Stage T (d+1)) :=
  FiniteKinkMarkedAttachment.parentInclusion (childSign T d) (attachingMap T d)

theorem frontierInclusion_zero (x:Frontier T 0) : frontierInclusion T 0 x=x := rfl
theorem frontierInclusion_succ (d:ℕ) (x:Frontier T (d+1)) :
    frontierInclusion T (d+1) x=FiniteKinkMarkedAttachment.childrenInclusion (childSign T d)
      (attachingMap T d) ((childFrontierHomeomorph T d).symm x) := rfl

theorem attaching_geometry_of_frontier (d:ℕ) (hf:IsClosedEmbedding (frontierInclusion T d)) :
    (∀a,IsClosedEmbedding (attachingMap T d a)) ∧
    Pairwise (fun a b=>Disjoint (range (attachingMap T d a)) (range (attachingMap T d b))) := by
  refine ⟨fun a=>hf.comp (isClosedEmbedding_frontierPort T d a _),?_⟩
  intro a b hab
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  exact disjoint_left.mp (disjoint_attachingFamily T d hab) ⟨x,rfl⟩ ⟨y,hf.injective h⟩

instance instCompactSpaceStage (d:ℕ) : CompactSpace (Stage T d) := by
  induction d with
  | zero=>change CompactSpace (Frontier T 0); infer_instance
  | succ d ih=>
    let : CompactSpace (Stage T d):=ih
    change CompactSpace (FiniteKinkMarkedAttachment.Space (childSign T d) (attachingMap T d))
    infer_instance

theorem stage_geometry (d:ℕ) : T2Space (Stage T d) ∧ IsClosedEmbedding (frontierInclusion T d) := by
  induction d with
  | zero=>
    change T2Space (Frontier T 0) ∧ IsClosedEmbedding (ContinuousMap.id (Frontier T 0))
    exact ⟨inferInstance,(Homeomorph.refl _).isClosedEmbedding⟩
  | succ d ih=>
    let : T2Space (Stage T d):=ih.1
    have hg:=attaching_geometry_of_frontier T d ih.2
    have ht:T2Space (Stage T (d+1)):=FiniteKinkMarkedAttachment.t2Space (childSign T d)
      (attachingMap T d) (fun a=>(hg.1 a).injective) hg.2
    let := ht
    exact ⟨ht,(FiniteKinkMarkedAttachment.isClosedEmbedding_childrenInclusion (childSign T d)
      (attachingMap T d) (fun a=>(hg.1 a).injective) hg.2).comp (childFrontierHomeomorph T d).symm.isClosedEmbedding⟩

instance instT2SpaceStage (d:ℕ) : T2Space (Stage T d) := (stage_geometry T d).1
theorem isClosedEmbedding_frontierInclusion (d:ℕ) : IsClosedEmbedding (frontierInclusion T d) :=
  (stage_geometry T d).2
theorem isClosedEmbedding_attachingMap (d:ℕ) (a:PortIndex T d) : IsClosedEmbedding (attachingMap T d a) :=
  (attaching_geometry_of_frontier T d (isClosedEmbedding_frontierInclusion T d)).1 a
theorem disjoint_attachingMaps (d:ℕ) :
    Pairwise (fun a b=>Disjoint (range (attachingMap T d a)) (range (attachingMap T d b))) :=
  (attaching_geometry_of_frontier T d (isClosedEmbedding_frontierInclusion T d)).2
theorem isClosedEmbedding_step (d:ℕ) : IsClosedEmbedding (step T d) :=
  FiniteKinkMarkedAttachment.isClosedEmbedding_parentInclusion (childSign T d) (attachingMap T d)
    (fun a=>(isClosedEmbedding_attachingMap T d a).injective) (disjoint_attachingMaps T d)

theorem attaching_coherence (d:ℕ) (a:PortIndex T d) (z:FiniteKinkPorts.OuterTorus (childCount T d a)) :
    frontierInclusion T (d+1)
      (childFrontierHomeomorph T d ⟨a,FiniteKinkPlumbing.outerMark (childSign T d a) z⟩)=
      step T d (attachingMap T d a z) := by
  rw [frontierInclusion_succ,Homeomorph.symm_apply_apply]
  exact adjunction_coherence (FiniteKinkMarkedAttachment.childMark (childSign T d))
    (FiniteKinkMarkedAttachment.parentMark (attachingMap T d)) ⟨a,z⟩

def markedAttachingMap (d:ℕ) : C(FiniteKinkMarkedAttachment.Trace (childCount T d),Stage T d) :=
  ⟨FiniteKinkMarkedAttachment.parentMark (attachingMap T d),
    FiniteKinkMarkedAttachment.continuous_parentMark (attachingMap T d)⟩

theorem injective_markedAttachingMap (d:ℕ) : Injective (markedAttachingMap T d) :=
  FiniteKinkMarkedAttachment.injective_parentMark _
    (fun a=>(isClosedEmbedding_attachingMap T d a).injective) (disjoint_attachingMaps T d)

/-- The next entire family of attaching tubes misses the entire previous
stage, rather than just its old marked circles or central core. -/
theorem disjoint_next_attachment_previous_stage (d:ℕ) :
    Disjoint (range (markedAttachingMap T (d+1))) (range (step T d)) := by
  rw [disjoint_left]
  rintro _ ⟨⟨a,z⟩,rfl⟩ ⟨y,hy⟩
  have hx:=frontierPort_not_outerTrace T (d+1) a (childCount T (d+1) a) z
  have hxi:=inverse_not_outerTrace T d _ hx
  obtain ⟨b,hb,_⟩ := (adjunction_cell_eq_lower_iff
    (FiniteKinkMarkedAttachment.childMark (childSign T d))
    (FiniteKinkMarkedAttachment.parentMark (attachingMap T d))
    (injective_markedAttachingMap T d)
    ((childFrontierHomeomorph T d).symm (attachingFamily T (d+1) a z)) y).mp hy.symm
  exact hxi ⟨b,hb⟩

/-- At a level with no children the genuine quotient map is a homeomorphism;
the quotient types are not asserted to be definitionally equal. -/
def emptyLevelHomeomorph (d:ℕ) (h:T.width (d+1)=0) : Stage T d≃ₜStage T (d+1) := by
  have he:IsEmpty (PortIndex T d) := by
    refine ⟨fun a=>?_⟩
    have v:Vertex T (d+1):=(T.children d).symm a
    exact Nat.not_lt_zero _ (lt_of_lt_of_eq v.isLt h)
  letI:=he
  have hs:Surjective (step T d) := by
    intro q
    induction q using Quot.ind with
    | mk q=>
      cases q with
      | inl b=>exact isEmptyElim b.1
      | inr x=>exact ⟨x,rfl⟩
  exact (Equiv.ofBijective (step T d) ⟨(isClosedEmbedding_step T d).injective,hs⟩).toHomeomorphOfContinuousClosed
    (step T d).continuous (isClosedEmbedding_step T d).isClosedMap
end Poincare4D.FiniteBranchingPlumbingTower
