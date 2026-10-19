import Poincare4D.FiniteKinkChildrenAttachment

/-! Combinatorial finite levels and their actual plumbing blocks. The data
contain only finite node labels, kink counts, signs, and successor incidence. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Poincare4D.FiniteBranchingPlumbingTower
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing

structure LevelTree where
  width : ℕ→ℕ
  width_zero : width 0=1
  kinkCount : (d:ℕ)→Fin (width d)→ℕ
  sign : (d:ℕ)→(v:Fin (width d))→Fin (kinkCount d v)→Bool
  children : (d:ℕ)→Fin (width (d+1))≃Σv:Fin (width d),Fin (kinkCount d v)

abbrev Vertex (T:LevelTree) (d:ℕ) := Fin (T.width d)
abbrev PortIndex (T:LevelTree) (d:ℕ) := Σv:Vertex T d,Fin (T.kinkCount d v)
abbrev Frontier (T:LevelTree) (d:ℕ) := Σv:Vertex T d,FiniteKinkPlumbing.Space (T.sign d v)
def rootVertex (T:LevelTree) : Vertex T 0 := ⟨0,by rw [T.width_zero]; decide⟩
theorem rootVertex_unique (T:LevelTree) (v:Vertex T 0) : v=rootVertex T := by
  apply Fin.ext
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_lt_of_eq v.isLt T.width_zero))

def rootFrontierHomeomorph (T:LevelTree) :
    FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T))≃ₜFrontier T 0 := by
  let hi:=@IsOpenEmbedding.sigmaMk (Vertex T 0)
    (fun v=>FiniteKinkPlumbing.Space (T.sign 0 v)) (fun _=>inferInstance) (rootVertex T)
  have hs:Surjective (@Sigma.mk (Vertex T 0) (fun v=>FiniteKinkPlumbing.Space (T.sign 0 v)) (rootVertex T)) := by
    rintro ⟨v,x⟩
    have hv:=rootVertex_unique T v
    subst v
    exact ⟨x,rfl⟩
  exact (Equiv.ofBijective _ ⟨hi.injective,hs⟩).toHomeomorphOfContinuousOpen hi.continuous hi.isOpenMap

def childCount (T:LevelTree) (d:ℕ) (a:PortIndex T d) := T.kinkCount (d+1) ((T.children d).symm a)
def childSign (T:LevelTree) (d:ℕ) (a:PortIndex T d) : Fin (childCount T d a)→Bool :=
  T.sign (d+1) ((T.children d).symm a)

/-- Actual topological reindexing of a disjoint union; no properties of a
plumbing quotient or its homotopy type enter this construction. -/
def sigmaReindex {I J:Type*} (e:I≃J) (X:J→Type*) [∀j,TopologicalSpace (X j)] :
    (Σi:I,X (e i))≃ₜΣj:J,X j :=
  (Equiv.sigmaCongr e (fun _=>Equiv.refl _)).toHomeomorphOfContinuousOpen
    (continuous_sigma (fun _=>continuous_sigmaMk))
    (isOpenMap_sigma.mpr (fun _=>isOpenMap_sigmaMk))

def childFrontierHomeomorph (T:LevelTree) (d:ℕ) :
    FiniteKinkMarkedAttachment.Children (childSign T d)≃ₜFrontier T (d+1) :=
  sigmaReindex (T.children d).symm (fun v=>FiniteKinkPlumbing.Space (T.sign (d+1) v))

def frontierPort (T:LevelTree) (d:ℕ) (a:PortIndex T d) (m:ℕ) :
    C(FiniteKinkPorts.OuterTorus m,Frontier T d) :=
  ⟨fun z=>⟨a.1,FiniteKinkGeneratorTubes.tube (T.sign d a.1) a.2
    (FiniteOuterCoordinates.torusCoordinates m (FiniteKinkGeneratorTubes.radius (T.sign d a.1) a.2)
      (FiniteKinkGeneratorTubes.radius_pos (T.sign d a.1) a.2) z)⟩,
    (@continuous_sigmaMk (Vertex T d) (fun v=>FiniteKinkPlumbing.Space (T.sign d v))
      (fun _=>inferInstance) a.1).comp
      ((FiniteKinkGeneratorTubes.tube (T.sign d a.1) a.2).continuous.comp
        (FiniteOuterCoordinates.torusCoordinates m _ (FiniteKinkGeneratorTubes.radius_pos (T.sign d a.1) a.2)).continuous)⟩

theorem isClosedEmbedding_frontierPort (T:LevelTree) (d:ℕ) (a:PortIndex T d) (m:ℕ) :
    IsClosedEmbedding (frontierPort T d a m) :=
  (@IsClosedEmbedding.sigmaMk (Vertex T d) (fun v=>FiniteKinkPlumbing.Space (T.sign d v))
    (fun _=>inferInstance) a.1).comp
      ((FiniteKinkGeneratorTubes.isClosedEmbedding_tube (T.sign d a.1) a.2).comp
        (FiniteOuterCoordinates.torusCoordinates m _ (FiniteKinkGeneratorTubes.radius_pos (T.sign d a.1) a.2)).isClosedEmbedding)

theorem disjoint_frontierPorts (T:LevelTree) (d:ℕ) (m:PortIndex T d→ℕ) :
    Pairwise (fun a b=>Disjoint (range (frontierPort T d a (m a))) (range (frontierPort T d b (m b)))) := by
  rintro ⟨v,k⟩ ⟨w,l⟩ hab
  rw [disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨b,h⟩
  have hw:w=v := congrArg Sigma.fst h
  subst w
  have hkl:l≠k := fun hkl=>hab (by subst l; rfl)
  have he:=eq_of_heq (Sigma.mk.inj h).2
  exact (disjoint_left.mp (FiniteKinkGeneratorTubes.disjoint_tubes (T.sign d v) hkl)
    ⟨_,rfl⟩ ⟨_,he.symm⟩)

/-- These are precisely the new frontier's actual attaching circles and
closed normal disks, with no geometric or atlas conditions supplied. -/
def attachingFamily (T:LevelTree) (d:ℕ) :
    ∀a:PortIndex T d,C(FiniteKinkPorts.OuterTorus (childCount T d a),Frontier T d) :=
  fun a=>frontierPort T d a (childCount T d a)

theorem disjoint_attachingFamily (T:LevelTree) (d:ℕ) :
    Pairwise (fun a b=>Disjoint (range (attachingFamily T d a)) (range (attachingFamily T d b))) :=
  disjoint_frontierPorts T d (childCount T d)

theorem actualCommon_ne_outerMark {m:ℕ} (sign:Fin m→Bool)
    (x:FiniteKinkGeneratorTubes.CommonSpace sign) (a:FiniteKinkPorts.OuterTorus m) :
    FiniteKinkGeneratorTubes.actualMap sign x≠FiniteKinkPlumbing.outerMark sign a := by
  induction x using Quot.ind with
  | mk x=>
    cases x with
    | inl p=>
      intro h
      exact disjoint_left.mp (FiniteKinkPlumbing.disjoint_outerMark_locals sign) ⟨a,rfl⟩ ⟨p,h⟩
    | inr p=>
      rcases p with ⟨k,p⟩
      intro h
      have he:FiniteKinkGeneratorTubes.translatedOutside k p=FiniteKinkPorts.outerMark a :=
        (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h
      have hn:=congrArg (fun q:FiniteKinkPorts.Outside m=>‖(q.1:Plane)‖) he
      have hs:=FiniteKinkGeneratorTubes.translation_norm_lt_outer k p.1.2
      have ha:=mem_sphere_zero_iff_norm.mp a.1.2
      exact (ne_of_lt hs) (hn.trans ha)

theorem tube_ne_outerMark {m:ℕ} (sign:Fin m→Bool) (k:Fin m)
    (p:FiniteKinkGeneratorTubes.SolidTorus sign k) (a:FiniteKinkPorts.OuterTorus m) :
    FiniteKinkGeneratorTubes.tube sign k p≠FiniteKinkPlumbing.outerMark sign a :=
  actualCommon_ne_outerMark sign (FiniteKinkGeneratorTubes.coordinateLift sign k p) a

theorem frontierPort_not_outerTrace (T:LevelTree) (d:ℕ) (a:PortIndex T d) (m:ℕ)
    (z:FiniteKinkPorts.OuterTorus m) :
    frontierPort T d a m z∉range (FiniteKinkMarkedAttachment.childMark (T.sign d)) := by
  rintro ⟨⟨v,b⟩,h⟩
  have hv:v=a.1 := congrArg Sigma.fst h
  subst v
  exact tube_ne_outerMark (T.sign d a.1) a.2 _ b (eq_of_heq (Sigma.mk.inj h).2).symm

theorem childFrontierHomeomorph_outer (T:LevelTree) (d:ℕ)
    (a:FiniteKinkMarkedAttachment.Trace (childCount T d)) :
    childFrontierHomeomorph T d (FiniteKinkMarkedAttachment.childMark (childSign T d) a)=
      FiniteKinkMarkedAttachment.childMark (T.sign (d+1)) ⟨(T.children d).symm a.1,a.2⟩ := rfl

theorem inverse_not_outerTrace (T:LevelTree) (d:ℕ) (x:Frontier T (d+1))
    (hx:x∉range (FiniteKinkMarkedAttachment.childMark (T.sign (d+1)))) :
    (childFrontierHomeomorph T d).symm x∉range (FiniteKinkMarkedAttachment.childMark (childSign T d)) := by
  rintro ⟨a,ha⟩
  apply hx
  refine ⟨⟨(T.children d).symm a.1,a.2⟩,?_⟩
  rw [←childFrontierHomeomorph_outer]
  exact (congrArg (childFrontierHomeomorph T d) ha).trans ((childFrontierHomeomorph T d).apply_symm_apply x)
end Poincare4D.FiniteBranchingPlumbingTower
