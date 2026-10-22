import PlumbingCollisionFinalConsumers
import PlumbingPastingBumps
import Poincare4D.FiniteKinkQuotient
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPlumbingCutPresentation
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualPlumbingCollisionClassification DifferentialGeometry.Topology
variable {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

abbrev Label (P : IsolatedDoublePointPacket d S) := P.representatives × Bool
def center (l : Label P) : ℂ := ActualGlobalPlumbingPasting.branchCenter l

def stepAt (G : CompatiblePlumbingData d S P) (i : P.representatives) (p q : Ambient) : Prop :=
  p.1-i.val.val.1∈ball (0:ℂ) G.delta ∧ q.1-i.val.val.2∈ball (0:ℂ) G.delta ∧
  (q.1-i.val.val.2,q.2)=plumbingTransition (G.jets.left i).change (G.jets.right i).change
    (p.1-i.val.val.1,p.2)

/-- Only quantitative source-radius proofs, never topology or desired equivalence. -/
structure CutRadius (G : CompatiblePlumbingData d S P) (a : ℝ) : Prop where
  positive : 0<a
  lt_delta : a<G.delta

def OutsideBase (G : CompatiblePlumbingData d S P) (a : ℝ) :=
  {z : S | ∀ l : Label P,a≤dist z.val (center l)}
abbrev Outside (G : CompatiblePlumbingData d S P) (a r : ℝ) :=
  OutsideBase G a × closedBall (0:ℂ) (r/2)
def localDomainSet (G : CompatiblePlumbingData d S P) (i : P.representatives) (a r : ℝ) :
    Set (CompactParameters S r) :=
  {p | dist p.val.1 i.val.val.1≤a ∨ dist p.val.1 i.val.val.2≤a}
abbrev LocalDomain (G : CompatiblePlumbingData d S P) (i : P.representatives) (a r : ℝ) :=
  localDomainSet G i a r
def localSetoid (G : CompatiblePlumbingData d S P) (i : P.representatives) (a r : ℝ) :
    Setoid (LocalDomain G i a r) :=
  Relation.EqvGen.setoid (fun p q=>stepAt G i p.val.val q.val.val)
abbrev LocalPiece (G : CompatiblePlumbingData d S P) (i : P.representatives) (a r : ℝ) :=
  Quotient (localSetoid G i a r)
abbrev LocalPieces (G : CompatiblePlumbingData d S P) (a r : ℝ) :=
  Σ i : P.representatives,LocalPiece G i a r
abbrev Trace (P : IsolatedDoublePointPacket d S) (a r : ℝ) :=
  Σ l : Label P,sphere (0:ℂ) a × closedBall (0:ℂ) (r/2)

theorem mem_original_source_room {x z : ℂ} {b : ℝ} (hz : dist z x≤b) :
    z∈sourceClosedBall x b := by
  refine ⟨z-x,?_,by abel⟩
  simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hz

theorem source_interior_radius (G : CompatiblePlumbingData d S P) {a : ℝ}
    (h : CutRadius G a) (l : Label P) {z : ℂ} (hz : dist z (center l)≤a) : z∈interior S := by
  have hh := mem_original_source_room (hz.trans h.lt_delta.le)
  rcases l with ⟨i,b⟩
  cases b
  · exact (G.source_interior i).1 hh
  · exact (G.source_interior i).2 hh

theorem actual_source_disjoint (G : CompatiblePlumbingData d S P) :
    Pairwise (fun l k : Label P=>Disjoint (closedBall (center l) G.delta) (closedBall (center k) G.delta)) := by
  intro l k hlk
  apply Set.disjoint_left.mpr
  intro z hz hk
  exact Set.disjoint_left.mp (ActualGlobalPlumbingPasting.actual_branch_rooms_pairwise G.jets hlk)
    (mem_original_source_room (hz.trans G.delta_room))
    (mem_original_source_room (hk.trans G.delta_room))

theorem port_distances (G : CompatiblePlumbingData d S P) {a : ℝ} (h : CutRadius G a)
    (l : Label P) (u : sphere (0:ℂ) a) :
    ∀ k : Label P,a≤dist (center l+u.val) (center k) := by
  have hd : dist (center l+u.val) (center l)=a := by
    simpa [dist_eq_norm] using mem_sphere_zero_iff_norm.mp u.property
  intro k
  by_cases he : l=k
  · subst k
    exact hd.ge
  · have hn : ¬dist (center l+u.val) (center k)≤G.delta := by
      intro hk
      exact Set.disjoint_left.mp (actual_source_disjoint G he) (hd.le.trans h.lt_delta.le) hk
    exact h.lt_delta.le.trans (le_of_lt (lt_of_not_ge hn))

def outsideParameter (G : CompatiblePlumbingData d S P) {a r : ℝ} (p : Outside G a r) :
    CompactParameters S r := ⟨(p.1.val.val,p.2.val),p.1.val.property,p.2.property⟩

def portParameter (G : CompatiblePlumbingData d S P) {a r : ℝ} (h : CutRadius G a)
    (t : Trace P a r) : CompactParameters S r :=
  ⟨(center t.1+t.2.1.val,t.2.2.val),
    interior_subset (source_interior_radius G h t.1 (by
      exact (show dist (center t.1+t.2.1.val) (center t.1)=a by
        simpa [dist_eq_norm] using mem_sphere_zero_iff_norm.mp t.2.1.property).le)),t.2.2.property⟩

def outsidePort (G : CompatiblePlumbingData d S P) {a r : ℝ} (h : CutRadius G a)
    (t : Trace P a r) : Outside G a r :=
  (⟨⟨(portParameter G h t).val.1,(portParameter G h t).property.1⟩,
    port_distances G h t.1 t.2.1⟩,t.2.2)

def localPortParameter (G : CompatiblePlumbingData d S P) {a r : ℝ} (h : CutRadius G a)
    (t : Trace P a r) : LocalDomain G t.1.1 a r := by
  refine ⟨portParameter G h t,?_⟩
  have hd : dist (center t.1+t.2.1.val) (center t.1)=a := by
    simpa [dist_eq_norm] using mem_sphere_zero_iff_norm.mp t.2.1.property
  rcases t with ⟨⟨i,b⟩,u,w⟩
  cases b
  · exact Or.inl hd.le
  · exact Or.inr hd.le

def localPort (G : CompatiblePlumbingData d S P) {a r : ℝ} (h : CutRadius G a)
    (t : Trace P a r) : LocalPieces G a r :=
  ⟨t.1.1,Quotient.mk _ (localPortParameter G h t)⟩
abbrev ActualCutAdjunction (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (h : CutRadius G a) :=
  AdjunctionSpace (localPort G (r:=r) h) (outsidePort G h)

def originalBoundaryOutside (G : CompatiblePlumbingData d S P) {a r : ℝ} (h : CutRadius G a)
    (p : CompactParameters S r) (hp : p.val.1∈frontier S) : Outside G a r := by
  refine (⟨⟨p.val.1,p.property.1⟩,?_⟩,⟨p.val.2,p.property.2⟩)
  intro l
  by_contra hn
  have hi := source_interior_radius G h l (le_of_lt (lt_of_not_ge hn))
  exact Set.disjoint_left.mp disjoint_interior_frontier hi hp

end Poincare4D.ActualPlumbingCutPresentation
