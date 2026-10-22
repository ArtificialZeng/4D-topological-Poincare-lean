import OriginalCutConfinement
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

theorem outside_base_closed (G : CompatiblePlumbingData d S P) (a : ℝ) :
    IsClosed {z : S | ∀ l : Label P,a≤dist z.val (center l)} := by
  simp only [setOf_forall]
  exact isClosed_iInter (fun l=>isClosed_le continuous_const (continuous_subtype_val.dist continuous_const))

theorem local_domain_closed (G : CompatiblePlumbingData d S P) (i : P.representatives) (a r : ℝ) :
    IsClosed (localDomainSet G i a r) :=
  (isClosed_le ((continuous_fst.comp continuous_subtype_val).dist continuous_const) continuous_const).union
    (isClosed_le ((continuous_fst.comp continuous_subtype_val).dist continuous_const) continuous_const)

theorem compact_trace (P : IsolatedDoublePointPacket d S) (a r : ℝ) : CompactSpace (Trace P a r) := by
  letI := P.representatives_finite.fintype
  letI : CompactSpace (sphere (0:ℂ) a) := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) a)
  letI : CompactSpace (closedBall (0:ℂ) (r/2)) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) (r/2))
  infer_instance

theorem compact_local_domain (G : CompatiblePlumbingData d S P) (hS : IsCompact S)
    (i : P.representatives) (a r : ℝ) : CompactSpace (LocalDomain G i a r) := by
  letI : CompactSpace (CompactParameters S r) :=
    isCompact_iff_compactSpace.mp (hS.prod (isCompact_closedBall (0:ℂ) (r/2)))
  exact isCompact_iff_compactSpace.mp (local_domain_closed G i a r).isCompact

theorem compact_outside (G : CompatiblePlumbingData d S P) (hS : IsCompact S) (a r : ℝ) :
    CompactSpace (Outside G a r) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI : CompactSpace (OutsideBase G a) := isCompact_iff_compactSpace.mp (outside_base_closed G a).isCompact
  letI : CompactSpace (closedBall (0:ℂ) (r/2)) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) (r/2))
  infer_instance

theorem continuous_outside_parameter (G : CompatiblePlumbingData d S P) (a r : ℝ) :
    Continuous (outsideParameter G (a:=a) (r:=r)) := by
  exact (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem continuous_outside_port (G : CompatiblePlumbingData d S P) {a r : ℝ} (ha : CutRadius G a) :
    Continuous (outsidePort G (r:=r) ha) := by
  apply continuous_sigma
  intro l
  have hb : Continuous (fun x : sphere (0:ℂ) a × closedBall (0:ℂ) (r/2)=>center l+x.1.val) :=
    continuous_const.add (continuous_subtype_val.comp continuous_fst)
  exact ((hb.subtype_mk _).subtype_mk _).prodMk continuous_snd

theorem port_parameter_injective (G : CompatiblePlumbingData d S P) {a r : ℝ} (ha : CutRadius G a) :
    Injective (portParameter G (r:=r) ha) := by
  rintro ⟨l,u,w⟩ ⟨k,v,t⟩ he
  have hb : center l+u.val=center k+v.val := congrArg (fun p : CompactParameters S r=>p.val.1) he
  have hlk : l=k := by
    by_contra hn
    have hu : dist (center l+u.val) (center l)≤G.delta := by
      have hd : dist (center l+u.val) (center l)=a := by simpa [dist_eq_norm] using mem_sphere_zero_iff_norm.mp u.property
      exact hd.le.trans ha.lt_delta.le
    have hv : dist (center l+u.val) (center k)≤G.delta := by
      rw [hb]
      have hd : dist (center k+v.val) (center k)=a := by simpa [dist_eq_norm] using mem_sphere_zero_iff_norm.mp v.property
      exact hd.le.trans ha.lt_delta.le
    exact Set.disjoint_left.mp (actual_source_disjoint G hn) hu hv
  subst k
  have huv : u=v := Subtype.ext (add_left_cancel hb)
  have hwt : w=t := Subtype.ext (congrArg (fun p : CompactParameters S r=>p.val.2) he)
  subst v
  subst t
  rfl

theorem isClosedEmbedding_outside_port (G : CompatiblePlumbingData d S P) {a r : ℝ} (ha : CutRadius G a) :
    IsClosedEmbedding (outsidePort G (r:=r) ha) := by
  letI := compact_trace P a r
  apply (continuous_outside_port G ha).isClosedEmbedding
  intro t u he
  apply port_parameter_injective G ha
  exact congrArg (outsideParameter G) he

theorem outside_ports_disjoint (G : CompatiblePlumbingData d S P) {a r : ℝ} (ha : CutRadius G a) :
    Pairwise (fun l k : Label P=>Disjoint
      (range (fun x=>outsidePort G ha (⟨l,x⟩ : Trace P a r)))
      (range (fun x=>outsidePort G ha (⟨k,x⟩ : Trace P a r)))) := by
  intro l k hlk
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  exact hlk (congrArg Sigma.fst ((isClosedEmbedding_outside_port G ha).injective he)).symm

/-- Actual finite closed source cover, with literal outside/local parameters. -/
theorem original_parameters_cover (G : CompatiblePlumbingData d S P) (a r : ℝ)
    (p : CompactParameters S r) :
    p∈range (outsideParameter G (a:=a)) ∨ ∃ i : P.representatives,p∈localDomainSet G i a r := by
  by_cases hp : ∀ l : Label P,a≤dist p.val.1 (center l)
  · exact Or.inl ⟨(⟨⟨p.val.1,p.property.1⟩,hp⟩,⟨p.val.2,p.property.2⟩),Subtype.ext rfl⟩
  · push_neg at hp
    obtain ⟨⟨i,b⟩,hi⟩ := hp
    refine Or.inr ⟨i,?_⟩
    cases b
    · exact Or.inl hi.le
    · exact Or.inr hi.le

theorem outside_range_closed (G : CompatiblePlumbingData d S P) (hS : IsCompact S) (a r : ℝ) :
    IsClosed (range (outsideParameter G (a:=a) (r:=r))) := by
  letI := compact_outside G hS a r
  exact (isCompact_range (continuous_outside_parameter G a r)).isClosed

/-- Actual common source point on both proposed ports, without a compatibility input. -/
theorem ports_same_parameter (G : CompatiblePlumbingData d S P) {a r : ℝ} (ha : CutRadius G a)
    (t : Trace P a r) : outsideParameter G (outsidePort G ha t)=(localPortParameter G ha t).val := rfl

end Poincare4D.ActualPlumbingCutPresentation
