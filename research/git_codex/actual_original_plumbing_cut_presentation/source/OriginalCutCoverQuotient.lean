import OriginalCutInverseTarget
import OriginalCutSeparation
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

def coverParameter (G : CompatiblePlumbingData d S P) (a r : ℝ) :
    LocalSources G a r ⊕ Outside G a r → CompactParameters S r :=
  Sum.elim (fun p=>p.2.val) (outsideParameter G)

def coverCut (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a) :
    LocalSources G a r ⊕ Outside G a r → ActualCutAdjunction G r ha :=
  Sum.elim (fun p=>adjunctionCell _ _ ⟨p.1,Quotient.mk _ p.2⟩)
    (adjunctionLower (i:=localPort G ha) (outsidePort G ha))

theorem coverParameter_continuous (G : CompatiblePlumbingData d S P) (a r : ℝ) :
    Continuous (coverParameter G a r) := by
  apply continuous_sum_dom.mpr
  constructor
  · apply continuous_sigma
    intro i
    exact continuous_subtype_val
  · exact continuous_outside_parameter G a r

theorem coverParameter_surjective (G : CompatiblePlumbingData d S P) (a r : ℝ) :
    Surjective (coverParameter G a r) := by
  intro p
  rcases original_parameters_cover G a r p with ⟨o,ho⟩ | ⟨i,hi⟩
  · exact ⟨Sum.inr o,ho⟩
  · exact ⟨Sum.inl ⟨i,⟨p,hi⟩⟩,rfl⟩

theorem coverParameter_quotient (G : CompatiblePlumbingData d S P) (hS : IsCompact S) (a r : ℝ) :
    IsQuotientMap (coverParameter G a r) := by
  letI := P.representatives_finite.fintype
  letI : ∀ i : P.representatives,CompactSpace (LocalDomain G i a r) := fun i=>compact_local_domain G hS i a r
  letI : CompactSpace (Outside G a r) := compact_outside G hS a r
  exact IsQuotientMap.of_surjective_continuous (coverParameter_surjective G a r) (coverParameter_continuous G a r)

theorem coverCut_continuous (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a) :
    Continuous (coverCut G r ha) := by
  apply continuous_sum_dom.mpr
  constructor
  · apply continuous_sigma
    intro i
    have hsig : Continuous (@Sigma.mk P.representatives (fun i=>LocalPiece G i a r) i) := continuous_sigmaMk
    have hq : Continuous (Quotient.mk (localSetoid G i a r)) := continuous_quotient_mk'
    exact (continuous_adjunctionCell _ _).comp (hsig.comp hq)
  · exact continuous_adjunctionLower _ _

theorem outsideParameter_injective (G : CompatiblePlumbingData d S P) (a r : ℝ) :
    Injective (outsideParameter G (a:=a) (r:=r)) := by
  rintro ⟨z,w⟩ ⟨v,t⟩ he
  have hz : z=v := Subtype.ext (Subtype.ext (congrArg (fun p : CompactParameters S r=>p.val.1) he))
  have hw : w=t := Subtype.ext (congrArg (fun p : CompactParameters S r=>p.val.2) he)
  exact Prod.ext hz hw

/-- Actual outside/local overlap gives equality in the original adjunction. -/
theorem outside_local_cut_equal (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a)
    (i : P.representatives) (p : LocalDomain G i a r) (o : Outside G a r)
    (he : p.val=outsideParameter G o) :
    coverCut G r ha (Sum.inl ⟨i,p⟩)=coverCut G r ha (Sum.inr o) := by
  obtain ⟨t,hti,htp⟩ := outside_local_overlap_port G ha i p.val ⟨o,he.symm⟩ p.property
  have hlocal : localPort G ha t=⟨i,Quotient.mk _ p⟩ := by
    rcases t with ⟨⟨j,b⟩,x⟩
    dsimp at hti
    subst j
    have hp : localPortParameter G ha (⟨(i,b),x⟩ : Trace P a r)=p := Subtype.ext htp
    exact congrArg (fun q : LocalDomain G i a r=>(Sigma.mk i (Quotient.mk (localSetoid G i a r) q) : LocalPieces G a r)) hp
  have hout : outsidePort G ha t=o := by
    apply outsideParameter_injective G a r
    exact (ports_same_parameter G ha t).trans (htp.trans he)
  have hh := adjunction_coherence (localPort G ha) (outsidePort G (r:=r) ha) t
  rw [hlocal,hout] at hh
  exact hh

/-- Constant on the fibers of the ACTUAL finite closed-cover projection. -/
theorem coverCut_fiber_equal (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a)
    (p q : LocalSources G a r ⊕ Outside G a r)
    (he : coverParameter G a r p=coverParameter G a r q) : coverCut G r ha p=coverCut G r ha q := by
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      rcases p with ⟨i,p⟩
      rcases q with ⟨j,q⟩
      change p.val=q.val at he
      have hij : i=j := by
        by_contra hn
        exact Set.disjoint_left.mp (local_domains_pairwise G r ha hn) p.property (he.symm ▸ q.property)
      subst j
      have hpq : p=q := Subtype.ext he
      subst q
      rfl
    | inr q => exact outside_local_cut_equal G r ha p.1 p.2 q he
  | inr p =>
    cases q with
    | inl q => exact (outside_local_cut_equal G r ha q.1 q.2 p he.symm).symm
    | inr q => exact congrArg (fun o=>coverCut G r ha (Sum.inr o)) (outsideParameter_injective G a r he)

end Poincare4D.ActualPlumbingCutPresentation
