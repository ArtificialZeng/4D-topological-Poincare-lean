import OriginalCutLocalPorts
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

abbrev LocalSources (G : CompatiblePlumbingData d S P) (a r : ℝ) :=
  Σ i : P.representatives,LocalDomain G i a r

def localQuotientMk (G : CompatiblePlumbingData d S P) (a r : ℝ)
    (p : LocalSources G a r) : LocalPieces G a r := ⟨p.1,Quotient.mk _ p.2⟩

theorem localQuotientMk_quotient (G : CompatiblePlumbingData d S P) (a r : ℝ) :
    IsQuotientMap (localQuotientMk G a r) := by
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · rintro ⟨i,q⟩
    obtain ⟨p,rfl⟩ := Quotient.exists_rep q
    exact ⟨⟨i,p⟩,rfl⟩
  · intro U
    rw [isClosed_sigma_iff,isClosed_sigma_iff]
    constructor
    · intro hu i
      exact (hu i).preimage (isQuotientMap_quotient_mk' (s:=localSetoid G i a r)).continuous
    · intro hu i
      exact (isQuotientMap_quotient_mk' (s:=localSetoid G i a r)).isCoinducing.isClosed_preimage.mp (hu i)

def liftedLocalPort (G : CompatiblePlumbingData d S P) {a r : ℝ} (ha : CutRadius G a)
    (t : Trace P a r) : LocalSources G a r := ⟨t.1.1,localPortParameter G ha t⟩

theorem continuous_lifted_local_port (G : CompatiblePlumbingData d S P) {a r : ℝ} (ha : CutRadius G a) :
    Continuous (liftedLocalPort G (r:=r) ha) := by
  apply continuous_sigma
  intro l
  have hb : Continuous (fun x : sphere (0:ℂ) a × closedBall (0:ℂ) (r/2)=>
      (center l+x.1.val,x.2.val)) :=
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hp : Continuous (fun x=>portParameter G ha (⟨l,x⟩ : Trace P a r)) := hb.subtype_mk _
  have hlocal : Continuous (fun x : sphere (0:ℂ) a × closedBall (0:ℂ) (r/2)=>
      (show LocalDomain G l.1 a r from localPortParameter G ha (⟨l,x⟩ : Trace P a r))) := by
    have hh := hp.subtype_mk (p:=fun p : CompactParameters S r=>p∈localDomainSet G l.1 a r)
      (fun x=>(localPortParameter G ha (⟨l,x⟩ : Trace P a r)).property)
    simpa only [localPortParameter] using! hh
  have hsig : Continuous (@Sigma.mk P.representatives (fun i=>LocalDomain G i a r) l.1) := continuous_sigmaMk
  have hresult := hsig.comp hlocal
  simpa only [Function.comp_apply,liftedLocalPort] using! hresult

/-- Quotient-topology version, without assuming a Hausdorff quotient. -/
theorem untouched_quotientMap_embedding {A Z Q : Type} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace Z] [T2Space Z] [TopologicalSpace Q] (q : Z → Q) (hq : IsQuotientMap q)
    (f : A → Z) (hf : Continuous f) (hi : Injective f)
    (hu : ∀ a z,q (f a)=q z → f a=z) : IsClosedEmbedding (q ∘ f) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (hq.continuous.comp hf)
  · intro a b he
    exact hi (hu a (f b) he)
  · intro T hT
    have hpre : q ⁻¹' ((q ∘ f) '' T)=f '' T := by
      ext z
      constructor
      · rintro ⟨a,ha,he⟩
        exact ⟨a,ha,hu a z he⟩
      · rintro ⟨a,ha,rfl⟩
        exact ⟨a,ha,rfl⟩
    apply hq.isCoinducing.isClosed_preimage.mp
    rw [hpre]
    exact hf.isClosedMap T hT

theorem isClosedEmbedding_local_port (G : CompatiblePlumbingData d S P) {a r : ℝ}
    (ha : CutRadius G a) (hc : Confined G a r) : IsClosedEmbedding (localPort G (r:=r) ha) := by
  letI := compact_trace P a r
  apply untouched_quotientMap_embedding (localQuotientMk G a r) (localQuotientMk_quotient G a r)
    (liftedLocalPort G ha) (continuous_lifted_local_port G ha)
  · intro t u he
    apply port_parameter_injective G ha
    apply Subtype.ext
    exact congrArg (fun p : LocalSources G a r=>p.2.val.val) he
  · rintro ⟨⟨i,b⟩,x⟩ ⟨j,p⟩ he
    have hij : i=j := congrArg Sigma.fst he
    subst j
    have hh := local_port_untouched G ha hc (⟨(i,b),x⟩ : Trace P a r) p
      (Quotient.exact (eq_of_heq (Sigma.mk.inj he).2))
    exact congrArg (Sigma.mk i) hh

theorem local_ports_disjoint (G : CompatiblePlumbingData d S P) {a r : ℝ}
    (ha : CutRadius G a) (hc : Confined G a r) :
    Pairwise (fun l k : Label P=>Disjoint
      (range (fun x=>localPort G ha (⟨l,x⟩ : Trace P a r)))
      (range (fun x=>localPort G ha (⟨k,x⟩ : Trace P a r)))) := by
  intro l k hlk
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  exact hlk (congrArg Sigma.fst ((isClosedEmbedding_local_port G ha hc).injective he)).symm

end Poincare4D.ActualPlumbingCutPresentation
