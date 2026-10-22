import OriginalCutGeometry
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

abbrev Confined (G : CompatiblePlumbingData d S P) (a r : ℝ) :=
  ∀ (i : P.representatives) (p q : CompactParameters S r),stepAt G i p.val q.val →
    dist p.val.1 i.val.val.1<a/2 ∧ dist q.val.1 i.val.val.2<a/2

theorem local_relation_eq_or_deep (G : CompatiblePlumbingData d S P) {a r : ℝ}
    (hc : Confined G a r) (i : P.representatives) {p q : LocalDomain G i a r}
    (h : (localSetoid G i a r).r p q) :
    p=q ∨ ((dist p.val.val.1 i.val.val.1<a/2 ∨ dist p.val.val.1 i.val.val.2<a/2) ∧
      (dist q.val.val.1 i.val.val.1<a/2 ∨ dist q.val.val.1 i.val.val.2<a/2)) := by
  change Relation.EqvGen (fun p q : LocalDomain G i a r=>stepAt G i p.val.val q.val.val) p q at h
  induction h with
  | rel p q hpq => exact Or.inr ⟨Or.inl (hc i p.val q.val hpq).1,Or.inr (hc i p.val q.val hpq).2⟩
  | refl p => exact Or.inl rfl
  | symm p q hpq ih =>
    rcases ih with he | hi
    · exact Or.inl he.symm
    · exact Or.inr ⟨hi.2,hi.1⟩
  | trans p q t hpq hqt ih1 ih2 =>
    rcases ih1 with he | hi1
    · subst q
      exact ih2
    · rcases ih2 with he | hi2
      · subst t
        exact Or.inr hi1
      · exact Or.inr ⟨hi1.1,hi2.2⟩

theorem local_port_untouched (G : CompatiblePlumbingData d S P) {a r : ℝ}
    (ha : CutRadius G a) (hc : Confined G a r) (t : Trace P a r)
    (q : LocalDomain G t.1.1 a r)
    (he : (localSetoid G t.1.1 a r).r (localPortParameter G ha t) q) :
    localPortParameter G ha t=q := by
  rcases local_relation_eq_or_deep G hc t.1.1 he with he | hi
  · exact he
  · have hh := port_distances G ha t.1 t.2.1
    rcases hi.1 with hi | hi
    · exact False.elim (not_lt_of_ge (hh (t.1.1,false)) (hi.trans (half_lt_self ha.positive)))
    · exact False.elim (not_lt_of_ge (hh (t.1.1,true)) (hi.trans (half_lt_self ha.positive)))

theorem continuous_local_port (G : CompatiblePlumbingData d S P) {a r : ℝ} (ha : CutRadius G a) :
    Continuous (localPort G (r:=r) ha) := by
  apply continuous_sigma
  intro l
  have hb : Continuous (fun x : sphere (0:ℂ) a × closedBall (0:ℂ) (r/2)=>
      (center l+x.1.val,x.2.val)) :=
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hp : Continuous (fun x=>portParameter G ha (⟨l,x⟩ : Trace P a r)) := hb.subtype_mk _
  have hlocal : Continuous (fun x : sphere (0:ℂ) a × closedBall (0:ℂ) (r/2)=> (show LocalDomain G l.1 a r from localPortParameter G ha (⟨l,x⟩ : Trace P a r))) := by
    have hh := hp.subtype_mk (p:=fun p : CompactParameters S r=>p∈localDomainSet G l.1 a r)
      (fun x=>(localPortParameter G ha (⟨l,x⟩ : Trace P a r)).property)
    simpa only [localPortParameter] using! hh
  have hsig : Continuous (@Sigma.mk P.representatives (fun i=>LocalPiece G i a r) l.1) := continuous_sigmaMk
  have hquot : Continuous (Quotient.mk (localSetoid G l.1 a r)) := continuous_quotient_mk'
  have hresult := hsig.comp (hquot.comp hlocal)
  simpa only [Function.comp_apply,localPort] using! hresult

theorem local_port_injective (G : CompatiblePlumbingData d S P) {a r : ℝ}
    (ha : CutRadius G a) (hc : Confined G a r) : Injective (localPort G (r:=r) ha) := by
  rintro ⟨⟨i,b⟩,x⟩ ⟨⟨j,c⟩,y⟩ he
  have hij : i=j := congrArg Sigma.fst he
  subst j
  have hquot := eq_of_heq (Sigma.mk.inj he).2
  have hparam := local_port_untouched G ha hc (⟨(i,b),x⟩ : Trace P a r) _ (Quotient.exact hquot)
  exact port_parameter_injective G ha (congrArg (fun p : LocalDomain G i a r=>p.val) hparam)

/-- Compact untouched traces remain closed embeddings in the actual quotient;
no Hausdorff quotient or desired embedding is an input. -/
theorem untouched_quotient_embedding {A Z : Type} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace Z] [T2Space Z] (s : Setoid Z) (f : A → Z)
    (hf : Continuous f) (hi : Injective f)
    (hu : ∀ a z,s.r (f a) z → f a=z) :
    IsClosedEmbedding (fun a=>Quotient.mk s (f a)) := by
  have hc : Continuous (fun a=>Quotient.mk s (f a)) := continuous_quotient_mk'.comp hf
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap hc
  · intro a b he
    exact hi (hu a (f b) (Quotient.exact he))
  · intro T hT
    have hpre : (Quotient.mk s) ⁻¹' ((fun a=>Quotient.mk s (f a)) '' T)=f '' T := by
      ext z
      constructor
      · rintro ⟨a,ha,he⟩
        exact ⟨a,ha,hu a z (Quotient.exact he)⟩
      · rintro ⟨a,ha,rfl⟩
        exact ⟨a,ha,rfl⟩
    apply (isQuotientMap_quotient_mk' (s:=s)).isCoinducing.isClosed_preimage.mp
    change IsClosed ((Quotient.mk s) ⁻¹' ((fun a=>Quotient.mk s (f a)) '' T))
    rw [hpre]
    exact hf.isClosedMap T hT

end Poincare4D.ActualPlumbingCutPresentation
