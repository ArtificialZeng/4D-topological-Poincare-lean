import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideEndpointGeometry5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Two guide arcs per excess: from positive partner to north L cap,
and from south L cap to negative partner. Exact only-hit statements for
L and the shifted partner cores give all forbidden hit points on every
original sphere, plus compact clearance of the rest of those surfaces. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section Endpoints
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ : ControlRadius} {ι χ τ : Type}
  (S : AnnularSphereCollarDualSystem r δ ι τ)
  (pair : χ → ι)

/-- The first Bool chooses the north or south neck. The second chooses
its lower (-1) or upper (+1) axis endpoint. Positive neck: Gpos → Lnorth;
negative neck: Lsouth → Gneg. -/
def step3NeckEndpoint (L G : χ × Bool → M) (q : χ × Bool) (b : Bool) : M :=
  if q.2=b then L q else G q

theorem step3NeckEndpoint_injective {L G : χ × Bool → M}
    (hL : Injective L) (hG : Injective G) (hLG : ∀ q t, L q ≠ G t) :
    Injective (fun a : (χ×Bool)×Bool => step3NeckEndpoint L G a.1 a.2) := by
  rintro ⟨q,b⟩ ⟨t,d⟩ h
  change step3NeckEndpoint L G q b = step3NeckEndpoint L G t d at h
  unfold step3NeckEndpoint at h
  split_ifs at h with hq ht
  · have he := hL h
    exact Prod.ext he (hq.symm.trans ((congrArg Prod.snd he).trans ht))
  · exact False.elim (hLG _ _ h)
  · exact False.elim (hLG _ _ h.symm)
  · have he := hG h
    subst t
    have hb : b = d := by
      rcases q with ⟨k,c⟩
      cases c <;> cases b <;> cases d <;> simp_all
    exact Prod.ext rfl hb

/-- Invert every actual guide endpoint into its embedded sphere parameter
and retain injectivity of all tagged endpoints. -/
theorem exists_step3NeckGuideEndpointParams
    (L G : χ × Bool → M)
    (hL : ∀ q, L q ∈ Set.range (S.sph (pair q.1)).core)
    (hG : ∀ q, G q ∈ Set.range (S.sph (pair q.1)).core)
    (hLgood : ∀ q, L q ∉ ((⋃ j ∈ ({j : ι | j ≠ pair q.1} : Set ι), Set.range (S.sph j).core) ∪ S.ObsCol))
    (hGgood : ∀ q, G q ∉ ((⋃ j ∈ ({j : ι | j ≠ pair q.1} : Set ι), Set.range (S.sph j).core) ∪ S.ObsCol))
    (hpts : Injective (fun a : (χ×Bool)×Bool => step3NeckEndpoint L G a.1 a.2)) :
    ∃ x : χ×Bool → Bool → SphereS2,
      (∀ q b, (S.sph (pair q.1)).core (x q b)=step3NeckEndpoint L G q b) ∧
      (∀ q b, x q b ∈ step3GuideRegion S (pair q.1)) ∧
      Injective (fun a : (χ×Bool)×Bool => (pair a.1.1,x a.1 a.2)) := by
  classical
  have hex (q : χ×Bool) (b : Bool) : ∃ w : SphereS2,
      (S.sph (pair q.1)).core w=step3NeckEndpoint L G q b := by
    unfold step3NeckEndpoint
    split_ifs <;> first | exact hL q | exact hG q
  choose x hx using hex
  refine ⟨x,hx,?_,?_⟩
  · intro q b
    change (S.sph (pair q.1)).core (x q b) ∉ _
    rw [hx]; unfold step3NeckEndpoint
    split_ifs <;> first | exact hLgood q | exact hGgood q
  · rintro ⟨q,b⟩ ⟨t,d⟩ he
    apply hpts
    have hp : pair q.1=pair t.1 := congrArg Prod.fst he
    have hx' : x q b=x t d := congrArg Prod.snd he
    change step3NeckEndpoint L G q b = step3NeckEndpoint L G t d
    rw [← hx q b,← hx t d,hp,hx']

end Endpoints

section NeckGuides
variable {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ : ControlRadius} {ι χ τ : Type}
  (S : AnnularSphereCollarDualSystem r δ ι τ)
  (pair : χ → ι)
  (L : χ → AnnularCInfFramedSphere M ∅)
  (G : χ×Bool → AnnularCInfFramedSphere M ∅)
  (lp gp : χ×Bool → SphereS2)
  (x : χ×Bool → Bool → SphereS2)

/-- Exact only-hit data are stronger than mere finiteness: the entire
set of forbidden L/G intersections on any original sphere is given by
its designated finite guide endpoints. -/
theorem step3NeckGuide_hitSet_finite
    (hfin : ∀ i, {k : χ | pair k=i}.Finite)
    (hLhit : ∀ q : χ×Bool, (L q.1).core (lp q)=(S.sph (pair q.1)).core (x q q.2))
    (hGhit : ∀ q : χ×Bool, (G q).core (gp q)=(S.sph (pair q.1)).core (x q (!q.2)))
    (hLonly : ∀ (k : χ) (w : SphereS2) (i : ι), (L k).core w∈Set.range (S.sph i).core →
      i=pair k ∧ ∃ b : Bool, w=lp (k,b))
    (hGonly : ∀ (q : χ×Bool) (w : SphereS2) (i : ι), (G q).core w∈Set.range (S.sph i).core →
      i=pair q.1 ∧ w=gp q) (i : ι) :
    {w : SphereS2 | (S.sph i).core w ∈ ((⋃ k,Set.range (L k).core) ∪ ⋃ q,Set.range (G q).core)}.Finite := by
  let Q := {q : χ×Bool | pair q.1=i}
  have hQ : Q.Finite := by
    have he : Q = {k : χ | pair k=i} ×ˢ (Set.univ : Set Bool) := by ext q; simp [Q]
    rw [he]; exact (hfin i).prod Set.finite_univ
  have hE : ((fun p : (χ×Bool)×Bool => x p.1 p.2) '' (Q ×ˢ Set.univ)).Finite :=
    (hQ.prod Set.finite_univ).image _
  apply hE.subset
  intro w hw
  rcases hw with h | h
  · obtain ⟨k,hk⟩ := mem_iUnion.mp h
    obtain ⟨v,hv⟩ := hk
    obtain ⟨hi,b,hv'⟩ := hLonly k v i ⟨w,hv.symm⟩
    subst v
    refine ⟨((k,b),b),⟨hi.symm,mem_univ _⟩,?_⟩
    exact S.sph_inj i (by rw [hi] at hv ⊢; exact (hLhit (k,b)).symm.trans hv)
  · obtain ⟨q,hq⟩ := mem_iUnion.mp h
    obtain ⟨v,hv⟩ := hq
    obtain ⟨hi,hv'⟩ := hGonly q v i ⟨w,hv.symm⟩
    subst v
    refine ⟨(q,!q.2),⟨hi.symm,mem_univ _⟩,?_⟩
    exact S.sph_inj i (by rw [hi] at hv ⊢; exact (hGhit q).symm.trans hv)

/-- The closed obstacle for an individual neck tube: every other original
sheet, all closed small collars, all prepared disc core obstructions, all
L and shifted G cores except the allowed endpoint cap neighborhoods. -/
def step3NeckGuideObstacle (Disc : Set M) (UL UG : χ×Bool → Set SphereS2) (q : χ×Bool) : Set M :=
  (((⋃ i ∈ ({i : ι | i≠pair q.1} : Set ι),Set.range (S.sph i).core) ∪ S.ObsCol) ∪ Disc) ∪
    ((⋃ k : χ,(L k).core '' {w | ¬(k=q.1 ∧ w∈UL q)}) ∪
      ⋃ t : χ×Bool,(G t).core '' {w | ¬(t=q ∧ w∈UG q)})

lemma step3NeckGuideObstacle_closed
    (Disc : Set M) (hDisc : IsClosed Disc)
    (hLlf : LocallyFinite (fun k => Set.range (L k).core))
    (hGlf : LocallyFinite (fun q => Set.range (G q).core))
    (UL UG : χ×Bool → Set SphereS2) (hUL : ∀ q, IsOpen (UL q)) (hUG : ∀ q, IsOpen (UG q))
    (q : χ×Bool) : IsClosed (step3NeckGuideObstacle S pair L G Disc UL UG q) := by
  classical
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have ho : IsClosed (⋃ i ∈ ({i : ι | i≠pair q.1} : Set ι),Set.range (S.sph i).core) := by
    have h := (S.sph_lf.comp_injective (g := (Subtype.val : {i : ι // i≠pair q.1} → ι))
      Subtype.val_injective).isClosed_iUnion fun i => (isCompact_range (S.sph i.1).core.continuous).isClosed
    rw [iUnion_subtype] at h; exact h
  have hLc (k : χ) : IsClosed ((L k).core '' {w | ¬(k=q.1 ∧ w∈UL q)}) := by
    apply IsCompact.isClosed
    apply IsCompact.image _ (L k).core.continuous
    apply IsClosed.isCompact
    by_cases hk : k=q.1
    · have he : {w : SphereS2 | ¬(k=q.1 ∧ w∈UL q)} = (UL q)ᶜ := by ext w; simp [hk]
      rw [he]; exact (hUL q).isClosed_compl
    · simp [hk]
  have hGc (t : χ×Bool) : IsClosed ((G t).core '' {w | ¬(t=q ∧ w∈UG q)}) := by
    apply IsCompact.isClosed
    apply IsCompact.image _ (G t).core.continuous
    apply IsClosed.isCompact
    by_cases ht : t=q
    · have he : {w : SphereS2 | ¬(t=q ∧ w∈UG q)} = (UG q)ᶜ := by ext w; simp [ht]
      rw [he]; exact (hUG q).isClosed_compl
    · simp [ht]
  have hLu := (hLlf.subset (fun k => Set.image_subset_range _ _)).isClosed_iUnion hLc
  have hGu := (hGlf.subset (fun t => Set.image_subset_range _ _)).isClosed_iUnion hGc
  exact (((ho.union S.isClosed_ObsCol).union hDisc).union (hLu.union hGu))

/-- Finite incidence survives taking the two necks of each excess. -/
lemma step3_neck_incidence_finite (hfin : ∀ i, {k : χ | pair k=i}.Finite) (i : ι) :
    {q : χ×Bool | pair q.1=i}.Finite := by
  change ({q : χ×Bool | pair q.1=i}).Finite
  have he : {q : χ×Bool | pair q.1=i} = {k : χ | pair k=i} ×ˢ (Set.univ : Set Bool) := by ext q; simp
  rw [he]; exact (hfin i).prod Set.finite_univ

/-- The guide circle strip misses every forbidden rest surface, though
it deliberately terminates at its two allowed cap points. -/
lemma step3NeckGuideArc_avoids_obstacle
    {Z : ι → Set SphereS2}
    (X : Step3SphereArcStrips5D (fun q : χ×Bool => pair q.1) x
      (fun i => (step3GuideRegion S i)ᶜ ∪ Z i))
    (hLhit : ∀ q : χ×Bool, (L q.1).core (lp q)=(S.sph (pair q.1)).core (x q q.2))
    (hGhit : ∀ q : χ×Bool, (G q).core (gp q)=(S.sph (pair q.1)).core (x q (!q.2)))
    (hLonly : ∀ (k : χ) (w : SphereS2) (i : ι), (L k).core w∈Set.range (S.sph i).core →
      i=pair k ∧ ∃ b : Bool, w=lp (k,b))
    (hGonly : ∀ (q : χ×Bool) (w : SphereS2) (i : ι), (G q).core w∈Set.range (S.sph i).core →
      i=pair q.1 ∧ w=gp q)
    (Disc : Set M) (hDisc : ∀ i, Disjoint Disc (Set.range (S.sph i).core))
    (UL UG : χ×Bool → Set SphereS2) (hUL : ∀ q, lp q∈UL q) (hUG : ∀ q, gp q∈UG q)
    (q : χ×Bool) :
    step3GuideArcImage S X q ⊆ (step3NeckGuideObstacle S pair L G Disc UL UG q)ᶜ := by
  rintro _ ⟨s,hs,rfl⟩ hbad
  rcases hbad with ((ho|hd)|(hL|hG))
  · exact step3GuideArcPt_avoid S X q s hs ho
  · exact Set.disjoint_left.mp (hDisc (pair q.1)) hd ⟨X.arcPt q s,rfl⟩
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hL
    obtain ⟨w,hw,he⟩ := hk
    have he' : (L k).core w = (S.sph (pair q.1)).core (X.arcPt q s) := he
    obtain ⟨hi,b,hp⟩ := hLonly k w (pair q.1) ⟨X.arcPt q s,he'.symm⟩
    subst w
    have hcross : (S.sph (pair q.1)).core (X.arcPt q s) = (S.sph (pair q.1)).core (x (k,b) b) := by
      rw [hi]; rw [hi] at he'
      exact he'.symm.trans (hLhit (k,b))
    have hpar := S.sph_inj _ hcross
    have hq := X.arcPt_eq_other_endpoint hi s hs b hpar
    apply hw
    refine ⟨(congrArg Prod.fst hq.1).symm,?_⟩
    rw [hq.1]; exact hUL (k,b)
  · obtain ⟨t,ht⟩ := mem_iUnion.mp hG
    obtain ⟨w,hw,he⟩ := ht
    have he' : (G t).core w = (S.sph (pair q.1)).core (X.arcPt q s) := he
    obtain ⟨hi,hp⟩ := hGonly t w (pair q.1) ⟨X.arcPt q s,he'.symm⟩
    subst w
    have hcross : (S.sph (pair q.1)).core (X.arcPt q s) = (S.sph (pair q.1)).core (x t (!t.2)) := by
      rw [hi]; rw [hi] at he'
      exact he'.symm.trans (hGhit t)
    have hpar := S.sph_inj _ hcross
    have hq := X.arcPt_eq_other_endpoint hi s hs (!t.2) hpar
    exact hw ⟨hq.1.symm,by rw [hq.1]; exact hUG t⟩

/-- Full locally finite clearance and sheet-flattening along both guide
arcs of every excess pair. Auxiliary cap neighborhoods are arbitrary
relative-open sets containing their hits. -/
theorem exists_step3NeckGuideTubes_of_endpoints
    (hfin : ∀ i, {k : χ | pair k=i}.Finite)
    (hinj : Function.Injective (fun a : (χ×Bool)×Bool => (pair a.1.1,x a.1 a.2)))
    (hx : ∀ q b, x q b∈step3GuideRegion S (pair q.1))
    (hne : ∀ i, (step3GuideRegion S i).Nonempty) (hproper : ∀ i, (step3GuideRegion S i)ᶜ.Nonempty)
    (hLhit : ∀ q : χ×Bool, (L q.1).core (lp q)=(S.sph (pair q.1)).core (x q q.2))
    (hGhit : ∀ q : χ×Bool, (G q).core (gp q)=(S.sph (pair q.1)).core (x q (!q.2)))
    (hLonly : ∀ (k : χ) (w : SphereS2) (i : ι), (L k).core w∈Set.range (S.sph i).core →
      i=pair k ∧ ∃ b : Bool, w=lp (k,b))
    (hGonly : ∀ (q : χ×Bool) (w : SphereS2) (i : ι), (G q).core w∈Set.range (S.sph i).core →
      i=pair q.1 ∧ w=gp q)
    (hLlf : LocallyFinite (fun k => Set.range (L k).core))
    (hGlf : LocallyFinite (fun q => Set.range (G q).core))
    (Disc : Set M) (hDiscClosed : IsClosed Disc) (hDisc : ∀ i, Disjoint Disc (Set.range (S.sph i).core))
    (UL UG : χ×Bool → Set SphereS2) (hUL : ∀ q, IsOpen (UL q)) (hUG : ∀ q, IsOpen (UG q))
    (hULhit : ∀ q, lp q∈UL q) (hUGhit : ∀ q, gp q∈UG q) :
    ∃ (V : χ×Bool → Set M) (ρ : χ×Bool → ℝ) (E : χ×Bool → Euc4 → M) (inv : χ×Bool → M → Euc4),
      (∀ q, IsCompact (closure (V q))) ∧ Pairwise (Disjoint on fun q => closure (V q)) ∧
      LocallyFinite (fun q => closure (V q)) ∧
      (∀ q, Disjoint (closure (V q)) (step3NeckGuideObstacle S pair L G Disc UL UG q)) ∧
      ∀ q, 0<ρ q ∧ ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (E q) ∧
        Set.InjOn (E q) (Metric.thickening (ρ q) step3GuideAxis) ∧
        (∀ z ∈ Metric.thickening (ρ q) step3GuideAxis,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (E q z) ∘ E q) z)) ∧
        E q '' Metric.thickening (ρ q) step3GuideAxis ⊆ V q ∧
        IsOpen (E q '' Metric.thickening (ρ q) step3GuideAxis) ∧
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (inv q) (E q '' Metric.thickening (ρ q) step3GuideAxis) ∧
        (∀ z ∈ Metric.thickening (ρ q) step3GuideAxis, inv q (E q z)=z) ∧
        (∀ y ∈ E q '' Metric.thickening (ρ q) step3GuideAxis, E q (inv q y)=y) ∧
        (∀ y ∈ E q '' Metric.thickening (ρ q) step3GuideAxis, inv q y ∈ Metric.thickening (ρ q) step3GuideAxis) ∧
        E q (step3GuideAxisParam (if q.2 then 1 else -1)) = (L q.1).core (lp q) ∧
        E q (step3GuideAxisParam (if q.2 then -1 else 1)) = (G q).core (gp q) ∧
        (∀ z ∈ Metric.thickening (ρ q) step3GuideAxis,
          E q z ∈ Set.range (S.sph (pair q.1)).core ↔ z 0=0 ∧ z 1=0) := by
  let pair' : χ×Bool → ι := fun q => pair q.1
  let Z : ι → Set SphereS2 := fun _ => ∅
  have hfin' : ∀ i, {q : χ×Bool | pair' q=i}.Finite := step3_neck_incidence_finite pair hfin
  obtain ⟨X⟩ := exists_step3_sphereArcStrips_guideRegion_4d S pair' x Z hfin' hinj
    (fun q b => ⟨hx q b,Set.notMem_empty _⟩) hne hproper (fun _ => Set.finite_empty)
  let O := fun q => (step3NeckGuideObstacle S pair L G Disc UL UG q)ᶜ
  have hO : ∀ q, IsOpen (O q) := fun q =>
    (step3NeckGuideObstacle_closed S pair L G Disc hDiscClosed hLlf hGlf UL UG hUL hUG q).isOpen_compl
  have hArc := step3NeckGuideArc_avoids_obstacle S pair L G lp gp x X hLhit hGhit hLonly hGonly Disc hDisc UL UG hULhit hUGhit
  obtain ⟨V,ρ,E,inv,hVc,hVpw,hVlf,hVsub,hE⟩ := exists_step3GuideTubeFamily_4d S X hfin' O hO hArc
  refine ⟨V,ρ,E,inv,hVc,hVpw,hVlf,fun q => Set.disjoint_left.mpr (fun y hy => hVsub q hy),?_⟩
  intro q
  obtain ⟨hr,hsm,hinj',hbij,hsub,ho,hinv,hl,hh,hm,haxis,hs⟩ := hE q
  refine ⟨hr,hsm,hinj',hbij,hsub,ho,hinv,hl,hh,hm,?_,?_,hs⟩
  · rw [haxis,step3GuideArcPt,X.arcPt_endpoint]
    exact (hLhit q).symm
  · have hsign : (if q.2 then (-1:ℝ) else 1) = if !q.2 then 1 else -1 := by cases q.2 <;> rfl
    rw [hsign,haxis,step3GuideArcPt,X.arcPt_endpoint]
    exact (hGhit q).symm

end NeckGuides
#print axioms step3NeckGuide_hitSet_finite
#print axioms exists_step3NeckGuideTubes_of_endpoints
end Poincare4DModern.Outer
