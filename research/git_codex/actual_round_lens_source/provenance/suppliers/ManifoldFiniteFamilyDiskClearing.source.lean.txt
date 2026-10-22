import ManifoldDiskPosition

/-! Finite actual clearing of a finite family in a smooth four-manifold.
Each step is the constructed manifold Casson move in the complement of
all other full disks. Local endpoint maps are only locally smooth, and
the surface source retains an arbitrary model with corners. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Poincare4D.ManifoldArcRealization.FiniteFamilyDiskClearing
open Set Filter Metric Topology
open Poincare4D.CleanArcRealization Poincare4D.CoreReembedding
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [T2Space M]
  [ChartedSpace H' M] {J : ModelWithCorners ℝ E H'}
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
variable {I : ModelWithCorners ℝ ℂ H}
variable {ι : Type*} [Fintype ι]

def otherDisks (δ : ι → ℂ → M) (i : ι) : Set M :=
  ⋃ j, ⋃ (_ : j≠i), δ j '' closedBall (0 : ℂ) 1

def boundaries (δ : ι → ℂ → M) : Set M :=
  ⋃ j, δ j '' sphere (0 : ℂ) 1

/-- Complete boundary fibers and actual source germs are preserved. This
is retained for the subsequent Whitney boundary-neighborhood construction. -/
def BoundaryAgreement (f g : N → M) (δ : ι → ℂ → M) : Prop :=
  (∀ x y,y∈boundaries δ → (g x=y ↔ f x=y)) ∧
    ∀ x,f x∈boundaries δ → g=ᶠ[𝓝 x] f

omit [TopologicalSpace M] [T2Space M] [Fintype ι] in
theorem BoundaryAgreement.refl (f : N → M) (δ : ι → ℂ → M) :
    BoundaryAgreement f f δ := ⟨fun _ _ _ => Iff.rfl,fun _ _ => Filter.EventuallyEq.refl _ _⟩

omit [TopologicalSpace M] [T2Space M] [Fintype ι] in
theorem BoundaryAgreement.trans {f g k : N → M} {δ : ι → ℂ → M}
    (hfg : BoundaryAgreement f g δ) (hgk : BoundaryAgreement g k δ) : BoundaryAgreement f k δ := by
  refine ⟨fun x y hy => (hgk.1 x y hy).trans (hfg.1 x y hy),?_⟩
  intro x hx
  have he : g x=f x := (hfg.2 x hx).self_of_nhds
  exact (hgk.2 x (he ▸ hx)).trans (hfg.2 x hx)

theorem otherDisks_closed (δ : ι → ℂ → M) (hδ : ∀ i,ContinuousOn (δ i) (closedBall (0 : ℂ) 1)) (i : ι) :
    IsClosed (otherDisks δ i) :=
  (isCompact_iUnion (fun j => isCompact_iUnion
    (fun _ : j≠i => (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hδ j)))).isClosed

theorem boundaries_closed (δ : ι → ℂ → M) (hδ : ∀ i,ContinuousOn (δ i) (closedBall (0 : ℂ) 1)) :
    IsClosed (boundaries δ) :=
  (isCompact_iUnion (fun j => (isCompact_sphere (0 : ℂ) 1).image_of_continuousOn ((hδ j).mono sphere_subset_closedBall))).isClosed

omit [TopologicalSpace M] [T2Space M] [Fintype ι] in
theorem mem_otherDisks {δ : ι → ℂ → M} {i j : ι} (hji : j≠i)
    {z : ℂ} (hz : ‖z‖≤1) : δ j z∈otherDisks δ i :=
  mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hji,⟨z,mem_closedBall_zero_iff.mpr hz,rfl⟩⟩⟩

omit [TopologicalSpace M] [T2Space M] in
theorem finite_hits_otherDisks (δ : ι → ℂ → M)
    (hcross : ∀ i j,i≠j → {z : ℂ | ‖z‖<1 ∧ δ i z∈δ j '' closedBall (0 : ℂ) 1}.Finite)
    (i : ι) : {z : ℂ | ‖z‖<1 ∧ δ i z∈otherDisks δ i}.Finite := by
  have h : (⋃ j, ⋃ (_ : j≠i), {z : ℂ | ‖z‖<1 ∧ δ i z∈δ j '' closedBall (0 : ℂ) 1}).Finite :=
    Set.finite_iUnion (fun j => Set.finite_iUnion_of_subsingleton.mpr (fun hji => hcross i j hji.symm))
  apply h.subset
  rintro z ⟨hz,hm⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  obtain ⟨hji,hzj⟩ := mem_iUnion.mp hj
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hji,⟨hz,hzj⟩⟩⟩

/-- Ordinary intersections with the surface avoid intersections of two
auxiliary disks. The disks themselves may intersect each other finitely. -/
structure FamilyPosition (f : C(N,M)) (δ : ι → ℂ → M)
    (E : ι → Set ℂ) (q : ι → ℂ) : Prop where
  position : ∀ i,Position (I:=I) (J:=J) f (δ i) (E i) (q i)
  no_triples : ∀ i p,p∈interiorHits f (δ i) → δ i p∉otherDisks δ i

/-- The rank counts actual disk parameters together with the disk index. -/
def allHits (f : N → M) (δ : ι → ℂ → M) : Set (ι × ℂ) :=
  {v | v.2∈interiorHits f (δ v.1)}

omit [T2Space M] in
theorem FamilyPosition.finite_allHits {f : C(N,M)} {δ : ι → ℂ → M}
    {E : ι → Set ℂ} {q : ι → ℂ} (hf : FamilyPosition (I:=I) (J:=J) f δ E q) : (allHits f δ).Finite := by
  have h : (⋃ i, (fun z : ℂ => (i,z)) '' interiorHits f (δ i)).Finite :=
    Set.finite_iUnion (fun i => ((hf.position i).finite_hits).image _)
  apply h.subset
  rintro ⟨i,z⟩ hz
  exact mem_iUnion.mpr ⟨i,⟨z,hz,rfl⟩⟩

variable [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ M] [CompactSpace M]
  [T2Space N] [CompactlyCoherentSpace M]

/-- One genuine protected move decreases the total number of actual
intersections and preserves every other disk's complete intersection set. -/
theorem exists_family_step
    (hdim : Module.finrank ℝ E=4)
    (metric : DifferentialGeometry.SmoothRiemannianMetric J M)
    (δ : ι → ℂ → M) (hδcont : ∀ i,ContinuousOn (δ i) (closedBall (0 : ℂ) 1))
    (E : ι → Set ℂ) (hE : ∀ i,(E i).Finite) (hδ : ∀ i,ContMDiffOn 𝓘(ℝ,ℂ) J ∞ (δ i) (E i)ᶜ)
    (hδimm : ∀ i z,‖z‖≤1 → z∉E i → Function.Injective (mfderiv 𝓘(ℝ,ℂ) J (δ i) z))
    (hδunique : ∀ i z,‖z‖≤1 → z∉E i → ∀ w,‖w‖≤1 → δ i w=δ i z → w=z)
    (hcross : ∀ i j,i≠j → {z : ℂ | ‖z‖<1 ∧ δ i z∈δ j '' closedBall (0 : ℂ) 1}.Finite)
    (q : ι → ℂ) (hq : ∀ i,‖q i‖=1) (hqE : ∀ i,q i∉E i)
    (hqother : ∀ i,δ i (q i)∉otherDisks δ i)
    (f : C(N,M)) (hf : FamilyPosition (I:=I) (J:=J) f δ E q) (hne : (allHits f δ).Nonempty)
    (P : Set N) (hP : ∀ x∈P,f x∈boundaries δ) :
    ∃ g : C(N,M),FamilyPosition (I:=I) (J:=J) g δ E q ∧
      (allHits g δ).ncard < (allHits f δ).ncard ∧
      Nonempty (f.HomotopyRel g P) ∧ (∀ x∈P,g x=f x) ∧ BoundaryAgreement f g δ ∧ RegularStep (I:=I) (J:=J) P f g := by
  classical
  obtain ⟨⟨i,p⟩,hp⟩ := hne
  obtain ⟨hpE,⟨a⟩⟩ := (hf.position i).interior p hp
  obtain ⟨b⟩ := (hf.position i).exit
  have hpne : δ i p≠δ i (q i) := by
    intro he
    have heq := hδunique i p hp.1.le hpE (q i) (hq i).le he.symm
    have hn : ‖p‖=1 := heq ▸ hq i
    exact (lt_irrefl 1) (hn ▸ hp.1)
  have hcenters : a.chart.symm 0≠b.chart.symm 0 := by
    intro he
    exact hpne (a.center_value.symm.trans ((congrArg f he).trans b.center_value))
  obtain ⟨Va,Vb,hVa,hVb,hxa,hxb,hdis⟩ := t2_separation hcenters
  let a₀ := a.restrict Va hVa hxa
  let b₀ := b.restrict Vb hVb hxb
  have hab₀ : Disjoint a₀.chart.source b₀.chart.source :=
    hdis.mono (fun _ hx => hx.2) (fun _ hx => hx.2)
  let U : Set N := f ⁻¹' (boundaries δ)ᶜ
  have hU : IsOpen U :=
    (boundaries_closed δ hδcont).isOpen_compl.preimage f.continuous
  have hcenterU : a₀.chart.symm 0∈U := by
    intro hbnd
    obtain ⟨j,hj⟩ := mem_iUnion.mp hbnd
    obtain ⟨z,hz,hzval⟩ := hj
    have he : δ j z=δ i p := hzval.trans a₀.center_value
    by_cases hji : j=i
    · subst j
      have hzp := hδunique i p hp.1.le hpE z (mem_sphere_zero_iff_norm.mp hz).le he
      have hn : ‖p‖=1 := hzp ▸ mem_sphere_zero_iff_norm.mp hz
      exact (lt_irrefl 1) (hn ▸ hp.1)
    · exact hf.no_triples i p hp (he ▸ mem_otherDisks hji (mem_sphere_zero_iff_norm.mp hz).le)
  obtain ⟨F,hF,hu,hd⟩ := (hf.position i).normal
  obtain ⟨β,hβ0,_,hresult⟩ := exists_manifold_protected_unit_disk_clearing hdim metric
    (δ i) (hδcont i) (E i) (hE i) (hδ i) (hδimm i) (hδunique i) p (q i) hp.1 (hq i) hpE (hqE i)
    a₀.param b₀.param a₀.smoothSet b₀.smoothSet a₀.isOpen_smoothSet b₀.isOpen_smoothSet
    a₀.zero_mem_smoothSet b₀.zero_mem_smoothSet a₀.smooth b₀.smooth a₀.center a₀.regular a₀.transverse b₀.transverse
    b₀.boundary a₀.chart b₀.chart a₀.zero_mem b₀.zero_mem hab₀
    f (hf.position i).smooth (hf.position i).immersion (hf.position i).proper
    a₀.formula b₀.formula a₀.unique b₀.unique (hf.position i).finite_hits hF hu hd U hU hcenterU
    (otherDisks δ i) (otherDisks_closed δ hδcont i)
    (finite_hits_otherDisks δ hcross i) (hf.no_triples i p hp) (hqother i)
  obtain ⟨G,hG,hGi,hGp,hG0,hK,a₁,b₁,C,r,hr,hCO,_,haU,_,_,_,hstart,_,_,hinside,
    hfix,hgerm,_,hclear,hremoved,_,F',hF',hu',hd'⟩ := hresult
  let g := G 1
  have hs : ContMDiff I J ∞ g :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hpre (j : ι) (x : N) (z : ℂ) (hz : ‖z‖≤1) (he : g x=δ j z) :
      x∉a₁.source ∧ f x=δ j z := by
    by_cases hji : j=i
    · subst j
      exact (hclear x (⟨z,mem_closedBall_zero_iff.mpr hz⟩ : UnitSourceDisk)).mp he
    · have hx : x∉a₁.source := by
        intro hxa
        exact hinside 1 x hxa (he ▸ mem_otherDisks hji hz)
      exact ⟨hx,(hfix 1 x hx).symm.trans he⟩
  have hsubset (j : ι) : interiorHits g (δ j)⊆interiorHits f (δ j) := by
    rintro z ⟨hz,⟨x,hx⟩⟩
    exact ⟨hz,⟨x,(hpre j x z hz.le hx).2⟩⟩
  have hgone : p∉interiorHits g (δ i) := by
    rintro ⟨_,⟨x,hx⟩⟩
    exact hremoved (⟨p,mem_closedBall_zero_iff.mpr hp.1.le⟩ : UnitSourceDisk)
      hβ0.symm ⟨x,hx.trans hβ0.symm⟩
  have hless : (allHits g δ).ncard<(allHits f δ).ncard := by
    apply Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨fun v hv => hsubset v.1 hv,?_⟩)
      hf.finite_allHits
    intro he
    change allHits g δ=allHits f δ at he
    have hn : (i,p)∈allHits g δ := by rw [he]; exact hp
    exact hgone hn
  have hpositions (j : ι) : Position (I:=I) (J:=J) g (δ j) (E j) (q j) := by
    have hgood : ∀ z∈interiorHits g (δ j),z∉E j ∧ Nonempty (StartData (I:=I) (J:=J) g (δ j) z) := by
      intro z hz
      obtain ⟨hzE,⟨d⟩⟩ := (hf.position j).interior z (hsubset j hz)
      refine ⟨hzE,?_⟩
      obtain ⟨x,hx⟩ := hz.2
      have hh := hpre j x z hz.1.le hx
      have hxcenter : x=d.chart.symm 0 := d.unique x hh.2
      have hnot : d.chart.symm 0∉a₁.source := hxcenter ▸ hh.1
      apply d.transfer
      · filter_upwards [hgerm _ hnot] with y hy
        exact hy 1
      · exact fun y hy => d.unique y (hpre j y z hz.1.le hy).2
    obtain ⟨d⟩ := (hf.position j).exit
    have hdU : d.chart.symm 0∉U := by
      intro hh
      exact hh (mem_iUnion.mpr ⟨j,⟨q j,mem_sphere_zero_iff_norm.mpr (hq j),d.center_value.symm⟩⟩)
    have hdnot : d.chart.symm 0∉a₁.source := fun hh => hdU (haU hh)
    have hdEq : g=ᶠ[𝓝 (d.chart.symm 0)] f := by
      filter_upwards [hgerm _ hdnot] with y hy
      exact hy 1
    exact ⟨hs,hGi 1,hGp 1,⟨F',hF',hu',hd'⟩,(hf.position j).finite_hits.subset (hsubset j),
      hgood,d.transfer hdEq (fun y hy => d.unique y (hpre j y (q j) (hq j).le hy).2)⟩
  have hprotected (t : ℝ) (x : N) (hx : x∈P) : G t x=f x := by
    apply hfix t x
    intro hxa
    exact haU hxa (hP x hx)
  have hboundaryAgreement : BoundaryAgreement f g δ := by
    have hnot (x : N) (hx : f x∈boundaries δ) : x∉a₁.source :=
      fun hxa => haU hxa hx
    refine ⟨?_,?_⟩
    · intro x y hy
      constructor
      · intro he
        obtain ⟨j,hj⟩ := mem_iUnion.mp hy
        obtain ⟨z,hz,rfl⟩ := hj
        exact (hpre j x z (mem_sphere_zero_iff_norm.mp hz).le he).2
      · intro he
        exact (hfix 1 x (hnot x (he ▸ hy))).trans he
    · intro x hx
      filter_upwards [hgerm x (hnot x hx)] with y hy
      exact hy 1
  let H : f.HomotopyRel g P :=
    { toFun := fun z => G z.1.val z.2
      continuous_toFun := hG.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := hG0
      map_one_left := fun _ => rfl
      prop' := fun t x hx => hprotected t.val x hx }
  refine ⟨g,⟨hpositions,fun j z hz => hf.no_triples j z (hsubset j hz)⟩,
    hless,⟨H⟩,hprotected 1,hboundaryAgreement,?_⟩
  obtain ⟨K,hK,_,hKfix⟩ := hK
  exact ⟨G,hG,hGi,hGp,hG0,(fun _ => rfl),⟨K,hK,hKfix⟩,hprotected⟩

/-- Clear every disk in the finite family by genuine regular Casson
steps. M protection is constructed at each step, rather than assuming
that a clearing operation for one disk preserves the previously cleared ones. -/
theorem exists_finite_family_clearing
    (hdim : Module.finrank ℝ E=4)
    (metric : DifferentialGeometry.SmoothRiemannianMetric J M)
    (δ : ι → ℂ → M) (hδcont : ∀ i,ContinuousOn (δ i) (closedBall (0 : ℂ) 1))
    (E : ι → Set ℂ) (hE : ∀ i,(E i).Finite) (hδ : ∀ i,ContMDiffOn 𝓘(ℝ,ℂ) J ∞ (δ i) (E i)ᶜ)
    (hδimm : ∀ i z,‖z‖≤1 → z∉E i → Function.Injective (mfderiv 𝓘(ℝ,ℂ) J (δ i) z))
    (hδunique : ∀ i z,‖z‖≤1 → z∉E i → ∀ w,‖w‖≤1 → δ i w=δ i z → w=z)
    (hcross : ∀ i j,i≠j → {z : ℂ | ‖z‖<1 ∧ δ i z∈δ j '' closedBall (0 : ℂ) 1}.Finite)
    (q : ι → ℂ) (hq : ∀ i,‖q i‖=1) (hqE : ∀ i,q i∉E i)
    (hqother : ∀ i,δ i (q i)∉otherDisks δ i)
    (f : C(N,M)) (hf : FamilyPosition (I:=I) (J:=J) f δ E q)
    (P : Set N) (hP : ∀ x∈P,f x∈boundaries δ) :
    ∃ g : C(N,M),FamilyPosition (I:=I) (J:=J) g δ E q ∧
      (∀ i,Disjoint (range g) (δ i '' ball (0 : ℂ) 1)) ∧
      Nonempty (f.HomotopyRel g P) ∧ (∀ x∈P,g x=f x) ∧
      BoundaryAgreement f g δ ∧ Relation.ReflTransGen (RegularStep (I:=I) (J:=J) P) f g := by
  have hmain : ∀ n : ℕ,∀ f : C(N,M),FamilyPosition (I:=I) (J:=J) f δ E q →
      (allHits f δ).ncard=n → (∀ x∈P,f x∈boundaries δ) →
      ∃ g : C(N,M),FamilyPosition (I:=I) (J:=J) g δ E q ∧
        (∀ i,Disjoint (range g) (δ i '' ball (0 : ℂ) 1)) ∧
        Nonempty (f.HomotopyRel g P) ∧ (∀ x∈P,g x=f x) ∧
        BoundaryAgreement f g δ ∧ Relation.ReflTransGen (RegularStep (I:=I) (J:=J) P) f g := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hf hn hP
      by_cases hempty : allHits f δ=∅
      · have hc (i : ι) : interiorHits f (δ i)=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          have hh : (i,z)∈allHits f δ := hz
          exact (hempty ▸ hh : (i,z)∈(∅ : Set (ι × ℂ)))
        exact ⟨f,hf,(fun i => no_interior_intersections (hc i)),
          ⟨ContinuousMap.HomotopyRel.refl f P⟩,(fun _ _ => rfl),BoundaryAgreement.refl f δ,Relation.ReflTransGen.refl⟩
      · obtain ⟨g,hg,hless,⟨H⟩,hfix,hagree,hstep⟩ := exists_family_step
          hdim metric δ hδcont E hE hδ hδimm hδunique hcross q hq hqE hqother f hf
          (nonempty_iff_ne_empty.mpr hempty) P hP
        have hless' : (allHits g δ).ncard<n := hn ▸ hless
        have hPg : ∀ x∈P,g x∈boundaries δ := by
          intro x hx
          rw [hfix x hx]
          exact hP x hx
        obtain ⟨k,hk,hkclear,⟨H'⟩,hfix',hagree',hchain⟩ :=
          ih (allHits g δ).ncard hless' g hg rfl hPg
        exact ⟨k,hk,hkclear,⟨H.trans H'⟩,
          (fun x hx => (hfix' x hx).trans (hfix x hx)),hagree.trans hagree',
          (Relation.ReflTransGen.single hstep).trans hchain⟩
  exact hmain (allHits f δ).ncard f hf rfl hP

end Poincare4D.ManifoldArcRealization.FiniteFamilyDiskClearing
