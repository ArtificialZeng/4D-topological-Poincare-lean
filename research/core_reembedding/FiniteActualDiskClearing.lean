import ActualUnitDiskClearing
import Mathlib.Topology.Homotopy.Basic

/-! Finite actual Casson clearing. The induction input consists of original
immersed disk data and literal local parametrizations at its transverse
intersections and one boundary exit. Each step constructs the actual
Casson move, preserves the remaining germs and strictly decreases the
finite set of interior intersection parameters. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.FiniteActualDiskClearing
open Set Filter Metric Topology
open Poincare4D.CleanArcRealization
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open ActualArcDiskClearing ActualNormalDiskClearing ActualUnitDiskClearing CleanDiskExitArc
open scoped ContDiff Manifold
abbrev Ambient := ℂ × ℂ
variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℝ,ℂ) ∞ N]

/-- Literal local data at one actual transverse interior intersection. -/
structure StartData (f : N → Ambient) (δ : ℂ → Ambient) (p : ℂ) where
  chart : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) N ℂ ∞
  zero_mem : (0 : ℂ)∈chart.target
  param : ℂ → Ambient
  smooth : ContDiff ℝ ∞ param
  center : param 0=δ p
  formula : ∀ x∈chart.source,f x=param (chart x)
  regular : Function.Injective (fderiv ℝ param 0)
  transverse : Disjoint (LinearMap.range (fderiv ℝ δ p).toLinearMap)
    (LinearMap.range (fderiv ℝ param 0).toLinearMap)
  unique : ∀ x,f x=δ p → x=chart.symm 0

/-- Literal local data at an ordinary boundary exit. -/
structure ExitData (f : N → Ambient) (δ : ℂ → Ambient) (q : ℂ) where
  chart : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) N ℂ ∞
  zero_mem : (0 : ℂ)∈chart.target
  param : ℂ → Ambient
  smooth : ContDiff ℝ ∞ param
  center : param 0=δ q
  formula : ∀ x∈chart.source,f x=param (chart x)
  transverse : fderiv ℝ param 0 Complex.I∉LinearMap.range (fderiv ℝ δ q).toLinearMap
  boundary : ∀ᶠ u : ℝ in 𝓝 0,param (u : ℂ)=δ (boundaryCurve q u)
  unique : ∀ x,f x=δ q → x=chart.symm 0

def interiorHits (f : N → Ambient) (δ : ℂ → Ambient) : Set ℂ :=
  {z | ‖z‖<1 ∧ δ z∈range f}

/-- The maintained geometric state. No desired next move, final map or
homotopy is part of this predicate. -/
structure Position (f : C(N,Ambient)) (δ : ℂ → Ambient) (E : Set ℂ) (q : ℂ) : Prop where
  smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ f
  immersion : ∀ x,IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x
  proper : IsProperMap f
  normal : ∃ F : Set N,F.Finite ∧ (∀ x∉F,∀ y,f y=f x → y=x) ∧
    ∀ x∈F,DoubleDifferentialData f (f x)
  finite_hits : (interiorHits f δ).Finite
  interior : ∀ p∈interiorHits f δ,p∉E ∧ Nonempty (StartData f δ p)
  exit : Nonempty (ExitData f δ q)

/-- An actually constructed smooth regular step, retained in the finite
chain so the output records more than continuous homotopy alone. -/
def RegularStep (P : Set N) (f g : C(N,Ambient)) : Prop :=
  ∃ G : ℝ → C(N,Ambient),
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,Ambient) ∞ (fun z : ℝ × N => G z.1 z.2) ∧
    (∀ t x,IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) (G t) x) ∧
    (∀ t,IsProperMap (G t)) ∧ (∀ x,G 0 x=f x) ∧ (∀ x,G 1 x=g x) ∧
    (∃ K : Set N,IsCompact K ∧ ∀ t x,x∉K → G t x=f x) ∧
    ∀ t x,x∈P → G t x=f x

omit [T2Space N] [IsManifold 𝓘(ℝ,ℂ) ∞ N] in
theorem StartData.center_value {f : N → Ambient} {δ : ℂ → Ambient} {p : ℂ}
    (a : StartData f δ p) : f (a.chart.symm 0)=δ p := by
  have hh := a.formula _ (a.chart.map_target a.zero_mem)
  have he : a.chart (a.chart.symm 0)=0 := a.chart.right_inv a.zero_mem
  exact hh.trans ((congrArg a.param he).trans a.center)

omit [T2Space N] [IsManifold 𝓘(ℝ,ℂ) ∞ N] in
theorem ExitData.center_value {f : N → Ambient} {δ : ℂ → Ambient} {q : ℂ}
    (b : ExitData f δ q) : f (b.chart.symm 0)=δ q := by
  have hh := b.formula _ (b.chart.map_target b.zero_mem)
  have he : b.chart (b.chart.symm 0)=0 := b.chart.right_inv b.zero_mem
  exact hh.trans ((congrArg b.param he).trans b.center)

omit [T2Space N] [IsManifold 𝓘(ℝ,ℂ) ∞ N] in
def StartData.restrict {f : N → Ambient} {δ : ℂ → Ambient} {p : ℂ}
    (a : StartData f δ p) (U : Set N) (hU : IsOpen U) (hx : a.chart.symm 0∈U) :
    StartData f δ p where
  chart := restrictSourceOpen a.chart U hU
  zero_mem := zero_mem_restrictSourceOpen_target a.chart a.zero_mem U hU hx
  param := a.param
  smooth := a.smooth
  center := a.center
  formula := fun x hx => a.formula x hx.1
  regular := a.regular
  transverse := a.transverse
  unique := a.unique

omit [T2Space N] [IsManifold 𝓘(ℝ,ℂ) ∞ N] in
def ExitData.restrict {f : N → Ambient} {δ : ℂ → Ambient} {q : ℂ}
    (b : ExitData f δ q) (U : Set N) (hU : IsOpen U) (hx : b.chart.symm 0∈U) :
    ExitData f δ q where
  chart := restrictSourceOpen b.chart U hU
  zero_mem := zero_mem_restrictSourceOpen_target b.chart b.zero_mem U hU hx
  param := b.param
  smooth := b.smooth
  center := b.center
  formula := fun x hx => b.formula x hx.1
  transverse := b.transverse
  boundary := b.boundary
  unique := b.unique

omit [T2Space N] [IsManifold 𝓘(ℝ,ℂ) ∞ N] in
theorem StartData.transfer {f g : N → Ambient} {δ : ℂ → Ambient} {p : ℂ}
    (a : StartData f δ p) (heq : g =ᶠ[𝓝 (a.chart.symm 0)] f)
    (hunique : ∀ x,g x=δ p → x=a.chart.symm 0) : Nonempty (StartData g δ p) := by
  obtain ⟨U,hU,hUopen,hx⟩ := mem_nhds_iff.mp heq
  let b := a.restrict U hUopen hx
  exact ⟨{ chart := b.chart
           zero_mem := b.zero_mem
           param := a.param
           smooth := a.smooth
           center := a.center
           formula := fun x hx => (hU hx.2).trans (a.formula x hx.1)
           regular := a.regular
           transverse := a.transverse
           unique := hunique }⟩

omit [T2Space N] [IsManifold 𝓘(ℝ,ℂ) ∞ N] in
theorem ExitData.transfer {f g : N → Ambient} {δ : ℂ → Ambient} {q : ℂ}
    (b : ExitData f δ q) (heq : g =ᶠ[𝓝 (b.chart.symm 0)] f)
    (hunique : ∀ x,g x=δ q → x=b.chart.symm 0) : Nonempty (ExitData g δ q) := by
  obtain ⟨U,hU,hUopen,hx⟩ := mem_nhds_iff.mp heq
  let a := b.restrict U hUopen hx
  exact ⟨{ chart := a.chart
           zero_mem := a.zero_mem
           param := b.param
           smooth := b.smooth
           center := b.center
           formula := fun x hx => (hU hx.2).trans (b.formula x hx.1)
           transverse := b.transverse
           boundary := b.boundary
           unique := hunique }⟩

/-- One actual geometric step preserves every item needed to repeat the
construction. The finite rank decreases and the entire prescribed part of
the original boundary preimage remains fixed through the homotopy. -/
theorem exists_step
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    (hδimm : ∀ z,‖z‖≤1 → Function.Injective (fderiv ℝ δ z))
    (E : Set ℂ) (hE : E.Finite)
    (hδunique : ∀ z,‖z‖≤1 → z∉E → ∀ w,‖w‖≤1 → δ w=δ z → w=z)
    (q : ℂ) (hq : ‖q‖=1) (hqE : q∉E)
    (f : C(N,Ambient)) (hf : Position f δ E q) (hne : (interiorHits f δ).Nonempty)
    (P : Set N) (hP : ∀ x∈P,f x∈δ '' sphere (0 : ℂ) 1) :
    ∃ g : C(N,Ambient), Position g δ E q ∧
      (interiorHits g δ).ncard < (interiorHits f δ).ncard ∧
      Nonempty (f.HomotopyRel g P) ∧ (∀ x∈P,g x=f x) ∧ RegularStep P f g := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hpE,⟨a⟩⟩ := hf.interior p hp
  obtain ⟨b⟩ := hf.exit
  have hδpq : δ p≠δ q := by
    intro he
    have hqp := hδunique p hp.1.le hpE q hq.le he.symm
    have hn : ‖p‖=1 := hqp ▸ hq
    exact (lt_irrefl 1) (hn ▸ hp.1)
  have habcenters : a.chart.symm 0≠b.chart.symm 0 := by
    intro he
    apply hδpq
    exact a.center_value.symm.trans ((congrArg f he).trans b.center_value)
  obtain ⟨Va,Vb,hVa,hVb,hxa,hxb,hdis⟩ := t2_separation habcenters
  let a₀ := a.restrict Va hVa hxa
  let b₀ := b.restrict Vb hVb hxb
  have hab₀ : Disjoint a₀.chart.source b₀.chart.source :=
    hdis.mono (fun _ hx => hx.2) (fun _ hx => hx.2)
  let U : Set N := f ⁻¹' (δ '' sphere (0 : ℂ) 1)ᶜ
  have hU : IsOpen U := isOpen_avoiding_auxiliary_boundary f f.continuous δ hδ.continuous
  have hcenterU : a₀.chart.symm 0∈U := source_center_avoids_auxiliary_boundary
    f δ (a₀.chart.symm 0) p hp.1 a₀.center_value
      (fun z hz he => hδunique p hp.1.le hpE z (mem_closedBall_zero_iff.mp hz) he)
  obtain ⟨F,hF,hu,hd⟩ := hf.normal
  obtain ⟨β,hβ0,_,hresult⟩ := exists_actual_unit_disk_clearing_within
    δ hδ hδimm E hE hδunique p q hp.1 hq hpE hqE
    a₀.param b₀.param a₀.smooth b₀.smooth a₀.center a₀.regular a₀.transverse b₀.transverse
    b₀.boundary a₀.chart b₀.chart a₀.zero_mem b₀.zero_mem hab₀
    f hf.smooth hf.immersion hf.proper a₀.formula b₀.formula a₀.unique b₀.unique
    hf.finite_hits hF hu hd U hU hcenterU
  obtain ⟨G,hG,hGi,hGp,hG0,hK,a₁,b₁,C,r,hr,_,haU,_,_,_,_,_,_,hfix,hgerm,
    hGF,hclear,hremoved,_,F',hF',hu',hd',_⟩ := hresult
  let g := G 1
  have hs : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ g :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hpre (x : N) (z : ℂ) (hz : ‖z‖≤1) (he : g x=δ z) :
      x∉a₁.source ∧ f x=δ z :=
    (hclear x (⟨z,mem_closedBall_zero_iff.mpr hz⟩ : UnitSourceDisk)).mp he
  have hsubset : interiorHits g δ ⊆ interiorHits f δ := by
    rintro z ⟨hz,⟨x,hx⟩⟩
    exact ⟨hz,⟨x,(hpre x z hz.le hx).2⟩⟩
  have hgone : p∉interiorHits g δ := by
    rintro ⟨_,⟨x,hx⟩⟩
    have hdisk : δ (⟨p,mem_closedBall_zero_iff.mpr hp.1.le⟩ : UnitSourceDisk).val=β 0 := hβ0.symm
    exact hremoved _ hdisk ⟨x,hx.trans hβ0.symm⟩
  have hless : (interiorHits g δ).ncard < (interiorHits f δ).ncard := by
    apply Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hsubset,?_⟩) hf.finite_hits
    intro he
    exact hgone (he.symm ▸ hp)
  have hgood : ∀ z∈interiorHits g δ,z∉E ∧ Nonempty (StartData g δ z) := by
    intro z hz
    obtain ⟨hzE,⟨d⟩⟩ := hf.interior z (hsubset hz)
    refine ⟨hzE,?_⟩
    obtain ⟨x,hx⟩ := hz.2
    have hxpre := hpre x z hz.1.le hx
    have hxcenter : x=d.chart.symm 0 := d.unique x hxpre.2
    have hcenternotin : d.chart.symm 0∉a₁.source := hxcenter ▸ hxpre.1
    have heq : g =ᶠ[𝓝 (d.chart.symm 0)] f := by
      filter_upwards [hgerm _ hcenternotin] with y hy
      exact hy 1
    exact d.transfer heq (fun y hy => d.unique y (hpre y z hz.1.le hy).2)
  have hbnU : b.chart.symm 0∉U := by
    intro h
    apply h
    exact ⟨q,mem_sphere_zero_iff_norm.mpr hq,b.center_value.symm⟩
  have hbnotin : b.chart.symm 0∉a₁.source := fun hh => hbnU (haU hh)
  have hbEq : g =ᶠ[𝓝 (b.chart.symm 0)] f := by
    filter_upwards [hgerm _ hbnotin] with y hy
    exact hy 1
  have hgoodExit : Nonempty (ExitData g δ q) :=
    b.transfer hbEq (fun y hy => b.unique y (hpre y q hq.le hy).2)
  have hprotected (t : ℝ) (x : N) (hx : x∈P) : G t x=f x := by
    apply hfix t x
    intro hxa
    exact haU hxa (hP x hx)
  let H : f.HomotopyRel g P :=
    { toFun := fun z => G z.1.val z.2
      continuous_toFun := hG.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := hG0
      map_one_left := fun _ => rfl
      prop' := fun t x hx => hprotected t.val x hx }
  refine ⟨g,⟨hs,hGi 1,hGp 1,⟨F',hF',hu',hd'⟩,hf.finite_hits.subset hsubset,hgood,hgoodExit⟩,
    hless,⟨H⟩,hprotected 1,?_⟩
  obtain ⟨K,hK,_,hKfix⟩ := hK
  exact ⟨G,hG,hGi,hGp,hG0,(fun _ => rfl),⟨K,hK,hKfix⟩,hprotected⟩

/-- Finite actual clearing of every interior intersection. Every recursive
step is the constructed Casson move above; the finite chain consists of
proper compactly supported smooth regular homotopies, and its continuous
concatenation fixes the entire prescribed boundary preimage. -/
theorem exists_finite_clearing
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    (hδimm : ∀ z,‖z‖≤1 → Function.Injective (fderiv ℝ δ z))
    (E : Set ℂ) (hE : E.Finite)
    (hδunique : ∀ z,‖z‖≤1 → z∉E → ∀ w,‖w‖≤1 → δ w=δ z → w=z)
    (q : ℂ) (hq : ‖q‖=1) (hqE : q∉E)
    (f : C(N,Ambient)) (hf : Position f δ E q)
    (P : Set N) (hP : ∀ x∈P,f x∈δ '' sphere (0 : ℂ) 1) :
    ∃ g : C(N,Ambient), Position g δ E q ∧ interiorHits g δ=∅ ∧
      Nonempty (f.HomotopyRel g P) ∧ (∀ x∈P,g x=f x) ∧
      Relation.ReflTransGen (RegularStep P) f g := by
  have hmain : ∀ n : ℕ,∀ f : C(N,Ambient),Position f δ E q →
      (interiorHits f δ).ncard=n → (∀ x∈P,f x∈δ '' sphere (0 : ℂ) 1) →
      ∃ g : C(N,Ambient),Position g δ E q ∧ interiorHits g δ=∅ ∧
        Nonempty (f.HomotopyRel g P) ∧ (∀ x∈P,g x=f x) ∧
        Relation.ReflTransGen (RegularStep P) f g := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hf hn hP
      by_cases hempty : interiorHits f δ=∅
      · exact ⟨f,hf,hempty,⟨ContinuousMap.HomotopyRel.refl f P⟩,
          (fun _ _ => rfl),Relation.ReflTransGen.refl⟩
      · obtain ⟨g,hg,hless,⟨H⟩,hfix,hstep⟩ := exists_step
          δ hδ hδimm E hE hδunique q hq hqE f hf (nonempty_iff_ne_empty.mpr hempty) P hP
        have hless' : (interiorHits g δ).ncard<n := hn ▸ hless
        have hPg : ∀ x∈P,g x∈δ '' sphere (0 : ℂ) 1 := by
          intro x hx
          rw [hfix x hx]
          exact hP x hx
        obtain ⟨k,hk,hkempty,⟨H'⟩,hfix',hchain⟩ :=
          ih (interiorHits g δ).ncard hless' g hg rfl hPg
        exact ⟨k,hk,hkempty,⟨H.trans H'⟩,
          (fun x hx => (hfix' x hx).trans (hfix x hx)),
          (Relation.ReflTransGen.single hstep).trans hchain⟩
  exact hmain (interiorHits f δ).ncard f hf rfl hP

omit [T2Space N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ N] in
/-- The cleared final image is disjoint from the whole actual disk interior,
not merely from a chosen finite set of recorded points. -/
theorem no_interior_intersections {f : C(N,Ambient)} {δ : ℂ → Ambient}
    (h : interiorHits f δ=∅) : Disjoint (range f) (δ '' ball (0 : ℂ) 1) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨x,hx⟩ ⟨z,hz,rfl⟩
  have hm : z∈interiorHits f δ := ⟨mem_ball_zero_iff.mp hz,⟨x,hx⟩⟩
  exact (h ▸ hm : z∈(∅ : Set ℂ))

end Poincare4D.CoreReembedding.FiniteActualDiskClearing
