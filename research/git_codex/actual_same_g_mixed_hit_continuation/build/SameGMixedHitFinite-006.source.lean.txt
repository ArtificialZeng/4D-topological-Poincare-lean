import SameGMixedHitLocal
import SameGMixedHitFamily
import SameGMixedHitMask
import SameGMixedHitCompact

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualOriginalFiniteMixedPlumbing
open ActualDoublePointNormalForm ActualOriginalMixedTransversality

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Internal finite assembly only. The final original producer must discharge
this local premise using the actual SAME-G local branch theorem. -/
def finiteMixedContinuationAssemblyTarget : Prop :=
  sameGMixedLocalBranchTarget (X := X) →
    sameGMixedHitContinuationTarget (X := X)

#print axioms finiteMixedContinuationAssemblyTarget
end Poincare4D.ActualSameGMixedHitContinuation

-- BEGIN ACTUAL FINITE ASSEMBLY SUPPLIERS
namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualOriginalFiniteMixedPlumbing
open ActualDoublePointNormalForm ActualOriginalMixedTransversality

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- A finite positive bound, with no inhabitedness assumption on the labels. -/
theorem finite_mixed_positive_bound {ι : Type} [Finite ι]
    (r : ι → ℝ) (hr : ∀ i,0<r i) (R : ℝ) (hR : 0<R) :
    ∃ ε : ℝ,0<ε ∧ ε<R ∧ ∀ i,ε<r i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hfinite : ∀ s : Finset ι,∃ ε : ℝ,0<ε ∧ ε<R ∧ ∀ i∈s,ε<r i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨R/2,half_pos hR,half_lt_self hR,by simp⟩
    | @insert a s _hnot ih =>
      obtain ⟨ε,hε,hεR,hs⟩ := ih
      refine ⟨min ε (r a/2),lt_min hε (half_pos (hr a)),
        (min_le_left _ _).trans_lt hεR,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact (min_le_right _ _).trans_lt (half_lt_self (hr i))
      · exact (min_le_left _ _).trans_lt (hs i hi)
  obtain ⟨ε,hε,hεR,hs⟩ := hfinite Finset.univ
  exact ⟨ε,hε,hεR,fun i=>hs i (Finset.mem_univ i)⟩

/-- The actual local branch data, retaining the SAME old labels, source
rooms, physical neighborhoods, and all-parameter native transversality. -/
structure MixedFiniteBranch {cap g : ℂ → X} {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap sourceDisk}
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (Q : FiniteMixedPlumbingFamily cap g sourceDisk C)
    (p : MixedPairs cap g sourceDisk C) where
  A : Set ℂ
  B : Set ℂ
  openA : IsOpen A
  openB : IsOpen B
  baseA : p.val.1∈A
  baseB : p.val.2∈B
  omegaA : A⊆G.Omega
  insideA : A⊆interior sourceDisk
  insideB : B⊆interior C
  maskA : ∀ z∈A,χ z=1
  distA : ∀ z∈A,dist z p.val.1<(Q.localData p).plumbing.radius/2
  distB : ∀ z∈B,dist z p.val.2<(Q.localData p).plumbing.radius/2
  r : ℝ
  rpos : 0<r
  a : ℂ → ℂ
  b : ℂ → ℂ
  smootha : ContDiffOn ℝ ∞ a (ball (0:ℂ) r)
  smoothb : ContDiffOn ℝ ∞ b (ball (0:ℂ) r)
  zeroa : a 0=p.val.1
  zerob : b 0=p.val.2
  points : ∀ v∈ball (0:ℂ) r,a v∈A ∧ b v∈B ∧ G.H (a v,v)=g (b v)
  physical : ∀ v∈ball (0:ℂ) r,∀ z∈A,G.H (z,v)∈(Q.localData p).neighborhood
  unique : ∀ v∈ball (0:ℂ) r,∀ z∈A,∀ t∈B,
    G.H (z,v)=g t ↔ z=a v ∧ t=b v
  transverse : ∀ v∈ball (0:ℂ) r,
    PlaneMixedSurjectiveOn (fun z=>G.H (z,v)) g (A ×ˢ B)
  crossinj : ∀ v∈ball (0:ℂ) r,∀ w∈ball (0:ℂ) r,∀ z∈A,∀ t∈A,
    G.H (z,v)=G.H (t,w) → z=t ∧ v=w

/-- Obtain only genuine local data from the separately supplied internal
local theorem; every room is cut out from actual zero-mask and caller data. -/
theorem exists_mixed_finite_branch
    (hlocal : sameGMixedLocalBranchTarget (X := X))
    (cap g : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (hg : ContMDiff IPlane JFour ∞ g) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap sourceDisk)
    (G : CompatiblePlumbingData cap sourceDisk P)
    (Q : FiniteMixedPlumbingFamily cap g sourceDisk C)
    (hint : ∀ z∈sourceDisk,JFour.IsInteriorPoint (cap z))
    (hinside : ∀ p : MixedPairs cap g sourceDisk C,
      p.val.1∈interior sourceDisk ∧ p.val.2∈interior C)
    (χ : ℂ → ℝ)
    (hmask : ∀ p : MixedPairs cap g sourceDisk C,χ =ᶠ[𝓝 p.val.1] fun _=>1)
    (caller : ℝ) (hcaller : 0<caller) (p : MixedPairs cap g sourceDisk C) :
    Nonempty (MixedFiniteBranch G χ Q p) := by
  obtain ⟨W,hWsub,hW,hxW⟩ := _root_.mem_nhds_iff.mp (hmask p)
  let A0 := (W∩interior sourceDisk)∩ball p.val.1 ((Q.localData p).plumbing.radius/2)
  let B0 := interior C∩ball p.val.2 ((Q.localData p).plumbing.radius/2)
  have hA0 : IsOpen A0 := (hW.inter isOpen_interior).inter isOpen_ball
  have hB0 : IsOpen B0 := isOpen_interior.inter isOpen_ball
  have hxA0 : p.val.1∈A0 :=
    ⟨⟨hxW,(hinside p).1⟩,mem_ball_self (half_pos (Q.localData p).plumbing.radius_pos)⟩
  have hyB0 : p.val.2∈B0 :=
    ⟨(hinside p).2,mem_ball_self (half_pos (Q.localData p).plumbing.radius_pos)⟩
  obtain ⟨A,B,hA,hB,hx,hy,hAA,hBB,r,hr,_hrb,a,b,ha,hb,ha0,hb0,
      hpts,hN,hex,htr,hcr⟩ :=
    hlocal cap g hc hg P G p.val.1 p.val.2 (G.source_sub p.property.1)
      p.property.2.2.symm (hint p.val.1 p.property.1)
      (Q.localData p).plumbing.normalForm A0 B0 hA0 hB0 hxA0 hyB0
      (Q.localData p).neighborhood (Q.localData p).neighborhood_open
      (Q.localData p).center_mem caller hcaller
  refine ⟨{
    A:=A, B:=B, openA:=hA, openB:=hB, baseA:=hx, baseB:=hy,
    omegaA:=fun z hz=>(hAA hz).2,
    insideA:=fun z hz=>(hAA hz).1.1.2,
    insideB:=fun z hz=>(hBB hz).1,
    maskA:=fun z hz=>hWsub (hAA hz).1.1.1,
    distA:=fun z hz=>mem_ball.mp (hAA hz).1.2,
    distB:=fun z hz=>mem_ball.mp (hBB hz).2,
    r:=r, rpos:=hr, a:=a, b:=b, smootha:=ha, smoothb:=hb,
    zeroa:=ha0, zerob:=hb0, points:=hpts, physical:=hN,
    unique:=hex, transverse:=htr, crossinj:=hcr }⟩

variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap sourceDisk}
  {G : CompatiblePlumbingData cap sourceDisk P} {χ : ℂ → ℝ}
  {Q : FiniteMixedPlumbingFamily cap g sourceDisk C}
  {p : MixedPairs cap g sourceDisk C}

theorem MixedFiniteBranch.masked_eq (L : MixedFiniteBranch G χ Q p)
    (v z : ℂ) (hz : z∈L.A) : maskedParallel G χ v z=G.H (z,v) := by
  rw [maskedParallel_eq_H_on_Omega G χ v z (L.omegaA hz),L.maskA z hz,one_smul]

theorem MixedFiniteBranch.masked_physical (L : MixedFiniteBranch G χ Q p)
    (v : ℂ) (hv : v∈ball (0:ℂ) L.r) :
    maskedParallel G χ v (L.a v)∈(Q.localData p).neighborhood := by
  rw [L.masked_eq v (L.a v) (L.points v hv).1]
  exact L.physical v hv (L.a v) (L.points v hv).1

/-- Native mixed rank transfers through the actual open-room germ. The
unchanged second source g is retained throughout this derivative comparison. -/
theorem MixedFiniteBranch.masked_transverse (L : MixedFiniteBranch G χ Q p)
    (v : ℂ) (hv : v∈ball (0:ℂ) L.r) :
    PlaneMixedSurjectiveOn (maskedParallel G χ v) g (L.A ×ˢ L.B) := by
  intro z hz he
  have hEq : (maskedParallel G χ v ∘ Prod.fst) =ᶠ[𝓝 z]
      ((fun x=>G.H (x,v)) ∘ Prod.fst) := by
    filter_upwards [(L.openA.preimage continuous_fst).mem_nhds hz.1] with w hw
    exact L.masked_eq v w.1 hw
  have hd :
      (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour (maskedParallel G χ v ∘ Prod.fst) z) =
      (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour ((fun x=>G.H (x,v)) ∘ Prod.fst) z) := by
    apply ContinuousLinearMap.ext
    intro u
    exact congrArg (fun f : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4)=>f u)
      (Filter.EventuallyEq.mfderiv_eq («I» := IPlane.prod IPlane) (I' := JFour) hEq)
  have he' : G.H (z.1,v)=g z.2 := (L.masked_eq v z.1 hz.1).symm.trans he
  have ht := L.transverse v hv z hz he'
  change Surjective (
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour ((fun x=>G.H (x,v)) ∘ Prod.fst) z) -
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (g ∘ Prod.snd) z)) at ht
  rw [← hd] at ht
  exact ht

end Poincare4D.ActualSameGMixedHitContinuation
#print axioms Poincare4D.ActualSameGMixedHitContinuation.finite_mixed_positive_bound
#print axioms Poincare4D.ActualSameGMixedHitContinuation.exists_mixed_finite_branch
#print axioms Poincare4D.ActualSameGMixedHitContinuation.MixedFiniteBranch.masked_transverse

namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualOriginalFiniteMixedPlumbing
open ActualDoublePointNormalForm ActualOriginalMixedTransversality

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Genuine whole-source finite assembly. The local premise is internal to
this helper and is discharged by the final original producer. -/
theorem actual_finite_mixed_continuation_assembly :
    finiteMixedContinuationAssemblyTarget (X := X) := by
  classical
  intro hlocal cap g hc hg C hC P G Q hint hinside K hK hclear U hU hcapU caller hcaller
  let J := MixedPairs cap g sourceDisk C
  let : Fintype J := Q.finite_pairs.fintype
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hmask,V,hV,hKV,hχV⟩ :=
    protected_mixed_hit_mask G Q (fun p=>(hinside p).1) K hK hclear
  let L : ∀ p : J,MixedFiniteBranch G χ Q p := fun p=>
    Classical.choice (exists_mixed_finite_branch hlocal cap g hc hg C P G Q
      hint hinside χ hmask caller hcaller p)
  have hΩ : tsupport χ⊆G.Omega := fun _ hz=>(hsupport hz).1.2
  obtain ⟨hzero,hjoint,hslices,hfix⟩ :=
    actual_masked_parallel_family cap hc P G χ hχ hrange hΩ
  have hcont : Continuous (fun p : ball (0:ℂ) G.rho × ℂ=>
      maskedParallel G χ p.1.val p.2) :=
    hjoint.continuousOn.comp_continuous
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      (fun p=>⟨mem_univ p.2,p.1.property⟩)
  let O : Set (ℂ × ℂ) := ⋃ p : J,(L p).A ×ˢ (L p).B
  have hO : IsOpen O := isOpen_iUnion (fun p=>(L p).openA.prod (L p).openB)
  have hbase : ∀ z∈sourceDisk,∀ y∈C,maskedParallel G χ 0 z=g y → (z,y)∈O := by
    intro z hz y hy he
    let p : J := ⟨(z,y),hz,hy,(congrFun hzero z).symm.trans he⟩
    exact mem_iUnion.mpr ⟨p,(L p).baseA,(L p).baseB⟩
  obtain ⟨εex,hεex,_hεexρ,hex⟩ := uniform_mixed_hit_exhaustion
    (fun v z=>maskedParallel G χ v z) g G.rho G.rho_pos hcont hg.continuous
    sourceDisk C (isCompact_closedBall (0:ℂ) 1) hC O hO hbase
  obtain ⟨εU,hεU,_hεUρ,himage⟩ := uniform_compact_family_image
    (fun v z=>maskedParallel G χ v z) G.rho G.rho_pos hcont sourceDisk
    (isCompact_closedBall (0:ℂ) 1) U hU (by simpa only [hzero] using hcapU)
  obtain ⟨εloc,hεloc,hεlocbound,hlocbound⟩ := finite_mixed_positive_bound
    (fun p : J=>(L p).r) (fun p=>(L p).rpos)
    (min caller G.rho) (lt_min hcaller G.rho_pos)
  let ε := min εloc (min εex εU)
  have hε : 0<ε := lt_min hεloc (lt_min hεex hεU)
  have hεlocle : ε≤εloc := min_le_left _ _
  have hεexle : ε≤εex := (min_le_right _ _).trans (min_le_left _ _)
  have hεUle : ε≤εU := (min_le_right _ _).trans (min_le_right _ _)
  have hεbound : ε<min caller G.rho := hεlocle.trans_lt hεlocbound
  have hερ : ε<G.rho := hεbound.trans_le (min_le_right _ _)
  have hvlocal (v : ℂ) (hv : v∈ball (0:ℂ) ε) (p : J) :
      v∈ball (0:ℂ) (L p).r :=
    ball_subset_ball (hεlocle.trans_lt (hlocbound p)).le hv
  have hvex (v : ℂ) (hv : v∈ball (0:ℂ) ε) : v∈ball (0:ℂ) εex :=
    ball_subset_ball hεexle hv
  have hvU (v : ℂ) (hv : v∈ball (0:ℂ) ε) : v∈ball (0:ℂ) εU :=
    ball_subset_ball hεUle hv
  let f : ∀ v : ball (0:ℂ) ε,J →
      MixedPairs (maskedParallel G χ v.val) g sourceDisk C := fun v p=>
    ⟨((L p).a v.val,(L p).b v.val),
      interior_subset ((L p).insideA ((L p).points v.val (hvlocal v.val v.property p)).1),
      interior_subset ((L p).insideB ((L p).points v.val (hvlocal v.val v.property p)).2.1),
      ((L p).masked_eq v.val ((L p).a v.val)
        ((L p).points v.val (hvlocal v.val v.property p)).1).trans
        ((L p).points v.val (hvlocal v.val v.property p)).2.2⟩
  have hlabel (v w : ball (0:ℂ) ε) (p q : J)
      (he : maskedParallel G χ v.val ((L p).a v.val)=
        maskedParallel G χ w.val ((L q).a w.val)) : p=q := by
    by_contra hne
    have hpN := (L p).masked_physical v.val (hvlocal v.val v.property p)
    have hqN := (L q).masked_physical w.val (hvlocal w.val w.property q)
    apply (disjoint_left.mp (Q.neighborhoods_disjoint hne)) hpN
    rw [he]
    exact hqN
  have hbij (v : ball (0:ℂ) ε) : Bijective (f v) := by
    constructor
    · intro p q he
      apply hlabel v v p q
      exact congrArg (fun q : MixedPairs (maskedParallel G χ v.val) g sourceDisk C=>
        maskedParallel G χ v.val q.val.1) he
    · intro q
      obtain ⟨p,hqA,hqB⟩ := mem_iUnion.mp
        (hex v.val (hvex v.val v.property) q.val.1 q.property.1 q.val.2
          q.property.2.1 q.property.2.2)
      have he : G.H (q.val.1,v.val)=g q.val.2 :=
        ((L p).masked_eq v.val q.val.1 hqA).symm.trans q.property.2.2
      have hab := ((L p).unique v.val (hvlocal v.val v.property p)
        q.val.1 hqA q.val.2 hqB).mp he
      exact ⟨p,Subtype.ext (Prod.ext hab.1.symm hab.2.symm)⟩
  let e : ∀ v : ball (0:ℂ) ε,J ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk C :=
    fun v=>Equiv.ofBijective (f v) (hbij v)
  have heval (v : ball (0:ℂ) ε) (p : J) :
      (e v p).val=((L p).a v.val,(L p).b v.val) := rfl
  obtain ⟨hgerm,hH⟩ := hfix V hV hχV
  refine ⟨χ,hχ,hrange,hcompact,hsupport,hmask,V,hV,hKV,hχV,
    ε,hε,hεbound,hjoint.mono (fun p hp=>⟨hp.1,ball_subset_ball hερ.le hp.2⟩),e,
    ?_,?_,?_,?_,?_⟩
  · change ∀ p : J,(e (⟨0,mem_ball_self hε⟩ : ball (0:ℂ) ε) p).val=p.val
    intro p
    rw [heval]
    exact Prod.ext (L p).zeroa (L p).zerob
  · change Continuous (fun q : ball (0:ℂ) ε × J=>
      ((L q.2).a q.1.val,(L q.2).b q.1.val))
    apply continuous_prod_of_discrete_right.mpr
    intro p
    have ha : Continuous (fun v : ball (0:ℂ) ε=>(L p).a v.val) :=
      (L p).smootha.continuousOn.comp_continuous continuous_subtype_val
        (fun v=>hvlocal v.val v.property p)
    have hb : Continuous (fun v : ball (0:ℂ) ε=>(L p).b v.val) :=
      (L p).smoothb.continuousOn.comp_continuous continuous_subtype_val
        (fun v=>hvlocal v.val v.property p)
    exact ha.prodMk hb
  · intro v p
    rw [heval]
    have hp := (L p).points v.val (hvlocal v.val v.property p)
    exact ⟨(L p).maskA _ hp.1,(L p).insideA hp.1,(L p).insideB hp.2.1,
      (L p).distA _ hp.1,(L p).distB _ hp.2.1,
      (L p).masked_physical v.val (hvlocal v.val v.property p)⟩
  · intro v w p q he
    rw [heval,heval] at he
    have hpq := hlabel v w p q he
    subst q
    rw [(L p).masked_eq v.val _ ((L p).points v.val (hvlocal v.val v.property p)).1,
      (L p).masked_eq w.val _ ((L p).points w.val (hvlocal w.val w.property p)).1] at he
    have hvw := ((L p).crossinj v.val (hvlocal v.val v.property p)
      w.val (hvlocal w.val w.property p)
      ((L p).a v.val) ((L p).points v.val (hvlocal v.val v.property p)).1
      ((L p).a w.val) ((L p).points w.val (hvlocal w.val w.property p)).1 he).2
    exact ⟨rfl,Subtype.ext hvw⟩
  · intro v
    have hvρ : v.val∈ball (0:ℂ) G.rho := ball_subset_ball hερ.le v.property
    obtain ⟨hsmooth,hrank⟩ := hslices v.val hvρ
    refine ⟨hsmooth,hrank,?_,himage v.val (hvU v.val v.property),
      fun z hz=>hgerm v.val z hz,hH v.val hvρ⟩
    intro z hz he
    obtain ⟨p,hzA,hzB⟩ := mem_iUnion.mp
      (hex v.val (hvex v.val v.property) z.1 hz.1 z.2 hz.2 he)
    exact (L p).masked_transverse v.val (hvlocal v.val v.property p) z ⟨hzA,hzB⟩ he

end Poincare4D.ActualSameGMixedHitContinuation
#print axioms Poincare4D.ActualSameGMixedHitContinuation.actual_finite_mixed_continuation_assembly
