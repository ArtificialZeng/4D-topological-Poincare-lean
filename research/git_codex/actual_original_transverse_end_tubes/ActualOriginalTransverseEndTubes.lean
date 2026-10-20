import SameFamilyTransverseTubes
import FiniteTransverseLevelCrossings

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalTransverseEndTubes
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalDisjointEndArcs
variable {M:Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]

/-- SAME produced original family together with actual supported perturbations
of its SAME tubes. No target tube/chart/radius is reselected. -/
structure TransverseTubeFamily (f:M→ℝ)(a:ℝ){N:ℕ}(D:Set M)(p q:Fin N→M)
    (γ:Fin N→ℝ→M)(V:Fin N→Set M)(T:∀i,RegularArcTube D (p i) (q i)) where
  original_arcs : OriginalRegularArcFamily D p q γ
  regions : ∀i,IsOpen (V i) ∧ γ i '' Icc (0:ℝ) 1⊆V i ∧ V i⊆D
  regions_disjoint : Pairwise fun i j=>Disjoint (V i) (V j)
  original_center : ∀i,(T i).center=γ i
  original_ranges : ∀i,tubeRange (T i)⊆V i
  original_disjoint : Pairwise fun i j=>Disjoint (tubeRange (T i)) (tubeRange (T j))
  push : ∀i,SupportedTubePush f a (V i) (T i)
  outgoing_ranges : ∀i,tubeRange ((push i).outgoing (regions i).2.2)⊆V i
  outgoing_disjoint : Pairwise fun i j=>
    Disjoint (tubeRange ((push i).outgoing (regions i).2.2))
      (tubeRange ((push j).outgoing (regions j).2.2))
  ordered_crossings : ∀i,∃(m:ℕ)(τ:Fin m→ℝ),StrictMono τ ∧
    range τ={t:ℝ|t∈Icc (0:ℝ) 1 ∧ f (((push i).outgoing (regions i).2.2).center t)=a} ∧
    ∀k:Fin m,τ k∈Ioo (0:ℝ) 1

theorem exists_transverse_family_for_same_data [SigmaCompactSpace M]
    {f:M→ℝ}(hf:ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f)(a:ℝ)
    (ha:∀x:M,f x=a → mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) f x≠0)
    {N:ℕ}{D:Set M}{p q:Fin N→M}{γ:Fin N→ℝ→M}
    {V:Fin N→Set M}{T:∀i,RegularArcTube D (p i) (q i)}
    (hγ:OriginalRegularArcFamily D p q γ)
    (hV:∀i,IsOpen (V i) ∧ γ i '' Icc (0:ℝ) 1⊆V i ∧ V i⊆D)
    (hVdisj:Pairwise fun i j=>Disjoint (V i) (V j))
    (hcenter:∀i,(T i).center=γ i)(hrange:∀i,tubeRange (T i)⊆V i)
    (hdisj:Pairwise fun i j=>Disjoint (tubeRange (T i)) (tubeRange (T j)))
    (h0:∀i,f (p i)≠a)(h1:∀i,f (q i)≠a) :
    Nonempty (TransverseTubeFamily f a D p q γ V T) := by
  obtain ⟨P,hnew,hnewdisj⟩ := exists_transverse_pushes_for_same_tubes hf a ha T V
    (fun i=>⟨(hV i).1,(hV i).2.2⟩) hrange hVdisj h0 h1
  refine ⟨⟨hγ,hV,hVdisj,hcenter,hrange,hdisj,P,hnew,hnewdisj,?_⟩⟩
  intro i
  let S := (P i).outgoing (hV i).2.2
  have hphi : ContDiff ℝ 1 (fun t=>f (S.center t)) :=
    (hf.comp S.smooth).contDiff.of_le (by norm_num)
  exact exists_strictMono_ordered_crossings_interior _ hphi a
    ((P i).outgoing_transverse (hV i).2.2)
    (by rw [S.initial];exact h0 i) (by rw [S.terminal];exact h1 i)

/-- Exact original-center transport, pointwise in the SAME source parameter. -/
theorem TransverseTubeFamily.center_formula {f:M→ℝ}{a:ℝ}{N:ℕ}{D:Set M}
    {p q:Fin N→M}{γ:Fin N→ℝ→M}{V:Fin N→Set M}
    {T:∀i,RegularArcTube D (p i) (q i)}(B:TransverseTubeFamily f a D p q γ V T)
    (i:Fin N)(t:ℝ) : ((B.push i).outgoing (B.regions i).2.2).center t=
      (B.push i).ambient (γ i t) := by
  change (B.push i).ambient ((T i).center t)=(B.push i).ambient (γ i t)
  rw [B.original_center i]

theorem TransverseTubeFamily.radius_formula {f:M→ℝ}{a:ℝ}{N:ℕ}{D:Set M}
    {p q:Fin N→M}{γ:Fin N→ℝ→M}{V:Fin N→Set M}
    {T:∀i,RegularArcTube D (p i) (q i)}(B:TransverseTubeFamily f a D p q γ V T)
    (i:Fin N) : ((B.push i).outgoing (B.regions i).2.2).radius=(T i).radius := rfl

/-- The actual outgoing family remains a genuine smooth regular disjoint
embedded arc family on the SAME original physical end. -/
theorem TransverseTubeFamily.outgoing_arcs {f:M→ℝ}{a:ℝ}{N:ℕ}{D:Set M}
    {p q:Fin N→M}{γ:Fin N→ℝ→M}{V:Fin N→Set M}
    {T:∀i,RegularArcTube D (p i) (q i)}(B:TransverseTubeFamily f a D p q γ V T) :
    OriginalRegularArcFamily D p q
      (fun i=>((B.push i).outgoing (B.regions i).2.2).center) := by
  let S := fun i=>((B.push i).outgoing (B.regions i).2.2)
  refine ⟨fun i=>(S i).smooth,fun i=>(S i).initial,fun i=>(S i).terminal,
    fun i=>(S i).center_mem,fun i=>(S i).center_inj,fun i=>(S i).center_regular,?_⟩
  intro i j hne
  exact (B.outgoing_disjoint hne).mono
    (by rintro _ ⟨t,ht,rfl⟩;exact center_mem_tubeRange (S i) ht)
    (by rintro _ ⟨t,ht,rfl⟩;exact center_mem_tubeRange (S j) ht)

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualOriginalRegularEndArcs
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P}

/-- Actual retained-tail antitonicity follows from the proved SAME-stage
filled-hull identity and monotonicity of the actual original exhaustion. -/
theorem original_retained_antitone (R:OriginalRealization U) : Antitone (retainedSet R) := by
  intro m n hmn
  rw [ActualFilledRegularTailIdentity.original_retained_eq_compl_interior_filledHull R n,
    ActualFilledRegularTailIdentity.original_retained_eq_compl_interior_filledHull R m]
  exact compl_subset_compl.mpr (interior_mono
    (FilledCompactHull.filledHull_mono (R.exhaustion.subset hmn)))

/-- PREVIOUS-LEVEL SPECIAL CASE ONLY: the original arc already lies in its
open previous tail, so this does not by itself produce outside-next-tail cuts.
Preserved as a valid compiled specialization; use the interleaved terminal. -/
theorem exists_original_controlled_transverse_end_tubes (R:OriginalRealization U) :
    ∃j:ℕ→ℕ,j 0=0 ∧ StrictMono j ∧ (∀m:ℕ,∃n:ℕ,m<j n) ∧ ∀n:ℕ,
      (∀{N:ℕ}(p q:Fin N→P),Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀i,bottom (U:Set P) (p i)∈retainedSet R (j (n+1))) →
        (∀i,bottom (U:Set P) (q i)∈connectedComponentIn (retainedSet R (j (n+1)))
          (bottom (U:Set P) (p i))) →
        ∃(γ:Fin N→ℝ→P)(V:Fin N→Set P)
          (T:∀i,RegularArcTube {z:P|bottom (U:Set P) z∈interior (retainedSet R (j n))}
            (p i) (q i)),
          Nonempty (TransverseTubeFamily R.bottom_function (R.inputs.level (j n))
            {z:P|bottom (U:Set P) z∈interior (retainedSet R (j n))} p q γ V T)) ∧
      (∀{N:ℕ}(p q:Fin N→U),Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀i,top (U:Set P) (p i)∈retainedSet R (j (n+1))) →
        (∀i,top (U:Set P) (q i)∈connectedComponentIn (retainedSet R (j (n+1)))
          (top (U:Set P) (p i))) →
        ∃(γ:Fin N→ℝ→U)(V:Fin N→Set U)
          (T:∀i,RegularArcTube {z:U|top (U:Set P) z∈interior (retainedSet R (j n))}
            (p i) (q i)),
          Nonempty (TransverseTubeFamily R.top_function (R.inputs.level (j n))
            {z:U|top (U:Set P) z∈interior (retainedSet R (j n))} p q γ V T)) := by
  letI : SigmaCompactSpace P := original_bottom_sigmaCompact R
  letI : SigmaCompactSpace U := original_top_sigmaCompact R
  obtain ⟨j,hj0,hjmono,hjcofinal,htubes⟩ := exists_original_controlled_disjoint_end_tubes R
  have hlevels : StrictMono R.inputs.level := strictMono_nat_of_lt_succ
    (fun m=>(R.inputs.lower m).trans (R.inputs.upper m))
  refine ⟨j,hj0,hjmono,hjcofinal,?_⟩
  intro n
  have hlt : R.inputs.level (j n)<R.inputs.level (j (n+1)) :=
    hlevels (hjmono (Nat.lt_succ_self n))
  constructor
  · intro N p q hend hp hq
    obtain ⟨γ,V,T,hγ,hV,hVdisj,hcenter,hrange,hdisj⟩ := (htubes n).1 p q hend hp hq
    have hreg (x:P)(hx:R.bottom_function x=R.inputs.level (j n)) :
        mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) R.bottom_function x≠0 :=
      R.inputs.bottom_regular (j n) x
        ⟨by rw [hx],by rw [hx];exact (R.inputs.lower (j n)).le⟩
    have hheight (x:P)(hx:bottom (U:Set P) x∈retainedSet R (j (n+1))) :
        R.bottom_function x≠R.inputs.level (j n) := by
      have hlo : R.inputs.level (j (n+1))≤R.function (bottom (U:Set P) x) := hx.1
      rw [R.bottom_baseline] at hlo
      intro he
      rw [he] at hlo
      exact (not_le_of_gt hlt) hlo
    refine ⟨γ,V,T,?_⟩
    exact exists_transverse_family_for_same_data R.data.bottom_smooth _ hreg
      hγ hV hVdisj hcenter hrange hdisj (fun i=>hheight _ (hp i))
      (fun i=>hheight _ (connectedComponentIn_subset _ _ (hq i)))
  · intro N p q hend hp hq
    obtain ⟨γ,V,T,hγ,hV,hVdisj,hcenter,hrange,hdisj⟩ := (htubes n).2 p q hend hp hq
    have hreg (x:U)(hx:R.top_function x=R.inputs.level (j n)) :
        mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) R.top_function x≠0 :=
      R.inputs.top_regular (j n) x
        ⟨by rw [hx],by rw [hx];exact (R.inputs.lower (j n)).le⟩
    have hheight (x:U)(hx:top (U:Set P) x∈retainedSet R (j (n+1))) :
        R.top_function x≠R.inputs.level (j n) := by
      have hlo : R.inputs.level (j (n+1))≤R.function (top (U:Set P) x) := hx.1
      rw [R.top_baseline] at hlo
      intro he
      rw [he] at hlo
      exact (not_le_of_gt hlt) hlo
    refine ⟨γ,V,T,?_⟩
    exact exists_transverse_family_for_same_data R.data.top_smooth _ hreg
      hγ hV hVdisj hcenter hrange hdisj (fun i=>hheight _ (hp i))
      (fun i=>hheight _ (connectedComponentIn_subset _ _ (hq i)))
/-- Genuine intermediate-level consumer. The same ONE original j0 is skipped
by two; j(n)=j0(2n), k(n)=j0(2n+1). Curves/tubes stay in the open j-tail,
transversality is to the distinct original k-level, and feet come from deeper
j(n+1)-tails. Thus the target level is available for actual finite cutting. -/
theorem exists_original_interleaved_transverse_end_tubes (R:OriginalRealization U) :
    ∃j k:ℕ→ℕ,j 0=0 ∧ StrictMono j ∧ (∀m:ℕ,∃n:ℕ,m<j n) ∧
      (∀n:ℕ,j n<k n ∧ k n<j (n+1)) ∧ ∀n:ℕ,
      (∀{N:ℕ}(p q:Fin N→P),Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀i,bottom (U:Set P) (p i)∈retainedSet R (j (n+1))) →
        (∀i,bottom (U:Set P) (q i)∈connectedComponentIn (retainedSet R (j (n+1)))
          (bottom (U:Set P) (p i))) →
        ∃(γ:Fin N→ℝ→P)(V:Fin N→Set P)
          (T:∀i,RegularArcTube {z:P|bottom (U:Set P) z∈interior (retainedSet R (j n))}
            (p i) (q i)),
          Nonempty (TransverseTubeFamily R.bottom_function (R.inputs.level (k n))
            {z:P|bottom (U:Set P) z∈interior (retainedSet R (j n))} p q γ V T)) ∧
      (∀{N:ℕ}(p q:Fin N→U),Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀i,top (U:Set P) (p i)∈retainedSet R (j (n+1))) →
        (∀i,top (U:Set P) (q i)∈connectedComponentIn (retainedSet R (j (n+1)))
          (top (U:Set P) (p i))) →
        ∃(γ:Fin N→ℝ→U)(V:Fin N→Set U)
          (T:∀i,RegularArcTube {z:U|top (U:Set P) z∈interior (retainedSet R (j n))}
            (p i) (q i)),
          Nonempty (TransverseTubeFamily R.top_function (R.inputs.level (k n))
            {z:U|top (U:Set P) z∈interior (retainedSet R (j n))} p q γ V T)) := by
  letI : SigmaCompactSpace P := original_bottom_sigmaCompact R
  letI : SigmaCompactSpace U := original_top_sigmaCompact R
  obtain ⟨j₀,hj0,hjmono,hjcofinal,htubes⟩ := exists_original_controlled_disjoint_end_tubes R
  let j : ℕ→ℕ := fun n=>j₀ (2*n)
  let k : ℕ→ℕ := fun n=>j₀ (2*n+1)
  have hlevels : StrictMono R.inputs.level := strictMono_nat_of_lt_succ
    (fun m=>(R.inputs.lower m).trans (R.inputs.upper m))
  have hjk (n:ℕ) : j n<k n ∧ k n<j (n+1) :=
    ⟨hjmono (by omega),hjmono (by omega)⟩
  refine ⟨j,k,by simpa only [j,Nat.mul_zero] using hj0,?_,?_,hjk,?_⟩
  · intro m n hmn
    exact hjmono (by omega)
  · intro m
    obtain ⟨n,hn⟩ := hjcofinal m
    exact ⟨n,hn.trans_le (hjmono.monotone (by omega:n≤2*n))⟩
  · intro n
    have hlt : R.inputs.level (k n)<R.inputs.level (j (n+1)) := hlevels (hjk n).2
    have hsub : retainedSet R (j (n+1))⊆retainedSet R (k n) :=
      original_retained_antitone R (hjk n).2.le
    constructor
    · intro N p q hend hp hq
      have hp' (i:Fin N) := hsub (hp i)
      have hq' (i:Fin N) := connectedComponentIn_mono (bottom (U:Set P) (p i)) hsub (hq i)
      obtain ⟨γ,V,T,hγ,hV,hVdisj,hcenter,hrange,hdisj⟩ :=
        (htubes (2*n)).1 p q hend hp' hq'
      have hreg (x:P)(hx:R.bottom_function x=R.inputs.level (k n)) :
          mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) R.bottom_function x≠0 :=
        R.inputs.bottom_regular (k n) x
          ⟨by rw [hx],by rw [hx];exact (R.inputs.lower (k n)).le⟩
      have hheight (x:P)(hx:bottom (U:Set P) x∈retainedSet R (j (n+1))) :
          R.bottom_function x≠R.inputs.level (k n) := by
        have hlo : R.inputs.level (j (n+1))≤R.function (bottom (U:Set P) x) := hx.1
        rw [R.bottom_baseline] at hlo
        intro he
        rw [he] at hlo
        exact (not_le_of_gt hlt) hlo
      refine ⟨γ,V,T,?_⟩
      exact exists_transverse_family_for_same_data R.data.bottom_smooth _ hreg
        hγ hV hVdisj hcenter hrange hdisj (fun i=>hheight _ (hp i))
        (fun i=>hheight _ (connectedComponentIn_subset _ _ (hq i)))
    · intro N p q hend hp hq
      have hp' (i:Fin N) := hsub (hp i)
      have hq' (i:Fin N) := connectedComponentIn_mono (top (U:Set P) (p i)) hsub (hq i)
      obtain ⟨γ,V,T,hγ,hV,hVdisj,hcenter,hrange,hdisj⟩ :=
        (htubes (2*n)).2 p q hend hp' hq'
      have hreg (x:U)(hx:R.top_function x=R.inputs.level (k n)) :
          mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) R.top_function x≠0 :=
        R.inputs.top_regular (k n) x
          ⟨by rw [hx],by rw [hx];exact (R.inputs.lower (k n)).le⟩
      have hheight (x:U)(hx:top (U:Set P) x∈retainedSet R (j (n+1))) :
          R.top_function x≠R.inputs.level (k n) := by
        have hlo : R.inputs.level (j (n+1))≤R.function (top (U:Set P) x) := hx.1
        rw [R.top_baseline] at hlo
        intro he
        rw [he] at hlo
        exact (not_le_of_gt hlt) hlo
      refine ⟨γ,V,T,?_⟩
      exact exists_transverse_family_for_same_data R.data.top_smooth _ hreg
        hγ hV hVdisj hcenter hrange hdisj (fun i=>hheight _ (hp i))
        (fun i=>hheight _ (connectedComponentIn_subset _ _ (hq i)))
end Poincare4D.ActualOriginalTransverseEndTubes
