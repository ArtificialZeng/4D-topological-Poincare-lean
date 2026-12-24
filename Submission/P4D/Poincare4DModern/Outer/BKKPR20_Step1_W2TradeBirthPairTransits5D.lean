import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalColoredTraps5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalPairTransits5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The four sphere-transit conditions of a Milnor cancellation follow
from a genuinely unique connecting orbit in an isolated compact height
trap. The argument works for all consecutive interior indices, not just
the extremal pair. No strict radial wall signs enter the proof. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ,Euc5)) ∞ M]

/-- A nonstationary ascent orbit cannot hit its initial height a second
time, even if the completed cutoff field can be stationary elsewhere. -/
theorem w2_flow_initial_height_unique_of_pos_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    (hXnn : ∀ x, 0≤X.lieDeriv F x)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x=x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (x : M) (hx : 0<X.lieDeriv F x) (t : ℝ)
    (he : F (Φ t x)=F x) : t=0 := by
  let f : ℝ → ℝ := fun u => F (Φ u x)
  have hd (u : ℝ) : HasDerivAt f (X.lieDeriv F (Φ u x)) u :=
    (hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ u)
  have hmono : Monotone f := monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt)
    (fun u => by rw [(hd u).deriv];exact hXnn _)
  have hco : Continuous (fun u : ℝ => X.lieDeriv F (Φ u x)) :=
    (X.contMDiff_lieDeriv hF).continuous.comp (continuousOn_univ.mp (hΦcurve x).1)
  have hn : ∀ᶠ u : ℝ in 𝓝 0, 0<X.lieDeriv F (Φ u x) :=
    hco.continuousAt.eventually (Ioi_mem_nhds (by change 0<X.lieDeriv F (Φ 0 x);rw [hΦ0];exact hx))
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hn
  have hf0 : f 0=F x := congrArg F (hΦ0 x)
  have hft : f t=F x := he
  rcases lt_trichotomy t 0 with ht|ht|ht
  · let s := max t (-ε/2)
    have hst : t≤s := le_max_left _ _
    have hs0 : s<0 := max_lt ht (by linarith)
    have hεs : -ε<s := by dsimp [s];linarith [le_max_right t (-ε/2)]
    have hstrict : StrictMonoOn f (Set.Icc s 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hF.continuous.comp
        (continuousOn_univ.mp (hΦcurve x).1)).continuousOn ?_
      intro u hu
      rw [interior_Icc] at hu
      rw [(hd u).deriv]
      exact hεsub (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_neg hu.2];linarith [hu.1]))
    have hlt := hstrict (left_mem_Icc.mpr hs0.le) (right_mem_Icc.mpr hs0.le) hs0
    have hh := hmono hst
    exfalso;linarith
  · exact ht
  · let s := min t (ε/2)
    have hst : s≤t := min_le_left _ _
    have hs0 : 0<s := lt_min ht (by positivity)
    have hsε : s<ε := by dsimp [s];linarith [min_le_right t (ε/2)]
    have hstrict : StrictMonoOn f (Set.Icc 0 s) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hF.continuous.comp
        (continuousOn_univ.mp (hΦcurve x).1)).continuousOn ?_
      intro u hu
      rw [interior_Icc] at hu
      rw [(hd u).deriv]
      exact hεsub (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos hu.1];linarith [hu.2]))
    have hlt := hstrict (left_mem_Icc.mpr hs0.le) (right_mem_Icc.mpr hs0.le) hs0
    have hh := hmono hst
    exfalso;linarith

/-- If every critical limit inside a finite compact trap is excluded,
then an actual forward trajectory crosses the upper end. -/
theorem w2_forward_transit_of_no_critical_limit_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    (hXnn : ∀ x, 0≤X.lieDeriv F x)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x=x)
    (hΦadd : ∀ s t x, Φ s (Φ t x)=Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K⊆W)
    (hpos : ∀ z∈K, ¬ IsCriticalPt 5 F z → 0<X.lieDeriv F z)
    (hfin : {z∈K | IsCriticalPt 5 F z}.Finite)
    (x : M) {B : ℝ} (hx : F x<B)
    (htrap : ∀ t≥0, F (Φ t x)≤B → Φ t x∈K)
    (havoid : ∀ z∈K, IsCriticalPt 5 F z → ¬ Tendsto (fun t => Φ t x) atTop (𝓝 z)) :
    ∃ T>0, (∀ t∈Set.Icc 0 T, Φ t x∈W) ∧ F (Φ T x)=B := by
  have hmono : Monotone (fun t => F (Φ t x)) :=
    monotone_of_deriv_nonneg
      (fun t => ((hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
      (fun t => by rw [((hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv];exact hXnn _)
  have hhit : ∃ t≥0, B≤F (Φ t x) := by
    by_contra! hbad
    have hb (t : ℝ) (ht : 0≤t) : F (Φ t x)≤B := (hbad t ht).le
    obtain ⟨z,hz,hzc,hlim⟩ := w2_tendsto_critical_of_finite_compact_trap_5d
      X F hF hXnn Φ hΦ0 hΦadd hΦcont hΦcurve x B hb hK
      (fun t ht => htrap t ht (hb t ht)) hpos hfin
    exact havoid z hz hzc hlim
  obtain ⟨T,hT,hBT⟩ := hhit
  obtain ⟨t,ht,htB⟩ := intermediate_value_Icc hT
    (hF.continuous.comp (continuousOn_univ.mp (hΦcurve x).1)).continuousOn
    ⟨by change F (Φ 0 x)≤B;rw [hΦ0];exact hx.le,hBT⟩
  change F (Φ t x)=B at htB
  have ht0 : 0<t := lt_of_le_of_ne ht.1 fun hh => by
    rw [←hh,hΦ0] at htB;exact hx.ne htB
  refine ⟨t,ht0,fun u hu => hKW (htrap u hu.1 ?_),htB⟩
  exact (hmono hu.2).trans htB.le

/-- The corresponding backward transit, using the actual reverse
gradient flow. -/
theorem w2_backward_transit_of_no_critical_limit_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    (hXnn : ∀ x, 0≤X.lieDeriv F x)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x=x)
    (hΦadd : ∀ s t x, Φ s (Φ t x)=Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K⊆W)
    (hpos : ∀ z∈K, ¬ IsCriticalPt 5 F z → 0<X.lieDeriv F z)
    (hfin : {z∈K | IsCriticalPt 5 F z}.Finite)
    (x : M) {A : ℝ} (hx : A<F x)
    (htrap : ∀ t≥0, A≤F (Φ (-t) x) → Φ (-t) x∈K)
    (havoid : ∀ z∈K, IsCriticalPt 5 F z → ¬ Tendsto (fun t => Φ (-t) x) atTop (𝓝 z)) :
    ∃ T>0, (∀ t∈Set.Icc (-T) 0, Φ t x∈W) ∧ F (Φ (-T) x)=A := by
  have hmono : Monotone (fun t => F (Φ t x)) :=
    monotone_of_deriv_nonneg
      (fun t => ((hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
      (fun t => by rw [((hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv];exact hXnn _)
  have hhit : ∃ t≥0, F (Φ (-t) x)≤A := by
    by_contra! hbad
    have hb (t : ℝ) (ht : 0≤t) : A≤F (Φ (-t) x) := (hbad t ht).le
    obtain ⟨z,hz,hzc,hlim⟩ := w2_backward_tendsto_critical_of_finite_compact_trap_5d
      X F hF hXnn Φ hΦ0 hΦadd hΦcont hΦcurve x hb hK
      (fun t ht => htrap t ht (hb t ht)) hpos hfin
    exact havoid z hz hzc hlim
  obtain ⟨T,hT,hAT⟩ := hhit
  obtain ⟨t,ht,htA⟩ := intermediate_value_Icc (show -T≤0 by linarith)
    (hF.continuous.comp (continuousOn_univ.mp (hΦcurve x).1)).continuousOn
    ⟨hAT,by change A≤F (Φ 0 x);rw [hΦ0];exact hx.le⟩
  change F (Φ t x)=A at htA
  have ht0 : t<0 := lt_of_le_of_ne ht.2 fun hh => by
    rw [hh,hΦ0] at htA;exact hx.ne' htA
  refine ⟨-t,by linarith,?_ ,by simpa using htA⟩
  intro u hu
  apply hKW
  have hu' : 0≤-u := by linarith [hu.2]
  have htu : t≤u := by simpa using hu.1
  simpa only [neg_neg] using htrap (-u) hu' (by rw [neg_neg,←htA];exact hmono htu)

/-- Four exact transits for an isolated cancelling pair, using the
uniqueness of the actual orbit from p to q, rather than separate
transit hypotheses. The sets are the incoming and outgoing Morse
spheres, or any corresponding regular sections. -/
theorem w2_pair_four_transits_of_unique_connection_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    (hXnn : ∀ z, 0≤X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x=x)
    (hΦadd : ∀ s t x, Φ s (Φ t x)=Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K⊆W)
    (hpos : ∀ z∈K, ¬ IsCriticalPt 5 F z → 0<X.lieDeriv F z)
    (p q : M) (honly : ∀ z∈K, IsCriticalPt 5 F z → z=p ∨ z=q)
    {A a b B : ℝ} (hA : A<a) (hB : b<B)
    (Pout Pin Qout Qin : Set M) (u v : M)
    (hu : u∈Pout) (hv : v∈Qin)
    (htrap : ∀ x∈Pout ∪ Pin ∪ Qout ∪ Qin,
      ∀ t, A≤F (Φ t x) → F (Φ t x)≤B → Φ t x∈K)
    (hPin : ∀ x∈Pin, A<F x ∧ F x<F p ∧ F x<F q ∧ F x<B)
    (hPout : ∀ x∈Pout, A<F x ∧ F p<F x ∧ F x<B ∧ F x=F u)
    (hQin : ∀ x∈Qin, A<F x ∧ F x<F q ∧ F x<B ∧ F x=F v)
    (hQout : ∀ x∈Qout, A<F x ∧ F p<F x ∧ F q<F x ∧ F x<B)
    (hupos : 0<X.lieDeriv F u) (hvpos : 0<X.lieDeriv F v)
    (hPoutlim : ∀ x∈Pout, Tendsto (fun t => Φ (-t) x) atTop (𝓝 p))
    (hQinlim : ∀ x∈Qin, Tendsto (fun t => Φ t x) atTop (𝓝 q))
    (hconn : ∃ t, v=Φ t u)
    (hunique : ∀ x, Tendsto (fun t => Φ (-t) x) atTop (𝓝 p) →
        Tendsto (fun t => Φ t x) atTop (𝓝 q) → ∃ t, x=Φ t u) :
    (∀ x∈Pout, x≠u → ∃ T>0, (∀ t∈Set.Icc 0 T, Φ t x ∈W) ∧ b<F (Φ T x)) ∧
    (∀ x∈Qout, ∃ T>0, (∀ t∈Set.Icc 0 T, Φ t x∈W) ∧ b<F (Φ T x)) ∧
    (∀ x∈Qin, x≠v → ∃ T>0, (∀ t∈Set.Icc (-T) 0, Φ t x∈W) ∧ F (Φ (-T) x)<a) ∧
    (∀ x∈Pin, ∃ T>0, (∀ t∈Set.Icc (-T) 0, Φ t x∈W) ∧ F (Φ (-T) x)<a) := by
  have hmono (x : M) : Monotone (fun t => F (Φ t x)) :=
    monotone_of_deriv_nonneg
      (fun t => ((hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
      (fun t => by rw [((hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv];exact hXnn _)
  have hfin : {z∈K | IsCriticalPt 5 F z}.Finite :=
    ((Set.finite_singleton q).insert p).subset fun z hz => by simpa using honly z hz.1 hz.2
  have hlim_ge (x z : M) (hl : Tendsto (fun t => Φ t x) atTop (𝓝 z)) : F x≤F z := by
    have hh := w2_cluster_height_upper_5d hF.continuous (hmono x) hl.mapClusterPt 0
    simpa only [hΦ0] using hh
  have hlim_le (x z : M) (hl : Tendsto (fun t => Φ (-t) x) atTop (𝓝 z)) : F z≤F x := by
    have hm : Monotone ((fun w => -F w) ∘ (fun t => Φ (-t) x)) := fun a b hab => by
      change -F (Φ (-a) x)≤-F (Φ (-b) x)
      exact neg_le_neg (hmono x (neg_le_neg hab))
    have hh := w2_cluster_height_upper_5d hF.continuous.neg hm hl.mapClusterPt 0
    change -F (Φ (-0) x)≤-F z at hh
    simp only [neg_zero,hΦ0] at hh
    linarith
  have hfw (x : M) (hx : x∈Pout ∪ Pin ∪ Qout ∪ Qin) (hxa : A<F x) (hxb : F x<B)
      (havoid : ¬ Tendsto (fun t => Φ t x) atTop (𝓝 p) ∧
        ¬ Tendsto (fun t => Φ t x) atTop (𝓝 q)) :
      ∃ T>0, (∀ t∈Set.Icc 0 T,Φ t x∈W)∧ b<F (Φ T x) := by
    obtain ⟨T,hT,hW,hFtop⟩ := w2_forward_transit_of_no_critical_limit_5d X F hF hXnn
      Φ hΦ0 hΦadd hΦcont hΦcurve hK hKW hpos hfin x hxb
      (fun t ht htB => htrap x hx t (hxa.le.trans (by simpa only [hΦ0] using hmono x ht)) htB)
      (fun z hz hzcrit => by
        rcases honly z hz hzcrit with rfl|rfl
        · exact havoid.1
        · exact havoid.2)
    exact ⟨T,hT,hW,by rw [hFtop];exact hB⟩
  have hbw (x : M) (hx : x∈Pout ∪ Pin ∪ Qout ∪ Qin) (hxa : A<F x) (hxb : F x<B)
      (havoid : ¬ Tendsto (fun t => Φ (-t) x) atTop (𝓝 p) ∧
        ¬ Tendsto (fun t => Φ (-t) x) atTop (𝓝 q)) :
      ∃ T>0, (∀ t∈Set.Icc (-T) 0, Φ t x∈W)∧ F (Φ (-T) x)<a := by
    obtain ⟨T,hT,hW,hFbot⟩ := w2_backward_transit_of_no_critical_limit_5d X F hF hXnn
      Φ hΦ0 hΦadd hΦcont hΦcurve hK hKW hpos hfin x hxa
      (fun t ht htA => htrap x hx (-t) htA
        ((by simpa only [hΦ0] using hmono x (neg_nonpos.mpr ht) : F (Φ (-t) x)≤F x).trans hxb.le))
      (fun z hz hzcrit => by
        rcases honly z hz hzcrit with rfl|rfl
        · exact havoid.1
        · exact havoid.2)
    exact ⟨T,hT,hW,by rw [hFbot];exact hA⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx hne
    have hh := hPout x hx
    apply hfw x (Or.inl (Or.inl (Or.inl hx))) hh.1 hh.2.2.1
    refine ⟨fun hl => hh.2.1.not_ge (hlim_ge x p hl),?_⟩
    intro hl
    obtain ⟨t,ht⟩ := hunique x (hPoutlim x hx) hl
    have he : F (Φ t u)=F u := by rw [←ht];exact hh.2.2.2
    have ht0 := w2_flow_initial_height_unique_of_pos_5d X F hF hXnn Φ hΦ0 hΦcurve u hupos t he
    exact hne (by rw [ht,ht0,hΦ0])
  · intro x hx
    have hh := hQout x hx
    exact hfw x (Or.inl (Or.inr hx)) hh.1 hh.2.2.2
      ⟨fun hl => hh.2.1.not_ge (hlim_ge x p hl),fun hl => hh.2.2.1.not_ge (hlim_ge x q hl)⟩
  · intro x hx hne
    have hh := hQin x hx
    apply hbw x (Or.inr hx) hh.1 hh.2.2.1
    refine ⟨?_,fun hl => hh.2.1.not_ge (hlim_le x q hl)⟩
    intro hl
    obtain ⟨t,ht⟩ := hunique x hl (hQinlim x hx)
    obtain ⟨s,hs⟩ := hconn
    have heq : x=Φ (t-s) v := by rw [hs,hΦadd,show t-s+s=t by ring,←ht]
    have he : F (Φ (t-s) v)=F v := by rw [←heq];exact hh.2.2.2
    have ht0 := w2_flow_initial_height_unique_of_pos_5d X F hF hXnn Φ hΦ0 hΦcurve v hvpos (t-s) he
    exact hne (by rw [heq,ht0,hΦ0])
  · intro x hx
    have hh := hPin x hx
    exact hbw x (Or.inl (Or.inl (Or.inr hx))) hh.1 hh.2.2.2
      ⟨fun hl => hh.2.1.not_ge (hlim_le x p hl),fun hl => hh.2.2.1.not_ge (hlim_le x q hl)⟩

#print axioms w2_flow_initial_height_unique_of_pos_5d
#print axioms w2_forward_transit_of_no_critical_limit_5d
#print axioms w2_backward_transit_of_no_critical_limit_5d
#print axioms w2_pair_four_transits_of_unique_connection_5d
end Poincare4DModern.Outer
