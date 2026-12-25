import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeDiscFill5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalFiniteTrap5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalDirectedAnnularFlow5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Low-index forward flow obstructions have countable smooth
two-dimensional carriers. Regular hitting times are continuous even with
a complete compact cutoff of the ascent field. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

open private negEucEmb negEucEmb_norm from
  Submission.P4D.Poincare4DModern.Outer.MiddleLevelGradientProjection5D

section Trace

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ,Euc5)) ∞ M]

/-- The basin of forward convergence to finitely or countably many critical
points with exact Morse models and indices at most two is covered by a
countable smooth two-dimensional trace. No uniform bound on the arrival
time in their Morse charts is needed. -/
theorem w2_forward_trade_basin_trace_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦsm : ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euc5))) (𝓘(ℝ,Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {ι : Type} [Countable ι] (p : ι → M) (k : ι → ℕ) (R : ι → ℝ)
    (φ : ι → OpenPartialHomeomorph M Euc5)
    (hk : ∀ i, k i ≤ 2) (hR : ∀ i, 0 < R i)
    (hφma : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M)
    (hφzero : ∀ i, (φ i).symm 0 = p i)
    (hcb : ∀ i, Metric.closedBall (0:Euc5) (R i) ⊆ (φ i).target)
    (hmodel : ∀ i y, y ∈ Metric.closedBall (0:Euc5) (R i) →
      chartVec (φ i) X.toFun y = morseGrad2 (k i) y) :
    IsSmooth2DTrace5D {x : M | ∃ i, Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 (p i))} := by
  let s (j : ι × ℕ) : Set (Euc (k j.1)) := Metric.ball 0 (R j.1)
  let f (j : ι × ℕ) (u : Euc (k j.1)) : M :=
    Φ (-(j.2 : ℝ)) ((φ j.1).symm (negEucEmb (k j.1) u))
  have hf (j : ι × ℕ) :
      MDifferentiableOn (𝓘(ℝ,Euc (k j.1))) (𝓘(ℝ,Euc5)) (f j) (s j) := by
    have hfixed : ContMDiff (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ (Φ (-(j.2 : ℝ))) :=
      hΦsm.comp (contMDiff_const.prodMk contMDiff_id)
    have hsm : ContMDiffOn (𝓘(ℝ,Euc (k j.1))) (𝓘(ℝ,Euc5)) ∞ (f j) (s j) :=
      hfixed.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas (hφma j.1)).comp
          (negEucEmb (k j.1)).contDiff.contMDiff.contMDiffOn (fun u hu => by
            apply hcb j.1
            rw [mem_closedBall_zero_iff,negEucEmb_norm (by have := hk j.1; omega)]
            exact (mem_ball_zero_iff.mp hu).le))
    exact hsm.mdifferentiableOn (by simp)
  have htrace : IsSmooth2DTrace5D (⋃ j : ι × ℕ, f j '' s j) :=
    isSmooth2DTrace5D_iUnion (fun j : ι × ℕ => isSmooth2DTrace5D_of_le_two (hk j.1) (hf j))
  apply isSmooth2DTrace5D_mono _ htrace
  intro x hx
  obtain ⟨i,hlim⟩ := hx
  obtain ⟨T,_,hT⟩ := w2_convergent_flow_enters_stable_axis_5d
    X Φ hΦcurve hlim (hφma i) (hR i) (hcb i) (hφzero i) (k i) (hmodel i)
  obtain ⟨n,hn⟩ := exists_nat_gt T
  have htn := hT n hn.le
  let z := φ i (Φ (n:ℝ) x)
  let u : Euc (k i) := WithLp.toLp 2 (fun j : Fin (k i) => z ⟨j.1, by have := j.2; have := hk i; omega⟩)
  have hzu : negEucEmb (k i) u = z := by
    ext j
    unfold negEucEmb
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    split_ifs with hj
    · rfl
    · exact (htn.2.2 j (Nat.le_of_not_gt hj)).symm
  refine Set.mem_iUnion.mpr ⟨(i,n),u,?_,?_⟩
  · change u ∈ Metric.ball (0:Euc (k i)) (R i)
    rw [mem_ball_zero_iff,← negEucEmb_norm (by have := hk i; omega : k i ≤ 5),hzu]
    exact mem_ball_zero_iff.mp htn.2.1
  · change Φ (-(n : ℝ)) ((φ i).symm (negEucEmb (k i) u)) = x
    rw [hzu,show z = φ i (Φ (n:ℝ) x) from rfl,(φ i).left_inv htn.1,hΦadd,neg_add_cancel,hΦ0]

end Trace

section Hit
variable {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ,Euc5)) ∞ M]

/-- Regular crossings are stable in initial conditions. On their open set
the chosen crossing time is unique and continuous. -/
theorem w2_regular_hit_time_continuous_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦsm : ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euc5))) (𝓘(ℝ,Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (F : M → ℝ) (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    (hmono : ∀ x, Monotone (fun t => F (Φ t x))) (c : ℝ) :
    let W := {x : M | ∃ t : ℝ, F (Φ t x) = c ∧ 0 < X.lieDeriv F (Φ t x)}
    IsOpen W ∧
    ∃ τ : W → ℝ, Continuous τ ∧
      (∀ x, F (Φ (τ x) x.1) = c ∧ 0 < X.lieDeriv F (Φ (τ x) x.1)) ∧
      (∀ x : W, ∀ t : ℝ, F (Φ t x.1) = c → t = τ x) := by
  intro W
  have hΦcont (t : ℝ) : Continuous (Φ t) :=
    hΦsm.continuous.comp (continuous_const.prodMk continuous_id)
  have htimecont (x : M) : Continuous (fun t => Φ t x) :=
    hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
  have hder (x : M) (t : ℝ) : HasDerivAt (fun s => F (Φ s x)) (X.lieDeriv F (Φ t x)) t :=
    (hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)
  have hpos_cont : Continuous (fun x => X.lieDeriv F x) :=
    (X.contMDiff_lieDeriv hF).continuous
  have hloc (x : M) (t : ℝ) (heq : F (Φ t x) = c) (hpos : 0 < X.lieDeriv F (Φ t x))
      (ε : ℝ) (hε : 0 < ε) :
      ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, ∃ s : ℝ, |s-t| < ε ∧
        F (Φ s y) = c ∧ 0 < X.lieDeriv F (Φ s y) := by
    let A : Set (ℝ × M) := {p | 0 < X.lieDeriv F (Φ p.1 p.2)}
    have hA : IsOpen A := isOpen_lt continuous_const (hpos_cont.comp hΦsm.continuous)
    obtain ⟨I,V,hI,hV,htI,hxV,hsub⟩ := isOpen_prod_iff.mp hA t x hpos
    obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hI t htI
    let e := min (d/2) (ε/2)
    have he : 0 < e := lt_min (half_pos hd) (half_pos hε)
    have hed : e < d := (min_le_left _ _).trans_lt (half_lt_self hd)
    have heε : e < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    have hseg : Set.Icc (t-e) (t+e) ⊆ I := by
      intro s hs
      apply hball
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hs.1,hs.2]
    have hstrict : StrictMonoOn (fun s => F (Φ s x)) (Set.Icc (t-e) (t+e)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        ((hF.continuous.comp (htimecont x)).continuousOn)
      intro s hs
      change 0 < deriv (fun s => F (Φ s x)) s
      rw [(hder x s).deriv]
      exact hsub (show (s,x) ∈ I ×ˢ V from ⟨hseg (interior_subset hs),hxV⟩)
    have hlo := hstrict (show t-e ∈ Set.Icc (t-e) (t+e) by constructor <;> linarith)
      (show t ∈ Set.Icc (t-e) (t+e) by constructor <;> linarith) (by linarith : t-e < t)
    have hhi := hstrict (show t ∈ Set.Icc (t-e) (t+e) by constructor <;> linarith)
      (show t+e ∈ Set.Icc (t-e) (t+e) by constructor <;> linarith) (by linarith : t < t+e)
    change F (Φ (t-e) x) < F (Φ t x) at hlo
    change F (Φ t x) < F (Φ (t+e) x) at hhi
    rw [heq] at hlo hhi
    let O := V ∩ {y | F (Φ (t-e) y) < c} ∩ {y | c < F (Φ (t+e) y)}
    refine ⟨O,(hV.inter (isOpen_lt (hF.continuous.comp (hΦcont (t-e))) continuous_const)).inter
      (isOpen_lt continuous_const (hF.continuous.comp (hΦcont (t+e)))),⟨⟨hxV,hlo⟩,hhi⟩,?_⟩
    intro y hy
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc (by linarith : t-e ≤ t+e)
      (hF.continuous.comp (htimecont y)).continuousOn ⟨hy.1.2.le,hy.2.le⟩
    exact ⟨s,abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩,hs',
      hsub (show (s,y) ∈ I ×ˢ V from ⟨hseg hs,hy.1.1⟩)⟩
  have hW : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨t,ht,htp⟩ := hx
    obtain ⟨O,hO,hxO,hprop⟩ := hloc x t ht htp 1 zero_lt_one
    exact Filter.mem_of_superset (hO.mem_nhds hxO) (fun y hy => by
      obtain ⟨s,_,hs,hp⟩ := hprop y hy
      exact ⟨s,hs,hp⟩)
  let τ : W → ℝ := fun x => x.2.choose
  have hτ (x : W) := x.2.choose_spec
  have hunique (x : W) (t : ℝ) (ht : F (Φ t x.1) = c) : t = τ x := by
    have heq := (hτ x).1
    have hpos := (hτ x).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hh : Set.EqOn (fun s => F (Φ s x.1)) (fun _ => c) (Set.Icc t (τ x)) :=
        fun s hs => le_antisymm (heq ▸ hmono x.1 hs.2) (ht ▸ hmono x.1 hs.1)
      have he : derivWithin (fun s => F (Φ s x.1)) (Set.Icc t (τ x)) (τ x) = 0 := by
        rw [derivWithin_congr hh heq]
        exact congrFun (derivWithin_const _ _) (τ x)
      have hd : derivWithin (fun s => F (Φ s x.1)) (Set.Icc t (τ x)) (τ x) =
          X.lieDeriv F (Φ (τ x) x.1) :=
        (hder x.1 (τ x)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt _ ⟨hlt.le,le_rfl⟩)
      linarith
    · have hh : Set.EqOn (fun s => F (Φ s x.1)) (fun _ => c) (Set.Icc (τ x) t) :=
        fun s hs => le_antisymm (ht ▸ hmono x.1 hs.2) (heq ▸ hmono x.1 hs.1)
      have he : derivWithin (fun s => F (Φ s x.1)) (Set.Icc (τ x) t) (τ x) = 0 := by
        rw [derivWithin_congr hh heq]
        exact congrFun (derivWithin_const _ _) (τ x)
      have hd : derivWithin (fun s => F (Φ s x.1)) (Set.Icc (τ x) t) (τ x) =
          X.lieDeriv F (Φ (τ x) x.1) :=
        (hder x.1 (τ x)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hgt _ ⟨le_rfl,hgt.le⟩)
      linarith
  refine ⟨hW,τ,?_,hτ,hunique⟩
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨O,hO,hxO,hprop⟩ := hloc x.1 (τ x) (hτ x).1 (hτ x).2 ε hε
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp ((hO.preimage continuous_subtype_val).mem_nhds hxO)
  refine ⟨d,hd,fun y hy => ?_⟩
  obtain ⟨s,hs,hsc,_⟩ := hprop y.1 (hball hy)
  rw [← hunique y s hsc,Real.dist_eq]
  exact hs

end Hit

#print axioms w2_forward_trade_basin_trace_5d
#print axioms w2_regular_hit_time_continuous_5d
end Poincare4DModern.Outer
