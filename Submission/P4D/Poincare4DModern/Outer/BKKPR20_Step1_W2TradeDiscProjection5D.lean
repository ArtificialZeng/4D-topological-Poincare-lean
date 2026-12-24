import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeDiscFlowTrace5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2Reduction5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual ascent-field projection of bounded-height, bounded-radius
sets past low-index critical points, excluding a closed smooth trace.
The full actual flow, not merely a continuous retraction, is retained. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- On the actual strip below a regular level of height at most five halves,
all points in a prescribed compact radial band except a closed smooth
two-dimensional trace project by the actual ascent flow to that regular level.
Exact chart hypotheses are needed only for critical points within the
buffered trap. -/
theorem w2_exists_trade_forward_projection_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (r₀ R a b : ℝ) (ha : -(1/2:ℝ) < a) (hb : b < 11/2)
    (hb_reg : ∀ x : CappedInterior U, S.F_self x.1 = b →
      ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x)
    (hlow : ∀ x : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x →
      a ≤ S.F_self x.1 → S.F_self x.1 ≤ b → (S.critIdx x).1 ≤ 2)
    (hgerm : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      |S.r_sm p.1-r₀| ≤ R+4 → a ≤ S.F_self p.1 → S.F_self p.1 ≤ b →
      ∃ (φ : OpenPartialHomeomorph (CappedInterior U) Euc5) (ρ : ℝ),
        φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧
        φ.symm 0 = p ∧ 0 < ρ ∧ Metric.closedBall (0:Euc5) ρ ⊆ φ.target ∧
        (∀ y ∈ Metric.closedBall (0:Euc5) ρ,
          chartVec φ S.X_self.toFun y = morseGrad2 (S.critIdx p).1 y)) :
    let M := CappedInterior U
    let F : M → ℝ := S.F_self ∘ Subtype.val
    let r : M → ℝ := S.r_sm ∘ Subtype.val
    let B := {x : M | |r x-r₀| ≤ R ∧ a ≤ F x ∧ F x ≤ b}
    let K := {x : M | |r x-r₀| ≤ R+4 ∧ a ≤ F x ∧ F x ≤ b}
    ∃ (Y : SmoothVectorField 5 M) (Φ : ℝ → M → M) (G Z : Set M)
      (τ : G → ℝ),
      IsOpen G ∧ IsClosed Z ∧ IsSmooth2DTrace5D Z ∧ Z = B \ G ∧
      (∀ x ∈ K, Y.toFun x = S.X_self.toFun x) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ s (Φ t x) = Φ (s+t) x) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euc5))) (𝓘(ℝ,Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ) ∧
      Continuous τ ∧ (∀ x, F (Φ (τ x) x.1) = b) ∧
      (∀ x : G, ∀ t : ℝ, F (Φ t x.1) = b → t = τ x) ∧
      (∀ x : G, x.1 ∈ B → 0 ≤ τ x ∧
        (∀ t ∈ Set.Icc 0 (τ x), Φ t x.1 ∈ K) ∧
        |r (Φ (τ x) x.1)-r x.1| ≤ 4) := by
  intro M F r B K
  let Dg := W2DirectedMorseData5D.forward S
  obtain ⟨Y,W,Kcut,Φ,hK,hW,hKW,hWK,hKcut,hKcutV,hYX,hYzero,
    ⟨η,hη,hηrng,hYη⟩,hΦ0,hΦadd,hΦsm,hΦcurve,hnn,hpos,hspread,htrap⟩ :=
    exists_w2_directed_annular_band_cutoff_flow_5d S Dg
      (w2_directed_forward_spread S) r₀ R a b (a-1) (b+1) 1 (by norm_num)
      ha hb (by linarith) (by linarith)
  have hFK : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F := S.F_self_smooth_int
  have hr : Continuous r := S.r_sm_smooth_int.continuous
  have hΦcont (t : ℝ) : Continuous (Φ t) :=
    hΦsm.continuous.comp (continuous_const.prodMk continuous_id)
  have htimecont (x : M) : Continuous (fun t => Φ t x) :=
    hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
  have hder (x : M) (t : ℝ) : HasDerivAt (fun s => F (Φ s x)) (Y.lieDeriv F (Φ t x)) t :=
    (hΦcurve x).hasDerivAt_comp isOpen_univ hFK (Set.mem_univ t)
  have hmono (x : M) : Monotone (fun t => F (Φ t x)) := by
    apply monotone_of_deriv_nonneg (fun t => (hder x t).differentiableAt)
    intro t
    rw [(hder x t).deriv]
    exact hnn _
  let G : Set M := {x | ∃ t : ℝ, F (Φ t x) = b ∧ 0 < Y.lieDeriv F (Φ t x)}
  obtain ⟨hG,τ,hτ,hτprop,hτunique⟩ := w2_regular_hit_time_continuous_5d Y Φ hΦsm hΦcurve F hFK hmono b
  let Z := B \ G
  have hB : IsClosed B := (isClosed_le (hr.sub continuous_const).abs continuous_const).inter
    ((isClosed_le continuous_const hFK.continuous).inter (isClosed_le hFK.continuous continuous_const))
  have hZ : IsClosed Z := hB.sdiff hG
  let I := {x : M // x ∈ K ∧ IsCriticalPt 5 F x}
  have hIfin : ({x : M | x ∈ K ∧ IsCriticalPt 5 F x}).Finite :=
    (S.toBoundedSpread.crit_in_sublevel_finite (r₀+R+4)).subset (fun x hx => by
      refine ⟨hx.2,?_⟩
      have hh := (abs_le.mp hx.1.1).2
      change S.r_sm x.1 - r₀ ≤ R+4 at hh
      change S.r_sm x.1 ≤ _
      linarith)
  letI : Countable I := hIfin.countable.to_subtype
  have hLocal (i : I) :
      ∃ (φ : OpenPartialHomeomorph M Euc5) (ρ : ℝ),
        φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M ∧
        φ.symm 0 = i.1 ∧ 0 < ρ ∧ Metric.closedBall (0:Euc5) ρ ⊆ φ.target ∧
        (∀ y ∈ Metric.closedBall (0:Euc5) ρ,
          chartVec φ Y.toFun y = morseGrad2 (S.critIdx i.1).1 y) := by
    obtain ⟨φ,ρ,hφma,hφzero,hρ,hcb,hmodel⟩ :=
      hgerm i.1 i.2.2 i.2.1.1 i.2.1.2.1 i.2.1.2.2
    have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' W) :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hW
    have h0 : (0:Euc5) ∈ φ.target ∩ φ.symm ⁻¹' W := ⟨hcb (Metric.mem_closedBall_self hρ.le),
      by change φ.symm 0 ∈ W; rw [hφzero]; exact hKW i.2.1⟩
    obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO _ h0
    let d := min ρ (ε/2)
    have hd : 0 < d := lt_min hρ (half_pos hε)
    have hdρ : d ≤ ρ := min_le_left _ _
    have hdε : d < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    refine ⟨φ,d,hφma,hφzero,hd,fun y hy => (hεO (Metric.closedBall_subset_ball hdε hy)).1,?_⟩
    intro y hy
    have hyW : φ.symm y ∈ W := (hεO (Metric.closedBall_subset_ball hdε hy)).2
    unfold chartVec
    rw [hYX _ hyW]
    exact hmodel y (Metric.closedBall_subset_closedBall hdρ hy)
  choose φ ρ hφma hφzero hρ hcb hmodel using hLocal
  have hlow' (i : I) : (S.critIdx i.1).1 ≤ 2 := hlow i.1 i.2.2 i.2.1.2.1 i.2.1.2.2
  have hTrace := w2_forward_trade_basin_trace_5d Y Φ hΦ0 hΦadd hΦsm hΦcurve
    (fun i : I => i.1) (fun i : I => (S.critIdx i.1).1) ρ φ hlow' hρ hφma hφzero hcb hmodel
  have hBadTrace : IsSmooth2DTrace5D Z := by
    apply isSmooth2DTrace5D_mono _ hTrace
    intro x hx
    have hxB := hx.1
    have hlimit : ∀ t ≥ 0, F (Φ t x) ≤ b := by
      intro t ht
      by_contra hn
      have hle := hxB.2.2
      have h0 : F (Φ 0 x) ≤ b := by rw [hΦ0]; exact hle
      obtain ⟨s,hs,hse⟩ := intermediate_value_Icc ht
        (hFK.continuous.comp (htimecont x)).continuousOn ⟨h0,(lt_of_not_ge hn).le⟩
      change F (Φ s x) = b at hse
      have hlowS : a ≤ F (Φ s x) := by rw [hse]; exact hxB.2.1.trans hxB.2.2
      have hmem := htrap x hxB.1 s hlowS hse.le
      have hderpos := hpos _ (hKW hmem) (hb_reg _ hse)
      exact hx.2 ⟨s,hse,hderpos⟩
    have hKtrap (t : ℝ) (ht : 0 ≤ t) : Φ t x ∈ K := by
      have hl := hmono x ht
      change F (Φ 0 x) ≤ F (Φ t x) at hl
      rw [hΦ0] at hl
      exact htrap x hxB.1 t (hxB.2.1.trans hl) (hlimit t ht)
    obtain ⟨p,hpK,hpcrit,hplim⟩ :=
      w2_tendsto_critical_of_finite_compact_trap_5d Y F hFK hnn Φ hΦ0 hΦadd
        hΦcont hΦcurve x b hlimit hK hKtrap (fun p hp => hpos p (hKW hp)) hIfin
    exact ⟨⟨p,hpK,hpcrit⟩,hplim⟩
  refine ⟨Y,Φ,G,Z,τ,hG,hZ,hBadTrace,rfl,fun x hx => hYX x (hKW hx),
    hΦ0,hΦadd,hΦsm,hΦcurve,hτ,fun x => (hτprop x).1,hτunique,?_⟩
  intro x hx
  have ht : 0 ≤ τ x := by
    by_contra hn
    have he := hmono x.1 (lt_of_not_ge hn).le
    change F (Φ (τ x) x.1) ≤ F (Φ 0 x.1) at he
    rw [(hτprop x).1,hΦ0] at he
    have hf : F x.1 = b := le_antisymm hx.2.2 he
    have hzero : F (Φ 0 x.1) = b := by rw [hΦ0]; exact hf
    have := hτunique x 0 hzero
    linarith
  refine ⟨ht,fun t htime => ?_,hspread _ _⟩
  have hlo := hmono x.1 htime.1
  have hhi := hmono x.1 htime.2
  change F (Φ 0 x.1) ≤ F (Φ t x.1) at hlo
  change F (Φ t x.1) ≤ F (Φ (τ x) x.1) at hhi
  rw [hΦ0] at hlo
  rw [(hτprop x).1] at hhi
  exact htrap x.1 hx.1 t (hx.2.1.trans hlo) hhi

#print axioms w2_exists_trade_forward_projection_5d
end Poincare4DModern.Outer
