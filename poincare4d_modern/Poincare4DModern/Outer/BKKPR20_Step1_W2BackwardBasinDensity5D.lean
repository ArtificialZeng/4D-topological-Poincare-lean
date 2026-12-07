import Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalFlow5D
import Poincare4DModern.Outer.MiddleLevelOneConnectedAndCollar5D

/-! Generic backward-limit avoidance in dimension five. Each non-minimal
critical point has a contracting backward coordinate plane of dimension
at most four. Countable integer-time translates of these local planes
cover its whole backward basin; the Sard dimension bound gives dense
avoidance. Flow invariance transfers density to a regular section. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Euc 5
private abbrev Euc4' := Euc 4

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ,Euc5)) ∞ M]

theorem w2_morseGrad2_backward_stable_axis_5d
    {k : ℕ} {R : ℝ} {y : ℝ → Euc5}
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (-morseGrad2 k (y t)) t)
    (hbdd : ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ R)
    (i : Fin 5) (hi : i.1 < k) : y 0 i = 0 := by
  let yi : ℝ → ℝ := fun t => y t i
  let h : ℝ → ℝ := fun t => Real.exp (-2 * t) * yi t
  have hdi (t : ℝ) (ht : 0 ≤ t) : HasDerivAt yi (2 * yi t) t := by
    have he := (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have hm : (-morseGrad2 k (y t)) i = 2 * yi t := by
      simp [morseGrad2, morseGradVec, yi, hi, PiLp.smul_apply, smul_eq_mul]
    simpa [yi, Function.comp_def, hm] using he
  have hdh (t : ℝ) (ht : 0 ≤ t) : HasDerivAt h 0 t := by
    have he : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2 * Real.exp (-2 * t)) t := by
      have hdlin : HasDerivAt (fun t : ℝ => (-2 : ℝ) * t) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-2 * t)).comp t hdlin
    convert he.mul (hdi t ht) using 1
    ring
  have hconst (t : ℝ) (ht : 0 ≤ t) : h t = h 0 := by
    by_cases ht0 : t = 0
    · rw [ht0]
    have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) htp
      (fun s hs => (hdh s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => hdh s hs.1.le)
    have : h t - h 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
    linarith
  by_contra hne
  have hy0 : yi 0 ≠ 0 := hne
  have habs : 0 < |yi 0| := abs_pos.mpr hy0
  let T : ℝ := max 0 (Real.log ((|R| + 1) / |yi 0|)) + 1
  have hT : 0 ≤ T := by dsimp [T]; linarith [le_max_left (0 : ℝ) (Real.log ((|R| + 1) / |yi 0|))]
  have heq : Real.exp (-2 * T) * yi T = yi 0 := by
    simpa [h] using hconst T hT
  have hvalue : yi T = Real.exp (2 * T) * yi 0 := by
    calc yi T = Real.exp (2 * T) * (Real.exp (-2 * T) * yi T) := by
          rw [← mul_assoc, ← Real.exp_add, show 2 * T + -2 * T = 0 by ring, Real.exp_zero, one_mul]
      _ = _ := by rw [heq]
  have hlarge : (|R| + 1) / |yi 0| < Real.exp (2 * T) := by
    rw [← Real.exp_log (div_pos (by linarith [abs_nonneg R]) habs)]
    exact Real.exp_lt_exp.mpr (by
      dsimp [T]; linarith [le_max_left (0 : ℝ) (Real.log ((|R| + 1) / |yi 0|)),
        le_max_right (0 : ℝ) (Real.log ((|R| + 1) / |yi 0|))])
  have hbounded : |yi T| ≤ R := (PiLp.norm_apply_le (y T) i).trans (hbdd T hT)
  have hgt : |R| + 1 < |yi T| := by
    rw [hvalue, abs_mul, abs_of_pos (Real.exp_pos (2 * T))]
    exact (div_lt_iff₀ habs).mp hlarge
  linarith [le_abs_self R]

theorem w2_convergent_backward_flow_enters_stable_axis_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {p x : M} (hlim : Tendsto (fun t : ℝ => Φ (-t) x) atTop (𝓝 p))
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hp : φ.symm 0 = p) (k : ℕ)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 k y) :
    ∃ T : ℝ, 0 ≤ T ∧
      (∀ t ≥ T, Φ (-t) x ∈ φ.source ∧ φ (Φ (-t) x) ∈ Metric.ball (0 : Euc5) R ∧
        ∀ i : Fin 5, i.1 < k → φ (Φ (-t) x) i = 0) := by
  let V := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc5) R
  have hV : IsOpen V := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have hz : (0 : Euc5) ∈ φ.target := hcb (Metric.mem_closedBall_self hR.le)
  have hps : p ∈ φ.source := hp ▸ φ.map_target hz
  have hp0 : φ p = 0 := by rw [← hp, φ.right_inv hz]
  have hpV : p ∈ V := ⟨hps, by change φ p ∈ Metric.ball (0 : Euc5) R; rw [hp0]; exact Metric.mem_ball_self hR⟩
  have hfin : ∀ᶠ t : ℝ in atTop, Φ (-t) x ∈ V := hlim (hV.mem_nhds hpV)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hfin
  let T := max 0 T₀
  have hT : 0 ≤ T := le_max_left _ _
  refine ⟨T, hT, fun t ht => ?_⟩
  have hmem : Φ (-t) x ∈ V := hT₀ t ((le_max_right 0 T₀).trans ht)
  refine ⟨hmem.1, hmem.2, ?_⟩
  intro i hi
  let y : ℝ → Euc5 := fun u => φ (Φ (-(t + u)) x)
  have hstay (u : ℝ) (hu : 0 ≤ u) : Φ (-(t + u)) x ∈ V :=
    hT₀ _ ((le_max_right 0 T₀).trans (ht.trans (le_add_of_nonneg_right hu)))
  have hh (u : ℝ) (hu : 0 ≤ u) : HasDerivAt y (-morseGrad2 k (y u)) u := by
    have hxu := hstay u hu
    have hder := (hΦcurve x).2 (-(t + u)) (Set.mem_univ _) φ hφma hxu.1
    have hline : HasDerivAt (fun u : ℝ => -(t + u)) (-1) u := ((hasDerivAt_id u).const_add t).neg
    have hu_ball : y u ∈ Metric.closedBall (0 : Euc5) R :=
      Metric.ball_subset_closedBall hxu.2
    have hdcomp := hder.scomp u hline
    rw [hmodel _ hu_ball, neg_one_smul] at hdcomp
    exact hdcomp
  have hbounded (u : ℝ) (hu : 0 ≤ u) : ‖y u‖ ≤ R := by
    have hu_ball := (hstay u hu).2
    exact (mem_ball_zero_iff.mp hu_ball).le
  have he := w2_morseGrad2_backward_stable_axis_5d hh hbounded i hi
  simpa [y] using he

/-- Countably many differentiable maps of four-dimensional domains
into a five-manifold have dense complement; use one chart on each
given nonempty open set. -/
theorem w2_dense_complement_of_countable_four_traces
    {ι : Type*} [Countable ι] (s : ι → Set Euc4') (f : ι → Euc4' → M)
    (hf : ∀ i, MDifferentiableOn (𝓘(ℝ,Euc4')) (𝓘(ℝ,Euc5)) (f i) (s i)) :
    Dense ((⋃ i, f i '' s i)ᶜ) := by
  refine dense_iff_inter_open.mpr ?_
  intro V hV hVne
  obtain ⟨p,hp⟩ := hVne
  let e := chartAt Euc5 p
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Euc5)) (n := ∞) p
  have hsrc : p ∈ e.source := mem_chart_source Euc5 p
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hV
  have hep : e p ∈ e.target ∩ e.symm ⁻¹' V := ⟨e.map_source hsrc,by
    change e.symm (e p) ∈ V
    rw [e.left_inv hsrc]
    exact hp⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO _ hep
  let A : ι → Set Euc5 := fun i => (e ∘ f i) '' (s i ∩ (f i) ⁻¹' e.source)
  have hdiff (i : ι) : DifferentiableOn ℝ (e ∘ f i) (s i ∩ f i ⁻¹' e.source) := by
    intro u hu
    have h1 : MDifferentiableWithinAt (𝓘(ℝ,Euc4')) (𝓘(ℝ,Euc5)) (f i)
        (s i ∩ f i ⁻¹' e.source) u := (hf i u hu.1).mono Set.inter_subset_left
    have h2 : MDifferentiableAt (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) e (f i u) :=
      ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hu.2)).mdifferentiableAt
        (by simp)
    exact mdifferentiableWithinAt_iff_differentiableWithinAt.mp (h2.comp_mdifferentiableWithinAt u h1)
  have hnull : ∀ i, volume (A i) = 0 := fun i =>
    volume_image_eq_zero_of_lt (by norm_num : 4 < 5) (hdiff i)
  have hnullU : volume (⋃ i, A i) = 0 := measure_iUnion_null hnull
  have hballne : volume (Metric.ball (e p) ε) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hε)
  obtain ⟨y,hy,hyn⟩ := Set.not_subset.mp (fun h : Metric.ball (e p) ε ⊆ ⋃ i, A i =>
    hballne (measure_mono_null h hnullU))
  let q := e.symm y
  have hqs : q ∈ e.source := e.map_target ((hball hy).1)
  refine ⟨q,(hball hy).2,?_⟩
  intro h
  obtain ⟨i,z,hz,heq⟩ := Set.mem_iUnion.mp h
  have hy_eq : e (f i z) = y := by rw [heq]; exact e.right_inv ((hball hy).1)
  have hzsrc : f i z ∈ e.source := heq.symm ▸ hqs
  exact hyn (Set.mem_iUnion.mpr ⟨i,z,⟨hz,hzsrc⟩,hy_eq⟩)

/-- The backward basin of every positive-index exact Morse germ is
covered by countably many four-dimensional fixed-time translates.
There is no upper bound on the time needed to enter the germ. -/
theorem w2_dense_avoid_backward_nonmin_limits
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ a b x, Φ a (Φ b x) = Φ (a+b) x)
    (hΦsm : ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euc5))) (𝓘(ℝ,Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {ι : Type*} [Countable ι] (p : ι → M) (k : ι → ℕ) (R : ι → ℝ)
    (φ : ι → OpenPartialHomeomorph M Euc5)
    (hk : ∀ i, 1 ≤ k i)
    (hR : ∀ i, 0 < R i)
    (hφma : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M)
    (hφzero : ∀ i, (φ i).symm 0 = p i)
    (hcb : ∀ i, Metric.closedBall (0:Euc5) (R i) ⊆ (φ i).target)
    (hmodel : ∀ i y, y ∈ Metric.closedBall (0:Euc5) (R i) →
      chartVec (φ i) X.toFun y = morseGrad2 (k i) y) :
    Dense {x : M | ∀ i, ¬ Tendsto (fun t : ℝ => Φ (-t) x) atTop (𝓝 (p i))} := by
  let ins : Euc4' → Euc5 := fun u => insertCoord (0:Fin 5) (u,0)
  have hins : ContDiff ℝ ∞ ins :=
    (insertCoord (0:Fin 5)).contDiff.comp (contDiff_id.prodMk contDiff_const)
  let s : (ι × ℕ) → Set Euc4' := fun j => ins ⁻¹' Metric.ball (0:Euc5) (R j.1)
  let f : (ι × ℕ) → Euc4' → M := fun j u => Φ (j.2:ℝ) ((φ j.1).symm (ins u))
  have hfs (j : ι × ℕ) :
      ContMDiffOn (𝓘(ℝ,Euc4')) (𝓘(ℝ,Euc5)) ∞ (f j) (s j) := by
    have hfixed : ContMDiff (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ (Φ (j.2:ℝ)) :=
      hΦsm.comp (contMDiff_const.prodMk contMDiff_id)
    exact hfixed.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas (hφma j.1)).comp hins.contMDiff.contMDiffOn
        (fun u hu => hcb j.1 (Metric.ball_subset_closedBall hu)))
  have hd := w2_dense_complement_of_countable_four_traces s f
    (fun j => (hfs j).mdifferentiableOn (by simp))
  refine Dense.mono ?_ hd
  intro x hx i hlim
  obtain ⟨T,_,hT⟩ := w2_convergent_backward_flow_enters_stable_axis_5d
    X Φ hΦcurve hlim (hφma i) (hR i) (hcb i) (hφzero i) (k i) (hmodel i)
  obtain ⟨n,hn⟩ := exists_nat_gt T
  have hp := hT n hn.le
  let z := φ i (Φ (-(n:ℝ)) x)
  have hz : z (0:Fin 5) = 0 := hp.2.2 0 (by have := hk i; simp; omega)
  let u := dropCoord (0:Fin 5) z
  have hz_eq : ins u = z := by
    change insertCoord (0:Fin 5) (dropCoord 0 z,0) = z
    rw [← hz,insertCoord_dropCoord]
  apply hx
  refine Set.mem_iUnion.mpr ⟨(i,n), u, ?_, ?_⟩
  · change ins u ∈ Metric.ball (0:Euc5) (R i)
    rw [hz_eq]
    exact hp.2.1
  · change Φ (n:ℝ) ((φ i).symm (ins u)) = x
    rw [hz_eq,show z = φ i (Φ (-(n:ℝ)) x) from rfl,(φ i).left_inv hp.1,hΦadd,add_neg_cancel,hΦ0]

/-- A time-translation of an orbit does not change its backward-limit
predicate. -/
theorem w2_backward_limit_time_shift_iff
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ a b x, Φ a (Φ b x) = Φ (a+b) x)
    (x p : M) (s : ℝ) :
    Tendsto (fun t : ℝ => Φ (-t) (Φ s x)) atTop (𝓝 p) ↔
      Tendsto (fun t : ℝ => Φ (-t) x) atTop (𝓝 p) := by
  have haux (x : M) (s : ℝ) (h : Tendsto (fun t : ℝ => Φ (-t) x) atTop (𝓝 p)) :
      Tendsto (fun t : ℝ => Φ (-t) (Φ s x)) atTop (𝓝 p) := by
    have ht := h.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
    apply ht.congr'
    filter_upwards [] with t
    change Φ (-(t + -s)) x = Φ (-t) (Φ s x)
    rw [hΦadd]
    congr 1 <;> ring
  constructor
  · intro h
    have h' := haux (Φ s x) (-s) h
    rw [hΦadd,neg_add_cancel,hΦ0] at h'
    exact h'
  · exact haux x s

/-- Flow-invariant dense avoidance transfers to any genuine open product
flow box. The time coordinate may be any nonempty interval with its
subspace topology. -/
theorem w2_dense_avoid_on_open_flow_section
    (Φ : ℝ → M → M) (bad : Set M)
    (hbad : ∀ t x, Φ t x ∈ bad ↔ x ∈ bad)
    (hdense : Dense badᶜ)
    {N T : Type*} [TopologicalSpace N] [TopologicalSpace T] [Nonempty T]
    {W : Set M} (hW : IsOpen W)
    (ψ : N × T ≃ₜ W) (τ : T → ℝ) (σ : N → M)
    (hψ : ∀ y t, (ψ (y,t)).1 = Φ (τ t) (σ y)) :
    Dense {y : N | σ y ∉ bad} := by
  refine dense_iff_inter_open.mpr ?_
  intro V hV hVne
  let O : Set M := Subtype.val '' (ψ '' (V ×ˢ (Set.univ : Set T)))
  have hO : IsOpen O :=
    hW.isOpenMap_subtype_val _ (ψ.isOpenMap _ (hV.prod isOpen_univ))
  have hOne : O.Nonempty := by
    obtain ⟨y,hy⟩ := hVne
    let t : T := Classical.arbitrary T
    exact ⟨(ψ (y,t)).1,ψ (y,t),⟨(y,t),⟨hy,Set.mem_univ _⟩,rfl⟩,rfl⟩
  obtain ⟨x,hxO,hxb⟩ := dense_iff_inter_open.mp hdense O hO hOne
  obtain ⟨z,⟨⟨y,t⟩,hyz,rfl⟩,rfl⟩ := hxO
  refine ⟨y,hyz.1,?_⟩
  intro hy
  exact hxb ((hψ y t).symm ▸ (hbad (τ t) (σ y)).mpr hy)

#print axioms w2_morseGrad2_backward_stable_axis_5d
#print axioms w2_convergent_backward_flow_enters_stable_axis_5d
#print axioms w2_dense_complement_of_countable_four_traces
#print axioms w2_dense_avoid_backward_nonmin_limits
#print axioms w2_backward_limit_time_shift_iff
#print axioms w2_dense_avoid_on_open_flow_section

end Poincare4DModern.Outer
