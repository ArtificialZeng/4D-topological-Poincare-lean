import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2Reduction5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Auxiliary flow existence and compact limit arguments for extremal cancellation.
Compact cutoff flows, and convergence of trapped positive ascent trajectories,
are analytic consequences; the global geometric choice of the pair regions is separate. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Euc 5

section Flows

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

/-- A prescribed compact set in an open region has a cutoff complete field
agreeing with the original field on an open neighborhood of the compact set. -/
theorem exists_w2_compact_cutoff_flow_5d
    (X : SmoothVectorField 5 M) {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (Y : SmoothVectorField 5 M) (W K_cut : Set M) (Φ : ℝ → M → M),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ K_cut ∧ IsCompact K_cut ∧ K_cut ⊆ U ∧
      (∀ x ∈ W, Y.toFun x = X.toFun x) ∧
      (∀ x ∉ K_cut, Y.toFun x = 0) ∧
      (∃ (η : M → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ η ∧
        (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x, Y.toFun x = η x • X.toFun x)) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ) := by
  obtain ⟨η, W, K_cut, hW, hKW, hWK, hKcut, hKcutU, hη, hηrng, hηone, hηzero⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hK hU hKU
  let Y := X.smul η hη
  have hv : ∀ x ∉ K_cut, Y.toFun x = 0 := by
    intro x hx
    change η x • X.toFun x = 0
    rw [hηzero x hx, zero_smul]
  have hYeq : ∀ x ∈ W, Y.toFun x = X.toFun x := by
    intro x hx
    change η x • X.toFun x = X.toFun x
    rw [hηone x hx, one_smul]
  obtain ⟨Φ, hΦ0, hΦadd, _, hΦsm, hΦcurve, _⟩ :=
    Y.exists_global_smooth_flow_compact_support hKcut hv
  exact ⟨Y, W, K_cut, Φ, hW, hKW, hWK, hKcut, hKcutU, hYeq, hv,
    ⟨η, hη, hηrng, fun _ => rfl⟩, hΦ0, hΦadd, hΦsm, hΦcurve⟩

/-- Actual trajectory segments lying in an open agreement region are independent
of the arbitrary compact cutoff used to complete the field. Time zero and the
terminal time need only lie in the interior of the original curve's domain. -/
theorem w2_flow_agrees_on_segment_5d
    {X Y : SmoothVectorField 5 M} {W : Set M} (hW : IsOpen W)
    (hYX : ∀ x ∈ W, Y.toFun x = X.toFun x)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦcurve : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {γ : ℝ → M} {I : Set ℝ} (hI : IsOpen I)
    (hγ : X.IsIntegralCurve γ I)
    {T : ℝ} (hTI : Set.uIcc 0 T ⊆ I)
    (hγW : ∀ t ∈ Set.uIcc 0 T, γ t ∈ W) :
    ∀ t ∈ Set.uIcc 0 T, Φ t (γ 0) = γ t := by
  let lo : ℝ := min 0 T
  let hi : ℝ := max 0 T
  let A := I ∩ γ ⁻¹' W
  have hA : IsOpen A := hγ.1.isOpen_inter_preimage hI hW
  have hsub : Set.Icc lo hi ⊆ A := fun t ht => ⟨hTI ht, hγW t ht⟩
  obtain ⟨r₁, hr₁, hr₁A⟩ := Metric.isOpen_iff.mp hA lo (hsub ⟨le_rfl, min_le_max⟩)
  obtain ⟨r₂, hr₂, hr₂A⟩ := Metric.isOpen_iff.mp hA hi (hsub ⟨min_le_max, le_rfl⟩)
  have hbig : Set.Ioo (lo - r₁) (hi + r₂) ⊆ A := by
    intro u hu
    rcases lt_or_ge u lo with h | h
    · apply hr₁A
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h.le)]
      linarith [hu.1]
    · rcases le_or_gt u hi with h' | h'
      · exact hsub ⟨h, h'⟩
      · apply hr₂A
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h')]
        linarith [hu.2]
  have hc₁ : Y.IsIntegralCurve γ (Set.Ioo (lo - r₁) (hi + r₂)) := by
    refine ⟨hγ.1.mono fun t ht => (hbig ht).1, fun t ht e he hs => ?_⟩
    have hvec : chartVec e Y.toFun (e (γ t)) = chartVec e X.toFun (e (γ t)) := by
      unfold chartVec
      rw [e.left_inv hs, hYX _ (hbig ht).2]
    rw [hvec]
    exact hγ.2 t (hbig ht).1 e he hs
  have hc₂ : Y.IsIntegralCurve (fun t => Φ t (γ 0)) (Set.Ioo (lo - r₁) (hi + r₂)) :=
    ⟨(hΦcurve _).1.mono (Set.subset_univ _), fun t _ => (hΦcurve _).2 t (Set.mem_univ t)⟩
  have htime : Set.uIcc 0 T ⊆ Set.Ioo (lo - r₁) (hi + r₂) :=
    fun _ hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  intro t ht
  exact Y.integralCurve_unique_of_Ioo (htime Set.left_mem_uIcc) hc₂ hc₁
    (hΦ0 _) t (htime ht)

/-- Along a complete nondecreasing ascent flow with bounded forward height,
every forward accumulation point has zero height derivative. This does not
postulate convergence to a critical point. -/
theorem w2_flow_cluster_lieDeriv_zero_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (x : M) (b : ℝ) (hbd : ∀ t ≥ 0, F (Φ t x) ≤ b)
    (p : M) (hp : MapClusterPt p atTop (fun t => Φ t x)) :
    X.lieDeriv F p = 0 := by
  let f : ℝ → ℝ := fun t => F (Φ t x)
  have hd (z : M) (t : ℝ) :
      HasDerivAt (fun u => F (Φ u z)) (X.lieDeriv F (Φ t z)) t :=
    (hΦcurve z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)
  have hmono : Monotone f :=
    monotone_of_deriv_nonneg (fun t => (hd x t).differentiableAt)
      (fun t => by rw [(hd x t).deriv]; exact hXnn _)
  have hBdd : BddAbove (Set.range f) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : 0 ≤ t
    · exact hbd t ht
    · exact (hmono (le_of_not_ge ht)).trans (hbd 0 le_rfl)
  let L : ℝ := ⨆ i, f i
  have hlim : Tendsto f atTop (𝓝 L) := tendsto_atTop_ciSup hmono hBdd
  have hconst (s : ℝ) : F (Φ s p) = L := by
    have hc := hp.continuousAt_comp (f := fun z => F (Φ s z))
      (hF.continuous.comp (hΦcont s)).continuousAt
    have hcomp_eq : ((fun z => F (Φ s z)) ∘ (fun t => Φ t x)) =
        f ∘ (fun t : ℝ => s + t) := by
      funext t
      change F (Φ s (Φ t x)) = F (Φ (s + t) x)
      rw [hΦadd]
    rw [hcomp_eq] at hc
    have hlim_s : Tendsto (f ∘ (fun t : ℝ => s + t)) atTop (𝓝 L) :=
      hlim.comp (tendsto_atTop_add_const_left atTop s tendsto_id)
    let G := 𝓝 (F (Φ s p)) ⊓ map (f ∘ (fun t : ℝ => s + t)) atTop
    haveI : NeBot G := hc
    have h₁ : Tendsto id G (𝓝 (F (Φ s p))) := by simpa [Tendsto, G] using
      (inf_le_left : G ≤ 𝓝 (F (Φ s p)))
    have h₂ : Tendsto id G (𝓝 L) := by
      change G ≤ 𝓝 L
      exact inf_le_right.trans hlim_s
    exact tendsto_nhds_unique h₁ h₂
  have hc : (fun u => F (Φ u p)) = fun _ => L := funext hconst
  have hp0 := hd p 0
  rw [hΦ0, hc] at hp0
  exact hp0.unique (hasDerivAt_const (0 : ℝ) L)

/-- A compact trap with bounded height must contain a critical accumulation point
when strict ascent holds away from critical points in the trap. -/
theorem w2_exists_critical_cluster_of_compact_trap_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (x : M) (b : ℝ) (hbd : ∀ t ≥ 0, F (Φ t x) ≤ b)
    {K : Set M} (hK : IsCompact K) (htrap : ∀ t ≥ 0, Φ t x ∈ K)
    (hpos : ∀ p ∈ K, ¬ IsCriticalPt 5 F p → 0 < X.lieDeriv F p) :
    ∃ p ∈ K, IsCriticalPt 5 F p ∧ MapClusterPt p atTop (fun t => Φ t x) := by
  have he : ∀ᶠ t : ℝ in atTop, Φ t x ∈ K := (eventually_ge_atTop 0).mono htrap
  obtain ⟨p, hpK, hp⟩ := hK.exists_mapClusterPt_of_frequently he.frequently
  have hzero := w2_flow_cluster_lieDeriv_zero_5d X F hF hXnn Φ hΦ0 hΦadd
    hΦcont hΦcurve x b hbd p hp
  refine ⟨p, hpK, ?_, hp⟩
  by_contra hn
  linarith [hpos p hpK hn]

/-- If only one critical point can occur as a limit inside a compact trap, the
whole orbit converges to it, not merely some subsequence. -/
theorem w2_tendsto_unique_critical_of_compact_trap_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (x : M) (b : ℝ) (hbd : ∀ t ≥ 0, F (Φ t x) ≤ b)
    {K : Set M} (hK : IsCompact K) (htrap : ∀ t ≥ 0, Φ t x ∈ K)
    (hpos : ∀ p ∈ K, ¬ IsCriticalPt 5 F p → 0 < X.lieDeriv F p)
    (q : M) (hq : ∀ p ∈ K, IsCriticalPt 5 F p → p = q) :
    Tendsto (fun t => Φ t x) atTop (𝓝 q) := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt ((eventually_ge_atTop 0).mono htrap) ?_
  intro p hpK hp
  apply hq p hpK
  by_contra hn
  have hzero := w2_flow_cluster_lieDeriv_zero_5d X F hF hXnn Φ hΦ0 hΦadd
    hΦcont hΦcurve x b hbd p hp
  linarith [hpos p hpK hn]

/-- A complete smooth flow of a nonnegative scalar multiple of a vector field
inherits that field's uniform radial spread bound. A trajectory meeting a zero
of the multiplier is globally stationary; all other trajectories are positively
collinear. -/
theorem w2_nonnegative_smul_flow_spread_5d
    {X Y : SmoothVectorField 5 M} (η : M → ℝ) (hηnn : ∀ z, 0 ≤ η z)
    (hYX : ∀ z, Y.toFun z = η z • X.toFun z)
    (r : M → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b) - r (γ a)| ≤ L)
    (Φ : ℝ → M → M) (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦadd : ∀ s t z, Φ s (Φ t z) = Φ (s + t) z)
    (hΦcurve : ∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ)
    (x : M) (a b : ℝ) (hab : a ≤ b) :
    |r (Φ b x) - r (Φ a x)| ≤ L := by
  by_cases h : ∃ u : ℝ, η (Φ u x) = 0
  · obtain ⟨u, hu⟩ := h
    let p := Φ u x
    have hY0 : Y.toFun p = 0 := by rw [hYX, show η p = 0 from hu, zero_smul]
    have hfix (t : ℝ) : Φ t p = p := by
      let l : ℝ := min 0 t - 1
      let q : ℝ := max 0 t + 1
      have h0 : (0 : ℝ) ∈ Set.Ioo l q := ⟨by dsimp [l]; linarith [min_le_left (0 : ℝ) t],
        by dsimp [q]; linarith [le_max_left (0 : ℝ) t]⟩
      have ht : t ∈ Set.Ioo l q := ⟨by dsimp [l]; linarith [min_le_right (0 : ℝ) t],
        by dsimp [q]; linarith [le_max_right (0 : ℝ) t]⟩
      have hc : Y.IsIntegralCurve (fun _ => p) (Set.Ioo l q) :=
        ⟨continuousOn_const, fun v _ e _ he => by
          unfold chartVec
          rw [e.left_inv he, hY0, map_zero]
          exact hasDerivAt_const v (e p)⟩
      have hf : Y.IsIntegralCurve (fun v => Φ v p) (Set.Ioo l q) :=
        ⟨(hΦcurve p).1.mono (Set.subset_univ _), fun v _ => (hΦcurve p).2 v (Set.mem_univ v)⟩
      exact Y.integralCurve_unique_of_Ioo h0 hf hc (hΦ0 p) t ht
    have hconst (v : ℝ) : Φ v x = p := by
      have hf := hfix (v - u)
      change Φ (v - u) (Φ u x) = p at hf
      rw [hΦadd, sub_add_cancel] at hf
      exact hf
    rwa [hconst a, hconst b, sub_self, abs_zero]
  · apply hspread a b hab (fun t => Φ t x)
    refine ⟨(hΦcurve x).1.mono (Set.subset_univ _), fun t _ => ?_⟩
    refine ⟨η (Φ t x), lt_of_le_of_ne (hηnn _) (Ne.symm fun he => h ⟨t, he⟩), fun e he hs => ?_⟩
    have hc : chartVec e Y.toFun (e (Φ t x)) = η (Φ t x) • chartVec e X.toFun (e (Φ t x)) := by
      unfold chartVec
      rw [e.left_inv hs, hYX, map_smul, map_smul]
    rw [← hc]
    exact (hΦcurve x).2 t (Set.mem_univ t) e he hs

/-- Exact Morse trajectories of `morseGrad2` that remain bounded for all
forward time have no initial unstable component. -/
theorem w2_morseGrad2_forward_stable_axis_5d
    {k : ℕ} {R : ℝ} {y : ℝ → Euc5}
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (morseGrad2 k (y t)) t)
    (hbdd : ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ R)
    (i : Fin 5) (hi : k ≤ i.1) : y 0 i = 0 := by
  let yi : ℝ → ℝ := fun t => y t i
  let h : ℝ → ℝ := fun t => Real.exp (-2 * t) * yi t
  have hdi (t : ℝ) (ht : 0 ≤ t) : HasDerivAt yi (2 * yi t) t := by
    have he := (EuclideanSpace.proj (𝕜 := ℝ) i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have hm : morseGrad2 k (y t) i = 2 * yi t := by
      simp [morseGrad2, morseGradVec, yi, not_lt.mpr hi, PiLp.smul_apply, smul_eq_mul]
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

/-- A convergent trajectory entering an exact Morse chart lies on its stable
coordinate axis after finite time. In index one this leaves just the two
one-dimensional incoming branches, which are the geometric exclusions needed
for extremal cancellation. -/
theorem w2_convergent_flow_enters_stable_axis_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {p x : M} (hlim : Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 p))
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hp : φ.symm 0 = p) (k : ℕ)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 k y) :
    ∃ T : ℝ, 0 ≤ T ∧
      (∀ t ≥ T, Φ t x ∈ φ.source ∧ φ (Φ t x) ∈ Metric.ball (0 : Euc5) R ∧
        ∀ i : Fin 5, k ≤ i.1 → φ (Φ t x) i = 0) := by
  let V := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc5) R
  have hV : IsOpen V := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have hz : (0 : Euc5) ∈ φ.target := hcb (Metric.mem_closedBall_self hR.le)
  have hps : p ∈ φ.source := hp ▸ φ.map_target hz
  have hp0 : φ p = 0 := by rw [← hp, φ.right_inv hz]
  have hpV : p ∈ V := ⟨hps, by change φ p ∈ Metric.ball (0 : Euc5) R; rw [hp0]; exact Metric.mem_ball_self hR⟩
  have hfin : ∀ᶠ t : ℝ in atTop, Φ t x ∈ V := hlim (hV.mem_nhds hpV)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hfin
  let T := max 0 T₀
  have hT : 0 ≤ T := le_max_left _ _
  refine ⟨T, hT, fun t ht => ?_⟩
  have hmem : Φ t x ∈ V := hT₀ t ((le_max_right 0 T₀).trans ht)
  refine ⟨hmem.1, hmem.2, ?_⟩
  intro i hi
  let y : ℝ → Euc5 := fun u => φ (Φ (t + u) x)
  have hstay (u : ℝ) (hu : 0 ≤ u) : Φ (t + u) x ∈ V :=
    hT₀ _ ((le_max_right 0 T₀).trans (ht.trans (le_add_of_nonneg_right hu)))
  have hh (u : ℝ) (hu : 0 ≤ u) : HasDerivAt y (morseGrad2 k (y u)) u := by
    have hxu := hstay u hu
    have hder := (hΦcurve x).2 (t + u) (Set.mem_univ _) φ hφma hxu.1
    have hline : HasDerivAt (fun u : ℝ => t + u) 1 u := (hasDerivAt_id u).const_add t
    have hu_ball : y u ∈ Metric.closedBall (0 : Euc5) R :=
      Metric.ball_subset_closedBall hxu.2
    have hdcomp := hder.scomp u hline
    rw [hmodel _ hu_ball, one_smul] at hdcomp
    exact hdcomp
  have hbounded (u : ℝ) (hu : 0 ≤ u) : ‖y u‖ ≤ R := by
    have hu_ball := (hstay u hu).2
    exact (mem_ball_zero_iff.mp hu_ball).le
  have he := w2_morseGrad2_forward_stable_axis_5d hh hbounded i hi
  simpa [y] using he

/-- A forward cluster point of a monotone height trajectory lies at or above
the height at every finite time. -/
theorem w2_cluster_height_upper_5d {F : M → ℝ} (hF : Continuous F)
    {γ : ℝ → M} (hmono : Monotone (F ∘ γ))
    {p : M} (hp : MapClusterPt p atTop γ) :
    ∀ t : ℝ, F (γ t) ≤ F p := by
  intro t
  by_contra hn
  have hlt : F p < F (γ t) := lt_of_not_ge hn
  have hfreq : ∃ᶠ u in atTop, F (γ u) < F (γ t) :=
    hp.frequently (hF.continuousAt.eventually (Iio_mem_nhds hlt))
  obtain ⟨u, hu, hut⟩ := (hfreq.and_eventually (eventually_ge_atTop t)).exists
  exact hu.not_ge (hmono hut)

/-- If an orbit of a nondecreasing height flow accumulates at a strict local
minimum in an isolated Morse chart, the orbit must be the stationary orbit
at that minimum. In particular, an unwanted index-zero limiting critical is
impossible for a nonstationary selected cancellation ray. -/
theorem w2_indexZero_cluster_eq_initial_5d
    {F : M → ℝ} (hF : Continuous F)
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {p x : M} (hmono : Monotone (fun t => F (Φ t x)))
    (hpcl : MapClusterPt p atTop (fun t => Φ t x))
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hp : φ.symm 0 = p)
    (hquad : ∀ y ∈ Metric.closedBall (0 : Euc5) R, F (φ.symm y) = F p + morseQuad 0 5 y)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 0 y) :
    x = p := by
  let V := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc5) R
  have hV : IsOpen V := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have hz : (0 : Euc5) ∈ φ.target := hcb (Metric.mem_closedBall_self hR.le)
  have hps : p ∈ φ.source := hp ▸ φ.map_target hz
  have hp0 : φ p = 0 := by rw [← hp, φ.right_inv hz]
  have hpV : p ∈ V := ⟨hps, by
    change φ p ∈ Metric.ball (0 : Euc5) R
    rw [hp0]; exact Metric.mem_ball_self hR⟩
  have hstrict (z : M) (hz : z ∈ V) (hne : z ≠ p) : F p < F z := by
    have hcbz : φ z ∈ Metric.closedBall (0 : Euc5) R := Metric.ball_subset_closedBall hz.2
    have hq := hquad _ hcbz
    rw [φ.left_inv hz.1] at hq
    have hne0 : φ z ≠ 0 := fun he => hne (φ.injOn hz.1 hps (he.trans hp0.symm))
    have hm : morseQuad 0 5 (φ z) = ‖φ z‖ ^ 2 := by
      unfold morseQuad
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hnorm : 0 < ‖φ z‖ := norm_pos_iff.mpr hne0
    rw [hq, hm]
    nlinarith
  have hmax := w2_cluster_height_upper_5d hF hmono hpcl
  obtain ⟨t, ht⟩ := (hpcl.frequently (hV.mem_nhds hpV)).exists
  have hhit : Φ t x = p := by
    by_contra hn
    exact (hstrict _ ht hn).not_ge (hmax t)
  have hfix (s : ℝ) : Φ s p = p := by
    let l : ℝ := min 0 s - 1
    let u : ℝ := max 0 s + 1
    have hzero : (0 : ℝ) ∈ Set.Ioo l u := ⟨by dsimp [l]; linarith [min_le_left (0 : ℝ) s],
      by dsimp [u]; linarith [le_max_left (0 : ℝ) s]⟩
    have hs : s ∈ Set.Ioo l u := ⟨by dsimp [l]; linarith [min_le_right (0 : ℝ) s],
      by dsimp [u]; linarith [le_max_right (0 : ℝ) s]⟩
    have hφzero : chartVec φ X.toFun (φ p) = 0 := by
      rw [hp0, hmodel _ (Metric.mem_closedBall_self hR.le)]
      unfold morseGrad2 morseGradVec
      ext i
      simp
    have hc : X.IsIntegralCurve (fun _ => p) (Set.Ioo l u) := by
      refine ⟨continuousOn_const, fun v _ e he hes => ?_⟩
      exact X.hasDerivAt_chart_of_chart hφma he continuousAt_const hps hes (by rw [hφzero]; exact hasDerivAt_const v (φ p))
    have hflow : X.IsIntegralCurve (fun v => Φ v p) (Set.Ioo l u) :=
      ⟨(hΦcurve p).1.mono (Set.subset_univ _), fun v _ => (hΦcurve p).2 v (Set.mem_univ v)⟩
    exact X.integralCurve_unique_of_Ioo hzero hflow hc (hΦ0 p) s hs
  calc x = Φ 0 x := (hΦ0 x).symm
    _ = Φ (-t) (Φ t x) := by rw [hΦadd, neg_add_cancel]
    _ = Φ (-t) p := by rw [hhit]
    _ = p := hfix _

end Flows

section CappedFlows
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Flow on any compact interior height band, including its critical points.
For each starting point in a prescribed radial sublevel of the band, there is a
finite transit to the upper level inside the agreement region, or there is a
critical forward accumulation point in the same compact enlarged band.

The second alternative is the precise geometric obstruction that the pair
selection must exclude for a non-connecting extremal ray. -/
theorem exists_w2_forward_band_flow_or_critical_5d
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (R a b : ℝ) (ha : -(1 / 2 : ℝ) < a) (hb : b < 11 / 2) :
    ∃ (Y : SmoothVectorField 5 (CappedInterior U)) (W K_cut : Set (CappedInterior U))
      (Φ : ℝ → CappedInterior U → CappedInterior U),
      IsOpen W ∧ IsCompact K_cut ∧
      (∀ x ∈ W, Y.toFun x = S.X_self.toFun x) ∧
      (∀ x ∉ K_cut, Y.toFun x = 0) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ) ∧
      (∀ x, S.r_sm x.1 ≤ R → a ≤ S.F_self x.1 → S.F_self x.1 < b →
        (∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t x ∈ W) ∧ S.F_self (Φ T x).1 = b) ∨
        ∃ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧
          S.r_sm p.1 ≤ R + S.R_spread ∧ a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b ∧
          MapClusterPt p atTop (fun t => Φ t x)) := by
  let M := CappedInterior U
  let F : M → ℝ := S.F_self ∘ Subtype.val
  let r : M → ℝ := S.r_sm ∘ Subtype.val
  let K : Set M := {x | r x ≤ R + S.R_spread ∧ a ≤ F x ∧ F x ≤ b}
  have hK : IsCompact K := S.compact_int_band_sublevel (R + S.R_spread) a b ha hb
  obtain ⟨Y, W, K_cut, Φ, hW, hKW, hWK, hKcut, _, hYX, hYvan,
    ⟨η, _, hηrng, hYη⟩, hΦ0, hΦadd, hΦsm, hΦcurve⟩ :=
    exists_w2_compact_cutoff_flow_5d S.X_self (U := Set.univ) hK isOpen_univ (Set.subset_univ _)
  have hΦcont (s : ℝ) : Continuous (Φ s) :=
    hΦsm.continuous.comp (continuous_const.prodMk continuous_id)
  have htimecont (x : M) : Continuous (fun t => Φ t x) :=
    hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
  have hnn (x : M) : 0 ≤ Y.lieDeriv F x := by
    unfold SmoothVectorField.lieDeriv
    rw [hYη, map_smul, smul_eq_mul]
    exact mul_nonneg (hηrng x).1 (S.X_self_nn x)
  have hpos (x : M) (hx : x ∈ K) (hc : ¬ IsCriticalPt 5 F x) : 0 < Y.lieDeriv F x := by
    unfold SmoothVectorField.lieDeriv
    rw [hYX _ (hKW hx)]
    exact (S.X_self_pos x).mpr hc
  have hrspread (x : M) (t : ℝ) (ht : 0 ≤ t) :
      r (Φ t x) ≤ r x + S.R_spread := by
    have hs := w2_nonnegative_smul_flow_spread_5d η (fun z => (hηrng z).1) hYη
      r S.R_spread S.R_spread_pos.le S.X_self_spread Φ hΦ0 hΦadd hΦcurve x 0 t ht
    rw [hΦ0] at hs
    linarith [le_abs_self (r (Φ t x) - r x)]
  have hmono (x : M) : Monotone (fun t => F (Φ t x)) := by
    have hd (t : ℝ) : HasDerivAt (fun u => F (Φ u x)) (Y.lieDeriv F (Φ t x)) t :=
      (hΦcurve x).hasDerivAt_comp isOpen_univ S.F_self_smooth_int (Set.mem_univ t)
    exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv]; exact hnn _)
  refine ⟨Y, W, K_cut, Φ, hW, hKcut, hYX, hYvan, hΦ0, hΦadd, hΦsm, hΦcurve, ?_⟩
  intro x hxrad hxlow hxhigh
  change r x ≤ R at hxrad
  change a ≤ F x at hxlow
  change F x < b at hxhigh
  have htrap (t : ℝ) (ht : 0 ≤ t) (hF : F (Φ t x) ≤ b) : Φ t x ∈ K := by
    refine ⟨(hrspread x t ht).trans (add_le_add_left hxrad _), ?_, hF⟩
    have hm := hmono x ht
    change F (Φ 0 x) ≤ F (Φ t x) at hm
    rw [hΦ0] at hm
    exact hxlow.trans hm
  by_cases hit : ∃ T ≥ 0, b ≤ F (Φ T x)
  · obtain ⟨T, hT, hbT⟩ := hit
    have hFx0 : F (Φ 0 x) ≤ b := by rw [hΦ0]; exact hxhigh.le
    obtain ⟨t, ht, htb⟩ := intermediate_value_Icc hT
      (S.F_self_smooth_int.continuous.comp (htimecont x)).continuousOn ⟨hFx0, hbT⟩
    change F (Φ t x) = b at htb
    have htp : 0 < t := by
      refine lt_of_le_of_ne ht.1 fun he => ?_
      rw [← he, hΦ0] at htb
      exact hxhigh.ne htb
    left
    refine ⟨t, htp, fun u hu => hKW (htrap u hu.1 ?_), htb⟩
    exact (hmono x hu.2).trans htb.le
  · have he : ∀ t ≥ 0, F (Φ t x) ≤ b :=
      fun t ht => (lt_of_not_ge fun hh => hit ⟨t, ht, hh⟩).le
    obtain ⟨p, hpK, hpc, hpcl⟩ :=
      w2_exists_critical_cluster_of_compact_trap_5d Y F S.F_self_smooth_int hnn Φ hΦ0
        hΦadd hΦcont hΦcurve x b he hK (fun t ht => htrap t ht (he t ht)) hpos
    exact Or.inr ⟨p, hpc, hpK.1, hpK.2.1, hpK.2.2, hpcl⟩

end CappedFlows

#print axioms exists_w2_compact_cutoff_flow_5d
#print axioms w2_flow_agrees_on_segment_5d
#print axioms w2_nonnegative_smul_flow_spread_5d
#print axioms w2_morseGrad2_forward_stable_axis_5d
#print axioms w2_convergent_flow_enters_stable_axis_5d
#print axioms w2_cluster_height_upper_5d
#print axioms w2_indexZero_cluster_eq_initial_5d
#print axioms exists_w2_forward_band_flow_or_critical_5d
#print axioms w2_flow_cluster_lieDeriv_zero_5d
#print axioms w2_exists_critical_cluster_of_compact_trap_5d
#print axioms w2_tendsto_unique_critical_of_compact_trap_5d

end Poincare4DModern.Outer
