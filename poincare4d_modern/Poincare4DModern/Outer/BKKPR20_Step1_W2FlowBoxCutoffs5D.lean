import Poincare4DModern.Outer.BKKPR20_Step1_LayerBarrierBuilder5D
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Module.Connected

/-! Invariant horizontal cutoffs obtained from actual normalized flow tubes.
No cutoff function or first-integral property is required as input. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

open private cutoff_zero from Poincare4DModern.Outer.BKKPR20_Step1_LayerBarrierBuilder5D

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

/-- Smooth compactly supported positive normalization on a compact regular set.
The globally smooth denominator is strictly positive even away from the bump. -/
theorem w2_exists_compact_height_normalization
    (Y : SmoothVectorField 5 M) {F : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {L : Set M} (hL : IsCompact L) (hreg : ∀ x ∈ L, 0 < Y.lieDeriv F x) :
    ∃ (X : SmoothVectorField 5 M) (K : Set M) (V : Set M),
      IsCompact K ∧ IsOpen V ∧ L ⊆ V ∧ V ⊆ K ∧
      (∀ x ∉ K, X.toFun x = 0) ∧
      (∀ x ∈ V, ∃ c : ℝ, 0 < c ∧ X.toFun x = c • Y.toFun x) ∧
      (∀ x ∈ V, X.lieDeriv F x = 1) := by
  let U := {x : M | 0 < Y.lieDeriv F x}
  have hU : IsOpen U := isOpen_lt continuous_const (Y.contMDiff_lieDeriv hF).continuous
  obtain ⟨η, V, K, hV, hLV, hVK, hK, hKU, hηsm, hηrange, hηone, hηzero⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hL hU hreg
  let denom : M → ℝ := fun x => η x * Y.lieDeriv F x + (1 - η x)
  have hdenom (x : M) : 0 < denom x := by
    by_cases h0 : η x = 0
    · simp [denom,h0]
    · have hηpos : 0 < η x := lt_of_le_of_ne (hηrange x).1 (Ne.symm h0)
      have hx : x ∈ K := by by_contra hn; exact h0 (hηzero x hn)
      have hprod : 0 < η x * Y.lieDeriv F x := mul_pos hηpos (hKU hx)
      dsimp [denom]
      linarith [(hηrange x).2]
  have hdenomsm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ denom :=
    (hηsm.mul (Y.contMDiff_lieDeriv hF)).add (contMDiff_const.sub hηsm)
  let scale : M → ℝ := fun x => η x / denom x
  have hscalesm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ scale := by
    have hinv : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun x => (denom x)⁻¹) := fun x =>
      ((contDiffAt_inv ℝ (hdenom x).ne').contMDiffAt).comp x (hdenomsm x)
    have hmul : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun x => η x * (denom x)⁻¹) := hηsm.mul hinv
    simpa only [scale, div_eq_mul_inv] using hmul
  let X := Y.smul scale hscalesm
  refine ⟨X, K, V, hK, hV, hLV, hVK, ?_, ?_, ?_⟩
  · intro x hx
    change scale x • Y.toFun x = 0
    simp [scale,hηzero x hx]
  · intro x hx
    refine ⟨scale x, ?_, rfl⟩
    change 0 < η x / denom x
    rw [hηone x hx]
    exact div_pos zero_lt_one (hdenom x)
  · intro x hx
    change X.lieDeriv F x = 1
    rw [SmoothVectorField.lieDeriv_smul]
    have hpos : 0 < Y.lieDeriv F x := hKU (hVK hx)
    simp only [scale,denom,hηone x hx,one_mul,sub_self,add_zero]
    exact div_mul_cancel₀ _ hpos.ne'

/-- Produce the horizontal cutoff used by finite-layer barriers from a
regular normalized flow tube. The tube need only contain the full height
interval of the vertical cutoff over the compact set of projected edit
points. The horizontal cutoff is constructed, rather than assumed. -/
theorem w2_exists_invariant_flowBox_cutoff
    (Y X : SmoothVectorField 5 M) {F : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (Φ : ℝ → M → M)
    (hΦ₀ : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦderiv : ∀ (f : M → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f →
        ∀ t x, HasDerivAt (fun τ => f (Φ τ x)) (X.lieDeriv f (Φ t x)) t)
    {K W : Set M} (hK : IsCompact K) (hW : IsOpen W)
    (hcol : ∀ x ∈ W, ∃ c : ℝ, 0 < c ∧ X.toFun x = c • Y.toFun x)
    (hunit : ∀ x ∈ W, X.lieDeriv F x = 1)
    {v Δ : ℝ} (hΔ : 0 < Δ)
    (htube : ∀ x ∈ K, ∀ t ∈ Set.Icc (-(3 / 2 : ℝ) * Δ) ((3 / 2 : ℝ) * Δ),
      Φ t (Φ (v - F x) x) ∈ W) :
    ∃ χ : M → ℝ,
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) ∧
      (∀ x ∈ W, Y.lieDeriv χ x = 0) ∧
      tsupport (fun x => χ x * layerSqueezeCutoff Δ (F x - v)) ⊆ W := by
  let A := (3 / 2 : ℝ) * Δ
  let pr : M → M := fun x => Φ (v - F x) x
  have hprsm : ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ pr :=
    hΦsm.comp ((contMDiff_const.sub hF).prodMk contMDiff_id)
  let V := {x : M | ∀ t ∈ Set.Icc (-A) A, Φ t x ∈ W}
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    let O : Set (ℝ × M) := (Function.uncurry Φ) ⁻¹' W
    have hO : IsOpen O := hW.preimage hΦsm.continuous
    have hslice : Set.Icc (-A) A ×ˢ {x} ⊆ O := by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      have hxy : y = x := hy
      subst y
      exact hx t ht
    obtain ⟨I, J, hI, hJ, hsubI, hsubJ, hIJ⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hO hslice
    refine Filter.mem_of_superset (hJ.mem_nhds (hsubJ rfl)) ?_
    intro y hy t ht
    have hmem : (t,y) ∈ I ×ˢ J := ⟨hsubI ht,hy⟩
    exact hIJ hmem
  have hprK : pr '' K ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    change ∀ t ∈ Set.Icc (-A) A, Φ t (Φ (v - F x) x) ∈ W
    simpa only [A,neg_mul] using htube x hx
  obtain ⟨η, V₀, L, hV₀, hK₀, _, hL, hLV, hηsm, hηrng, hηone, hηzero⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) (hK.image hprsm.continuous) hV hprK
  let χ : M → ℝ := η ∘ pr
  have hχsm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ χ := hηsm.comp hprsm
  refine ⟨χ,hχsm,fun x => hηrng _, ?_, ?_, ?_⟩
  · intro x hx
    have hx₀ : pr x ∈ V₀ := hK₀ ⟨x,hx,rfl⟩
    filter_upwards [hprsm.continuous.continuousAt.eventually (hV₀.mem_nhds hx₀)] with y hy
    exact hηone _ hy
  · intro x hx
    have hcont : Continuous (fun t : ℝ => Φ t x) :=
      hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
    have hopen : IsOpen ((fun t : ℝ => Φ t x) ⁻¹' W) := hW.preimage hcont
    have hzero : (0 : ℝ) ∈ (fun t : ℝ => Φ t x) ⁻¹' W := by
      change Φ 0 x ∈ W; rw [hΦ₀]; exact hx
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
    have hfder : ∀ t ∈ Metric.ball (0 : ℝ) ε,
        HasDerivAt (fun s => F (Φ s x)) 1 t := fun t ht => by
      rw [← hunit _ (hball ht)]
      exact hΦderiv F hF t x
    have heq : Set.EqOn (fun t => F (Φ t x)) (fun t => F x + t) (Metric.ball (0 : ℝ) ε) := by
      apply Metric.isOpen_ball.eqOn_of_deriv_eq isPreconnected_ball
      · exact fun t ht => (hfder t ht).differentiableAt.differentiableWithinAt
      · exact ((differentiable_const _).add differentiable_id).differentiableOn
      · intro t ht
        rw [(hfder t ht).deriv]
        have h := ((hasDerivAt_id t).const_add (F x)).deriv
        exact h.symm
      · exact Metric.mem_ball_self hε
      · rw [hΦ₀,add_zero]
    have hχev : (fun t : ℝ => χ (Φ t x)) =ᶠ[𝓝 0] fun _ => χ x := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
      change η (Φ (v - F (Φ t x)) (Φ t x)) = η (Φ (v - F x) x)
      have heq' : F (Φ t x) = F x + t := heq ht
      rw [heq',hΦadd]
      congr 2
      ring
    have hd := hΦderiv χ hχsm 0 x
    rw [hΦ₀] at hd
    have hz : X.lieDeriv χ x = 0 := by
      rw [← hd.deriv,hχev.deriv_eq]
      exact deriv_const _ _
    obtain ⟨c,hc,hX⟩ := hcol x hx
    unfold SmoothVectorField.lieDeriv mfderivReal at hz ⊢
    rw [hX,map_smul,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hc.ne'
  · let T := (Function.uncurry Φ) '' (Set.Icc (-A) A ×ˢ L)
    have hT : IsCompact T := (isCompact_Icc.prod hL).image hΦsm.continuous
    have hTW : T ⊆ W := by rintro _ ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩; exact hLV hy t ht
    refine (closure_minimal ?_ hT.isClosed).trans hTW
    intro x hx
    change χ x * layerSqueezeCutoff Δ (F x - v) ≠ 0 at hx
    have hηne : η (pr x) ≠ 0 := fun hz => hx (by change η (pr x) * _ = 0; rw [hz,zero_mul])
    have hprL : pr x ∈ L := by by_contra hn; exact hηne (hηzero _ hn)
    have hFlt : |F x - v| < A := by
      by_contra h
      push Not at h
      exact hx (by rw [cutoff_zero hΔ h, mul_zero])
    have ht : F x - v ∈ Set.Icc (-A) A := ⟨(abs_lt.mp hFlt).1.le,(abs_lt.mp hFlt).2.le⟩
    refine ⟨(F x - v,pr x),⟨ht,hprL⟩,?_⟩
    change Φ (F x - v) (Φ (v - F x) x) = x
    rw [hΦadd,show F x - v + (v - F x) = 0 by ring,hΦ₀]

/-- A family of transit tubes gives the full local flow-box barrier
certificate, including the smooth horizontal invariant cutoffs. -/
theorem w2_flowBoxBarrierData_of_normalized_tubes
    {ι : Type*} {N : ℕ} {K W : ι → Set M}
    {F : M → ℝ} (Y : SmoothVectorField 5 M)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (layer : ι → Fin N) (v : Fin N → ℝ) (Δ : ι → ℝ)
    (hΔ : ∀ i, 0 < Δ i)
    (hK : ∀ i, IsCompact (K i)) (hW : ∀ i, IsOpen (W i))
    (hheight : ∀ i x, x ∈ K i → |F x - v (layer i)| < Δ i)
    (X : ι → SmoothVectorField 5 M) (Φ : ι → ℝ → M → M)
    (hΦ₀ : ∀ i x, Φ i 0 x = x)
    (hΦadd : ∀ i s t x, Φ i s (Φ i t x) = Φ i (s+t) x)
    (hΦsm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ i)))
    (hΦderiv : ∀ i (f : M → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f →
      ∀ t x, HasDerivAt (fun τ => f (Φ i τ x)) ((X i).lieDeriv f (Φ i t x)) t)
    (hcol : ∀ i x, x ∈ W i → ∃ c : ℝ, 0 < c ∧ (X i).toFun x = c • Y.toFun x)
    (hunit : ∀ i x, x ∈ W i → (X i).lieDeriv F x = 1)
    (htube : ∀ i x, x ∈ K i → ∀ t ∈ Set.Icc (-(3 / 2 : ℝ) * Δ i) ((3 / 2 : ℝ) * Δ i),
      Φ i t (Φ i (v (layer i) - F x) x) ∈ W i) :
    Nonempty (FlowBoxBarrierData5D K W F Y layer) := by
  choose χ hχsm hχrng hχone hχinv hχsupp using
    fun i => w2_exists_invariant_flowBox_cutoff Y (X i) hF (Φ i) (hΦ₀ i) (hΦadd i)
      (hΦsm i) (hΦderiv i) (hK i) (hW i) (hcol i) (hunit i) (hΔ i) (htube i)
  exact ⟨⟨v,Δ,hΔ,χ,hχsm,hχrng,hχone,hheight,hχinv,hχsupp⟩⟩

#print axioms w2_exists_compact_height_normalization
#print axioms w2_exists_invariant_flowBox_cutoff
#print axioms w2_flowBoxBarrierData_of_normalized_tubes

end Poincare4DModern.Outer
