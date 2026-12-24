import Submission.P4D.Port436
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ShrinkingLemma
import Submission.P4D.Poincare4DModern.DiffTop.SmoothFlow

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global Smooth Manifold Differential Topology, Morse Approximation, and Gradient-Like Flows

This file develops the global smooth-manifold differential topology and Morse approximation
foundation needed for 4D/5D smooth topology:

1. **Part 1 — Smooth Proper Exhaustions & Smooth Control Map Approximations**
   (for general `ModelWithCorners ℝ E H` with `[FiniteDimensional ℝ E]`, covering both
   boundaryless 4-manifolds and 5-manifolds with boundary):
   `exists_smooth_proper_approx_rel`, `exists_smooth_proper_control`,
   `exists_smooth_proper_exhaustion`, `exists_smooth_cobordism_function`.
2. **Part 2 — Intrinsic Morse Functions on Smooth Manifolds**:
   `IsCriticalPt`, `localRep`, `IsNondegenerateCrit`, chart invariance
   `isNondegenerateCrit_iff_chart`, `IsManifoldMorseOn`, `IsMorse`, discreteness & compact
   finiteness `criticalPoints_discrete_of_isMorse`, `criticalPoints_inter_compact_finite`,
   `C²`-open stability `isMorseOn_open_stability`, and interior-point compatibility on manifolds
   with boundary.
3. **Part 3 — Global Morse Approximation & Distinct Critical Values**:
   `exists_morse_approx_manifold`, `exists_morse_distinct_critical_values`.
4. **Part 4 — Smooth Euclidean Gradient-Like Vector Field & Flow**:
   `eucGrad`, `fderiv_eucGrad_eq_norm_sq`, `fderiv_eucGrad_pos_iff`, `negNormGradField`,
   `exists_negNormGrad_compactVectorField`.
-/

set_option autoImplicit false

open Set Filter Function Metric
open scoped Topology ContDiff Manifold BigOperators NNReal

namespace Poincare4DModern.DiffTop

/-! ## Part 1: Smooth Proper Exhaustions & Smooth Control Map Approximations -/

section SmoothApproximationAndExhaustion

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Any function at uniformly bounded distance from a proper function `f : X → ℝ` is proper. -/
lemma tendsto_cocompact_of_abs_sub_le {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {B : ℝ}
    (hf : Tendsto f (cocompact X) atTop) (hfg : ∀ x, |g x - f x| ≤ B) :
    Tendsto g (cocompact X) atTop := by
  rw [Filter.tendsto_atTop] at hf ⊢
  intro b
  filter_upwards [hf (b + B)] with x hx
  have hsub : f x - g x ≤ B := by
    have h1 := (abs_le.mp (hfg x)).1
    linarith
  linarith

/-- **Relative smooth approximation (preserving properness)**:
Given a continuous function `f : M → ℝ` on a Hausdorff σ-compact smooth manifold `M` (possibly
with boundary/corners), a continuous positive precision `ε : M → ℝ`, and a closed set `C ⊆ U`
with `U` open on which `f` is already `C^∞`, there exists a `C^∞` function `g : M → ℝ` satisfying
`|g x - f x| < ε x` everywhere, `g = f` on `C`, and properness whenever `f` is proper. -/
theorem exists_smooth_proper_approx_rel
    [T2Space M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : Continuous f)
    {ε : M → ℝ} (hε_cont : Continuous ε) (hε_pos : ∀ x, 0 < ε x)
    {C U : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hfU : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ x, |g x - f x| < ε x) ∧ EqOn g f C ∧
      (Tendsto f (cocompact M) atTop → Tendsto g (cocompact M) atTop) := by
  let ε' : M → ℝ := fun x => min (ε x) 1
  have hε'_cont : Continuous ε' := hε_cont.min continuous_const
  have hε'_pos : ∀ x, 0 < ε' x := fun x => lt_min (hε_pos x) zero_lt_one
  have hU_nhds : U ∈ 𝓝ˢ C := hU.mem_nhdsSet.mpr hCU
  obtain ⟨g, happrox, heq, _⟩ :=
    hf.exists_contMDiff_approx_and_eqOn I (⊤ : ℕ∞) hε'_cont hε'_pos hC hU_nhds hfU
  refine ⟨g, g.contMDiff, fun x => ?_, heq, fun hprop => ?_⟩
  · have hdist : |g x - f x| < ε' x := by simpa [Real.dist_eq] using happrox x
    exact lt_of_lt_of_le hdist (min_le_left _ _)
  · refine tendsto_cocompact_of_abs_sub_le hprop (B := 1) fun x => ?_
    have hdist : |g x - f x| < ε' x := by simpa [Real.dist_eq] using happrox x
    exact le_of_lt (lt_of_lt_of_le hdist (min_le_right _ _))

/-- **Smooth proper control map approximation**:
Every continuous proper function `r : M → ℝ` can be uniformly approximated within any `ε > 0`
by a `C^∞` proper function `r_sm : M → ℝ`. -/
theorem exists_smooth_proper_control
    [T2Space M] [SigmaCompactSpace M]
    {r : M → ℝ} (hr_cont : Continuous r)
    (hr_prop : Tendsto r (cocompact M) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r_sm : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ r_sm ∧
      (∀ x, |r_sm x - r x| < ε) ∧
      Tendsto r_sm (cocompact M) atTop := by
  obtain ⟨g, hg_sm, hg_approx, _, hg_prop⟩ :=
    exists_smooth_proper_approx_rel I hr_cont (ε := fun _ => ε) continuous_const
      (fun _ => hε) isClosed_empty isOpen_empty Subset.rfl contMDiffOn_empty
  exact ⟨g, hg_sm, hg_approx, hg_prop hr_prop⟩

/-- **Smooth proper exhaustion on a σ-compact Hausdorff smooth manifold** (with or without boundary):
there exists a nonnegative `C^∞` function `ρ : M → ℝ` tending to `+∞` along `cocompact M`. -/
theorem exists_smooth_proper_exhaustion
    [T2Space M] [SigmaCompactSpace M] :
    ∃ ρ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x, 0 ≤ ρ x) ∧
      Tendsto ρ (cocompact M) atTop := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K : CompactExhaustion M := CompactExhaustion.choice M
  have hstep : ∀ k : ℕ, ∃ φ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      EqOn φ 0 (K k) ∧ EqOn φ 1 (interior (K (k + 1)))ᶜ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := by
    intro k
    have hdisj : Disjoint (K k) (interior (K (k + 1)))ᶜ := by
      rw [Set.disjoint_compl_right_iff_subset]
      exact K.subset_interior_succ k
    exact exists_contMDiffMap_zero_one_of_isClosed I (K.isCompact k).isClosed
      isOpen_interior.isClosed_compl hdisj
  choose φ hφ0 hφ1 hφIcc using hstep
  have hlocfin : LocallyFinite (fun k : ℕ => Function.support (φ k)) := by
    intro x
    obtain ⟨N, hN⟩ := K.exists_mem x
    refine ⟨interior (K (N + 1)), isOpen_interior.mem_nhds (K.subset_interior_succ N hN), ?_⟩
    refine (Set.finite_Iio (N + 1)).subset ?_
    intro k hk
    by_contra hlt
    have hle : N + 1 ≤ k := not_lt.mp hlt
    rcases hk with ⟨y, hy_supp, hy_int⟩
    have hyK : y ∈ K k := K.subset hle (interior_subset hy_int)
    exact hy_supp (hφ0 k hyK)
  let ρ : M → ℝ := fun x => ∑ᶠ k : ℕ, φ k x
  have hρ_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ :=
    contMDiff_finsum (fun k => (φ k).contMDiff) hlocfin
  have hρ_nonneg : ∀ x, 0 ≤ ρ x := fun x =>
    finsum_nonneg fun k => (hφIcc k x).1
  have hρ_prop : Tendsto ρ (cocompact M) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let N : ℕ := ⌈max B 0⌉₊ + 1
    have hmem : (K (N + 1))ᶜ ∈ cocompact M := (K.isCompact (N + 1)).compl_mem_cocompact
    filter_upwards [hmem] with x hx
    have hfin : (Function.support fun k : ℕ => φ k x).Finite := by
      have hpf := hlocfin.point_finite x
      simpa [Function.support] using hpf
    have hsum_le : ∑ k ∈ Finset.range N, φ k x ≤ ρ x := by
      change ∑ k ∈ Finset.range N, φ k x ≤ ∑ᶠ k : ℕ, φ k x
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N ∪ hfin.toFinset)
        (fun k hk => Finset.mem_union_right _ (hfin.mem_toFinset.mpr hk))]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun k _ _ => (hφIcc k x).1)
    have hone : ∀ k ∈ Finset.range N, φ k x = 1 := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      apply hφ1 k
      intro hx_int
      exact hx (K.subset (by omega) (interior_subset hx_int))
    have hsum_eq : ∑ k ∈ Finset.range N, φ k x = (N : ℝ) := by
      rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hBN : B ≤ (N : ℝ) := by
      have h1 : max B 0 ≤ (⌈max B 0⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : B ≤ max B 0 := le_max_left B 0
      simp only [N]
      push_cast
      linarith
    linarith
  exact ⟨ρ, hρ_sm, hρ_nonneg, hρ_prop⟩

/-- Convenience specialization of `exists_smooth_proper_exhaustion` assuming
`[SecondCountableTopology M]` instead of `[SigmaCompactSpace M]`. -/
theorem exists_smooth_proper_exhaustion_of_secondCountable
    [T2Space M] [SecondCountableTopology M] :
    ∃ ρ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x, 0 ≤ ρ x) ∧
      Tendsto ρ (cocompact M) atTop := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  exact exists_smooth_proper_exhaustion I

/-- **Smooth cobordism / Urysohn function**:
Given disjoint closed subsets `M₀, M₁ ⊆ M` of a Hausdorff σ-compact smooth manifold `M`,
there exists a `C^∞` function `f : M → ℝ` taking values in `[0, 1]` that equals `0` on a
neighborhood of `M₀` and `1` on a neighborhood of `M₁`. -/
theorem exists_smooth_cobordism_function
    [T2Space M] [SigmaCompactSpace M]
    {M₀ M₁ : Set M} (hM₀ : IsClosed M₀) (hM₁ : IsClosed M₁) (hdisj : Disjoint M₀ M₁) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ M₀, f x = 0) ∧
      (∀ᶠ x in 𝓝ˢ M₁, f x = 1) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨f, hf0, hf1, hfIcc⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := (⊤ : ℕ∞)) hM₀ hM₁ hdisj
  exact ⟨f, f.contMDiff, hfIcc, hf0, hf1⟩

end SmoothApproximationAndExhaustion

/-! ## Part 2: Intrinsic Morse Functions on Smooth Manifolds -/

section EuclideanMorseHelpers

/-- Standard Euclidean gradient `grad f x ∈ Euc n` defined via Riesz representation of `df(x)`. -/
noncomputable def eucGrad {n : ℕ} (f : Euc n → ℝ) (x : Euc n) : Euc n :=
  (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ f x)

lemma inner_eucGrad {n : ℕ} (f : Euc n → ℝ) (x v : Euc n) :
    inner ℝ (eucGrad f x) v = fderiv ℝ f x v := by
  simp [eucGrad, InnerProductSpace.toDual_symm_apply]

lemma fderiv_eucGrad_eq_norm_sq {n : ℕ} (f : Euc n → ℝ) (x : Euc n) :
    fderiv ℝ f x (eucGrad f x) = ‖eucGrad f x‖ ^ 2 := by
  rw [← inner_eucGrad, real_inner_self_eq_norm_sq]

lemma fderiv_eucGrad_nonneg {n : ℕ} (f : Euc n → ℝ) (x : Euc n) :
    0 ≤ fderiv ℝ f x (eucGrad f x) := by
  rw [fderiv_eucGrad_eq_norm_sq]
  exact sq_nonneg _

lemma eucGrad_eq_zero_iff {n : ℕ} (f : Euc n → ℝ) (x : Euc n) :
    eucGrad f x = 0 ↔ fderiv ℝ f x = 0 := by
  simp [eucGrad]

lemma fderiv_eucGrad_pos_iff {n : ℕ} (f : Euc n → ℝ) (x : Euc n) :
    0 < fderiv ℝ f x (eucGrad f x) ↔ fderiv ℝ f x ≠ 0 := by
  rw [fderiv_eucGrad_eq_norm_sq, sq_pos_iff, norm_ne_zero_iff]
  exact not_congr (eucGrad_eq_zero_iff f x)

lemma contDiffOn_eucGrad {n : ℕ} {f : Euc n → ℝ} {U : Set (Euc n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (eucGrad f) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (m := 1) (by norm_num)
  exact (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn h1

/-- Second Fréchet derivative of `eucGrad f` as a continuous linear endomorphism of `Euc n`
equals Riesz dual composed with the second Fréchet derivative `fderiv ℝ (fderiv ℝ f)`. -/
lemma fderiv_eucGrad_eq {n : ℕ} {f : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    fderiv ℝ (eucGrad f) x =
      (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ f) x) := by
  have h1 : HasFDerivAt (eucGrad f)
      ((InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ f) x)) x :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearMap.hasFDerivAt.comp x
      hf.hasFDerivAt
  exact h1.fderiv

lemma bijective_hessian_iff_bijective_fderiv_eucGrad {n : ℕ} {f : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Function.Bijective (fderiv ℝ (fderiv ℝ f) x) ↔
      Function.Bijective (fderiv ℝ (eucGrad f) x) := by
  rw [fderiv_eucGrad_eq hf]
  let D := (InnerProductSpace.toDual ℝ (Euc n)).symm
  constructor
  · intro h
    exact D.bijective.comp h
  · intro h
    have hcomp : fderiv ℝ (fderiv ℝ f) x =
        (InnerProductSpace.toDual ℝ (Euc n)).toContinuousLinearMap.comp
          (D.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x)) := by
      ext u
      simp [D]
    rw [hcomp]
    exact (InnerProductSpace.toDual ℝ (Euc n)).bijective.comp h

lemma bijective_hessian_iff_det_grad_ne_zero {n : ℕ} {f : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Function.Bijective (fderiv ℝ (fderiv ℝ f) x) ↔
      LinearMap.det (fderiv ℝ (eucGrad f) x).toLinearMap ≠ 0 := by
  rw [bijective_hessian_iff_bijective_fderiv_eucGrad hf, det_ne_zero_iff_bijective]

/-- **Chain rule for the second Fréchet derivative at a critical point**:
if `g` is `C²` at `φ y₀`, `φ` is `C²` at `y₀`, and `fderiv ℝ g (φ y₀) = 0`, then
`D²(g ∘ φ)(y₀)(u)(v) = D²g(φ y₀)(Dφ(y₀) u)(Dφ(y₀) v)`. -/
lemma fderiv_fderiv_comp_of_crit {n : ℕ} {g : Euc n → ℝ} {φ : Euc n → Euc n} {y₀ : Euc n}
    (hg : ContDiffAt ℝ 2 g (φ y₀)) (hφ : ContDiffAt ℝ 2 φ y₀)
    (hcrit : fderiv ℝ g (φ y₀) = 0) :
    fderiv ℝ (fderiv ℝ (g ∘ φ)) y₀ =
      ((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) ℝ).flip (fderiv ℝ φ y₀)).comp
        ((fderiv ℝ (fderiv ℝ g) (φ y₀)).comp (fderiv ℝ φ y₀)) := by
  have hg_ev : ∀ᶠ z in 𝓝 (φ y₀), DifferentiableAt ℝ g z :=
    (hg.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hφ_ev : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hcomp_ev : fderiv ℝ (g ∘ φ) =ᶠ[𝓝 y₀] fun y => (fderiv ℝ g (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [hφ.continuousAt.eventually hg_ev, hφ_ev] with y hgy hφy
    exact (hgy.hasFDerivAt.comp y hφy.hasFDerivAt).fderiv
  have hdg_diff : DifferentiableAt ℝ (fderiv ℝ g) (φ y₀) :=
    (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hdφ_diff : DifferentiableAt ℝ (fderiv ℝ φ) y₀ :=
    (hφ.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hα : HasFDerivAt (fun y => fderiv ℝ g (φ y))
      ((fderiv ℝ (fderiv ℝ g) (φ y₀)).comp (fderiv ℝ φ y₀)) y₀ :=
    hdg_diff.hasFDerivAt.comp y₀ (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have hβ : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y₀) y₀ := hdφ_diff.hasFDerivAt
  have hclm := hα.clm_comp hβ
  have hzero : (ContinuousLinearMap.compL ℝ (Euc n) (Euc n) ℝ) (fderiv ℝ g (φ y₀)) = 0 := by
    rw [hcrit, map_zero]
  rw [hzero, ContinuousLinearMap.zero_comp, zero_add] at hclm
  rw [hcomp_ev.fderiv_eq, hclm.fderiv]

/-- Bijectivity of the second Fréchet derivative at a critical point is invariant under local
`C²` diffeomorphisms. -/
lemma bijective_hessian_comp_iff {n : ℕ} {g : Euc n → ℝ} {φ : Euc n → Euc n} {y₀ : Euc n}
    (hg : ContDiffAt ℝ 2 g (φ y₀)) (hφ : ContDiffAt ℝ 2 φ y₀)
    (hA : Function.Bijective (fderiv ℝ φ y₀))
    (hcrit : fderiv ℝ g (φ y₀) = 0) :
    Function.Bijective (fderiv ℝ (fderiv ℝ (g ∘ φ)) y₀) ↔
      Function.Bijective (fderiv ℝ (fderiv ℝ g) (φ y₀)) := by
  rw [fderiv_fderiv_comp_of_crit hg hφ hcrit]
  let A : Euc n ≃L[ℝ] Euc n :=
    (LinearEquiv.ofBijective (fderiv ℝ φ y₀).toLinearMap hA).toContinuousLinearEquiv
  have hA_coe : ∀ v, A v = fderiv ℝ φ y₀ v := fun _ => rfl
  let preA : (Euc n →L[ℝ] ℝ) → (Euc n →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Euc n) (Euc n) ℝ).flip (fderiv ℝ φ y₀)
  have hpreA_apply : ∀ (L : Euc n →L[ℝ] ℝ) (v : Euc n), preA L v = L (fderiv ℝ φ y₀ v) :=
    fun _ _ => rfl
  have hpreA_bij : Function.Bijective preA := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun L => L.comp (A.symm : Euc n →L[ℝ] Euc n), fun L => ?_, fun L => ?_⟩
    · apply ContinuousLinearMap.ext
      intro v
      change preA L (A.symm v) = L v
      rw [hpreA_apply, ← hA_coe, A.apply_symm_apply]
    · apply ContinuousLinearMap.ext
      intro v
      rw [hpreA_apply]
      change L (A.symm (fderiv ℝ φ y₀ v)) = L v
      rw [← hA_coe, A.symm_apply_apply]
  have hcoe : ⇑(((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) ℝ).flip (fderiv ℝ φ y₀)).comp
      ((fderiv ℝ (fderiv ℝ g) (φ y₀)).comp (fderiv ℝ φ y₀))) =
      preA ∘ (fderiv ℝ (fderiv ℝ g) (φ y₀)) ∘ (fderiv ℝ φ y₀) := rfl
  rw [hcoe]
  constructor
  · intro hcomp
    refine ⟨fun u v huv => ?_, fun L => ?_⟩
    · obtain ⟨u', rfl⟩ := hA.2 u
      obtain ⟨v', rfl⟩ := hA.2 v
      have h1 : (preA ∘ fderiv ℝ (fderiv ℝ g) (φ y₀) ∘ fderiv ℝ φ y₀) u' =
          (preA ∘ fderiv ℝ (fderiv ℝ g) (φ y₀) ∘ fderiv ℝ φ y₀) v' :=
        congrArg preA huv
      exact congrArg (fderiv ℝ φ y₀) (hcomp.1 h1)
    · obtain ⟨u', hu'⟩ := hcomp.2 (preA L)
      exact ⟨fderiv ℝ φ y₀ u', hpreA_bij.1 hu'⟩
  · intro hH
    exact hpreA_bij.comp (hH.comp hA)

/-- **Euclidean `C²`-open stability of Morse functions on compact sets**:
If `h : Euc n → ℝ` is `C²` on an open set `U` and every critical point of `h` in a compact set
`K ⊆ U` is nondegenerate, then there exists `η > 0` such that any function `h' : Euc n → ℝ`
whose first and second derivatives on `K` are within `η` of those of `h` also has only
nondegenerate critical points in `K`. -/
lemma isMorseOn_compact_stability_euc {n : ℕ} {U K : Set (Euc n)} {h : Euc n → ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hmorse : ∀ y ∈ K, fderiv ℝ h y = 0 → Function.Bijective (fderiv ℝ (fderiv ℝ h) y)) :
    ∃ η : ℝ, 0 < η ∧ ∀ h' : Euc n → ℝ,
      (∀ y ∈ K, ‖fderiv ℝ h' y - fderiv ℝ h y‖ < η ∧
        ‖fderiv ℝ (fderiv ℝ h') y - fderiv ℝ (fderiv ℝ h) y‖ < η) →
      ∀ y ∈ K, fderiv ℝ h' y = 0 → Function.Bijective (fderiv ℝ (fderiv ℝ h') y) := by
  let D : (Euc n →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Euc n := (InnerProductSpace.toDual ℝ (Euc n)).symm
  let B : (Euc n →L[ℝ] (Euc n →L[ℝ] ℝ)) → (Euc n →L[ℝ] Euc n) :=
    fun H => D.toContinuousLinearMap.comp H
  have hB_norm : ∀ H₁ H₂ : Euc n →L[ℝ] (Euc n →L[ℝ] ℝ), ‖B H₁ - B H₂‖ ≤ ‖H₁ - H₂‖ := by
    intro H₁ H₂
    have hsub : B H₁ - B H₂ = D.toContinuousLinearMap.comp (H₁ - H₂) := by
      ext v; simp [B]
    rw [hsub]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (H₁ - H₂)) fun v => ?_
    change ‖D ((H₁ - H₂) v)‖ ≤ ‖H₁ - H₂‖ * ‖v‖
    rw [D.norm_map]
    exact (H₁ - H₂).le_opNorm v
  have hB_bij : ∀ H : Euc n →L[ℝ] (Euc n →L[ℝ] ℝ),
      Function.Bijective H ↔ IsUnit (B H) := by
    intro H
    constructor
    · intro hH
      have hBH_bij : Function.Bijective (B H) := D.bijective.comp hH
      let e : Euc n ≃L[ℝ] Euc n :=
        (LinearEquiv.ofBijective (B H).toLinearMap hBH_bij).toContinuousLinearEquiv
      refine ⟨⟨B H, (e.symm : Euc n →L[ℝ] Euc n), ?_, ?_⟩, rfl⟩
      · exact ContinuousLinearMap.ext fun v => e.apply_symm_apply v
      · exact ContinuousLinearMap.ext fun v => e.symm_apply_apply v
    · rintro ⟨u, hu⟩
      have hBH_bij : Function.Bijective (B H) := by
        rw [← hu]
        refine Function.bijective_iff_has_inverse.mpr ⟨(↑(u⁻¹) : Euc n →L[ℝ] Euc n), ?_, ?_⟩
        · intro v
          have hmul : ((↑(u⁻¹) : Euc n →L[ℝ] Euc n) * (↑u : Euc n →L[ℝ] Euc n)) = 1 := by
            exact_mod_cast u.inv_mul
          change ((↑(u⁻¹) : Euc n →L[ℝ] Euc n) * (↑u : Euc n →L[ℝ] Euc n)) v = v
          simp [hmul]
        · intro v
          have hmul : ((↑u : Euc n →L[ℝ] Euc n) * (↑(u⁻¹) : Euc n →L[ℝ] Euc n)) = 1 := by
            exact_mod_cast u.mul_inv
          change ((↑u : Euc n →L[ℝ] Euc n) * (↑(u⁻¹) : Euc n →L[ℝ] Euc n)) v = v
          simp [hmul]
      have hcomp : H = (InnerProductSpace.toDual ℝ (Euc n)).toContinuousLinearMap.comp (B H) := by
        ext v; simp [B, D]
      rw [hcomp]
      exact (InnerProductSpace.toDual ℝ (Euc n)).bijective.comp hBH_bij
  have hdh_cd : ContDiffOn ℝ 1 (fderiv ℝ h) U :=
    hh.fderiv_of_isOpen hU (m := 1) (by norm_num)
  have hdh_cont : ContinuousOn (fderiv ℝ h) U := hdh_cd.continuousOn
  have hd2h_cont : ContinuousOn (fderiv ℝ (fderiv ℝ h)) U :=
    (hdh_cd.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn
  have hloc : ∀ y ∈ K, ∃ W : Set (Euc n), IsOpen W ∧ y ∈ W ∧ ∃ r : ℝ, 0 < r ∧
      ∀ h' : Euc n → ℝ, ∀ z ∈ W,
        ‖fderiv ℝ h' z - fderiv ℝ h z‖ < r →
        ‖fderiv ℝ (fderiv ℝ h') z - fderiv ℝ (fderiv ℝ h) z‖ < r →
        fderiv ℝ h' z = 0 → Function.Bijective (fderiv ℝ (fderiv ℝ h') z) := by
    intro y hyK
    have hyU : y ∈ U := hKU hyK
    by_cases hcrit : fderiv ℝ h y = 0
    · have hunit : IsUnit (B (fderiv ℝ (fderiv ℝ h) y)) := (hB_bij _).mp (hmorse y hyK hcrit)
      obtain ⟨r, hr_pos, hr_unit⟩ := Metric.isOpen_iff.mp Units.isOpen _ hunit
      have hB_contAt : ContinuousAt (fun z => B (fderiv ℝ (fderiv ℝ h) z)) y :=
        (ContinuousLinearMap.compL ℝ (Euc n) (Euc n →L[ℝ] ℝ) (Euc n)
          D.toContinuousLinearMap).continuous.continuousAt.comp
            (hd2h_cont.continuousAt (hU.mem_nhds hyU))
      have hW_mem : {z | dist (B (fderiv ℝ (fderiv ℝ h) z)) (B (fderiv ℝ (fderiv ℝ h) y)) < r / 2} ∈
          𝓝 y :=
        hB_contAt.eventually (Metric.ball_mem_nhds _ (half_pos hr_pos))
      obtain ⟨W, hW_sub, hW_open, hyW⟩ := _root_.mem_nhds_iff.mp hW_mem
      refine ⟨W, hW_open, hyW, r / 2, half_pos hr_pos, fun h' z hzW _ hd2 _ => ?_⟩
      rw [hB_bij]
      apply hr_unit
      rw [Metric.mem_ball]
      calc dist (B (fderiv ℝ (fderiv ℝ h') z)) (B (fderiv ℝ (fderiv ℝ h) y))
          ≤ dist (B (fderiv ℝ (fderiv ℝ h') z)) (B (fderiv ℝ (fderiv ℝ h) z)) +
            dist (B (fderiv ℝ (fderiv ℝ h) z)) (B (fderiv ℝ (fderiv ℝ h) y)) := dist_triangle _ _ _
        _ < r / 2 + r / 2 := by
            apply add_lt_add
            · rw [dist_eq_norm]
              exact lt_of_le_of_lt (hB_norm _ _) hd2
            · exact hW_sub hzW
        _ = r := add_halves r
    · have hpos : 0 < ‖fderiv ℝ h y‖ := norm_pos_iff.mpr hcrit
      let r : ℝ := ‖fderiv ℝ h y‖ / 2
      have hr_pos : 0 < r := half_pos hpos
      have hcontAt : ContinuousAt (fun z => ‖fderiv ℝ h z‖) y :=
        (hdh_cont.continuousAt (hU.mem_nhds hyU)).norm
      have hW_mem : {z | r < ‖fderiv ℝ h z‖} ∈ 𝓝 y :=
        hcontAt.eventually (lt_mem_nhds (by dsimp [r]; linarith))
      obtain ⟨W, hW_sub, hW_open, hyW⟩ := _root_.mem_nhds_iff.mp hW_mem
      refine ⟨W, hW_open, hyW, r, hr_pos, fun h' z hzW hd1 _ hcrit' => ?_⟩
      exfalso
      have h1 : r < ‖fderiv ℝ h z‖ := hW_sub hzW
      have h2 : ‖fderiv ℝ h z‖ < r := by
        simpa [hcrit', norm_neg] using hd1
      linarith
  choose W hWopen hyW r hrpos hWr using hloc
  obtain ⟨F, hFcov⟩ := hK.elim_nhds_subcover'
    (fun y hy => W y hy) (fun y hy => (hWopen y hy).mem_nhds (hyW y hy))
  rcases F.eq_empty_or_nonempty with hFempty | hFne
  · refine ⟨1, zero_lt_one, fun _ _ y hyK => ?_⟩
    have := hFcov hyK
    simp [hFempty] at this
  · let η : ℝ := F.inf' hFne (fun y => r y.1 y.2)
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hFne).mpr fun y _ => hrpos y.1 y.2
    refine ⟨η, hη_pos, fun h' hclose y hyK hcrit' => ?_⟩
    have hy_cov := hFcov hyK
    simp only [Set.mem_iUnion] at hy_cov
    obtain ⟨w, hwF, hyW⟩ := hy_cov
    have hη_le : η ≤ r w.1 w.2 := Finset.inf'_le (fun u : {u // u ∈ K} => r u.1 u.2) hwF
    exact hWr w.1 w.2 h' y hyW
      (lt_of_lt_of_le (hclose y hyK).1 hη_le)
      (lt_of_lt_of_le (hclose y hyK).2 hη_le)
      hcrit'

end EuclideanMorseHelpers

section ManifoldMorseDefinitions

variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]

/-- `x ∈ M` is a critical point of `f : M → ℝ` on a smooth `n`-manifold `M` if `df(x) = 0`. -/
def IsCriticalPt (f : M → ℝ) (x : M) : Prop :=
  mfderiv (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f x = 0

/-- Local Euclidean coordinate representative of `f : M → ℝ` in the preferred chart at `x`. -/
noncomputable def localRep (f : M → ℝ) (x : M) : Euc n → ℝ :=
  f ∘ (extChartAt (𝓘(ℝ, Euc n)) x).symm

/-- `x ∈ M` is a nondegenerate critical point of `f : M → ℝ` if `df(x) = 0` and the second
Fréchet derivative of `localRep n f x` at `extChartAt (𝓘(ℝ, Euc n)) x x` is bijective. -/
def IsNondegenerateCrit (f : M → ℝ) (x : M) : Prop :=
  IsCriticalPt n f x ∧
    Function.Bijective
      (fderiv ℝ (fderiv ℝ (localRep n f x)) (extChartAt (𝓘(ℝ, Euc n)) x x))

/-- `f : M → ℝ` is a Morse function on a subset `S ⊆ M` of a smooth `n`-manifold `M` if every
critical point of `f` in `S` is nondegenerate. -/
def IsManifoldMorseOn (f : M → ℝ) (S : Set M) : Prop :=
  ∀ x ∈ S, IsCriticalPt n f x → IsNondegenerateCrit n f x

/-- `f : M → ℝ` is a Morse function on a smooth `n`-manifold `M` if every critical point of `f`
is nondegenerate. -/
def IsMorse (f : M → ℝ) : Prop :=
  IsManifoldMorseOn n f Set.univ

variable {n}

lemma IsManifoldMorseOn.mono {f : M → ℝ} {S T : Set M} (hf : IsManifoldMorseOn n f T)
    (hST : S ⊆ T) : IsManifoldMorseOn n f S :=
  fun x hx => hf x (hST hx)

lemma isManifoldMorseOn_union {f : M → ℝ} {S T : Set M} :
    IsManifoldMorseOn n f (S ∪ T) ↔ IsManifoldMorseOn n f S ∧ IsManifoldMorseOn n f T := by
  constructor
  · intro h
    exact ⟨h.mono subset_union_left, h.mono subset_union_right⟩
  · rintro ⟨hS, hT⟩ x (hx | hx)
    · exact hS x hx
    · exact hT x hx

lemma writtenInExtChartAt_eq_localRep (f : M → ℝ) (x : M) :
    writtenInExtChartAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) x f = localRep n f x := by
  ext y
  simp [writtenInExtChartAt, localRep]

/-- At a differentiable point `x`, `IsCriticalPt n f x` is equivalent to vanishing of the Euclidean
derivative of `localRep n f x` at `extChartAt (𝓘(ℝ, Euc n)) x x`. -/
lemma isCriticalPt_iff_localRep {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f x) :
    IsCriticalPt n f x ↔
      fderiv ℝ (localRep n f x) (extChartAt (𝓘(ℝ, Euc n)) x x) = 0 := by
  unfold IsCriticalPt
  rw [mfderiv]
  simp only [hf, ↓reduceIte, writtenInExtChartAt_eq_localRep]
  have hrange : Set.range (𝓘(ℝ, Euc n)) = Set.univ := by simp
  rw [hrange, fderivWithin_univ]
  let e₁ := tangentSpaceCastModel (𝓘(ℝ, Euc n)) x
  let e₂ := tangentSpaceCastModel 𝓘(ℝ, ℝ) (f x)
  constructor
  · intro h0
    ext v
    have hv := congrArg (fun L => e₂ (L (e₁.symm v))) h0
    simpa [e₁, e₂] using hv
  · intro h0
    rw [h0]
    ext v
    simp

/-- For a smooth manifold `M` modeled on `𝓘(ℝ, Euc n)`, any `e ∈ maximalAtlas` is a `C^k` chart
whose local representative of a `C^k` function `f` is `ContDiffAt ℝ k`. -/
lemma contDiffAt_comp_chart_symm [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {k : ℕ∞ω} {f : M → ℝ} {e : OpenPartialHomeomorph M (Euc n)} {x : M}
    (hk : k ≤ ∞) (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    (hx : x ∈ e.source) (hf : ContMDiffAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) k f x) :
    ContDiffAt ℝ k (f ∘ e.symm) (e x) := by
  have hek : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) k M :=
    StructureGroupoid.maximalAtlas_mono (contDiffGroupoid_le hk) he
  have hId : (OpenPartialHomeomorph.refl ℝ) ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) k ℝ :=
    IsManifold.chart_mem_maximalAtlas (f x)
  have hiff := (contMDiffAt_iff_of_mem_maximalAtlas hek hId hx (mem_univ (f x))).mp hf
  have hcd := hiff.2
  have hrange : Set.range (𝓘(ℝ, Euc n)) = Set.univ := by simp
  rw [hrange, contDiffWithinAt_univ] at hcd
  simpa [OpenPartialHomeomorph.extend, Function.comp_def] using hcd

lemma contDiffOn_comp_chart_symm [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {k : ℕ∞ω} {f : M → ℝ} {e : OpenPartialHomeomorph M (Euc n)}
    (hk : k ≤ ∞) (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) k f) :
    ContDiffOn ℝ k (f ∘ e.symm) e.target := by
  intro y hy
  have hx : e.symm y ∈ e.source := e.map_target hy
  have hcd := contDiffAt_comp_chart_symm hk he hx (hf (e.symm y))
  rw [e.right_inv hy] at hcd
  exact hcd.contDiffWithinAt

/-- Transition map `e₂ ∘ e₁.symm` between two charts in the maximal atlas is `C²` with bijective
differential at `e₁ x`. -/
lemma chart_transition_contDiffAt_and_bijective [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (Euc n)} {x : M}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    ContDiffAt ℝ 2 (e₂ ∘ e₁.symm) (e₁ x) ∧
      Function.Bijective (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) := by
  have hmem12 : e₁.symm ≫ₕ e₂ ∈ contDiffGroupoid ∞ (𝓘(ℝ, Euc n)) :=
    StructureGroupoid.compatible_of_mem_maximalAtlas he₁ he₂
  have hmem21 : e₂.symm ≫ₕ e₁ ∈ contDiffGroupoid ∞ (𝓘(ℝ, Euc n)) :=
    StructureGroupoid.compatible_of_mem_maximalAtlas he₂ he₁
  have hy₁ : e₁ x ∈ (e₁.symm ≫ₕ e₂).source := by
    refine ⟨e₁.map_source hx₁, ?_⟩
    simpa [e₁.left_inv hx₁] using hx₂
  have hy₂ : e₂ x ∈ (e₂.symm ≫ₕ e₁).source := by
    refine ⟨e₂.map_source hx₂, ?_⟩
    simpa [e₂.left_inv hx₂] using hx₁
  have h12_on : ContDiffOn ℝ ∞ (e₂ ∘ e₁.symm) (e₁.symm ≫ₕ e₂).source := by
    have h := hmem12.1
    simpa [contDiffPregroupoid, Function.comp_def] using h
  have h21_on : ContDiffOn ℝ ∞ (e₁ ∘ e₂.symm) (e₂.symm ≫ₕ e₁).source := by
    have h := hmem21.1
    simpa [contDiffPregroupoid, Function.comp_def] using h
  have h12_at : ContDiffAt ℝ 2 (e₂ ∘ e₁.symm) (e₁ x) :=
    (h12_on.contDiffAt ((e₁.symm ≫ₕ e₂).open_source.mem_nhds hy₁)).of_le (by norm_num)
  have h21_at : ContDiffAt ℝ 2 (e₁ ∘ e₂.symm) (e₂ x) :=
    (h21_on.contDiffAt ((e₂.symm ≫ₕ e₁).open_source.mem_nhds hy₂)).of_le (by norm_num)
  have hφ_eq : (e₂ ∘ e₁.symm) (e₁ x) = e₂ x := by simp [e₁.left_inv hx₁]
  have hψ_eq : (e₁ ∘ e₂.symm) (e₂ x) = e₁ x := by simp [e₂.left_inv hx₂]
  have hleft_ev : (e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)] id := by
    filter_upwards [(e₁.symm ≫ₕ e₂).open_source.mem_nhds hy₁] with y hy
    have hy1 : y ∈ e₁.target := hy.1
    have hy2 : e₁.symm y ∈ e₂.source := hy.2
    change e₁ (e₂.symm (e₂ (e₁.symm y))) = y
    rw [e₂.left_inv hy2, e₁.right_inv hy1]
  have hright_ev : (e₂ ∘ e₁.symm) ∘ (e₁ ∘ e₂.symm) =ᶠ[𝓝 (e₂ x)] id := by
    filter_upwards [(e₂.symm ≫ₕ e₁).open_source.mem_nhds hy₂] with y hy
    have hy1 : y ∈ e₂.target := hy.1
    have hy2 : e₂.symm y ∈ e₁.source := hy.2
    change e₂ (e₁.symm (e₁ (e₂.symm y))) = y
    rw [e₁.left_inv hy2, e₂.right_inv hy1]
  have hd12 : HasFDerivAt (e₂ ∘ e₁.symm) (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) (e₁ x) :=
    (h12_at.differentiableAt (by norm_num)).hasFDerivAt
  have hd21 : HasFDerivAt (e₁ ∘ e₂.symm) (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)) (e₂ x) :=
    (h21_at.differentiableAt (by norm_num)).hasFDerivAt
  have hcompL : (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) =
      ContinuousLinearMap.id ℝ (Euc n) := by
    have hd21' : HasFDerivAt (e₁ ∘ e₂.symm) (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x))
        ((e₂ ∘ e₁.symm) (e₁ x)) := by rwa [hφ_eq]
    have h1 := hd21'.comp (e₁ x) hd12
    have h2 : HasFDerivAt ((e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm))
        (ContinuousLinearMap.id ℝ (Euc n)) (e₁ x) :=
      (hasFDerivAt_id (e₁ x)).congr_of_eventuallyEq hleft_ev
    exact h1.unique h2
  have hcompR : (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)).comp (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)) =
      ContinuousLinearMap.id ℝ (Euc n) := by
    have hd12' : HasFDerivAt (e₂ ∘ e₁.symm) (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x))
        ((e₁ ∘ e₂.symm) (e₂ x)) := by rwa [hψ_eq]
    have h1 := hd12'.comp (e₂ x) hd21
    have h2 : HasFDerivAt ((e₂ ∘ e₁.symm) ∘ (e₁ ∘ e₂.symm))
        (ContinuousLinearMap.id ℝ (Euc n)) (e₂ x) :=
      (hasFDerivAt_id (e₂ x)).congr_of_eventuallyEq hright_ev
    exact h1.unique h2
  refine ⟨h12_at, Function.bijective_iff_has_inverse.mpr ⟨fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x), ?_, ?_⟩⟩
  · intro v
    exact congrArg (fun L => L v) hcompL
  · intro v
    exact congrArg (fun L => L v) hcompR

/-- **Chart invariance of critical points**:
for any chart `e` in the maximal atlas around `x`, `IsCriticalPt n f x` iff
`fderiv ℝ (f ∘ e.symm) (e x) = 0`. -/
theorem isCriticalPt_iff_chart [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} {e : OpenPartialHomeomorph M (Euc n)} {x : M}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M) (hx : x ∈ e.source)
    (hf : ContMDiffAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 1 f x) :
    IsCriticalPt n f x ↔ fderiv ℝ (f ∘ e.symm) (e x) = 0 := by
  have hf_diff : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt one_ne_zero
  rw [isCriticalPt_iff_localRep hf_diff]
  let e₀ : OpenPartialHomeomorph M (Euc n) := chartAt (Euc n) x
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hx₀ : x ∈ e₀.source := mem_chart_source (Euc n) x
  obtain ⟨hφ_cd, hφ_bij⟩ := chart_transition_contDiffAt_and_bijective he he₀ hx hx₀
  have hloc_eq : localRep n f x = f ∘ e₀.symm := rfl
  have hpt_eq : extChartAt (𝓘(ℝ, Euc n)) x x = e₀ x := rfl
  rw [hloc_eq, hpt_eq]
  have hcomp_ev : f ∘ e.symm =ᶠ[𝓝 (e x)] (f ∘ e₀.symm) ∘ (e₀ ∘ e.symm) := by
    have hy : e x ∈ (e.symm ≫ₕ e₀).source := ⟨e.map_source hx, by simpa [e.left_inv hx] using hx₀⟩
    filter_upwards [(e.symm ≫ₕ e₀).open_source.mem_nhds hy] with y hy'
    have hy2 : e.symm y ∈ e₀.source := hy'.2
    change f (e.symm y) = f (e₀.symm (e₀ (e.symm y)))
    rw [e₀.left_inv hy2]
  have hpt : e₀ (e.symm (e x)) = e₀ x := by rw [e.left_inv hx]
  have hf₀_diff : DifferentiableAt ℝ (f ∘ e₀.symm) ((e₀ ∘ e.symm) (e x)) := by
    change DifferentiableAt ℝ (f ∘ e₀.symm) (e₀ (e.symm (e x)))
    rw [hpt]
    exact (contDiffAt_comp_chart_symm (by norm_num) he₀ hx₀ hf).differentiableAt one_ne_zero
  have hφ_diff : DifferentiableAt ℝ (e₀ ∘ e.symm) (e x) := hφ_cd.differentiableAt (by norm_num)
  have hderiv : fderiv ℝ (f ∘ e.symm) (e x) =
      (fderiv ℝ (f ∘ e₀.symm) (e₀ x)).comp (fderiv ℝ (e₀ ∘ e.symm) (e x)) := by
    rw [hcomp_ev.fderiv_eq]
    have hcomp := (hf₀_diff.hasFDerivAt.comp (e x) hφ_diff.hasFDerivAt).fderiv
    change fderiv ℝ ((f ∘ e₀.symm) ∘ (e₀ ∘ e.symm)) (e x) =
      (fderiv ℝ (f ∘ e₀.symm) (e₀ (e.symm (e x)))).comp (fderiv ℝ (e₀ ∘ e.symm) (e x)) at hcomp
    rwa [hpt] at hcomp
  rw [hderiv]
  constructor
  · intro h0
    rw [h0, ContinuousLinearMap.zero_comp]
  · intro h0
    ext v
    obtain ⟨u, rfl⟩ := hφ_bij.2 v
    exact congrArg (fun L => L u) h0

/-- **Chart invariance of nondegenerate critical points**:
for any `C²` function `f : M → ℝ` and any smooth chart `e` around `x`, `IsNondegenerateCrit n f x`
holds iff `fderiv ℝ (f ∘ e.symm) (e x) = 0` and `fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e x)` is
bijective. -/
theorem isNondegenerateCrit_iff_chart [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} {e : OpenPartialHomeomorph M (Euc n)} {x : M}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M) (hx : x ∈ e.source)
    (hf : ContMDiffAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 2 f x) :
    IsNondegenerateCrit n f x ↔
      fderiv ℝ (f ∘ e.symm) (e x) = 0 ∧
        Function.Bijective (fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e x)) := by
  have hf1 : ContMDiffAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 1 f x := hf.of_le (by norm_num)
  have hcrit_iff := isCriticalPt_iff_chart he hx hf1
  unfold IsNondegenerateCrit
  rw [hcrit_iff]
  refine and_congr_right fun hcrit_e => ?_
  let e₀ : OpenPartialHomeomorph M (Euc n) := chartAt (Euc n) x
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hx₀ : x ∈ e₀.source := mem_chart_source (Euc n) x
  obtain ⟨hφ_cd, hφ_bij⟩ := chart_transition_contDiffAt_and_bijective he he₀ hx hx₀
  have hloc_eq : localRep n f x = f ∘ e₀.symm := rfl
  have hpt_eq : extChartAt (𝓘(ℝ, Euc n)) x x = e₀ x := rfl
  rw [hloc_eq, hpt_eq]
  have hcomp_ev : f ∘ e.symm =ᶠ[𝓝 (e x)] (f ∘ e₀.symm) ∘ (e₀ ∘ e.symm) := by
    have hy : e x ∈ (e.symm ≫ₕ e₀).source := ⟨e.map_source hx, by simpa [e.left_inv hx] using hx₀⟩
    filter_upwards [(e.symm ≫ₕ e₀).open_source.mem_nhds hy] with y hy'
    have hy2 : e.symm y ∈ e₀.source := hy'.2
    change f (e.symm y) = f (e₀.symm (e₀ (e.symm y)))
    rw [e₀.left_inv hy2]
  have hd2_eq : fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e x) =
      fderiv ℝ (fderiv ℝ ((f ∘ e₀.symm) ∘ (e₀ ∘ e.symm))) (e x) :=
    hcomp_ev.fderiv.fderiv_eq
  rw [hd2_eq]
  have hpt : e₀ (e.symm (e x)) = e₀ x := by rw [e.left_inv hx]
  have hg_cd : ContDiffAt ℝ 2 (f ∘ e₀.symm) ((e₀ ∘ e.symm) (e x)) := by
    change ContDiffAt ℝ 2 (f ∘ e₀.symm) (e₀ (e.symm (e x)))
    rw [hpt]
    exact contDiffAt_comp_chart_symm (by norm_num) he₀ hx₀ hf
  have hcrit_e₀ : fderiv ℝ (f ∘ e₀.symm) ((e₀ ∘ e.symm) (e x)) = 0 := by
    change fderiv ℝ (f ∘ e₀.symm) (e₀ (e.symm (e x))) = 0
    rw [hpt]
    exact (isCriticalPt_iff_localRep (hf1.mdifferentiableAt one_ne_zero)).mp
      (hcrit_iff.mpr hcrit_e)
  have hbij := (bijective_hessian_comp_iff hg_cd hφ_cd hφ_bij hcrit_e₀).symm
  change Function.Bijective (fderiv ℝ (fderiv ℝ (f ∘ e₀.symm)) (e₀ (e.symm (e x)))) ↔ _ at hbij
  rwa [hpt] at hbij

lemma isCriticalPt_congr_of_eventuallyEq {f g : M → ℝ} {x : M} (hfg : f =ᶠ[𝓝 x] g) :
    IsCriticalPt n f x ↔ IsCriticalPt n g x := by
  unfold IsCriticalPt
  rw [hfg.mfderiv_eq]
  constructor
  · intro h0
    ext v
    have hv := congrArg (fun L => (tangentSpaceCast 𝓘(ℝ, ℝ) (g x) (f x)).symm (L v)) h0
    simpa using hv
  · intro h0
    rw [h0, ContinuousLinearMap.comp_zero]

lemma isNondegenerateCrit_congr_of_eventuallyEq {f g : M → ℝ} {x : M} (hfg : f =ᶠ[𝓝 x] g) :
    IsNondegenerateCrit n f x ↔ IsNondegenerateCrit n g x := by
  unfold IsNondegenerateCrit
  have hloc : localRep n f x =ᶠ[𝓝 (extChartAt (𝓘(ℝ, Euc n)) x x)] localRep n g x := by
    have hcont : ContinuousAt (extChartAt (𝓘(ℝ, Euc n)) x).symm (extChartAt (𝓘(ℝ, Euc n)) x x) :=
      continuousAt_extChartAt_symm x
    have hsymm : (extChartAt (𝓘(ℝ, Euc n)) x).symm (extChartAt (𝓘(ℝ, Euc n)) x x) = x :=
      (extChartAt (𝓘(ℝ, Euc n)) x).left_inv (mem_extChartAt_source x)
    exact hcont.eventually (hsymm.symm ▸ hfg)
  rw [isCriticalPt_congr_of_eventuallyEq hfg, hloc.fderiv.fderiv_eq]

/-- The critical set of a `C¹` function on a smooth manifold is closed. -/
theorem isClosed_criticalPoints [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 1 f) :
    IsClosed {x : M | IsCriticalPt n f x} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  let e := chartAt (Euc n) x
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hx_src : x ∈ e.source := mem_chart_source (Euc n) x
  have hcd : ContDiffOn ℝ 1 (f ∘ e.symm) e.target := contDiffOn_comp_chart_symm (by norm_num) he hf
  have hcont : ContinuousOn (fun z => fderiv ℝ (f ∘ e.symm) (e z)) e.source :=
    (hcd.fderiv_of_isOpen e.open_target (m := 0) (by norm_num)).continuousOn.comp
      e.continuousOn e.mapsTo
  have hne : fderiv ℝ (f ∘ e.symm) (e x) ≠ 0 := by
    intro h0
    exact hx ((isCriticalPt_iff_chart he hx_src (hf x)).mpr h0)
  have hopen : IsOpen (e.source ∩ {z | fderiv ℝ (f ∘ e.symm) (e z) ≠ 0}) :=
    hcont.isOpen_inter_preimage e.open_source isOpen_ne
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨hx_src, hne⟩) ?_
  rintro z ⟨hz_src, hzne⟩ hcrit
  exact hzne ((isCriticalPt_iff_chart he hz_src (hf z)).mp hcrit)

/-- Every nondegenerate critical point of a `C²` function on a smooth manifold is isolated
in the critical set (by the Inverse Function Theorem applied to `eucGrad (localRep n f x)`). -/
lemma isolated_of_isNondegenerateCrit [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 2 f)
    {x : M} (hnd : IsNondegenerateCrit n f x) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ∩ {z : M | IsCriticalPt n f z} = {x} := by
  let e := chartAt (Euc n) x
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hx_src : x ∈ e.source := mem_chart_source (Euc n) x
  have hx_tgt : e x ∈ e.target := e.map_source hx_src
  have hcd : ContDiffOn ℝ 2 (f ∘ e.symm) e.target := contDiffOn_comp_chart_symm (by norm_num) he hf
  let G : Euc n → Euc n := eucGrad (f ∘ e.symm)
  have hG_c1 : ContDiffOn ℝ 1 G e.target := contDiffOn_eucGrad e.open_target hcd
  have hG_strict : HasStrictFDerivAt G (fderiv ℝ G (e x)) (e x) :=
    (hG_c1.contDiffAt (e.open_target.mem_nhds hx_tgt)).hasStrictFDerivAt_fderiv one_ne_zero
  have hnd_e := (isNondegenerateCrit_iff_chart he hx_src (hf x)).mp hnd
  have hd_diff : DifferentiableAt ℝ (fderiv ℝ (f ∘ e.symm)) (e x) :=
    ((hcd.contDiffAt (e.open_target.mem_nhds hx_tgt)).fderiv_right
      (by norm_num)).differentiableAt one_ne_zero
  have hG_bij : Function.Bijective (fderiv ℝ G (e x)) :=
    (bijective_hessian_iff_bijective_fderiv_eucGrad hd_diff).mp hnd_e.2
  let eqv : Euc n ≃L[ℝ] Euc n :=
    (LinearEquiv.ofBijective (fderiv ℝ G (e x)).toLinearMap hG_bij).toContinuousLinearEquiv
  have hG_strict' : HasStrictFDerivAt G (eqv : Euc n →L[ℝ] Euc n) (e x) := by
    convert hG_strict using 1
    exact ContinuousLinearMap.ext fun _ => rfl
  let φ := hG_strict'.toOpenPartialHomeomorph G
  let W : Set (Euc n) := φ.source ∩ e.target
  have hW_open : IsOpen W := φ.open_source.inter e.open_target
  let V : Set M := e.source ∩ e ⁻¹' W
  have hV_open : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source hW_open
  have hxV : x ∈ V := ⟨hx_src, hG_strict'.mem_toOpenPartialHomeomorph_source, hx_tgt⟩
  refine ⟨V, hV_open, hxV, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hz_src, hz_φ, _⟩, hz_crit⟩
    have hGz : G (e z) = 0 :=
      (eucGrad_eq_zero_iff _ _).mpr
        ((isCriticalPt_iff_chart he hz_src ((hf z).of_le (by norm_num))).mp hz_crit)
    have hGx : G (e x) = 0 := (eucGrad_eq_zero_iff _ _).mpr hnd_e.1
    have hφ_eq : φ (e z) = φ (e x) := by
      change G (e z) = G (e x)
      rw [hGz, hGx]
    have hez : e z = e x := φ.injOn hz_φ hG_strict'.mem_toOpenPartialHomeomorph_source hφ_eq
    exact e.injOn hz_src hx_src hez
  · rintro rfl
    exact ⟨hxV, hnd.1⟩

/-- **Discreteness of critical points of a Morse function**:
every critical point of a `C²` Morse function on `M` has an open neighborhood containing no
other critical point. -/
theorem criticalPoints_discrete_of_isMorse [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 2 f) (hmorse : IsMorse n f) :
    ∀ x : M, IsCriticalPt n f x →
      ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ∩ {z : M | IsCriticalPt n f z} = {x} :=
  fun x hcrit => isolated_of_isNondegenerateCrit hf (hmorse x (mem_univ x) hcrit)

/-- The critical set of a `C²` Morse function carries the discrete subspace topology. -/
theorem discreteTopology_criticalPoints_of_isMorse [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 2 f) (hmorse : IsMorse n f) :
    DiscreteTopology ↑{x : M | IsCriticalPt n f x} := by
  rw [discreteTopology_iff_forall_isOpen]
  intro s
  rw [isOpen_induced_iff]
  have hpt : ∀ x : ↑{z : M | IsCriticalPt n f z}, x ∈ s →
      ∃ V : Set M, IsOpen V ∧ (Subtype.val ⁻¹' V : Set ↑{z : M | IsCriticalPt n f z}) = {x} := by
    intro x _
    obtain ⟨V, hVopen, hxV, hVeq⟩ := criticalPoints_discrete_of_isMorse hf hmorse x.1 x.2
    refine ⟨V, hVopen, ?_⟩
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hzV
      have hz_mem : z.1 ∈ V ∩ {w : M | IsCriticalPt n f w} := ⟨hzV, z.2⟩
      rw [hVeq, Set.mem_singleton_iff] at hz_mem
      exact Subtype.ext hz_mem
    · rintro rfl
      exact hxV
  choose V hVopen hVeq using hpt
  refine ⟨⋃ (x : ↑{z : M | IsCriticalPt n f z}) (hx : x ∈ s), V x hx,
    isOpen_iUnion fun x => isOpen_iUnion fun hx => hVopen x hx, ?_⟩
  ext z
  simp only [Set.preimage_iUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨x, hx, hz⟩
    rw [hVeq x hx, Set.mem_singleton_iff] at hz
    exact hz ▸ hx
  · intro hzs
    refine ⟨z, hzs, ?_⟩
    rw [hVeq z hzs]
    rfl

/-- **Compact finiteness of critical points**:
a `C²` function that is Morse on a compact set `K ⊆ M` has only finitely many critical points
in `K`. -/
theorem criticalPoints_inter_compact_finite [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 2 f)
    {K : Set M} (hK : IsCompact K) (hmorse : IsManifoldMorseOn n f K) :
    (K ∩ {x : M | IsCriticalPt n f x}).Finite := by
  let S : Set M := K ∩ {x : M | IsCriticalPt n f x}
  have hS_closed : IsClosed {x : M | IsCriticalPt n f x} :=
    isClosed_criticalPoints (hf.of_le (by norm_num))
  have hS_compact : IsCompact S := hK.inter_right hS_closed
  have hnbhd : ∀ x ∈ S,
      ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ∩ {z : M | IsCriticalPt n f z} = {x} :=
    fun x hx => isolated_of_isNondegenerateCrit hf (hmorse x hx.1 hx.2)
  choose V hVopen hxV hVeq using hnbhd
  obtain ⟨F, hFcov⟩ := hS_compact.elim_nhds_subcover'
    (fun x hx => V x hx) (fun x hx => (hVopen x hx).mem_nhds (hxV x hx))
  refine (F.finite_toSet.image Subtype.val).subset ?_
  intro z hz
  have hz_cov := hFcov hz
  simp only [Set.mem_iUnion] at hz_cov
  obtain ⟨⟨x, hxS⟩, hxF, hzV⟩ := hz_cov
  have hzx : z = x := by
    have : z ∈ V x hxS ∩ {w : M | IsCriticalPt n f w} := ⟨hzV, hz.2⟩
    rwa [hVeq x hxS, Set.mem_singleton_iff] at this
  exact ⟨⟨x, hxS⟩, hxF, hzx.symm⟩

/-- On a σ-compact smooth manifold, a `C²` Morse function has at most countably many critical
points. -/
theorem criticalPoints_countable_of_isMorse [IsManifold (𝓘(ℝ, Euc n)) ∞ M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 2 f) (hmorse : IsMorse n f) :
    {x : M | IsCriticalPt n f x}.Countable := by
  have hcov : {x : M | IsCriticalPt n f x} =
      ⋃ k : ℕ, compactCovering M k ∩ {x : M | IsCriticalPt n f x} := by
    rw [← Set.iUnion_inter, iUnion_compactCovering, Set.univ_inter]
  rw [hcov]
  refine Set.countable_iUnion fun k => ?_
  exact (criticalPoints_inter_compact_finite hf (isCompact_compactCovering M k)
    (hmorse.mono (subset_univ _))).countable

/-- **Open `C²`-stability of Morse functions on compact subsets of a manifold**:
if `K ⊆ M` is compact and `IsManifoldMorseOn n f K`, then there is a finite cover of `K` by
compact sub-charts `(c_i, K_i)` and a threshold `η > 0` such that any `C²` function `g : M → ℝ`
whose first and second derivatives in those charts are within `η` of those of `f` on `K_i` also
satisfies `IsManifoldMorseOn n g K`. -/
theorem isMorseOn_open_stability [T2Space M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 2 f)
    {K : Set M} (hK : IsCompact K) (hmorse : IsManifoldMorseOn n f K) :
    ∃ (m : ℕ) (c : Fin m → M) (Ksub : Fin m → Set M) (η : ℝ),
      0 < η ∧
      (∀ i, IsCompact (Ksub i)) ∧
      (∀ i, Ksub i ⊆ (chartAt (Euc n) (c i)).source) ∧
      K ⊆ ⋃ i, Ksub i ∧
      ∀ g : M → ℝ, ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 2 g →
        (∀ i, ∀ y ∈ (chartAt (Euc n) (c i)) '' Ksub i,
          ‖fderiv ℝ (g ∘ (chartAt (Euc n) (c i)).symm) y -
              fderiv ℝ (f ∘ (chartAt (Euc n) (c i)).symm) y‖ < η ∧
          ‖fderiv ℝ (fderiv ℝ (g ∘ (chartAt (Euc n) (c i)).symm)) y -
              fderiv ℝ (fderiv ℝ (f ∘ (chartAt (Euc n) (c i)).symm)) y‖ < η) →
        IsManifoldMorseOn n g K := by
  have hloc : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (chartAt (Euc n) x x) r ⊆ (chartAt (Euc n) x).target := by
    intro x _
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (chartAt (Euc n) x).open_target
      (chartAt (Euc n) x x) (mem_chart_target (Euc n) x)
    exact ⟨r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
  choose r hr_pos hr_sub using hloc
  let Uloc : ∀ x ∈ K, Set M := fun x hx =>
    (chartAt (Euc n) x).source ∩
      (chartAt (Euc n) x) ⁻¹' Metric.ball (chartAt (Euc n) x x) (r x hx)
  have hUloc_open : ∀ x hx, IsOpen (Uloc x hx) := fun x hx =>
    (chartAt (Euc n) x).continuousOn.isOpen_inter_preimage
      (chartAt (Euc n) x).open_source Metric.isOpen_ball
  have hx_mem_Uloc : ∀ x hx, x ∈ Uloc x hx := fun x hx =>
    ⟨mem_chart_source (Euc n) x, Metric.mem_ball_self (hr_pos x hx)⟩
  obtain ⟨F, hFcov⟩ := hK.elim_nhds_subcover' Uloc
    (fun x hx => (hUloc_open x hx).mem_nhds (hx_mem_Uloc x hx))
  let eF : Fin F.card ≃ {x // x ∈ F} := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let c : Fin F.card → M := fun i => (eF i).1.1
  let Bsub : Fin F.card → Set M := fun i =>
    (chartAt (Euc n) (c i)).symm ''
      Metric.closedBall (chartAt (Euc n) (c i) (c i)) (r (eF i).1.1 (eF i).1.2)
  have hBsub_comp : ∀ i, IsCompact (Bsub i) := fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt (Euc n) (c i)).symm.continuousOn.mono (hr_sub (eF i).1.1 (eF i).1.2))
  let Ksub : Fin F.card → Set M := fun i => K ∩ Bsub i
  have hKsub_comp : ∀ i, IsCompact (Ksub i) := fun i =>
    (hBsub_comp i).inter_left hK.isClosed
  have hKsub_src : ∀ i, Ksub i ⊆ (chartAt (Euc n) (c i)).source := by
    intro i x hx
    rcases hx.2 with ⟨y, hy, rfl⟩
    exact (chartAt (Euc n) (c i)).map_target (hr_sub (eF i).1.1 (eF i).1.2 hy)
  have hK_cov : K ⊆ ⋃ i, Ksub i := by
    intro x hxK
    have hx_cov := hFcov hxK
    simp only [Set.mem_iUnion] at hx_cov
    obtain ⟨w, hwF, hxU⟩ := hx_cov
    refine Set.mem_iUnion.mpr ⟨eF.symm ⟨w, hwF⟩, hxK, ?_⟩
    have hx_src : x ∈ (chartAt (Euc n) w.1).source := hxU.1
    have hx_ball : chartAt (Euc n) w.1 x ∈
        Metric.closedBall (chartAt (Euc n) w.1 w.1) (r w.1 w.2) :=
      Metric.ball_subset_closedBall hxU.2
    refine ⟨chartAt (Euc n) (c (eF.symm ⟨w, hwF⟩)) x, ?_, ?_⟩
    · simpa [c] using hx_ball
    · exact (chartAt (Euc n) (c (eF.symm ⟨w, hwF⟩))).left_inv (by simpa [c] using hx_src)
  have hstab_each : ∀ i : Fin F.card, ∃ η : ℝ, 0 < η ∧
      ∀ h' : Euc n → ℝ,
        (∀ y ∈ (chartAt (Euc n) (c i)) '' Ksub i,
          ‖fderiv ℝ h' y - fderiv ℝ (f ∘ (chartAt (Euc n) (c i)).symm) y‖ < η ∧
          ‖fderiv ℝ (fderiv ℝ h') y -
            fderiv ℝ (fderiv ℝ (f ∘ (chartAt (Euc n) (c i)).symm)) y‖ < η) →
        ∀ y ∈ (chartAt (Euc n) (c i)) '' Ksub i,
          fderiv ℝ h' y = 0 → Function.Bijective (fderiv ℝ (fderiv ℝ h') y) := by
    intro i
    let e := chartAt (Euc n) (c i)
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (c i)
    have hKi_img_comp : IsCompact (e '' Ksub i) :=
      (hKsub_comp i).image_of_continuousOn (e.continuousOn.mono (hKsub_src i))
    have hKi_img_sub : e '' Ksub i ⊆ e.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact e.map_source (hKsub_src i hx)
    have hf_cd : ContDiffOn ℝ 2 (f ∘ e.symm) e.target :=
      contDiffOn_comp_chart_symm (by norm_num) he hf
    refine isMorseOn_compact_stability_euc e.open_target hKi_img_comp hKi_img_sub hf_cd ?_
    rintro _ ⟨x, hx, rfl⟩ hcrit
    have hx_src : x ∈ e.source := hKsub_src i hx
    have hcrit_M : IsCriticalPt n f x :=
      (isCriticalPt_iff_chart he hx_src ((hf x).of_le (by norm_num))).mpr hcrit
    exact ((isNondegenerateCrit_iff_chart he hx_src (hf x)).mp (hmorse x hx.1 hcrit_M)).2
  choose ηi hηi_pos hηi_stab using hstab_each
  rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin F.card)) with hempty | hne
  · refine ⟨F.card, c, Ksub, 1, zero_lt_one, hKsub_comp, hKsub_src, hK_cov, ?_⟩
    intro g _ _ x hxK
    have hx := hK_cov hxK
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, _⟩ := hx
    exact False.elim (by simpa [hempty] using Finset.mem_univ i)
  · let η : ℝ := (Finset.univ : Finset (Fin F.card)).inf' hne ηi
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hne).mpr fun i _ => hηi_pos i
    refine ⟨F.card, c, Ksub, η, hη_pos, hKsub_comp, hKsub_src, hK_cov, ?_⟩
    intro g hg hclose x hxK hcrit_g
    have hx := hK_cov hxK
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    let e := chartAt (Euc n) (c i)
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (c i)
    have hx_src : x ∈ e.source := hKsub_src i hxi
    have hcrit_e : fderiv ℝ (g ∘ e.symm) (e x) = 0 :=
      (isCriticalPt_iff_chart he hx_src ((hg x).of_le (by norm_num))).mp hcrit_g
    have hη_le : η ≤ ηi i := Finset.inf'_le ηi (Finset.mem_univ i)
    have hbij : Function.Bijective (fderiv ℝ (fderiv ℝ (g ∘ e.symm)) (e x)) :=
      hηi_stab i (g ∘ e.symm)
        (fun y hy => ⟨lt_of_lt_of_le (hclose i y hy).1 hη_le,
          lt_of_lt_of_le (hclose i y hy).2 hη_le⟩)
        (e x) ⟨x, hxi, rfl⟩ hcrit_e
    exact (isNondegenerateCrit_iff_chart he hx_src (hg x)).mpr ⟨hcrit_e, hbij⟩

/-- **Stability of `IsManifoldMorseOn n f K` under small finite linear perturbations**:
for any compact `K ⊆ M` with `IsManifoldMorseOn n f K` and any `n` smooth (`C²`) functions
`ψ : Fin n → M → ℝ`, there exists `δ > 0` such that `f - ∑ j, a j * ψ j` remains Morse on `K`
for all `a : Euc n` with `‖a‖ < δ`. -/
lemma isMorseOn_compact_sub_small_linear [T2Space M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 2 f)
    {K : Set M} (hK : IsCompact K) (hmorse : IsManifoldMorseOn n f K)
    (ψ : Fin n → M → ℝ) (hψ : ∀ j, ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 2 (ψ j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : Euc n, ‖a‖ < δ →
      IsManifoldMorseOn n (fun x => f x - ∑ j : Fin n, a j * ψ j x) K := by
  obtain ⟨m, c, Ksub, η, hη_pos, hKsub_comp, hKsub_src, _, hstab⟩ :=
    isMorseOn_open_stability hf hK hmorse
  have hbound : ∀ (i : Fin m) (j : Fin n), ∃ B : ℝ, 0 ≤ B ∧
      ∀ y ∈ (chartAt (Euc n) (c i)) '' Ksub i,
        ‖fderiv ℝ (ψ j ∘ (chartAt (Euc n) (c i)).symm) y‖ ≤ B ∧
        ‖fderiv ℝ (fderiv ℝ (ψ j ∘ (chartAt (Euc n) (c i)).symm)) y‖ ≤ B := by
    intro i j
    let e := chartAt (Euc n) (c i)
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (c i)
    have hcd : ContDiffOn ℝ 2 (ψ j ∘ e.symm) e.target :=
      contDiffOn_comp_chart_symm (by norm_num) he (hψ j)
    have hcomp : IsCompact (e '' Ksub i) :=
      (hKsub_comp i).image_of_continuousOn (e.continuousOn.mono (hKsub_src i))
    have hsub : e '' Ksub i ⊆ e.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact e.map_source (hKsub_src i hx)
    have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ (ψ j ∘ e.symm)) e.target :=
      hcd.fderiv_of_isOpen e.open_target (m := 1) (by norm_num)
    have hcont1 : ContinuousOn (fun y => ‖fderiv ℝ (ψ j ∘ e.symm) y‖) (e '' Ksub i) :=
      (hcd1.continuousOn.norm).mono hsub
    have hcont2 : ContinuousOn (fun y => ‖fderiv ℝ (fderiv ℝ (ψ j ∘ e.symm)) y‖) (e '' Ksub i) :=
      ((hcd1.fderiv_of_isOpen e.open_target (m := 0) (by norm_num)).continuousOn.norm).mono hsub
    obtain ⟨B₁, hB₁⟩ := hcomp.exists_bound_of_continuousOn hcont1
    obtain ⟨B₂, hB₂⟩ := hcomp.exists_bound_of_continuousOn hcont2
    refine ⟨max (max B₁ B₂) 0, le_max_right _ _, fun y hy => ⟨?_, ?_⟩⟩
    · have h1 := hB₁ y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((le_max_left B₁ B₂).trans (le_max_left _ _))
    · have h2 := hB₂ y hy
      rw [Real.norm_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ (ψ j ∘ e.symm)) y))] at h2
      exact h2.trans ((le_max_right B₁ B₂).trans (le_max_left _ _))
  choose Bij hBij_nonneg hBij using hbound
  let C : ℝ := ∑ i : Fin m, ∑ j : Fin n, Bij i j
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hBij_nonneg i j
  let δ : ℝ := η / (C + 1)
  have hδ_pos : 0 < δ := div_pos hη_pos (by linarith)
  refine ⟨δ, hδ_pos, fun a ha => ?_⟩
  let g : M → ℝ := fun x => f x - ∑ j : Fin n, a j * ψ j x
  have hg_cd : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 2 g := by
    refine hf.sub ?_
    exact ContMDiff.sum fun j _ => contMDiff_const.mul (hψ j)
  refine hstab g hg_cd fun i y hy => ?_
  let e := chartAt (Euc n) (c i)
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (c i)
  have hy_tgt : y ∈ e.target := by
    rcases hy with ⟨x, hx, rfl⟩
    exact e.map_source (hKsub_src i hx)
  have hf_e : ContDiffOn ℝ 2 (f ∘ e.symm) e.target := contDiffOn_comp_chart_symm (by norm_num) he hf
  have hψ_e : ∀ j, ContDiffOn ℝ 2 (ψ j ∘ e.symm) e.target := fun j =>
    contDiffOn_comp_chart_symm (by norm_num) he (hψ j)
  have hfeq : g ∘ e.symm = fun z => (f ∘ e.symm) z - ∑ j : Fin n, a j • (ψ j ∘ e.symm) z := by
    ext z; simp [g, smul_eq_mul]
  have hdf_ev : fderiv ℝ (g ∘ e.symm) =ᶠ[𝓝 y]
      fun z => fderiv ℝ (f ∘ e.symm) z - ∑ j : Fin n, a j • fderiv ℝ (ψ j ∘ e.symm) z := by
    filter_upwards [e.open_target.mem_nhds hy_tgt] with z hz
    rw [hfeq]
    have hd_f : HasFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) z) z :=
      ((hf_e.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    have hd_sum : HasFDerivAt (fun w => ∑ j : Fin n, a j • (ψ j ∘ e.symm) w)
        (∑ j : Fin n, a j • fderiv ℝ (ψ j ∘ e.symm) z) z :=
      HasFDerivAt.fun_sum fun j _ =>
        (((hψ_e j).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt
          (by norm_num)).hasFDerivAt.const_smul (a j)
    exact (hd_f.fun_sub hd_sum).fderiv
  have hd1_eq : fderiv ℝ (g ∘ e.symm) y - fderiv ℝ (f ∘ e.symm) y =
      -(∑ j : Fin n, a j • fderiv ℝ (ψ j ∘ e.symm) y) := by
    rw [hdf_ev.eq_of_nhds]
    abel
  have hd2_eq : fderiv ℝ (fderiv ℝ (g ∘ e.symm)) y - fderiv ℝ (fderiv ℝ (f ∘ e.symm)) y =
      -(∑ j : Fin n, a j • fderiv ℝ (fderiv ℝ (ψ j ∘ e.symm)) y) := by
    rw [hdf_ev.fderiv_eq]
    have hd_f2 : HasFDerivAt (fderiv ℝ (f ∘ e.symm)) (fderiv ℝ (fderiv ℝ (f ∘ e.symm)) y) y :=
      (((hf_e.contDiffAt (e.open_target.mem_nhds hy_tgt)).fderiv_right
        (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hd_sum2 : HasFDerivAt (fun w => ∑ j : Fin n, a j • fderiv ℝ (ψ j ∘ e.symm) w)
        (∑ j : Fin n, a j • fderiv ℝ (fderiv ℝ (ψ j ∘ e.symm)) y) y :=
      HasFDerivAt.fun_sum fun j _ =>
        ((((hψ_e j).contDiffAt (e.open_target.mem_nhds hy_tgt)).fderiv_right
          (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.const_smul (a j)
    rw [(hd_f2.fun_sub hd_sum2).fderiv]
    abel
  have hsum_le_C : ∑ j : Fin n, Bij i j ≤ C :=
    Finset.single_le_sum (f := fun i' => ∑ j : Fin n, Bij i' j)
      (fun i' _ => Finset.sum_nonneg fun j _ => hBij_nonneg i' j) (Finset.mem_univ i)
  have hnorm_sum : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : Fin n → G),
      (∀ j, ‖F j‖ ≤ Bij i j) → ‖-(∑ j : Fin n, a j • F j)‖ < η := by
    intro G _ _ F hF
    rw [norm_neg]
    calc ‖∑ j : Fin n, a j • F j‖
        ≤ ∑ j : Fin n, ‖a j • F j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, |a j| * ‖F j‖ := by simp [norm_smul]
      _ ≤ ∑ j : Fin n, ‖a‖ * Bij i j := by
          refine Finset.sum_le_sum fun j _ => ?_
          have haj : |a j| ≤ ‖a‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a j
          exact mul_le_mul haj (hF j) (norm_nonneg _) (norm_nonneg _)
      _ = ‖a‖ * ∑ j : Fin n, Bij i j := by rw [← Finset.mul_sum]
      _ ≤ ‖a‖ * C := mul_le_mul_of_nonneg_left hsum_le_C (norm_nonneg _)
      _ ≤ ‖a‖ * (C + 1) := by nlinarith [norm_nonneg a]
      _ < δ * (C + 1) := mul_lt_mul_of_pos_right ha (by linarith)
      _ = η := div_mul_cancel₀ η (by linarith)
  refine ⟨?_, ?_⟩
  · rw [hd1_eq]
    exact hnorm_sum (G := Euc n →L[ℝ] ℝ) _ fun j => (hBij i j y hy).1
  · rw [hd2_eq]
    exact hnorm_sum (G := Euc n →L[ℝ] (Euc n →L[ℝ] ℝ)) _ fun j => (hBij i j y hy).2

end ManifoldMorseDefinitions

section InteriorBoundaryMorse

variable {n : ℕ} {H M : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (Euc n) H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- Critical point of `f : M → ℝ` at an interior point of a manifold with corners/boundary `I`. -/
def IsInteriorCriticalPt (f : M → ℝ) (x : M) : Prop :=
  I.IsInteriorPoint x ∧ mfderiv I 𝓘(ℝ, ℝ) f x = 0

/-- Local representative of `f : M → ℝ` in the extended chart `extChartAt I x`. -/
noncomputable def interiorLocalRep (f : M → ℝ) (x : M) : Euc n → ℝ :=
  f ∘ (extChartAt I x).symm

/-- Nondegenerate critical point at an interior point of a manifold with corners/boundary. -/
def IsInteriorNondegenerateCrit (f : M → ℝ) (x : M) : Prop :=
  IsInteriorCriticalPt I f x ∧
    Function.Bijective
      (fderiv ℝ (fderiv ℝ (interiorLocalRep I f x)) (extChartAt I x x))

/-- At an interior point of a manifold with corners/boundary, `mfderiv I 𝓘(ℝ, ℝ) f x = 0` is
equivalent to vanishing of `fderiv ℝ (interiorLocalRep I f x) (extChartAt I x x)`. -/
lemma isInteriorCriticalPt_iff_localRep {f : M → ℝ} {x : M}
    (hx : I.IsInteriorPoint x) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    IsInteriorCriticalPt I f x ↔
      fderiv ℝ (interiorLocalRep I f x) (extChartAt I x x) = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨hx, ?_⟩⟩
  · have h0 := h.2
    rw [mfderiv] at h0
    simp only [hf, ↓reduceIte] at h0
    have hnhds : Set.range I ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.mp hx
    have hw : writtenInExtChartAt I 𝓘(ℝ, ℝ) x f = interiorLocalRep I f x := by
      ext y; simp [writtenInExtChartAt, interiorLocalRep]
    rw [hw, fderivWithin_of_mem_nhds hnhds] at h0
    let e₁ := tangentSpaceCastModel I x
    let e₂ := tangentSpaceCastModel 𝓘(ℝ, ℝ) (f x)
    ext v
    have hv := congrArg (fun L => e₂ (L (e₁.symm v))) h0
    simpa [e₁, e₂] using hv
  · rw [mfderiv]
    simp only [hf, ↓reduceIte]
    have hnhds : Set.range I ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.mp hx
    have hw : writtenInExtChartAt I 𝓘(ℝ, ℝ) x f = interiorLocalRep I f x := by
      ext y; simp [writtenInExtChartAt, interiorLocalRep]
    rw [hw, fderivWithin_of_mem_nhds hnhds, h]
    ext v
    simp

end InteriorBoundaryMorse

/-! ## Part 3: Global Morse Approximation & Distinct Critical Values -/

section GlobalMorseApproximation

/-- Local Euclidean Sard-Morse linear perturbation lemma deduced directly from
`exists_small_linear_morse_perturbation` in `Poincare4DModern.DiffTop.SardTransversality`. -/
private lemma exists_small_linear_morse_euc {n : ℕ} {U : Set (Euc n)} {h : Euc n → ℝ}
    (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Euc n, ‖a‖ < δ ∧
      ∀ y ∈ U, fderiv ℝ (fun z => h z - inner ℝ a z) y = 0 →
        Function.Bijective (fderiv ℝ (fderiv ℝ (fun z => h z - inner ℝ a z)) y) := by
  obtain ⟨a, ha_norm, ha_morse, _, _⟩ := exists_small_linear_morse_perturbation hU hh hδ
  refine ⟨a, ha_norm, fun y hyU hcrit => ?_⟩
  let g : Euc n → ℝ := fun z => h z - inner ℝ a z
  have hg_c2 : ContDiffOn ℝ 2 g U :=
    hh.sub (InnerProductSpace.toDual ℝ (Euc n) a).contDiff.contDiffOn
  have hdg_diff : DifferentiableAt ℝ (fderiv ℝ g) y :=
    ((hg_c2.contDiffAt (hU.mem_nhds hyU)).fderiv_right (by norm_num)).differentiableAt one_ne_zero
  exact (bijective_hessian_iff_det_grad_ne_zero hdg_diff).mpr (ha_morse y hyU hcrit).2

/-- Helper: in any topological space, a locally finite family of sets intersects each compact set
in only finitely many indices. -/
private lemma locallyFinite_finite_inter_compact {X ι : Type*} [TopologicalSpace X]
    {s : ι → Set X} (hs : LocallyFinite s) {K : Set X} (hK : IsCompact K) :
    {i : ι | (s i ∩ K).Nonempty}.Finite := by
  have hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, {i : ι | (s i ∩ U).Nonempty}.Finite := fun x _ => hs x
  choose U hU_nhds hU_fin using hloc
  obtain ⟨F, hFcov⟩ := hK.elim_nhds_subcover' U hU_nhds
  refine (F.finite_toSet.biUnion fun x _ => hU_fin x.1 x.2).subset ?_
  rintro i ⟨y, hy_si, hy_K⟩
  have hy_cov := hFcov hy_K
  simp only [Set.mem_iUnion] at hy_cov
  obtain ⟨x, hxF, hyU⟩ := hy_cov
  exact Set.mem_biUnion hxF ⟨y, hy_si, hyU⟩

/-- Geometric sum bound `∑ k < N, (1 / 2) ^ (k + 2) < 1 / 2`. -/
private lemma sum_half_pow_add_two_lt (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2) < 1 / 2 := by
  have hformula : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 2) = 1 / 2 - (1 / 2 : ℝ) ^ (m + 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [hformula N]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 1) := by positivity
  linarith

/-- **Global Morse Approximation Theorem on Smooth Manifolds**:
Let `M` be a smooth `n`-manifold (Hausdorff, second-countable), `f : M → ℝ` be `C^∞`, `C ⊆ U`
with `C` closed and `U` open such that `f` is already Morse on `U`, and `ε : M → ℝ` be continuous
and everywhere positive. Then there exists a `C^∞` Morse function `g : M → ℝ` such that
`EqOn g f C` and `∀ x, |g x - f x| < ε x`. -/
theorem exists_morse_approx_manifold {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    {C U : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hf_morse : IsManifoldMorseOn n f U)
    {ε : M → ℝ} (hε_cont : Continuous ε) (hε_pos : ∀ x, 0 < ε x) :
    ∃ g : M → ℝ, ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g ∧
      IsMorse n g ∧ EqOn g f C ∧ ∀ x, |g x - f x| < ε x := by
  classical
  have : LocallyCompactSpace (Euc n) := (𝓘(ℝ, Euc n)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc n) M
  obtain ⟨V, hV_open, hCV, hV_cl⟩ := normal_exists_closure_subset hC hU hCU
  let S : Set M := Vᶜ
  have hS_closed : IsClosed S := hV_open.isClosed_compl
  have hSC : ∀ x ∈ S, Cᶜ ∈ 𝓝 x := fun x hx =>
    hC.isOpen_compl.mem_nhds fun hxC => hx (hCV hxC)
  obtain ⟨ι, fs, hfs_sub⟩ := SmoothBumpCovering.exists_isSubordinate (𝓘(ℝ, Euc n)) hS_closed hSC
  let O : ι → Set M := fun i => interior {y : M | fs i y = 1}
  have hO_open : ∀ i, IsOpen (O i) := fun _ => isOpen_interior
  have hO_sub_supp : ∀ i, O i ⊆ Function.support (fs i) := fun i x hx => by
    have h1 : fs i x = 1 := interior_subset (s := {y : M | fs i y = 1}) hx
    simp [Function.mem_support, h1]
  have hS_cov_O : S ⊆ ⋃ i, O i := by
    intro x hxS
    refine Set.mem_iUnion.mpr ⟨fs.ind x hxS, ?_⟩
    exact mem_interior_iff_mem_nhds.mpr (fs.eventuallyEq_one x hxS)
  have hO_pf : ∀ x ∈ S, {i : ι | x ∈ O i}.Finite := fun x _ =>
    (fs.locallyFinite.point_finite x).subset fun i hi => hO_sub_supp i hi
  obtain ⟨B, hS_cov_B, hB_closed, hB_sub_O⟩ :=
    exists_subset_iUnion_closed_subset hS_closed hO_open hO_pf hS_cov_O
  have hB_compact : ∀ i, IsCompact (B i) := fun i =>
    (fs i).hasCompactSupport.of_isClosed_subset (hB_closed i)
      ((hB_sub_O i).trans ((hO_sub_supp i).trans subset_closure))
  have hι_cnt : Countable ι := by
    have huniv : (Set.univ : Set ι) =
        ⋃ m : ℕ, {i : ι | (Function.support (fs i) ∩ compactCovering M m).Nonempty} := by
      ext i
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      obtain ⟨y, hy⟩ := (fs i).nonempty_support
      have hy_u : y ∈ ⋃ m : ℕ, compactCovering M m := by rw [iUnion_compactCovering]; trivial
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy_u
      exact ⟨m, y, hy, hm⟩
    have hcnt_univ : (Set.univ : Set ι).Countable := by
      rw [huniv]
      refine Set.countable_iUnion fun m => ?_
      exact (locallyFinite_finite_inter_compact fs.locallyFinite
        (isCompact_compactCovering M m)).countable
    exact Set.countable_univ_iff.mp hcnt_univ
  obtain ⟨enc, henc_inj⟩ := exists_injective_nat ι
  let B_nat : ℕ → Set M := fun k =>
    if h : ∃ i : ι, enc i = k then B h.choose else ∅
  let T_nat : ℕ → Set M := fun k =>
    if h : ∃ i : ι, enc i = k then tsupport (fs h.choose) else ∅
  have hB_nat_compact : ∀ k, IsCompact (B_nat k) := fun k => by
    dsimp [B_nat]
    split_ifs with h
    · exact hB_compact h.choose
    · exact isCompact_empty
  have hT_nat_locfin : LocallyFinite T_nat := by
    have hts_locfin : LocallyFinite (fun i : ι => tsupport (fs i)) := fs.locallyFinite.closure
    intro x
    obtain ⟨W, hW_nhds, hW_fin⟩ := hts_locfin x
    refine ⟨W, hW_nhds, ?_⟩
    refine (hW_fin.image enc).subset ?_
    rintro k ⟨y, hyT, hyW⟩
    dsimp [T_nat] at hyT
    split_ifs at hyT with h
    · exact ⟨h.choose, ⟨y, hyT, hyW⟩, h.choose_spec⟩
    · exact hyT.elim
  have hS_cov_Bnat : S ⊆ ⋃ k : ℕ, B_nat k := by
    intro x hxS
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hS_cov_B hxS)
    refine Set.mem_iUnion.mpr ⟨enc i, ?_⟩
    have hex : ∃ j : ι, enc j = enc i := ⟨i, rfl⟩
    have hch : hex.choose = i := henc_inj hex.choose_spec
    simpa [B_nat, hex, hch] using hi
  let State (k : ℕ) :=
    { g : M → ℝ // ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g ∧
      EqOn g f C ∧
      IsManifoldMorseOn n g (closure V ∪ ⋃ j < k, B_nat j) }
  have hstep : ∀ (k : ℕ) (st : State k),
      ∃ st' : State (k + 1),
        (∀ x ∉ T_nat k, st'.1 x = st.1 x) ∧
        ∀ x : M, |st'.1 x - st.1 x| ≤ ε x / (2 : ℝ) ^ (k + 2) := by
    intro k st
    by_cases hk : ∃ i : ι, enc i = k
    · let i : ι := hk.choose
      let χ : SmoothBumpFunction (𝓘(ℝ, Euc n)) (fs.c i) := fs i
      let e := chartAt (Euc n) (fs.c i)
      have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M :=
        IsManifold.chart_mem_maximalAtlas (fs.c i)
      have hTk_eq : T_nat k = tsupport χ := by
        dsimp [T_nat, χ, i]
        simp only [hk, ↓reduceDIte]
      have hBk_eq : B_nat k = B i := by
        dsimp [B_nat, i]
        simp only [hk, ↓reduceDIte]
      let Prev : Set M := closure V ∪ ⋃ j < k, B_nat j
      have hPrev_closed : IsClosed Prev := by
        refine isClosed_closure.union ?_
        have hfin : (Set.Iio k).Finite := Set.finite_Iio k
        simpa [Set.biUnion_eq_iUnion] using
          hfin.isClosed_biUnion fun j _ => (hB_nat_compact j).isClosed
      let L : Set M := tsupport χ ∩ Prev
      have hL_compact : IsCompact L := χ.hasCompactSupport.inter_right hPrev_closed
      have hL_morse : IsManifoldMorseOn n st.1 L := st.2.2.2.mono Set.inter_subset_right
      let ψ : Fin n → M → ℝ := fun j x => χ x * (e x j)
      have hψ_sm : ∀ j : Fin n, ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (ψ j) := by
        intro j
        have hcoord : ContMDiffOn (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (fun x : M => e x j) e.source := by
          have hproj : ContDiff ℝ ∞ (fun y : Euc n => y j) :=
            (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ).contDiff
          have he_cd : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e e.source :=
            contMDiffOn_chart (I := 𝓘(ℝ, Euc n))
          exact hproj.contMDiff.comp_contMDiffOn he_cd
        simpa [ψ, smul_eq_mul] using χ.contMDiff_smul hcoord
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        isMorseOn_compact_sub_small_linear (st.2.1.of_le (by norm_num)) hL_compact hL_morse
          ψ (fun j => (hψ_sm j).of_le (by norm_num))
      have hts_src : tsupport χ ⊆ e.source := χ.tsupport_subset_chartAt_source
      obtain ⟨R, hR⟩ := χ.hasCompactSupport.exists_bound_of_continuousOn
        (e.continuousOn.mono hts_src)
      have hts_ne : (tsupport χ).Nonempty := ⟨fs.c i, subset_closure χ.c_mem_support⟩
      obtain ⟨x₀, hx₀_ts, hx₀_min⟩ :=
        χ.hasCompactSupport.exists_isMinOn hts_ne hε_cont.continuousOn
      have hm_pos : 0 < ε x₀ := hε_pos x₀
      let R' : ℝ := max R 0
      let δ₂ : ℝ := (ε x₀ / (2 : ℝ) ^ (k + 2)) / (R' + 1)
      have hδ₂_pos : 0 < δ₂ := by
        have h1 : 0 < ε x₀ / (2 : ℝ) ^ (k + 2) := by positivity
        have h2 : 0 < R' + 1 := by linarith [le_max_right R 0]
        exact div_pos h1 h2
      let U_i : Set (Euc n) := e '' O i
      have hOi_src : O i ⊆ e.source := (hO_sub_supp i).trans χ.support_subset_source
      have hUi_open : IsOpen U_i := by
        have hEq : U_i = e.target ∩ e.symm ⁻¹' O i := e.image_eq_target_inter_inv_preimage hOi_src
        rw [hEq]
        exact e.symm.continuousOn.isOpen_inter_preimage e.open_target (hO_open i)
      have hUi_sub : U_i ⊆ e.target := by
        rintro _ ⟨x, hx, rfl⟩
        exact e.map_source (hOi_src hx)
      have hst_e_cd : ContDiffOn ℝ 2 (st.1 ∘ e.symm) U_i :=
        (contDiffOn_comp_chart_symm (by norm_num) he (st.2.1.of_le (by norm_num))).mono hUi_sub
      obtain ⟨a, ha_norm, ha_morse⟩ :=
        exists_small_linear_morse_euc hUi_open hst_e_cd (lt_min hδ₁_pos hδ₂_pos)
      let g : M → ℝ := fun x => st.1 x - ∑ j : Fin n, a j * ψ j x
      have hg_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g :=
        st.2.1.sub (ContMDiff.sum fun j _ => contMDiff_const.mul (hψ_sm j))
      have hsum_eq : ∀ x, ∑ j : Fin n, a j * ψ j x = χ x * inner ℝ a (e x) := by
        intro x
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [ψ, mul_comm, mul_assoc]
      have hg_out : ∀ x ∉ T_nat k, g x = st.1 x := by
        intro x hx
        rw [hTk_eq] at hx
        have hχ0 : χ x = 0 := notMem_support.mp fun hs => hx (subset_closure hs)
        simp [g, hsum_eq, hχ0]
      have hg_eq_C : EqOn g f C := by
        intro x hxC
        have hx_not : x ∉ T_nat k := by
          rw [hTk_eq]
          intro hts
          exact hfs_sub i hts hxC
        rw [hg_out x hx_not, st.2.2.1 hxC]
      have hg_morse_prev : IsManifoldMorseOn n g Prev := by
        intro x hxPrev hcrit_g
        by_cases hxts : x ∈ tsupport χ
        · exact hδ₁ a (lt_of_lt_of_le ha_norm (min_le_left _ _)) x ⟨hxts, hxPrev⟩ hcrit_g
        · have hev : g =ᶠ[𝓝 x] st.1 := by
            filter_upwards [(isClosed_closure.isOpen_compl).mem_nhds hxts] with y hy
            exact hg_out y (by rwa [hTk_eq])
          rw [isNondegenerateCrit_congr_of_eventuallyEq hev]
          rw [isCriticalPt_congr_of_eventuallyEq hev] at hcrit_g
          exact st.2.2.2 x hxPrev hcrit_g
      have hg_morse_Bk : IsManifoldMorseOn n g (B_nat k) := by
        rw [hBk_eq]
        intro x hxBi hcrit_g
        have hxOi : x ∈ O i := hB_sub_O i hxBi
        have hx_src : x ∈ e.source := hOi_src hxOi
        have hex_Ui : e x ∈ U_i := ⟨x, hxOi, rfl⟩
        have hev_e : g ∘ e.symm =ᶠ[𝓝 (e x)] fun y => (st.1 ∘ e.symm) y - inner ℝ a y := by
          filter_upwards [hUi_open.mem_nhds hex_Ui] with y hy
          rcases hy with ⟨z, hzOi, rfl⟩
          have hz_src : z ∈ e.source := hOi_src hzOi
          have hχ1 : χ z = 1 := interior_subset (s := {w : M | fs i w = 1}) hzOi
          simp [g, hsum_eq, e.left_inv hz_src, hχ1]
        have hcrit_e : fderiv ℝ (g ∘ e.symm) (e x) = 0 :=
          (isCriticalPt_iff_chart he hx_src ((hg_sm x).of_le (by norm_num))).mp hcrit_g
        rw [hev_e.fderiv_eq] at hcrit_e
        have hbij := ha_morse (e x) hex_Ui hcrit_e
        rw [← hev_e.fderiv.fderiv_eq] at hbij
        rw [← hev_e.fderiv_eq] at hcrit_e
        exact (isNondegenerateCrit_iff_chart he hx_src ((hg_sm x).of_le (by norm_num))).mpr
          ⟨hcrit_e, hbij⟩
      have hg_morse_next : IsManifoldMorseOn n g (closure V ∪ ⋃ j < k + 1, B_nat j) := by
        have hunion : closure V ∪ ⋃ j < k + 1, B_nat j = Prev ∪ B_nat k := by
          ext x
          simp only [Prev, Set.mem_union, Set.mem_iUnion, exists_prop]
          constructor
          · rintro (h | ⟨j, hj, hx⟩)
            · exact Or.inl (Or.inl h)
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · exact Or.inl (Or.inr ⟨j, hlt, hx⟩)
              · exact Or.inr hx
          · rintro ((h | ⟨j, hj, hx⟩) | hx)
            · exact Or.inl h
            · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hx⟩
            · exact Or.inr ⟨k, Nat.lt_succ_self k, hx⟩
        rw [hunion, isManifoldMorseOn_union]
        exact ⟨hg_morse_prev, hg_morse_Bk⟩
      have hg_close : ∀ x : M, |g x - st.1 x| ≤ ε x / (2 : ℝ) ^ (k + 2) := by
        intro x
        by_cases hxts : x ∈ tsupport χ
        · have hsub : g x - st.1 x = -(χ x * inner ℝ a (e x)) := by
            simp [g, hsum_eq]
          rw [hsub, abs_neg, abs_mul, abs_of_nonneg χ.nonneg]
          have hcs : |inner ℝ a (e x)| ≤ ‖a‖ * ‖e x‖ := abs_real_inner_le_norm a (e x)
          have he_le : ‖e x‖ ≤ R' := (hR x hxts).trans (le_max_left R 0)
          have hε_le : ε x₀ ≤ ε x := hx₀_min hxts
          have ha_lt : ‖a‖ < δ₂ := lt_of_lt_of_le ha_norm (min_le_right _ _)
          have h1 : χ x * |inner ℝ a (e x)| ≤ 1 * (‖a‖ * R') := by
            refine mul_le_mul χ.le_one ?_ (abs_nonneg _) zero_le_one
            exact hcs.trans (mul_le_mul_of_nonneg_left he_le (norm_nonneg a))
          have h2 : ‖a‖ * R' ≤ δ₂ * (R' + 1) := by
            have hR'_nn : 0 ≤ R' := le_max_right R 0
            nlinarith [norm_nonneg a]
          have h3 : δ₂ * (R' + 1) = ε x₀ / (2 : ℝ) ^ (k + 2) := by
            dsimp [δ₂]
            exact div_mul_cancel₀ _ (by linarith [le_max_right R 0])
          have h4 : ε x₀ / (2 : ℝ) ^ (k + 2) ≤ ε x / (2 : ℝ) ^ (k + 2) := by
            gcongr
          linarith
        · rw [hg_out x (by rwa [hTk_eq]), sub_self, abs_zero]
          have : 0 < ε x := hε_pos x
          positivity
      exact ⟨⟨g, hg_sm, hg_eq_C, hg_morse_next⟩, hg_out, hg_close⟩
    · have hBk_empty : B_nat k = ∅ := by
        dsimp [B_nat]
        simp only [hk, ↓reduceDIte]
      have hunion : closure V ∪ ⋃ j < k + 1, B_nat j = closure V ∪ ⋃ j < k, B_nat j := by
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
        constructor
        · rintro (h | ⟨j, hj, hx⟩)
          · exact Or.inl h
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact Or.inr ⟨j, hlt, hx⟩
            · rw [hBk_empty] at hx; exact hx.elim
        · rintro (h | ⟨j, hj, hx⟩)
          · exact Or.inl h
          · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hx⟩
      have hmorse_next : IsManifoldMorseOn n st.1 (closure V ∪ ⋃ j < k + 1, B_nat j) := by
        rw [hunion]
        exact st.2.2.2
      refine ⟨⟨st.1, st.2.1, st.2.2.1, hmorse_next⟩, fun _ _ => rfl, fun x => ?_⟩
      rw [sub_self, abs_zero]
      have : 0 < ε x := hε_pos x
      positivity
  let seq0 : State 0 := ⟨f, hf, eqOn_refl f C, by
    have hun : closure V ∪ ⋃ j < 0, B_nat j = closure V := by
      ext x; simp
    rw [hun]
    exact hf_morse.mono hV_cl⟩
  let seq : (k : ℕ) → State k :=
    Nat.rec seq0 (fun k st => (hstep k st).choose)
  have hseq_out : ∀ k x, x ∉ T_nat k → (seq (k + 1)).1 x = (seq k).1 x :=
    fun k x hx => (hstep k (seq k)).choose_spec.1 x hx
  have hseq_close : ∀ k x, |(seq (k + 1)).1 x - (seq k).1 x| ≤ ε x / (2 : ℝ) ^ (k + 2) :=
    fun k x => (hstep k (seq k)).choose_spec.2 x
  have hstab_nhd : ∀ x : M, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ ∃ N : ℕ,
      ∀ m ≥ N, ∀ y ∈ W, (seq m).1 y = (seq N).1 y := by
    intro x
    obtain ⟨U₀, hU₀_nhds, hU₀_fin⟩ := hT_nat_locfin x
    obtain ⟨W, hWU₀, hW_open, hxW⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
    let F : Finset ℕ := hU₀_fin.toFinset
    let N : ℕ := F.sup id + 1
    refine ⟨W, hW_open, hxW, N, ?_⟩
    intro m hm y hyW
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hk_not : y ∉ T_nat k := by
        intro hyT
        have hk_mem : k ∈ F := hU₀_fin.mem_toFinset.mpr ⟨y, hyT, hWU₀ hyW⟩
        have hk_le : k ≤ F.sup id := Finset.le_sup (f := id) hk_mem
        omega
      rw [hseq_out k y hk_not, ih]
  have hstab_pt : ∀ x : M, ∃ N : ℕ, ∀ m ≥ N, (seq m).1 x = (seq N).1 x := by
    intro x
    obtain ⟨W, _, hxW, N, hN⟩ := hstab_nhd x
    exact ⟨N, fun m hm => hN m hm x hxW⟩
  let g : M → ℝ := fun x => (seq (hstab_pt x).choose).1 x
  have hg_ev : ∀ x : M, ∃ N : ℕ, ∀ M' ≥ N, g =ᶠ[𝓝 x] (seq M').1 := by
    intro x
    obtain ⟨W, hW_open, hxW, N, hN⟩ := hstab_nhd x
    refine ⟨N, fun M' hM' => ?_⟩
    filter_upwards [hW_open.mem_nhds hxW] with y hyW
    let N_y := (hstab_pt y).choose
    let K := max N_y M'
    have h1 : g y = (seq K).1 y := ((hstab_pt y).choose_spec K (le_max_left _ _)).symm
    have h2 : (seq K).1 y = (seq N).1 y := hN K (le_trans hM' (le_max_right _ _)) y hyW
    have h3 : (seq M').1 y = (seq N).1 y := hN M' hM' y hyW
    rw [h1, h2, h3]
  have hg_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g := by
    intro x
    obtain ⟨N, hN⟩ := hg_ev x
    exact ((seq N).2.1 x).congr_of_eventuallyEq (hN N le_rfl)
  have hg_morse : IsMorse n g := by
    intro x _ hcrit_g
    obtain ⟨N, hN⟩ := hg_ev x
    by_cases hxV : x ∈ closure V
    · have hev := hN N le_rfl
      rw [isNondegenerateCrit_congr_of_eventuallyEq hev]
      rw [isCriticalPt_congr_of_eventuallyEq hev] at hcrit_g
      exact (seq N).2.2.2 x (Or.inl hxV) hcrit_g
    · have hxS : x ∈ S := fun hxV' => hxV (subset_closure hxV')
      obtain ⟨k₀, hxk₀⟩ := Set.mem_iUnion.mp (hS_cov_Bnat hxS)
      let M' := max N (k₀ + 1)
      have hev := hN M' (le_max_left _ _)
      rw [isNondegenerateCrit_congr_of_eventuallyEq hev]
      rw [isCriticalPt_congr_of_eventuallyEq hev] at hcrit_g
      have hx_mem : x ∈ closure V ∪ ⋃ j < M', B_nat j :=
        Or.inr (Set.mem_iUnion.mpr ⟨k₀, Set.mem_iUnion.mpr
          ⟨lt_of_lt_of_le (Nat.lt_succ_self k₀) (le_max_right _ _), hxk₀⟩⟩)
      exact (seq M').2.2.2 x hx_mem hcrit_g
  have hg_eq_C : EqOn g f C := by
    intro x hxC
    exact (seq (hstab_pt x).choose).2.2.1 hxC
  have hg_close : ∀ x : M, |g x - f x| < ε x := by
    intro x
    have htelesc : ∀ m : ℕ, |(seq m).1 x - f x| ≤
        ∑ k ∈ Finset.range m, ε x / (2 : ℝ) ^ (k + 2) := by
      intro m
      induction m with
      | zero =>
        change |f x - f x| ≤ 0
        simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        calc |(seq (m + 1)).1 x - f x|
            = |((seq (m + 1)).1 x - (seq m).1 x) + ((seq m).1 x - f x)| := by ring_nf
          _ ≤ |(seq (m + 1)).1 x - (seq m).1 x| + |(seq m).1 x - f x| := abs_add_le _ _
          _ ≤ ε x / (2 : ℝ) ^ (m + 2) + ∑ k ∈ Finset.range m, ε x / (2 : ℝ) ^ (k + 2) :=
              add_le_add (hseq_close m x) ih
          _ = ∑ k ∈ Finset.range m, ε x / (2 : ℝ) ^ (k + 2) + ε x / (2 : ℝ) ^ (m + 2) :=
              add_comm _ _
    let N := (hstab_pt x).choose
    have hsum_eq : ∑ k ∈ Finset.range N, ε x / (2 : ℝ) ^ (k + 2) =
        ε x * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    calc |g x - f x|
        = |(seq N).1 x - f x| := rfl
      _ ≤ ∑ k ∈ Finset.range N, ε x / (2 : ℝ) ^ (k + 2) := htelesc N
      _ = ε x * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2) := hsum_eq
      _ < ε x * (1 / 2) := mul_lt_mul_of_pos_left (sum_half_pow_add_two_lt N) (hε_pos x)
      _ < ε x := by linarith [hε_pos x]
  exact ⟨g, hg_sm, hg_morse, hg_eq_C, hg_close⟩

/-- Convenience version of `exists_morse_approx_manifold` for a constant precision `ε > 0` and a
closed neighborhood `N` of `C` on which `f` is Morse. -/
theorem exists_morse_approx_manifold_const {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    {C N : Set M} (hC : IsClosed C) (hCN : C ⊆ interior N) (hf_morse : IsManifoldMorseOn n f N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → ℝ, ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g ∧
      IsMorse n g ∧ EqOn g f C ∧ ∀ x, |g x - f x| < ε :=
  exists_morse_approx_manifold hf hC isOpen_interior hCN (hf_morse.mono interior_subset)
    (ε := fun _ => ε) continuous_const (fun _ => hε)

/-- **Distinct critical values for Morse functions**:
Given a `C^∞` Morse function `f : M → ℝ` on a Hausdorff second-countable smooth manifold `M`
and `δ > 0`, there exists a `C^∞` Morse function `g : M → ℝ` with the exact same critical set as
`f`, satisfying `∀ x, |g x - f x| < δ`, and injective on its critical set. -/
theorem exists_morse_distinct_critical_values {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f) (hmorse : IsMorse n f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : M → ℝ, ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g ∧
      IsMorse n g ∧
      {x : M | IsCriticalPt n g x} = {x : M | IsCriticalPt n f x} ∧
      (∀ x, |g x - f x| < δ) ∧
      Set.InjOn g {x : M | IsCriticalPt n g x} := by
  classical
  have : LocallyCompactSpace (Euc n) := (𝓘(ℝ, Euc n)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc n) M
  let Crit : Set M := {x : M | IsCriticalPt n f x}
  have hCrit_cnt : Crit.Countable :=
    criticalPoints_countable_of_isMorse (hf.of_le (by norm_num)) hmorse
  have : Countable Crit := hCrit_cnt.to_subtype
  obtain ⟨enc, henc_inj⟩ := exists_injective_nat Crit
  let K : CompactExhaustion M := CompactExhaustion.choice M
  have hmem_int : ∀ x : M, ∃ m : ℕ, x ∈ interior (K m) := fun x => by
    obtain ⟨m, hm⟩ := K.exists_mem x
    exact ⟨m + 1, K.subset_interior_succ m hm⟩
  let shell : M → ℕ := fun x => Nat.find (hmem_int x)
  have hshell_mem : ∀ x : M, x ∈ interior (K (shell x)) := fun x => Nat.find_spec (hmem_int x)
  have hshell_out : ∀ x : M, 2 ≤ shell x → x ∉ K (shell x - 2) := by
    intro x h2 hxK
    have hlt : shell x - 1 < shell x := by omega
    have hsub : K (shell x - 2) ⊆ interior (K (shell x - 1)) := by
      have heq : shell x - 2 + 1 = shell x - 1 := by omega
      rw [← heq]
      exact K.subset_interior_succ (shell x - 2)
    exact Nat.find_min (hmem_int x) hlt (hsub hxK)
  let pt : ℕ → Option Crit := fun k =>
    if h : ∃ p : Crit, enc p = k then some h.choose else none
  have hpt_enc : ∀ p : Crit, pt (enc p) = some p := fun p => by
    have hex : ∃ q : Crit, enc q = enc p := ⟨p, rfl⟩
    have hch : hex.choose = p := henc_inj hex.choose_spec
    dsimp [pt]
    simp only [hex, ↓reduceDIte, hch]
  have hpt_eq_some_iff : ∀ k p, pt k = some p ↔ enc p = k := by
    intro k p
    constructor
    · intro hk
      dsimp [pt] at hk
      split_ifs at hk with hex
      · have hch : hex.choose = p := Option.some.inj hk
        rw [← hch]
        exact hex.choose_spec
    · rintro rfl
      exact hpt_enc p
  let Entry := Option (Σ p : Crit, SmoothBumpFunction (𝓘(ℝ, Euc n)) p.1)
  let suppOf : Entry → Set M := fun e =>
    match e with
    | none => ∅
    | some ⟨_, χ⟩ => tsupport χ
  have hsuppOf_closed : ∀ e : Entry, IsClosed (suppOf e) := fun e => by
    cases e with
    | none => exact isClosed_empty
    | some s => exact isClosed_closure
  let Valid (k : ℕ) (e : Entry) : Prop :=
    match pt k, e with
    | none, none => True
    | some p, some ⟨q, χ⟩ =>
      q = p ∧
      tsupport χ ⊆ interior (K (shell p.1)) ∧
      (2 ≤ shell p.1 → tsupport χ ⊆ (K (shell p.1 - 2))ᶜ) ∧
      tsupport χ ∩ Crit = {p.1}
    | _, _ => False
  let Prefix (m : ℕ) :=
    { arr : Fin m → Entry //
      (∀ j : Fin m, Valid j.1 (arr j)) ∧
      ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (suppOf (arr j₁)) (suppOf (arr j₂)) }
  have hextend : ∀ (m : ℕ) (P : Prefix m),
      ∃ e : Entry, Valid m e ∧ ∀ j : Fin m, Disjoint (suppOf e) (suppOf (P.1 j)) := by
    intro m P
    cases hm : pt m with
    | none =>
      refine ⟨none, ?_, fun j => Set.empty_disjoint _⟩
      simp [Valid, hm]
    | some p =>
      obtain ⟨Vp, hVp_open, hpVp, hVp_eq⟩ :=
        criticalPoints_discrete_of_isMorse (hf.of_le (by norm_num)) hmorse p.1 p.2
      let Wshell : Set M := interior (K (shell p.1)) ∩
        if 2 ≤ shell p.1 then (K (shell p.1 - 2))ᶜ else Set.univ
      have hWshell_open : IsOpen Wshell := by
        refine isOpen_interior.inter ?_
        split_ifs
        · exact (K.isCompact _).isClosed.isOpen_compl
        · exact isOpen_univ
      have hp_Wshell : p.1 ∈ Wshell := by
        refine ⟨hshell_mem p.1, ?_⟩
        split_ifs with h2
        · exact hshell_out p.1 h2
        · trivial
      let PrevUnion : Set M := ⋃ j : Fin m, suppOf (P.1 j)
      have hPrev_closed : IsClosed PrevUnion :=
        isClosed_iUnion_of_finite fun j => hsuppOf_closed (P.1 j)
      have hp_not_prev : p.1 ∉ PrevUnion := by
        simp only [PrevUnion, Set.mem_iUnion, not_exists]
        intro j hpj
        have hvj := P.2.1 j
        cases hj : pt j.1 with
        | none =>
          cases he : P.1 j with
          | none => simp [suppOf, he] at hpj
          | some _ => simp [Valid, hj, he] at hvj
        | some q =>
          cases he : P.1 j with
          | none => simp [Valid, hj, he] at hvj
          | some s =>
            rcases s with ⟨q', χ⟩
            simp only [Valid, hj, he] at hvj
            rcases hvj with ⟨rfl, _, _, hq_crit⟩
            have hp_ts : p.1 ∈ tsupport χ := by simpa [suppOf, he] using hpj
            have hp_eq_q : p.1 = q'.1 := by
              have hmem : p.1 ∈ tsupport χ ∩ Crit := ⟨hp_ts, p.2⟩
              rwa [hq_crit, Set.mem_singleton_iff] at hmem
            have hpq : q' = p := Subtype.ext hp_eq_q.symm
            have hjm : j.1 = m := by
              rw [← (hpt_eq_some_iff j.1 q').mp hj, hpq, (hpt_eq_some_iff m p).mp hm]
            exact Nat.ne_of_lt j.2 hjm
      let W : Set M := Vp ∩ Wshell ∩ PrevUnionᶜ
      have hW_nhds : W ∈ 𝓝 p.1 :=
        ((hVp_open.inter hWshell_open).inter hPrev_closed.isOpen_compl).mem_nhds
          ⟨⟨hpVp, hp_Wshell⟩, hp_not_prev⟩
      obtain ⟨χ, -, hχ_sub⟩ :=
        (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, Euc n)) p.1).mem_iff.mp hW_nhds
      have hχ_crit : tsupport χ ∩ Crit = {p.1} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hzts, hzC⟩
          have : z ∈ Vp ∩ Crit := ⟨(hχ_sub hzts).1.1, hzC⟩
          rwa [hVp_eq, Set.mem_singleton_iff] at this
        · rintro rfl
          exact ⟨subset_closure χ.c_mem_support, p.2⟩
      refine ⟨some ⟨p, χ⟩, ?_, fun j => ?_⟩
      · simp only [Valid, hm, true_and]
        refine ⟨fun z hz => (hχ_sub hz).1.2.1, fun h2 z hz => ?_, hχ_crit⟩
        simpa [h2] using (hχ_sub hz).1.2.2
      · rw [Set.disjoint_left]
        intro z hz1 hz2
        exact (hχ_sub hz1).2 (Set.mem_iUnion.mpr ⟨j, hz2⟩)
  let snocPrefix (m : ℕ) (P : Prefix m) : Prefix (m + 1) :=
    let e := (hextend m P).choose
    let he := (hextend m P).choose_spec
    ⟨fun j => if h : j.1 < m then P.1 ⟨j.1, h⟩ else e,
     ⟨fun j => by
        by_cases hj : j.1 < m
        · simp only [hj, ↓reduceDIte]; exact P.2.1 ⟨j.1, hj⟩
        · have hjm : j.1 = m := by omega
          simp only [hj, ↓reduceDIte]
          rw [hjm]
          exact he.1,
      fun j₁ j₂ hne => by
        by_cases h₁ : j₁.1 < m <;> by_cases h₂ : j₂.1 < m
        · simp only [h₁, h₂, ↓reduceDIte]
          exact P.2.2 ⟨j₁.1, h₁⟩ ⟨j₂.1, h₂⟩ fun h => hne (Fin.ext (Fin.mk.inj h))
        · simp only [h₁, h₂, ↓reduceDIte]
          exact (he.2 ⟨j₁.1, h₁⟩).symm
        · simp only [h₁, h₂, ↓reduceDIte]
          exact he.2 ⟨j₂.1, h₂⟩
        · exact (hne (Fin.ext (by omega))).elim⟩⟩
  let pref : (m : ℕ) → Prefix m :=
    Nat.rec ⟨fun j => j.elim0, ⟨fun j => j.elim0, fun j => j.elim0⟩⟩ snocPrefix
  have hpref_agree : ∀ {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (j : Fin m₁),
      (pref m₂).1 ⟨j.1, lt_of_lt_of_le j.2 hle⟩ = (pref m₁).1 j := by
    intro m₁ m₂ hle
    induction m₂, hle using Nat.le_induction with
    | base => intro j; rfl
    | succ m hm ih =>
      intro j
      change (snocPrefix m (pref m)).1 ⟨j.1, _⟩ = _
      have hjlt : j.1 < m := lt_of_lt_of_le j.2 hm
      simp only [snocPrefix, hjlt, ↓reduceDIte]
      exact ih j
  let entry : ℕ → Entry := fun k => (pref (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩
  have hentry_valid : ∀ k, Valid k (entry k) := fun k =>
    (pref (k + 1)).2.1 ⟨k, Nat.lt_succ_self k⟩
  let T : ℕ → Set M := fun k => suppOf (entry k)
  have hT_closed : ∀ k, IsClosed (T k) := fun k => hsuppOf_closed (entry k)
  have hT_disj : Pairwise (fun j k => Disjoint (T j) (T k)) := by
    intro j k hne
    let m := max j k + 1
    have hj : j < m := by omega
    have hk : k < m := by omega
    have h1 : entry j = (pref m).1 ⟨j, hj⟩ :=
      (hpref_agree (by omega : j + 1 ≤ m) ⟨j, Nat.lt_succ_self j⟩).symm
    have h2 : entry k = (pref m).1 ⟨k, hk⟩ :=
      (hpref_agree (by omega : k + 1 ≤ m) ⟨k, Nat.lt_succ_self k⟩).symm
    simp only [T, h1, h2]
    exact (pref m).2.2 ⟨j, hj⟩ ⟨k, hk⟩ (fun h => hne (Fin.mk.inj h))
  have hT_locfin : LocallyFinite T := by
    intro x
    obtain ⟨r, hr⟩ := hmem_int x
    refine ⟨interior (K r), isOpen_interior.mem_nhds hr, ?_⟩
    have hfin_crit : (K (r + 1) ∩ Crit).Finite :=
      criticalPoints_inter_compact_finite (hf.of_le (by norm_num)) (K.isCompact (r + 1))
        (hmorse.mono (subset_univ _))
    let S_idx : Set ℕ := enc '' {p : Crit | p.1 ∈ K (r + 1)}
    have hS_idx_fin : S_idx.Finite := by
      refine ((hfin_crit.preimage Subtype.val_injective.injOn).image enc).subset ?_
      rintro _ ⟨p, hpK, rfl⟩
      exact ⟨p, ⟨hpK, p.2⟩, rfl⟩
    refine hS_idx_fin.subset ?_
    rintro k ⟨y, hyTk, hyKr⟩
    have hvk := hentry_valid k
    cases hk : pt k with
    | none =>
      cases he : entry k with
      | none => simp [T, suppOf, he] at hyTk
      | some _ => simp [Valid, hk, he] at hvk
    | some p =>
      cases he : entry k with
      | none => simp [Valid, hk, he] at hvk
      | some s =>
        rcases s with ⟨q, χ⟩
        simp only [Valid, hk, he] at hvk
        rcases hvk with ⟨rfl, _, hshell2, _⟩
        have hy_ts : y ∈ tsupport χ := by simpa [T, suppOf, he] using hyTk
        have hp_shell_le : shell q.1 ≤ r + 1 := by
          by_contra hgt
          push Not at hgt
          have h2 : 2 ≤ shell q.1 := by omega
          exact hshell2 h2 hy_ts (K.subset (by omega) (interior_subset hyKr))
        have hpK : q.1 ∈ K (r + 1) :=
          K.subset hp_shell_le (interior_subset (hshell_mem q.1))
        exact ⟨q, hpK, (hpt_eq_some_iff k q).mp hk⟩
  have hradius_gen : ∀ (p : Crit) (χ : SmoothBumpFunction (𝓘(ℝ, Euc n)) p.1),
      tsupport χ ∩ Crit = {p.1} →
      ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧
        ∀ c : ℝ, |c| < r →
          ∀ x ∈ tsupport χ,
            (IsCriticalPt n (fun z => f z + c * χ z) x ↔ x = p.1) ∧
            (x = p.1 → IsNondegenerateCrit n (fun z => f z + c * χ z) x) := by
    intro p χ hχ_crit
    let e := chartAt (Euc n) p.1
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas p.1
    let O_k : Set M := interior {z : M | χ z = 1}
    let A_k : Set M := tsupport χ \ O_k
    have hAk_comp : IsCompact A_k := χ.hasCompactSupport.diff isOpen_interior
    have hAk_src : A_k ⊆ e.source := Set.sdiff_subset.trans χ.tsupport_subset_chartAt_source
    have hAk_img_comp : IsCompact (e '' A_k) :=
      hAk_comp.image_of_continuousOn (e.continuousOn.mono hAk_src)
    have hAk_img_sub : e '' A_k ⊆ e.target := by
      rintro _ ⟨z, hz, rfl⟩
      exact e.map_source (hAk_src hz)
    have hf_cd : ContDiffOn ℝ 1 (f ∘ e.symm) e.target :=
      contDiffOn_comp_chart_symm (by norm_num) he (hf.of_le (by norm_num))
    have hχ_cd : ContDiffOn ℝ 1 (χ ∘ e.symm) e.target :=
      contDiffOn_comp_chart_symm (by norm_num) he (χ.contMDiff.of_le (by norm_num))
    have hdf_cont : ContinuousOn (fun y => ‖fderiv ℝ (f ∘ e.symm) y‖) (e '' A_k) :=
      ((hf_cd.fderiv_of_isOpen e.open_target (m := 0) (by norm_num)).continuousOn.norm).mono
        hAk_img_sub
    have hdχ_cont : ContinuousOn (fun y => ‖fderiv ℝ (χ ∘ e.symm) y‖) (e '' A_k) :=
      ((hχ_cd.fderiv_of_isOpen e.open_target (m := 0) (by norm_num)).continuousOn.norm).mono
        hAk_img_sub
    have hbounds : ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧
        ∀ y ∈ e '' A_k, α ≤ ‖fderiv ℝ (f ∘ e.symm) y‖ ∧ ‖fderiv ℝ (χ ∘ e.symm) y‖ ≤ β := by
      by_cases hne : (e '' A_k).Nonempty
      · obtain ⟨y₀, hy₀, hy₀_min⟩ := hAk_img_comp.exists_isMinOn hne hdf_cont
        obtain ⟨β₀, hβ₀⟩ := hAk_img_comp.exists_bound_of_continuousOn hdχ_cont
        have hα_pos : 0 < ‖fderiv ℝ (f ∘ e.symm) y₀‖ := by
          rcases hy₀ with ⟨z₀, hz₀A, rfl⟩
          rw [norm_pos_iff]
          intro h0
          have hz₀_crit : IsCriticalPt n f z₀ :=
            (isCriticalPt_iff_chart he (hAk_src hz₀A) ((hf z₀).of_le (by norm_num))).mpr h0
          have hz₀_eq : z₀ = p.1 := by
            have hmem : z₀ ∈ tsupport χ ∩ Crit := ⟨hz₀A.1, hz₀_crit⟩
            rwa [hχ_crit, Set.mem_singleton_iff] at hmem
          subst hz₀_eq
          exact hz₀A.2 (mem_interior_iff_mem_nhds.mpr χ.eventuallyEq_one)
        refine ⟨‖fderiv ℝ (f ∘ e.symm) y₀‖, max β₀ 0, hα_pos, le_max_right _ _, fun y hy => ?_⟩
        refine ⟨hy₀_min hy, ?_⟩
        have h1 : ‖‖fderiv ℝ (χ ∘ e.symm) y‖‖ ≤ β₀ := hβ₀ y hy
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, 0, zero_lt_one, le_rfl, fun y hy => by rw [hne] at hy; exact hy.elim⟩
    obtain ⟨α, β, hα_pos, hβ_nn, hαβ⟩ := hbounds
    let r : ℝ := min δ (α / (β + 1))
    have hr_pos : 0 < r := lt_min hδ (div_pos hα_pos (by linarith))
    refine ⟨r, hr_pos, min_le_left _ _, fun c hc x hxts => ?_⟩
    have hgc_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (fun z => f z + c * χ z) :=
      hf.add (contMDiff_const.mul χ.contMDiff)
    have hconst_O : ∀ z ∈ O_k, (fun w => f w + c * χ w) =ᶠ[𝓝 z] (fun w => f w + c) := by
      intro z hzO
      filter_upwards [isOpen_interior.mem_nhds hzO] with w hw
      have h1 : χ w = 1 := interior_subset (s := {u : M | χ u = 1}) hw
      simp [h1]
    have hadd_crit : ∀ z : M, IsCriticalPt n (fun w => f w + c) z ↔ IsCriticalPt n f z := by
      intro z
      have hadd_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (fun w => f w + c) :=
        hf.add contMDiff_const
      have h1 := isCriticalPt_iff_localRep (hadd_sm.mdifferentiable (by norm_num) z)
      have h2 := isCriticalPt_iff_localRep (hf.mdifferentiable (by norm_num) z)
      rw [h1, h2]
      have hloc : localRep n (fun w => f w + c) z = fun y => localRep n f z y + c := rfl
      rw [hloc, fderiv_add_const]
    have hadd_nd : ∀ z : M,
        IsNondegenerateCrit n (fun w => f w + c) z ↔ IsNondegenerateCrit n f z := by
      intro z
      unfold IsNondegenerateCrit
      rw [hadd_crit]
      have hloc : localRep n (fun w => f w + c) z = fun y => localRep n f z y + c := rfl
      have hfd : fderiv ℝ (localRep n (fun w => f w + c) z) = fderiv ℝ (localRep n f z) := by
        ext y v
        rw [hloc, fderiv_add_const]
      rw [hfd]
    constructor
    · by_cases hxO : x ∈ O_k
      · rw [isCriticalPt_congr_of_eventuallyEq (hconst_O x hxO), hadd_crit]
        constructor
        · intro hxC
          have hmem : x ∈ tsupport χ ∩ Crit := ⟨hxts, hxC⟩
          rwa [hχ_crit, Set.mem_singleton_iff] at hmem
        · rintro rfl
          exact p.2
      · have hxA : x ∈ A_k := ⟨hxts, hxO⟩
        have hx_ne : x ≠ p.1 := by
          rintro rfl
          exact hxO (mem_interior_iff_mem_nhds.mpr χ.eventuallyEq_one)
        have hnot_crit : ¬ IsCriticalPt n (fun z => f z + c * χ z) x := by
          intro hcrit
          have hx_src : x ∈ e.source := hAk_src hxA
          have h0 : fderiv ℝ ((fun z => f z + c * χ z) ∘ e.symm) (e x) = 0 :=
            (isCriticalPt_iff_chart he hx_src ((hgc_sm x).of_le (by norm_num))).mp hcrit
          have hex_tgt : e x ∈ e.target := e.map_source hx_src
          have hd_f : HasFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e x)) (e x) :=
            ((hf_cd.contDiffAt (e.open_target.mem_nhds hex_tgt)).differentiableAt
              one_ne_zero).hasFDerivAt
          have hd_χ : HasFDerivAt (χ ∘ e.symm) (fderiv ℝ (χ ∘ e.symm) (e x)) (e x) :=
            ((hχ_cd.contDiffAt (e.open_target.mem_nhds hex_tgt)).differentiableAt
              one_ne_zero).hasFDerivAt
          have hsum_fd : fderiv ℝ ((fun z => f z + c * χ z) ∘ e.symm) (e x) =
              fderiv ℝ (f ∘ e.symm) (e x) + c • fderiv ℝ (χ ∘ e.symm) (e x) := by
            have hfun : (fun z => f z + c * χ z) ∘ e.symm =
                fun y => (f ∘ e.symm) y + c • (χ ∘ e.symm) y := by
              ext y; simp [smul_eq_mul]
            rw [hfun]
            exact (hd_f.fun_add (hd_χ.const_smul c)).fderiv
          rw [hsum_fd] at h0
          have heq_neg : fderiv ℝ (f ∘ e.symm) (e x) = -(c • fderiv ℝ (χ ∘ e.symm) (e x)) :=
            eq_neg_of_add_eq_zero_left h0
          have hnorm_eq : ‖fderiv ℝ (f ∘ e.symm) (e x)‖ = |c| * ‖fderiv ℝ (χ ∘ e.symm) (e x)‖ := by
            rw [heq_neg, norm_neg, norm_smul, Real.norm_eq_abs]
          obtain ⟨hα_le, hβ_ge⟩ := hαβ (e x) ⟨x, hxA, rfl⟩
          have hc_lt : |c| < α / (β + 1) := lt_of_lt_of_le hc (min_le_right _ _)
          have hprod_lt : |c| * ‖fderiv ℝ (χ ∘ e.symm) (e x)‖ < α := by
            calc |c| * ‖fderiv ℝ (χ ∘ e.symm) (e x)‖
                ≤ |c| * β := mul_le_mul_of_nonneg_left hβ_ge (abs_nonneg c)
              _ ≤ |c| * (β + 1) := by nlinarith [abs_nonneg c]
              _ < (α / (β + 1)) * (β + 1) := mul_lt_mul_of_pos_right hc_lt (by linarith)
              _ = α := div_mul_cancel₀ α (by linarith)
          linarith
        exact ⟨fun h => (hnot_crit h).elim, fun h => (hx_ne h).elim⟩
    · rintro rfl
      have hpO : p.1 ∈ O_k := mem_interior_iff_mem_nhds.mpr χ.eventuallyEq_one
      rw [isNondegenerateCrit_congr_of_eventuallyEq (hconst_O p.1 hpO), hadd_nd]
      exact hmorse p.1 (mem_univ p.1) p.2
  have hr_exists : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧
      ∀ (p : Crit) (χ : SmoothBumpFunction (𝓘(ℝ, Euc n)) p.1),
        entry k = some ⟨p, χ⟩ →
        ∀ c : ℝ, |c| < r →
          ∀ x ∈ tsupport χ,
            (IsCriticalPt n (fun z => f z + c * χ z) x ↔ x = p.1) ∧
            (x = p.1 → IsNondegenerateCrit n (fun z => f z + c * χ z) x) := by
    intro k
    have hvk := hentry_valid k
    cases he : entry k with
    | none =>
      exact ⟨δ, hδ, le_rfl, fun _ _ h => by cases h⟩
    | some s =>
      rcases s with ⟨p, χ⟩
      cases hk : pt k with
      | none => simp [Valid, hk, he] at hvk
      | some q =>
        simp only [Valid, hk, he] at hvk
        rcases hvk with ⟨rfl, _, _, hχ_crit⟩
        obtain ⟨r, hr_pos, hr_le, hr_spec⟩ := hradius_gen p χ hχ_crit
        refine ⟨r, hr_pos, hr_le, fun p' χ' heq => ?_⟩
        have hs : (⟨p', χ'⟩ : Σ q : Crit, SmoothBumpFunction (𝓘(ℝ, Euc n)) q.1) = ⟨p, χ⟩ :=
          Option.some.inj heq.symm
        cases hs
        exact hr_spec
  choose rVal hrVal_pos hrVal_le hrVal_spec using hr_exists
  let ValPrefix (m : ℕ) :=
    { c : Fin m → ℝ //
      (∀ j : Fin m, |c j| < rVal j.1) ∧
      ∀ (j₁ j₂ : Fin m) (p₁ p₂ : Crit), pt j₁.1 = some p₁ → pt j₂.1 = some p₂ →
        j₁ ≠ j₂ → f p₁.1 + c j₁ ≠ f p₂.1 + c j₂ }
  have hval_step : ∀ (m : ℕ) (vp : ValPrefix m),
      ∃ cm : ℝ, |cm| < rVal m ∧
        ∀ (j : Fin m) (p q : Crit), pt m = some p → pt j.1 = some q →
          f p.1 + cm ≠ f q.1 + vp.1 j := by
    intro m vp
    cases hm : pt m with
    | none =>
      exact ⟨0, by simpa using hrVal_pos m, fun _ _ _ h _ => by cases h⟩
    | some p =>
      let forbidden : Set ℝ := Set.range fun j : Fin m =>
        match pt j.1 with
        | none => 0
        | some q => f q.1 + vp.1 j
      have hforb_fin : forbidden.Finite := Set.finite_range _
      have hIoo_inf : (Set.Ioo (f p.1 - rVal m) (f p.1 + rVal m)).Infinite :=
        Set.Ioo_infinite (by linarith [hrVal_pos m])
      obtain ⟨v, hv_Ioo, hv_not⟩ := (hIoo_inf.sdiff hforb_fin).nonempty
      refine ⟨v - f p.1, ?_, ?_⟩
      · rw [abs_lt]
        exact ⟨by linarith [hv_Ioo.1], by linarith [hv_Ioo.2]⟩
      · intro j p' q hp' hq heq
        have hp_eq : p' = p := Option.some.inj hp'.symm
        subst hp_eq
        apply hv_not
        refine ⟨j, ?_⟩
        simp only [hq]
        linarith
  let snocVal (m : ℕ) (vp : ValPrefix m) : ValPrefix (m + 1) :=
    let cm := (hval_step m vp).choose
    let hcm := (hval_step m vp).choose_spec
    ⟨fun j => if h : j.1 < m then vp.1 ⟨j.1, h⟩ else cm,
     ⟨fun j => by
        by_cases hj : j.1 < m
        · simp only [hj, ↓reduceDIte]; exact vp.2.1 ⟨j.1, hj⟩
        · have hjm : j.1 = m := by omega
          simp only [hj, ↓reduceDIte]
          rw [hjm]
          exact hcm.1,
      fun j₁ j₂ p₁ p₂ hp₁ hp₂ hne => by
        by_cases h₁ : j₁.1 < m <;> by_cases h₂ : j₂.1 < m
        · simp only [h₁, h₂, ↓reduceDIte]
          exact vp.2.2 ⟨j₁.1, h₁⟩ ⟨j₂.1, h₂⟩ p₁ p₂ hp₁ hp₂
            (fun h => hne (Fin.ext (Fin.mk.inj h)))
        · have hj₂ : j₂.1 = m := by omega
          simp only [h₁, h₂, ↓reduceDIte]
          exact (hcm.2 ⟨j₁.1, h₁⟩ p₂ p₁ (hj₂ ▸ hp₂) hp₁).symm
        · have hj₁ : j₁.1 = m := by omega
          simp only [h₁, h₂, ↓reduceDIte]
          exact hcm.2 ⟨j₂.1, h₂⟩ p₁ p₂ (hj₁ ▸ hp₁) hp₂
        · exact (hne (Fin.ext (by omega))).elim⟩⟩
  let valPref : (m : ℕ) → ValPrefix m :=
    Nat.rec ⟨fun j => j.elim0, ⟨fun j => j.elim0, fun j => j.elim0⟩⟩ snocVal
  have hvalPref_agree : ∀ {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (j : Fin m₁),
      (valPref m₂).1 ⟨j.1, lt_of_lt_of_le j.2 hle⟩ = (valPref m₁).1 j := by
    intro m₁ m₂ hle
    induction m₂, hle using Nat.le_induction with
    | base => intro j; rfl
    | succ m hm ih =>
      intro j
      change (snocVal m (valPref m)).1 ⟨j.1, _⟩ = _
      have hjlt : j.1 < m := lt_of_lt_of_le j.2 hm
      simp only [snocVal, hjlt, ↓reduceDIte]
      exact ih j
  let cScalar : ℕ → ℝ := fun k => (valPref (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩
  have hcScalar_lt : ∀ k, |cScalar k| < rVal k := fun k =>
    (valPref (k + 1)).2.1 ⟨k, Nat.lt_succ_self k⟩
  have hcScalar_distinct : ∀ {j k : ℕ} {p q : Crit},
      pt j = some p → pt k = some q → j ≠ k → f p.1 + cScalar j ≠ f q.1 + cScalar k := by
    intro j k p q hp hq hne
    let m := max j k + 1
    have hj : j < m := by omega
    have hk : k < m := by omega
    have h1 : cScalar j = (valPref m).1 ⟨j, hj⟩ :=
      (hvalPref_agree (by omega : j + 1 ≤ m) ⟨j, Nat.lt_succ_self j⟩).symm
    have h2 : cScalar k = (valPref m).1 ⟨k, hk⟩ :=
      (hvalPref_agree (by omega : k + 1 ≤ m) ⟨k, Nat.lt_succ_self k⟩).symm
    rw [h1, h2]
    exact (valPref m).2.2 ⟨j, hj⟩ ⟨k, hk⟩ p q hp hq (fun h => hne (Fin.mk.inj h))
  let term : ℕ → M → ℝ := fun k x =>
    match entry k with
    | none => 0
    | some ⟨_, χ⟩ => cScalar k * χ x
  have hterm_sm : ∀ k, ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (term k) := by
    intro k
    dsimp [term]
    cases he : entry k with
    | none => exact contMDiff_const
    | some s => exact contMDiff_const.mul s.2.contMDiff
  have hterm_supp : ∀ k, Function.support (term k) ⊆ T k := by
    intro k x hx
    dsimp [term] at hx
    cases he : entry k with
    | none =>
      rw [he] at hx
      simp at hx
    | some s =>
      rw [he] at hx
      have hχne : s.2 x ≠ 0 := right_ne_zero_of_mul hx
      have hmem : x ∈ tsupport s.2 := subset_closure hχne
      simpa [T, suppOf, he] using hmem
  have hterm_locfin : LocallyFinite (fun k => Function.support (term k)) :=
    hT_locfin.subset hterm_supp
  let g : M → ℝ := fun x => f x + ∑ᶠ k : ℕ, term k x
  have hg_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g :=
    hf.add (contMDiff_finsum hterm_sm hterm_locfin)
  have hg_ev_out : ∀ x, (∀ k, x ∉ T k) → g =ᶠ[𝓝 x] f := by
    intro x hx
    have hcl : IsClosed (⋃ k : ℕ, T k) := hT_locfin.isClosed_iUnion hT_closed
    have hx_compl : x ∈ (⋃ k : ℕ, T k)ᶜ := by simpa using hx
    filter_upwards [hcl.isOpen_compl.mem_nhds hx_compl] with y hy
    have hzero : ∀ k, term k y = 0 := fun k => by
      by_contra hne
      exact hy (Set.mem_iUnion.mpr ⟨k, hterm_supp k hne⟩)
    simp [g, hzero]
  have hg_ev_in : ∀ k x, x ∈ T k → g =ᶠ[𝓝 x] fun z => f z + term k z := by
    intro k x hx
    let Other : Set M := ⋃ (j : ℕ), if j = k then ∅ else T j
    have hOther_locfin : LocallyFinite (fun j : ℕ => if j = k then (∅ : Set M) else T j) :=
      hT_locfin.subset fun j => by split_ifs <;> simp
    have hOther_closed : IsClosed Other :=
      hOther_locfin.isClosed_iUnion fun j => by split_ifs; exact isClosed_empty; exact hT_closed j
    have hx_not : x ∉ Other := by
      simp only [Other, Set.mem_iUnion, not_exists]
      intro j
      split_ifs with hjk
      · exact Set.notMem_empty x
      · exact Set.disjoint_left.mp (hT_disj (Ne.symm hjk)) hx
    filter_upwards [hOther_closed.isOpen_compl.mem_nhds hx_not] with y hy
    have hzero : ∀ j, j ≠ k → term j y = 0 := fun j hjk => by
      by_contra hne
      apply hy
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      simp [hjk, hterm_supp j hne]
    have hsum : ∑ᶠ j : ℕ, term j y = term k y := finsum_eq_single (fun j => term j y) k hzero
    simp [g, hsum]
  have hg_close : ∀ x : M, |g x - f x| < δ := by
    intro x
    by_cases hx : ∃ k, x ∈ T k
    · obtain ⟨k, hxk⟩ := hx
      have heq : g x = f x + term k x := (hg_ev_in k x hxk).eq_of_nhds
      rw [heq, add_sub_cancel_left]
      cases he : entry k with
      | none =>
        simpa [term, he] using hδ
      | some s =>
        simp only [term, he]
        rw [abs_mul, abs_of_nonneg s.2.nonneg]
        calc |cScalar k| * s.2 x
            ≤ |cScalar k| * 1 := mul_le_mul_of_nonneg_left s.2.le_one (abs_nonneg _)
          _ = |cScalar k| := mul_one _
          _ < rVal k := hcScalar_lt k
          _ ≤ δ := hrVal_le k
    · push Not at hx
      have heq : g x = f x := (hg_ev_out x hx).eq_of_nhds
      simpa [heq] using hδ
  have hcrit_eq : {x : M | IsCriticalPt n g x} = Crit := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases hx : ∃ k, x ∈ T k
    · obtain ⟨k, hxk⟩ := hx
      rw [isCriticalPt_congr_of_eventuallyEq (hg_ev_in k x hxk)]
      have hvk := hentry_valid k
      cases he : entry k with
      | none =>
        simp [T, suppOf, he] at hxk
      | some s =>
        rcases s with ⟨p, χ⟩
        cases hk : pt k with
        | none => simp [Valid, hk, he] at hvk
        | some q =>
          simp only [Valid, hk, he] at hvk
          rcases hvk with ⟨rfl, _, _, hχ_crit⟩
          have hxts : x ∈ tsupport χ := by simpa [T, suppOf, he] using hxk
          have hterm_eq : (fun z => f z + term k z) = fun z => f z + cScalar k * χ z := by
            ext z; simp [term, he]
          rw [hterm_eq, (hrVal_spec k p χ he (cScalar k) (hcScalar_lt k) x hxts).1]
          constructor
          · rintro rfl; exact p.2
          · intro hxC
            have hmem : x ∈ tsupport χ ∩ Crit := ⟨hxts, hxC⟩
            rwa [hχ_crit, Set.mem_singleton_iff] at hmem
    · push Not at hx
      rw [isCriticalPt_congr_of_eventuallyEq (hg_ev_out x hx)]
      rfl
  have hcrit_entry : ∀ p : Crit, ∃ χ : SmoothBumpFunction (𝓘(ℝ, Euc n)) p.1,
      entry (enc p) = some ⟨p, χ⟩ := by
    intro p
    have hvk := hentry_valid (enc p)
    have hpk := hpt_enc p
    cases he : entry (enc p) with
    | none => simp [Valid, hpk, he] at hvk
    | some s =>
      rcases s with ⟨q, χ⟩
      simp only [Valid, hpk, he] at hvk
      rcases hvk with ⟨rfl, _, _, _⟩
      exact ⟨χ, rfl⟩
  have hg_morse : IsMorse n g := by
    intro x _ hcrit_g
    have hxC : x ∈ Crit := by rwa [← hcrit_eq]
    let p : Crit := ⟨x, hxC⟩
    obtain ⟨χ, he⟩ := hcrit_entry p
    have hxts : x ∈ tsupport χ := subset_closure χ.c_mem_support
    have hxk : x ∈ T (enc p) := by simpa [T, suppOf, he] using hxts
    rw [isNondegenerateCrit_congr_of_eventuallyEq (hg_ev_in (enc p) x hxk)]
    have hterm_eq : (fun z => f z + term (enc p) z) = fun z => f z + cScalar (enc p) * χ z := by
      ext z; simp [term, he]
    rw [hterm_eq]
    exact (hrVal_spec (enc p) p χ he (cScalar (enc p)) (hcScalar_lt (enc p)) x hxts).2 rfl
  have hg_inj : Set.InjOn g {x : M | IsCriticalPt n g x} := by
    rw [hcrit_eq]
    intro x hx y hy hgxy
    by_contra hne
    let p : Crit := ⟨x, hx⟩
    let q : Crit := ⟨y, hy⟩
    have hjk : enc p ≠ enc q := fun h => hne (congrArg Subtype.val (henc_inj h))
    obtain ⟨χp, hep⟩ := hcrit_entry p
    obtain ⟨χq, heq⟩ := hcrit_entry q
    have hxts : x ∈ tsupport χp := subset_closure χp.c_mem_support
    have hyts : y ∈ tsupport χq := subset_closure χq.c_mem_support
    have hxj : x ∈ T (enc p) := by simpa [T, suppOf, hep] using hxts
    have hyk : y ∈ T (enc q) := by simpa [T, suppOf, heq] using hyts
    have hgx : g x = f p.1 + cScalar (enc p) := by
      have h1 := (hg_ev_in (enc p) x hxj).eq_of_nhds
      simpa [term, hep, p, χp.eq_one] using h1
    have hgy : g y = f q.1 + cScalar (enc q) := by
      have h1 := (hg_ev_in (enc q) y hyk).eq_of_nhds
      simpa [term, heq, q, χq.eq_one] using h1
    exact hcScalar_distinct (hpt_enc p) (hpt_enc q) hjk (by rw [← hgx, ← hgy, hgxy])
  exact ⟨g, hg_sm, hg_morse, hcrit_eq, hg_close, hg_inj⟩

end GlobalMorseApproximation

/-! ## Part 4: Smooth Euclidean Gradient-Like Vector Field and Flow -/

section GradientLikeFlow

/-- Normalized negative gradient-like vector field `-(ρ x / ‖grad f x‖²) • grad f x`.
Note that in Lean `0 / 0 = 0`, so this automatically vanishes wherever `ρ x = 0`. -/
noncomputable def negNormGradField {n : ℕ} (f ρ : Euc n → ℝ) (x : Euc n) : Euc n :=
  -(ρ x / ‖eucGrad f x‖ ^ 2) • eucGrad f x

lemma negNormGradField_eq_zero_of_rho_zero {n : ℕ} {f ρ : Euc n → ℝ} {x : Euc n}
    (hρ : ρ x = 0) : negNormGradField f ρ x = 0 := by
  simp [negNormGradField, hρ]

lemma fderiv_negNormGradField {n : ℕ} {f ρ : Euc n → ℝ} {x : Euc n}
    (hne : fderiv ℝ f x ≠ 0) :
    fderiv ℝ f x (negNormGradField f ρ x) = -ρ x := by
  have hgnz : ‖eucGrad f x‖ ^ 2 ≠ 0 := by
    rw [← fderiv_eucGrad_eq_norm_sq]
    exact ((fderiv_eucGrad_pos_iff f x).mpr hne).ne'
  simp only [negNormGradField, map_smul, smul_eq_mul, fderiv_eucGrad_eq_norm_sq]
  rw [neg_mul, div_mul_cancel₀ _ hgnz]

/-- If `f` is `C²` on open `U ⊇ K` with no critical points on compact `K`, and `ρ` is `C¹` and
vanishes outside `K`, then `negNormGradField f ρ` is globally `C¹` on `Euc n`. -/
lemma contDiff_negNormGradField {n : ℕ} {U K : Set (Euc n)} {f ρ : Euc n → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hreg : ∀ x ∈ K, fderiv ℝ f x ≠ 0)
    (hρ : ContDiff ℝ 1 ρ) (hρ_van : ∀ x ∉ K, ρ x = 0) :
    ContDiff ℝ 1 (negNormGradField f ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hxK : x ∈ K
  · have hG_c1 : ContDiffOn ℝ 1 (eucGrad f) U := contDiffOn_eucGrad hU hf
    have hG_at : ContDiffAt ℝ 1 (eucGrad f) x := hG_c1.contDiffAt (hU.mem_nhds (hKU hxK))
    have hnorm_sq : ContDiffAt ℝ 1 (fun y => ‖eucGrad f y‖ ^ 2) x := by
      have heq : (fun y => ‖eucGrad f y‖ ^ 2) = fun y => inner ℝ (eucGrad f y) (eucGrad f y) := by
        ext y; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      exact hG_at.inner ℝ hG_at
    have hnz : ‖eucGrad f x‖ ^ 2 ≠ 0 := by
      rw [← fderiv_eucGrad_eq_norm_sq]
      exact ((fderiv_eucGrad_pos_iff f x).mpr (hreg x hxK)).ne'
    exact ((hρ.contDiffAt.div hnorm_sq hnz).neg).smul hG_at
  · have hev : negNormGradField f ρ =ᶠ[𝓝 x] fun _ => (0 : Euc n) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact negNormGradField_eq_zero_of_rho_zero (hρ_van y hy)
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- **Normalized Negative Gradient-Like `CompactVectorField` & Flow Theorem**:
For any `C²` function `f : Euc n → ℝ` on open `U ⊇ K` with no critical points on compact `K`,
and any `C¹` cutoff `ρ : Euc n → ℝ` supported in `K` (`∀ x ∉ K, ρ x = 0`),
the vector field `-(ρ x / ‖grad f x‖²) • grad f x` defines a `CompactVectorField n` whose global
flow `V.globalFlow 0`:
1. preserves `K`,
2. satisfies `d/dt f(Φ(t, x₀)) = -ρ(Φ(t, x₀))` for all `x₀ ∈ K` and `t ∈ ℝ`,
3. strictly decreases `f` at exact rate `-1` on `{ρ = 1}` (both instantaneously and along any
   time interval `[a, b]` on which the trajectory stays in `{ρ = 1}`). -/
theorem exists_negNormGrad_compactVectorField {n : ℕ} {U K : Set (Euc n)} {f ρ : Euc n → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hreg : ∀ x ∈ K, fderiv ℝ f x ≠ 0)
    (hρ : ContDiff ℝ 1 ρ) (hρ_van : ∀ x ∉ K, ρ x = 0) :
    ∃ V : CompactVectorField n,
      (∀ t x, V.V t x = negNormGradField f ρ x) ∧
      V.supp = K ∧
      (∀ x₀ ∈ K, ∀ t : ℝ, V.globalFlow 0 t x₀ ∈ K) ∧
      (∀ x₀ ∈ K, ∀ t : ℝ,
        HasDerivAt (fun s => f (V.globalFlow 0 s x₀)) (-ρ (V.globalFlow 0 t x₀)) t) ∧
      (∀ x₀ : Euc n, ∀ t : ℝ, ρ (V.globalFlow 0 t x₀) = 1 →
        HasDerivAt (fun s => f (V.globalFlow 0 s x₀)) (-1) t) ∧
      (∀ x₀ : Euc n, ∀ a b : ℝ, a ≤ b →
        (∀ t ∈ Icc a b, ρ (V.globalFlow 0 t x₀) = 1) →
        f (V.globalFlow 0 b x₀) - f (V.globalFlow 0 a x₀) = -(b - a)) := by
  have hW_c1 : ContDiff ℝ 1 (negNormGradField f ρ) :=
    contDiff_negNormGradField hU hf hK hKU hreg hρ hρ_van
  have hW_van : ∀ x ∉ K, negNormGradField f ρ x = 0 := fun x hx =>
    negNormGradField_eq_zero_of_rho_zero (hρ_van x hx)
  obtain ⟨L, hL⟩ := exists_lipschitzWith_of_contDiff_vanish_outside hW_c1 hK hW_van
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hW_c1.continuous.continuousOn
  let M : ℝ≥0 := Real.toNNReal (max B₀ 0)
  have hM : ∀ x : Euc n, ‖negNormGradField f ρ x‖ ≤ M := fun x => by
    rw [Real.coe_toNNReal _ (le_max_right B₀ 0)]
    by_cases hx : x ∈ K
    · exact (hB₀ x hx).trans (le_max_left B₀ 0)
    · rw [hW_van x hx, norm_zero]
      exact le_max_right B₀ 0
  let V : CompactVectorField n := {
    V := fun _ x => negNormGradField f ρ x
    K := L
    M := M
    supp := K
    isCompact_supp := hK
    continuous_time := fun _ => continuous_const
    lipschitz_space := fun _ => hL
    norm_le := fun _ x => hM x
    vanish_outside := fun _ x hx => hW_van x hx
  }
  have hK_inv : ∀ x₀ ∈ K, ∀ t : ℝ, V.globalFlow 0 t x₀ ∈ K := by
    intro x₀ hx₀ t
    by_contra hnot
    have hfix : V.globalFlow t 0 (V.globalFlow 0 t x₀) = V.globalFlow 0 t x₀ :=
      V.globalFlow_eq_self_of_not_mem_supp t 0 hnot
    rw [V.globalFlow_inv_left] at hfix
    exact hnot (hfix ▸ hx₀)
  have hderiv_K : ∀ x₀ ∈ K, ∀ t : ℝ,
      HasDerivAt (fun s => f (V.globalFlow 0 s x₀)) (-ρ (V.globalFlow 0 t x₀)) t := by
    intro x₀ hx₀ t
    have hytK : V.globalFlow 0 t x₀ ∈ K := hK_inv x₀ hx₀ t
    have hytU : V.globalFlow 0 t x₀ ∈ U := hKU hytK
    let γ : ℝ → Euc n := fun s => V.globalFlow 0 s x₀
    have hf_at : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      ((hf.contDiffAt (hU.mem_nhds hytU)).differentiableAt (by norm_num)).hasFDerivAt
    have hγ_at : HasDerivAt γ (negNormGradField f ρ (γ t)) t :=
      V.globalFlow_hasDerivAt 0 t x₀
    have hcomp : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) (negNormGradField f ρ (γ t))) t :=
      hf_at.comp_hasDerivAt t hγ_at
    simpa [Function.comp_def, γ, fderiv_negNormGradField (hreg _ hytK)] using hcomp
  have hderiv_one : ∀ x₀ : Euc n, ∀ t : ℝ, ρ (V.globalFlow 0 t x₀) = 1 →
      HasDerivAt (fun s => f (V.globalFlow 0 s x₀)) (-1) t := by
    intro x₀ t hρ1
    have hytK : V.globalFlow 0 t x₀ ∈ K := by
      by_contra hnot
      have h0 := hρ_van _ hnot
      linarith
    have hx₀K : x₀ ∈ K := by
      by_contra hnot
      have hfix := V.globalFlow_eq_self_of_not_mem_supp 0 t hnot
      exact hnot (hfix ▸ hytK)
    simpa [hρ1] using hderiv_K x₀ hx₀K t
  have hdecr_Icc : ∀ x₀ : Euc n, ∀ a b : ℝ, a ≤ b →
      (∀ t ∈ Icc a b, ρ (V.globalFlow 0 t x₀) = 1) →
      f (V.globalFlow 0 b x₀) - f (V.globalFlow 0 a x₀) = -(b - a) := by
    intro x₀ a b hab hρ1
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · let ψ : ℝ → ℝ := fun s => f (V.globalFlow 0 s x₀) + s
      have hψ_deriv : ∀ t ∈ Icc a b, HasDerivAt ψ 0 t := by
        intro t ht
        have h1 := hderiv_one x₀ t (hρ1 t ht)
        have h2 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
        simpa [ψ] using h1.fun_add h2
      have hψ_eq : ψ b = ψ a := by
        refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Icc a b) ?_ ?_
          ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
        · exact fun t ht => (hψ_deriv t ht).differentiableAt.differentiableWithinAt
        · intro t ht
          have hfd : HasFDerivWithinAt ψ (0 : ℝ →L[ℝ] ℝ) (Icc a b) t := by
            simpa using (hψ_deriv t ht).hasFDerivAt.hasFDerivWithinAt
          exact hfd.fderivWithin (uniqueDiffOn_Icc hlt t ht)
      dsimp [ψ] at hψ_eq
      linarith
  exact ⟨V, fun _ _ => rfl, rfl, hK_inv, hderiv_K, hderiv_one, hdecr_Icc⟩

end GradientLikeFlow

end Poincare4DModern.DiffTop
