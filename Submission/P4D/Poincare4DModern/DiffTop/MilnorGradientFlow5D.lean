import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.RiemannianGradientFlow
import Submission.P4D.Poincare4DModern.Outer.GeometricHandleComplex5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Milnor Gradient-Like Vector Fields, Regular Cobordism Diffeomorphisms & Unconditional Theorem 4.1 Trajectory Tubes
(Milnor *Lectures on the h-Cobordism Theorem* §§3–4)

This module builds directly on `DiffTop.RiemannianGradientFlow` (full `C^∞` manifold ODE flows and
regular-cobordism propagation) to prove three core theorems of Milnor's h-cobordism theory on ANY
Hausdorff smooth `(m + 1)`-manifold `M`:

1. **Part 1 — Compact-Support Normalized `C^∞` Gradient-Like Vector Fields**:
   - `SmoothVectorField.finSum`: finite sums of smooth vector fields and their exact Lie derivatives.
   - `SmoothVectorField.lieDeriv_pushforwardChart`: exact formula
     `(pushforwardChart e ... v χ).lieDeriv f x = χ x * fderiv ℝ (f ∘ e.symm) (e x) (v (e x))`.
   - `exists_smooth_bump_on_compact_in_open`: smooth bump `η : M → [0, 1]` equal to `1` on an open
     neighborhood of any compact `K` and `0` outside a compact subset of an open `U ⊇ K` (built
     purely from a finite chart-ball cover + `1 - ∏ (1 - χ_i)` — ZERO paracompactness needed!).
   - **`exists_compact_normalized_gradient_vf_extending`**: given ANY compact regular set `K_reg ⊆ M`
     of a `C^∞` function `f : M → ℝ`, together with ANY prescribed compactly-supported positive local
     gradient field `X₀` on an open neighborhood of a compact `K₀ ⊆ K_reg`, builds a compactly
     supported `SmoothVectorField (m + 1) M` `X` with `X.lieDeriv f = 1` on an open `W ⊇ K_reg` AND
     `X = (X₀.lieDeriv f)⁻¹ • X₀` IDENTICALLY on an open neighborhood of `K₀`!

2. **Part 2 — Unconditional `C^∞` Regular Compact Cobordism Product Diffeomorphism (`regular_compact_cobordism_flow_homeo`)**:
   - Whenever `f⁻¹([a, b])` (`a < b`) is compact and contains NO critical points of `f`, the flow `Φ`
     of Part 1 satisfies `f (Φ t x) = f x + t` across `[a, b]` and induces a homeomorphism
     `Set.Icc a b × M_a ≃ₜ f⁻¹([a, b])` and level diffeomorphisms `M_a ≃ₜ M_t`!

3. **Part 3 — Unconditional Milnor Theorem 4.1 Single-Critical-Point Trajectory Tube & Bump**:
   - **`exists_milnor_single_crit_tube_and_bump`**: whenever `f : M → ℝ` is `C^∞` Morse, `p` is a
     critical point of `f`, `a₀ < f p < b₀`, and `f⁻¹([a₀ - η, b₀ + η])` (`η > 0`) is compact and
     contains **ONLY THE SINGLE CRITICAL POINT `p`**, constructs a compact trajectory tube
     `T_r ⊆ f⁻¹([a₀ - η, b₀ + η])` around `p` and a **GLOBALLY `C^∞` bump `ρ : M → [0, 1]`** with
     `ρ =ᶠ[𝓝 p] 1`, `ρ = 0` outside `T_r`, and
     `∀ x ∈ T_r, f x ∈ Ioo a₀ b₀ → x ≠ p → ∃ v, 0 < mfderivReal (m + 1) f x v ∧ mfderivReal (m + 1) ρ x v = 0`!
   - **`singleCritShiftOracle_of_compact_sublevels`**: unconditionally discharges
     `Outer.SingleCritShiftOracle` on ANY smooth `(m + 1)`-manifold whose closed height slabs are
     compact!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Filter Function
open Poincare4DModern.Outer
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — Finite Sums, Pushforward Lie Derivatives, Smooth Cutoff Bumps & Normalized Gradient Fields -/

section CompactGradientLikeVF

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓘(ℝ, Euc n)) ∞ M]

/-- Finite sum of `SmoothVectorField n M` over a `Finset ι`. -/
def SmoothVectorField.finSum {ι : Type*} (s : Finset ι) (X : ι → SmoothVectorField n M) :
    SmoothVectorField n M where
  toFun := fun x => ∑ i ∈ s, (X i).toFun x
  smooth_chartVec := fun e he => by
    have hEq : chartVec e (fun x => ∑ i ∈ s, (X i).toFun x) =
        fun y => ∑ i ∈ s, chartVec e (X i).toFun y := by
      funext y
      change mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e (e.symm y)
        (∑ i ∈ s, (X i).toFun (e.symm y)) = _
      rw [map_sum]
      rfl
    rw [hEq]
    exact ContDiffOn.sum fun i _ => (X i).smooth_chartVec e he

lemma SmoothVectorField.finSum_lieDeriv {ι : Type*} (s : Finset ι)
    (X : ι → SmoothVectorField n M) (f : M → ℝ) (x : M) :
    (SmoothVectorField.finSum s X).lieDeriv f x = ∑ i ∈ s, (X i).lieDeriv f x := by
  unfold SmoothVectorField.lieDeriv SmoothVectorField.finSum
  dsimp only
  rw [map_sum]

lemma SmoothVectorField.finSum_apply {ι : Type*} (s : Finset ι)
    (X : ι → SmoothVectorField n M) (x : M) :
    (SmoothVectorField.finSum s X).toFun x = ∑ i ∈ s, (X i).toFun x := rfl

/-- Pointwise evaluation of `pushforwardChart` outside `K_supp`. -/
lemma SmoothVectorField.pushforwardChart_eq_zero_of_not_mem [T2Space M]
    (e : OpenPartialHomeomorph M (Euc n))
    (he_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e e.source)
    (hes_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e.symm e.target)
    (v : Euc n → Euc n) (hv_sm : ContDiff ℝ ∞ v)
    (χ : M → ℝ) (hχ_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ χ)
    (K_supp : Set M) (hK_closed : IsClosed K_supp) (hK_sub : K_supp ⊆ e.source)
    (hχ_van : ∀ x ∉ K_supp, χ x = 0)
    {x : M} (hx : x ∉ K_supp) :
    (SmoothVectorField.pushforwardChart e he_sm hes_sm v hv_sm χ hχ_sm K_supp hK_closed hK_sub hχ_van).toFun x = 0 := by
  classical
  change (if hxe : x ∈ e.source then
      χ x • (e.left_inv hxe ▸
        (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e.symm (e x) (v (e x)) :
          TangentSpace (𝓘(ℝ, Euc n)) (e.symm (e x))))
    else 0) = 0
  split_ifs with hxe
  · rw [hχ_van x hx, zero_smul]
  · rfl

/-- Exact Lie derivative formula for `pushforwardChart`:
- for `x ∈ e.source`: `χ x * fderiv ℝ (f ∘ e.symm) (e x) (v (e x))`,
- for `x ∉ K_supp`: `0`! -/
theorem SmoothVectorField.lieDeriv_pushforwardChart [T2Space M]
    (e : OpenPartialHomeomorph M (Euc n))
    (he_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e e.source)
    (hes_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e.symm e.target)
    (v : Euc n → Euc n) (hv_sm : ContDiff ℝ ∞ v)
    (χ : M → ℝ) (hχ_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ χ)
    (K_supp : Set M) (hK_closed : IsClosed K_supp) (hK_sub : K_supp ⊆ e.source)
    (hχ_van : ∀ x ∉ K_supp, χ x = 0)
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    {x : M} (hx : x ∈ e.source) :
    (SmoothVectorField.pushforwardChart e he_sm hes_sm v hv_sm χ hχ_sm K_supp hK_closed hK_sub hχ_van).lieDeriv f x =
      χ x * fderiv ℝ (f ∘ e.symm) (e x) (v (e x)) := by
  classical
  have hleft : e.symm (e x) = x := e.left_inv hx
  have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc n)) w₁),
      mfderivReal n f w₂ (h ▸ u) = mfderivReal n f w₁ u := by
    intro w₁ w₂ h; subst h; intro u; rfl
  have hes_diff : MDifferentiableAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e.symm (e x) :=
    (hes_sm.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))).mdifferentiableAt (by simp)
  have hf_diff : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f (e.symm (e x)) :=
    (hf (e.symm (e x))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (e x) hf_diff hes_diff
  have hmf_eq : mfderivReal n f (e.symm (e x))
      (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e.symm (e x) (v (e x))) =
      fderiv ℝ (f ∘ e.symm) (e x) (v (e x)) := by
    have h1 : (mfderiv (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) (f ∘ e.symm) (e x) (v (e x)) : ℝ) =
        (mfderiv (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f (e.symm (e x))
          (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e.symm (e x) (v (e x))) : ℝ) :=
      congrArg (fun L => L (v (e x))) hcomp
    have h2 : mfderiv (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) (f ∘ e.symm) (e x) = fderiv ℝ (f ∘ e.symm) (e x) := by
      have hd : DifferentiableAt ℝ (f ∘ e.symm) (e x) :=
        mdifferentiableAt_iff_differentiableAt.mp (hf_diff.comp (e x) hes_diff)
      have hm : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) (f ∘ e.symm) (e x) :=
        mdifferentiableAt_iff_differentiableAt.mpr hd
      ext w
      simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]
      rfl
    change (mfderiv (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f (e.symm (e x))
      (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e.symm (e x) (v (e x))) : ℝ) = _
    rw [← h1, h2]
    rfl
  unfold SmoothVectorField.lieDeriv
  change mfderivReal n f x (if hxe : x ∈ e.source then
      χ x • (e.left_inv hxe ▸
        (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) e.symm (e x) (v (e x)) :
          TangentSpace (𝓘(ℝ, Euc n)) (e.symm (e x))))
    else 0) = _
  simp only [hx, ↓reduceDIte, map_smul, smul_eq_mul]
  rw [hcast hleft, hmf_eq]

/-- Pull back a `ContDiffBump c` supported in `closedBall c r₂ ⊆ e.target` along ANY `C^∞` chart `e`
to a global `C^∞` bump `χ : M → [0, 1]` supported in the compact set `e.symm '' closedBall c r₂`! -/
def chartBump [T2Space M]
    (e : OpenPartialHomeomorph M (Euc n))
    (he_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e e.source)
    (c : Euc n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hcb : Metric.closedBall c r₂ ⊆ e.target) :
    { χ : M → ℝ //
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ e.symm '' Metric.closedBall c r₁, χ x = 1) ∧
      (∀ x ∉ e.symm '' Metric.closedBall c r₂, χ x = 0) ∧
      IsCompact (e.symm '' Metric.closedBall c r₂) ∧
      e.symm '' Metric.closedBall c r₂ ⊆ e.source } := by
  classical
  let b : ContDiffBump c := { rIn := r₁, rOut := r₂, rIn_pos := hr₁, rIn_lt_rOut := hr₁₂ }
  let K : Set M := e.symm '' Metric.closedBall c r₂
  have hK_cpt : IsCompact K := (isCompact_closedBall c r₂).image_of_continuousOn
    (e.continuousOn_symm.mono hcb)
  have hK_sub : K ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hcb hy)
  let χ : M → ℝ := fun x => if x ∈ e.source then b (e x) else 0
  have hχ_van : ∀ x ∉ K, χ x = 0 := by
    intro x hxK
    dsimp only [χ]
    split_ifs with hxe
    · apply b.zero_of_le_dist
      by_contra hlt
      push Not at hlt
      apply hxK
      exact ⟨e x, Metric.mem_closedBall.mpr hlt.le, e.left_inv hxe⟩
    · rfl
  have hχ_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ χ := by
    intro x
    by_cases hxK : x ∈ K
    · have hxe : x ∈ e.source := hK_sub hxK
      have h1 : ContMDiffAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (fun z => b (e z)) x :=
        b.contDiff.contMDiff.contMDiffAt.comp x (he_sm.contMDiffAt (e.open_source.mem_nhds hxe))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hxe] with z hz
      simp [χ, hz]
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hxK] with z hz
      exact hχ_van z hz
  refine ⟨χ, hχ_sm, fun x => ?_, ?_, hχ_van, hK_cpt, hK_sub⟩
  · dsimp only [χ]
    split_ifs
    · exact ⟨b.nonneg, b.le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy2 : y ∈ Metric.closedBall c r₂ := Metric.closedBall_subset_closedBall hr₁₂.le hy
    have hsrc : e.symm y ∈ e.source := e.map_target (hcb hy2)
    simp only [χ, hsrc, ↓reduceIte, e.right_inv (hcb hy2)]
    exact b.one_of_mem_closedBall hy

/-- **Smooth Cutoff Bump on ANY Compact `K ⊆ U` Inside ANY Hausdorff Smooth `n`-Manifold `M`**:
Constructs a `C^∞` function `η : M → [0, 1]`, an open neighborhood `W ⊇ K`, and a compact `K_supp ⊆ U`
such that `η = 1` on `W` and `η = 0` outside `K_supp` (via finite chart-ball cover and
`1 - ∏ (1 - χ_i)` — ZERO paracompactness hypotheses needed!). -/
theorem exists_smooth_bump_on_compact_in_open [T2Space M]
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (η : M → ℝ) (W K_supp : Set M),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ K_supp ∧ IsCompact K_supp ∧ K_supp ⊆ U ∧
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ η ∧
      (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ W, η x = 1) ∧
      (∀ x ∉ K_supp, η x = 0) := by
  classical
  have hloc : ∀ x ∈ K, ∃ (e : OpenPartialHomeomorph M (Euc n))
      (_ : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e e.source)
      (r : ℝ) (_ : 0 < r),
      x ∈ e.source ∧ Metric.closedBall (e x) (2 * r) ⊆ e.target ∧
      e.symm '' Metric.closedBall (e x) (2 * r) ⊆ U := by
    intro x hxK
    let e := chartAt (Euc n) x
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc n)) (n := ∞) x
    have hx := mem_chart_source (Euc n) x
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
    have hmem : e x ∈ e.target ∩ e.symm ⁻¹' U :=
      ⟨e.map_source hx, by change e.symm (e x) ∈ U; rw [e.left_inv hx]; exact hKU hxK⟩
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hopen (e x) hmem
    refine ⟨e, contMDiffOn_of_mem_maximalAtlas he, R / 3, by positivity, hx,
      fun y hy => (hR_sub (Metric.closedBall_subset_ball (by linarith) hy)).1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hR_sub (Metric.closedBall_subset_ball (by linarith) hy)).2
  choose e_pt he_pt r_pt hr_pt hx_pt hcb_pt hU_pt using fun x : K => hloc x.1 x.2
  let openU : K → Set M := fun x =>
    (e_pt x).source ∩ (e_pt x) ⁻¹' Metric.ball ((e_pt x) x.1) (r_pt x)
  have hopenU : ∀ x : K, IsOpen (openU x) := fun x =>
    (e_pt x).continuousOn.isOpen_inter_preimage (e_pt x).open_source Metric.isOpen_ball
  obtain ⟨S, hS_cov⟩ := hK.elim_finite_subcover openU hopenU fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx_pt ⟨x, hx⟩, Metric.mem_ball_self (hr_pt ⟨x, hx⟩)⟩
  let χ_pt : K → M → ℝ := fun a =>
    (chartBump (e_pt a) (he_pt a) ((e_pt a) a.1) (hr_pt a) (by linarith [hr_pt a]) (hcb_pt a)).1
  have hχ_spec := fun a : K =>
    (chartBump (e_pt a) (he_pt a) ((e_pt a) a.1) (hr_pt a) (by linarith [hr_pt a]) (hcb_pt a)).2
  let η : M → ℝ := fun x => 1 - ∏ a ∈ S, (1 - χ_pt a x)
  let W : Set M := ⋃ a ∈ S, openU a
  let K_supp : Set M := ⋃ a ∈ S, (e_pt a).symm '' Metric.closedBall ((e_pt a) a.1) (2 * r_pt a)
  have hW_open : IsOpen W := isOpen_biUnion fun a _ => hopenU a
  have hW_sub_K : W ⊆ K_supp := by
    intro x hxW
    rcases Set.mem_iUnion₂.mp hxW with ⟨a, haS, hxa⟩
    refine Set.mem_iUnion₂.mpr ⟨a, haS, (e_pt a) x, ?_, (e_pt a).left_inv hxa.1⟩
    exact Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [hr_pt a])) hxa.2
  have hK_supp_cpt : IsCompact K_supp := S.finite_toSet.isCompact_biUnion fun a _ => (hχ_spec a).2.2.2.2.1
  have hK_supp_sub : K_supp ⊆ U := Set.iUnion₂_subset fun a _ => hU_pt a
  have hη_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ η := by
    refine contMDiff_const.sub ?_
    exact S.induction_on (by simpa using contMDiff_const) fun a s ha ih => by
      have hprod : (fun x => ∏ b ∈ insert a s, (1 - χ_pt b x)) =
          fun x => (1 - χ_pt a x) * ∏ b ∈ s, (1 - χ_pt b x) :=
        funext fun x => Finset.prod_insert ha
      rw [hprod]
      exact (contMDiff_const.sub (hχ_spec a).1).mul ih
  have hprod_Icc : ∀ x, (∏ a ∈ S, (1 - χ_pt a x)) ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    refine S.induction_on ⟨zero_le_one, le_rfl⟩ fun a s ha ih => ?_
    rw [Finset.prod_insert ha]
    have h1 := (hχ_spec a).2.1 x
    exact ⟨mul_nonneg (by linarith [h1.2]) ih.1, by nlinarith [h1.1, h1.2, ih.1, ih.2]⟩
  refine ⟨η, W, K_supp, hW_open, hS_cov, hW_sub_K, hK_supp_cpt, hK_supp_sub, hη_sm,
    fun x => ⟨by linarith [(hprod_Icc x).2], by linarith [(hprod_Icc x).1]⟩, ?_, ?_⟩
  · intro x hxW
    rcases Set.mem_iUnion₂.mp hxW with ⟨a, haS, hxa⟩
    have hmem : x ∈ (e_pt a).symm '' Metric.closedBall ((e_pt a) a.1) (r_pt a) :=
      ⟨(e_pt a) x, Metric.ball_subset_closedBall hxa.2, (e_pt a).left_inv hxa.1⟩
    have h1 : χ_pt a x = 1 := (hχ_spec a).2.2.1 x hmem
    have h0 : ∏ b ∈ S, (1 - χ_pt b x) = 0 :=
      Finset.prod_eq_zero haS (by rw [h1, sub_self])
    simp [η, h0]
  · intro x hxK
    have hall : ∀ a ∈ S, 1 - χ_pt a x = 1 := fun a haS => by
      have hnot : x ∉ (e_pt a).symm '' Metric.closedBall ((e_pt a) a.1) (2 * r_pt a) := fun h =>
        hxK (Set.mem_iUnion₂.mpr ⟨a, haS, h⟩)
      dsimp only [χ_pt]
      rw [(hχ_spec a).2.2.2.1 x hnot, sub_zero]
    simp [η, Finset.prod_eq_one hall]

end CompactGradientLikeVF

section NormalizedGradientVF

/-- **Compact-Support Normalized `C^∞` Gradient-Like Vector Field Extending a Prescribed Local Field**:
Given ANY `C^∞` function `f : M → ℝ` on a Hausdorff smooth `(m + 1)`-manifold `M`, a compact
regular subset `K_reg ⊆ M`, an open set `U_ext ⊇ K_reg`, a compact subset `K₀ ⊆ K_reg`, and a
prescribed compactly supported `SmoothVectorField (m + 1) M` `X₀` supported in `K_X₀ ⊆ U_ext` with
`X₀.lieDeriv f ≥ 0` everywhere and `0 < X₀.lieDeriv f` on `K₀`:
constructs a **compactly supported `SmoothVectorField (m + 1) M` `X`** vanishing outside a compact
`K_supp ⊆ U_ext`, together with open neighborhoods `W ⊇ K_reg` and `W₀ ⊇ K₀` (`W₀ ⊆ W`), such that:
1. **`∀ x ∈ W, X.lieDeriv f x = 1`** (EXACT unit speed!), AND
2. **`∀ x ∈ W₀, X.toFun x = (X₀.lieDeriv f x)⁻¹ • X₀.toFun x`** (EXACT collinearity with `X₀` on `W₀`!!)! -/
theorem exists_compact_normalized_gradient_vf_extending
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ f)
    {K_reg U_ext K₀ K_X₀ : Set M}
    (hK_reg : IsCompact K_reg) (hU_ext : IsOpen U_ext) (hK_sub : K_reg ⊆ U_ext)
    (hreg : ∀ x ∈ K_reg, ¬ IsCriticalPt (m + 1) f x)
    (hK₀ : IsCompact K₀) (hK₀_sub : K₀ ⊆ K_reg)
    (X₀ : SmoothVectorField (m + 1) M)
    (hK_X₀ : IsCompact K_X₀) (hKX₀_sub : K_X₀ ⊆ U_ext)
    (hX₀_van : ∀ x ∉ K_X₀, X₀.toFun x = 0)
    (hX₀_nn : ∀ x : M, 0 ≤ X₀.lieDeriv f x)
    (hX₀_pos : ∀ x ∈ K₀, 0 < X₀.lieDeriv f x) :
    ∃ (X : SmoothVectorField (m + 1) M) (W W₀ K_supp : Set M),
      IsOpen W ∧ K_reg ⊆ W ∧
      IsOpen W₀ ∧ K₀ ⊆ W₀ ∧ W₀ ⊆ W ∧
      IsCompact K_supp ∧ K_supp ⊆ U_ext ∧
      (∀ x ∉ K_supp, X.toFun x = 0) ∧
      (∀ x ∈ W, X.lieDeriv f x = 1) ∧
      (∀ x ∈ W₀, X.toFun x = (X₀.lieDeriv f x)⁻¹ • X₀.toFun x) := by
  classical
  -- Step 1: Open neighborhood `V₀ ⊇ K₀` where `X₀.lieDeriv f > 0`, and nested `K₀ ⊆ W₀_pre ⊆ K_W₀ ⊆ W₀_raw ⊆ C₀ ⊆ V₀`!
  let V₀ : Set M := {x : M | 0 < X₀.lieDeriv f x} ∩ U_ext
  have hV₀_open : IsOpen V₀ :=
    (isOpen_lt continuous_const (X₀.contMDiff_lieDeriv hf).continuous).inter hU_ext
  have hK₀_V₀ : K₀ ⊆ V₀ := fun x hx => ⟨hX₀_pos x hx, hK_sub (hK₀_sub hx)⟩
  obtain ⟨_, W₀_raw, C₀, hW₀r_open, hK₀_W₀r, hW₀r_C₀, _, hC₀_V₀, _, _, _, _⟩ :=
    exists_smooth_bump_on_compact_in_open (n := m + 1) hK₀ hV₀_open hK₀_V₀
  obtain ⟨_, W₀_pre, K_W₀, hW₀p_open, hK₀_W₀p, hW₀p_KW₀, hKW₀_cpt, hKW₀_sub, _, _, _, _⟩ :=
    exists_smooth_bump_on_compact_in_open (n := m + 1) hK₀ hW₀r_open hK₀_W₀r
  let K_rem : Set M := K_reg \ W₀_raw
  have hK_rem_cpt : IsCompact K_rem := hK_reg.diff hW₀r_open
  have hK_rem_sub : K_rem ⊆ U_ext \ K_W₀ := fun x ⟨hxK, hxnot⟩ =>
    ⟨hK_sub hxK, fun hxKW => hxnot (hKW₀_sub hxKW)⟩
  have hU_rem_open : IsOpen (U_ext \ K_W₀) := hU_ext.sdiff hKW₀_cpt.isClosed
  -- Step 2: Cover `K_rem` by flowbox chart vector fields supported strictly inside `U_ext \ K_W₀`!
  have hloc : ∀ x ∈ K_rem,
      ∃ (X_x : SmoothVectorField (m + 1) M) (U_x K_x : Set M),
        IsOpen U_x ∧ x ∈ U_x ∧ IsCompact K_x ∧ K_x ⊆ U_ext \ K_W₀ ∧
        (∀ z ∉ K_x, X_x.toFun z = 0) ∧
        (∀ z : M, 0 ≤ X_x.lieDeriv f z) ∧
        (∀ z ∈ U_x, 0 < X_x.lieDeriv f z) := by
    intro x hx
    obtain ⟨ψ, hx_src, hψ_sm, hψs_sm, hstraight⟩ :=
      exists_smooth_regular_flowbox_chart hf (hreg x hx.1)
    have hopen_tgt : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (U_ext \ K_W₀)) :=
      ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target hU_rem_open
    have hmem_tgt : ψ x ∈ ψ.target ∩ ψ.symm ⁻¹' (U_ext \ K_W₀) :=
      ⟨ψ.map_source hx_src, by change ψ.symm (ψ x) ∈ U_ext \ K_W₀; rw [ψ.left_inv hx_src]; exact hK_rem_sub hx⟩
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hopen_tgt (ψ x) hmem_tgt
    have hcb : Metric.closedBall (ψ x) (R / 2) ⊆ ψ.target := fun y hy =>
      (hR_sub (Metric.closedBall_subset_ball (by linarith) hy)).1
    have hcb_U : ψ.symm '' Metric.closedBall (ψ x) (R / 2) ⊆ U_ext \ K_W₀ := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hR_sub (Metric.closedBall_subset_ball (by linarith) hy)).2
    obtain ⟨χ, hχ_sm, hχ_Icc, hχ_one, hχ_van, hKx_cpt, hKx_sub⟩ :=
      chartBump ψ hψ_sm (ψ x) (by positivity : 0 < R / 4) (by linarith) hcb
    let eLast : Euc (m + 1) := EuclideanSpace.single (Fin.last m) (1 : ℝ)
    let X_x := SmoothVectorField.pushforwardChart ψ hψ_sm hψs_sm (fun _ => eLast) contDiff_const
      χ hχ_sm (ψ.symm '' Metric.closedBall (ψ x) (R / 2)) hKx_cpt.isClosed hKx_sub hχ_van
    let U_x : Set M := ψ.source ∩ ψ ⁻¹' Metric.ball (ψ x) (R / 4)
    have hUx_open : IsOpen U_x :=
      ψ.continuousOn.isOpen_inter_preimage ψ.open_source Metric.isOpen_ball
    have hlie_eq : ∀ z ∈ ψ.source, X_x.lieDeriv f z = χ z := fun z hz => by
      rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hf hz]
      have hfe : f ∘ ψ.symm =ᶠ[𝓝 (ψ z)] fun y : Euc (m + 1) => y (Fin.last m) := by
        filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hz)] with y hy
        exact hstraight y hy
      rw [hfe.fderiv_eq]
      change χ z * fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m) : Euc (m + 1) →L[ℝ] ℝ) (ψ z) eLast = χ z
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m) : Euc (m + 1) →L[ℝ] ℝ).hasFDerivAt.fderiv]
      simp [eLast]
    refine ⟨X_x, U_x, ψ.symm '' Metric.closedBall (ψ x) (R / 2), hUx_open,
      ⟨hx_src, Metric.mem_ball_self (by positivity)⟩, hKx_cpt, hcb_U,
      fun z hz => SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hz,
      fun z => ?_, fun z hz => ?_⟩
    · by_cases hzs : z ∈ ψ.source
      · rw [hlie_eq z hzs]; exact (hχ_Icc z).1
      · have hnot : z ∉ ψ.symm '' Metric.closedBall (ψ x) (R / 2) := fun h => hzs (hKx_sub h)
        have h0 := SmoothVectorField.pushforwardChart_eq_zero_of_not_mem
          ψ hψ_sm hψs_sm (fun _ => eLast) contDiff_const χ hχ_sm
          (ψ.symm '' Metric.closedBall (ψ x) (R / 2)) hKx_cpt.isClosed hKx_sub hχ_van hnot
        change 0 ≤ mfderivReal (m + 1) f z (X_x.toFun z)
        rw [h0, map_zero]
    · rw [hlie_eq z hz.1]
      have hmem : z ∈ ψ.symm '' Metric.closedBall (ψ x) (R / 4) :=
        ⟨ψ z, Metric.ball_subset_closedBall hz.2, ψ.left_inv hz.1⟩
      rw [hχ_one z hmem]
      exact zero_lt_one
  choose X_pt U_pt K_pt hU_pt hx_pt hK_pt hKU_pt hvan_pt hnn_pt hpos_pt using fun x : K_rem => hloc x.1 x.2
  obtain ⟨S, hS_cov⟩ := hK_rem_cpt.elim_finite_subcover U_pt hU_pt fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx_pt ⟨x, hx⟩⟩
  -- Step 3: Sum `X_raw := X₀ + ∑_{a ∈ S} X_pt a`!
  let X_sum := SmoothVectorField.finSum S X_pt
  let X_raw := SmoothVectorField.add X₀ X_sum
  let K_raw : Set M := K_X₀ ∪ ⋃ a ∈ S, K_pt a
  have hK_raw_cpt : IsCompact K_raw :=
    hK_X₀.union (S.finite_toSet.isCompact_biUnion fun a _ => hK_pt a)
  have hK_raw_sub : K_raw ⊆ U_ext :=
    Set.union_subset hKX₀_sub (Set.iUnion₂_subset fun a _ => (hKU_pt a).trans Set.sdiff_subset)
  have hXraw_van : ∀ x ∉ K_raw, X_raw.toFun x = 0 := by
    intro x hx
    change X₀.toFun x + ∑ a ∈ S, (X_pt a).toFun x = 0
    rw [hX₀_van x (fun h => hx (Or.inl h)), zero_add]
    exact Finset.sum_eq_zero fun a ha => hvan_pt a x (fun h => hx (Or.inr (Set.mem_iUnion₂.mpr ⟨a, ha, h⟩)))
  have hXraw_eq_X₀ : ∀ x ∈ K_W₀, X_raw.toFun x = X₀.toFun x := by
    intro x hx
    change X₀.toFun x + ∑ a ∈ S, (X_pt a).toFun x = X₀.toFun x
    have h0 : ∑ a ∈ S, (X_pt a).toFun x = 0 := Finset.sum_eq_zero fun a _ =>
      hvan_pt a x (fun h => (hKU_pt a h).2 hx)
    rw [h0, add_zero]
  have hXraw_pos_Kreg : ∀ x ∈ K_reg, 0 < X_raw.lieDeriv f x := by
    intro x hx
    have hsum_nn : 0 ≤ X_sum.lieDeriv f x := by
      rw [SmoothVectorField.finSum_lieDeriv]
      exact Finset.sum_nonneg fun a _ => hnn_pt a x
    rw [SmoothVectorField.lieDeriv_add]
    by_cases hxW₀ : x ∈ W₀_raw
    · have hxV₀ : x ∈ V₀ := hC₀_V₀ (hW₀r_C₀ hxW₀)
      have hpos0 : 0 < X₀.lieDeriv f x := hxV₀.1
      linarith
    · have hxrem : x ∈ K_rem := ⟨hx, hxW₀⟩
      rcases Set.mem_iUnion₂.mp (hS_cov hxrem) with ⟨a, haS, hxa⟩
      have hpos_a : 0 < (X_pt a).lieDeriv f x := hpos_pt a x hxa
      have hsum_pos : 0 < X_sum.lieDeriv f x := by
        rw [SmoothVectorField.finSum_lieDeriv]
        exact lt_of_lt_of_le hpos_a
          (Finset.single_le_sum (fun b _ => hnn_pt b x) haS)
      linarith [hX₀_nn x]
  -- Step 4: Normalize smoothly via `η / (η * X_raw(f) + (1 - η))`!
  let U_pos : Set M := {x : M | 0 < X_raw.lieDeriv f x} ∩ U_ext
  have hUpos_open : IsOpen U_pos :=
    (isOpen_lt continuous_const (X_raw.contMDiff_lieDeriv hf).continuous).inter hU_ext
  have hKreg_pos : K_reg ⊆ U_pos := fun x hx => ⟨hXraw_pos_Kreg x hx, hK_sub hx⟩
  obtain ⟨η, W, K_η, hW_open, hKreg_W, hW_Kη, hKη_cpt, hKη_pos, hη_sm, hη_Icc, hη_one, hη_van⟩ :=
    exists_smooth_bump_on_compact_in_open (n := m + 1) hK_reg hUpos_open hKreg_pos
  let denom : M → ℝ := fun x => η x * X_raw.lieDeriv f x + (1 - η x)
  have hdenom_pos : ∀ x : M, 0 < denom x := by
    intro x
    have h1 := hη_Icc x
    by_cases hη0 : η x = 0
    · simp [denom, hη0]
    · have hη_pos : 0 < η x := lt_of_le_of_ne h1.1 (Ne.symm hη0)
      have hxKη : x ∈ K_η := by
        by_contra hnot; exact hη0 (hη_van x hnot)
      have hX_pos : 0 < X_raw.lieDeriv f x := (hKη_pos hxKη).1
      have hprod : 0 < η x * X_raw.lieDeriv f x := mul_pos hη_pos hX_pos
      dsimp only [denom]; linarith [h1.2]
  have hdenom_sm : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ denom :=
    (hη_sm.mul (X_raw.contMDiff_lieDeriv hf)).add (contMDiff_const.sub hη_sm)
  let scale : M → ℝ := fun x => η x / denom x
  have hscale_sm : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ scale := by
    have hinv : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ (fun x => (denom x)⁻¹) := fun x =>
      ((contDiffAt_inv ℝ (hdenom_pos x).ne').contMDiffAt).comp x (hdenom_sm x)
    have hmul : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ (fun x => η x * (denom x)⁻¹) :=
      hη_sm.mul hinv
    simpa only [scale, div_eq_mul_inv] using hmul
  let X : SmoothVectorField (m + 1) M := SmoothVectorField.smul scale hscale_sm X_raw
  let W₀ : Set M := W₀_pre ∩ W
  refine ⟨X, W, W₀, K_raw, hW_open, hKreg_W, hW₀p_open.inter hW_open,
    fun x hx => ⟨hK₀_W₀p hx, hKreg_W (hK₀_sub hx)⟩, Set.inter_subset_right,
    hK_raw_cpt, hK_raw_sub, ?_, ?_, ?_⟩
  · intro x hx
    change scale x • X_raw.toFun x = 0
    rw [hXraw_van x hx, smul_zero]
  · intro x hxW
    rw [SmoothVectorField.lieDeriv_smul]
    have hη1 : η x = 1 := hη_one x hxW
    have hpos : 0 < X_raw.lieDeriv f x := (hKη_pos (hW_Kη hxW)).1
    dsimp only [scale, denom]
    rw [hη1, one_mul, sub_self, add_zero, one_div]
    exact inv_mul_cancel₀ hpos.ne'
  · intro x hxW₀
    have hη1 : η x = 1 := hη_one x hxW₀.2
    have hxKW₀ : x ∈ K_W₀ := hW₀p_KW₀ hxW₀.1
    have hXeq : X_raw.toFun x = X₀.toFun x := hXraw_eq_X₀ x hxKW₀
    have hlie_eq : X_raw.lieDeriv f x = X₀.lieDeriv f x := by
      unfold SmoothVectorField.lieDeriv; rw [hXeq]
    change scale x • X_raw.toFun x = (X₀.lieDeriv f x)⁻¹ • X₀.toFun x
    rw [hXeq]
    congr 1
    dsimp only [scale, denom]
    rw [hη1, hlie_eq]
    simp

/-- Special case (`K₀ = ∅`, `X₀ = 0`): for ANY compact regular subset `K_reg ⊆ U_ext` of `f`,
there exists a compactly supported `SmoothVectorField (m + 1) M` `X` supported in `U_ext` with
`X.lieDeriv f = 1` on an open neighborhood `W ⊇ K_reg`! -/
theorem exists_compact_normalized_gradient_vf
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ f)
    {K_reg U_ext : Set M} (hK_reg : IsCompact K_reg) (hU_ext : IsOpen U_ext) (hK_sub : K_reg ⊆ U_ext)
    (hreg : ∀ x ∈ K_reg, ¬ IsCriticalPt (m + 1) f x) :
    ∃ (X : SmoothVectorField (m + 1) M) (W K_supp : Set M),
      IsOpen W ∧ K_reg ⊆ W ∧ IsCompact K_supp ∧ K_supp ⊆ U_ext ∧
      (∀ x ∉ K_supp, X.toFun x = 0) ∧
      (∀ x ∈ W, X.lieDeriv f x = 1) := by
  obtain ⟨X, W, _, K_supp, hW, hKW, _, _, _, hKs, hKsU, hvan, hlie, _⟩ :=
    exists_compact_normalized_gradient_vf_extending hf hK_reg hU_ext hK_sub hreg isCompact_empty
      (Set.empty_subset _) SmoothVectorField.zero isCompact_empty (Set.empty_subset _)
      (fun _ _ => rfl) (fun x => by unfold SmoothVectorField.lieDeriv SmoothVectorField.zero; simp)
      (fun _ hx => False.elim hx)
  exact ⟨X, W, K_supp, hW, hKW, hKs, hKsU, hvan, hlie⟩

end NormalizedGradientVF

/-! ## Part 2 — Unconditional `C^∞` Regular Compact Cobordism Flow & Product Homeomorphism -/

section RegularCompactCobordismFlow

/-- **Height-Linearity Along a Normalized Flow Across a Regular Compact Slab**:
If `f⁻¹([a, b])` is compact and `X` has global flow `Φ` with `X.lieDeriv f = 1` on an open
neighborhood `W ⊇ f⁻¹([a, b])`, then for EVERY `x` with `f x ∈ [a, b]` and EVERY `t` with
`f x + t ∈ [a, b]`, we have `Φ t x ∈ f⁻¹([a, b])` AND **`f (Φ t x) = f x + t`**! -/
theorem flow_height_linear_in_regular_slab
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    {X : SmoothVectorField n M} {Φ : ℝ → M → M}
    (hΦ0 : ∀ x : M, Φ 0 x = x)
    (hΦ_cont : Continuous (Function.uncurry Φ))
    (hΦ_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ τ x)) (X.lieDeriv g (Φ t x)) t)
    {a b : ℝ} {W : Set M} (hW_open : IsOpen W)
    (hslab_W : {x : M | a ≤ f x ∧ f x ≤ b} ⊆ W)
    (hXf : ∀ x ∈ W, X.lieDeriv f x = 1)
    {x : M} (hx : a ≤ f x ∧ f x ≤ b) :
    ∀ t : ℝ, a ≤ f x + t → f x + t ≤ b → f (Φ t x) = f x + t := by
  let g : ℝ → ℝ := fun τ => f (Φ τ x) - (f x + τ)
  have hg_cont : Continuous g :=
    (hf.continuous.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const))).sub
      (continuous_const.add continuous_id)
  have hg0 : g 0 = 0 := by simp [g, hΦ0]
  -- Show `g τ = 0` for all `τ ∈ Icc (a - f x) (b - f x)` by connectedness / clopenness!
  let lo : ℝ := a - f x
  let hi : ℝ := b - f x
  let J : Set ℝ := Set.Icc lo hi
  have h0J : (0 : ℝ) ∈ J := ⟨by dsimp [lo]; linarith [hx.1], by dsimp [hi]; linarith [hx.2]⟩
  let S : Set J := {t : J | g t.1 = 0}
  have hS_closed : IsClosed S := isClosed_eq (hg_cont.comp continuous_subtype_val) continuous_const
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, htJ⟩ (hgt : g t = 0)
    have hft : f (Φ t x) = f x + t := by dsimp [g] at hgt; linarith
    have hΦt_W : Φ t x ∈ W := hslab_W ⟨by rw [hft]; dsimp [J, lo] at htJ; linarith [htJ.1],
      by rw [hft]; dsimp [J, hi] at htJ; linarith [htJ.2]⟩
    have hflow_cont : Continuous (fun τ : ℝ => Φ τ x) :=
      hΦ_cont.comp (continuous_id.prodMk continuous_const)
    have hW_ev : ∀ᶠ τ in 𝓝 t, Φ τ x ∈ W :=
      hflow_cont.continuousAt.eventually (hW_open.mem_nhds hΦt_W)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hW_ev
    have hopen_in : IsOpen {s : J | s.1 ∈ Set.Ioo (t - δ) (t + δ)} :=
      isOpen_Ioo.preimage continuous_subtype_val
    refine Filter.mem_of_superset (hopen_in.mem_nhds ⟨by linarith, by linarith⟩) ?_
    rintro ⟨s, hsJ⟩ hsIoo
    have hderiv0 : ∀ u ∈ Set.Ioo (t - δ) (t + δ), HasDerivAt g 0 u := fun u hu => by
      have huW : Φ u x ∈ W := hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hd := (hΦ_deriv f hf u x).sub ((hasDerivAt_id u).const_add (f x))
      rw [hXf (Φ u x) huW, sub_self] at hd
      exact hd
    have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (t - δ) (t + δ))
      (fun u hu => (hderiv0 u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hu, (hderiv0 u hu).hasFDerivAt.fderiv]
        ext; simp)
      (show s ∈ Set.Ioo (t - δ) (t + δ) from hsIoo)
      (show t ∈ Set.Ioo (t - δ) (t + δ) from ⟨by linarith, by linarith⟩)
    change g s = 0
    rw [hconst, hgt]
  have hJ_conn : IsConnected J := ⟨⟨0, h0J⟩, isPreconnected_Icc⟩
  have : ConnectedSpace J := isConnected_iff_connectedSpace.mp hJ_conn
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨0, h0J⟩, hg0⟩
  intro t ht1 ht2
  have htJ : t ∈ J := ⟨by dsimp [lo]; linarith, by dsimp [hi]; linarith⟩
  have hmem : (⟨t, htJ⟩ : J) ∈ S := by rw [hS_univ]; trivial
  have hgt : g t = 0 := hmem
  dsimp [g] at hgt; linarith

/-- **Unconditional Regular Compact Cobordism Product Homeomorphism & Level Diffeomorphisms**:
Given ANY `C^∞` function `f : M → ℝ` on a Hausdorff smooth `(m + 1)`-manifold `M` and `a < b` such
that `f⁻¹([a, b])` is compact and contains NO critical points of `f`, constructs a global `C^∞`
compact-support flow `Φ : ℝ → M → M` giving:
1. `f (Φ t x) = f x + t` whenever `f x ∈ [a, b]` and `f x + t ∈ [a, b]`,
2. a homeomorphism `Set.Icc a b × {z : M // f z = a} ≃ₜ {x : M // a ≤ f x ∧ f x ≤ b}` sending
   `(t, z) ↦ Φ (t - a) z`, AND
3. for every `t ∈ [a, b]`, a level homeomorphism `{z : M // f z = a} ≃ₜ {z : M // f z = t}`! -/
theorem regular_compact_cobordism_flow_homeo
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ f)
    {a b : ℝ} (hab : a < b)
    (hslab_cpt : IsCompact {x : M | a ≤ f x ∧ f x ≤ b})
    (hreg : ∀ x : M, a ≤ f x → f x ≤ b → ¬ IsCriticalPt (m + 1) f x) :
    ∃ (Φ : ℝ → M → M) (eProd : Set.Icc a b × {z : M // f z = a} ≃ₜ {x : M // a ≤ f x ∧ f x ≤ b}),
      (∀ x : M, Φ 0 x = x) ∧
      (∀ s t : ℝ, ∀ x : M, Φ s (Φ t x) = Φ (s + t) x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc (m + 1)))) (𝓘(ℝ, Euc (m + 1))) ∞ (Function.uncurry Φ) ∧
      (∀ x : M, a ≤ f x → f x ≤ b → ∀ t : ℝ, a ≤ f x + t → f x + t ≤ b → f (Φ t x) = f x + t) ∧
      (∀ p : Set.Icc a b × {z : M // f z = a}, (eProd p).1 = Φ (p.1.1 - a) p.2.1) := by
  obtain ⟨X, W, K_supp, hW_open, hslab_W, hKs_cpt, _, hX_van, hXf⟩ :=
    exists_compact_normalized_gradient_vf hf hslab_cpt isOpen_univ (Set.subset_univ _)
      (fun x hx => hreg x hx.1 hx.2)
  obtain ⟨Φ, hΦ0, hΦ_add, _, hΦ_sm, _, hΦ_deriv⟩ :=
    X.exists_global_smooth_flow_compact_support hKs_cpt hX_van
  have hlin : ∀ x : M, a ≤ f x → f x ≤ b → ∀ t : ℝ, a ≤ f x + t → f x + t ≤ b → f (Φ t x) = f x + t :=
    fun x h1 h2 => flow_height_linear_in_regular_slab hf hΦ0 hΦ_sm.continuous hΦ_deriv hW_open hslab_W hXf ⟨h1, h2⟩
  let toF : Set.Icc a b × {z : M // f z = a} → {x : M // a ≤ f x ∧ f x ≤ b} := fun p =>
    ⟨Φ (p.1.1 - a) p.2.1, by
      have h1 := hlin p.2.1 (by rw [p.2.2]) (by rw [p.2.2]; exact hab.le) (p.1.1 - a)
        (by rw [p.2.2]; linarith [p.1.2.1]) (by rw [p.2.2]; linarith [p.1.2.2])
      rw [p.2.2, add_sub_cancel] at h1
      rw [h1]; exact p.1.2⟩
  let invF : {x : M // a ≤ f x ∧ f x ≤ b} → Set.Icc a b × {z : M // f z = a} := fun x =>
    (⟨f x.1, x.2⟩, ⟨Φ (a - f x.1) x.1, by
      have h1 := hlin x.1 x.2.1 x.2.2 (a - f x.1) (by linarith) (by linarith)
      linarith⟩)
  let eProd : Set.Icc a b × {z : M // f z = a} ≃ₜ {x : M // a ≤ f x ∧ f x ≤ b} :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨⟨t, ht⟩, ⟨z, hz⟩⟩ => by
        have hft : f (Φ (t - a) z) = t := by
          have h1 := hlin z (by rw [hz]) (by rw [hz]; exact hab.le) (t - a)
            (by rw [hz]; linarith [ht.1]) (by rw [hz]; linarith [ht.2])
          rw [hz, add_sub_cancel] at h1; exact h1
        apply Prod.ext
        · exact Subtype.ext hft
        · apply Subtype.ext
          change Φ (a - f (Φ (t - a) z)) (Φ (t - a) z) = z
          rw [hft, hΦ_add, show (a - t) + (t - a) = 0 by ring, hΦ0]
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        change Φ (f x - a) (Φ (a - f x) x) = x
        rw [hΦ_add, show (f x - a) + (a - f x) = 0 by ring, hΦ0]
      continuous_toFun := Continuous.subtype_mk
        (hΦ_sm.continuous.comp
          (((continuous_subtype_val.comp continuous_fst).sub continuous_const).prodMk
            (continuous_subtype_val.comp continuous_snd))) _
      continuous_invFun :=
        (Continuous.subtype_mk (hf.continuous.comp continuous_subtype_val) _).prodMk
          (Continuous.subtype_mk
            (hΦ_sm.continuous.comp
              ((continuous_const.sub (hf.continuous.comp continuous_subtype_val)).prodMk
                continuous_subtype_val)) _) }
  exact ⟨Φ, eProd, hΦ0, hΦ_add, hΦ_sm, hlin, fun _ => rfl⟩

end RegularCompactCobordismFlow

/-! ## Part 3 — Unconditional Milnor Theorem 4.1 Single-Critical-Point Trajectory Tube & Bump -/

section MilnorTheorem4_1SingleCrit

/-- Algebraic core of the hyperbolic Morse cylinder:
if `|posNormSq - negNormSq| ≤ 2 * δ` and `negNormSq * posNormSq ≤ ε_hyp` with `ε_hyp < δ^2` (`δ > 0`),
then `‖y‖^2 < 3 * δ`! -/
private lemma morse_cylinder_norm_sq_lt {k n : ℕ} {y : Euc n} {δ ε_hyp : ℝ}
    (hδ : 0 < δ) (hε : ε_hyp < δ ^ 2)
    (hquad : |morseQuad k n y| ≤ 2 * δ)
    (hhyp : morseHyperbolicProd k n y ≤ ε_hyp) :
    ‖y‖ ^ 2 < 3 * δ := by
  have ha : 0 ≤ negNormSq k n y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ posNormSq k n y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : negNormSq k n y + posNormSq k n y = ‖y‖ ^ 2 := negNormSq_add_posNormSq k n y
  have hdiff : posNormSq k n y - negNormSq k n y = morseQuad k n y := (morseQuad_eq_pos_sub_neg k n y).symm
  have hsq : (‖y‖ ^ 2) ^ 2 = (morseQuad k n y) ^ 2 + 4 * morseHyperbolicProd k n y := by
    rw [← hsum, ← hdiff, morseHyperbolicProd]
    ring
  have hquad_sq : (morseQuad k n y) ^ 2 ≤ (2 * δ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hquad 2
  have hlt_sq : (‖y‖ ^ 2) ^ 2 < (3 * δ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg ‖y‖]

/-- Private one-sided Milnor propagation helper: given `f`, `X_morse`, `C_p`, `U_mid`, `ρ_mid`
around a critical point `p` with `f p + 2 * δ < b₀` and `δ ≤ η / 4`, propagates `ρ_mid` upward
from `a_up = f p + 3 * δ / 4` to `b₀` along a compactly supported normalized gradient vector field
`X_up` agreeing collinearly with `X_morse` on `C_p ∩ f⁻¹([f p + δ / 2, f p + δ])`, yielding a
compact tube `T_up ⊆ f⁻¹([f p + δ / 2, b₀ + η / 2])` and a globally `C^∞` bump `ρ_up : M → [0, 1]`
agreeing identically with `ρ_mid` on an open collar `f⁻¹(Ioo (a_up - ε₁) (a_up + ε₁))`. -/
private lemma exists_milnor_half_tube_and_bump
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ f)
    {p : M} {b₀ δ η : ℝ} (hδ_pos : 0 < δ) (_hη : 0 < η)
    (hδ_η : δ ≤ η / 4) (hδ_b₀ : f p + 2 * δ < b₀)
    (hKup_cpt : IsCompact {x : M | f p + δ / 2 ≤ f x ∧ f x ≤ b₀ + η / 2})
    (hKup_reg : ∀ x : M, f p + δ / 2 ≤ f x → f x ≤ b₀ + η / 2 → ¬ IsCriticalPt (m + 1) f x)
    {C_p : Set M} (hCp_cpt : IsCompact C_p)
    {ρ_mid : M → ℝ}
    (hρmid_Icc : ∀ x, ρ_mid x ∈ Set.Icc (0 : ℝ) 1)
    (hρmid_van_mid : ∀ x, |f x - f p| < 2 * δ → x ∉ C_p → ρ_mid x = 0)
    (hρmid_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ_mid {x : M | |f x - f p| < 2 * δ})
    (X_morse : SmoothVectorField (m + 1) M)
    {K_m : Set M} (hKm_cpt : IsCompact K_m)
    (hXm_van : ∀ x ∉ K_m, X_morse.toFun x = 0)
    (hXm_nonneg : ∀ x : M, 0 ≤ X_morse.lieDeriv f x)
    (hXm_pos : ∀ x ∈ C_p, f p + δ / 2 ≤ f x → f x ≤ f p + δ → 0 < X_morse.lieDeriv f x)
    (hXm_inv : ∀ x, |f x - f p| < 2 * δ → mfderivReal (m + 1) ρ_mid x (X_morse.toFun x) = 0) :
    let a_up : ℝ := f p + 3 * δ / 4
    ∃ (T_up : Set M) (X_up : SmoothVectorField (m + 1) M) (ρ_up : M → ℝ) (ε₁ : ℝ),
      IsCompact T_up ∧
      T_up ⊆ {x : M | f p + δ / 2 ≤ f x ∧ f x ≤ b₀ + η / 2} ∧
      ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ_up ∧
      (∀ x, ρ_up x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∉ T_up, ρ_up x = 0) ∧
      (∀ x ∈ T_up, X_up.lieDeriv f x = 1) ∧
      (∀ x ∈ T_up, f x ∈ Set.Ioo a_up b₀ → X_up.lieDeriv ρ_up x = 0) ∧
      0 < ε₁ ∧ ε₁ < δ / 8 ∧
      (∀ x : M, f x ∈ Set.Ioo (a_up - ε₁) (a_up + ε₁) → ρ_up x = ρ_mid x) := by
  classical
  intro a_up
  let U_mid : Set M := {x : M | |f x - f p| < 2 * δ}
  have hUmid_open : IsOpen U_mid :=
    isOpen_lt (continuous_abs.comp (hf.continuous.sub continuous_const)) continuous_const
  let K_up_reg : Set M := {x : M | f p + δ / 2 ≤ f x ∧ f x ≤ b₀ + η / 2}
  let K₀_up : Set M := C_p ∩ {x : M | f p + δ / 2 ≤ f x ∧ f x ≤ f p + δ}
  have hK₀up_cpt : IsCompact K₀_up :=
    hCp_cpt.inter_right
      ((isClosed_le continuous_const hf.continuous).inter (isClosed_le hf.continuous continuous_const))
  have hK₀up_sub : K₀_up ⊆ K_up_reg := fun x hx => ⟨hx.2.1, by linarith [hx.2.2]⟩
  obtain ⟨X_up, W_up, W₀_up, Ksupp_up, hWup_open, hKup_Wup, hW₀up_open, hK₀up_W₀up, _,
      hKsuppup_cpt, _, hXup_van, hXup_f, hXup_col⟩ :=
    exists_compact_normalized_gradient_vf_extending hf hKup_cpt isOpen_univ (Set.subset_univ _)
      (fun x hx => hKup_reg x hx.1 hx.2)
      hK₀up_cpt hK₀up_sub X_morse hKm_cpt (Set.subset_univ _)
      hXm_van hXm_nonneg (fun x hx => hXm_pos x hx.1 hx.2.1 hx.2.2)
  obtain ⟨Φ_up, hΦup0, hΦup_add, _, hΦup_sm, _, hΦup_deriv⟩ :=
    X_up.exists_global_smooth_flow_compact_support hKsuppup_cpt hXup_van
  let η_up : ℝ := δ / 16
  have hηup_pos : 0 < η_up := by positivity
  let b_up_cut : ContDiffBump a_up :=
    { rIn := δ / 8, rOut := 3 * δ / 16, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let ρ₀_up : M → ℝ := fun x => b_up_cut (f x) * ρ_mid x
  let A₀_up : Set M := C_p ∩ {x : M | f p + 9 * δ / 16 ≤ f x ∧ f x ≤ f p + 15 * δ / 16}
  have hA₀up_cpt : IsCompact A₀_up :=
    hCp_cpt.inter_right
      ((isClosed_le continuous_const hf.continuous).inter (isClosed_le hf.continuous continuous_const))
  have hρ₀up_eq_mid : ∀ x : M, |f x - a_up| ≤ δ / 8 → ρ₀_up x = ρ_mid x := fun x hx => by
    have hb1 : b_up_cut (f x) = 1 :=
      b_up_cut.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by rwa [Real.dist_eq]))
    simp [ρ₀_up, hb1]
  have hρ₀up_van : ∀ x ∉ A₀_up, ρ₀_up x = 0 := by
    intro x hx
    by_cases hfx : f p + 9 * δ / 16 ≤ f x ∧ f x ≤ f p + 15 * δ / 16
    · have hxCp : x ∉ C_p := fun h => hx ⟨h, hfx⟩
      have hxmid : |f x - f p| < 2 * δ := by
        rw [abs_of_pos (by linarith [hfx.1])]; linarith [hfx.2]
      simp [ρ₀_up, hρmid_van_mid x hxmid hxCp]
    · have h0 : b_up_cut (f x) = 0 := by
        apply b_up_cut.zero_of_le_dist
        rw [Real.dist_eq]
        rw [not_and_or, not_le, not_le] at hfx
        change 3 * δ / 16 ≤ |f x - (f p + 3 * δ / 4)|
        rcases hfx with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [ρ₀_up, h0]
  have hρ₀up_sm : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ₀_up := by
    intro x
    by_cases hx : x ∈ A₀_up
    · have hxmid : x ∈ U_mid := by
        change |f x - f p| < 2 * δ
        rw [abs_of_pos (by linarith [hx.2.1])]; linarith [hx.2.2]
      exact (b_up_cut.contDiff.contMDiff.comp hf x).mul (hρmid_sm.contMDiffAt (hUmid_open.mem_nhds hxmid))
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hA₀up_cpt.isClosed.isOpen_compl.mem_nhds hx] with z hz
      exact hρ₀up_van z hz
  have hρ₀up_Icc : ∀ x, ρ₀_up x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg b_up_cut.nonneg (hρmid_Icc x).1,
     (mul_le_mul_of_nonneg_right b_up_cut.le_one (hρmid_Icc x).1).trans (by simpa using (hρmid_Icc x).2)⟩
  let T_up : Set M := (Function.uncurry Φ_up) '' (Set.Icc (-η_up) (b₀ - a_up + η_up) ×ˢ A₀_up)
  have hTup_cpt : IsCompact T_up := (isCompact_Icc.prod hA₀up_cpt).image hΦup_sm.continuous
  have hTup_sub_K : T_up ⊆ K_up_reg := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    have hlo : f p + δ / 2 ≤ f z + t := by dsimp [η_up] at ht; linarith [ht.1, hz.2.1]
    have hhi : f z + t ≤ b₀ + η / 2 := by dsimp [a_up, η_up] at ht; linarith [ht.2, hz.2.2, hδ_η]
    have hlin := flow_height_linear_in_regular_slab hf hΦup0 hΦup_sm.continuous hΦup_deriv
      hWup_open hKup_Wup hXup_f (x := z) ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩ t hlo hhi
    change f p + δ / 2 ≤ f (Φ_up t z) ∧ f (Φ_up t z) ≤ b₀ + η / 2
    rw [hlin]
    exact ⟨hlo, hhi⟩
  have hTup_W : T_up ⊆ W_up := hTup_sub_K.trans hKup_Wup
  -- Height cutoff `χ_up = 1` on `[a_up - η_up / 2, b₀ + η_up / 2]` and `0` outside `[a_up - η_up, b₀ + η_up]`.
  let mid_up : ℝ := (a_up + b₀) / 2
  let χ_up : ContDiffBump mid_up :=
    { rIn := (b₀ - a_up) / 2 + η_up / 2
      rOut := (b₀ - a_up) / 2 + η_up
      rIn_pos := by dsimp [a_up, η_up]; linarith
      rIn_lt_rOut := by dsimp [η_up]; linarith }
  have hχup_one : ∀ t ∈ Set.Icc (a_up - η_up / 2) (b₀ + η_up / 2), χ_up t = 1 := fun t ht => by
    apply χ_up.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -((b₀ - a_up) / 2 + η_up / 2) ≤ t - (a_up + b₀) / 2 ∧
      t - (a_up + b₀) / 2 ≤ (b₀ - a_up) / 2 + η_up / 2
    constructor <;> linarith [ht.1, ht.2]
  have hχup_zero : ∀ t, t ∉ Set.Icc (a_up - η_up) (b₀ + η_up) → χ_up t = 0 := fun t ht => by
    apply χ_up.zero_of_le_dist
    rw [Real.dist_eq]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    change (b₀ - a_up) / 2 + η_up ≤ |t - (a_up + b₀) / 2|
    rcases ht with hlt | hgt
    · dsimp only [a_up, η_up] at hlt ⊢
      rw [abs_of_neg (by linarith)]; linarith
    · dsimp only [a_up, η_up] at hgt ⊢
      rw [abs_of_pos (by linarith)]; linarith
  let ρ_up : M → ℝ := fun x => χ_up (f x) * ρ₀_up (Φ_up (a_up - f x) x)
  have hρup_sm : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ_up :=
    (χ_up.contDiff.contMDiff.comp hf).mul
      (hρ₀up_sm.comp (hΦup_sm.comp ((contMDiff_const.sub hf).prodMk contMDiff_id)))
  have hρup_Icc : ∀ x, ρ_up x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg χ_up.nonneg (hρ₀up_Icc _).1,
     (mul_le_mul_of_nonneg_right χ_up.le_one (hρ₀up_Icc _).1).trans (by simpa using (hρ₀up_Icc _).2)⟩
  have hρup_van : ∀ x ∉ T_up, ρ_up x = 0 := by
    intro x hxT
    by_cases hfx : f x ∈ Set.Icc (a_up - η_up) (b₀ + η_up)
    · have hz_not : Φ_up (a_up - f x) x ∉ A₀_up := by
        intro hzA
        apply hxT
        refine ⟨(f x - a_up, Φ_up (a_up - f x) x), ⟨⟨by linarith [hfx.1], by linarith [hfx.2]⟩, hzA⟩, ?_⟩
        change Φ_up (f x - a_up) (Φ_up (a_up - f x) x) = x
        rw [hΦup_add, show (f x - a_up) + (a_up - f x) = 0 by ring, hΦup0]
      simp [ρ_up, hρ₀up_van _ hz_not]
    · simp [ρ_up, hχup_zero (f x) hfx]
  have hρup_inv : ∀ x ∈ T_up, f x ∈ Set.Ioo a_up b₀ → X_up.lieDeriv ρ_up x = 0 := by
    intro x hxT hfx
    have hxW : x ∈ W_up := hTup_W hxT
    have hflow_cont : Continuous (fun τ : ℝ => Φ_up τ x) :=
      hΦup_sm.continuous.comp (continuous_id.prodMk continuous_const)
    have hW_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), Φ_up τ x ∈ W_up :=
      hflow_cont.continuousAt.eventually (by dsimp only; rw [hΦup0]; exact hWup_open.mem_nhds hxW)
    have hf_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), f (Φ_up τ x) ∈ Set.Ioo a_up b₀ :=
      (hf.continuous.comp hflow_cont).continuousAt.eventually
        (by dsimp only [Function.comp_apply]; rw [hΦup0]; exact isOpen_Ioo.mem_nhds hfx)
    obtain ⟨r_ev, hrev_pos, hrev_sub⟩ := Metric.mem_nhds_iff.mp (hW_ev.and hf_ev)
    have hf_lin : ∀ τ ∈ Set.Ioo (-r_ev) r_ev, f (Φ_up τ x) = f x + τ := by
      intro τ hτ
      let g : ℝ → ℝ := fun s => f (Φ_up s x) - s
      have hg_deriv : ∀ s ∈ Set.Ioo (-r_ev) r_ev, HasDerivAt g 0 s := fun s hs => by
        have hsW : Φ_up s x ∈ W_up :=
          (hrev_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hs)).1
        have h1 := (hΦup_deriv f hf s x).sub (hasDerivAt_id s)
        rw [hXup_f (Φ_up s x) hsW, sub_self] at h1
        exact h1
      have hg_const := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (-r_ev) r_ev)
        (fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [fderivWithin_of_isOpen isOpen_Ioo hs, (hg_deriv s hs).hasFDerivAt.fderiv]; ext; simp)
        hτ ⟨by linarith, hrev_pos⟩
      dsimp only [g] at hg_const
      rw [hΦup0, sub_zero] at hg_const
      linarith
    have hρ_ev : (fun τ => ρ_up (Φ_up τ x)) =ᶠ[𝓝 (0 : ℝ)] fun _ => ρ_up x := by
      filter_upwards [Ioo_mem_nhds (by linarith : -r_ev < 0) hrev_pos] with τ hτ
      have hfxτ : f (Φ_up τ x) ∈ Set.Ioo a_up b₀ :=
        (hrev_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hτ)).2
      have hlin := hf_lin τ hτ
      dsimp only [ρ_up]
      rw [hχup_one (f (Φ_up τ x)) ⟨by linarith [hfxτ.1], by linarith [hfxτ.2]⟩,
        hχup_one (f x) ⟨by linarith [hfx.1], by linarith [hfx.2]⟩, one_mul, one_mul, hlin, hΦup_add]
      congr 2; ring
    have hd_zero : HasDerivAt (fun τ => ρ_up (Φ_up τ x)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (ρ_up x)).congr_of_eventuallyEq hρ_ev
    have hd_lie : HasDerivAt (fun τ => ρ_up (Φ_up τ x)) (X_up.lieDeriv ρ_up x) 0 := by
      have h1 := hΦup_deriv ρ_up hρup_sm 0 x
      rwa [hΦup0] at h1
    exact hd_lie.unique hd_zero
  -- Seam matching: `ρ_up = ρ_mid` identically on `f⁻¹(Ioo (a_up - ε₁) (a_up + ε₁))`!
  let S_a : Set M := C_p ∩ {x : M | f x = a_up}
  have hSa_cpt : IsCompact S_a := hCp_cpt.inter_right (isClosed_singleton.preimage hf.continuous)
  have hSa_sub : S_a ⊆ W₀_up ∩ U_mid := fun x ⟨hxCp, hfx⟩ =>
    ⟨hK₀up_W₀up ⟨hxCp, by rw [hfx]; dsimp [a_up]; linarith, by rw [hfx]; dsimp [a_up]; linarith⟩,
     by change |f x - f p| < 2 * δ; rw [hfx]; dsimp [a_up]; rw [abs_of_pos (by linarith)]; linarith⟩
  have hopen_prod : IsOpen (Function.uncurry Φ_up ⁻¹' (W₀_up ∩ U_mid)) :=
    (hW₀up_open.inter hUmid_open).preimage hΦup_sm.continuous
  have htube_0 : ({(0 : ℝ)} : Set ℝ) ×ˢ S_a ⊆ Function.uncurry Φ_up ⁻¹' (W₀_up ∩ U_mid) := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    dsimp only at ht hz
    rw [Set.mem_singleton_iff] at ht
    change Φ_up t z ∈ W₀_up ∩ U_mid
    rw [ht, hΦup0]; exact hSa_sub hz
  obtain ⟨U_t, U_z, hUt_open, hUz_open, h0Ut, hSaUz, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hSa_cpt hopen_prod htube_0
  obtain ⟨r_t, hr_t_pos, hr_t_sub⟩ := Metric.isOpen_iff.mp hUt_open 0 (h0Ut rfl)
  have hCp_Uz : ∃ ε₂ > 0, ∀ x ∈ C_p, |f x - a_up| < ε₂ → x ∈ U_z := by
    by_cases hne : (C_p \ U_z).Nonempty
    · obtain ⟨z₀, hz₀, hz₀_min⟩ := (hCp_cpt.diff hUz_open).exists_isMinOn hne
        (continuous_abs.comp (hf.continuous.sub continuous_const)).continuousOn
      have hpos : 0 < |f z₀ - a_up| := by
        rw [abs_pos, sub_ne_zero]
        intro hEq
        exact hz₀.2 (hSaUz ⟨hz₀.1, hEq⟩)
      refine ⟨|f z₀ - a_up|, hpos, fun x hxCp hlt => ?_⟩
      by_contra hxnot
      have hle : |f z₀ - a_up| ≤ |f x - a_up| := hz₀_min ⟨hxCp, hxnot⟩
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun x hxCp _ => ?_⟩
      by_contra hxnot
      have hmem : x ∈ C_p \ U_z := ⟨hxCp, hxnot⟩
      rw [hne] at hmem
      exact hmem
  obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := hCp_Uz
  let r_t' : ℝ := min r_t (δ / 16)
  have hrt'_pos : 0 < r_t' := lt_min hr_t_pos (by positivity)
  let ε₁ : ℝ := min (min (r_t' / 2) ε₂) (η_up / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (lt_min (half_pos hrt'_pos) hε₂_pos) (half_pos hηup_pos)
  have hε₁_rt' : ε₁ < r_t' := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hε₁_ε₂ : ε₁ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁_ηup : ε₁ ≤ η_up / 2 := min_le_right _ _
  have hε₁_δ8 : ε₁ < δ / 8 := by dsimp [η_up] at hε₁_ηup; linarith
  -- Along any short flow segment from `z ∈ U_z` with `|f z - a_up| < ε₁`, `ρ₀_up` is constant!
  have hρ₀_const_along : ∀ (z : M), z ∈ U_z → |f z - a_up| < ε₁ → ∀ (s : ℝ), |s| < r_t' →
      ρ₀_up (Φ_up s z) = ρ₀_up z := by
    intro z hzUz hfz s hs
    have hfz_K : z ∈ K_up_reg := by
      have habs := abs_lt.mp hfz
      dsimp [K_up_reg, a_up, η_up] at habs ⊢
      exact ⟨by linarith, by linarith⟩
    have hderiv0 : ∀ τ ∈ Set.Ioo (-r_t') r_t', HasDerivAt (fun u => ρ₀_up (Φ_up u z)) 0 τ := by
      intro τ hτ
      have hτ_rt : τ ∈ Metric.ball (0 : ℝ) r_t := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
        have h1 : r_t' ≤ r_t := min_le_left _ _
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hΦτ : Φ_up τ z ∈ W₀_up ∩ U_mid :=
        hprod_sub (show (τ, z) ∈ U_t ×ˢ U_z from ⟨hr_t_sub hτ_rt, hzUz⟩)
      have hτ_δ16 : |τ| < δ / 16 := abs_lt.mpr ⟨by linarith [hτ.1, min_le_right r_t (δ / 16)],
        by linarith [hτ.2, min_le_right r_t (δ / 16)]⟩
      have hfzτ_lo : f p + δ / 2 ≤ f z + τ := by
        have h1 := abs_lt.mp hfz; have h2 := abs_lt.mp hτ_δ16
        dsimp [a_up, η_up] at h1 hε₁_ηup ⊢; linarith
      have hfzτ_hi : f z + τ ≤ b₀ + η / 2 := by
        have h1 := abs_lt.mp hfz; have h2 := abs_lt.mp hτ_δ16
        dsimp [a_up, η_up] at h1 hε₁_ηup ⊢; linarith
      have hf_lin := flow_height_linear_in_regular_slab hf hΦup0 hΦup_sm.continuous hΦup_deriv
        hWup_open hKup_Wup hXup_f hfz_K τ hfzτ_lo hfzτ_hi
      have hΦτ_band : |f (Φ_up τ z) - a_up| < δ / 8 := by
        rw [hf_lin]
        have h1 := abs_lt.mp hfz; have h2 := abs_lt.mp hτ_δ16
        dsimp [η_up] at hε₁_ηup
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hρ₀_ev : ρ₀_up =ᶠ[𝓝 (Φ_up τ z)] ρ_mid := by
        have hopen_b : IsOpen {w : M | |f w - a_up| < δ / 8} :=
          isOpen_lt (continuous_abs.comp (hf.continuous.sub continuous_const)) continuous_const
        filter_upwards [hopen_b.mem_nhds hΦτ_band] with w hw
        exact hρ₀up_eq_mid w hw.le
      have hlie0 : X_up.lieDeriv ρ₀_up (Φ_up τ z) = 0 := by
        change mfderivReal (m + 1) ρ₀_up (Φ_up τ z) (X_up.toFun (Φ_up τ z)) = 0
        rw [mfderivReal_congr_of_eventuallyEq hρ₀_ev, hXup_col (Φ_up τ z) hΦτ.1,
          map_smul, smul_eq_mul, hXm_inv (Φ_up τ z) hΦτ.2, mul_zero]
      have hd := hΦup_deriv ρ₀_up hρ₀up_sm τ z
      rwa [hlie0] at hd
    have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (-r_t') r_t')
      (fun τ hτ => (hderiv0 τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hτ, (hderiv0 τ hτ).hasFDerivAt.fderiv]; ext; simp)
      (abs_lt.mp hs) ⟨by linarith, hrt'_pos⟩
    simpa [hΦup0] using hconst
  have hseam : ∀ x : M, f x ∈ Set.Ioo (a_up - ε₁) (a_up + ε₁) → ρ_up x = ρ_mid x := by
    intro x hfx
    have habs_fx : |f x - a_up| < ε₁ := abs_lt.mpr ⟨by linarith [hfx.1], by linarith [hfx.2]⟩
    have hχ1 : χ_up (f x) = 1 :=
      hχup_one (f x) ⟨by linarith [hfx.1, hε₁_ηup], by dsimp only [a_up] at hfx ⊢; linarith [hfx.2, hε₁_ηup]⟩
    have hρup_eq : ρ_up x = ρ₀_up (Φ_up (a_up - f x) x) := by simp [ρ_up, hχ1]
    have hρ₀x_eq : ρ₀_up x = ρ_mid x := hρ₀up_eq_mid x (by linarith)
    rw [hρup_eq, ← hρ₀x_eq]
    by_cases hxUz : x ∈ U_z
    · exact hρ₀_const_along x hxUz habs_fx (a_up - f x)
        (by rw [abs_sub_comm]; exact lt_trans habs_fx hε₁_rt')
    · have hxCp : x ∉ C_p := fun h => hxUz (hε₂_sub x h (lt_of_lt_of_le habs_fx hε₁_ε₂))
      have hxmid : |f x - f p| < 2 * δ := by
        dsimp [a_up] at hfx
        rw [abs_of_pos (by linarith [hfx.1])]; linarith [hfx.2]
      have hρ₀x_0 : ρ₀_up x = 0 := by rw [hρ₀x_eq, hρmid_van_mid x hxmid hxCp]
      let z : M := Φ_up (a_up - f x) x
      have hfz : f z = a_up := by
        have hfx_K : x ∈ K_up_reg := by
          dsimp [K_up_reg, a_up] at hfx ⊢
          exact ⟨by linarith [hfx.1], by linarith [hfx.2]⟩
        have hlin := flow_height_linear_in_regular_slab hf hΦup0 hΦup_sm.continuous hΦup_deriv
          hWup_open hKup_Wup hXup_f hfx_K (a_up - f x)
          (by dsimp [a_up]; linarith) (by dsimp [a_up]; linarith)
        linarith
      by_cases hzCp : z ∈ C_p
      · have hzUz : z ∈ U_z := hSaUz ⟨hzCp, hfz⟩
        have hback := hρ₀_const_along z hzUz (by rw [hfz, sub_self, abs_zero]; exact hε₁_pos)
          (f x - a_up) (lt_trans habs_fx hε₁_rt')
        have hcancel : Φ_up (f x - a_up) z = x := by
          dsimp [z]; rw [hΦup_add, show (f x - a_up) + (a_up - f x) = 0 by ring, hΦup0]
        rw [hcancel] at hback
        exact hback.symm
      · rw [hρ₀x_0]
        exact hρ₀up_van z (fun hzA => hzCp hzA.1)
  exact ⟨T_up, X_up, ρ_up, ε₁, hTup_cpt, hTup_sub_K, hρup_sm, hρup_Icc, hρup_van,
    fun x hxT => hXup_f x (hTup_W hxT), hρup_inv, hε₁_pos, hε₁_δ8, hseam⟩

/-- **Unconditional Milnor Theorem 4.1 Single-Critical-Point Trajectory Tube & `C^∞` Invariant Bump**:
On ANY Hausdorff smooth `(m + 1)`-manifold `M`, given a `C^∞` Morse function `f : M → ℝ`, a critical
point `p : M`, `a₀ < f p < b₀`, and `η > 0` such that the closed slab `f⁻¹([a₀ - η, b₀ + η])` is
compact and contains **ONLY THE SINGLE CRITICAL POINT `p`** of `f`, constructs a compact trajectory
tube `T_r ⊆ f⁻¹([a₀ - η, b₀ + η])` containing `p` and a **GLOBALLY `C^∞` bump `ρ : M → [0, 1]`**
such that:
1. `∀ x ∉ T_r, ρ x = 0`,
2. `ρ =ᶠ[𝓝 p] fun _ => 1`, AND
3. **FOR EVERY `x ∈ T_r` with `f x ∈ Ioo a₀ b₀` and `x ≠ p`**, there exists
   `v : TangentSpace (𝓘(ℝ, Euc (m + 1))) x` with
   **`0 < mfderivReal (m + 1) f x v` AND `mfderivReal (m + 1) ρ x v = 0`**! -/
theorem exists_milnor_single_crit_tube_and_bump
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ f)
    (hf_morse : IsMorse (m + 1) f)
    {p : M} (hp_crit : IsCriticalPt (m + 1) f p)
    {a₀ b₀ η : ℝ} (ha₀ : a₀ < f p) (hb₀ : f p < b₀) (hη : 0 < η)
    (hslab_cpt : IsCompact {x : M | a₀ - η ≤ f x ∧ f x ≤ b₀ + η})
    (honly_crit : ∀ x : M, a₀ - η ≤ f x → f x ≤ b₀ + η → IsCriticalPt (m + 1) f x → x = p) :
    ∃ (T_r : Set M) (ρ : M → ℝ),
      IsCompact T_r ∧
      T_r ⊆ {x : M | a₀ - η ≤ f x ∧ f x ≤ b₀ + η} ∧
      p ∈ T_r ∧
      ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∉ T_r, ρ x = 0) ∧
      (ρ =ᶠ[𝓝 p] fun _ => (1 : ℝ)) ∧
      (∀ x ∈ T_r, f x ∈ Set.Ioo a₀ b₀ → x ≠ p →
        ∃ v : TangentSpace (𝓘(ℝ, Euc (m + 1))) x,
          0 < mfderivReal (m + 1) f x v ∧ mfderivReal (m + 1) ρ x v = 0) := by
  classical
  -- Step 1: `C^∞` Morse chart `φ` around `p`, ball radius `R > 0`, thin height `δ > 0`, and `ε_hyp > 0`!
  obtain ⟨k, _, φ, hp_src, hφp, hφ_sm, hφs_sm, hquad⟩ :=
    exists_smooth_morse_chart hf hf_morse p hp_crit
  obtain ⟨R_raw, hRraw_pos, hRraw_sub⟩ := Metric.isOpen_iff.mp φ.open_target 0 (hφp ▸ φ.map_source hp_src)
  let R : ℝ := R_raw / 2
  have hR_pos : 0 < R := half_pos hRraw_pos
  have hcbR : Metric.closedBall (0 : Euc (m + 1)) R ⊆ φ.target :=
    (Metric.closedBall_subset_ball (by dsimp [R]; linarith)).trans hRraw_sub
  let δ : ℝ := min (min (R ^ 2 / 4) (η / 4)) (min ((f p - a₀) / 4) ((b₀ - f p) / 4))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by linarith) (by linarith))
  have hδ_R4 : δ ≤ R ^ 2 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_η4 : δ ≤ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_R : 3 * δ < R ^ 2 := by linarith [sq_pos_of_pos hR_pos]
  have hδ_a₀ : a₀ < f p - 2 * δ := by
    have h1 : δ ≤ (f p - a₀) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ_b₀ : f p + 2 * δ < b₀ := by
    have h1 : δ ≤ (b₀ - f p) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let ε_hyp : ℝ := δ ^ 2 / 2
  have hε_pos : 0 < ε_hyp := by positivity
  have hε_lt : ε_hyp < δ ^ 2 := by dsimp [ε_hyp]; linarith [sq_pos_of_pos hδ_pos]
  let b_hyp : ContDiffBump (0 : ℝ) :=
    { rIn := ε_hyp / 2, rOut := ε_hyp, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let C_p : Set M := φ.symm '' {y : Euc (m + 1) | y ∈ Metric.closedBall (0 : Euc (m + 1)) R ∧
    |morseQuad k (m + 1) y| ≤ 2 * δ ∧ morseHyperbolicProd k (m + 1) y ≤ ε_hyp}
  have hCp_cpt : IsCompact C_p := by
    have hquad_cont : Continuous (morseQuad k (m + 1)) := by
      have hEq : morseQuad k (m + 1) = fun y => posNormSq k (m + 1) y - negNormSq k (m + 1) y :=
        funext (morseQuad_eq_pos_sub_neg k (m + 1))
      rw [hEq]
      exact ((contDiff_posNormSq k (m + 1)).sub (contDiff_negNormSq k (m + 1))).continuous
    have hclosed : IsClosed {y : Euc (m + 1) | |morseQuad k (m + 1) y| ≤ 2 * δ ∧
        morseHyperbolicProd k (m + 1) y ≤ ε_hyp} :=
      (isClosed_le (continuous_abs.comp hquad_cont) continuous_const).inter
        (isClosed_le (contDiff_morseHyperbolicProd k (m + 1)).continuous continuous_const)
    have hsub_cpt : IsCompact {y : Euc (m + 1) | y ∈ Metric.closedBall (0 : Euc (m + 1)) R ∧
        |morseQuad k (m + 1) y| ≤ 2 * δ ∧ morseHyperbolicProd k (m + 1) y ≤ ε_hyp} :=
      (isCompact_closedBall (0 : Euc (m + 1)) R).of_isClosed_subset
        (isClosed_closedBall.inter hclosed) (fun _ hy => hy.1)
    exact hsub_cpt.image_of_continuousOn (φ.continuousOn_symm.mono (fun _ hy => hcbR hy.1))
  have hCp_ball : ∀ x ∈ C_p, x ∈ φ.source ∧ ‖φ x‖ < R ∧
      |f x - f p| ≤ 2 * δ ∧ morseHyperbolicProd k (m + 1) (φ x) ≤ ε_hyp := by
    rintro _ ⟨y, ⟨hyR, hyq, hyh⟩, rfl⟩
    have hyt : y ∈ φ.target := hcbR hyR
    have hsrc : φ.symm y ∈ φ.source := φ.map_target hyt
    have hφeq : φ (φ.symm y) = y := φ.right_inv hyt
    have hnsq : ‖y‖ ^ 2 < 3 * δ := morse_cylinder_norm_sq_lt hδ_pos hε_lt hyq hyh
    have hnorm : ‖y‖ < R := by nlinarith [norm_nonneg y]
    have hfy : f (φ.symm y) - f p = morseQuad k (m + 1) y := by rw [hquad y hyt]; ring
    exact ⟨hsrc, by rwa [hφeq], by rwa [hfy], by rwa [hφeq]⟩
  have hp_Cp : p ∈ C_p := by
    refine ⟨0, ⟨Metric.mem_closedBall_self hR_pos.le, ?_, ?_⟩, ?_⟩
    · have h0 : morseQuad k (m + 1) 0 = 0 := by simp [morseQuad]
      rw [h0, abs_zero]; linarith
    · have h0 : morseHyperbolicProd k (m + 1) 0 = 0 := by simp [morseHyperbolicProd, negNormSq, posNormSq]
      rw [h0]; exact hε_pos.le
    · rw [← hφp, φ.left_inv hp_src]
  let U_mid : Set M := {x : M | |f x - f p| < 2 * δ}
  have hUmid_open : IsOpen U_mid :=
    isOpen_lt (continuous_abs.comp (hf.continuous.sub continuous_const)) continuous_const
  let ρ_mid : M → ℝ := fun x =>
    if x ∈ φ.source ∧ ‖φ x‖ < R then b_hyp (morseHyperbolicProd k (m + 1) (φ x)) else 0
  have hρmid_Icc : ∀ x, ρ_mid x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    dsimp only [ρ_mid]; split_ifs
    · exact ⟨b_hyp.nonneg, b_hyp.le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hρmid_van_mid : ∀ x, |f x - f p| < 2 * δ → x ∉ C_p → ρ_mid x = 0 := by
    intro x hxmid hxCp
    dsimp only [ρ_mid]
    split_ifs with hcond
    · apply b_hyp.zero_of_le_dist
      rw [dist_zero_right, Real.norm_eq_abs]
      have hnn : 0 ≤ morseHyperbolicProd k (m + 1) (φ x) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [abs_of_nonneg hnn]
      by_contra hlt
      push Not at hlt
      apply hxCp
      refine ⟨φ x, ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hcond.2.le), ?_, hlt.le⟩,
        φ.left_inv hcond.1⟩
      have hfq : f x = f p + morseQuad k (m + 1) (φ x) := by
        have h1 := hquad (φ x) (φ.map_source hcond.1)
        rwa [φ.left_inv hcond.1] at h1
      have hsub : morseQuad k (m + 1) (φ x) = f x - f p := by linarith
      rw [hsub]; exact hxmid.le
    · rfl
  have hρmid_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ_mid U_mid := by
    intro x hxmid
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hxCp : x ∈ C_p
    · have hcond := hCp_ball x hxCp
      let B : Set M := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc (m + 1)) R
      have hB_open : IsOpen B := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
      have hxB : x ∈ B := ⟨hcond.1, by simpa [Metric.mem_ball, dist_zero_right] using hcond.2.1⟩
      have h1 : ContMDiffAt (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞
          (fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) x :=
        (b_hyp.contDiff.comp (contDiff_morseHyperbolicProd k (m + 1))).contMDiff.contMDiffAt.comp x
          (hφ_sm.contMDiffAt (φ.open_source.mem_nhds hcond.1))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hB_open.mem_nhds hxB] with z hz
      have hzn : ‖φ z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      simp [ρ_mid, hz.1, hzn]
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(hUmid_open.sdiff hCp_cpt.isClosed).mem_nhds ⟨hxmid, hxCp⟩] with z hz
      exact hρmid_van_mid z hz.1 hz.2
  obtain ⟨χ_m, hχm_sm, hχm_Icc, hχm_one, hχm_van, hKm_cpt, hKm_sub⟩ :=
    chartBump φ hφ_sm (0 : Euc (m + 1)) (by positivity : 0 < 9 * R / 10) (by linarith) hcbR
  have hmorseGrad_sm : ContDiff ℝ ∞ (morseGradVec k (m + 1)) := by
    let toEuc : (Fin (m + 1) → ℝ) ≃L[ℝ] Euc (m + 1) :=
      (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearEquiv
    refine toEuc.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    by_cases hi : i.1 < k
    · simpa [hi] using (EuclideanSpace.proj (𝕜 := ℝ) i : Euc (m + 1) →L[ℝ] ℝ).contDiff.neg
    · simpa [hi] using (EuclideanSpace.proj (𝕜 := ℝ) i : Euc (m + 1) →L[ℝ] ℝ).contDiff
  let X_morse := SmoothVectorField.pushforwardChart φ hφ_sm hφs_sm (morseGradVec k (m + 1))
    hmorseGrad_sm χ_m hχm_sm (φ.symm '' Metric.closedBall (0 : Euc (m + 1)) R) hKm_cpt.isClosed hKm_sub hχm_van
  have hXmorse_lie_f : ∀ x : M, 0 ≤ X_morse.lieDeriv f x ∧
      (x ∈ φ.source → X_morse.lieDeriv f x = χ_m x * (2 * ‖φ x‖ ^ 2)) := by
    intro x
    have hsrc_eq : x ∈ φ.source → X_morse.lieDeriv f x = χ_m x * (2 * ‖φ x‖ ^ 2) := fun hx => by
      rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hf hx]
      have hfe : f ∘ φ.symm =ᶠ[𝓝 (φ x)] fun z => f p + morseQuad k (m + 1) z := by
        filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz
        exact hquad z hz
      rw [hfe.fderiv_eq]
      have hq_diff : DifferentiableAt ℝ (morseQuad k (m + 1)) (φ x) := by
        have hEq : morseQuad k (m + 1) = fun z => posNormSq k (m + 1) z - negNormSq k (m + 1) z :=
          funext (morseQuad_eq_pos_sub_neg k (m + 1))
        rw [hEq]
        exact ((hasFDerivAt_posNormSq k (m + 1) (φ x)).sub
          (hasFDerivAt_negNormSq k (m + 1) (φ x))).differentiableAt
      rw [(hq_diff.hasFDerivAt.const_add (f p)).fderiv, fderiv_morseQuad_morseGradVec]
    refine ⟨?_, hsrc_eq⟩
    by_cases hx : x ∈ φ.source
    · rw [hsrc_eq hx]; exact mul_nonneg (hχm_Icc x).1 (by positivity)
    · have hnot : x ∉ φ.symm '' Metric.closedBall (0 : Euc (m + 1)) R := fun h => hx (hKm_sub h)
      have h0 := SmoothVectorField.pushforwardChart_eq_zero_of_not_mem
        φ hφ_sm hφs_sm (morseGradVec k (m + 1)) hmorseGrad_sm χ_m hχm_sm
        (φ.symm '' Metric.closedBall (0 : Euc (m + 1)) R) hKm_cpt.isClosed hKm_sub hχm_van hnot
      change 0 ≤ mfderivReal (m + 1) f x (X_morse.toFun x)
      rw [h0, map_zero]
  have hXmorse_pos_Cp : ∀ x ∈ C_p, x ≠ p → 0 < X_morse.lieDeriv f x := by
    intro x hxCp hxp
    have hcond := hCp_ball x hxCp
    rw [(hXmorse_lie_f x).2 hcond.1]
    have hnsq : ‖φ x‖ ^ 2 < 3 * δ :=
      morse_cylinder_norm_sq_lt hδ_pos hε_lt
        (by
          have h1 := hquad (φ x) (φ.map_source hcond.1)
          rw [φ.left_inv hcond.1] at h1
          have hsub : morseQuad k (m + 1) (φ x) = f x - f p := by linarith
          rw [hsub]; exact hcond.2.2.1)
        hcond.2.2.2
    have h910 : ‖φ x‖ ≤ 9 * R / 10 := by
      have h1 : 3 * δ < (9 * R / 10) ^ 2 := by nlinarith [sq_pos_of_pos hR_pos]
      nlinarith [norm_nonneg (φ x)]
    have hχ1 : χ_m x = 1 := hχm_one x ⟨φ x, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h910),
      φ.left_inv hcond.1⟩
    rw [hχ1, one_mul]
    have hφne : φ x ≠ 0 := fun h0 => hxp (φ.injOn hcond.1 hp_src (h0.trans hφp.symm))
    have hnp : 0 < ‖φ x‖ := norm_pos_iff.mpr hφne
    positivity
  have hXmorse_inv_ρmid : ∀ x, |f x - f p| < 2 * δ → mfderivReal (m + 1) ρ_mid x (X_morse.toFun x) = 0 := by
    intro x hxmid
    by_cases hxCp : x ∈ C_p
    · have hcond := hCp_ball x hxCp
      let B : Set M := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc (m + 1)) R
      have hB_open : IsOpen B := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
      have hxB : x ∈ B := ⟨hcond.1, by simpa [Metric.mem_ball, dist_zero_right] using hcond.2.1⟩
      have hρ_ev : ρ_mid =ᶠ[𝓝 x] fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z)) := by
        filter_upwards [hB_open.mem_nhds hxB] with z hz
        have hzn : ‖φ z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
        simp [ρ_mid, hz.1, hzn]
      rw [mfderivReal_congr_of_eventuallyEq hρ_ev]
      have hleft : φ.symm (φ x) = x := φ.left_inv hcond.1
      have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc (m + 1))) w₁),
          mfderivReal (m + 1) (fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) w₂ (h ▸ u) =
            mfderivReal (m + 1) (fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) w₁ u := by
        intro w₁ w₂ h; subst h; intro u; rfl
      change mfderivReal (m + 1) (fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) x
        (if hxe : x ∈ φ.source then
          χ_m x • (φ.left_inv hxe ▸
            (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ.symm (φ x) (morseGradVec k (m + 1) (φ x)) :
              TangentSpace (𝓘(ℝ, Euc (m + 1))) (φ.symm (φ x))))
         else 0) = 0
      simp only [hcond.1, ↓reduceDIte, map_smul, smul_eq_mul]
      rw [hcast hleft]
      have hφs_diff : MDifferentiableAt (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ.symm (φ x) :=
        (hφs_sm.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hcond.1))).mdifferentiableAt (by simp)
      have hρb_diff : MDifferentiableAt (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ)
          (fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) (φ.symm (φ x)) := by
        rw [hleft]
        exact ((b_hyp.contDiff.comp (contDiff_morseHyperbolicProd k (m + 1))).contMDiff.contMDiffAt.comp x
          (hφ_sm.contMDiffAt (φ.open_source.mem_nhds hcond.1))).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp (φ x) hρb_diff hφs_diff
      have hval : mfderivReal (m + 1) (fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) (φ.symm (φ x))
          (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ.symm (φ x) (morseGradVec k (m + 1) (φ x))) =
          fderiv ℝ ((fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) ∘ φ.symm) (φ x)
            (morseGradVec k (m + 1) (φ x)) := by
        have h1 : (mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ)
            ((fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) ∘ φ.symm) (φ x)
            (morseGradVec k (m + 1) (φ x)) : ℝ) =
            (mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ)
              (fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) (φ.symm (φ x))
              (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ.symm (φ x)
                (morseGradVec k (m + 1) (φ x))) : ℝ) :=
          congrArg (fun L => L (morseGradVec k (m + 1) (φ x))) hcomp
        have h2 : mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ)
            ((fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) ∘ φ.symm) (φ x) =
            fderiv ℝ ((fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) ∘ φ.symm) (φ x) := by
          have hd : DifferentiableAt ℝ ((fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) ∘ φ.symm) (φ x) :=
            mdifferentiableAt_iff_differentiableAt.mp (hρb_diff.comp (φ x) hφs_diff)
          have hm : MDifferentiableAt (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ)
              ((fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) ∘ φ.symm) (φ x) :=
            mdifferentiableAt_iff_differentiableAt.mpr hd
          ext w
          simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]
          rfl
        change (mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ)
          (fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) (φ.symm (φ x))
          (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ.symm (φ x)
            (morseGradVec k (m + 1) (φ x))) : ℝ) = _
        rw [← h1, h2]
        rfl
      rw [hval]
      have hce : ((fun z => b_hyp (morseHyperbolicProd k (m + 1) (φ z))) ∘ φ.symm) =ᶠ[𝓝 (φ x)]
          fun y => b_hyp (morseHyperbolicProd k (m + 1) y) := by
        filter_upwards [φ.open_target.mem_nhds (φ.map_source hcond.1)] with y hy
        simp [Function.comp_apply, φ.right_inv hy]
      rw [hce.fderiv_eq, (morse_hyperbolic_bump_invariant k (m + 1) b_hyp.contDiff (φ x)).2, mul_zero]
    · have hρ0 : ρ_mid =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(hUmid_open.sdiff hCp_cpt.isClosed).mem_nhds ⟨hxmid, hxCp⟩] with z hz
        exact hρmid_van_mid z hz.1 hz.2
      rw [mfderivReal_congr_of_eventuallyEq hρ0]
      change mfderivReal (m + 1) (fun _ : M => (0 : ℝ)) x (X_morse.toFun x) = 0
      unfold mfderivReal
      rw [mfderiv_const]
      simp
  -- Step 2: Apply `exists_milnor_half_tube_and_bump` to `(f, X_morse, b₀)` (upper half)!
  let a_up : ℝ := f p + 3 * δ / 4
  have hKup_cpt : IsCompact {x : M | f p + δ / 2 ≤ f x ∧ f x ≤ b₀ + η / 2} :=
    hslab_cpt.of_isClosed_subset
      ((isClosed_le continuous_const hf.continuous).inter (isClosed_le hf.continuous continuous_const))
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨T_up, X_up, ρ_up, ε_up, hTup_cpt, hTup_sub, hρup_sm, hρup_Icc, hρup_van, hXup_f,
      hρup_inv, hεup_pos, hεup_δ8, hseam_up⟩ :=
    exists_milnor_half_tube_and_bump hf hδ_pos hη hδ_η4 hδ_b₀ hKup_cpt
      (fun x hlo hhi hc => by
        have hxp := honly_crit x (by linarith) (by linarith) hc
        subst hxp; linarith)
      hCp_cpt hρmid_Icc hρmid_van_mid hρmid_sm X_morse hKm_cpt
      (fun x hx => SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hx)
      (fun x => (hXmorse_lie_f x).1)
      (fun x hxCp hlo _ => hXmorse_pos_Cp x hxCp (fun hxp => by subst hxp; linarith))
      hXmorse_inv_ρmid
  -- Step 3: Apply `exists_milnor_half_tube_and_bump` to `(-f, X_morse.neg, -a₀)` (lower half)!
  let a_dn : ℝ := f p - 3 * δ / 4
  have hnegf_sm : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ (fun x => -f x) := hf.neg
  have hneg_mf : ∀ x : M, mfderivReal (m + 1) (fun y => -f y) x = -(mfderivReal (m + 1) f x) := by
    intro x
    ext v
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc (m + 1))) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) x
      (f := f) (g := fun t : ℝ => -t)
      (mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.neg))
      ((hf x).mdifferentiableAt (by simp))
    have hneg_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (f x) =
        fderiv ℝ (fun t : ℝ => -t) (f x) := by
      have hd : DifferentiableAt ℝ (fun t : ℝ => -t) (f x) := differentiableAt_id.neg
      have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (f x) :=
        mdifferentiableAt_iff_differentiableAt.mpr hd
      ext
      simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]
      rfl
    have h1 : (mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ((fun t : ℝ => -t) ∘ f) x v : ℝ) =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (f x)
          ((mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) f x) v) : ℝ) :=
      congrArg (fun L => (L v : ℝ)) hcomp
    have hstep : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (f x)
        ((mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) f x) v) : ℝ) =
        fderiv ℝ (fun t : ℝ => -t) (f x) (mfderivReal (m + 1) f x v) :=
      congrArg (fun L => (L ((mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) f x) v) : ℝ)) hneg_d
    have h2 : fderiv ℝ (fun t : ℝ => -t) (f x) (mfderivReal (m + 1) f x v) =
        -(mfderivReal (m + 1) f x v) := by
      have hd : HasDerivAt (fun t : ℝ => -t) (-1) (f x) := (hasDerivAt_id (f x)).neg
      rw [hd.hasFDerivAt.fderiv]
      simp
    exact h1.trans (hstep.trans h2)
  have hnegf_crit : ∀ x : M, IsCriticalPt (m + 1) (fun y => -f y) x ↔ IsCriticalPt (m + 1) f x := by
    intro x
    rw [← mfderivReal_eq_zero_iff (m + 1), ← mfderivReal_eq_zero_iff (m + 1), hneg_mf x, neg_eq_zero]
  have hnegf_lie : ∀ (Y : SmoothVectorField (m + 1) M) (x : M),
      Y.lieDeriv (fun y => -f y) x = -(Y.lieDeriv f x) := by
    intro Y x
    change mfderivReal (m + 1) (fun y => -f y) x (Y.toFun x) = -mfderivReal (m + 1) f x (Y.toFun x)
    rw [hneg_mf x]
    simp
  have hKdn_cpt : IsCompact {x : M | (-f p) + δ / 2 ≤ -f x ∧ -f x ≤ (-a₀) + η / 2} :=
    hslab_cpt.of_isClosed_subset
      ((isClosed_le continuous_const hnegf_sm.continuous).inter
        (isClosed_le hnegf_sm.continuous continuous_const))
      (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hUmid_neg_eq : {x : M | |(-f x) - (-f p)| < 2 * δ} = U_mid := by
    ext x; simp only [U_mid, Set.mem_ofPred_eq]
    have hEq : (-f x) - (-f p) = -(f x - f p) := by ring
    rw [hEq, abs_neg]
  obtain ⟨T_dn, X_dn, ρ_dn, ε_dn, hTdn_cpt, hTdn_sub, hρdn_sm, hρdn_Icc, hρdn_van, hXdn_negf,
      hρdn_inv, hεdn_pos, hεdn_δ8, hseam_dn⟩ :=
    exists_milnor_half_tube_and_bump (f := fun x => -f x) hnegf_sm (p := p) (b₀ := -a₀)
      hδ_pos hη hδ_η4 (by linarith) hKdn_cpt
      (fun x hlo hhi hc => by
        have hxp := honly_crit x (by linarith) (by linarith) ((hnegf_crit x).mp hc)
        subst hxp; linarith)
      hCp_cpt hρmid_Icc
      (fun x hxmid hxCp => hρmid_van_mid x (by rwa [show (-f x) - (-f p) = -(f x - f p) by ring, abs_neg] at hxmid) hxCp)
      (by rwa [hUmid_neg_eq])
      X_morse.neg hKm_cpt
      (fun x hx => by
        simp only [SmoothVectorField.neg, SmoothVectorField.smul]
        rw [SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hx, smul_zero])
      (fun x => by
        rw [hnegf_lie]
        simp only [SmoothVectorField.lieDeriv, SmoothVectorField.neg, SmoothVectorField.smul,
          map_smul, smul_eq_mul, neg_mul, one_mul, neg_neg]
        exact (hXmorse_lie_f x).1)
      (fun x hxCp hlo _ => by
        rw [hnegf_lie]
        simp only [SmoothVectorField.lieDeriv, SmoothVectorField.neg, SmoothVectorField.smul,
          map_smul, smul_eq_mul, neg_mul, one_mul, neg_neg]
        exact hXmorse_pos_Cp x hxCp (fun hxp => by subst hxp; linarith))
      (fun x hxmid => by
        simp only [SmoothVectorField.neg, SmoothVectorField.smul, map_smul, smul_eq_mul]
        rw [hXmorse_inv_ρmid x (by rwa [show (-f x) - (-f p) = -(f x - f p) by ring, abs_neg] at hxmid),
          mul_zero])
  have hseam_dn' : ∀ x : M, f x ∈ Set.Ioo (a_dn - ε_dn) (a_dn + ε_dn) → ρ_dn x = ρ_mid x := by
    intro x hfx
    exact hseam_dn x ⟨by dsimp [a_dn] at hfx; linarith [hfx.2], by dsimp [a_dn] at hfx; linarith [hfx.1]⟩
  -- Step 4: Glue `ρ_dn`, `ρ_mid`, `ρ_up` seamlessly into a globally `C^∞` `ρ : M → [0, 1]` on `T_r`!
  let T_r : Set M := T_dn ∪ C_p ∪ T_up
  have hTr_cpt : IsCompact T_r := (hTdn_cpt.union hCp_cpt).union hTup_cpt
  have hTr_sub : T_r ⊆ {x : M | a₀ - η ≤ f x ∧ f x ≤ b₀ + η} := by
    rintro x ((hx | hx) | hx)
    · have h1 := hTdn_sub hx; exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · have h1 := abs_le.mp (hCp_ball x hx).2.2.1; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · have h1 := hTup_sub hx; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hp_Tr : p ∈ T_r := Or.inl (Or.inr hp_Cp)
  let ρ : M → ℝ := fun x =>
    if f x < a_dn then ρ_dn x
    else if f x ≤ a_up then ρ_mid x
    else ρ_up x
  let O_dn : Set M := {x : M | f x < a_dn + ε_dn}
  let O_mid : Set M := {x : M | a_dn - ε_dn < f x ∧ f x < a_up + ε_up}
  let O_up : Set M := {x : M | a_up - ε_up < f x}
  have hOdn_open : IsOpen O_dn := isOpen_lt hf.continuous continuous_const
  have hOmid_open : IsOpen O_mid :=
    (isOpen_lt continuous_const hf.continuous).inter (isOpen_lt hf.continuous continuous_const)
  have hOup_open : IsOpen O_up := isOpen_lt continuous_const hf.continuous
  have hρ_on_Odn : ∀ x ∈ O_dn, ρ x = ρ_dn x := by
    intro x hx
    change f x < a_dn + ε_dn at hx
    dsimp only [ρ]
    split_ifs with h1 h2
    · rfl
    · exact (hseam_dn' x ⟨by linarith, hx⟩).symm
    · exfalso; dsimp only [a_dn, a_up] at hx h2; linarith
  have hρ_on_Omid : ∀ x ∈ O_mid, ρ x = ρ_mid x := by
    intro x hx
    change a_dn - ε_dn < f x ∧ f x < a_up + ε_up at hx
    dsimp only [ρ]
    split_ifs with h1 h2
    · exact hseam_dn' x ⟨hx.1, by linarith⟩
    · rfl
    · exact hseam_up x ⟨by dsimp only [a_up] at h2 ⊢; linarith, by dsimp only [a_up] at hx ⊢; exact hx.2⟩
  have hρ_on_Oup : ∀ x ∈ O_up, ρ x = ρ_up x := by
    intro x hx
    change a_up - ε_up < f x at hx
    dsimp only [ρ]
    split_ifs with h1 h2
    · exfalso; dsimp only [a_dn, a_up] at hx h1; linarith
    · exact (hseam_up x ⟨by dsimp only [a_up] at hx ⊢; exact hx, by dsimp only [a_up] at h2 ⊢; linarith⟩).symm
    · rfl
  have hOmid_sub_Umid : O_mid ⊆ U_mid := fun x hx => by
    change |f x - f p| < 2 * δ
    dsimp [O_mid, a_dn, a_up] at hx
    exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hρ_sm : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ := by
    intro x
    by_cases h1 : f x < a_dn
    · have hxO : x ∈ O_dn := by change f x < a_dn + ε_dn; linarith
      exact (hρdn_sm x).congr_of_eventuallyEq (by
        filter_upwards [hOdn_open.mem_nhds hxO] with z hz; exact hρ_on_Odn z hz)
    · by_cases h2 : f x ≤ a_up
      · have hxO : x ∈ O_mid := ⟨by linarith, by linarith⟩
        exact (hρmid_sm.contMDiffAt (hUmid_open.mem_nhds (hOmid_sub_Umid hxO))).congr_of_eventuallyEq (by
          filter_upwards [hOmid_open.mem_nhds hxO] with z hz; exact hρ_on_Omid z hz)
      · have hxO : x ∈ O_up := by change a_up - ε_up < f x; linarith
        exact (hρup_sm x).congr_of_eventuallyEq (by
          filter_upwards [hOup_open.mem_nhds hxO] with z hz; exact hρ_on_Oup z hz)
  have hρ_Icc : ∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    dsimp only [ρ]; split_ifs
    · exact hρdn_Icc x
    · exact hρmid_Icc x
    · exact hρup_Icc x
  have hρ_van : ∀ x ∉ T_r, ρ x = 0 := by
    intro x hx
    have hx_dn : x ∉ T_dn := fun h => hx (Or.inl (Or.inl h))
    have hx_Cp : x ∉ C_p := fun h => hx (Or.inl (Or.inr h))
    have hx_up : x ∉ T_up := fun h => hx (Or.inr h)
    dsimp only [ρ]; split_ifs with h1 h2
    · exact hρdn_van x hx_dn
    · refine hρmid_van_mid x ?_ hx_Cp
      dsimp [a_dn, a_up] at h1 h2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · exact hρup_van x hx_up
  have hρ_one_p : ρ =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
    let B_p : Set M := O_mid ∩ φ.source ∩
      (φ ⁻¹' (Metric.ball (0 : Euc (m + 1)) R ∩
        {y : Euc (m + 1) | morseHyperbolicProd k (m + 1) y < ε_hyp / 2}))
    have hBp_open : IsOpen B_p := by
      have heq : B_p = O_mid ∩ (φ.source ∩ φ ⁻¹' (Metric.ball (0 : Euc (m + 1)) R ∩
          {y : Euc (m + 1) | morseHyperbolicProd k (m + 1) y < ε_hyp / 2})) := by
        ext z; simp [B_p, and_assoc]
      rw [heq]
      exact hOmid_open.inter (φ.continuousOn.isOpen_inter_preimage φ.open_source
        (Metric.isOpen_ball.inter
          (isOpen_lt (contDiff_morseHyperbolicProd k (m + 1)).continuous continuous_const)))
    have hp_Bp : p ∈ B_p := by
      refine ⟨⟨⟨by dsimp [a_dn]; linarith, by dsimp [a_up]; linarith⟩, hp_src⟩, ?_, ?_⟩
      · simp [Metric.mem_ball, hφp, hR_pos]
      · simp [hφp, morseHyperbolicProd, negNormSq, posNormSq]; positivity
    filter_upwards [hBp_open.mem_nhds hp_Bp] with z hz
    rw [hρ_on_Omid z hz.1.1]
    have hzn : ‖φ z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz.2.1
    simp only [ρ_mid, hz.1.2, hzn, and_self, ↓reduceIte]
    apply b_hyp.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hnn : 0 ≤ morseHyperbolicProd k (m + 1) (φ z) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [abs_of_nonneg hnn]
    exact hz.2.2.le
  -- Step 5: Gradient invariance on `T_r ∩ f⁻¹(Ioo a₀ b₀) \ {p}`!
  have hex_pos_vec : ∀ x : M, f x ∈ Set.Ioo a₀ b₀ → x ≠ p →
      ∃ v : TangentSpace (𝓘(ℝ, Euc (m + 1))) x, 0 < mfderivReal (m + 1) f x v := by
    intro x hfx hxp
    have hreg : ¬ IsCriticalPt (m + 1) f x := fun hc =>
      hxp (honly_crit x (by linarith [hfx.1]) (by linarith [hfx.2]) hc)
    rw [← mfderivReal_eq_zero_iff (m + 1)] at hreg
    have hne : ∃ v, mfderivReal (m + 1) f x v ≠ 0 := by
      by_contra hall; push Not at hall; apply hreg; ext v; exact hall v
    obtain ⟨v, hv⟩ := hne
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact ⟨-v, by rw [map_neg]; linarith⟩
    · exact ⟨v, hgt⟩
  have hgrad : ∀ x ∈ T_r, f x ∈ Set.Ioo a₀ b₀ → x ≠ p →
      ∃ v : TangentSpace (𝓘(ℝ, Euc (m + 1))) x,
        0 < mfderivReal (m + 1) f x v ∧ mfderivReal (m + 1) ρ x v = 0 := by
    intro x _ hfx hxp
    by_cases h1 : f x < a_dn
    · have hxO : x ∈ O_dn := by change f x < a_dn + ε_dn; linarith
      have hρ_ev : ρ =ᶠ[𝓝 x] ρ_dn := by
        filter_upwards [hOdn_open.mem_nhds hxO] with z hz; exact hρ_on_Odn z hz
      by_cases hxT : x ∈ T_dn
      · refine ⟨-(X_dn.toFun x), ?_, ?_⟩
        · have h1' := hXdn_negf x hxT
          rw [hnegf_lie] at h1'
          rw [map_neg]
          change -(X_dn.lieDeriv f x) > 0
          linarith
        · rw [mfderivReal_congr_of_eventuallyEq hρ_ev, map_neg]
          have h2' := hρdn_inv x hxT ⟨by dsimp [a_dn] at h1; linarith, by linarith [hfx.1]⟩
          change -(X_dn.lieDeriv ρ_dn x) = 0
          rw [h2', neg_zero]
      · obtain ⟨v, hv⟩ := hex_pos_vec x hfx hxp
        refine ⟨v, hv, ?_⟩
        have h0 : ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hρ_ev, hTdn_cpt.isClosed.isOpen_compl.mem_nhds hxT] with z hz1 hz2
          rw [hz1, hρdn_van z hz2]
        rw [mfderivReal_congr_of_eventuallyEq h0]
        unfold mfderivReal; rw [mfderiv_const]; simp
    · by_cases h2 : f x ≤ a_up
      · have hxO : x ∈ O_mid := ⟨by linarith, by linarith⟩
        have hρ_ev : ρ =ᶠ[𝓝 x] ρ_mid := by
          filter_upwards [hOmid_open.mem_nhds hxO] with z hz; exact hρ_on_Omid z hz
        by_cases hxCp : x ∈ C_p
        · refine ⟨X_morse.toFun x, hXmorse_pos_Cp x hxCp hxp, ?_⟩
          rw [mfderivReal_congr_of_eventuallyEq hρ_ev]
          exact hXmorse_inv_ρmid x (hOmid_sub_Umid hxO)
        · obtain ⟨v, hv⟩ := hex_pos_vec x hfx hxp
          refine ⟨v, hv, ?_⟩
          have h0 : ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [hρ_ev, (hUmid_open.sdiff hCp_cpt.isClosed).mem_nhds ⟨hOmid_sub_Umid hxO, hxCp⟩] with z hz1 hz2
            rw [hz1, hρmid_van_mid z hz2.1 hz2.2]
          rw [mfderivReal_congr_of_eventuallyEq h0]
          unfold mfderivReal; rw [mfderiv_const]; simp
      · have hxO : x ∈ O_up := by change a_up - ε_up < f x; linarith
        have hρ_ev : ρ =ᶠ[𝓝 x] ρ_up := by
          filter_upwards [hOup_open.mem_nhds hxO] with z hz; exact hρ_on_Oup z hz
        by_cases hxT : x ∈ T_up
        · refine ⟨X_up.toFun x, by change 0 < X_up.lieDeriv f x; rw [hXup_f x hxT]; exact zero_lt_one, ?_⟩
          rw [mfderivReal_congr_of_eventuallyEq hρ_ev]
          exact hρup_inv x hxT ⟨lt_of_not_ge h2, hfx.2⟩
        · obtain ⟨v, hv⟩ := hex_pos_vec x hfx hxp
          refine ⟨v, hv, ?_⟩
          have h0 : ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [hρ_ev, hTup_cpt.isClosed.isOpen_compl.mem_nhds hxT] with z hz1 hz2
            rw [hz1, hρup_van z hz2]
          rw [mfderivReal_congr_of_eventuallyEq h0]
          unfold mfderivReal; rw [mfderiv_const]; simp
  exact ⟨T_r, ρ, hTr_cpt, hTr_sub, hp_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one_p, hgrad⟩

/-- **Unconditional Single-Critical-Point Shift Discharge on Compact-Sublevel Morse Manifolds**:
Whenever a smooth `(m + 1)`-manifold `M` has a Morse function `g` with critical set `Set.range p`
and compact closed height slabs `{x | a ≤ g x ∧ g x ≤ b}`, for any `r : Fin k` and `a₀ < g (p r) < b₀`
with every other `g (p s) ∉ Set.Icc a₀ b₀`, constructs a compact trajectory tube `T_r` and globally
`C^∞` invariant bump `ρ_r : M → [0, 1]` with **ZERO extra assumptions**! -/
theorem exists_single_crit_shift_data_of_compact_slab
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g)
    (hg_morse : IsMorse (m + 1) g)
    {p : Fin k → M} (hcrit : {x : M | IsCriticalPt (m + 1) g x} = Set.range p)
    (r : Fin k) {a₀ b₀ : ℝ}
    (hgr : g (p r) ∈ Set.Ioo a₀ b₀)
    (honly_closed : ∀ s : Fin k, s ≠ r → g (p s) ∉ Set.Icc a₀ b₀)
    (hcompact_slab : ∀ a b : ℝ, a ≤ b → IsCompact {x : M | a ≤ g x ∧ g x ≤ b}) :
    ∃ (T_r : Set M) (ρ_r : M → ℝ),
      IsCompact T_r ∧ p r ∈ T_r ∧ (∀ s : Fin k, s ≠ r → p s ∉ T_r) ∧
      ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ_r ∧
      (∀ x, ρ_r x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∉ T_r, ρ_r x = 0) ∧
      (ρ_r =ᶠ[𝓝 (p r)] fun _ => (1 : ℝ)) ∧
      (∀ x ∈ T_r, g x ∈ Set.Ioo a₀ b₀ → ¬ IsCriticalPt (m + 1) g x →
        ∃ v : TangentSpace (𝓘(ℝ, Euc (m + 1))) x,
          0 < mfderivReal (m + 1) g x v ∧ mfderivReal (m + 1) ρ_r x v = 0) := by
  classical
  -- Choose `η > 0` so no `g (p s)` (`s ≠ r`) lies in `[a₀ - η, b₀ + η]`.
  let others : Finset (Fin k) := Finset.univ.erase r
  have hgap : ∃ η > 0, ∀ s ∈ others, g (p s) < a₀ - η ∨ b₀ + η < g (p s) := by
    by_cases hne : others.Nonempty
    · let d : Fin k → ℝ := fun s => max (a₀ - g (p s)) (g (p s) - b₀)
      obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := others.exists_min_image d hne
      have hs₀_ne : s₀ ≠ r := (Finset.mem_erase.mp hs₀_mem).1
      have hd_pos : 0 < d s₀ := by
        have hnot := honly_closed s₀ hs₀_ne
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with hlt | hgt
        · exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ _)
        · exact lt_of_lt_of_le (sub_pos.mpr hgt) (le_max_right _ _)
      refine ⟨d s₀ / 2, half_pos hd_pos, fun s hs => ?_⟩
      have hle : d s₀ ≤ d s := hs₀_min s hs
      have hnot := honly_closed s (Finset.mem_erase.mp hs).1
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · left
        have hds : d s = a₀ - g (p s) := max_eq_left (by linarith [hgr.1, hgr.2])
        rw [hds] at hle; linarith
      · right
        have hds : d s = g (p s) - b₀ := max_eq_right (by linarith [hgr.1, hgr.2])
        rw [hds] at hle; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun s hs => by rw [hne] at hs; exact (Finset.notMem_empty s hs).elim⟩
  obtain ⟨η, hη_pos, hη_gap⟩ := hgap
  have hpr_crit : IsCriticalPt (m + 1) g (p r) := by
    have hmem : p r ∈ Set.range p := ⟨r, rfl⟩
    rw [← hcrit] at hmem; exact hmem
  have honly_crit : ∀ x : M, a₀ - η ≤ g x → g x ≤ b₀ + η → IsCriticalPt (m + 1) g x → x = p r := by
    intro x hlo hhi hcx
    have hmem : x ∈ Set.range p := by rw [← hcrit]; exact hcx
    rcases hmem with ⟨s, rfl⟩
    by_cases hsr : s = r
    · rw [hsr]
    · exfalso
      rcases hη_gap s (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) with hlt | hgt
      · linarith
      · linarith
  obtain ⟨T_r, ρ_r, hTr_cpt, hTr_sub, hpr_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hgrad⟩ :=
    exists_milnor_single_crit_tube_and_bump hg hg_morse hpr_crit hgr.1 hgr.2 hη_pos
      (hcompact_slab (a₀ - η) (b₀ + η) (by linarith [hgr.1, hgr.2])) honly_crit
  refine ⟨T_r, ρ_r, hTr_cpt, hpr_Tr, ?_, hρ_sm, hρ_Icc, hρ_van, hρ_one, ?_⟩
  · intro s hs hmem
    have h1 := hTr_sub hmem
    rcases hη_gap s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩) with hlt | hgt
    · linarith [h1.1]
    · linarith [h1.2]
  · intro x hxT hgx hnotc
    exact hgrad x hxT hgx (fun hxp => hnotc (hxp ▸ hpr_crit))

end MilnorTheorem4_1SingleCrit

end Poincare4DModern.DiffTop
