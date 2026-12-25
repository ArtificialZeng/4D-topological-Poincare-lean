import Submission.P4D.Port436
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

/-!
# Tubular Neighborhoods, the Morse Lemma, and Regular-Interval Morse Flows

This file proves three foundational results of differential topology in Euclidean space
`Euc n := EuclideanSpace ℝ (Fin n)`:

1. **Compact local-homeomorphism-to-global-embedding & Tubular Neighborhood Theorem**
   (`isOpenEmbedding_nhd_of_localHomeo_injOn_compact`, `exists_framed_tubular_neighborhood`,
   `exists_tubular_neighborhood_compact_space`, `exists_tubular_neighborhood_subset`).
2. **Hadamard's Lemma, Smooth Local Congruence of Symmetric Matrices, and the Morse Lemma**
   (`hadamard_lemma`, `hadamard_quadratic_critical`, `exists_smooth_congruence_diag`,
   `morse_lemma`).
3. **Regular-Interval Morse Product Theorem & Sublevel Set Homeomorphism**
   (`morse_regular_interval_homeomorph`, `morse_sublevel_homeomorph`).
-/

namespace Poincare4DModern.DiffTop

open Set Filter Metric Topology
open scoped Topology Matrix ContDiff

/-- Local shorthand for `n`-dimensional Euclidean space `ℝⁿ` (avoids colliding with
`Poincare4DModern.DiffTop.Euc` defined in `SardTransversality`). -/
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-! ## Part 1: Compact Local-Homeo-to-Global-Embedding and Tubular Neighborhoods -/

section TubularNeighborhoods

/-- A continuous family of continuous linear maps between finite-dimensional real normed spaces
is bijective on an open set. -/
lemma isOpen_bijective_clm {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {L : X → (E →L[ℝ] F)} (hL : Continuous L) :
    IsOpen {x : X | Function.Bijective (L x)} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  let e₀ : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (L x₀).toLinearMap hx₀).toContinuousLinearEquiv
  let T : X → (E →L[ℝ] E) := fun x => (e₀.symm : F →L[ℝ] E).comp (L x)
  have hT_cont : Continuous T :=
    (ContinuousLinearMap.compL ℝ E F E (e₀.symm : F →L[ℝ] E)).continuous.comp hL
  have hT_open : IsOpen (T ⁻¹' {A : E →L[ℝ] E | IsUnit A}) :=
    Units.isOpen.preimage hT_cont
  have hT_x₀ : T x₀ = 1 := by
    ext v
    change (LinearEquiv.ofBijective (L x₀).toLinearMap hx₀).symm
      ((LinearEquiv.ofBijective (L x₀).toLinearMap hx₀) v) = v
    exact (LinearEquiv.ofBijective (L x₀).toLinearMap hx₀).symm_apply_apply v
  have hx₀_mem : x₀ ∈ T ⁻¹' {A : E →L[ℝ] E | IsUnit A} := by
    change IsUnit (T x₀)
    rw [hT_x₀]
    exact isUnit_one
  filter_upwards [hT_open.mem_nhds hx₀_mem] with x hx
  rcases hx with ⟨u, hu⟩
  have hT_bij : Function.Bijective (T x) := by
    rw [← hu]
    refine ⟨fun a b hab => ?_, fun b => ⟨(↑(u⁻¹) : E →L[ℝ] E) b, ?_⟩⟩
    · have h1 := congrArg (fun z => (↑(u⁻¹) : E →L[ℝ] E) z) hab
      have hmul : ((↑(u⁻¹) : E →L[ℝ] E) * (↑u : E →L[ℝ] E)) = 1 := by
        exact_mod_cast u.inv_mul
      change ((↑(u⁻¹) : E →L[ℝ] E) * (↑u : E →L[ℝ] E)) a =
        ((↑(u⁻¹) : E →L[ℝ] E) * (↑u : E →L[ℝ] E)) b at h1
      simpa [hmul] using h1
    · have hmul : ((↑u : E →L[ℝ] E) * (↑(u⁻¹) : E →L[ℝ] E)) = 1 := by
        exact_mod_cast u.mul_inv
      change ((↑u : E →L[ℝ] E) * (↑(u⁻¹) : E →L[ℝ] E)) b = b
      simp [hmul]
  have hcomp : L x = (e₀ : E →L[ℝ] F) ∘ (T x) := by
    ext v
    simp [T]
  rw [hcomp]
  exact e₀.bijective.comp hT_bij

/-- A continuous family of continuous linear maps on an open set `U` is bijective on an open
subset of `U`. -/
lemma isOpen_bijective_clm_on {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set X} (hU : IsOpen U) {L : X → (E →L[ℝ] F)} (hL : ContinuousOn L U) :
    IsOpen {x ∈ U | Function.Bijective (L x)} := by
  have hopen_sub : IsOpen {x : U | Function.Bijective (L x.1)} :=
    isOpen_bijective_clm hL.domRestrict
  have himg : ((↑) : U → X) '' {x : U | Function.Bijective (L x.1)} =
      {x ∈ U | Function.Bijective (L x)} := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hby, rfl⟩
      exact ⟨hy, hby⟩
    · rintro ⟨hxU, hbx⟩
      exact ⟨⟨x, hxU⟩, hbx, rfl⟩
  rw [← himg]
  exact hU.isOpenMap_subtype_val _ hopen_sub

/-- **Compact local-homeomorphism-to-global-embedding lemma** (Milnor / Guillemin–Pollack):
If `f : X → Y` between metric spaces is continuous on an open neighborhood `U` of a compact
set `K`, is locally an open embedding at every point of `K`, and is globally injective on `K`,
then `f` restricts to an open embedding (and hence a homeomorphism onto its open image) on
some open neighborhood `W` of `K` with `K ⊆ W ⊆ U`. -/
theorem isOpenEmbedding_nhd_of_localHomeo_injOn_compact
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : X → Y} (hf : ContinuousOn f U)
    (hloc : ∀ x ∈ K, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ Topology.IsOpenEmbedding (V.domRestrict f))
    (hinj : Set.InjOn f K) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ Set.InjOn f W ∧ IsOpen (f '' W) ∧
      Topology.IsOpenEmbedding (W.domRestrict f) ∧ Nonempty (W ≃ₜ (f '' W)) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨∅, isOpen_empty, Subset.rfl, empty_subset U, injOn_empty f, ?_, ?_, ?_⟩
    · simp
    · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
      · exact continuous_of_discreteTopology
      · intro a; exact False.elim a.2
      · intro s _; simp [Set.eq_empty_of_isEmpty s]
    · exact ⟨{
        toFun := fun x => False.elim x.2
        invFun := fun y => False.elim (by simpa using y.2)
        left_inv := fun x => False.elim x.2
        right_inv := fun y => False.elim (by simpa using y.2)
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }⟩
  choose V hV_open hV_mem hV_sub hV_emb using hloc
  let W₀ : Set X := ⋃ x : K, V x.1 x.2
  have hW₀_open : IsOpen W₀ := isOpen_iUnion fun x : K => hV_open x.1 x.2
  have hKW₀ : K ⊆ W₀ := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hV_mem x hx⟩
  have hW₀U : W₀ ⊆ U := iUnion_subset fun x : K => hV_sub x.1 x.2
  have hW₀_open_img : ∀ W' : Set X, IsOpen W' → W' ⊆ W₀ → IsOpen (f '' W') := by
    intro W' hW' hW'sub
    have hdecomp : f '' W' = ⋃ x : K, f '' (W' ∩ V x.1 x.2) := by
      ext y
      simp only [mem_image, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨z, hzW', rfl⟩
        obtain ⟨x, hzV⟩ := mem_iUnion.mp (hW'sub hzW')
        exact ⟨x, z, ⟨hzW', hzV⟩, rfl⟩
      · rintro ⟨x, z, ⟨hzW', _⟩, rfl⟩
        exact ⟨z, hzW', rfl⟩
    rw [hdecomp]
    refine isOpen_iUnion fun x : K => ?_
    let S : Set (V x.1 x.2) := ((↑) : V x.1 x.2 → X) ⁻¹' W'
    have hS_open : IsOpen S := hW'.preimage continuous_subtype_val
    have himg : (V x.1 x.2).domRestrict f '' S = f '' (W' ∩ V x.1 x.2) := by
      ext y
      constructor
      · rintro ⟨⟨z, hzV⟩, hzS, rfl⟩
        exact ⟨z, ⟨hzS, hzV⟩, rfl⟩
      · rintro ⟨z, ⟨hzW', hzV⟩, rfl⟩
        exact ⟨⟨z, hzV⟩, hzW', rfl⟩
    rw [← himg]
    exact (hV_emb x.1 x.2).isOpenMap S hS_open
  let Wseq : ℕ → Set X := fun m => W₀ ∩ {x : X | Metric.infDist x K < 1 / ((m : ℝ) + 1)}
  have hWseq_open : ∀ m, IsOpen (Wseq m) := fun m =>
    hW₀_open.inter (isOpen_lt (Metric.continuous_infDist_pt K) continuous_const)
  have hKWseq : ∀ m, K ⊆ Wseq m := by
    intro m x hx
    refine ⟨hKW₀ hx, ?_⟩
    simp only [mem_ofPred_eq, Metric.infDist_zero_of_mem hx]
    positivity
  have hex_inj : ∃ m, Set.InjOn f (Wseq m) := by
    by_contra hnot
    push Not at hnot
    have hex_pair : ∀ m, ∃ a ∈ Wseq m, ∃ b ∈ Wseq m, f a = f b ∧ a ≠ b := by
      intro m
      have hm := hnot m
      unfold Set.InjOn at hm
      push Not at hm
      exact hm
    choose a ha b hb hfab hab_ne using hex_pair
    have hex_near : ∀ z : X, ∀ m : ℕ, Metric.infDist z K < 1 / ((m : ℝ) + 1) →
        ∃ k ∈ K, dist z k < 1 / ((m : ℝ) + 1) := by
      intro z m hz
      obtain ⟨k, hkK, hkmin⟩ := hK.exists_isMinOn hKne (continuous_const.dist continuous_id).continuousOn
      refine ⟨k, hkK, ?_⟩
      have : Nonempty K := hKne.to_subtype
      have hle : dist z k ≤ Metric.infDist z K := by
        rw [Metric.infDist_eq_iInf]
        refine le_ciInf fun p => ?_
        exact hkmin p.2
      exact lt_of_le_of_lt hle hz
    choose k hkK hak using fun m => hex_near (a m) m (ha m).2
    choose l hlK hbl using fun m => hex_near (b m) m (hb m).2
    obtain ⟨k₀, hk₀K, φ, hφ_mono, hk_lim⟩ := hK.tendsto_subseq hkK
    obtain ⟨l₀, hl₀K, ψ, hψ_mono, hl_lim⟩ := hK.tendsto_subseq (fun j => hlK (φ j))
    let σ : ℕ → ℕ := φ ∘ ψ
    have hσ_mono : StrictMono σ := hφ_mono.comp hψ_mono
    have hk_lim' : Tendsto (k ∘ σ) atTop (𝓝 k₀) := hk_lim.comp hψ_mono.tendsto_atTop
    have hl_lim' : Tendsto (l ∘ σ) atTop (𝓝 l₀) := hl_lim
    have hinv_zero : Tendsto (fun j : ℕ => 1 / ((σ j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun j : ℕ => ((σ j : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    have ha_lim : Tendsto (a ∘ σ) atTop (𝓝 k₀) := by
      rw [Metric.tendsto_nhds] at hk_lim' ⊢
      intro ε hε
      have h1 := hk_lim' (ε / 2) (half_pos hε)
      have h2 := (Metric.tendsto_nhds.mp hinv_zero) (ε / 2) (half_pos hε)
      filter_upwards [h1, h2] with j hj1 hj2
      have hdist_ak : dist (a (σ j)) (k (σ j)) < ε / 2 := by
        have hpos : (0 : ℝ) < 1 / ((σ j : ℝ) + 1) := by positivity
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hj2
        exact lt_trans (hak (σ j)) hj2
      calc dist (a (σ j)) k₀
        _ ≤ dist (a (σ j)) (k (σ j)) + dist (k (σ j)) k₀ := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hdist_ak hj1
        _ = ε := add_halves ε
    have hb_lim : Tendsto (b ∘ σ) atTop (𝓝 l₀) := by
      rw [Metric.tendsto_nhds] at hl_lim' ⊢
      intro ε hε
      have h1 := hl_lim' (ε / 2) (half_pos hε)
      have h2 := (Metric.tendsto_nhds.mp hinv_zero) (ε / 2) (half_pos hε)
      filter_upwards [h1, h2] with j hj1 hj2
      have hdist_bl : dist (b (σ j)) (l (σ j)) < ε / 2 := by
        have hpos : (0 : ℝ) < 1 / ((σ j : ℝ) + 1) := by positivity
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hj2
        exact lt_trans (hbl (σ j)) hj2
      calc dist (b (σ j)) l₀
        _ ≤ dist (b (σ j)) (l (σ j)) + dist (l (σ j)) l₀ := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hdist_bl hj1
        _ = ε := add_halves ε
    have hfk : Tendsto (fun j => f (a (σ j))) atTop (𝓝 (f k₀)) :=
      (hf.continuousAt (hU.mem_nhds (hKU hk₀K))).tendsto.comp ha_lim
    have hfl : Tendsto (fun j => f (b (σ j))) atTop (𝓝 (f l₀)) :=
      (hf.continuousAt (hU.mem_nhds (hKU hl₀K))).tendsto.comp hb_lim
    have hfl' : Tendsto (fun j => f (a (σ j))) atTop (𝓝 (f l₀)) := by
      refine hfl.congr (fun j => (hfab (σ j)).symm)
    have hf_eq : f k₀ = f l₀ := tendsto_nhds_unique hfk hfl'
    have hkl_eq : k₀ = l₀ := hinj hk₀K hl₀K hf_eq
    subst hkl_eq
    have ha_in : ∀ᶠ j in atTop, a (σ j) ∈ V k₀ hk₀K :=
      ha_lim.eventually ((hV_open k₀ hk₀K).mem_nhds (hV_mem k₀ hk₀K))
    have hb_in : ∀ᶠ j in atTop, b (σ j) ∈ V k₀ hk₀K :=
      hb_lim.eventually ((hV_open k₀ hk₀K).mem_nhds (hV_mem k₀ hk₀K))
    obtain ⟨j, haj, hbj⟩ := (ha_in.and hb_in).exists
    have hVinj : Set.InjOn f (V k₀ hk₀K) := by
      intro x hx y hy hxy
      exact congrArg Subtype.val ((hV_emb k₀ hk₀K).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
    exact hab_ne (σ j) (hVinj haj hbj (hfab (σ j)))
  obtain ⟨m, hm_inj⟩ := hex_inj
  let W := Wseq m
  have hW_open : IsOpen W := hWseq_open m
  have hKW : K ⊆ W := hKWseq m
  have hW_W₀ : W ⊆ W₀ := inter_subset_left
  have hWU : W ⊆ U := hW_W₀.trans hW₀U
  have hW_img_open : IsOpen (f '' W) := hW₀_open_img W hW_open hW_W₀
  have hW_openMap : IsOpenMap (W.domRestrict f) := by
    intro S hS
    obtain ⟨T, hT_open, hST⟩ := isOpen_induced_iff.mp hS
    have himg : W.domRestrict f '' S = f '' (T ∩ W) := by
      ext y
      constructor
      · rintro ⟨⟨z, hzW⟩, hzS, rfl⟩
        have hzT : z ∈ T := by rw [← hST] at hzS; exact hzS
        exact ⟨z, ⟨hzT, hzW⟩, rfl⟩
      · rintro ⟨z, ⟨hzT, hzW⟩, rfl⟩
        exact ⟨⟨z, hzW⟩, by rw [← hST]; exact hzT, rfl⟩
    rw [himg]
    exact hW₀_open_img (T ∩ W) (hT_open.inter hW_open) (inter_subset_right.trans hW_W₀)
  have hW_emb : Topology.IsOpenEmbedding (W.domRestrict f) :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hf.mono hWU).domRestrict
      (fun x y hxy => Subtype.ext (hm_inj x.2 y.2 hxy))
      hW_openMap
  let eEquiv : W ≃ (f '' W) := Equiv.ofBijective
    (fun x : W => ⟨f x.1, mem_image_of_mem f x.2⟩)
    ⟨fun x y hxy => Subtype.ext (hm_inj x.2 y.2 (congrArg Subtype.val hxy)),
     fun ⟨y, x, hxW, hxy⟩ => ⟨⟨x, hxW⟩, Subtype.ext hxy⟩⟩
  have he_cont : Continuous eEquiv :=
    Continuous.subtype_mk (hf.mono hWU).domRestrict _
  have he_open : IsOpenMap eEquiv := by
    intro S hS
    rw [isOpen_induced_iff]
    refine ⟨W.domRestrict f '' S, hW_openMap S hS, ?_⟩
    ext ⟨y, hy⟩
    simp only [mem_preimage, mem_image, eEquiv]
    constructor
    · rintro ⟨x, hxS, hxy⟩
      exact ⟨x, hxS, Subtype.ext hxy⟩
    · rintro ⟨x, hxS, hxy⟩
      exact ⟨x, hxS, congrArg Subtype.val hxy⟩
  have he_inv_cont : Continuous eEquiv.symm := by
    rw [continuous_def]
    intro S hS
    have hpre : eEquiv.symm ⁻¹' S = eEquiv '' S := by
      ext y
      simp
    rw [hpre]
    exact he_open S hS
  refine ⟨W, hW_open, hKW, hWU, hm_inj, hW_img_open, hW_emb,
    ⟨{ toEquiv := eEquiv, continuous_toFun := he_cont, continuous_invFun := he_inv_cont }⟩⟩

/-- Normal exponential map `E(x, v) = ι(x) + ν(x)(v)` associated to an immersion `ι` and a
normal framing `ν`. -/
def normalExp {m k n : ℕ} (ι : Euc m → Euc n) (ν : Euc m → (Euc k →L[ℝ] Euc n)) :
    Euc m × Euc k → Euc n :=
  fun p => ι p.1 + ν p.1 p.2

/-- Smoothness (`C¹`) of the normal exponential map on `U_M × ℝᵏ`. -/
lemma contDiffOn_normalExp {m k n : ℕ} {U_M : Set (Euc m)}
    {ι : Euc m → Euc n} {ν : Euc m → (Euc k →L[ℝ] Euc n)}
    (hι : ContDiffOn ℝ 1 ι U_M) (hν : ContDiffOn ℝ 1 ν U_M) :
    ContDiffOn ℝ 1 (normalExp ι ν) (U_M ×ˢ (univ : Set (Euc k))) := by
  have h1 : ContDiffOn ℝ 1 (fun p : Euc m × Euc k => ι p.1) (U_M ×ˢ (univ : Set (Euc k))) :=
    hι.comp contDiffOn_fst (fun p hp => hp.1)
  have h2 : ContDiffOn ℝ 1 (fun p : Euc m × Euc k => ν p.1) (U_M ×ˢ (univ : Set (Euc k))) :=
    hν.comp contDiffOn_fst (fun p hp => hp.1)
  have h3 : ContDiffOn ℝ 1 (fun p : Euc m × Euc k => ν p.1 p.2) (U_M ×ˢ (univ : Set (Euc k))) :=
    h2.clm_apply contDiffOn_snd
  exact h1.add h3

/-- Derivative of the normal exponential map at `(x, 0)` is `(u, w) ↦ Dι(x)u + ν(x)w`. -/
lemma hasFDerivAt_normalExp_zero {m k n : ℕ} {U_M : Set (Euc m)} (hU : IsOpen U_M)
    {ι : Euc m → Euc n} {ν : Euc m → (Euc k →L[ℝ] Euc n)}
    (hι : ContDiffOn ℝ 1 ι U_M) (hν : ContDiffOn ℝ 1 ν U_M) {x : Euc m} (hx : x ∈ U_M) :
    HasFDerivAt (normalExp ι ν)
      ((fderiv ℝ ι x).comp (ContinuousLinearMap.fst ℝ (Euc m) (Euc k)) +
        (ν x).comp (ContinuousLinearMap.snd ℝ (Euc m) (Euc k)))
      (x, (0 : Euc k)) := by
  have hι_diff : HasFDerivAt ι (fderiv ℝ ι x) x :=
    ((hι.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hν_diff : HasFDerivAt ν (fderiv ℝ ν x) x :=
    ((hν.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 : HasFDerivAt (fun p : Euc m × Euc k => ι p.1)
      ((fderiv ℝ ι x).comp (ContinuousLinearMap.fst ℝ (Euc m) (Euc k))) (x, 0) :=
    hι_diff.comp (x, 0) (hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun p : Euc m × Euc k => ν p.1)
      ((fderiv ℝ ν x).comp (ContinuousLinearMap.fst ℝ (Euc m) (Euc k))) (x, 0) :=
    hν_diff.comp (x, 0) (hasFDerivAt_fst)
  have h3 : HasFDerivAt (fun p : Euc m × Euc k => ν p.1 p.2)
      ((ν x).comp (ContinuousLinearMap.snd ℝ (Euc m) (Euc k))) (x, 0) := by
    have hclm := h2.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : Euc k))))
    convert hclm using 1
    apply ContinuousLinearMap.ext
    rintro ⟨u, w⟩
    simp
  exact h1.add h3

/-- **Tubular Neighborhood Theorem for Compact Smoothly Framed Submanifolds in `ℝⁿ`**:
Given a compact set `K ⊆ U_M ⊆ ℝᵐ`, a `C¹` immersion `ι : ℝᵐ → ℝⁿ` on `U_M` injective on `K`,
and a `C¹` normal framing `ν : ℝᵐ → (ℝᵏ →L[ℝ] ℝⁿ)` on `U_M` such that `(u, v) ↦ Dι(x)u + ν(x)v`
is bijective at every `x ∈ K`, there exist an open neighborhood `W_M` of `K` in `U_M` and `ε > 0`
such that the normal exponential map `E(x, v) = ι(x) + ν(x)v` is a `C¹` diffeomorphism from
`W_M × B(0, ε)` onto an open subset of `ℝⁿ`. -/
theorem exists_framed_tubular_neighborhood
    {m k n : ℕ} {K U_M : Set (Euc m)} (hK : IsCompact K) (hU : IsOpen U_M) (hKU : K ⊆ U_M)
    {ι : Euc m → Euc n} {ν : Euc m → (Euc k →L[ℝ] Euc n)}
    (hι : ContDiffOn ℝ 1 ι U_M) (hν : ContDiffOn ℝ 1 ν U_M)
    (hinj : Set.InjOn ι K)
    (hframe : ∀ x ∈ K, Function.Bijective (fun p : Euc m × Euc k => fderiv ℝ ι x p.1 + ν x p.2)) :
    ∃ (ε : ℝ), 0 < ε ∧ ∃ W_M : Set (Euc m), IsOpen W_M ∧ K ⊆ W_M ∧ W_M ⊆ U_M ∧
      Set.InjOn (normalExp ι ν) (W_M ×ˢ Metric.ball (0 : Euc k) ε) ∧
      IsOpen (normalExp ι ν '' (W_M ×ˢ Metric.ball (0 : Euc k) ε)) ∧
      Topology.IsOpenEmbedding ((W_M ×ˢ Metric.ball (0 : Euc k) ε).domRestrict (normalExp ι ν)) ∧
      Nonempty ((W_M ×ˢ Metric.ball (0 : Euc k) ε) ≃ₜ
        (normalExp ι ν '' (W_M ×ˢ Metric.ball (0 : Euc k) ε))) ∧
      (∀ p ∈ W_M ×ˢ Metric.ball (0 : Euc k) ε, Function.Bijective (fderiv ℝ (normalExp ι ν) p)) ∧
      (∃ inv : Euc n → Euc m × Euc k,
        ContDiffOn ℝ 1 inv (normalExp ι ν '' (W_M ×ˢ Metric.ball (0 : Euc k) ε)) ∧
        Set.LeftInvOn inv (normalExp ι ν) (W_M ×ˢ Metric.ball (0 : Euc k) ε) ∧
        Set.RightInvOn inv (normalExp ι ν) (normalExp ι ν '' (W_M ×ˢ Metric.ball (0 : Euc k) ε))) := by
  classical
  let E := normalExp ι ν
  let U₀ : Set (Euc m × Euc k) := U_M ×ˢ (univ : Set (Euc k))
  have hU₀_open : IsOpen U₀ := hU.prod isOpen_univ
  have hE_c1 : ContDiffOn ℝ 1 E U₀ := contDiffOn_normalExp hι hν
  have hE_fderiv_cont : ContinuousOn (fderiv ℝ E) U₀ :=
    (hE_c1.fderiv_of_isOpen hU₀_open (m := 0) (by norm_num)).continuousOn
  let U_reg : Set (Euc m × Euc k) := {p ∈ U₀ | Function.Bijective (fderiv ℝ E p)}
  have hU_reg_open : IsOpen U_reg := isOpen_bijective_clm_on hU₀_open hE_fderiv_cont
  let K₀ : Set (Euc m × Euc k) := K ×ˢ ({(0 : Euc k)} : Set (Euc k))
  have hK₀_compact : IsCompact K₀ := hK.prod isCompact_singleton
  have hK₀_sub : K₀ ⊆ U_reg := by
    rintro ⟨x, v⟩ ⟨hxK, hv0⟩
    rw [mem_singleton_iff] at hv0
    subst hv0
    refine ⟨⟨hKU hxK, mem_univ _⟩, ?_⟩
    have hd := hasFDerivAt_normalExp_zero hU hι hν (hKU hxK)
    rw [hd.fderiv]
    exact hframe x hxK
  have hE_loc : ∀ p ∈ K₀, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U_reg ∧
      Topology.IsOpenEmbedding (V.domRestrict E) := by
    intro p hpK₀
    have hp_reg : p ∈ U_reg := hK₀_sub hpK₀
    have hEc : ContDiffAt ℝ 1 E p := hE_c1.contDiffAt (hU₀_open.mem_nhds hp_reg.1)
    let L : (Euc m × Euc k) ≃L[ℝ] Euc n :=
      (LinearEquiv.ofBijective (fderiv ℝ E p).toLinearMap hp_reg.2).toContinuousLinearEquiv
    have hL_fderiv : HasFDerivAt E (L : (Euc m × Euc k) →L[ℝ] Euc n) p := by
      have hLeq : (L : (Euc m × Euc k) →L[ℝ] Euc n) = fderiv ℝ E p :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]
      exact (hEc.differentiableAt one_ne_zero).hasFDerivAt
    let ph := hEc.toOpenPartialHomeomorph E hL_fderiv one_ne_zero
    let V : Set (Euc m × Euc k) := ph.source ∩ U_reg
    have hV_open : IsOpen V := ph.open_source.inter hU_reg_open
    have hpV : p ∈ V := ⟨hEc.mem_toOpenPartialHomeomorph_source hL_fderiv one_ne_zero, hp_reg⟩
    have hV_sub : V ⊆ U_reg := inter_subset_right
    have hV_emb : Topology.IsOpenEmbedding (V.domRestrict E) := by
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((hE_c1.continuousOn.mono (hV_sub.trans fun _ h => h.1)).domRestrict) ?_ ?_
      · intro a b hab
        exact Subtype.ext (ph.injOn a.2.1 b.2.1 hab)
      · intro S hS
        obtain ⟨T, hT_open, hST⟩ := isOpen_induced_iff.mp hS
        have himg : V.domRestrict E '' S = ph '' (T ∩ V) := by
          ext y
          constructor
          · rintro ⟨⟨z, hzV⟩, hzS, rfl⟩
            have hzT : z ∈ T := by rw [← hST] at hzS; exact hzS
            exact ⟨z, ⟨hzT, hzV⟩, rfl⟩
          · rintro ⟨z, ⟨hzT, hzV⟩, rfl⟩
            exact ⟨⟨z, hzV⟩, by rw [← hST]; exact hzT, rfl⟩
        rw [himg]
        exact ph.isOpen_image_of_subset_source (hT_open.inter hV_open)
          (inter_subset_right.trans inter_subset_left)
    exact ⟨V, hV_open, hpV, hV_sub, hV_emb⟩
  have hE_inj_K₀ : Set.InjOn E K₀ := by
    rintro ⟨x₁, v₁⟩ ⟨hx₁, hv₁⟩ ⟨x₂, v₂⟩ ⟨hx₂, hv₂⟩ hEq
    rw [mem_singleton_iff] at hv₁ hv₂
    subst hv₁ hv₂
    have hιeq : ι x₁ = ι x₂ := by simpa [E, normalExp] using hEq
    exact Prod.ext (hinj hx₁ hx₂ hιeq) rfl
  obtain ⟨W, hW_open, hK₀W, hWU_reg, hW_inj, _, hW_emb, _⟩ :=
    isOpenEmbedding_nhd_of_localHomeo_injOn_compact hK₀_compact hU_reg_open hK₀_sub
      (hE_c1.continuousOn.mono (by exact fun _ h => h.1)) hE_loc hE_inj_K₀
  have htube : ∃ W_M : Set (Euc m), ∃ V_k : Set (Euc k),
      IsOpen W_M ∧ IsOpen V_k ∧ K ⊆ W_M ∧ ({(0 : Euc k)} : Set (Euc k)) ⊆ V_k ∧ W_M ×ˢ V_k ⊆ W :=
    generalized_tube_lemma hK isCompact_singleton hW_open hK₀W
  obtain ⟨W_M', V_k, hW_M'_open, hV_k_open, hKW_M', h0V_k, hprod_sub⟩ := htube
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV_k_open 0 (h0V_k rfl)
  let W_M := W_M' ∩ U_M
  have hW_M_open : IsOpen W_M := hW_M'_open.inter hU
  have hKW_M : K ⊆ W_M := subset_inter hKW_M' hKU
  have hW_MU : W_M ⊆ U_M := inter_subset_right
  let Ω : Set (Euc m × Euc k) := W_M ×ˢ Metric.ball (0 : Euc k) ε
  have hΩ_open : IsOpen Ω := hW_M_open.prod Metric.isOpen_ball
  have hΩ_sub_W : Ω ⊆ W := by
    intro p hp
    exact hprod_sub ⟨hp.1.1, hball_sub hp.2⟩
  have hΩ_sub_Ureg : Ω ⊆ U_reg := hΩ_sub_W.trans hWU_reg
  have hΩ_inj : Set.InjOn E Ω := hW_inj.mono hΩ_sub_W
  have hΩ_openMap : IsOpenMap (Ω.domRestrict E) := by
    intro S hS
    obtain ⟨T, hT_open, hST⟩ := isOpen_induced_iff.mp hS
    let S' : Set W := ((↑) : W → Euc m × Euc k) ⁻¹' (T ∩ Ω)
    have hS'_open : IsOpen S' := (hT_open.inter hΩ_open).preimage continuous_subtype_val
    have himg : Ω.domRestrict E '' S = W.domRestrict E '' S' := by
      ext y
      constructor
      · rintro ⟨⟨z, hzΩ⟩, hzS, rfl⟩
        have hzT : z ∈ T := by rw [← hST] at hzS; exact hzS
        exact ⟨⟨z, hΩ_sub_W hzΩ⟩, ⟨hzT, hzΩ⟩, rfl⟩
      · rintro ⟨⟨z, _⟩, ⟨hzT, hzΩ⟩, rfl⟩
        exact ⟨⟨z, hzΩ⟩, by rw [← hST]; exact hzT, rfl⟩
    rw [himg]
    exact hW_emb.isOpenMap S' hS'_open
  have hΩ_img_open : IsOpen (E '' Ω) := by
    have : E '' Ω = Ω.domRestrict E '' Set.univ := by ext y; simp [Set.domRestrict]
    rw [this]
    exact hΩ_openMap Set.univ isOpen_univ
  have hΩ_emb : Topology.IsOpenEmbedding (Ω.domRestrict E) :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((hE_c1.continuousOn.mono (hΩ_sub_Ureg.trans fun _ h => h.1)).domRestrict)
      (fun a b hab => Subtype.ext (hΩ_inj a.2 b.2 hab))
      hΩ_openMap
  let eEquiv : Ω ≃ (E '' Ω) := Equiv.ofBijective
    (fun x : Ω => ⟨E x.1, mem_image_of_mem E x.2⟩)
    ⟨fun x y hxy => Subtype.ext (hΩ_inj x.2 y.2 (congrArg Subtype.val hxy)),
     fun ⟨y, x, hxΩ, hxy⟩ => ⟨⟨x, hxΩ⟩, Subtype.ext hxy⟩⟩
  have he_cont : Continuous eEquiv :=
    Continuous.subtype_mk ((hE_c1.continuousOn.mono (hΩ_sub_Ureg.trans fun _ h => h.1)).domRestrict) _
  have he_open : IsOpenMap eEquiv := by
    intro S hS
    rw [isOpen_induced_iff]
    refine ⟨Ω.domRestrict E '' S, hΩ_openMap S hS, ?_⟩
    ext ⟨y, hy⟩
    simp only [mem_preimage, mem_image, eEquiv]
    constructor
    · rintro ⟨x, hxS, hxy⟩
      exact ⟨x, hxS, Subtype.ext hxy⟩
    · rintro ⟨x, hxS, hxy⟩
      exact ⟨x, hxS, congrArg Subtype.val hxy⟩
  have he_inv_cont : Continuous eEquiv.symm := by
    rw [continuous_def]
    intro S hS
    have hpre : eEquiv.symm ⁻¹' S = eEquiv '' S := by ext y; simp
    rw [hpre]
    exact he_open S hS
  let inv : Euc n → Euc m × Euc k := fun y =>
    if hy : y ∈ E '' Ω then (eEquiv.symm ⟨y, hy⟩).1 else (0, 0)
  have hinv_left : Set.LeftInvOn inv E Ω := by
    intro p hp
    have hmem : E p ∈ E '' Ω := mem_image_of_mem E hp
    simp only [inv, dite_eq_left hmem]
    have h := eEquiv.symm_apply_apply ⟨p, hp⟩
    exact congrArg Subtype.val h
  have hinv_right : Set.RightInvOn inv E (E '' Ω) := by
    intro y hy
    simp only [inv, dite_eq_left hy]
    have h := eEquiv.apply_symm_apply ⟨y, hy⟩
    exact congrArg Subtype.val h
  have hinv_c1 : ContDiffOn ℝ 1 inv (E '' Ω) := by
    intro y hy
    obtain ⟨p, hpΩ, rfl⟩ := hy
    have hp_reg : p ∈ U_reg := hΩ_sub_Ureg hpΩ
    have hEc : ContDiffAt ℝ 1 E p := hE_c1.contDiffAt (hU₀_open.mem_nhds hp_reg.1)
    let L : (Euc m × Euc k) ≃L[ℝ] Euc n :=
      (LinearEquiv.ofBijective (fderiv ℝ E p).toLinearMap hp_reg.2).toContinuousLinearEquiv
    have hL_fderiv : HasFDerivAt E (L : (Euc m × Euc k) →L[ℝ] Euc n) p := by
      have hLeq : (L : (Euc m × Euc k) →L[ℝ] Euc n) = fderiv ℝ E p :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]
      exact (hEc.differentiableAt one_ne_zero).hasFDerivAt
    let ph := hEc.toOpenPartialHomeomorph E hL_fderiv one_ne_zero
    have hloc_c1 : ContDiffAt ℝ 1 (hEc.localInverse hL_fderiv one_ne_zero) (E p) :=
      hEc.to_localInverse hL_fderiv one_ne_zero
    have hloc_eq : inv =ᶠ[𝓝 (E p)] hEc.localInverse hL_fderiv one_ne_zero := by
      have htgt_open : IsOpen (E '' (ph.source ∩ Ω)) := by
        have h1 : E '' (ph.source ∩ Ω) = ph '' (ph.source ∩ Ω) := rfl
        rw [h1]
        exact ph.isOpen_image_of_subset_source (ph.open_source.inter hΩ_open) inter_subset_left
      have htgt_nhds : E '' (ph.source ∩ Ω) ∈ 𝓝 (E p) :=
        htgt_open.mem_nhds (mem_image_of_mem E
          ⟨hEc.mem_toOpenPartialHomeomorph_source hL_fderiv one_ne_zero, hpΩ⟩)
      filter_upwards [htgt_nhds] with z hz
      obtain ⟨q, ⟨hq_src, hqΩ⟩, rfl⟩ := hz
      rw [hinv_left hqΩ]
      exact (ph.left_inv hq_src).symm
    exact (hloc_c1.congr_of_eventuallyEq hloc_eq).contDiffWithinAt
  refine ⟨ε, hε_pos, W_M, hW_M_open, hKW_M, hW_MU, hΩ_inj, hΩ_img_open, hΩ_emb,
    ⟨{ toEquiv := eEquiv, continuous_toFun := he_cont, continuous_invFun := he_inv_cont }⟩,
    fun p hp => (hΩ_sub_Ureg hp).2, ⟨inv, hinv_c1, hinv_left, hinv_right⟩⟩

/-- **Tubular neighborhood theorem for a compact metric space `S`** (e.g., closed submanifolds
`S¹ ↪ ℝ⁴`, `S² ↪ ℝ⁴`, or `D² ↪ ℝ⁴`): if `E : S × ℝᵏ → ℝⁿ` is continuous on `S × B(0, r)`,
locally an open embedding at every `(x, 0)`, and injective on `S × {0}`, then there exists
`ε > 0` such that `E` is an open embedding (and homeomorphism onto its open image) on
`S × B(0, ε)`. -/
theorem exists_tubular_neighborhood_compact_space
    {S : Type*} [MetricSpace S] [CompactSpace S] {k n : ℕ} {r : ℝ} (hr : 0 < r)
    {E : S × Euc k → Euc n}
    (hE_cont : ContinuousOn E (Set.univ ×ˢ Metric.ball (0 : Euc k) r))
    (hE_loc : ∀ x : S, ∃ V, IsOpen V ∧ (x, (0 : Euc k)) ∈ V ∧
      V ⊆ Set.univ ×ˢ Metric.ball (0 : Euc k) r ∧ Topology.IsOpenEmbedding (V.domRestrict E))
    (hE_inj : Function.Injective (fun x : S => E (x, 0))) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧
      Set.InjOn E (Set.univ ×ˢ Metric.ball (0 : Euc k) ε) ∧
      IsOpen (E '' (Set.univ ×ˢ Metric.ball (0 : Euc k) ε)) ∧
      Topology.IsOpenEmbedding ((Set.univ ×ˢ Metric.ball (0 : Euc k) ε).domRestrict E) ∧
      Nonempty ((S × Metric.ball (0 : Euc k) ε) ≃ₜ
        (E '' (Set.univ ×ˢ Metric.ball (0 : Euc k) ε))) := by
  let K₀ : Set (S × Euc k) := Set.univ ×ˢ ({(0 : Euc k)} : Set (Euc k))
  let U₀ : Set (S × Euc k) := Set.univ ×ˢ Metric.ball (0 : Euc k) r
  have hK₀ : IsCompact K₀ := isCompact_univ.prod isCompact_singleton
  have hU₀ : IsOpen U₀ := isOpen_univ.prod Metric.isOpen_ball
  have hK₀U₀ : K₀ ⊆ U₀ := by
    rintro ⟨x, v⟩ ⟨_, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    exact ⟨mem_univ _, Metric.mem_ball_self hr⟩
  have hloc' : ∀ p ∈ K₀, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U₀ ∧
      Topology.IsOpenEmbedding (V.domRestrict E) := by
    rintro ⟨x, v⟩ ⟨_, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    exact hE_loc x
  have hinj' : Set.InjOn E K₀ := by
    rintro ⟨x₁, v₁⟩ ⟨_, hv₁⟩ ⟨x₂, v₂⟩ ⟨_, hv₂⟩ hEq
    rw [mem_singleton_iff] at hv₁ hv₂
    subst hv₁ hv₂
    exact Prod.ext (hE_inj hEq) rfl
  obtain ⟨W, hW_open, hK₀W, hWU₀, hW_inj, _, hW_emb, _⟩ :=
    isOpenEmbedding_nhd_of_localHomeo_injOn_compact hK₀ hU₀ hK₀U₀ hE_cont hloc' hinj'
  obtain ⟨W_S, V_k, _, hV_k_open, hSW_S, h0V_k, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW_open hK₀W
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV_k_open 0 (h0V_k rfl)
  let ε := min δ r
  have hε_pos : 0 < ε := lt_min hδ_pos hr
  have hε_le : ε ≤ r := min_le_right δ r
  let Ω : Set (S × Euc k) := Set.univ ×ˢ Metric.ball (0 : Euc k) ε
  have hΩ_open : IsOpen Ω := isOpen_univ.prod Metric.isOpen_ball
  have hΩ_sub_W : Ω ⊆ W := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    exact hprod_sub ⟨hSW_S hx, hball_sub (Metric.ball_subset_ball (min_le_left δ r) hv)⟩
  have hΩ_inj : Set.InjOn E Ω := hW_inj.mono hΩ_sub_W
  have hΩ_openMap : IsOpenMap (Ω.domRestrict E) := by
    intro T hT
    obtain ⟨A, hA_open, hTA⟩ := isOpen_induced_iff.mp hT
    let T' : Set W := ((↑) : W → S × Euc k) ⁻¹' (A ∩ Ω)
    have hT'_open : IsOpen T' := (hA_open.inter hΩ_open).preimage continuous_subtype_val
    have himg : Ω.domRestrict E '' T = W.domRestrict E '' T' := by
      ext y
      constructor
      · rintro ⟨⟨z, hzΩ⟩, hzT, rfl⟩
        have hzA : z ∈ A := by rw [← hTA] at hzT; exact hzT
        exact ⟨⟨z, hΩ_sub_W hzΩ⟩, ⟨hzA, hzΩ⟩, rfl⟩
      · rintro ⟨⟨z, _⟩, ⟨hzA, hzΩ⟩, rfl⟩
        exact ⟨⟨z, hzΩ⟩, by rw [← hTA]; exact hzA, rfl⟩
    rw [himg]
    exact hW_emb.isOpenMap T' hT'_open
  have hΩ_img_open : IsOpen (E '' Ω) := by
    have : E '' Ω = Ω.domRestrict E '' Set.univ := by ext y; simp [Set.domRestrict]
    rw [this]
    exact hΩ_openMap Set.univ isOpen_univ
  have hΩ_emb : Topology.IsOpenEmbedding (Ω.domRestrict E) :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((hE_cont.mono (hΩ_sub_W.trans hWU₀)).domRestrict)
      (fun a b hab => Subtype.ext (hΩ_inj a.2 b.2 hab))
      hΩ_openMap
  let eProd : (S × Metric.ball (0 : Euc k) ε) ≃ₜ Ω :=
    { toFun := fun p => ⟨(p.1, p.2.1), ⟨mem_univ _, p.2.2⟩⟩
      invFun := fun q => (q.1.1, ⟨q.1.2, q.2.2⟩)
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      continuous_toFun :=
        Continuous.subtype_mk (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) _
      continuous_invFun :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _) }
  let eEquiv : Ω ≃ (E '' Ω) := Equiv.ofBijective
    (fun x : Ω => ⟨E x.1, mem_image_of_mem E x.2⟩)
    ⟨fun x y hxy => Subtype.ext (hΩ_inj x.2 y.2 (congrArg Subtype.val hxy)),
     fun ⟨y, x, hxΩ, hxy⟩ => ⟨⟨x, hxΩ⟩, Subtype.ext hxy⟩⟩
  have he_open : IsOpenMap eEquiv := by
    intro T hT
    rw [isOpen_induced_iff]
    refine ⟨Ω.domRestrict E '' T, hΩ_openMap T hT, ?_⟩
    ext ⟨y, hy⟩
    simp only [mem_preimage, mem_image, eEquiv]
    constructor
    · rintro ⟨x, hxT, hxy⟩; exact ⟨x, hxT, Subtype.ext hxy⟩
    · rintro ⟨x, hxT, hxy⟩; exact ⟨x, hxT, congrArg Subtype.val hxy⟩
  let eΩ : Ω ≃ₜ (E '' Ω) :=
    { toEquiv := eEquiv
      continuous_toFun := Continuous.subtype_mk ((hE_cont.mono (hΩ_sub_W.trans hWU₀)).domRestrict) _
      continuous_invFun := by
        rw [continuous_def]
        intro T hT
        have hpre : eEquiv.symm ⁻¹' T = eEquiv '' T := by ext y; simp
        change IsOpen (eEquiv.symm ⁻¹' T)
        rw [hpre]
        exact he_open T hT }
  exact ⟨ε, hε_pos, hε_le, hΩ_inj, hΩ_img_open, hΩ_emb, ⟨eProd.trans eΩ⟩⟩

/-- **Tubular neighborhood theorem for a compact subset `S ⊆ ℝⁿ`** with normal map
`E : S × ℝᵏ → ℝⁿ` satisfying `E(x, 0) = x`. -/
theorem exists_tubular_neighborhood_subset
    {k n : ℕ} {S : Set (Euc n)} (hS : IsCompact S) {r : ℝ} (hr : 0 < r)
    {E : S × Euc k → Euc n}
    (hE_cont : ContinuousOn E (Set.univ ×ˢ Metric.ball (0 : Euc k) r))
    (hE_loc : ∀ x : S, ∃ V, IsOpen V ∧ (x, (0 : Euc k)) ∈ V ∧
      V ⊆ Set.univ ×ˢ Metric.ball (0 : Euc k) r ∧ Topology.IsOpenEmbedding (V.domRestrict E))
    (hE_zero : ∀ x : S, E (x, 0) = x.1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧
      Set.InjOn E (Set.univ ×ˢ Metric.ball (0 : Euc k) ε) ∧
      IsOpen (E '' (Set.univ ×ˢ Metric.ball (0 : Euc k) ε)) ∧
      Topology.IsOpenEmbedding ((Set.univ ×ˢ Metric.ball (0 : Euc k) ε).domRestrict E) ∧
      Nonempty ((S × Metric.ball (0 : Euc k) ε) ≃ₜ
        (E '' (Set.univ ×ˢ Metric.ball (0 : Euc k) ε))) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  refine exists_tubular_neighborhood_compact_space hr hE_cont hE_loc ?_
  intro x₁ x₂ hEq
  dsimp only at hEq
  exact Subtype.ext (by rw [← hE_zero x₁, ← hE_zero x₂, hEq])

end TubularNeighborhoods

/-! ## Part 2: Hadamard's Lemma, Smooth Congruence, and the Morse Lemma -/

section HadamardAndMorse

/-! ### Parametric interval integrals on `[0, 1]` -/

/-- Continuity of a parametric interval integral `x ↦ ∫ t in 0..1, F (x, t)` on an open set `U`. -/
lemma continuousOn_intervalIntegral_zero_one
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {U : Set E} {Ω : Set (E × ℝ)} (hΩ : IsOpen Ω)
    (hUΩ : U ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω)
    {F : E × ℝ → G} (hF : ContinuousOn F Ω) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, F (x, t)) U := by
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcov : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ r_t > 0,
      ∀ x ∈ Metric.ball x₀ r_t, ∀ s ∈ Metric.ball t r_t,
        (x, s) ∈ Ω ∧ dist (F (x, s)) (F (x₀, t)) < ε / 4 := by
    intro t ht
    have hmem : (x₀, t) ∈ Ω := hUΩ ⟨hx₀, ht⟩
    have hcont_pt : ContinuousAt F (x₀, t) := hF.continuousAt (hΩ.mem_nhds hmem)
    have h1 : ∀ᶠ p in 𝓝 (x₀, t), p ∈ Ω ∧ dist (F p) (F (x₀, t)) < ε / 4 :=
      Filter.Eventually.and (hΩ.mem_nhds hmem)
        (Metric.tendsto_nhds.mp hcont_pt.tendsto (ε / 4) (by positivity))
    obtain ⟨r_t, hr_t_pos, hr_t⟩ := Metric.eventually_nhds_iff.mp h1
    refine ⟨r_t, hr_t_pos, fun x hx s hs => hr_t ?_⟩
    rw [Prod.dist_eq]
    exact max_lt hx hs
  choose r_t hr_t_pos hr_t using hcov
  have hopen_cov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : Set.Icc (0 : ℝ) 1, Metric.ball t.1 (r_t t.1 t.2) :=
    fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hr_t_pos t ht)⟩
  obtain ⟨fin, hfin⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc (0 : ℝ) 1 => Metric.ball t.1 (r_t t.1 t.2))
    (fun _ => Metric.isOpen_ball) hopen_cov
  have hfin_ne : fin.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have := hfin h0
    simp [hempty] at this
  let ρ : ℝ := fin.inf' hfin_ne fun t => r_t t.1 t.2
  have hρ_pos : 0 < ρ := by
    rw [Finset.lt_inf'_iff]
    intro t _
    exact hr_t_pos t.1 t.2
  refine ⟨ρ, hρ_pos, fun x hxU hdist => ?_⟩
  have hx_in_ball : ∀ t : Set.Icc (0 : ℝ) 1, t ∈ fin → x ∈ Metric.ball x₀ (r_t t.1 t.2) := by
    intro t ht
    exact lt_of_lt_of_le hdist (Finset.inf'_le (fun s : Set.Icc (0 : ℝ) 1 => r_t s.1 s.2) ht)
  have hFx_int : IntervalIntegrable (fun t => F (x, t)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => hUΩ ⟨hxU, ht⟩)
  have hFx₀_int : IntervalIntegrable (fun t => F (x₀, t)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => hUΩ ⟨hx₀, ht⟩)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hFx_int hFx₀_int]
  have hbound : ‖∫ t in (0 : ℝ)..1, (F (x, t) - F (x₀, t))‖ ≤ (ε / 2) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    obtain ⟨s, hsfin, hts⟩ := mem_iUnion₂.mp (hfin htI)
    have h1 := (hr_t s.1 s.2 x (hx_in_ball s hsfin) t hts).2
    have h2 := (hr_t s.1 s.2 x₀ (Metric.mem_ball_self (hr_t_pos s.1 s.2)) t hts).2
    calc ‖F (x, t) - F (x₀, t)‖
      _ = dist (F (x, t)) (F (x₀, t)) := (dist_eq_norm _ _).symm
      _ ≤ dist (F (x, t)) (F (x₀, s.1)) + dist (F (x₀, s.1)) (F (x₀, t)) := dist_triangle _ _ _
      _ = dist (F (x, t)) (F (x₀, s.1)) + dist (F (x₀, t)) (F (x₀, s.1)) := by rw [dist_comm (F (x₀, s.1))]
      _ ≤ ε / 4 + ε / 4 := (add_lt_add h1 h2).le
      _ = ε / 2 := by ring
  have hbound' : ‖∫ t in (0 : ℝ)..1, (F (x, t) - F (x₀, t))‖ ≤ ε / 2 := by
    simpa using hbound
  exact lt_of_le_of_lt hbound' (half_lt_self hε)

/-- Differentiation under the interval integral `x ↦ ∫ t in 0..1, F (x, t)` for `C¹` integrands
(in a finite-dimensional domain `E` so closed balls are compact). -/
lemma hasFDerivAt_intervalIntegral_zero_one
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {U : Set E} {Ω : Set (E × ℝ)} (hΩ : IsOpen Ω)
    (hUΩ : U ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω)
    {F : E × ℝ → G} (hF : ContDiffOn ℝ 1 F Ω)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, F (x, t))
      (∫ t in (0 : ℝ)..1, (fderiv ℝ F (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  have hslice : ({x₀} : Set E) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rw [mem_singleton_iff] at hx
    subst hx
    exact hUΩ ⟨hx₀, ht⟩
  obtain ⟨V, W, hV_open, _, hx₀V, hIW, hVW_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hΩ hslice
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV_open x₀ (hx₀V rfl)
  let δ' := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hcb_sub : Metric.closedBall x₀ δ' ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact hVW_sub ⟨hball_sub (Metric.closedBall_subset_ball (half_lt_self hδ_pos) hx), hIW ht⟩
  let F' : E → ℝ → (E →L[ℝ] G) :=
    fun x t => (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hF'_cont : ContinuousOn (fun p : E × ℝ => F' p.1 p.2) Ω := by
    have hfd : ContinuousOn (fderiv ℝ F) Ω :=
      (hF.fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn
    let compInl : ((E × ℝ) →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
      (ContinuousLinearMap.compL ℝ E (E × ℝ) G).flip (ContinuousLinearMap.inl ℝ E ℝ)
    have hcomp_eq : (fun p : E × ℝ => F' p.1 p.2) = fun p => compInl (fderiv ℝ F p) := by
      funext p
      exact ContinuousLinearMap.ext fun _ => rfl
    rw [hcomp_eq]
    exact compInl.continuous.comp_continuousOn hfd
  have hex_M : ∃ M : ℝ, ∀ x ∈ Metric.ball x₀ δ', ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F' x t‖ ≤ M := by
    have hK_compact : IsCompact (Metric.closedBall x₀ δ' ×ˢ Set.Icc (0 : ℝ) 1) :=
      (isCompact_closedBall x₀ δ').prod isCompact_Icc
    have hK_ne : (Metric.closedBall x₀ δ' ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
      ⟨(x₀, 0), Metric.mem_closedBall_self hδ'_pos.le, left_mem_Icc.mpr zero_le_one⟩
    have hnorm_cont : ContinuousOn (fun p : E × ℝ => ‖F' p.1 p.2‖)
        (Metric.closedBall x₀ δ' ×ˢ Set.Icc (0 : ℝ) 1) :=
      continuous_norm.comp_continuousOn (hF'_cont.mono hcb_sub)
    obtain ⟨p_max, _, hp_max⟩ := hK_compact.exists_isMaxOn hK_ne hnorm_cont
    refine ⟨‖F' p_max.1 p_max.2‖, fun x hx t ht => ?_⟩
    exact hp_max (a := (x, t)) ⟨Metric.ball_subset_closedBall hx, ht⟩
  obtain ⟨M, hbound⟩ := hex_M
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (F := fun x t => F (x, t)) (F' := F')
    (s := Metric.ball x₀ δ') (bound := fun _ => M)
    (Metric.ball_mem_nhds x₀ hδ'_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [Metric.ball_mem_nhds x₀ hδ'_pos] with x hx
    have hc : ContinuousOn (fun t => F (x, t)) (Set.Icc 0 1) :=
      hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => hcb_sub ⟨Metric.ball_subset_closedBall hx, ht⟩)
    rw [Set.uIoc_of_le zero_le_one]
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => hUΩ ⟨hx₀, ht⟩)
  · have hc : ContinuousOn (fun t => F' x₀ t) (Set.Icc 0 1) :=
      hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => hUΩ ⟨hx₀, ht⟩)
    rw [Set.uIoc_of_le zero_le_one]
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine Filter.Eventually.of_forall fun t ht x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hbound x hx t ⟨ht.1.le, ht.2⟩
  · refine Filter.Eventually.of_forall fun t ht x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem : (x, t) ∈ Ω := hcb_sub ⟨Metric.ball_subset_closedBall hx, ⟨ht.1.le, ht.2⟩⟩
    have hF_diff : HasFDerivAt F (fderiv ℝ F (x, t)) (x, t) :=
      ((hF.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
    have hinl : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x := by
      have hinl_eq : (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ) =
          ContinuousLinearMap.inl ℝ E ℝ := ContinuousLinearMap.ext fun _ => rfl
      rw [← hinl_eq]
      exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    exact hF_diff.comp x hinl

/-- Higher regularity (`C^m` for any `m : ℕ`) of a parametric interval integral
`x ↦ ∫ t in 0..1, F (x, t)`. -/
lemma contDiffOn_intervalIntegral_zero_one
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (m : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {U : Set E} {Ω : Set (E × ℝ)}, IsOpen U → IsOpen Ω →
      U ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω →
      ∀ {F : E × ℝ → G}, ContDiffOn ℝ m F Ω →
      ContDiffOn ℝ m (fun x => ∫ t in (0 : ℝ)..1, F (x, t)) U := by
  induction m with
  | zero =>
    intro G _ _ _ U Ω _ hΩ hUΩ F hF
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_intervalIntegral_zero_one hΩ hUΩ hF.continuousOn
  | succ m ih =>
    intro G _ _ _ U Ω hU hΩ hUΩ F hF
    have hF1 : ContDiffOn ℝ 1 F Ω := hF.of_le (by simp)
    have hfd_eq : ∀ x ∈ U,
        HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, F (y, t))
          (∫ t in (0 : ℝ)..1, (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
      fun x hx => hasFDerivAt_intervalIntegral_zero_one hΩ hUΩ hF1 hx
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hfd_eq x hx).differentiableAt.differentiableWithinAt,
      fun htop => False.elim (by simp at htop), ?_⟩
    let F' : E × ℝ → (E →L[ℝ] G) :=
      fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hF'_cd : ContDiffOn ℝ m F' Ω := by
      have hfd : ContDiffOn ℝ m (fderiv ℝ F) Ω :=
        hF.fderiv_of_isOpen hΩ (by simp)
      let compInl : ((E × ℝ) →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
        (ContinuousLinearMap.compL ℝ E (E × ℝ) G).flip (ContinuousLinearMap.inl ℝ E ℝ)
      have hcomp_eq : F' = fun p => compInl (fderiv ℝ F p) := by
        funext p
        exact ContinuousLinearMap.ext fun _ => rfl
      rw [hcomp_eq]
      exact compInl.contDiff.comp_contDiffOn hfd
    have hint_cd : ContDiffOn ℝ m (fun x => ∫ t in (0 : ℝ)..1, F' (x, t)) U :=
      ih hU hΩ hUΩ hF'_cd
    refine hint_cd.congr fun x hx => ?_
    exact (hfd_eq x hx).fderiv

/-- `C^∞` regularity of a parametric interval integral `x ↦ ∫ t in 0..1, F (x, t)`. -/
lemma contDiffOn_intervalIntegral_zero_one_infty
    {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {U : Set E} {Ω : Set (E × ℝ)} (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hUΩ : U ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω)
    {F : E × ℝ → G} (hF : ContDiffOn ℝ ∞ F Ω) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, F (x, t)) U := by
  rw [contDiffOn_infty]
  intro m
  exact contDiffOn_intervalIntegral_zero_one m hU hΩ hUΩ (hF.of_le (by simp))

/-! ### Hadamard's Lemma and Quadratic Hadamard Lemma -/

/-- Basis expansion in `Euc n` along the standard orthonormal vectors `EuclideanSpace.single i 1`. -/
lemma euc_eq_sum_single {n : ℕ} (x : Euc n) :
    x = ∑ i : Fin n, (x i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

/-- Scaling a vector in `B(0, r)` by `t ∈ [0, 1]` stays inside `B(0, r)`. -/
lemma smul_mem_ball_of_mem_Icc {n : ℕ} {r : ℝ} {x : Euc n} (hx : x ∈ Metric.ball (0 : Euc n) r)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • x ∈ Metric.ball (0 : Euc n) r := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)
    _ = ‖x‖ := one_mul _
    _ < r := hx

/-- **Hadamard's Lemma** on an open ball `B(0, r) ⊆ ℝⁿ`:
If `f : ℝⁿ → ℝ` is `C^{k+1}` on `B(0, r)` (`0 < r`) and `f 0 = 0`, then there exist `C^k`
functions `g : Fin n → ℝⁿ → ℝ` on `B(0, r)` such that
`f x = ∑ i, x i * g i x` for all `x ∈ B(0, r)` and `g i 0 = Df(0)(e_i)`. -/
theorem hadamard_lemma
    {n k : ℕ} {r : ℝ} (_hr : 0 < r) {f : Euc n → ℝ}
    (hf : ContDiffOn ℝ (k + 1) f (Metric.ball (0 : Euc n) r)) (hf0 : f 0 = 0) :
    ∃ g : Fin n → Euc n → ℝ,
      (∀ i, ContDiffOn ℝ k (g i) (Metric.ball (0 : Euc n) r)) ∧
      (∀ x ∈ Metric.ball (0 : Euc n) r, f x = ∑ i : Fin n, x i * g i x) ∧
      (∀ i, g i 0 = fderiv ℝ f 0 (EuclideanSpace.single i (1 : ℝ))) := by
  let g : Fin n → Euc n → ℝ := fun i x =>
    ∫ t in (0 : ℝ)..1, fderiv ℝ f (t • x) (EuclideanSpace.single i (1 : ℝ))
  let Ω : Set (Euc n × ℝ) := {p : Euc n × ℝ | p.2 • p.1 ∈ Metric.ball (0 : Euc n) r}
  have hΩ_open : IsOpen Ω :=
    Metric.isOpen_ball.preimage (continuous_snd.smul continuous_fst)
  have hballΩ : Metric.ball (0 : Euc n) r ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change t • x ∈ Metric.ball (0 : Euc n) r
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ < r := hx
  have hf_fd : ContDiffOn ℝ k (fderiv ℝ f) (Metric.ball (0 : Euc n) r) :=
    hf.fderiv_of_isOpen Metric.isOpen_ball le_rfl
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i
    have hF_cd : ContDiffOn ℝ k
        (fun p : Euc n × ℝ => fderiv ℝ f (p.2 • p.1) (EuclideanSpace.single i (1 : ℝ))) Ω := by
      have hsmul : ContDiffOn ℝ k (fun p : Euc n × ℝ => p.2 • p.1) Ω :=
        (contDiff_snd.smul contDiff_fst).contDiffOn
      have hcomp : ContDiffOn ℝ k (fun p : Euc n × ℝ => fderiv ℝ f (p.2 • p.1)) Ω :=
        hf_fd.comp hsmul (fun p hp => hp)
      exact hcomp.clm_apply contDiffOn_const
    exact contDiffOn_intervalIntegral_zero_one k Metric.isOpen_ball hΩ_open hballΩ hF_cd
  · intro x hx
    have hline : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t • x ∈ Metric.ball (0 : Euc n) r := fun t ht =>
      smul_mem_ball_of_mem_Icc hx (by rwa [Set.uIcc_of_le zero_le_one] at ht)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => f (s • x)) (fderiv ℝ f (t • x) x) t := by
      intro t ht
      have hdiff : HasFDerivAt f (fderiv ℝ f (t • x)) (t • x) :=
        ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hline t ht))).differentiableAt
          (by simp)).hasFDerivAt
      have hsmul : HasDerivAt (fun s : ℝ => s • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      exact hdiff.comp_hasDerivAt t hsmul
    have hcont_deriv : ContinuousOn (fun t : ℝ => fderiv ℝ f (t • x) x) (Set.uIcc 0 1) := by
      have h1 : ContinuousOn (fderiv ℝ f) (Metric.ball (0 : Euc n) r) := hf_fd.continuousOn
      have h2 : ContinuousOn (fun t : ℝ => fderiv ℝ f (t • x)) (Set.uIcc 0 1) :=
        h1.comp (continuousOn_id.smul continuousOn_const) hline
      exact (ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_continuousOn h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_deriv.intervalIntegrable
    have hfx : f x = ∫ t in (0 : ℝ)..1, fderiv ℝ f (t • x) x := by
      simpa [hf0] using hftc.symm
    rw [hfx]
    have hsum_eq : ∀ t : ℝ, fderiv ℝ f (t • x) x =
        ∑ i : Fin n, x i * fderiv ℝ f (t • x) (EuclideanSpace.single i (1 : ℝ)) := by
      intro t
      nth_rw 2 [euc_eq_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    simp_rw [hsum_eq]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul]
    · intro i _
      apply ContinuousOn.intervalIntegrable
      have h1 : ContinuousOn (fderiv ℝ f) (Metric.ball (0 : Euc n) r) := hf_fd.continuousOn
      have h2 : ContinuousOn (fun t : ℝ => fderiv ℝ f (t • x)) (Set.uIcc 0 1) :=
        h1.comp (continuousOn_id.smul continuousOn_const) hline
      exact continuousOn_const.mul
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn h2)
  · intro i
    simp [g]

/-- `C^∞` version of **Hadamard's Lemma** on an open ball `B(0, r) ⊆ ℝⁿ`. -/
theorem hadamard_lemma_smooth
    {n : ℕ} {r : ℝ} (_hr : 0 < r) {f : Euc n → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball (0 : Euc n) r)) (hf0 : f 0 = 0) :
    ∃ g : Fin n → Euc n → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (g i) (Metric.ball (0 : Euc n) r)) ∧
      (∀ x ∈ Metric.ball (0 : Euc n) r, f x = ∑ i : Fin n, x i * g i x) ∧
      (∀ i, g i 0 = fderiv ℝ f 0 (EuclideanSpace.single i (1 : ℝ))) := by
  let g : Fin n → Euc n → ℝ := fun i x =>
    ∫ t in (0 : ℝ)..1, fderiv ℝ f (t • x) (EuclideanSpace.single i (1 : ℝ))
  let Ω : Set (Euc n × ℝ) := {p : Euc n × ℝ | p.2 • p.1 ∈ Metric.ball (0 : Euc n) r}
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball.preimage (continuous_snd.smul continuous_fst)
  have hballΩ : Metric.ball (0 : Euc n) r ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change t • x ∈ Metric.ball (0 : Euc n) r
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)) hx
  have hf_fd : ContDiffOn ℝ ∞ (fderiv ℝ f) (Metric.ball (0 : Euc n) r) :=
    hf.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  refine ⟨g, ?_, ?_, fun i => by simp [g]⟩
  · intro i
    have hF_cd : ContDiffOn ℝ ∞
        (fun p : Euc n × ℝ => fderiv ℝ f (p.2 • p.1) (EuclideanSpace.single i (1 : ℝ))) Ω :=
      (hf_fd.comp (contDiff_snd.smul contDiff_fst).contDiffOn (fun p hp => hp)).clm_apply
        contDiffOn_const
    exact contDiffOn_intervalIntegral_zero_one_infty Metric.isOpen_ball hΩ_open hballΩ hF_cd
  · intro x hx
    have hline : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t • x ∈ Metric.ball (0 : Euc n) r := fun t ht =>
      smul_mem_ball_of_mem_Icc hx (by rwa [Set.uIcc_of_le zero_le_one] at ht)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => f (s • x)) (fderiv ℝ f (t • x) x) t := by
      intro t ht
      have hdiff : HasFDerivAt f (fderiv ℝ f (t • x)) (t • x) :=
        ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hline t ht))).differentiableAt
          (by simp)).hasFDerivAt
      exact hdiff.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const x)
    have hcont_deriv : ContinuousOn (fun t : ℝ => fderiv ℝ f (t • x) x) (Set.uIcc 0 1) :=
      (ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_continuousOn
        (hf_fd.continuousOn.comp (continuousOn_id.smul continuousOn_const) hline)
    have hfx : f x = ∫ t in (0 : ℝ)..1, fderiv ℝ f (t • x) x := by
      simpa [hf0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        hcont_deriv.intervalIntegrable).symm
    rw [hfx]
    have hsum_eq : ∀ t : ℝ, fderiv ℝ f (t • x) x =
        ∑ i : Fin n, x i * fderiv ℝ f (t • x) (EuclideanSpace.single i (1 : ℝ)) := by
      intro t
      nth_rw 2 [euc_eq_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    simp_rw [hsum_eq]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    · intro i _
      exact (continuousOn_const.mul
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
          (hf_fd.continuousOn.comp (continuousOn_id.smul continuousOn_const) hline))).intervalIntegrable

/-- The Hessian matrix of `f : ℝⁿ → ℝ` at `x₀` in standard Euclidean coordinates. -/
noncomputable def hessianMatrix {n : ℕ} (f : Euc n → ℝ) (x₀ : Euc n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x₀
      (EuclideanSpace.single j (1 : ℝ))

/-- Symmetry of the Hessian matrix at a `C²` point (Schwarz's theorem). -/
lemma hessianMatrix_isSymm {n : ℕ} {f : Euc n → ℝ} {x₀ : Euc n}
    (hf : ContDiffAt ℝ 2 f x₀) : (hessianMatrix f x₀).IsSymm := by
  ext i j
  change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ))) x₀
      (EuclideanSpace.single i (1 : ℝ)) =
    fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x₀
      (EuclideanSpace.single j (1 : ℝ))
  have hsymm := hf.isSymmSndFDerivAt (by simp) (EuclideanSpace.single j (1 : ℝ))
    (EuclideanSpace.single i (1 : ℝ))
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x₀ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : ∀ v w : Euc n,
      fderiv ℝ (fun y => fderiv ℝ f y v) x₀ w = fderiv ℝ (fderiv ℝ f) x₀ w v := by
    intro v w
    have h0 : HasFDerivAt (fun y => fderiv ℝ f y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x₀)) x₀ :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x₀ hfd.hasFDerivAt
    simpa using congrArg (fun L : Euc n →L[ℝ] ℝ => L w) h0.fderiv
  rw [hcomp, hcomp]
  exact hsymm.symm

/-- **Quadratic Hadamard Lemma at a critical point**:
If `f : ℝⁿ → ℝ` is `C^{k+2}` on `B(0, r)` (`0 < r`) with `f 0 = 0` and `Df(0) = 0`, then there
exists a symmetric-matrix-valued `C^k` map `H : ℝⁿ → Matrix (Fin n) (Fin n) ℝ` on `B(0, r)`
such that `f x = ∑ i, ∑ j, x i * H x i j * x j` on `B(0, r)` and `H 0 = (1/2) • Hess f(0)`. -/
theorem hadamard_quadratic_critical
    {n k : ℕ} {r : ℝ} (hr : 0 < r) {f : Euc n → ℝ}
    (hf : ContDiffOn ℝ (k + 2) f (Metric.ball (0 : Euc n) r))
    (hf0 : f 0 = 0) (hdf0 : fderiv ℝ f 0 = 0) :
    ∃ H : Euc n → Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, ContDiffOn ℝ k (fun x => H x i j) (Metric.ball (0 : Euc n) r)) ∧
      (∀ x ∈ Metric.ball (0 : Euc n) r, (H x).IsSymm) ∧
      (∀ x ∈ Metric.ball (0 : Euc n) r, f x = ∑ i : Fin n, ∑ j : Fin n, x i * H x i j * x j) ∧
      (∀ i j, H 0 i j = (1 / 2 : ℝ) * hessianMatrix f 0 i j) := by
  let g : Fin n → Euc n → ℝ := fun i x =>
    ∫ t in (0 : ℝ)..1, fderiv ℝ f (t • x) (EuclideanSpace.single i (1 : ℝ))
  let Ω : Set (Euc n × ℝ) := {p : Euc n × ℝ | p.2 • p.1 ∈ Metric.ball (0 : Euc n) r}
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball.preimage (continuous_snd.smul continuous_fst)
  have hballΩ : Metric.ball (0 : Euc n) r ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change t • x ∈ Metric.ball (0 : Euc n) r
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)) hx
  have hf_fd : ContDiffOn ℝ (k + 1) (fderiv ℝ f) (Metric.ball (0 : Euc n) r) :=
    hf.fderiv_of_isOpen Metric.isOpen_ball (by rw [add_assoc]; norm_num)
  have hg_cd : ∀ i, ContDiffOn ℝ (k + 1) (g i) (Metric.ball (0 : Euc n) r) := by
    intro i
    have hF_cd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
        (fun p : Euc n × ℝ => fderiv ℝ f (p.2 • p.1) (EuclideanSpace.single i (1 : ℝ))) Ω := by
      have hf_fd' : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ f) (Metric.ball (0 : Euc n) r) := by
        simpa [Nat.cast_add] using hf_fd
      exact (hf_fd'.comp (contDiff_snd.smul contDiff_fst).contDiffOn (fun p hp => hp)).clm_apply
        contDiffOn_const
    simpa [Nat.cast_add] using
      contDiffOn_intervalIntegral_zero_one (k + 1) Metric.isOpen_ball hΩ_open hballΩ hF_cd
  have hg0 : ∀ i, g i 0 = 0 := by
    intro i
    simp [g, hdf0]
  have hf_rep : ∀ x ∈ Metric.ball (0 : Euc n) r, f x = ∑ i : Fin n, x i * g i x := by
    intro x hx
    have hline : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t • x ∈ Metric.ball (0 : Euc n) r := fun t ht =>
      smul_mem_ball_of_mem_Icc hx (by rwa [Set.uIcc_of_le zero_le_one] at ht)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => f (s • x)) (fderiv ℝ f (t • x) x) t := by
      intro t ht
      have hdiff : HasFDerivAt f (fderiv ℝ f (t • x)) (t • x) :=
        ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hline t ht))).differentiableAt
          (by simp)).hasFDerivAt
      exact hdiff.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const x)
    have hcont_deriv : ContinuousOn (fun t : ℝ => fderiv ℝ f (t • x) x) (Set.uIcc 0 1) :=
      (ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_continuousOn
        (hf_fd.continuousOn.comp (continuousOn_id.smul continuousOn_const) hline)
    have hfx : f x = ∫ t in (0 : ℝ)..1, fderiv ℝ f (t • x) x := by
      simpa [hf0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        hcont_deriv.intervalIntegrable).symm
    rw [hfx]
    have hsum_eq : ∀ t : ℝ, fderiv ℝ f (t • x) x =
        ∑ i : Fin n, x i * fderiv ℝ f (t • x) (EuclideanSpace.single i (1 : ℝ)) := by
      intro t
      nth_rw 2 [euc_eq_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    simp_rw [hsum_eq]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    · intro i _
      exact (continuousOn_const.mul
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
          (hf_fd.continuousOn.comp (continuousOn_id.smul continuousOn_const) hline))).intervalIntegrable
  -- Compute `fderiv ℝ (g i) 0 (e_j) = (1/2) * hessianMatrix f 0 i j`.
  have hg_fderiv0 : ∀ i j,
      fderiv ℝ (g i) 0 (EuclideanSpace.single j (1 : ℝ)) = (1 / 2 : ℝ) * hessianMatrix f 0 i j := by
    intro i j
    let φ : Euc n → ℝ := fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))
    have hφ_c1 : ContDiffOn ℝ 1 φ (Metric.ball (0 : Euc n) r) :=
      (hf_fd.of_le (by simp)).clm_apply contDiffOn_const
    let F : Euc n × ℝ → ℝ := fun p => φ (p.2 • p.1)
    have hF_c1 : ContDiffOn ℝ 1 F Ω :=
      hφ_c1.comp (contDiff_snd.smul contDiff_fst).contDiffOn (fun p hp => hp)
    have hfd_g : HasFDerivAt (g i)
        (∫ t in (0 : ℝ)..1, (fderiv ℝ F (0, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ)) 0 :=
      hasFDerivAt_intervalIntegral_zero_one hΩ_open hballΩ hF_c1 (Metric.mem_ball_self hr)
    have hF_inl : ∀ t : ℝ,
        ((fderiv ℝ F (0, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ)) =
          t • fderiv ℝ φ 0 := by
      intro t
      have hφ_diff : HasFDerivAt φ (fderiv ℝ φ 0) ((fun p : Euc n × ℝ => p.2 • p.1) ((0 : Euc n), t)) := by
        simpa using
          ((hφ_c1.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableAt
            one_ne_zero).hasFDerivAt
      have hsmul_diff : HasFDerivAt (fun p : Euc n × ℝ => p.2 • p.1)
          (t • ContinuousLinearMap.fst ℝ (Euc n) ℝ) ((0 : Euc n), t) := by
        have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : Euc n), t))).smul
          (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : Euc n), t)))
        convert h using 1
        apply ContinuousLinearMap.ext
        rintro ⟨u, s⟩
        simp
      have hF_diff : HasFDerivAt F ((fderiv ℝ φ 0).comp (t • ContinuousLinearMap.fst ℝ (Euc n) ℝ))
          ((0 : Euc n), t) := by
        exact HasFDerivAt.comp ((0 : Euc n), t) hφ_diff hsmul_diff
      rw [hF_diff.fderiv]
      apply ContinuousLinearMap.ext
      intro u
      simp
    rw [hfd_g.fderiv]
    simp_rw [hF_inl]
    have hlin : (∫ t in (0 : ℝ)..1, t • fderiv ℝ φ 0) (EuclideanSpace.single j (1 : ℝ)) =
        ∫ t in (0 : ℝ)..1, (t • fderiv ℝ φ 0) (EuclideanSpace.single j (1 : ℝ)) := by
      have hint : IntervalIntegrable (fun t : ℝ => t • fderiv ℝ φ 0) MeasureTheory.volume 0 1 :=
        (continuous_id.smul continuous_const).continuousOn.intervalIntegrable
      exact (ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) hint).symm
    rw [hlin]
    simp only [smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_mul_const, integral_id]
    simp [hessianMatrix, φ]
  have hstep2 : ∀ i, ∃ h_i : Fin n → Euc n → ℝ,
      (∀ j, ContDiffOn ℝ k (h_i j) (Metric.ball (0 : Euc n) r)) ∧
      (∀ x ∈ Metric.ball (0 : Euc n) r, g i x = ∑ j : Fin n, x j * h_i j x) ∧
      (∀ j, h_i j 0 = fderiv ℝ (g i) 0 (EuclideanSpace.single j (1 : ℝ))) :=
    fun i => hadamard_lemma hr (hg_cd i) (hg0 i)
  choose h hh_cd hh_rep hh0 using hstep2
  let H : Euc n → Matrix (Fin n) (Fin n) ℝ :=
    fun x => Matrix.of fun i j => (h i j x + h j i x) / 2
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact ((hh_cd i j).add (hh_cd j i)).div_const 2
  · intro x _
    ext i j
    simp [H, add_comm]
  · intro x hx
    have h1 : f x = ∑ i : Fin n, ∑ j : Fin n, x i * h i j x * x j := by
      rw [hf_rep x hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hh_rep i x hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i : Fin n, ∑ j : Fin n, x i * h j i x * x j =
        ∑ i : Fin n, ∑ j : Fin n, x i * h i j x * x j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ i : Fin n, ∑ j : Fin n, x i * H x i j * x j =
        ((∑ i : Fin n, ∑ j : Fin n, x i * h i j x * x j) +
          (∑ i : Fin n, ∑ j : Fin n, x i * h j i x * x j)) / 2 := by
      simp only [H, Matrix.of_apply]
      have hterm : ∀ i j : Fin n,
          x i * ((h i j x + h j i x) / 2) * x j =
            (x i * h i j x * x j + x i * h j i x * x j) / 2 := fun i j => by ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [h3, h2, ← h1]
    ring
  · intro i j
    have hsymm := hessianMatrix_isSymm
      ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).of_le le_add_self)
    have hji : hessianMatrix f 0 j i = hessianMatrix f 0 i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm i) j
    simp only [H, Matrix.of_apply, hh0, hg_fderiv0, hji]
    ring

/-! ### Smooth Local Congruence of Symmetric Matrices -/

/-- The canonical diagonal signature matrix `diag(-1, …, -1, +1, …, +1)` with `p` minus signs. -/
def morseSignMatrix (n p : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n => if i.1 < p then (-1 : ℝ) else 1

lemma morseSignMatrix_isSymm (n p : ℕ) : (morseSignMatrix n p).IsSymm := by
  ext i j
  by_cases h : i = j
  · subst h; simp [morseSignMatrix]
  · simp [morseSignMatrix, h, Ne.symm h]

lemma morseSignMatrix_mul_self (n p : ℕ) :
    morseSignMatrix n p * morseSignMatrix n p = 1 := by
  ext i j
  simp only [morseSignMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> norm_num

lemma morseSignMatrix_det_ne_zero (n p : ℕ) : (morseSignMatrix n p).det ≠ 0 := by
  rw [morseSignMatrix, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  split_ifs <;> norm_num

/-- Every real symmetric invertible `n × n` matrix is congruent to `morseSignMatrix n p` for
some `p ≤ n`. -/
lemma exists_congruence_morseSignMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hAdet : A.det ≠ 0) :
    ∃ p ≤ n, ∃ C : Matrix (Fin n) (Fin n) ℝ, C.det ≠ 0 ∧ Cᵀ * A * C = morseSignMatrix n p := by
  classical
  have hAherm : A.IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
  let U : Matrix (Fin n) (Fin n) ℝ := hAherm.eigenvectorUnitary
  have hU_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hAherm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_diag : Uᵀ * A * U = Matrix.diagonal hAherm.eigenvalues := by
    have hspec := hAherm.spectral_theorem
    have hspec' : A = U * Matrix.diagonal hAherm.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
        using hspec
    calc Uᵀ * A * U
      _ = Uᵀ * (U * Matrix.diagonal hAherm.eigenvalues * Uᵀ) * U :=
            congrArg (fun M => Uᵀ * M * U) hspec'
      _ = (Uᵀ * U) * Matrix.diagonal hAherm.eigenvalues * (Uᵀ * U) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hAherm.eigenvalues := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  have hev_ne : ∀ i : Fin n, hAherm.eigenvalues i ≠ 0 := by
    have hUdet : U.det ≠ 0 := by
      intro h0
      have h1 : (Uᵀ * U).det = 0 := by rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero]
      rw [hU_mul, Matrix.det_one] at h1
      exact one_ne_zero h1
    have hdet : (Matrix.diagonal hAherm.eigenvalues).det ≠ 0 := by
      rw [← hU_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero hUdet hAdet) hUdet
    rw [Matrix.det_diagonal] at hdet
    intro i
    exact Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)
  let negSet : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => hAherm.eigenvalues i < 0)
  let p : ℕ := negSet.card
  have hp_le : p ≤ n := by
    simpa [p] using Finset.card_le_univ negSet
  have hcard_pos : Fintype.card {i : Fin n // i ∈ negSetᶜ} = n - p := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  let eNeg : Fin p ≃ {i : Fin n // i ∈ negSet} :=
    (Fintype.equivFinOfCardEq (by simp [p])).symm
  let ePos : Fin (n - p) ≃ {i : Fin n // i ∈ negSetᶜ} :=
    (Fintype.equivFinOfCardEq hcard_pos).symm
  let eSplit : Fin n ≃ Fin p ⊕ Fin (n - p) :=
    (finCongr (Nat.add_sub_of_le hp_le).symm).trans finSumFinEquiv.symm
  let eUnion : {i : Fin n // i ∈ negSet} ⊕ {i : Fin n // i ∈ negSetᶜ} ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i =>
        if hi : i ∈ negSet then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := by
        rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · simp [hi]
        · have hnot : i ∉ negSet := Finset.mem_compl.mp hi
          simp [hnot]
      right_inv := by
        intro i
        by_cases hi : i ∈ negSet <;> simp [hi] }
  let σ : Fin n ≃ Fin n := eSplit.trans ((Equiv.sumCongr eNeg ePos).trans eUnion)
  have hσ_neg : ∀ i : Fin n, hAherm.eigenvalues (σ i) < 0 ↔ i.1 < p := by
    intro i
    by_cases hi : i.1 < p
    · have hleft : eSplit i = Sum.inl ⟨i.1, hi⟩ := by
        apply finSumFinEquiv.injective
        simp [eSplit, finSumFinEquiv_apply_left]
        rfl
      have hmem : σ i ∈ negSet := by
        simp only [σ, Equiv.trans_apply, hleft, Equiv.sumCongr_apply, Sum.map_inl,
          eUnion, Equiv.coe_fn_mk, Sum.elim_inl]
        exact (eNeg ⟨i.1, hi⟩).2
      exact ⟨fun _ => hi, fun _ => (Finset.mem_filter.mp hmem).2⟩
    · have hge : p ≤ i.1 := le_of_not_gt hi
      have hlt : i.1 - p < n - p := Nat.sub_lt_sub_right hge i.2
      have hright : eSplit i = Sum.inr ⟨i.1 - p, hlt⟩ := by
        apply finSumFinEquiv.injective
        simp only [eSplit, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
        ext
        simp [Nat.add_sub_of_le hge]
      have hmem : σ i ∈ negSetᶜ := by
        simp only [σ, Equiv.trans_apply, hright, Equiv.sumCongr_apply, Sum.map_inr,
          eUnion, Equiv.coe_fn_mk, Sum.elim_inr]
        exact (ePos ⟨i.1 - p, hlt⟩).2
      have hnot : ¬ hAherm.eigenvalues (σ i) < 0 := by
        intro hlt_ev
        exact Finset.mem_compl.mp hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_ev⟩)
      exact ⟨fun h => False.elim (hnot h), fun h => False.elim (hi h)⟩
  let Pσ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => if a = σ b then 1 else 0
  let Ds : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i => (Real.sqrt |hAherm.eigenvalues (σ i)|)⁻¹
  let C : Matrix (Fin n) (Fin n) ℝ := U * Pσ * Ds
  have hPσ_diag : Pσᵀ * Matrix.diagonal hAherm.eigenvalues * Pσ =
      Matrix.diagonal (fun i => hAherm.eigenvalues (σ i)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Pσ, Matrix.of_apply]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (σ j)]
    · rw [Finset.sum_eq_single (σ i)]
      · by_cases hij : i = j
        · subst hij; simp
        · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
          simp [hij, hne]
      · intro k _ hk
        simp [hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro k _ hk; simp [hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hC_eq : Cᵀ * A * C = morseSignMatrix n p := by
    have hDs_symm : Dsᵀ = Ds := Matrix.diagonal_transpose _
    calc Cᵀ * A * C
      _ = Dsᵀ * (Pσᵀ * (Uᵀ * A * U) * Pσ) * Ds := by
            simp only [C, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Ds * Matrix.diagonal (fun i => hAherm.eigenvalues (σ i)) * Ds := by
            rw [hU_diag, hPσ_diag, hDs_symm]
      _ = morseSignMatrix n p := by
            ext i j
            simp only [Ds, morseSignMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
            by_cases hij : i = j
            · subst hij
              simp only [↓reduceIte]
              have hne : hAherm.eigenvalues (σ i) ≠ 0 := hev_ne (σ i)
              have habs_pos : 0 < |hAherm.eigenvalues (σ i)| := abs_pos.mpr hne
              have hsq : (Real.sqrt |hAherm.eigenvalues (σ i)|)⁻¹ *
                  (Real.sqrt |hAherm.eigenvalues (σ i)|)⁻¹ = |hAherm.eigenvalues (σ i)|⁻¹ := by
                rw [← mul_inv, Real.mul_self_sqrt habs_pos.le]
              have hmul : (Real.sqrt |hAherm.eigenvalues (σ i)|)⁻¹ * hAherm.eigenvalues (σ i) *
                  (Real.sqrt |hAherm.eigenvalues (σ i)|)⁻¹ =
                  hAherm.eigenvalues (σ i) * |hAherm.eigenvalues (σ i)|⁻¹ := by
                calc _ = hAherm.eigenvalues (σ i) * ((Real.sqrt |hAherm.eigenvalues (σ i)|)⁻¹ *
                      (Real.sqrt |hAherm.eigenvalues (σ i)|)⁻¹) := by ring
                  _ = _ := by rw [hsq]
              rw [hmul]
              by_cases hlt : i.1 < p
              · have hneg : hAherm.eigenvalues (σ i) < 0 := (hσ_neg i).mpr hlt
                simp only [ite_eq_left hlt]
                rw [abs_of_neg hneg, inv_neg, mul_neg, mul_inv_cancel₀ hne]
              · have hpos : 0 < hAherm.eigenvalues (σ i) :=
                  lt_of_le_of_ne (not_lt.mp (fun h => hlt ((hσ_neg i).mp h))) hne.symm
                simp only [ite_eq_right hlt]
                rw [abs_of_pos hpos, mul_inv_cancel₀ hne]
            · simp [hij]
  have hC_det : C.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hC_eq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hdet
    exact morseSignMatrix_det_ne_zero n p hdet.symm
  exact ⟨p, hp_le, C, hC_det, hC_eq⟩

section MatrixOperatorNorm

open scoped Matrix.Norms.Operator

/-- Equivalence between `ContDiffOn` of a matrix-valued map (under operator norm) and
entrywise `ContDiffOn`. -/
lemma contDiffOn_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {m : WithTop ℕ∞} {s : Set E} {M : E → Matrix (Fin n) (Fin n) ℝ} :
    ContDiffOn ℝ m M s ↔ ∀ i j : Fin n, ContDiffOn ℝ m (fun x => M x i j) s := by
  let e : Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Fin n → Fin n → ℝ) :=
    (LinearEquiv.refl ℝ (Fin n → Fin n → ℝ)).toContinuousLinearEquiv
  constructor
  · intro hM i j
    have h1 : ContDiffOn ℝ m (fun x => e (M x)) s := e.contDiff.comp_contDiffOn hM
    exact ((contDiffOn_pi.mp ((contDiffOn_pi.mp h1) i)) j)
  · intro hij
    have h1 : ContDiffOn ℝ m (fun x => e (M x)) s :=
      contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => hij i j
    have h2 : ContDiffOn ℝ m (fun x => e.symm (e (M x))) s := e.symm.contDiff.comp_contDiffOn h1
    simpa using h2

/-- Determinant is `C^∞` on `Matrix (Fin n) (Fin n) ℝ`. -/
lemma contDiff_matrix_det (n : ℕ) :
    ContDiff ℝ ∞ (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  have hentry : ∀ i j : Fin n, ContDiff ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) := by
    intro i j
    rw [← contDiffOn_univ]
    exact contDiffOn_matrix_iff.mp contDiffOn_id i j
  have hdet_eq : (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) =
      fun A => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A (σ i) i := by
    ext A
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine ContDiff.sum fun σ _ => ContDiff.mul contDiff_const ?_
  classical
  have hprod : ∀ s : Finset (Fin n),
      ContDiff ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℝ => ∏ i ∈ s, A (σ i) i) := by
    intro s
    refine Finset.induction_on s (by simpa using contDiff_const) fun a s' ha ih => ?_
    simpa [Finset.prod_insert ha] using (hentry (σ a) a).mul ih
  exact hprod Finset.univ

/-- Adjugate is `C^∞` on `Matrix (Fin n) (Fin n) ℝ`. -/
lemma contDiff_matrix_adjugate (n : ℕ) :
    ContDiff ℝ ∞ (Matrix.adjugate : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  rw [← contDiffOn_univ, contDiffOn_matrix_iff]
  intro i j
  rw [contDiffOn_univ]
  have hrow : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      A.adjugate i j = (A.updateRow j (Pi.single i (1 : ℝ))).det := by
    intro A
    exact Matrix.adjugate_apply A i j
  simp_rw [hrow]
  refine (contDiff_matrix_det n).comp ?_
  rw [← contDiffOn_univ, contDiffOn_matrix_iff]
  intro a b
  rw [contDiffOn_univ]
  by_cases ha : a = j
  · subst ha
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne ha]
    rw [← contDiffOn_univ]
    exact contDiffOn_matrix_iff.mp contDiffOn_id a b

/-- Matrix inversion `A ↦ A⁻¹` is `C^∞` at any matrix with `det A ≠ 0`. -/
lemma contDiffAt_matrix_inv {n : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} (hdet : A₀.det ≠ 0) :
    ContDiffAt ℝ ∞ (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) A₀ := by
  have heq : (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
      fun A => (A.det)⁻¹ • A.adjugate := by
    ext A i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact ((contDiff_matrix_det n).contDiffAt.inv hdet).smul (contDiff_matrix_adjugate n).contDiffAt

/-- The real vector subspace of symmetric `n × n` matrices. -/
def symMatrixSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | A.IsSymm}
  add_mem' ha hb := ha.add hb
  zero_mem' := Matrix.isSymm_zero
  smul_mem' c _ ha := ha.smul c

/-- Continuous linear symmetrization projection `A ↦ (1/2) • (A + Aᵀ)`. -/
noncomputable def symPartCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] symMatrixSubmodule n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ⟨(1 / 2 : ℝ) • (A + Aᵀ), by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        ring⟩
      map_add' := fun A B => by
        apply Subtype.ext
        ext i j
        simp only [Submodule.coe_add, Matrix.transpose_add, Matrix.smul_apply, Matrix.add_apply,
          smul_eq_mul]
        ring
      map_smul' := fun c A => by
        apply Subtype.ext
        ext i j
        simp only [SetLike.val_smul, RingHom.id_apply, Matrix.transpose_smul, Matrix.smul_apply,
          Matrix.add_apply, smul_eq_mul]
        ring }

lemma symPartCLM_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (symPartCLM n A).1 = A := by
  ext i j
  have hij : A j i = A i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  simp only [symPartCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, hij]
  ring

/-- Local smooth square root of a symmetric matrix near `J = morseSignMatrix n p`:
The quadratic map `S ↦ S * J * S` on symmetric matrices has derivative `2 • id` at `J`,
hence admits a `C^∞` local inverse near `J`. -/
lemma exists_local_sym_sqrt (n p : ℕ) :
    let J := morseSignMatrix n p
    ∃ (Φ : symMatrixSubmodule n → symMatrixSubmodule n),
      ContDiffAt ℝ ∞ Φ ⟨J, morseSignMatrix_isSymm n p⟩ ∧
      Φ ⟨J, morseSignMatrix_isSymm n p⟩ = ⟨J, morseSignMatrix_isSymm n p⟩ ∧
      ∀ᶠ A in 𝓝 (⟨J, morseSignMatrix_isSymm n p⟩ : symMatrixSubmodule n),
        (Φ A).1 * J * (Φ A).1 = A.1 := by
  let J := morseSignMatrix n p
  have hJ_symm : J.IsSymm := morseSignMatrix_isSymm n p
  have hJJ : J * J = 1 := morseSignMatrix_mul_self n p
  let Jsub : symMatrixSubmodule n := ⟨J, hJ_symm⟩
  let Ψ : symMatrixSubmodule n → symMatrixSubmodule n :=
    fun S => symPartCLM n (S.1 * J * S.1)
  have hΨ_val : ∀ S : symMatrixSubmodule n, (Ψ S).1 = S.1 * J * S.1 := by
    intro S
    refine symPartCLM_of_isSymm ?_
    show (S.1 * J * S.1)ᵀ = S.1 * J * S.1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, S.2.eq, hJ_symm.eq, Matrix.mul_assoc]
  have hΨ_smooth : ContDiff ℝ ∞ Ψ := by
    have hval : ContDiff ℝ ∞ (fun S : symMatrixSubmodule n => S.1) :=
      (symMatrixSubmodule n).subtypeL.contDiff
    exact (symPartCLM n).contDiff.comp ((hval.mul contDiff_const).mul hval)
  let twoCLM : symMatrixSubmodule n ≃L[ℝ] symMatrixSubmodule n :=
    { toLinearEquiv :=
        { toFun := fun X => (2 : ℝ) • X
          invFun := fun X => (2⁻¹ : ℝ) • X
          map_add' := fun X Y => smul_add 2 X Y
          map_smul' := fun c X => smul_comm 2 c X
          left_inv := fun X => by simp [smul_smul]
          right_inv := fun X => by simp [smul_smul] }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hΨ_fderiv : HasFDerivAt Ψ (twoCLM : symMatrixSubmodule n →L[ℝ] symMatrixSubmodule n) Jsub := by
    refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
    have hrem : ∀ X : symMatrixSubmodule n,
        Ψ (Jsub + X) - Ψ Jsub - (twoCLM : symMatrixSubmodule n →L[ℝ] symMatrixSubmodule n) X =
          symPartCLM n (X.1 * J * X.1) := by
      intro X
      apply Subtype.ext
      have h1 : (Ψ (Jsub + X)).1 = (J + X.1) * J * (J + X.1) := hΨ_val (Jsub + X)
      have h2 : (Ψ Jsub).1 = J := by
        rw [hΨ_val]; change J * J * J = J; rw [hJJ, Matrix.one_mul]
      have h3 : (symPartCLM n (X.1 * J * X.1)).1 = X.1 * J * X.1 := by
        refine symPartCLM_of_isSymm ?_
        show (X.1 * J * X.1)ᵀ = X.1 * J * X.1
        rw [Matrix.transpose_mul, Matrix.transpose_mul, X.2.eq, hJ_symm.eq, Matrix.mul_assoc]
      have h4 : ((twoCLM : symMatrixSubmodule n →L[ℝ] symMatrixSubmodule n) X).1 =
          X.1 + X.1 := by
        change ((2 : ℝ) • X).1 = X.1 + X.1
        rw [SetLike.val_smul, two_smul]
      simp only [Submodule.coe_sub, h1, h2, h3, h4]
      rw [add_mul, mul_add, add_mul, add_mul, hJJ, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_assoc, hJJ, Matrix.mul_one]
      abel
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hpos : 0 < c / (‖J‖ + 1) := div_pos hc (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : symMatrixSubmodule n) hpos] with X hX
    rw [Metric.mem_ball, dist_zero_right] at hX
    have hnorm : ‖symPartCLM n (X.1 * J * X.1)‖ ≤ ‖X‖ * ‖J‖ * ‖X‖ := by
      have h3 : (symPartCLM n (X.1 * J * X.1)).1 = X.1 * J * X.1 := by
        refine symPartCLM_of_isSymm ?_
        show (X.1 * J * X.1)ᵀ = X.1 * J * X.1
        rw [Matrix.transpose_mul, Matrix.transpose_mul, X.2.eq, hJ_symm.eq, Matrix.mul_assoc]
      change ‖(symPartCLM n (X.1 * J * X.1)).1‖ ≤ ‖X.1‖ * ‖J‖ * ‖X.1‖
      rw [h3]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    refine (congrArg norm (hrem X)).trans_le ?_
    calc ‖symPartCLM n (X.1 * J * X.1)‖
      _ ≤ ‖X‖ * ‖J‖ * ‖X‖ := hnorm
      _ ≤ (c / (‖J‖ + 1)) * ‖J‖ * ‖X‖ := by gcongr
      _ ≤ c * ‖X‖ := by
            gcongr
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg J]
  have hΨ_J : Ψ Jsub = Jsub := by
    apply Subtype.ext
    rw [hΨ_val]
    change J * J * J = J
    rw [hJJ, Matrix.one_mul]
  let Φ := hΨ_smooth.contDiffAt.localInverse hΨ_fderiv (by simp)
  have hΦ_cd : ContDiffAt ℝ ∞ Φ Jsub := by
    have h := hΨ_smooth.contDiffAt.to_localInverse hΨ_fderiv (by simp)
    simpa [Φ, hΨ_J] using h
  have hΦ_J : Φ Jsub = Jsub := by
    have h := hΨ_smooth.contDiffAt.localInverse_apply_image hΨ_fderiv (by simp)
    simpa [Φ, hΨ_J] using h
  have hΦ_right : ∀ᶠ A in 𝓝 Jsub, (Φ A).1 * J * (Φ A).1 = A.1 := by
    let ph := hΨ_smooth.contDiffAt.toOpenPartialHomeomorph Ψ hΨ_fderiv (by simp)
    have hmem : Jsub ∈ ph.target := by
      rw [← hΨ_J]
      exact hΨ_smooth.contDiffAt.image_mem_toOpenPartialHomeomorph_target hΨ_fderiv (by simp)
    filter_upwards [ph.open_target.mem_nhds hmem] with A hA
    have hinv : Ψ (Φ A) = A := ph.right_inv hA
    have hval := congrArg Subtype.val hinv
    rw [hΨ_val] at hval
    exact hval
  exact ⟨Φ, hΦ_cd, hΦ_J, hΦ_right⟩

/-- **Smooth Local Congruence of Symmetric Matrices** (Milnor, *Morse Theory*, Lemma 2.2):
If `H : ℝⁿ → Matrix (Fin n) (Fin n) ℝ` is `C¹` on an open neighborhood `U₀` of `0`, symmetric on
`U₀`, and `H 0` is invertible, then there exist `p ≤ n`, an open neighborhood `U ⊆ U₀` of `0`,
and a `C¹` matrix-valued map `P : ℝⁿ → Matrix (Fin n) (Fin n) ℝ` such that `P x` is invertible
and `(P x)ᵀ * H x * P x = morseSignMatrix n p` for all `x ∈ U`. -/
theorem exists_smooth_congruence_diag
    {n : ℕ} {U₀ : Set (Euc n)} (hU₀ : IsOpen U₀) (h0U₀ : (0 : Euc n) ∈ U₀)
    {H : Euc n → Matrix (Fin n) (Fin n) ℝ}
    (hH_c1 : ∀ i j, ContDiffOn ℝ 1 (fun x => H x i j) U₀)
    (hH_symm : ∀ x ∈ U₀, (H x).IsSymm)
    (hH0_det : (H 0).det ≠ 0) :
    ∃ p ≤ n, ∃ U : Set (Euc n), IsOpen U ∧ (0 : Euc n) ∈ U ∧ U ⊆ U₀ ∧
      ∃ P : Euc n → Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, ContDiffOn ℝ 1 (fun x => P x i j) U) ∧
        (∀ x ∈ U, (P x).det ≠ 0) ∧
        (∀ x ∈ U, (P x)ᵀ * H x * P x = morseSignMatrix n p) := by
  obtain ⟨p, hp_le, C₀, hC₀_det, hC₀_eq⟩ := exists_congruence_morseSignMatrix (hH_symm 0 h0U₀) hH0_det
  let J := morseSignMatrix n p
  obtain ⟨Φ, hΦ_cd, hΦ_J, hΦ_right⟩ := exists_local_sym_sqrt n p
  have hH_cd : ContDiffOn ℝ 1 H U₀ := contDiffOn_matrix_iff.mpr hH_c1
  let A_sym : Euc n → symMatrixSubmodule n := fun x => symPartCLM n (C₀ᵀ * H x * C₀)
  have hA_cd : ContDiffOn ℝ 1 A_sym U₀ :=
    (symPartCLM n).contDiff.comp_contDiffOn ((contDiffOn_const.mul hH_cd).mul contDiffOn_const)
  have hA_val : ∀ x ∈ U₀, (A_sym x).1 = C₀ᵀ * H x * C₀ := by
    intro x hx
    refine symPartCLM_of_isSymm ?_
    show (C₀ᵀ * H x * C₀)ᵀ = C₀ᵀ * H x * C₀
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hH_symm x hx).eq, Matrix.mul_assoc]
  have hA0 : A_sym 0 = ⟨morseSignMatrix n p, morseSignMatrix_isSymm n p⟩ := by
    apply Subtype.ext
    rw [hA_val 0 h0U₀]
    exact hC₀_eq
  let S : Euc n → Matrix (Fin n) (Fin n) ℝ := fun x => (Φ (A_sym x)).1
  have hS_cd0 : ContDiffAt ℝ 1 S 0 := by
    have hΦ1 : ContDiffAt ℝ 1 Φ (A_sym 0) := by
      rw [hA0]
      exact hΦ_cd.of_le (by simp)
    exact (symMatrixSubmodule n).subtypeL.contDiff.contDiffAt.comp 0
      (hΦ1.comp 0 (hA_cd.contDiffAt (hU₀.mem_nhds h0U₀)))
  have hS0 : S 0 = J := by
    change (Φ (A_sym 0)).1 = morseSignMatrix n p
    rw [hA0, hΦ_J]
  have hS0_det : (S 0).det ≠ 0 := by
    rw [hS0]
    exact morseSignMatrix_det_ne_zero n p
  let P : Euc n → Matrix (Fin n) (Fin n) ℝ := fun x => C₀ * (S x)⁻¹
  have hP_cd0 : ContDiffAt ℝ 1 P 0 :=
    contDiffAt_const.mul (((contDiffAt_matrix_inv hS0_det).of_le (by simp)).comp 0 hS_cd0)
  have hP_ev : ∀ᶠ x in 𝓝 (0 : Euc n),
      x ∈ U₀ ∧ ContDiffAt ℝ 1 P x ∧ (S x).det ≠ 0 ∧ (S x) * J * (S x) = C₀ᵀ * H x * C₀ := by
    have h1 : U₀ ∈ 𝓝 (0 : Euc n) := hU₀.mem_nhds h0U₀
    have h2 : ∀ᶠ x in 𝓝 (0 : Euc n), ContDiffAt ℝ 1 P x := hP_cd0.eventually (by simp)
    have h3 : ∀ᶠ x in 𝓝 (0 : Euc n), (S x).det ≠ 0 := by
      have hdet_cont : ContinuousAt (fun x => (S x).det) 0 :=
        ((contDiff_matrix_det n).continuous.continuousAt).comp hS_cd0.continuousAt
      exact hdet_cont.eventually (isOpen_ne.mem_nhds hS0_det)
    have h4 : ∀ᶠ x in 𝓝 (0 : Euc n), (S x) * J * (S x) = (A_sym x).1 := by
      have hΦ_right' : ∀ᶠ A in 𝓝 (A_sym 0), (Φ A).1 * morseSignMatrix n p * (Φ A).1 = A.1 := by
        rw [hA0]
        exact hΦ_right
      exact (hA_cd.contDiffAt h1).continuousAt.tendsto.eventually hΦ_right'
    filter_upwards [h1, h2, h3, h4] with x hxU₀ hxP hxdet hxsq
    exact ⟨hxU₀, hxP, hxdet, by rw [hxsq, hA_val x hxU₀]⟩
  obtain ⟨U, hU_sub, hU_open, h0U⟩ := _root_.eventually_nhds_iff.mp hP_ev
  refine ⟨p, hp_le, U, hU_open, h0U, fun x hx => (hU_sub x hx).1, P, ?_, ?_, ?_⟩
  · rw [← contDiffOn_matrix_iff]
    exact fun x hx => (hU_sub x hx).2.1.contDiffWithinAt
  · intro x hx
    have hSdet : (S x).det ≠ 0 := (hU_sub x hx).2.2.1
    have hSinv_det : (S x)⁻¹.det ≠ 0 := by
      intro h0
      have h1 : ((S x) * (S x)⁻¹).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
      rw [Matrix.mul_nonsing_inv (S x) (isUnit_iff_ne_zero.mpr hSdet), Matrix.det_one] at h1
      exact one_ne_zero h1
    rw [Matrix.det_mul]
    exact mul_ne_zero hC₀_det hSinv_det
  · intro x hx
    have hSdet : (S x).det ≠ 0 := (hU_sub x hx).2.2.1
    have hSunit : IsUnit (S x).det := isUnit_iff_ne_zero.mpr hSdet
    have hS_symm : (S x).IsSymm := (Φ (A_sym x)).2
    have hSinv_symm : (S x)⁻¹ᵀ = (S x)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hS_symm.eq]
    have hsq : S x * J * S x = C₀ᵀ * H x * C₀ := (hU_sub x hx).2.2.2
    calc (P x)ᵀ * H x * P x
      _ = (S x)⁻¹ᵀ * (C₀ᵀ * H x * C₀) * (S x)⁻¹ := by
            simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (S x)⁻¹ * (S x * J * S x) * (S x)⁻¹ := by rw [hSinv_symm, hsq]
      _ = ((S x)⁻¹ * S x) * J * (S x * (S x)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = J := by
            rw [Matrix.nonsing_inv_mul _ hSunit, Matrix.mul_nonsing_inv _ hSunit,
              Matrix.one_mul, Matrix.mul_one]

/-- **The Morse Lemma** in `ℝⁿ` (Milnor, *Morse Theory*, Lemma 2.2):
Let `f : ℝⁿ → ℝ` be `C³` on an open neighborhood `U₀` of a non-degenerate critical point `x₀`
(`Df(x₀) = 0`, `det(Hess f(x₀)) ≠ 0`). Then there exist a Morse index `p ≤ n`, open neighborhoods
`U ∋ 0` and `V ∋ x₀` (`V ⊆ U₀`), and a `C¹` diffeomorphism `φ : U ≃ₜ V` (with `C¹` inverse `ψ`,
`HasStrictFDerivAt` and bijective derivative everywhere on `U`, and `φ 0 = x₀`) such that
for all `y ∈ U`:
`f (φ y) = f x₀ - ∑_{i < p} (y i)² + ∑_{p ≤ i} (y i)²`. -/
theorem morse_lemma
    {n : ℕ} {f : Euc n → ℝ} {x₀ : Euc n} {U₀ : Set (Euc n)}
    (hU₀ : IsOpen U₀) (hx₀U₀ : x₀ ∈ U₀)
    (hf : ContDiffOn ℝ 3 f U₀)
    (hcrit : fderiv ℝ f x₀ = 0)
    (hnondeg : (hessianMatrix f x₀).det ≠ 0) :
    ∃ p ≤ n, ∃ (U V : Set (Euc n)) (φ ψ : Euc n → Euc n) (e : U ≃ₜ V),
      IsOpen U ∧ (0 : Euc n) ∈ U ∧ IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U₀ ∧
      (∀ u : U, (e u).1 = φ u.1) ∧
      (∀ v : V, (e.symm v).1 = ψ v.1) ∧
      φ 0 = x₀ ∧
      ContDiffOn ℝ 1 φ U ∧ ContDiffOn ℝ 1 ψ V ∧
      (∀ y ∈ U, HasStrictFDerivAt φ (fderiv ℝ φ y) y ∧ Function.Bijective (fderiv ℝ φ y)) ∧
      (∀ y ∈ U, f (φ y) = f x₀
        - (∑ i : Fin n, if i.1 < p then (y i) ^ 2 else 0)
        + (∑ i : Fin n, if p ≤ i.1 then (y i) ^ 2 else 0)) := by
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU₀ x₀ hx₀U₀
  let f₀ : Euc n → ℝ := fun z => f (x₀ + z) - f x₀
  have hshift_maps : Set.MapsTo (fun z : Euc n => x₀ + z) (Metric.ball 0 r) U₀ := by
    intro z hz
    apply hball_sub
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hf₀_c3 : ContDiffOn ℝ 3 f₀ (Metric.ball (0 : Euc n) r) :=
    (hf.comp (contDiffOn_const.add contDiffOn_id) hshift_maps).sub contDiffOn_const
  have hf₀_0 : f₀ 0 = 0 := by simp [f₀]
  have hf₀_fd : ∀ z ∈ Metric.ball (0 : Euc n) r, fderiv ℝ f₀ z = fderiv ℝ f (x₀ + z) := by
    intro z hz
    have hdiff : HasFDerivAt f (fderiv ℝ f (x₀ + z)) (x₀ + z) :=
      ((hf.contDiffAt (hU₀.mem_nhds (hshift_maps hz))).differentiableAt (by simp)).hasFDerivAt
    have htrans : HasFDerivAt (fun w : Euc n => x₀ + w) (ContinuousLinearMap.id ℝ (Euc n)) z :=
      (hasFDerivAt_id z).const_add x₀
    have hcomp : HasFDerivAt f₀ ((fderiv ℝ f (x₀ + z)).comp (ContinuousLinearMap.id ℝ (Euc n))) z :=
      (hdiff.comp z htrans).sub_const (f x₀)
    simpa using hcomp.fderiv
  have hf₀_crit : fderiv ℝ f₀ 0 = 0 := by
    rw [hf₀_fd 0 (Metric.mem_ball_self hr_pos), add_zero, hcrit]
  have hf₀_hess : hessianMatrix f₀ 0 = hessianMatrix f x₀ := by
    ext i j
    simp only [hessianMatrix, Matrix.of_apply]
    have hev : (fun z => fderiv ℝ f₀ z (EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 (0 : Euc n)]
        (fun z => fderiv ℝ f (x₀ + z) (EuclideanSpace.single i (1 : ℝ))) := by
      filter_upwards [Metric.ball_mem_nhds 0 hr_pos] with z hz
      rw [hf₀_fd z hz]
    rw [hev.fderiv_eq]
    have h1 : ContDiffAt ℝ 1 (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x₀ := by
      have hfd : ContDiffOn ℝ 2 (fderiv ℝ f) U₀ :=
        hf.fderiv_of_isOpen hU₀ (m := 2) (by norm_num)
      exact ((hfd.contDiffAt (hU₀.mem_nhds hx₀U₀)).of_le (by norm_num)).clm_apply contDiffAt_const
    have hdiff : HasFDerivAt (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)))
        (fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x₀) (x₀ + 0) := by
      rw [add_zero]
      exact (h1.differentiableAt one_ne_zero).hasFDerivAt
    have htrans : HasFDerivAt (fun z : Euc n => x₀ + z) (ContinuousLinearMap.id ℝ (Euc n)) 0 :=
      (hasFDerivAt_id (0 : Euc n)).const_add x₀
    have hc : HasFDerivAt (fun z : Euc n => fderiv ℝ f (x₀ + z) (EuclideanSpace.single i (1 : ℝ)))
        ((fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x₀).comp
          (ContinuousLinearMap.id ℝ (Euc n))) 0 :=
      hdiff.comp (0 : Euc n) htrans
    simpa using congrArg (fun L : Euc n →L[ℝ] ℝ => L (EuclideanSpace.single j (1 : ℝ))) hc.fderiv
  have hf₀_c3' : ContDiffOn ℝ (((1 : ℕ) : WithTop ℕ∞) + 2) f₀ (Metric.ball (0 : Euc n) r) := by
    have h3 : (((1 : ℕ) : WithTop ℕ∞) + 2) = 3 := by norm_num
    rwa [h3]
  obtain ⟨H, hH_c1, hH_symm, hH_rep, hH0⟩ :=
    hadamard_quadratic_critical (k := 1) hr_pos hf₀_c3' hf₀_0 hf₀_crit
  have hH0_det : (H 0).det ≠ 0 := by
    have hH0_eq : H 0 = (1 / 2 : ℝ) • hessianMatrix f x₀ := by
      ext i j
      rw [hH0 i j, hf₀_hess]
      simp
    rw [hH0_eq, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hnondeg
  obtain ⟨p, hp_le, U₁, hU₁_open, h0U₁, hU₁_ball, P, hP_c1, hP_det, hP_eq⟩ :=
    exists_smooth_congruence_diag Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
      (by simpa using hH_c1) hH_symm hH0_det
  let J := morseSignMatrix n p
  let Q : Euc n → Matrix (Fin n) (Fin n) ℝ := fun z => (P z)⁻¹
  have hQ_c1 : ContDiffOn ℝ 1 Q U₁ := by
    intro z hz
    have hPz : ContDiffAt ℝ 1 P z :=
      (contDiffOn_matrix_iff.mpr hP_c1).contDiffAt (hU₁_open.mem_nhds hz)
    exact (((contDiffAt_matrix_inv (hP_det z hz)).of_le (by simp)).comp z hPz).contDiffWithinAt
  have hQ_eq : ∀ z ∈ U₁, (Q z)ᵀ * J * Q z = H z := by
    intro z hz
    have hPunit : IsUnit (P z).det := isUnit_iff_ne_zero.mpr (hP_det z hz)
    have hPt : (Q z)ᵀ * (P z)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hPunit, Matrix.transpose_one]
    have hJeq : J = (P z)ᵀ * H z * P z := (hP_eq z hz).symm
    calc (Q z)ᵀ * J * Q z
      _ = (Q z)ᵀ * ((P z)ᵀ * H z * P z) * Q z := by rw [hJeq]
      _ = ((Q z)ᵀ * (P z)ᵀ) * H z * (P z * Q z) := by simp only [Matrix.mul_assoc]
      _ = H z := by rw [hPt, Matrix.mul_nonsing_inv _ hPunit, Matrix.one_mul, Matrix.mul_one]
  -- Define the local coordinate map `y z = Q(z) *ᵥ z`.
  let toEuc : (Fin n → ℝ) ≃L[ℝ] Euc n :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
  let y : Euc n → Euc n := fun z => toEuc (Q z *ᵥ z.ofLp)
  have hy_0 : y 0 = 0 := by
    ext i
    simp [y, toEuc]
  have hy_c1 : ContDiffOn ℝ 1 y U₁ := by
    have hcoord : ∀ i : Fin n, ContDiffOn ℝ 1 (fun z : Euc n => (Q z *ᵥ z.ofLp) i) U₁ := by
      intro i
      have heq : (fun z : Euc n => (Q z *ᵥ z.ofLp) i) =
          fun z : Euc n => ∑ j : Fin n, Q z i j * z j := by
        ext z; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      refine ContDiffOn.sum fun j _ => ?_
      have hQij : ContDiffOn ℝ 1 (fun z => Q z i j) U₁ := (contDiffOn_matrix_iff.mp hQ_c1) i j
      have hzj : ContDiffOn ℝ 1 (fun z : Euc n => z j) U₁ :=
        (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ).contDiff.contDiffOn
      exact hQij.mul hzj
    exact toEuc.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hcoord)
  -- Derivative of `y` at `0` is `v ↦ Q(0) *ᵥ v`, which is invertible.
  let L₀ : Euc n ≃L[ℝ] Euc n :=
    (LinearEquiv.ofLinearMap
      { toFun := fun v => toEuc (Q 0 *ᵥ v.ofLp)
        map_add' := fun u v => by ext i; simp [toEuc, Matrix.mulVec_add]
        map_smul' := fun c v => by ext i; simp [toEuc, Matrix.mulVec_smul] }
      { toFun := fun v => toEuc (P 0 *ᵥ v.ofLp)
        map_add' := fun u v => by ext i; simp [toEuc, Matrix.mulVec_add]
        map_smul' := fun c v => by ext i; simp [toEuc, Matrix.mulVec_smul] }
      (by
        ext v i
        change (Q 0 *ᵥ (P 0 *ᵥ v.ofLp)) i = v.ofLp i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hP_det 0 h0U₁)),
          Matrix.one_mulVec])
      (by
        ext v i
        change (P 0 *ᵥ (Q 0 *ᵥ v.ofLp)) i = v.ofLp i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hP_det 0 h0U₁)),
          Matrix.one_mulVec])).toContinuousLinearEquiv
  have hy_fderiv0 : HasFDerivAt y (L₀ : Euc n →L[ℝ] Euc n) 0 := by
    have hcoord_fd : HasFDerivAt (fun z : Euc n => Q z *ᵥ z.ofLp)
        (ContinuousLinearMap.pi fun i =>
          ∑ j : Fin n, (Q 0 i j) • (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ)) 0 := by
      rw [hasFDerivAt_pi]
      intro i
      have heq : (fun z : Euc n => (Q z *ᵥ z.ofLp) i) =
          fun z : Euc n => ∑ j : Fin n, Q z i j * z j := by
        ext z; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hQij_diff : HasFDerivAt (fun z => Q z i j)
          (fderiv ℝ (fun z => Q z i j) 0) 0 :=
        (((contDiffOn_matrix_iff.mp hQ_c1 i j).contDiffAt
          (hU₁_open.mem_nhds h0U₁)).differentiableAt one_ne_zero).hasFDerivAt
      have hmul : HasFDerivAt (fun z : Euc n => Q z i j * z j)
          (Q 0 i j • (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ) +
            ((EuclideanSpace.proj j : Euc n →L[ℝ] ℝ) 0) • fderiv ℝ (fun z => Q z i j) 0) 0 :=
        hQij_diff.mul (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ).hasFDerivAt
      simpa using hmul
    have hcomp : HasFDerivAt y
        ((toEuc : (Fin n → ℝ) →L[ℝ] Euc n).comp
          (ContinuousLinearMap.pi fun i =>
            ∑ j : Fin n, (Q 0 i j) • (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ))) 0 :=
      toEuc.hasFDerivAt.comp (0 : Euc n) hcoord_fd
    convert hcomp using 1
    apply ContinuousLinearMap.ext
    intro v
    ext i
    simp [L₀, toEuc, Matrix.mulVec, dotProduct]
  have hy_cd0 : ContDiffAt ℝ 1 y 0 := hy_c1.contDiffAt (hU₁_open.mem_nhds h0U₁)
  let ph := hy_cd0.toOpenPartialHomeomorph y hy_fderiv0 one_ne_zero
  have hph_coe : (ph : Euc n → Euc n) = y := rfl
  -- Shrink to an open neighborhood where `fderiv ℝ y` is bijective and `ph` is valid.
  let U_reg : Set (Euc n) := {z ∈ U₁ | Function.Bijective (fderiv ℝ y z)}
  have hU_reg_open : IsOpen U_reg :=
    isOpen_bijective_clm_on hU₁_open (hy_c1.fderiv_of_isOpen hU₁_open (m := 0) (by simp)).continuousOn
  let V₀ : Set (Euc n) := ph.source ∩ U_reg
  have hV₀_open : IsOpen V₀ := ph.open_source.inter hU_reg_open
  have h0V₀ : (0 : Euc n) ∈ V₀ :=
    ⟨hy_cd0.mem_toOpenPartialHomeomorph_source hy_fderiv0 one_ne_zero,
      h0U₁, by rw [hy_fderiv0.fderiv]; exact L₀.bijective⟩
  let U : Set (Euc n) := ph '' V₀
  have hU_open : IsOpen U := ph.isOpen_image_of_subset_source hV₀_open inter_subset_left
  have h0U : (0 : Euc n) ∈ U := ⟨0, h0V₀, hy_0⟩
  let V : Set (Euc n) := (fun z : Euc n => x₀ + z) '' V₀
  have hV_open : IsOpen V := by
    have hpre : V = (fun x : Euc n => x - x₀) ⁻¹' V₀ := by
      ext x
      simp only [V, mem_image, mem_preimage]
      exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hx => ⟨x - x₀, hx, by abel⟩⟩
    rw [hpre]
    exact hV₀_open.preimage (continuous_id.sub continuous_const)
  have hx₀V : x₀ ∈ V := ⟨0, h0V₀, add_zero x₀⟩
  have hVU₀ : V ⊆ U₀ := by
    rintro _ ⟨z, hzV₀, rfl⟩
    exact hshift_maps (hU₁_ball hzV₀.2.1)
  let φ : Euc n → Euc n := fun u => x₀ + ph.symm u
  let ψ : Euc n → Euc n := fun x => y (x - x₀)
  have hph_left : ∀ z ∈ V₀, ph.symm (y z) = z := fun z hz => by
    simpa [hph_coe] using ph.left_inv hz.1
  have hφ_maps : ∀ u ∈ U, ph.symm u ∈ V₀ := by
    rintro u ⟨z, hzV₀, rfl⟩
    rw [ph.left_inv hzV₀.1]
    exact hzV₀
  have hφ_maps_V : ∀ u ∈ U, φ u ∈ V := fun u hu => ⟨ph.symm u, hφ_maps u hu, rfl⟩
  have hψ_maps_U : ∀ x ∈ V, ψ x ∈ U := by
    rintro _ ⟨z, hzV₀, rfl⟩
    exact ⟨z, hzV₀, by simp [ψ, hph_coe]⟩
  have hleft : Set.LeftInvOn ψ φ U := by
    rintro u ⟨z, hzV₀, rfl⟩
    simp only [φ, ψ, hph_coe, add_sub_cancel_left]
    rw [hph_left z hzV₀]
  have hright : Set.RightInvOn ψ φ V := by
    rintro _ ⟨z, hzV₀, rfl⟩
    simp only [φ, ψ, add_sub_cancel_left]
    rw [hph_left z hzV₀]
  have hph_symm_c1 : ContDiffOn ℝ 1 ph.symm U := by
    intro u hu
    have hzu : ph.symm u ∈ V₀ := hφ_maps u hu
    have hy_cdz : ContDiffAt ℝ 1 y (ph.symm u) :=
      hy_c1.contDiffAt (hU₁_open.mem_nhds hzu.2.1)
    let Lz : Euc n ≃L[ℝ] Euc n :=
      (LinearEquiv.ofBijective (fderiv ℝ y (ph.symm u)).toLinearMap hzu.2.2).toContinuousLinearEquiv
    have hLz_fd : HasFDerivAt y (Lz : Euc n →L[ℝ] Euc n) (ph.symm u) := by
      have hLeq : (Lz : Euc n →L[ℝ] Euc n) = fderiv ℝ y (ph.symm u) :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]
      exact (hy_cdz.differentiableAt one_ne_zero).hasFDerivAt
    have hu_tgt : u ∈ ph.target := by
      obtain ⟨z, hzV₀, rfl⟩ := hu
      exact ph.map_source hzV₀.1
    exact (ph.contDiffAt_symm hu_tgt hLz_fd hy_cdz).contDiffWithinAt
  have hφ_c1 : ContDiffOn ℝ 1 φ U := contDiffOn_const.add hph_symm_c1
  have hψ_c1 : ContDiffOn ℝ 1 ψ V := by
    refine hy_c1.comp (contDiffOn_id.sub contDiffOn_const) ?_
    rintro _ ⟨z, hzV₀, rfl⟩
    simpa using hzV₀.2.1
  let e : U ≃ₜ V :=
    { toFun := fun u => ⟨φ u.1, hφ_maps_V u.1 u.2⟩
      invFun := fun v => ⟨ψ v.1, hψ_maps_U v.1 v.2⟩
      left_inv := fun u => Subtype.ext (hleft u.2)
      right_inv := fun v => Subtype.ext (hright v.2)
      continuous_toFun := Continuous.subtype_mk hφ_c1.continuousOn.domRestrict _
      continuous_invFun := Continuous.subtype_mk hψ_c1.continuousOn.domRestrict _ }
  have hφ0 : φ 0 = x₀ := by
    have h0' : ph.symm 0 = 0 := by
      have h := hph_left 0 h0V₀
      rwa [hy_0] at h
    simp [φ, h0']
  have hφ_strict_bij : ∀ u ∈ U, HasStrictFDerivAt φ (fderiv ℝ φ u) u ∧
      Function.Bijective (fderiv ℝ φ u) := by
    intro u hu
    have hφ_at : ContDiffAt ℝ 1 φ u := hφ_c1.contDiffAt (hU_open.mem_nhds hu)
    have hψ_at : ContDiffAt ℝ 1 ψ (φ u) := hψ_c1.contDiffAt (hV_open.mem_nhds (hφ_maps_V u hu))
    have hφ_strict : HasStrictFDerivAt φ (fderiv ℝ φ u) u :=
      hφ_at.hasStrictFDerivAt' (hφ_at.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
    have hφ_fd : HasFDerivAt φ (fderiv ℝ φ u) u := (hφ_at.differentiableAt one_ne_zero).hasFDerivAt
    have hψ_fd : HasFDerivAt ψ (fderiv ℝ ψ (φ u)) (φ u) :=
      (hψ_at.differentiableAt one_ne_zero).hasFDerivAt
    have hcomp_l : (fderiv ℝ ψ (φ u)).comp (fderiv ℝ φ u) = ContinuousLinearMap.id ℝ (Euc n) := by
      have hev : (ψ ∘ φ) =ᶠ[𝓝 u] id := by
        filter_upwards [hU_open.mem_nhds hu] with w hw
        exact hleft hw
      exact (hψ_fd.comp u hφ_fd).unique ((hasFDerivAt_id u).congr_of_eventuallyEq hev)
    have hcomp_r : (fderiv ℝ φ u).comp (fderiv ℝ ψ (φ u)) = ContinuousLinearMap.id ℝ (Euc n) := by
      have hev : (φ ∘ ψ) =ᶠ[𝓝 (φ u)] id := by
        filter_upwards [hV_open.mem_nhds (hφ_maps_V u hu)] with w hw
        exact hright hw
      have hφ_fd' : HasFDerivAt φ (fderiv ℝ φ u) (ψ (φ u)) := by rwa [hleft hu]
      exact (hφ_fd'.comp (φ u) hψ_fd).unique ((hasFDerivAt_id (φ u)).congr_of_eventuallyEq hev)
    refine ⟨hφ_strict, fun a b hab => ?_, fun b => ⟨fderiv ℝ ψ (φ u) b, ?_⟩⟩
    · have h1 := congrArg (fderiv ℝ ψ (φ u)) hab
      have h2 := congrArg (fun L : Euc n →L[ℝ] Euc n => L a) hcomp_l
      have h3 := congrArg (fun L : Euc n →L[ℝ] Euc n => L b) hcomp_l
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2 h3
      rw [h2, h3] at h1
      exact h1
    · have h2 := congrArg (fun L : Euc n →L[ℝ] Euc n => L b) hcomp_r
      simpa using h2
  have hquad : ∀ u ∈ U, f (φ u) = f x₀
      - (∑ i : Fin n, if i.1 < p then (u i) ^ 2 else 0)
      + (∑ i : Fin n, if p ≤ i.1 then (u i) ^ 2 else 0) := by
    intro u hu
    let z := ph.symm u
    have hzV₀ : z ∈ V₀ := hφ_maps u hu
    have hzU₁ : z ∈ U₁ := hzV₀.2.1
    have hyz : y z = u := by
      obtain ⟨w, hwV₀, rfl⟩ := hu
      simp only [z, hph_coe, hph_left w hwV₀]
    have hu_vec : u.ofLp = Q z *ᵥ z.ofLp := by
      rw [← hyz]
      rfl
    have hf₀_val : f₀ z = ∑ i : Fin n, ∑ j : Fin n, z i * H z i j * z j :=
      hH_rep z (hU₁_ball hzU₁)
    have hdot1 : ∑ i : Fin n, ∑ j : Fin n, z i * H z i j * z j =
        z.ofLp ⬝ᵥ (H z *ᵥ z.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hdot2 : z.ofLp ⬝ᵥ (H z *ᵥ z.ofLp) = u.ofLp ⬝ᵥ (J *ᵥ u.ofLp) := by
      rw [← hQ_eq z hzU₁, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← hu_vec]
    have hdot3 : u.ofLp ⬝ᵥ (J *ᵥ u.ofLp) =
        -(∑ i : Fin n, if i.1 < p then (u i) ^ 2 else 0)
        + (∑ i : Fin n, if p ≤ i.1 then (u i) ^ 2 else 0) := by
      have hJvec : ∀ i : Fin n, (J *ᵥ u.ofLp) i = (if i.1 < p then (-1 : ℝ) else 1) * u i := by
        intro i
        simp [J, morseSignMatrix, Matrix.mulVec_diagonal]
      have hdot_sum : u.ofLp ⬝ᵥ (J *ᵥ u.ofLp) =
          ∑ i : Fin n, (-(if i.1 < p then (u i) ^ 2 else 0) +
            (if p ≤ i.1 then (u i) ^ 2 else 0)) := by
        simp only [dotProduct, hJvec]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hlt : i.1 < p
        · have hnot : ¬ (p ≤ i.1) := not_le.mpr hlt
          simp only [ite_eq_left hlt, ite_eq_right hnot]
          ring
        · have hle : p ≤ i.1 := not_lt.mp hlt
          simp only [ite_eq_right hlt, ite_eq_left hle]
          ring
      rw [hdot_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hf_sub : f (φ u) - f x₀ = f₀ z := rfl
    linarith [hf_sub, hf₀_val, hdot1, hdot2, hdot3]
  exact ⟨p, hp_le, U, V, φ, ψ, e, hU_open, h0U, hV_open, hx₀V, hVU₀,
    fun _ => rfl, fun _ => rfl, hφ0, hφ_c1, hψ_c1, hφ_strict_bij, hquad⟩

end MatrixOperatorNorm

end HadamardAndMorse

/-! ## Part 3: Regular-Interval Morse Product Theorem and Sublevel Set Homeomorphism -/

section MorseRegularInterval

open scoped NNReal

/-- Given a compact subset `K` of an open set `U ⊆ ℝⁿ`, there exist an open neighborhood `W` of
`K` (`closure W ⊆ U`) and a `C^∞` cutoff function `χ : ℝⁿ → [0, 1]` equal to `1` on `W` with
compact topological support contained in `U`. -/
lemma exists_smooth_cutoff_on_compact {n : ℕ} {K U : Set (Euc n)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (W : Set (Euc n)) (χ : Euc n → ℝ),
      IsOpen W ∧ K ⊆ W ∧ closure W ⊆ U ∧
      ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ W, χ x = 1) ∧ tsupport χ ⊆ U ∧ IsCompact (tsupport χ) := by
  classical
  have hcov : ∀ x ∈ K, ∃ r > 0, Metric.ball x (3 * r) ⊆ U := by
    intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    refine ⟨δ / 3, by positivity, ?_⟩
    simpa [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] using hball
  choose r hr_pos hr_sub using hcov
  have hopen_cov : K ⊆ ⋃ x : K, Metric.ball x.1 (r x.1 x.2) :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
  obtain ⟨fin, hfin⟩ := hK.elim_finite_subcover
    (fun x : K => Metric.ball x.1 (r x.1 x.2)) (fun _ => Metric.isOpen_ball) hopen_cov
  let W : Set (Euc n) := ⋃ x ∈ fin, Metric.ball x.1 (r x.1 x.2)
  let W' : Set (Euc n) := ⋃ x ∈ fin, Metric.ball x.1 (2 * r x.1 x.2)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hW'_open : IsOpen W' := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hKW : K ⊆ W := hfin
  have hclW_W' : closure W ⊆ W' := by
    have h1 : closure W ⊆ ⋃ x ∈ fin, Metric.closedBall x.1 (r x.1 x.2) :=
      closure_minimal (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)
        (fin.finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall)
    refine h1.trans (iUnion₂_mono fun x _ => ?_)
    exact Metric.closedBall_subset_ball (by linarith [hr_pos x.1 x.2])
  have hclW'_sub : closure W' ⊆ ⋃ x ∈ fin, Metric.closedBall x.1 (2 * r x.1 x.2) :=
    closure_minimal (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)
      (fin.finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall)
  have hclW'_compact : IsCompact (closure W') := by
    have hcomp_cb : IsCompact (⋃ x ∈ fin, Metric.closedBall x.1 (2 * r x.1 x.2)) :=
      fin.isCompact_biUnion fun x _ => isCompact_closedBall _ _
    exact hcomp_cb.of_isClosed_subset isClosed_closure hclW'_sub
  have hclW'_U : closure W' ⊆ U := by
    refine hclW'_sub.trans (iUnion₂_subset fun x _ => ?_)
    exact (Metric.closedBall_subset_ball (by linarith [hr_pos x.1 x.2])).trans (hr_sub x.1 x.2)
  obtain ⟨χ, hχ_cd, hχ_range, hχ_supp, hχ_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hW'_open isClosed_closure hclW_W'
  have htsupp_eq : tsupport χ = closure W' := by
    rw [tsupport, hχ_supp]
  refine ⟨W, χ, hW_open, hKW, hclW_W'.trans (subset_closure.trans hclW'_U),
    hχ_cd, fun x => hχ_range ⟨x, rfl⟩,
    fun x hx => (hχ_one x).mp (subset_closure hx),
    by rwa [htsupp_eq], by rwa [htsupp_eq]⟩

/-- A `C¹` vector field on `ℝⁿ` with compact topological support is globally bounded and
globally Lipschitz. -/
lemma exists_bounded_lipschitz_of_contDiff_compact_support {n : ℕ}
    {V : Euc n → Euc n} (hV : ContDiff ℝ 1 V) (hsupp : IsCompact (tsupport V)) :
    ∃ (L K : ℝ≥0), (∀ x : Euc n, ‖V x‖ ≤ L) ∧ LipschitzWith K V := by
  have hV_zero_outside : ∀ x ∉ tsupport V, V x = 0 := fun x hx =>
    Function.notMem_support.mp fun h => hx (subset_closure h)
  have hfd_zero_outside : ∀ x ∉ tsupport V, fderiv ℝ V x = 0 := by
    intro x hx
    have hopen : IsOpen (tsupport V)ᶜ := isClosed_tsupport V |>.isOpen_compl
    have hev : V =ᶠ[𝓝 x] fun _ => (0 : Euc n) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hV_zero_outside y hy
    rw [hev.fderiv_eq]
    exact fderiv_const_apply (0 : Euc n)
  rcases (tsupport V).eq_empty_or_nonempty with hemp | hne
  · refine ⟨0, 0, fun x => ?_, ?_⟩
    · have hx : x ∉ tsupport V := by rw [hemp]; exact notMem_empty x
      simp [hV_zero_outside x hx]
    · refine lipschitzWith_of_nnnorm_fderiv_le (hV.differentiable one_ne_zero) fun x => ?_
      have hx : x ∉ tsupport V := by rw [hemp]; exact notMem_empty x
      simp [hfd_zero_outside x hx]
  · obtain ⟨x_max, _, hx_max⟩ := hsupp.exists_isMaxOn hne
      (continuous_norm.comp hV.continuous).continuousOn
    obtain ⟨y_max, _, hy_max⟩ := hsupp.exists_isMaxOn hne
      (continuous_norm.comp (hV.continuous_fderiv one_ne_zero)).continuousOn
    let L : ℝ≥0 := ‖V x_max‖₊
    let K : ℝ≥0 := ‖fderiv ℝ V y_max‖₊
    refine ⟨L, K, fun x => ?_, ?_⟩
    · by_cases hx : x ∈ tsupport V
      · exact hx_max hx
      · rw [hV_zero_outside x hx, norm_zero]
        exact NNReal.coe_nonneg L
    · refine lipschitzWith_of_nnnorm_fderiv_le (hV.differentiable one_ne_zero) fun x => ?_
      change ‖fderiv ℝ V x‖ ≤ (K : ℝ)
      by_cases hx : x ∈ tsupport V
      · exact hy_max hx
      · rw [hfd_zero_outside x hx, norm_zero]
        exact NNReal.coe_nonneg K

/-- Global continuous flow on `closedBall 0 R × [-T, T]` for a globally bounded, globally
Lipschitz autonomous vector field `V : ℝⁿ → ℝⁿ`, together with the flow group law. -/
lemma global_flow_of_bounded_lipschitz {n : ℕ}
    {V : Euc n → Euc n} {L K : ℝ≥0}
    (hb : ∀ x : Euc n, ‖V x‖ ≤ L) (hl : LipschitzWith K V)
    {R T : ℝ} (hR : 0 ≤ R) (hT : 0 < T) :
    ∃ Φ : Euc n × ℝ → Euc n,
      ContinuousOn Φ (Metric.closedBall (0 : Euc n) R ×ˢ Set.Icc (-T) T) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc n) R, Φ (x, 0) = x) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc n) R, ∀ t ∈ Set.Ioo (-T) T,
        HasDerivAt (fun s => Φ (x, s)) (V (Φ (x, t))) t) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc n) R, ∀ s ∈ Set.Ioo (-T) T,
        Φ (x, s) ∈ Metric.closedBall (0 : Euc n) R →
        ∀ t ∈ Set.Icc (-T) T, s + t ∈ Set.Icc (-T) T →
          Φ (Φ (x, s), t) = Φ (x, s + t)) := by
  let r_nn : ℝ≥0 := ⟨R, hR⟩
  let T_nn : ℝ≥0 := ⟨T, hT.le⟩
  let a_nn : ℝ≥0 := r_nn + L * T_nn
  let t₀ : Set.Icc (-T) T := ⟨0, ⟨by linarith, hT.le⟩⟩
  have hpl : IsPicardLindelof (fun _ : ℝ => V) t₀ (0 : Euc n) a_nn r_nn L K := by
    refine IsPicardLindelof.of_time_independent (fun x _ => hb x) hl.lipschitzOnWith ?_
    have hmax : max (T - 0) (0 - (-T)) = T := by simp [max_self]
    have hsub : (a_nn : ℝ) - (r_nn : ℝ) = (L : ℝ) * T := by
      change (R + (L : ℝ) * T) - R = (L : ℝ) * T
      ring
    simp only [t₀, hmax, hsub, le_refl]
  obtain ⟨Φ, hΦ_ode, hΦ_cont⟩ := hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hR_eq : Metric.closedBall (0 : Euc n) (r_nn : ℝ) = Metric.closedBall (0 : Euc n) R := rfl
  rw [hR_eq] at hΦ_ode hΦ_cont
  have hΦ_deriv : ∀ x ∈ Metric.closedBall (0 : Euc n) R, ∀ t ∈ Set.Ioo (-T) T,
      HasDerivAt (fun s => Φ (x, s)) (V (Φ (x, t))) t := by
    intro x hx t ht
    exact ((hΦ_ode x hx).2 t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨Φ, hΦ_cont, fun x hx => (hΦ_ode x hx).1, hΦ_deriv, ?_⟩
  intro x hx s hs hΦs t ht hst
  let tmin' := max (-T) (-T - s)
  let tmax' := min T (T - s)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo tmin' tmax' := by
    refine ⟨max_lt (by linarith) (by linarith [hs.1]), lt_min hT (by linarith [hs.2])⟩
  have ht_mem : t ∈ Set.Icc tmin' tmax' := by
    refine ⟨max_le ht.1 (by linarith [hst.1]), le_min ht.2 (by linarith [hst.2])⟩
  have hsub_t : Set.Icc tmin' tmax' ⊆ Set.Icc (-T) T :=
    fun u hu => ⟨(le_max_left _ _).trans hu.1, hu.2.trans (min_le_left _ _)⟩
  have hsub_st : Set.MapsTo (fun u => s + u) (Set.Icc tmin' tmax') (Set.Icc (-T) T) :=
    fun u hu => ⟨by linarith [(le_max_right (-T) (-T - s)).trans hu.1],
      by linarith [hu.2.trans (min_le_right T (T - s))]⟩
  have heq_on : Set.EqOn (fun u => Φ (Φ (x, s), u)) (fun u => Φ (x, s + u))
      (Set.Icc tmin' tmax') := by
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => V) (s := fun _ => Set.univ) (K := K)
      (fun _ _ => hl.lipschitzOnWith) h0_mem ?_ ?_ (fun _ _ => mem_univ _)
      ?_ ?_ (fun _ _ => mem_univ _) ?_
    · exact hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun u hu => ⟨hΦs, hsub_t hu⟩)
    · intro u hu
      exact hΦ_deriv (Φ (x, s)) hΦs u
        ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩
    · exact hΦ_cont.comp (continuousOn_const.prodMk (continuousOn_const.add continuousOn_id))
        (fun u hu => ⟨hx, hsub_st hu⟩)
    · intro u hu
      have hsu : s + u ∈ Set.Ioo (-T) T :=
        ⟨by linarith [lt_of_le_of_lt (le_max_right (-T) (-T - s)) hu.1],
         by linarith [lt_of_lt_of_le hu.2 (min_le_right T (T - s))]⟩
      have hd1 := hΦ_deriv x hx (s + u) hsu
      have hd2 : HasDerivAt (fun τ : ℝ => s + τ) 1 u := by
        simpa using (hasDerivAt_id u).const_add s
      have hcomp : HasDerivAt (fun τ => Φ (x, s + τ)) ((1 : ℝ) • V (Φ (x, s + u))) u :=
        hd1.scomp u hd2
      rwa [one_smul] at hcomp
    · rw [add_zero, (hΦ_ode (Φ (x, s)) hΦs).1]
  exact heq_on ht_mem

/-- Reusable Morse flow package on a compact critical-point-free slab
`K = {x ∈ U | a₀ ≤ f x ∧ f x ≤ b₀}`: constructs a continuous flow `Φ` on `closedBall 0 R × [-T, T]`
(with `K ⊆ closedBall 0 R`, `T = 2 * (b₀ - a₀) + 1`) that preserves `K` and advances `f` at unit
speed `f (Φ (x, t)) = f x + t` whenever `[f x + s₁, f x + s₂] ⊆ [a₀, b₀]`. -/
lemma exists_morse_regular_flow
    {n : ℕ} {f : Euc n → ℝ} {U : Set (Euc n)} {a₀ b₀ : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hab : a₀ ≤ b₀)
    (hK : IsCompact {x ∈ U | a₀ ≤ f x ∧ f x ≤ b₀})
    (hreg : ∀ x ∈ {x ∈ U | a₀ ≤ f x ∧ f x ≤ b₀}, fderiv ℝ f x ≠ 0) :
    let K := {x ∈ U | a₀ ≤ f x ∧ f x ≤ b₀}
    let T := 2 * (b₀ - a₀) + 1
    ∃ (R : ℝ) (_ : 0 ≤ R) (Φ : Euc n × ℝ → Euc n),
      K ⊆ Metric.closedBall (0 : Euc n) R ∧
      ContinuousOn Φ (Metric.closedBall (0 : Euc n) R ×ˢ Set.Icc (-T) T) ∧
      (∀ x ∈ K, Φ (x, 0) = x) ∧
      (∀ x ∈ K, ∀ s₁ s₂ : ℝ, s₁ ≤ 0 → 0 ≤ s₂ → a₀ ≤ f x + s₁ → f x + s₂ ≤ b₀ →
        ∀ t ∈ Set.Icc s₁ s₂, Φ (x, t) ∈ K ∧ f (Φ (x, t)) = f x + t) ∧
      (∀ x ∈ K, ∀ s ∈ Set.Ioo (-T) T, Φ (x, s) ∈ K →
        ∀ t ∈ Set.Icc (-T) T, s + t ∈ Set.Icc (-T) T →
          Φ (Φ (x, s), t) = Φ (x, s + t)) := by
  classical
  let K : Set (Euc n) := {x ∈ U | a₀ ≤ f x ∧ f x ≤ b₀}
  let T : ℝ := 2 * (b₀ - a₀) + 1
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (m := 1) (by norm_num)
  let U_reg : Set (Euc n) := {x ∈ U | fderiv ℝ f x ≠ 0}
  have hU_reg_open : IsOpen U_reg := by
    have hpre : IsOpen ((↑) ⁻¹' U_reg : Set U) := by
      have heq : ((↑) ⁻¹' U_reg : Set U) = (fun x : U => fderiv ℝ f x.1) ⁻¹' ({0}ᶜ) := by
        ext ⟨x, hx⟩; simp [U_reg]
      rw [heq]
      exact isOpen_compl_singleton.preimage hfd_c1.continuousOn.domRestrict
    have himg : ((↑) : U → Euc n) '' ((↑) ⁻¹' U_reg : Set U) = U_reg := by
      ext x
      constructor
      · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hx.1⟩, hx, rfl⟩
    rw [← himg]
    exact hU.isOpenMap_subtype_val _ hpre
  have hKU_reg : K ⊆ U_reg := fun x hx => ⟨hx.1, hreg x hx⟩
  obtain ⟨W, χ, hW_open, hKW, hclW_Ureg, hχ_cd, _, hχ_one, hχ_tsupp_Ureg, hχ_tsupp_comp⟩ :=
    exists_smooth_cutoff_on_compact hK hU_reg_open hKU_reg
  let grad : Euc n → Euc n := fun x => (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ f x)
  have hgrad_c1 : ContDiffOn ℝ 1 grad U :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hfd_c1
  have hgrad_inner : ∀ x : Euc n, ∀ v : Euc n, inner ℝ (grad x) v = fderiv ℝ f x v :=
    fun x v => InnerProductSpace.toDual_symm_apply
  have hgrad_ne : ∀ x ∈ U_reg, inner ℝ (grad x) (grad x) ≠ 0 := by
    intro x hx h0
    have hgx : grad x = 0 := inner_self_eq_zero.mp h0
    have hfd0 : fderiv ℝ f x = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [← hgrad_inner x v, hgx, inner_zero_left]
      rfl
    exact hx.2 hfd0
  let V : Euc n → Euc n := fun x =>
    if x ∈ U_reg then (χ x / inner ℝ (grad x) (grad x)) • grad x else 0
  have hV_on_Ureg : ∀ x ∈ U_reg, V x = (χ x / inner ℝ (grad x) (grad x)) • grad x :=
    fun x hx => by simp [V, hx]
  have hV_zero_compl : ∀ x ∉ tsupport χ, V x = 0 := by
    intro x hx
    have hχ0 : χ x = 0 := Function.notMem_support.mp fun h => hx (subset_closure h)
    by_cases hxU : x ∈ U_reg
    · simp [V, hxU, hχ0]
    · simp [V, hxU]
  have hV_c1 : ContDiff ℝ 1 V := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ U_reg
    · have h_ev : V =ᶠ[𝓝 x] fun y => (χ y / inner ℝ (grad y) (grad y)) • grad y := by
        filter_upwards [hU_reg_open.mem_nhds hxU] with y hy
        exact hV_on_Ureg y hy
      have hgrad_at : ContDiffAt ℝ 1 grad x := hgrad_c1.contDiffAt (hU.mem_nhds hxU.1)
      have hden_at : ContDiffAt ℝ 1 (fun y => inner ℝ (grad y) (grad y)) x :=
        hgrad_at.inner ℝ hgrad_at
      have hquot : ContDiffAt ℝ 1 (fun y => χ y / inner ℝ (grad y) (grad y)) x :=
        (hχ_cd.contDiffAt.of_le (by simp)).div hden_at (hgrad_ne x hxU)
      exact (hquot.smul hgrad_at).congr_of_eventuallyEq h_ev
    · have hx_not : x ∉ tsupport χ := fun h => hxU (hχ_tsupp_Ureg h)
      have h_ev : V =ᶠ[𝓝 x] (0 : Euc n → Euc n) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx_not] with y hy
        exact hV_zero_compl y hy
      exact contDiffAt_const.congr_of_eventuallyEq h_ev
  have hV_tsupp : IsCompact (tsupport V) := by
    have hsub : tsupport V ⊆ tsupport χ := by
      refine closure_minimal ?_ (isClosed_tsupport χ)
      intro x hx
      by_contra hnot
      exact hx (hV_zero_compl x hnot)
    exact hχ_tsupp_comp.of_isClosed_subset (isClosed_tsupport V) hsub
  obtain ⟨L, K_lip, hV_bound, hV_lip⟩ :=
    exists_bounded_lipschitz_of_contDiff_compact_support hV_c1 hV_tsupp
  obtain ⟨R₀, hKR₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : Euc n) |>.mp hK.isBounded
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hKR : K ⊆ Metric.closedBall (0 : Euc n) R :=
    hKR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  obtain ⟨Φ, hΦ_cont, hΦ_zero, hΦ_deriv, hΦ_group⟩ :=
    global_flow_of_bounded_lipschitz hV_bound hV_lip hR_nonneg hT_pos
  have hfderiv_V_one : ∀ y ∈ W, fderiv ℝ f y (V y) = 1 := by
    intro y hy
    have hy_reg : y ∈ U_reg := hclW_Ureg (subset_closure hy)
    rw [hV_on_Ureg y hy_reg, hχ_one y hy, map_smul, smul_eq_mul, ← hgrad_inner y (grad y),
      one_div_mul_cancel (hgrad_ne y hy_reg)]
  have hstay : ∀ x ∈ K, ∀ s₁ s₂ : ℝ, s₁ ≤ 0 → 0 ≤ s₂ → a₀ ≤ f x + s₁ → f x + s₂ ≤ b₀ →
      ∀ t ∈ Set.Icc s₁ s₂, Φ (x, t) ∈ K ∧ f (Φ (x, t)) = f x + t := by
    intro x hx s₁ s₂ hs₁ hs₂ ha_le hb_le
    have hxR : x ∈ Metric.closedBall (0 : Euc n) R := hKR hx
    have hsub_T : Set.Icc s₁ s₂ ⊆ Set.Ioo (-T) T := by
      intro t ht
      have hfx_a : a₀ ≤ f x := hx.2.1
      have hfx_b : f x ≤ b₀ := hx.2.2
      exact ⟨by dsimp [T]; linarith [ht.1], by dsimp [T]; linarith [ht.2]⟩
    let γ : ℝ → Euc n := fun t => Φ (x, t)
    have hγ_cont : ContinuousOn γ (Set.Icc (-T) T) :=
      hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hxR, ht⟩)
    let S : Set (Set.Icc s₁ s₂) := {t | γ t.1 ∈ K ∧ f (γ t.1) = f x + t.1}
    have h0_in_I : (0 : ℝ) ∈ Set.Icc s₁ s₂ := ⟨hs₁, hs₂⟩
    have hS_ne : S.Nonempty := ⟨⟨0, h0_in_I⟩, by
      show Φ (x, 0) ∈ K ∧ f (Φ (x, 0)) = f x + 0
      rw [hΦ_zero x hxR, add_zero]
      exact ⟨hx, rfl⟩⟩
    have hS_closed : IsClosed S := by
      rw [← isSeqClosed_iff_isClosed]
      intro u t hu ht_lim
      have ht_lim_val : Tendsto (fun k => (u k).1) atTop (𝓝 t.1) :=
        continuous_subtype_val.continuousAt.tendsto.comp ht_lim
      have hγ_cont_t : ContinuousAt γ t.1 :=
        hγ_cont.continuousAt (Icc_mem_nhds (hsub_T t.2).1 (hsub_T t.2).2)
      have hγ_lim : Tendsto (fun k => γ (u k).1) atTop (𝓝 (γ t.1)) :=
        hγ_cont_t.tendsto.comp ht_lim_val
      have hγt_K : γ t.1 ∈ K :=
        hK.isClosed.mem_of_tendsto hγ_lim (Filter.Eventually.of_forall fun k => (hu k).1)
      have hf_lim : Tendsto (fun k => f (γ (u k).1)) atTop (𝓝 (f (γ t.1))) :=
        (hf.continuousOn.continuousAt (hU.mem_nhds hγt_K.1)).tendsto.comp hγ_lim
      have hrhs_lim : Tendsto (fun k => f x + (u k).1) atTop (𝓝 (f x + t.1)) :=
        tendsto_const_nhds.add ht_lim_val
      have hrhs_lim' : Tendsto (fun k => f (γ (u k).1)) atTop (𝓝 (f x + t.1)) :=
        hrhs_lim.congr fun k => (hu k).2.symm
      exact ⟨hγt_K, tendsto_nhds_unique hf_lim hrhs_lim'⟩
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro t₀ ht₀
      have hγ_cont_t₀ : ContinuousAt γ t₀.1 :=
        hγ_cont.continuousAt (Icc_mem_nhds (hsub_T t₀.2).1 (hsub_T t₀.2).2)
      have hnhds : ∀ᶠ s in 𝓝 t₀.1, s ∈ Set.Ioo (-T) T ∧ γ s ∈ W :=
        Filter.Eventually.and (isOpen_Ioo.mem_nhds (hsub_T t₀.2))
          (hγ_cont_t₀.eventually (hW_open.mem_nhds (hKW ht₀.1)))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
      let J : Set ℝ := Set.Ioo (t₀.1 - δ) (t₀.1 + δ)
      have hJ_sub : ∀ s ∈ J, s ∈ Set.Ioo (-T) T ∧ γ s ∈ W := by
        intro s hs
        apply hδ
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hconst : ∀ s ∈ J, f (γ s) - (f x + s) = f (γ t₀.1) - (f x + t₀.1) := by
        intro s hs
        have hhd : ∀ τ ∈ J, HasDerivAt (fun r : ℝ => f (γ r) - (f x + r)) 0 τ := by
          intro τ hτ
          have hτW := (hJ_sub τ hτ).2
          have hτT := (hJ_sub τ hτ).1
          have hf_diff : HasFDerivAt f (fderiv ℝ f (γ τ)) (γ τ) :=
            ((hf.contDiffAt (hU.mem_nhds (hclW_Ureg (subset_closure hτW)).1)).differentiableAt
              (by simp)).hasFDerivAt
          have hd_comp : HasDerivAt (fun r => f (γ r)) 1 τ := by
            have hc := hf_diff.comp_hasDerivAt τ (hΦ_deriv x hxR τ hτT)
            rwa [hfderiv_V_one (γ τ) hτW] at hc
          have hlin : HasDerivAt (fun r => f x + r) 1 τ :=
            (hasDerivAt_id τ).const_add (f x)
          have hd_sub : HasDerivAt (fun r => f (γ r) - (f x + r)) (1 - 1) τ :=
            hd_comp.sub hlin
          rwa [sub_self] at hd_sub
        refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (G := ℝ)
          (f := fun r : ℝ => f (γ r) - (f x + r))
          (convex_Ioo (t₀.1 - δ) (t₀.1 + δ))
          (fun τ hτ => (hhd τ hτ).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by
            rw [fderivWithin_of_isOpen isOpen_Ioo hτ, (hhd τ hτ).hasFDerivAt.fderiv]
            apply ContinuousLinearMap.ext
            intro v
            simp)
          hs (show t₀.1 ∈ J from ⟨by linarith, by linarith⟩)
      have hopen_pre : IsOpen (((↑) : Set.Icc s₁ s₂ → ℝ) ⁻¹' J) :=
        isOpen_Ioo.preimage continuous_subtype_val
      have ht₀_mem_pre : t₀ ∈ ((↑) : Set.Icc s₁ s₂ → ℝ) ⁻¹' J :=
        ⟨by linarith, by linarith⟩
      filter_upwards [hopen_pre.mem_nhds ht₀_mem_pre] with t htJ
      have hfeq : f (γ t.1) = f x + t.1 := by
        have hc := hconst t.1 htJ
        linarith [ht₀.2, hc]
      have hγt_W : γ t.1 ∈ W := (hJ_sub t.1 htJ).2
      have hγt_U : γ t.1 ∈ U := (hclW_Ureg (subset_closure hγt_W)).1
      exact ⟨⟨hγt_U, by linarith [t.2.1], by linarith [t.2.2]⟩, hfeq⟩
    have : PreconnectedSpace (Set.Icc s₁ s₂) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
    intro t ht
    have hmem : (⟨t, ht⟩ : Set.Icc s₁ s₂) ∈ S := by rw [hS_univ]; exact mem_univ _
    exact hmem
  exact ⟨R, hR_nonneg, Φ, hKR, hΦ_cont, fun x hx => hΦ_zero x (hKR hx), hstay,
    fun x hx s hs hΦs t ht hst => hΦ_group x (hKR hx) s hs (hKR hΦs) t ht hst⟩

/-- **Morse Regular-Interval Product Theorem**:
Let `f : ℝⁿ → ℝ` be `C²` on an open set `U`, `a < b`, suppose `K = {x ∈ U | a ≤ f x ∧ f x ≤ b}`
is compact and contains no critical points of `f`. Then there exists a homeomorphism
`h : f⁻¹({a}) × [a, b] ≃ₜ f⁻¹([a, b])` preserving `f`-levels (`f (h (x, t)) = t`) and restricting
to the identity at `t = a`. -/
theorem morse_regular_interval_homeomorph
    {n : ℕ} {f : Euc n → ℝ} {U : Set (Euc n)} {a b : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hab : a < b)
    (hK : IsCompact {x ∈ U | a ≤ f x ∧ f x ≤ b})
    (hreg : ∀ x ∈ {x ∈ U | a ≤ f x ∧ f x ≤ b}, fderiv ℝ f x ≠ 0) :
    ∃ h : ({x : Euc n // x ∈ U ∧ f x = a} × Set.Icc a b) ≃ₜ
        {x : Euc n // x ∈ U ∧ a ≤ f x ∧ f x ≤ b},
      (∀ x t, f (h (x, t)).1 = t.1) ∧
      (∀ x, (h (x, ⟨a, Set.left_mem_Icc.mpr hab.le⟩)).1 = x.1) := by
  let K : Set (Euc n) := {x ∈ U | a ≤ f x ∧ f x ≤ b}
  obtain ⟨R, _, Φ, hKR, hΦ_cont, hΦ_zero, hstay, hgroup⟩ :=
    exists_morse_regular_flow hU hf hab.le hK hreg
  have hfwd_prop : ∀ (x : {x : Euc n // x ∈ U ∧ f x = a}) (t : Set.Icc a b),
      Φ (x.1, t.1 - a) ∈ K ∧ f (Φ (x.1, t.1 - a)) = t.1 := by
    intro x t
    have hxK : x.1 ∈ K := ⟨x.2.1, x.2.2.ge, x.2.2.le.trans hab.le⟩
    have hres := hstay x.1 hxK 0 (b - a) le_rfl (sub_nonneg.mpr hab.le)
      (by linarith [x.2.2]) (by linarith [x.2.2])
      (t.1 - a) ⟨sub_nonneg.mpr t.2.1, sub_le_sub_right t.2.2 a⟩
    exact ⟨hres.1, by linarith [hres.2, x.2.2]⟩
  have hbwd_prop : ∀ (y : {x : Euc n // x ∈ U ∧ a ≤ f x ∧ f x ≤ b}),
      Φ (y.1, -(f y.1 - a)) ∈ K ∧ f (Φ (y.1, -(f y.1 - a))) = a := by
    intro y
    have hyK : y.1 ∈ K := y.2
    have hres := hstay y.1 hyK (-(f y.1 - a)) 0 (by linarith [y.2.2.1]) le_rfl
      (by linarith) (by linarith [y.2.2.2])
      (-(f y.1 - a)) ⟨le_rfl, by linarith [y.2.2.1]⟩
    exact ⟨hres.1, by linarith [hres.2]⟩
  let fwd : ({x : Euc n // x ∈ U ∧ f x = a} × Set.Icc a b) →
      {x : Euc n // x ∈ U ∧ a ≤ f x ∧ f x ≤ b} :=
    fun p => ⟨Φ (p.1.1, p.2.1 - a), (hfwd_prop p.1 p.2).1⟩
  let bwd : {x : Euc n // x ∈ U ∧ a ≤ f x ∧ f x ≤ b} →
      ({x : Euc n // x ∈ U ∧ f x = a} × Set.Icc a b) :=
    fun y => (⟨Φ (y.1, -(f y.1 - a)), (hbwd_prop y).1.1, (hbwd_prop y).2⟩,
      ⟨f y.1, y.2.2.1, y.2.2.2⟩)
  have hleft : Function.LeftInverse bwd fwd := by
    rintro ⟨x, t⟩
    have hxK : x.1 ∈ K := ⟨x.2.1, x.2.2.ge, x.2.2.le.trans hab.le⟩
    have hft : f (Φ (x.1, t.1 - a)) = t.1 := (hfwd_prop x t).2
    have hΦ_K : Φ (x.1, t.1 - a) ∈ K := (hfwd_prop x t).1
    apply Prod.ext
    · apply Subtype.ext
      change Φ (Φ (x.1, t.1 - a), -(f (Φ (x.1, t.1 - a)) - a)) = x.1
      rw [hft]
      have hg := hgroup x.1 hxK (t.1 - a)
        ⟨by linarith [t.2.1, hab], by linarith [t.2.2, hab]⟩
        hΦ_K (-(t.1 - a))
        ⟨by linarith [t.2.2, hab], by linarith [t.2.1, hab]⟩
        ⟨by linarith [hab], by linarith [hab]⟩
      rw [hg, add_neg_cancel, hΦ_zero x.1 hxK]
    · apply Subtype.ext
      exact hft
  have hright : Function.RightInverse bwd fwd := by
    intro y
    have hyK : y.1 ∈ K := y.2
    have hΦ_K : Φ (y.1, -(f y.1 - a)) ∈ K := (hbwd_prop y).1
    apply Subtype.ext
    change Φ (Φ (y.1, -(f y.1 - a)), f y.1 - a) = y.1
    have hg := hgroup y.1 hyK (-(f y.1 - a))
      ⟨by linarith [y.2.2.2, hab], by linarith [y.2.2.1, hab]⟩
      hΦ_K (f y.1 - a)
      ⟨by linarith [y.2.2.1, hab], by linarith [y.2.2.2, hab]⟩
      ⟨by linarith [hab], by linarith [hab]⟩
    rw [hg, neg_add_cancel, hΦ_zero y.1 hyK]
  have hfwd_cont : Continuous fwd := by
    refine Continuous.subtype_mk ?_ _
    refine hΦ_cont.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const)) ?_
    rintro ⟨x, t⟩
    refine ⟨hKR ⟨x.2.1, x.2.2.ge, x.2.2.le.trans hab.le⟩,
      by linarith [t.2.1, hab], by linarith [t.2.2, hab]⟩
  have hbwd_cont : Continuous bwd := by
    have hf_sub_cont : Continuous (fun y : {x : Euc n // x ∈ U ∧ a ≤ f x ∧ f x ≤ b} => f y.1) :=
      hf.continuousOn.comp_continuous continuous_subtype_val (fun y => y.2.1)
    refine (Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk hf_sub_cont _)
    refine hΦ_cont.comp_continuous
      (continuous_subtype_val.prodMk (hf_sub_cont.sub continuous_const).neg) ?_
    intro y
    refine ⟨hKR y.2, by linarith [y.2.2.2, hab], by linarith [y.2.2.1, hab]⟩
  let h : ({x : Euc n // x ∈ U ∧ f x = a} × Set.Icc a b) ≃ₜ
      {x : Euc n // x ∈ U ∧ a ≤ f x ∧ f x ≤ b} :=
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hfwd_cont
      continuous_invFun := hbwd_cont }
  refine ⟨h, fun x t => (hfwd_prop x t).2, fun x => ?_⟩
  change Φ (x.1, a - a) = x.1
  rw [sub_self]
  exact hΦ_zero x.1 ⟨x.2.1, x.2.2.ge, x.2.2.le.trans hab.le⟩

/-- **Sublevel Set Homeomorphism Corollary** (Milnor, *Morse Theory*, Theorem 3.1):
If `f : ℝⁿ → ℝ` is `C²` on open `U`, `a < b`, the sublevel set `{x ∈ U | f x ≤ b}` is compact,
and `f` has no critical points in `{x ∈ U | a ≤ f x ∧ f x ≤ b}`, then
`{x ∈ U | f x ≤ a} ≃ₜ {x ∈ U | f x ≤ b}`. -/
theorem morse_sublevel_homeomorph
    {n : ℕ} {f : Euc n → ℝ} {U : Set (Euc n)} {a b : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hab : a < b)
    (hMb : IsCompact {x ∈ U | f x ≤ b})
    (hreg : ∀ x ∈ {x ∈ U | a ≤ f x ∧ f x ≤ b}, fderiv ℝ f x ≠ 0) :
    Nonempty ({x : Euc n // x ∈ U ∧ f x ≤ a} ≃ₜ {x : Euc n // x ∈ U ∧ f x ≤ b}) := by
  classical
  let Mb : Set (Euc n) := {x ∈ U | f x ≤ b}
  rcases Mb.eq_empty_or_nonempty with hemp | hMb_ne
  · have hMb_empty : ∀ x : Euc n, ¬ (x ∈ U ∧ f x ≤ b) := by
      intro x hx
      have hmem : x ∈ Mb := hx
      rw [hemp] at hmem
      exact hmem
    have hMa_empty : ∀ x : Euc n, ¬ (x ∈ U ∧ f x ≤ a) := fun x hx =>
      hMb_empty x ⟨hx.1, hx.2.trans hab.le⟩
    have : IsEmpty {x : Euc n // x ∈ U ∧ f x ≤ a} := ⟨fun x => hMa_empty x.1 x.2⟩
    have : IsEmpty {x : Euc n // x ∈ U ∧ f x ≤ b} := ⟨fun y => hMb_empty y.1 y.2⟩
    exact ⟨{
      toFun := fun x => False.elim (hMa_empty x.1 x.2)
      invFun := fun y => False.elim (hMb_empty y.1 y.2)
      left_inv := fun x => False.elim (hMa_empty x.1 x.2)
      right_inv := fun y => False.elim (hMb_empty y.1 y.2)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }⟩
  -- Find an open neighborhood `W₀` of `K = {x ∈ U | a ≤ f x ≤ b}` free of critical points.
  let K : Set (Euc n) := {x ∈ U | a ≤ f x ∧ f x ≤ b}
  have hK_compact : IsCompact K := by
    have hsub : K ⊆ Mb := fun x hx => ⟨hx.1, hx.2.2⟩
    have hK_closed : IsClosed K := by
      rw [← isSeqClosed_iff_isClosed]
      intro u x hu hlim
      have hxMb : x ∈ Mb := hMb.isClosed.mem_of_tendsto hlim
        (Filter.Eventually.of_forall fun k => hsub (hu k))
      have hf_lim : Tendsto (fun k => f (u k)) atTop (𝓝 (f x)) :=
        (hf.continuousOn.continuousAt (hU.mem_nhds hxMb.1)).tendsto.comp hlim
      exact ⟨hxMb.1, ge_of_tendsto' hf_lim fun k => (hu k).2.1, hxMb.2⟩
    exact hMb.of_isClosed_subset hK_closed hsub
  have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (m := 1) (by norm_num)
  let U_reg : Set (Euc n) := {x ∈ U | fderiv ℝ f x ≠ 0}
  have hU_reg_open : IsOpen U_reg := by
    have hpre : IsOpen ((↑) ⁻¹' U_reg : Set U) := by
      have heq : ((↑) ⁻¹' U_reg : Set U) = (fun x : U => fderiv ℝ f x.1) ⁻¹' ({0}ᶜ) := by
        ext ⟨x, hx⟩; simp [U_reg]
      rw [heq]
      exact isOpen_compl_singleton.preimage hfd_c1.continuousOn.domRestrict
    have himg : ((↑) : U → Euc n) '' ((↑) ⁻¹' U_reg : Set U) = U_reg := by
      ext x
      constructor
      · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hx.1⟩, hx, rfl⟩
    rw [← himg]
    exact hU.isOpenMap_subtype_val _ hpre
  obtain ⟨W₀, _, hW₀_open, hKW₀, hclW₀_Ureg, _, _, _, _, _⟩ :=
    exists_smooth_cutoff_on_compact hK_compact hU_reg_open (fun x hx => ⟨hx.1, hreg x hx⟩)
  -- `Mb \ W₀` must be nonempty; otherwise the minimum of `f` on compact `Mb` would lie in `U_reg`.
  have hdiff_ne : (Mb \ W₀).Nonempty := by
    by_contra hemp_diff
    rw [Set.not_nonempty_iff_eq_empty] at hemp_diff
    have hMb_sub : Mb ⊆ W₀ := sdiff_eq_empty.mp hemp_diff
    obtain ⟨x_min, hx_min_Mb, hxmin⟩ :=
      hMb.exists_isMinOn hMb_ne (hf.continuousOn.mono (by exact fun x hx => hx.1))
    have hx_reg : fderiv ℝ f x_min ≠ 0 := (hclW₀_Ureg (subset_closure (hMb_sub hx_min_Mb))).2
    obtain ⟨v, hv⟩ : ∃ v : Euc n, fderiv ℝ f x_min v ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx_reg (ContinuousLinearMap.ext h0)
    let w : Euc n := if fderiv ℝ f x_min v < 0 then v else -v
    have hw_neg : fderiv ℝ f x_min w < 0 := by
      by_cases hlt : fderiv ℝ f x_min v < 0
      · simp [w, hlt]
      · have hpos : 0 < fderiv ℝ f x_min v := lt_of_le_of_ne (not_lt.mp hlt) hv.symm
        simp only [w, ite_eq_right hlt, map_neg]
        linarith
    have hf_diff : HasFDerivAt f (fderiv ℝ f x_min) (x_min + (0 : ℝ) • w) := by
      simpa using ((hf.contDiffAt (hU.mem_nhds hx_min_Mb.1)).differentiableAt (by simp)).hasFDerivAt
    have hcurve : HasDerivAt (fun t : ℝ => f (x_min + t • w)) (fderiv ℝ f x_min w) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x_min + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x_min
      exact hf_diff.comp_hasDerivAt 0 h1
    have hslope : Tendsto (fun t : ℝ => t⁻¹ * (f (x_min + t • w) - f x_min))
        (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ f x_min w)) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul] using hcurve
    have hcont_path : ContinuousAt (fun t : ℝ => x_min + t • w) 0 := by fun_prop
    have hU_ev : ∀ᶠ t in 𝓝 (0 : ℝ), x_min + t • w ∈ U :=
      hcont_path.eventually (hU.mem_nhds (by simpa using hx_min_Mb.1))
    have hneg_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * (f (x_min + t • w) - f x_min) < 0 :=
      hslope.eventually (Iio_mem_nhds hw_neg)
    have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t > 0 ∧ x_min + t • w ∈ U ∧ t⁻¹ * (f (x_min + t • w) - f x_min) < 0 := by
      refine Filter.Eventually.and self_mem_nhdsWithin (Filter.Eventually.and ?_ ?_)
      · exact nhdsWithin_le_nhds hU_ev
      · exact (nhdsWithin_mono 0 fun _ ht => ne_of_gt ht) hneg_ev
    obtain ⟨t, ht_pos, htU, htneg⟩ := hpos_ev.exists
    have hlt_f : f (x_min + t • w) < f x_min := by
      have h := mul_neg_of_pos_of_neg ht_pos htneg
      rw [mul_inv_cancel_left₀ ht_pos.ne'] at h
      linarith
    have ht_Mb : x_min + t • w ∈ Mb := ⟨htU, hlt_f.le.trans hx_min_Mb.2⟩
    exact not_lt.mpr (hxmin ht_Mb) hlt_f
  have hdiff_compact : IsCompact (Mb \ W₀) := hMb.diff hW₀_open
  obtain ⟨c_pt, hc_mem, hc_max⟩ :=
    hdiff_compact.exists_isMaxOn hdiff_ne (hf.continuousOn.mono (by exact fun x hx => hx.1.1))
  have hc_lt_a : f c_pt < a := by
    by_contra hge
    have hle : a ≤ f c_pt := not_lt.mp hge
    exact hc_mem.2 (hKW₀ ⟨hc_mem.1.1, hle, hc_mem.1.2⟩)
  let a' : ℝ := (a + f c_pt) / 2
  have ha'_gt : f c_pt < a' := by dsimp [a']; linarith
  have ha'_lt : a' < a := by dsimp [a']; linarith
  have ha'_le_b : a' ≤ b := ha'_lt.le.trans hab.le
  let K' : Set (Euc n) := {x ∈ U | a' ≤ f x ∧ f x ≤ b}
  have hK'_sub_W₀ : K' ⊆ W₀ := by
    intro x hx
    by_contra hx_not
    have hx_diff : x ∈ Mb \ W₀ := ⟨⟨hx.1, hx.2.2⟩, hx_not⟩
    have hle_c : f x ≤ f c_pt := hc_max hx_diff
    linarith [hle_c, hx.2.1, ha'_gt]
  have hK'_compact : IsCompact K' := by
    have hK'_closed : IsClosed K' := by
      rw [← isSeqClosed_iff_isClosed]
      intro u x hu hlim
      have hxMb : x ∈ Mb := hMb.isClosed.mem_of_tendsto hlim
        (Filter.Eventually.of_forall fun k => ⟨(hu k).1, (hu k).2.2⟩)
      have hf_lim : Tendsto (fun k => f (u k)) atTop (𝓝 (f x)) :=
        (hf.continuousOn.continuousAt (hU.mem_nhds hxMb.1)).tendsto.comp hlim
      exact ⟨hxMb.1, ge_of_tendsto' hf_lim fun k => (hu k).2.1, hxMb.2⟩
    exact hMb.of_isClosed_subset hK'_closed fun x hx => ⟨hx.1, hx.2.2⟩
  have hK'_reg : ∀ x ∈ K', fderiv ℝ f x ≠ 0 :=
    fun x hx => (hclW₀_Ureg (subset_closure (hK'_sub_W₀ hx))).2
  obtain ⟨R, _, Φ, hK'R, hΦ_cont, hΦ_zero, hstay, hgroup⟩ :=
    exists_morse_regular_flow hU hf ha'_le_b hK'_compact hK'_reg
  -- Linearly stretch `[a', a]` onto `[a', b]` along flow lines, fixing `{f ≤ a'}`.
  let α : ℝ := (b - a) / (a - a')
  let β : ℝ := (b - a) / (b - a')
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hab) (sub_pos.mpr ha'_lt)
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hab) (sub_pos.mpr (ha'_lt.trans hab))
  have hfwd_flow : ∀ x ∈ U, a' ≤ f x → f x ≤ a →
      Φ (x, α * (f x - a')) ∈ K' ∧
      f (Φ (x, α * (f x - a'))) = f x + α * (f x - a') := by
    intro x hxU hxa' hxa
    have hxK' : x ∈ K' := ⟨hxU, hxa', hxa.trans hab.le⟩
    have ht_nonneg : 0 ≤ α * (f x - a') := mul_nonneg hα_pos.le (sub_nonneg.mpr hxa')
    have ht_le : α * (f x - a') ≤ b - a := by
      calc α * (f x - a')
        _ ≤ α * (a - a') := mul_le_mul_of_nonneg_left (sub_le_sub_right hxa a') hα_pos.le
        _ = b - a := div_mul_cancel₀ (b - a) (sub_ne_zero.mpr ha'_lt.ne')
    exact hstay x hxK' 0 (b - a) le_rfl (sub_nonneg.mpr hab.le)
      (by linarith) (by linarith) (α * (f x - a')) ⟨ht_nonneg, ht_le⟩
  have hbwd_flow : ∀ y ∈ U, a' ≤ f y → f y ≤ b →
      Φ (y, -(β * (f y - a'))) ∈ K' ∧
      f (Φ (y, -(β * (f y - a')))) = f y - β * (f y - a') := by
    intro y hyU hya' hyb
    have hyK' : y ∈ K' := ⟨hyU, hya', hyb⟩
    have ht_nonneg : 0 ≤ β * (f y - a') := mul_nonneg hβ_pos.le (sub_nonneg.mpr hya')
    have ht_le : β * (f y - a') ≤ f y - a' := by
      have hβ_le : β ≤ 1 := by
        rw [div_le_one (sub_pos.mpr (ha'_lt.trans hab))]
        linarith
      calc β * (f y - a') ≤ 1 * (f y - a') := mul_le_mul_of_nonneg_right hβ_le (sub_nonneg.mpr hya')
        _ = f y - a' := one_mul _
    have hres := hstay y hyK' (-(f y - a')) 0 (by linarith) le_rfl
      (by linarith) (by linarith) (-(β * (f y - a'))) ⟨by linarith, by linarith⟩
    exact ⟨hres.1, by linarith [hres.2]⟩
  have hlin_fwd_le : ∀ t : ℝ, a' ≤ t → t ≤ a → t + α * (t - a') ≤ b := by
    intro t hta' hta
    have h1 : α * (t - a') ≤ b - a := by
      calc α * (t - a') ≤ α * (a - a') := mul_le_mul_of_nonneg_left (sub_le_sub_right hta a') hα_pos.le
        _ = b - a := div_mul_cancel₀ _ (sub_ne_zero.mpr ha'_lt.ne')
    linarith
  have hlin_bwd_le : ∀ t : ℝ, a' ≤ t → t ≤ b → t - β * (t - a') ≤ a := by
    intro t hta' htb
    have h1 : t - β * (t - a') = a' + ((a - a') / (b - a')) * (t - a') := by
      have hne : b - a' ≠ 0 := sub_ne_zero.mpr (ha'_lt.trans hab).ne'
      dsimp [β]
      field_simp [hne]
      ring
    rw [h1]
    have h2 : ((a - a') / (b - a')) * (t - a') ≤ a - a' := by
      calc ((a - a') / (b - a')) * (t - a')
        _ ≤ ((a - a') / (b - a')) * (b - a') :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right htb a')
              (div_nonneg (sub_nonneg.mpr ha'_lt.le) (sub_nonneg.mpr (ha'_lt.trans hab).le))
        _ = a - a' := div_mul_cancel₀ _ (sub_ne_zero.mpr (ha'_lt.trans hab).ne')
    linarith
  have hlin_alg1 : ∀ t : ℝ, β * (t + α * (t - a') - a') = α * (t - a') := by
    intro t
    have h1 : a - a' ≠ 0 := sub_ne_zero.mpr ha'_lt.ne'
    have h2 : b - a' ≠ 0 := sub_ne_zero.mpr (ha'_lt.trans hab).ne'
    dsimp [α, β]
    field_simp [h1, h2]
    ring
  have hlin_alg2 : ∀ t : ℝ, α * (t - β * (t - a') - a') = β * (t - a') := by
    intro t
    have h1 : a - a' ≠ 0 := sub_ne_zero.mpr ha'_lt.ne'
    have h2 : b - a' ≠ 0 := sub_ne_zero.mpr (ha'_lt.trans hab).ne'
    dsimp [α, β]
    field_simp [h1, h2]
    ring
  let fwdVal : {x : Euc n // x ∈ U ∧ f x ≤ a} → Euc n := fun x =>
    if a' ≤ f x.1 then Φ (x.1, α * (f x.1 - a')) else x.1
  let bwdVal : {x : Euc n // x ∈ U ∧ f x ≤ b} → Euc n := fun y =>
    if a' ≤ f y.1 then Φ (y.1, -(β * (f y.1 - a'))) else y.1
  let fwd : {x : Euc n // x ∈ U ∧ f x ≤ a} → {x : Euc n // x ∈ U ∧ f x ≤ b} := fun x =>
    ⟨fwdVal x, by
      by_cases h : a' ≤ f x.1
      · simp only [fwdVal, ite_eq_left h]
        have hfl := hfwd_flow x.1 x.2.1 h x.2.2
        exact ⟨hfl.1.1, by rw [hfl.2]; exact hlin_fwd_le (f x.1) h x.2.2⟩
      · simp only [fwdVal, ite_eq_right h]
        exact ⟨x.2.1, x.2.2.trans hab.le⟩⟩
  let bwd : {x : Euc n // x ∈ U ∧ f x ≤ b} → {x : Euc n // x ∈ U ∧ f x ≤ a} := fun y =>
    ⟨bwdVal y, by
      by_cases h : a' ≤ f y.1
      · simp only [bwdVal, ite_eq_left h]
        have hfl := hbwd_flow y.1 y.2.1 h y.2.2
        exact ⟨hfl.1.1, by rw [hfl.2]; exact hlin_bwd_le (f y.1) h y.2.2⟩
      · simp only [bwdVal, ite_eq_right h]
        exact ⟨y.2.1, (not_le.mp h).le.trans ha'_lt.le⟩⟩
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    apply Subtype.ext
    by_cases h : a' ≤ f x.1
    · have hfl := hfwd_flow x.1 x.2.1 h x.2.2
      have hge' : a' ≤ f (Φ (x.1, α * (f x.1 - a'))) := hfl.1.2.1
      have hxK' : x.1 ∈ K' := ⟨x.2.1, h, x.2.2.trans hab.le⟩
      change bwdVal (fwd x) = x.1
      simp only [bwdVal, fwd, fwdVal, ite_eq_left h, ite_eq_left hge']
      rw [hfl.2, hlin_alg1 (f x.1)]
      have hs_le : α * (f x.1 - a') ≤ b - a := by
        calc α * (f x.1 - a') ≤ α * (a - a') :=
              mul_le_mul_of_nonneg_left (sub_le_sub_right x.2.2 a') hα_pos.le
          _ = b - a := div_mul_cancel₀ _ (sub_ne_zero.mpr ha'_lt.ne')
      have hs_nn : 0 ≤ α * (f x.1 - a') := mul_nonneg hα_pos.le (sub_nonneg.mpr h)
      have hg := hgroup x.1 hxK' (α * (f x.1 - a'))
        ⟨by linarith, by linarith⟩
        hfl.1 (-(α * (f x.1 - a')))
        ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
      rw [hg, add_neg_cancel, hΦ_zero x.1 hxK']
    · change bwdVal (fwd x) = x.1
      simp only [bwdVal, fwd, fwdVal, ite_eq_right h]
  have hright : Function.RightInverse bwd fwd := by
    intro y
    apply Subtype.ext
    by_cases h : a' ≤ f y.1
    · have hfl := hbwd_flow y.1 y.2.1 h y.2.2
      have hge' : a' ≤ f (Φ (y.1, -(β * (f y.1 - a')))) := hfl.1.2.1
      have hyK' : y.1 ∈ K' := ⟨y.2.1, h, y.2.2⟩
      change fwdVal (bwd y) = y.1
      simp only [fwdVal, bwd, bwdVal, ite_eq_left h, ite_eq_left hge']
      rw [hfl.2, hlin_alg2 (f y.1)]
      have hs_nn : 0 ≤ β * (f y.1 - a') := mul_nonneg hβ_pos.le (sub_nonneg.mpr h)
      have hs_le : β * (f y.1 - a') ≤ b - a := by
        calc β * (f y.1 - a') ≤ β * (b - a') :=
              mul_le_mul_of_nonneg_left (sub_le_sub_right y.2.2 a') hβ_pos.le
          _ = b - a := div_mul_cancel₀ _ (sub_ne_zero.mpr (ha'_lt.trans hab).ne')
      have hg := hgroup y.1 hyK' (-(β * (f y.1 - a')))
        ⟨by linarith, by linarith⟩
        hfl.1 (β * (f y.1 - a'))
        ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
      rw [hg, neg_add_cancel, hΦ_zero y.1 hyK']
    · change fwdVal (bwd y) = y.1
      simp only [fwdVal, bwd, bwdVal, ite_eq_right h]
  have hfwd_cont : Continuous fwd := by
    refine Continuous.subtype_mk ?_ _
    have hf_cont : Continuous (fun x : {x : Euc n // x ∈ U ∧ f x ≤ a} => f x.1) :=
      hf.continuousOn.comp_continuous continuous_subtype_val (fun x => x.2.1)
    let A₁ : Set {x : Euc n // x ∈ U ∧ f x ≤ a} := {x | a' ≤ f x.1}
    let A₂ : Set {x : Euc n // x ∈ U ∧ f x ≤ a} := {x | f x.1 ≤ a'}
    have hA₁_closed : IsClosed A₁ := isClosed_le continuous_const hf_cont
    have hA₂_closed : IsClosed A₂ := isClosed_le hf_cont continuous_const
    have hA_union : A₁ ∪ A₂ = Set.univ := by
      ext x; simp only [A₁, A₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total a' (f x.1)
    refine continuousOn_univ.mp ?_
    rw [← hA_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA₁_closed hA₂_closed
    · have heq : Set.EqOn fwdVal (fun x => Φ (x.1, α * (f x.1 - a'))) A₁ := fun x hx => by
        have hx' : a' ≤ f x.1 := hx
        simp [fwdVal, hx']
      refine ContinuousOn.congr ?_ heq
      refine hΦ_cont.comp (continuous_subtype_val.continuousOn.prodMk
        (continuousOn_const.mul (hf_cont.continuousOn.sub continuousOn_const))) ?_
      intro x hx
      have hxK' : x.1 ∈ K' := ⟨x.2.1, hx, x.2.2.trans hab.le⟩
      have hs_nn : 0 ≤ α * (f x.1 - a') := mul_nonneg hα_pos.le (sub_nonneg.mpr hx)
      have hs_le : α * (f x.1 - a') ≤ b - a := by
        calc α * (f x.1 - a') ≤ α * (a - a') :=
              mul_le_mul_of_nonneg_left (sub_le_sub_right x.2.2 a') hα_pos.le
          _ = b - a := div_mul_cancel₀ _ (sub_ne_zero.mpr ha'_lt.ne')
      exact ⟨hK'R hxK', by linarith, by linarith⟩
    · have heq : Set.EqOn fwdVal (fun x => x.1) A₂ := by
        intro x hx
        by_cases h : a' ≤ f x.1
        · have hfeq : f x.1 = a' := le_antisymm hx h
          simp only [fwdVal, ite_eq_left h, hfeq, sub_self, mul_zero]
          exact hΦ_zero x.1 ⟨x.2.1, hfeq.ge, hfeq.le.trans ha'_le_b⟩
        · simp [fwdVal, h]
      exact continuous_subtype_val.continuousOn.congr heq
  have hbwd_cont : Continuous bwd := by
    refine Continuous.subtype_mk ?_ _
    have hf_cont : Continuous (fun y : {x : Euc n // x ∈ U ∧ f x ≤ b} => f y.1) :=
      hf.continuousOn.comp_continuous continuous_subtype_val (fun y => y.2.1)
    let B₁ : Set {x : Euc n // x ∈ U ∧ f x ≤ b} := {y | a' ≤ f y.1}
    let B₂ : Set {x : Euc n // x ∈ U ∧ f x ≤ b} := {y | f y.1 ≤ a'}
    have hB₁_closed : IsClosed B₁ := isClosed_le continuous_const hf_cont
    have hB₂_closed : IsClosed B₂ := isClosed_le hf_cont continuous_const
    have hB_union : B₁ ∪ B₂ = Set.univ := by
      ext y; simp only [B₁, B₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total a' (f y.1)
    refine continuousOn_univ.mp ?_
    rw [← hB_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hB₁_closed hB₂_closed
    · have heq : Set.EqOn bwdVal (fun y => Φ (y.1, -(β * (f y.1 - a')))) B₁ := fun y hy => by
        have hy' : a' ≤ f y.1 := hy
        simp [bwdVal, hy']
      refine ContinuousOn.congr ?_ heq
      refine hΦ_cont.comp (continuous_subtype_val.continuousOn.prodMk
        (continuousOn_const.mul (hf_cont.continuousOn.sub continuousOn_const)).neg) ?_
      intro y hy
      have hyK' : y.1 ∈ K' := ⟨y.2.1, hy, y.2.2⟩
      have hs_nn : 0 ≤ β * (f y.1 - a') := mul_nonneg hβ_pos.le (sub_nonneg.mpr hy)
      have hs_le : β * (f y.1 - a') ≤ b - a := by
        calc β * (f y.1 - a') ≤ β * (b - a') :=
              mul_le_mul_of_nonneg_left (sub_le_sub_right y.2.2 a') hβ_pos.le
          _ = b - a := div_mul_cancel₀ _ (sub_ne_zero.mpr (ha'_lt.trans hab).ne')
      exact ⟨hK'R hyK', by linarith, by linarith⟩
    · have heq : Set.EqOn bwdVal (fun y => y.1) B₂ := by
        intro y hy
        by_cases h : a' ≤ f y.1
        · have hfeq : f y.1 = a' := le_antisymm hy h
          simp only [bwdVal, ite_eq_left h, hfeq, sub_self, mul_zero, neg_zero]
          exact hΦ_zero y.1 ⟨y.2.1, hfeq.ge, hfeq.le.trans ha'_le_b⟩
        · simp [bwdVal, h]
      exact continuous_subtype_val.continuousOn.congr heq
  exact ⟨{
    toFun := fwd
    invFun := bwd
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hfwd_cont
    continuous_invFun := hbwd_cont }⟩

end MorseRegularInterval

end Poincare4DModern.DiffTop
