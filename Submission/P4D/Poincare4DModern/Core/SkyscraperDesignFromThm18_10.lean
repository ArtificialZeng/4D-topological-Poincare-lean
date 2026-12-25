import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.SkyscraperDesignFromTree
import Submission.P4D.Poincare4DModern.Core.KirbyTowerModel4D
import Submission.P4D.Poincare4DModern.Core.SkyscraperBinaryTree
import Submission.P4D.Poincare4DModern.Core.Smooth4DKirbyTowers

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR §§28.4–28.5 Two-Sided Uniform Endpoint Extension & Skyscraper Standardness Assembly

This module closes the remaining analytic-topological bridge between the finite-word skyscraper
design (`𝒟_{<∞}`, BKKPR §28.4.1) and the full compact design homeomorphism (`Ψ : Design_S ≃ₜ
Design_H`, BKKPR §28.4.2, Lemmas 28.14–28.15) feeding into `GeneralKirbySkyscraper` and Theorem 27.1:

1. **Part 1 — Two-Sided Symmetric Uniform Extension & Metric Oscillation Criterion**:
   - `uniformContinuous_of_vanishing_oscillation`: on any compact metric space `X` with dense subset
     `A`, a map `f : A → Y` into a metric space `Y` is `UniformContinuous` if (and only if) its
     oscillation on `A` vanishes at every point `x : X` (directly matching BKKPR Scholium 28.5
     ball-diameter decay `< 1/k → 0` and Cantor-interval width decay `1/3^|w| → 0`!).
   - `continuous_extend_of_uniformContinuous_dense`: extends any uniformly continuous map `f : A → Y`
     from a dense subset `A` of a metric space `X` into a compact metric space `Y` to a unique
     continuous map `F : X → Y` agreeing with `f` on `A`.
   - `homeomorph_of_dense_uniform_equiv`: **Two-Sided Symmetric Uniform Extension Theorem** —
     given compact metric spaces `X, Y`, dense subsets `A ⊆ X`, `B ⊆ Y`, and a bijection `e : A ≃ B`
     such that BOTH `e` and `e.symm` are uniformly continuous (or have vanishing oscillation), `e`
     extends uniquely to a full homeomorphism `F : X ≃ₜ Y`!
   - `homeomorph_mem_closed_iff_of_dense_inter`: if `F : X ≃ₜ Y` extends `e : A ≃ B`, `C_X ⊆ X`
     and `C_Y ⊆ Y` are closed with `C_X ∩ A` dense in `C_X` and `C_Y ∩ B` dense in `C_Y`, and
     `∀ a : A, (e a).1 ∈ C_Y ↔ a.1 ∈ C_X`, then `∀ x : X, F x ∈ C_Y ↔ x ∈ C_X`!

2. **Part 2 — `UniformFinWordDesign` & `BKKPR28_4_WordDesignAtlas.ofUniformFinEquiv`**:
   - Eliminates manual construction of `psiInf : (Design_S \ D_fin) → Hdata.Design_H`, continuity
     across `D_inf`, bijectivity on `D_inf`, boundary compatibility on `D_inf`, and gap⁺
     compatibility on `D_inf`: all five follow automatically by Part 1 from the finite-word
     bijection `e_fin : D_fin ≃ D_fin_H` and vanishing oscillation!
   - `BKKPR28_4_WordDesignAtlas.ofUniformFinEquiv` and
     `BKKPR28_4_WordDesignAtlas.ofVanishingOscillationFinEquiv`.

3. **Part 3 — End-to-End `GeneralKirbySkyscraper` & Theorem 27.1 from Separated RBCs + Uniform
   Finite-Word Design + Prop. 26.7**:
   - `generalKirbySkyscraper_of_separated_rbcs_and_uniformFinDesign`
   - `skyscraper_isStandard_of_separated_rbcs_and_uniformFinDesign`
   - Concrete non-vacuity sanity theorem on `StandardHandleH = D² × D²`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open scoped Topology unitInterval
open Poincare4DModern.Decomposition

/-! ## Part 1 — Two-Sided Symmetric Uniform Extension & Metric Oscillation Criterion -/

section UniformDenseExtension

/-- **Lebesgue-Number Uniform Continuity from Vanishing Oscillation (BKKPR §28.4.2)**:
On a compact metric space `X` with subset `A : Set X`, if a map `f : A → Y` into a metric space `Y`
has vanishing oscillation at every point `x : X`, then `f` is `UniformContinuous` on `A`! -/
theorem uniformContinuous_of_vanishing_oscillation
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {A : Set X} {f : A → Y}
    (hosc : ∀ (x : X) (ε : ℝ), 0 < ε → ∃ δ > 0,
      ∀ a₁ a₂ : A, dist a₁.1 x < δ → dist a₂.1 x < δ → dist (f a₁) (f a₂) < ε) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  choose δ hδ_pos hδ_osc using fun x : X => hosc x ε hε
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x (δ x / 2) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hδ_pos x))⟩
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => Metric.ball x (δ x / 2)) (fun _ => Metric.isOpen_ball) hcov
  by_cases hs_ne : s.Nonempty
  · let ρ : ℝ := s.inf' hs_ne (fun x => δ x / 2)
    have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hs_ne).mpr fun x _ => half_pos (hδ_pos x)
    refine ⟨ρ, hρ_pos, fun a₁ a₂ ha => ?_⟩
    have ha₁_cov : a₁.1 ∈ ⋃ x ∈ s, Metric.ball x (δ x / 2) := hs_cov (Set.mem_univ a₁.1)
    rcases Set.mem_iUnion₂.mp ha₁_cov with ⟨x, hx_s, ha₁_ball⟩
    have hρ_le : ρ ≤ δ x / 2 := Finset.inf'_le (fun z => δ z / 2) hx_s
    have h1 : dist a₁.1 x < δ x := lt_trans (Metric.mem_ball.mp ha₁_ball) (half_lt_self (hδ_pos x))
    have h2 : dist a₂.1 x < δ x := by
      have ha' : dist a₂.1 a₁.1 < ρ := by
        rw [dist_comm]
        exact ha
      calc dist a₂.1 x ≤ dist a₂.1 a₁.1 + dist a₁.1 x := dist_triangle _ _ _
        _ < ρ + δ x / 2 := add_lt_add ha' (Metric.mem_ball.mp ha₁_ball)
        _ ≤ δ x / 2 + δ x / 2 := by linarith
        _ = δ x := add_halves (δ x)
    exact hδ_osc x a₁ a₂ h1 h2
  · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
    refine ⟨1, zero_lt_one, fun a₁ _ _ => ?_⟩
    have ha₁_cov : a₁.1 ∈ ⋃ x ∈ s, Metric.ball x (δ x / 2) := hs_cov (Set.mem_univ a₁.1)
    simp [hs_ne] at ha₁_cov

/-- **Unique Continuous Extension of a Uniformly Continuous Map from a Dense Subset**:
Given a metric space `X`, a dense subset `A : Set X` (`closure A = Set.univ`), a compact metric
space `Y`, and a uniformly continuous map `f : A → Y`, there exists a unique continuous map
`F : X → Y` such that `∀ a : A, F a.1 = f a`! -/
theorem exists_unique_continuous_extend_of_uniformContinuous_dense
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace Y]
    {A : Set X} (hA_dense : closure A = Set.univ)
    {f : A → Y} (hf_uc : UniformContinuous f) :
    ∃! F : X → Y, Continuous F ∧ ∀ a : A, F a.1 = f a := by
  have hmemA : ∀ (x : X) (r : ℝ), 0 < r → ∃ a : A, dist a.1 x < r := by
    intro x r hr
    have hx : x ∈ closure A := hA_dense.symm ▸ Set.mem_univ x
    obtain ⟨z, hzA, hzx⟩ := Metric.mem_closure_iff.mp hx r hr
    exact ⟨⟨z, hzA⟩, by rwa [dist_comm]⟩
  have hlim : ∀ x : X, ∃ y : Y, ∀ ε > 0, ∃ δ > 0, ∀ a : A, dist a.1 x < δ → dist (f a) y < ε := by
    intro x
    choose seq hseq using fun n : ℕ => hmemA x (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨y, -, φ, hφ_mono, hφ_tend⟩ :=
      isCompact_univ.tendsto_subseq (fun n : ℕ => Set.mem_univ (f (seq n)))
    refine ⟨y, fun ε hε => ?_⟩
    obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.mp hf_uc (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hφ_tend (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hδ₁)
    let k : ℕ := max N₁ N₂
    have hk1 : N₁ ≤ k := le_max_left _ _
    have hk2 : N₂ ≤ φ k := le_trans (le_max_right _ _) (hφ_mono.id_le k)
    have hseq_k : dist (seq (φ k)).1 x < δ₁ / 2 := by
      have h1 : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hk2 1
      exact lt_of_lt_of_le (hseq (φ k)) (le_trans h1 (le_of_lt hN₂))
    have hfy_k : dist (f (seq (φ k))) y < ε / 2 := hN₁ k hk1
    refine ⟨δ₁ / 2, half_pos hδ₁, fun a ha => ?_⟩
    have ha_seq : dist a (seq (φ k)) < δ₁ := by
      change dist a.1 (seq (φ k)).1 < δ₁
      calc dist a.1 (seq (φ k)).1
          ≤ dist a.1 x + dist x (seq (φ k)).1 := dist_triangle _ _ _
        _ = dist a.1 x + dist (seq (φ k)).1 x := by rw [dist_comm x]
        _ < δ₁ / 2 + δ₁ / 2 := add_lt_add ha hseq_k
        _ = δ₁ := add_halves δ₁
    calc dist (f a) y
        ≤ dist (f a) (f (seq (φ k))) + dist (f (seq (φ k))) y := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (huc ha_seq) hfy_k
      _ = ε := add_halves ε
  choose F hF_spec using hlim
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ, hδ, hFx⟩ := hF_spec x (ε / 2) (half_pos hε)
    refine ⟨δ / 2, half_pos hδ, fun x' hx' => ?_⟩
    obtain ⟨δ', hδ', hFx'⟩ := hF_spec x' (ε / 2) (half_pos hε)
    obtain ⟨a, ha⟩ := hmemA x' (min (δ / 2) δ') (lt_min (half_pos hδ) hδ')
    have ha_x' : dist a.1 x' < δ' := lt_of_lt_of_le ha (min_le_right _ _)
    have ha_x : dist a.1 x < δ := by
      calc dist a.1 x ≤ dist a.1 x' + dist x' x := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add (lt_of_lt_of_le ha (min_le_left _ _)) hx'
        _ = δ := add_halves δ
    calc dist (F x') (F x)
        ≤ dist (F x') (f a) + dist (f a) (F x) := dist_triangle _ _ _
      _ = dist (f a) (F x') + dist (f a) (F x) := by rw [dist_comm (F x')]
      _ < ε / 2 + ε / 2 := add_lt_add (hFx' a ha_x') (hFx a ha_x)
      _ = ε := add_halves ε
  have hF_eq : ∀ a : A, F a.1 = f a := by
    intro a
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨δ, hδ, hFa⟩ := hF_spec a.1 ε hε
    rw [dist_comm]
    exact le_of_lt (hFa a (by simpa [dist_self] using hδ))
  refine ⟨F, ⟨hF_cont, hF_eq⟩, ?_⟩
  intro G ⟨hG_cont, hG_eq⟩
  have hdenseA : Dense A := dense_iff_closure_eq.mpr hA_dense
  exact hG_cont.ext_on hdenseA hF_cont fun x hx => (hG_eq ⟨x, hx⟩).trans (hF_eq ⟨x, hx⟩).symm

/-- **Two-Sided Symmetric Uniform Extension Theorem (BKKPR §28.4.2)**:
Given compact metric spaces `X` and `Y`, dense subsets `A ⊆ X` (`closure A = Set.univ`) and
`B ⊆ Y` (`closure B = Set.univ`), and a bijection `e : A ≃ B` such that BOTH `e : A → B` AND
`e.symm : B → A` are uniformly continuous, `e` extends uniquely to a homeomorphism `F : X ≃ₜ Y`
satisfying `∀ a : A, F a.1 = (e a).1` and `∀ b : B, F.symm b.1 = (e.symm b).1`! -/
def homeomorph_of_dense_uniform_equiv
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {A : Set X} {B : Set Y}
    (hA_dense : closure A = Set.univ) (hB_dense : closure B = Set.univ)
    (e : A ≃ B)
    (he_uc : UniformContinuous (fun a : A => (e a).1))
    (hsymm_uc : UniformContinuous (fun b : B => (e.symm b).1)) :
    { F : X ≃ₜ Y // (∀ a : A, F a.1 = (e a).1) ∧ (∀ b : B, F.symm b.1 = (e.symm b).1) } := by
  classical
  have hF_ex := exists_unique_continuous_extend_of_uniformContinuous_dense hA_dense he_uc
  have hG_ex := exists_unique_continuous_extend_of_uniformContinuous_dense hB_dense hsymm_uc
  let F : X → Y := hF_ex.choose
  let G : Y → X := hG_ex.choose
  have hF_cont : Continuous F := hF_ex.choose_spec.1.1
  have hF_eq : ∀ a : A, F a.1 = (e a).1 := hF_ex.choose_spec.1.2
  have hG_cont : Continuous G := hG_ex.choose_spec.1.1
  have hG_eq : ∀ b : B, G b.1 = (e.symm b).1 := hG_ex.choose_spec.1.2
  have hGF : ∀ x : X, G (F x) = x := by
    have hEq : G ∘ F = id :=
      (hG_cont.comp hF_cont).ext_on (dense_iff_closure_eq.mpr hA_dense) continuous_id fun x hx => by
        change G (F x) = x
        rw [hF_eq ⟨x, hx⟩, hG_eq (e ⟨x, hx⟩), e.symm_apply_apply]
    intro x
    exact congrFun hEq x
  have hFG : ∀ y : Y, F (G y) = y := by
    have hEq : F ∘ G = id :=
      (hF_cont.comp hG_cont).ext_on (dense_iff_closure_eq.mpr hB_dense) continuous_id fun y hy => by
        change F (G y) = y
        rw [hG_eq ⟨y, hy⟩, hF_eq (e.symm ⟨y, hy⟩), e.apply_symm_apply]
    intro y
    exact congrFun hEq y
  let Φ : X ≃ₜ Y :=
    { toFun := F
      invFun := G
      left_inv := hGF
      right_inv := hFG
      continuous_toFun := hF_cont
      continuous_invFun := hG_cont }
  exact ⟨Φ, hF_eq, hG_eq⟩

/-- **Two-Sided Oscillation Extension Corollary (BKKPR §28.4.2 + Scholium 28.5)**:
Direct metric-oscillation form of `homeomorph_of_dense_uniform_equiv`: to extend a finite-word
bijection `e : A ≃ B` between dense subsets of compact metric spaces `X` and `Y` to a full
homeomorphism `X ≃ₜ Y`, it suffices to check vanishing oscillation of `e` at every point of `X`
and vanishing oscillation of `e.symm` at every point of `Y`! -/
def homeomorph_of_dense_oscillation_equiv
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {A : Set X} {B : Set Y}
    (hA_dense : closure A = Set.univ) (hB_dense : closure B = Set.univ)
    (e : A ≃ B)
    (hosc_fwd : ∀ (x : X) (ε : ℝ), 0 < ε → ∃ δ > 0,
      ∀ a₁ a₂ : A, dist a₁.1 x < δ → dist a₂.1 x < δ → dist (e a₁).1 (e a₂).1 < ε)
    (hosc_inv : ∀ (y : Y) (ε : ℝ), 0 < ε → ∃ δ > 0,
      ∀ b₁ b₂ : B, dist b₁.1 y < δ → dist b₂.1 y < δ → dist (e.symm b₁).1 (e.symm b₂).1 < ε) :
    { F : X ≃ₜ Y // (∀ a : A, F a.1 = (e a).1) ∧ (∀ b : B, F.symm b.1 = (e.symm b).1) } :=
  homeomorph_of_dense_uniform_equiv hA_dense hB_dense e
    (uniformContinuous_of_vanishing_oscillation hosc_fwd)
    (uniformContinuous_of_vanishing_oscillation hosc_inv)

/-- **Dense Closed-Set Compatibility Transfer Across a Homeomorphism**:
If `F : X ≃ₜ Y` extends `e : A ≃ B`, `C_X ⊆ X` and `C_Y ⊆ Y` are closed sets such that `C_X ∩ A` is
dense in `C_X` (`closure (C_X ∩ A) = C_X`) and `C_Y ∩ B` is dense in `C_Y`
(`closure (C_Y ∩ B) = C_Y`), and `∀ a : A, (e a).1 ∈ C_Y ↔ a.1 ∈ C_X`, then `F '' C_X = C_Y`, i.e.
`∀ x : X, F x ∈ C_Y ↔ x ∈ C_X`! -/
theorem homeomorph_mem_closed_iff_of_dense_inter
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ B)
    (F : X ≃ₜ Y) (hF_eq : ∀ a : A, F a.1 = (e a).1)
    {C_X : Set X} {C_Y : Set Y}
    (hCX_dense : closure (C_X ∩ A) = C_X)
    (hCY_dense : closure (C_Y ∩ B) = C_Y)
    (hcompat : ∀ a : A, (e a).1 ∈ C_Y ↔ a.1 ∈ C_X) :
    ∀ x : X, F x ∈ C_Y ↔ x ∈ C_X := by
  have himg_inter : F '' (C_X ∩ A) = C_Y ∩ B := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxC, hxA⟩, rfl⟩
      rw [hF_eq ⟨x, hxA⟩]
      exact ⟨(hcompat ⟨x, hxA⟩).mpr hxC, (e ⟨x, hxA⟩).2⟩
    · rintro ⟨hyC, hyB⟩
      let a : A := e.symm ⟨y, hyB⟩
      have hea : (e a).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hyB⟩)
      have haC : a.1 ∈ C_X := (hcompat a).mp (hea.symm ▸ hyC)
      exact ⟨a.1, ⟨haC, a.2⟩, (hF_eq a).trans hea⟩
  have himg : F '' C_X = C_Y := by
    rw [← hCX_dense, F.image_closure, himg_inter, hCY_dense]
  intro x
  constructor
  · intro hFx
    rw [← himg] at hFx
    rcases hFx with ⟨x', hx'C, hEq⟩
    exact F.injective hEq ▸ hx'C
  · intro hx
    rw [← himg]
    exact ⟨x, hx, rfl⟩

/-- Special case of `homeomorph_mem_closed_iff_of_dense_inter` when `C_X ⊆ A` and `C_Y ⊆ B`
(e.g. every finite-word gap⁺ intersection `gapPlus idx ∩ Design_S ⊆ D_fin` and
`Hdata.hole idx ∩ Design_H ⊆ D_fin_H`!). -/
theorem homeomorph_mem_closed_iff_of_subset_dense
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ B)
    (F : X ≃ₜ Y) (hF_eq : ∀ a : A, F a.1 = (e a).1)
    {C_X : Set X} {C_Y : Set Y}
    (hCX_closed : IsClosed C_X) (hCY_closed : IsClosed C_Y)
    (hCX_sub : C_X ⊆ A) (hCY_sub : C_Y ⊆ B)
    (hcompat : ∀ a : A, (e a).1 ∈ C_Y ↔ a.1 ∈ C_X) :
    ∀ x : X, F x ∈ C_Y ↔ x ∈ C_X :=
  homeomorph_mem_closed_iff_of_dense_inter e F hF_eq
    (by rw [Set.inter_eq_left.mpr hCX_sub, hCX_closed.closure_eq])
    (by rw [Set.inter_eq_left.mpr hCY_sub, hCY_closed.closure_eq])
    hcompat

end UniformDenseExtension

/-! ## Part 2 — `UniformFinWordDesign` & `BKKPR28_4_WordDesignAtlas.ofUniformFinEquiv` -/

section UniformFinWordDesignSection

/-- **BKKPR §§28.4.1–28.4.2 Finite-Word Uniform Design Data**:
Specifies ONLY the finite-word bijection `e_fin : D_fin ≃ D_fin_H` between dense finite-word
sub-designs `D_fin ⊆ Design_S` and `D_fin_H ⊆ Hdata.Design_H`, together with two-sided uniform
continuity (or vanishing oscillation at endpoints), finite-word collar chart compatibility `Ψ_w`,
and dense boundary/attaching-collar compatibility.
All infinite-word / endpoint data (`psiInf`, continuity, bijectivity, boundary & gap⁺ compatibility
across `D_inf = Design_S \ D_fin`) are constructed automatically! -/
structure UniformFinWordDesign
    (S : Type*) [tS : TopologicalSpace S] [CompactSpace S] [T2Space S]
    (bdryS attachingBdryS : Set S)
    (attachingHomeo : attachingRegion ≃ₜ attachingBdryS)
    (collarMinusS : attachingBdryS → I → S)
    (branch : FinWord → ℕ)
    (Hdata : StandardHandleRBCData (HoleIndex branch)) where
  /-- Metric inducing `tS`. -/
  metric : MetricSpace S
  metric_top_eq : metric.toUniformSpace.toTopologicalSpace = tS
  /-- Closed design subset `Design_S ⊆ S`. -/
  Design_S : Set S
  isClosed_Design_S : IsClosed Design_S
  bdryS_subset_Design_S : bdryS ⊆ Design_S
  attachingCollarS_subset_Design_S : Set.range (Function.uncurry collarMinusS) ⊆ Design_S
  /-- Dense finite-word sub-designs `D_fin ⊆ Design_S` and `D_fin_H ⊆ Hdata.Design_H`. -/
  D_fin : Set S
  D_fin_subset_Design_S : D_fin ⊆ Design_S
  closure_D_fin : closure D_fin = Design_S
  D_fin_H : Set StandardHandleH
  D_fin_H_subset_Design_H : D_fin_H ⊆ Hdata.Design_H
  closure_D_fin_H : closure D_fin_H = Hdata.Design_H
  /-- Finite-word vertical-boundary slice domains, collars, and slice maps. -/
  wordDom : FinWord → Set S
  wordCollar : ∀ w : FinWord, wordDom w → I → S
  wordCollar_mem_D_fin : ∀ (w : FinWord) (x : wordDom w) (t : I), wordCollar w x t ∈ D_fin
  wordSliceMap : ∀ w : FinWord, wordDom w → SolidTorus
  /-- Finite-word design bijection `e_fin : D_fin ≃ D_fin_H`. -/
  e_fin : D_fin ≃ D_fin_H
  /-- Two-sided uniform continuity (with respect to `metric`). -/
  e_fin_uniformContinuous :
    ∀ ε > 0, ∃ δ > 0, ∀ a₁ a₂ : D_fin,
      @dist S metric.toDist a₁.1 a₂.1 < δ → dist (e_fin a₁).1 (e_fin a₂).1 < ε
  e_fin_symm_uniformContinuous :
    ∀ ε > 0, ∃ δ > 0, ∀ b₁ b₂ : D_fin_H,
      dist b₁.1 b₂.1 < δ → @dist S metric.toDist (e_fin.symm b₁).1 (e_fin.symm b₂).1 < ε
  /-- Finite-word chart identity `e_fin(c_w(x, t)) = wordDesignPoint w (ψ_w x) t`. -/
  e_fin_wordChart : ∀ (w : FinWord) (x : wordDom w) (t : I),
    (e_fin ⟨wordCollar w x t, wordCollar_mem_D_fin w x t⟩).1 =
      wordDesignPoint w (wordSliceMap w x) t
  /-- Dense boundary compatibility on `D_fin` / `D_fin_H`. -/
  closure_bdryS_inter_D_fin : closure (bdryS ∩ D_fin) = bdryS
  closure_handleBoundary_inter_D_fin_H : closure (HandleBoundary ∩ D_fin_H) = HandleBoundary
  e_fin_mem_handleBoundary_iff : ∀ a : D_fin, (e_fin a).1 ∈ HandleBoundary ↔ a.1 ∈ bdryS
  /-- Attaching collar compatibility on `D_fin` (the attaching collar lies inside the level-0
  base collar `D_fin`). -/
  attachingCollarS_subset_D_fin : Set.range (Function.uncurry collarMinusS) ⊆ D_fin
  e_fin_collarMinus : ∀ (p : attachingRegion) (t : I),
    (e_fin ⟨collarMinusS (attachingHomeo p) t,
      attachingCollarS_subset_D_fin ⟨(attachingHomeo p, t), rfl⟩⟩).1 =
      collarMinus (attachingRegionEquivH p) t

namespace UniformFinWordDesign

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  {bdryS attachingBdryS : Set S}
  {attachingHomeo : attachingRegion ≃ₜ attachingBdryS}
  {collarMinusS : attachingBdryS → I → S}
  {branch : FinWord → ℕ}
  {Hdata : StandardHandleRBCData (HoleIndex branch)}

/-- Internal subtype dense subset `{x : Design_S | x.1 ∈ D_fin}` of `Design_S`. -/
private def subD_fin
    (U : UniformFinWordDesign S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata) :
    Set U.Design_S :=
  {x : U.Design_S | x.1 ∈ U.D_fin}

/-- Internal subtype dense subset `{y : Hdata.Design_H | y.1 ∈ D_fin_H}` of `Hdata.Design_H`. -/
private def subD_fin_H
    (U : UniformFinWordDesign S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata) :
    Set Hdata.Design_H :=
  {y : Hdata.Design_H | y.1 ∈ U.D_fin_H}

private lemma closure_subD_fin
    (U : UniformFinWordDesign S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata) :
    closure U.subD_fin = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [Topology.IsInducing.subtypeVal'.closure_eq_preimage_closure_image]
  have himg : ((↑) : U.Design_S → S) '' U.subD_fin = U.D_fin := by
    ext s
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hs; exact ⟨⟨s, U.D_fin_subset_Design_S hs⟩, hs, rfl⟩
  rw [himg, U.closure_D_fin]
  exact x.2

private lemma closure_subD_fin_H
    (U : UniformFinWordDesign S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata) :
    closure U.subD_fin_H = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  rw [Topology.IsInducing.subtypeVal'.closure_eq_preimage_closure_image]
  have himg : ((↑) : Hdata.Design_H → StandardHandleH) '' U.subD_fin_H = U.D_fin_H := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hq; exact ⟨⟨q, U.D_fin_H_subset_Design_H hq⟩, hq, rfl⟩
  rw [himg, U.closure_D_fin_H]
  exact y.2

/-- Subtype equivalence `U.subD_fin ≃ U.subD_fin_H` induced by `U.e_fin`. -/
private def subEquiv
    (U : UniformFinWordDesign S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata) :
    U.subD_fin ≃ U.subD_fin_H where
  toFun a := ⟨⟨(U.e_fin ⟨a.1.1, a.2⟩).1, U.D_fin_H_subset_Design_H (U.e_fin ⟨a.1.1, a.2⟩).2⟩,
    (U.e_fin ⟨a.1.1, a.2⟩).2⟩
  invFun b := ⟨⟨(U.e_fin.symm ⟨b.1.1, b.2⟩).1, U.D_fin_subset_Design_S (U.e_fin.symm ⟨b.1.1, b.2⟩).2⟩,
    (U.e_fin.symm ⟨b.1.1, b.2⟩).2⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    change (U.e_fin.symm (U.e_fin ⟨a.1.1, a.2⟩)).1 = a.1.1
    rw [U.e_fin.symm_apply_apply]
  right_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    change (U.e_fin (U.e_fin.symm ⟨b.1.1, b.2⟩)).1 = b.1.1
    rw [U.e_fin.apply_symm_apply]

/-- **Extended Compact Design Homeomorphism `Ψ : U.Design_S ≃ₜ Hdata.Design_H`**
obtained unconditionally via `homeomorph_of_dense_uniform_equiv`! -/
def extendedHomeo
    (U : UniformFinWordDesign S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata) :
    U.Design_S ≃ₜ Hdata.Design_H :=
  letI : MetricSpace S := U.metric.replaceTopology U.metric_top_eq.symm
  letI : CompactSpace U.Design_S := isCompact_iff_compactSpace.mp U.isClosed_Design_S.isCompact
  letI : CompactSpace Hdata.Design_H :=
    isCompact_iff_compactSpace.mp Hdata.isClosed_Design_H.isCompact
  have hfwd_uc : UniformContinuous (fun a : U.subD_fin => (U.subEquiv a).1) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := U.e_fin_uniformContinuous ε hε
    exact ⟨δ, hδ, fun a₁ a₂ ha => huc ⟨a₁.1.1, a₁.2⟩ ⟨a₂.1.1, a₂.2⟩ ha⟩
  have hinv_uc : UniformContinuous (fun b : U.subD_fin_H => (U.subEquiv.symm b).1) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := U.e_fin_symm_uniformContinuous ε hε
    exact ⟨δ, hδ, fun b₁ b₂ hb => huc ⟨b₁.1.1, b₁.2⟩ ⟨b₂.1.1, b₂.2⟩ hb⟩
  (homeomorph_of_dense_uniform_equiv U.closure_subD_fin U.closure_subD_fin_H
    U.subEquiv hfwd_uc hinv_uc).1

lemma extendedHomeo_apply_fin
    (U : UniformFinWordDesign S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata)
    (a : U.D_fin) :
    (U.extendedHomeo ⟨a.1, U.D_fin_subset_Design_S a.2⟩).1 = (U.e_fin a).1 := by
  let _ : MetricSpace S := U.metric.replaceTopology U.metric_top_eq.symm
  let _ : CompactSpace U.Design_S := isCompact_iff_compactSpace.mp U.isClosed_Design_S.isCompact
  let _ : CompactSpace Hdata.Design_H :=
    isCompact_iff_compactSpace.mp Hdata.isClosed_Design_H.isCompact
  have hfwd_uc : UniformContinuous (fun x : U.subD_fin => (U.subEquiv x).1) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := U.e_fin_uniformContinuous ε hε
    exact ⟨δ, hδ, fun a₁ a₂ ha => huc ⟨a₁.1.1, a₁.2⟩ ⟨a₂.1.1, a₂.2⟩ ha⟩
  have hinv_uc : UniformContinuous (fun y : U.subD_fin_H => (U.subEquiv.symm y).1) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := U.e_fin_symm_uniformContinuous ε hε
    exact ⟨δ, hδ, fun b₁ b₂ hb => huc ⟨b₁.1.1, b₁.2⟩ ⟨b₂.1.1, b₂.2⟩ hb⟩
  have hspec := (homeomorph_of_dense_uniform_equiv U.closure_subD_fin U.closure_subD_fin_H
    U.subEquiv hfwd_uc hinv_uc).2.1 ⟨⟨a.1, U.D_fin_subset_Design_S a.2⟩, a.2⟩
  exact congrArg Subtype.val hspec

/-- **Automatic Dense Subset Transfer for `U.extendedHomeo`**:
Any pair of subsets `C_S ⊆ S`, `C_H ⊆ StandardHandleH` whose traces in `U.D_fin` / `U.D_fin_H` are
dense in `C_S ∩ U.Design_S` and `C_H ∩ Hdata.Design_H` and matched by `U.e_fin` are automatically
matched across ALL of `U.Design_S` (including all infinite-word endpoints `D_inf`)! -/
theorem extendedHomeo_mem_iff_of_dense_fin
    (U : UniformFinWordDesign S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata)
    {C_S : Set S} {C_H : Set StandardHandleH}
    (hCS_dense : closure (C_S ∩ U.D_fin) = C_S ∩ U.Design_S)
    (hCH_dense : closure (C_H ∩ U.D_fin_H) = C_H ∩ Hdata.Design_H)
    (hcompat : ∀ a : U.D_fin, (U.e_fin a).1 ∈ C_H ↔ a.1 ∈ C_S) :
    ∀ x : U.Design_S, (U.extendedHomeo x).1 ∈ C_H ↔ x.1 ∈ C_S := by
  let subCS : Set U.Design_S := {x : U.Design_S | x.1 ∈ C_S}
  let subCH : Set Hdata.Design_H := {y : Hdata.Design_H | y.1 ∈ C_H}
  have hsubCS_dense : closure (subCS ∩ U.subD_fin) = subCS := by
    ext x
    rw [Topology.IsInducing.subtypeVal'.closure_eq_preimage_closure_image]
    have himg : ((↑) : U.Design_S → S) '' (subCS ∩ U.subD_fin) = C_S ∩ U.D_fin := by
      ext s
      constructor
      · rintro ⟨z, ⟨hzC, hzD⟩, rfl⟩; exact ⟨hzC, hzD⟩
      · rintro ⟨hsC, hsD⟩; exact ⟨⟨s, U.D_fin_subset_Design_S hsD⟩, ⟨hsC, hsD⟩, rfl⟩
    rw [himg, hCS_dense]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.2⟩⟩
  have hsubCH_dense : closure (subCH ∩ U.subD_fin_H) = subCH := by
    ext y
    rw [Topology.IsInducing.subtypeVal'.closure_eq_preimage_closure_image]
    have himg : ((↑) : Hdata.Design_H → StandardHandleH) '' (subCH ∩ U.subD_fin_H) =
        C_H ∩ U.D_fin_H := by
      ext q
      constructor
      · rintro ⟨z, ⟨hzC, hzD⟩, rfl⟩; exact ⟨hzC, hzD⟩
      · rintro ⟨hqC, hqD⟩; exact ⟨⟨q, U.D_fin_H_subset_Design_H hqD⟩, ⟨hqC, hqD⟩, rfl⟩
    rw [himg, hCH_dense]
    exact ⟨fun hy => hy.1, fun hy => ⟨hy, y.2⟩⟩
  have hF_eq : ∀ a : U.subD_fin, U.extendedHomeo a.1 = (U.subEquiv a).1 := fun a =>
    Subtype.ext (U.extendedHomeo_apply_fin ⟨a.1.1, a.2⟩)
  have hsub_compat : ∀ a : U.subD_fin, (U.subEquiv a).1 ∈ subCH ↔ a.1 ∈ subCS :=
    fun a => hcompat ⟨a.1.1, a.2⟩
  exact homeomorph_mem_closed_iff_of_dense_inter U.subEquiv U.extendedHomeo hF_eq
    hsubCS_dense hsubCH_dense hsub_compat

/-- **Automatic Gap⁺ Compatibility When Gaps⁺ Meet `Design_S` Inside `D_fin`**:
If `gapPlus idx` is closed in `S`, `gapPlus idx ∩ Design_S ⊆ D_fin`, `Hdata.hole idx ∩ Design_H ⊆
D_fin_H`, and `e_fin` matches `gapPlus idx` with `Hdata.hole idx` on `D_fin`, then
`U.extendedHomeo` matches them on ALL of `Design_S`! -/
theorem extendedHomeo_gapPlus_compat_of_subset_fin
    (U : UniformFinWordDesign S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata)
    (gapPlus : HoleIndex branch → Set S)
    (gapPlus_closed : ∀ idx, IsClosed (gapPlus idx))
    (hgap_fin : ∀ idx, gapPlus idx ∩ U.Design_S ⊆ U.D_fin)
    (hhole_fin : ∀ idx, Hdata.hole idx ∩ Hdata.Design_H ⊆ U.D_fin_H)
    (hcompat_fin : ∀ (a : U.D_fin) (idx : HoleIndex branch),
      a.1 ∈ gapPlus idx ↔ (U.e_fin a).1 ∈ Hdata.hole idx) :
    ∀ (x : U.Design_S) (idx : HoleIndex branch),
      x.1 ∈ gapPlus idx ↔ (U.extendedHomeo x).1 ∈ Hdata.hole idx := by
  intro x idx
  have hCS_eq : gapPlus idx ∩ U.D_fin = gapPlus idx ∩ U.Design_S := by
    apply Set.Subset.antisymm
    · exact Set.inter_subset_inter_right _ U.D_fin_subset_Design_S
    · exact Set.subset_inter Set.inter_subset_left (hgap_fin idx)
  have hCH_eq : Hdata.hole idx ∩ U.D_fin_H = Hdata.hole idx ∩ Hdata.Design_H := by
    apply Set.Subset.antisymm
    · exact Set.inter_subset_inter_right _ U.D_fin_H_subset_Design_H
    · exact Set.subset_inter Set.inter_subset_left (hhole_fin idx)
  have hhole_closed : IsClosed (Hdata.hole idx) :=
    (Hdata.H_plus_rbc (Hdata.hole idx)
      (Hdata.H_plus_elements_eq.symm ▸ ⟨idx, rfl⟩)).isCompact.isClosed
  have hCS_dense : closure (gapPlus idx ∩ U.D_fin) = gapPlus idx ∩ U.Design_S := by
    rw [hCS_eq, ((gapPlus_closed idx).inter U.isClosed_Design_S).closure_eq]
  have hCH_dense : closure (Hdata.hole idx ∩ U.D_fin_H) = Hdata.hole idx ∩ Hdata.Design_H := by
    rw [hCH_eq, (hhole_closed.inter Hdata.isClosed_Design_H).closure_eq]
  exact (U.extendedHomeo_mem_iff_of_dense_fin hCS_dense hCH_dense
    (fun a => (hcompat_fin a idx).symm) x).symm

/-- **Unconditional `BKKPR28_4_WordDesignAtlas` from `UniformFinWordDesign` (BKKPR §28.4.2)**:
Automatically discharges `PsiFun_continuous`, `PsiFun_bijective`, `PsiFun_wordChart`,
`PsiFun_mem_handleBoundary_iff`, and `PsiFun_collarMinus`! -/
def toWordDesignAtlas
    (U : UniformFinWordDesign S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata) :
    BKKPR28_4_WordDesignAtlas S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata where
  Design_S := U.Design_S
  isClosed_Design_S := U.isClosed_Design_S
  bdryS_subset_Design_S := U.bdryS_subset_Design_S
  attachingCollarS_subset_Design_S := U.attachingCollarS_subset_Design_S
  D_fin := U.D_fin
  D_fin_subset_Design_S := U.D_fin_subset_Design_S
  closure_D_fin := U.closure_D_fin
  wordDom := U.wordDom
  wordCollar := U.wordCollar
  wordCollar_mem_D_fin := U.wordCollar_mem_D_fin
  wordSliceMap := U.wordSliceMap
  PsiFun := U.extendedHomeo
  PsiFun_continuous := U.extendedHomeo.continuous
  PsiFun_bijective := U.extendedHomeo.bijective
  PsiFun_wordChart := fun w x t => by
    rw [U.extendedHomeo_apply_fin ⟨U.wordCollar w x t, U.wordCollar_mem_D_fin w x t⟩]
    exact U.e_fin_wordChart w x t
  PsiFun_mem_handleBoundary_iff := by
    have hCS_dense : closure (bdryS ∩ U.D_fin) = bdryS ∩ U.Design_S := by
      rw [U.closure_bdryS_inter_D_fin, Set.inter_eq_left.mpr U.bdryS_subset_Design_S]
    have hCH_dense : closure (HandleBoundary ∩ U.D_fin_H) = HandleBoundary ∩ Hdata.Design_H := by
      rw [U.closure_handleBoundary_inter_D_fin_H,
        Set.inter_eq_left.mpr Hdata.handleBoundary_subset_Design_H]
    exact U.extendedHomeo_mem_iff_of_dense_fin hCS_dense hCH_dense U.e_fin_mem_handleBoundary_iff
  PsiFun_collarMinus := fun p t => by
    have hmem : collarMinusS (attachingHomeo p) t ∈ U.D_fin :=
      U.attachingCollarS_subset_D_fin ⟨(attachingHomeo p, t), rfl⟩
    rw [U.extendedHomeo_apply_fin ⟨collarMinusS (attachingHomeo p) t, hmem⟩]
    exact U.e_fin_collarMinus p t

@[simp] lemma toWordDesignAtlas_PsiFun
    (U : UniformFinWordDesign S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata)
    (x : U.Design_S) :
    U.toWordDesignAtlas.PsiFun x = U.extendedHomeo x := rfl

end UniformFinWordDesign

/-- **Oscillation-Based Constructor for `UniformFinWordDesign`**:
Replaces `e_fin_uniformContinuous` and `e_fin_symm_uniformContinuous` by pointwise vanishing
oscillation at every point of `S` and `StandardHandleH`! -/
def UniformFinWordDesign.ofVanishingOscillation
    {S : Type*} [tS : TopologicalSpace S] [CompactSpace S] [T2Space S]
    (metric : MetricSpace S)
    (metric_top_eq : metric.toUniformSpace.toTopologicalSpace = tS)
    {bdryS attachingBdryS : Set S}
    {attachingHomeo : attachingRegion ≃ₜ attachingBdryS}
    {collarMinusS : attachingBdryS → I → S}
    {branch : FinWord → ℕ}
    {Hdata : StandardHandleRBCData (HoleIndex branch)}
    (Design_S : Set S)
    (isClosed_Design_S : IsClosed Design_S)
    (bdryS_subset_Design_S : bdryS ⊆ Design_S)
    (attachingCollarS_subset_Design_S : Set.range (Function.uncurry collarMinusS) ⊆ Design_S)
    (D_fin : Set S)
    (D_fin_subset_Design_S : D_fin ⊆ Design_S)
    (closure_D_fin : closure D_fin = Design_S)
    (D_fin_H : Set StandardHandleH)
    (D_fin_H_subset_Design_H : D_fin_H ⊆ Hdata.Design_H)
    (closure_D_fin_H : closure D_fin_H = Hdata.Design_H)
    (wordDom : FinWord → Set S)
    (wordCollar : ∀ w : FinWord, wordDom w → I → S)
    (wordCollar_mem_D_fin : ∀ (w : FinWord) (x : wordDom w) (t : I), wordCollar w x t ∈ D_fin)
    (wordSliceMap : ∀ w : FinWord, wordDom w → SolidTorus)
    (e_fin : D_fin ≃ D_fin_H)
    (hosc_fwd : ∀ (x : S) (ε : ℝ), 0 < ε → ∃ δ > 0,
      ∀ a₁ a₂ : D_fin,
        @dist S (metric.replaceTopology metric_top_eq.symm).toDist a₁.1 x < δ →
        @dist S (metric.replaceTopology metric_top_eq.symm).toDist a₂.1 x < δ →
        dist (e_fin a₁).1 (e_fin a₂).1 < ε)
    (hosc_inv : ∀ (y : StandardHandleH) (ε : ℝ), 0 < ε → ∃ δ > 0,
      ∀ b₁ b₂ : D_fin_H, dist b₁.1 y < δ → dist b₂.1 y < δ →
        @dist S (metric.replaceTopology metric_top_eq.symm).toDist
          (e_fin.symm b₁).1 (e_fin.symm b₂).1 < ε)
    (e_fin_wordChart : ∀ (w : FinWord) (x : wordDom w) (t : I),
      (e_fin ⟨wordCollar w x t, wordCollar_mem_D_fin w x t⟩).1 =
        wordDesignPoint w (wordSliceMap w x) t)
    (closure_bdryS_inter_D_fin : closure (bdryS ∩ D_fin) = bdryS)
    (closure_handleBoundary_inter_D_fin_H : closure (HandleBoundary ∩ D_fin_H) = HandleBoundary)
    (e_fin_mem_handleBoundary_iff : ∀ a : D_fin, (e_fin a).1 ∈ HandleBoundary ↔ a.1 ∈ bdryS)
    (attachingCollarS_subset_D_fin : Set.range (Function.uncurry collarMinusS) ⊆ D_fin)
    (e_fin_collarMinus : ∀ (p : attachingRegion) (t : I),
      (e_fin ⟨collarMinusS (attachingHomeo p) t,
        attachingCollarS_subset_D_fin ⟨(attachingHomeo p, t), rfl⟩⟩).1 =
        collarMinus (attachingRegionEquivH p) t) :
    UniformFinWordDesign S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata :=
  let mS : MetricSpace S := metric.replaceTopology metric_top_eq.symm
  { metric := metric
    metric_top_eq := metric_top_eq
    Design_S := Design_S
    isClosed_Design_S := isClosed_Design_S
    bdryS_subset_Design_S := bdryS_subset_Design_S
    attachingCollarS_subset_Design_S := attachingCollarS_subset_Design_S
    D_fin := D_fin
    D_fin_subset_Design_S := D_fin_subset_Design_S
    closure_D_fin := closure_D_fin
    D_fin_H := D_fin_H
    D_fin_H_subset_Design_H := D_fin_H_subset_Design_H
    closure_D_fin_H := closure_D_fin_H
    wordDom := wordDom
    wordCollar := wordCollar
    wordCollar_mem_D_fin := wordCollar_mem_D_fin
    wordSliceMap := wordSliceMap
    e_fin := e_fin
    e_fin_uniformContinuous := by
      let _ : MetricSpace S := mS
      exact Metric.uniformContinuous_iff.mp
        (uniformContinuous_of_vanishing_oscillation (f := fun a : D_fin => (e_fin a).1) hosc_fwd)
    e_fin_symm_uniformContinuous := by
      let _ : MetricSpace S := mS
      exact Metric.uniformContinuous_iff.mp
        (uniformContinuous_of_vanishing_oscillation (f := fun b : D_fin_H => (e_fin.symm b).1) hosc_inv)
    e_fin_wordChart := e_fin_wordChart
    closure_bdryS_inter_D_fin := closure_bdryS_inter_D_fin
    closure_handleBoundary_inter_D_fin_H := closure_handleBoundary_inter_D_fin_H
    e_fin_mem_handleBoundary_iff := e_fin_mem_handleBoundary_iff
    attachingCollarS_subset_D_fin := attachingCollarS_subset_D_fin
    e_fin_collarMinus := e_fin_collarMinus }

end UniformFinWordDesignSection

/-! ## Part 3 — Master Assembly: Separated Topological RBCs + `UniformFinWordDesign` → `GeneralKirbySkyscraper` & Theorem 27.1 -/

section MasterSkyscraperAssembly

/-- **Master `GeneralKirbySkyscraper` Constructor from Separated Topological RBCs + Uniform
Finite-Word Design + Collar-Adding Data (BKKPR Chapters 25–28)**:
Takes ONLY:
- `tree : SkyscraperBranchTree S` (BKKPR §28.3),
- separated null topological Red Blood Cells `hole`, `shell` in `handleCoreOpen ⊆ D² × D²`
  (BKKPR §28.5),
- `U : UniformFinWordDesign ...` (BKKPR §28.4 finite-word bijection + vanishing oscillation),
- dense finite-word gap⁺ matching (`hgap_dense_S`, `hhole_dense_H`, `hgap_compat_fin`), and
- `collarData : KirbyCollarAddingData S bdryS` (BKKPR Prop. 26.7),
and unconditionally constructs a complete `GeneralKirbySkyscraper b`! -/
def generalKirbySkyscraper_of_separated_rbcs_and_uniformFinDesign
    {M : Type} [MetricSpace M] {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (S : EmbeddedSkyscraper b)
    (bdryS attachingBdryS verticalBdryS : Set S.carrier)
    (isClosed_bdryS : IsClosed bdryS)
    (isClosed_attachingBdryS : IsClosed attachingBdryS)
    (bdryS_eq_union : bdryS = attachingBdryS ∪ verticalBdryS)
    (interiorSet_eq : S.interiorSet = bdrySᶜ)
    (attachingHomeo : attachingRegion ≃ₜ attachingBdryS)
    (attaching_eq : ∀ p : attachingRegion, S.attaching p = (attachingHomeo p).1)
    (collarMinusS : attachingBdryS → I → S.carrier)
    (collarMinusS_isEmbedding : Topology.IsEmbedding (Function.uncurry collarMinusS))
    (collarMinusS_zero : ∀ p : attachingBdryS, collarMinusS p 0 = p.1)
    (branch : FinWord → ℕ)
    (hole shell : HoleIndex branch → Set StandardHandleH)
    (hrbc : ∀ i, IsRedBloodCell (hole i))
    (hshell_open : ∀ i, IsOpen (shell i))
    (hhole_sub : ∀ i, hole i ⊆ shell i)
    (hshell_core : ∀ i, shell i ⊆ handleCoreOpen)
    (hshell_disj : Pairwise fun i j => Disjoint (shell i) (shell j))
    (hnull : IsNullCollection (Set.range hole))
    (U : UniformFinWordDesign S.carrier bdryS attachingBdryS attachingHomeo collarMinusS branch
      (standardHandleRBCData_of_separated_rbcs hole shell hrbc hshell_open hhole_sub
        hshell_core hshell_disj hnull))
    (tree : @SkyscraperBranchTree S.carrier (U.metric.replaceTopology U.metric_top_eq.symm))
    (gapPlus : HoleIndex branch → Set S.carrier)
    (gapPlus_closed : ∀ idx : HoleIndex branch, IsClosed (gapPlus idx))
    (gapPlus_pairwiseDisjoint : Pairwise fun idx₁ idx₂ => Disjoint (gapPlus idx₁) (gapPlus idx₂))
    (gapPlus_subset_branchBall : ∀ idx : HoleIndex branch,
      ∃ B ∈ @SkyscraperBranchTree.branchBalls S.carrier
        (U.metric.replaceTopology U.metric_top_eq.symm) tree idx.1,
        gapPlus idx ⊆ B)
    (hgap_dense_S : ∀ idx : HoleIndex branch,
      closure (gapPlus idx ∩ U.D_fin) = gapPlus idx ∩ U.Design_S)
    (hhole_dense_H : ∀ idx : HoleIndex branch,
      closure (hole idx ∩ U.D_fin_H) =
        hole idx ∩ (standardHandleRBCData_of_separated_rbcs hole shell hrbc hshell_open
          hhole_sub hshell_core hshell_disj hnull).Design_H)
    (hgap_compat_fin : ∀ (a : U.D_fin) (idx : HoleIndex branch),
      a.1 ∈ gapPlus idx ↔ (U.e_fin a).1 ∈ hole idx)
    (gapPlus_cover : ∀ x : S.carrier, x ∉ U.Design_S → ∃ idx : HoleIndex branch, x ∈ gapPlus idx)
    (collarData : KirbyCollarAddingData S.carrier bdryS) :
    GeneralKirbySkyscraper b :=
  let Hdata := standardHandleRBCData_of_separated_rbcs hole shell hrbc hshell_open hhole_sub
    hshell_core hshell_disj hnull
  let atlas := U.toWordDesignAtlas
  { embedSky := S
    metric := U.metric
    metric_top_eq := U.metric_top_eq
    bdryS := bdryS
    attachingBdryS := attachingBdryS
    verticalBdryS := verticalBdryS
    isClosed_bdryS := isClosed_bdryS
    isClosed_attachingBdryS := isClosed_attachingBdryS
    bdryS_eq_union := bdryS_eq_union
    interiorSet_eq := interiorSet_eq
    attachingHomeo := attachingHomeo
    attaching_eq := attaching_eq
    collarMinusS := collarMinusS
    collarMinusS_isEmbedding := collarMinusS_isEmbedding
    collarMinusS_zero := collarMinusS_zero
    tree := tree
    branch := branch
    Hdata := Hdata
    gapPlus := gapPlus
    gapPlus_closed := gapPlus_closed
    gapPlus_pairwiseDisjoint := gapPlus_pairwiseDisjoint
    gapPlus_subset_branchBall := gapPlus_subset_branchBall
    Design_S := atlas.Design_S
    isClosed_Design_S := atlas.isClosed_Design_S
    bdryS_subset_Design_S := atlas.bdryS_subset_Design_S
    attachingCollarS_subset_Design_S := atlas.attachingCollarS_subset_Design_S
    Psi := designHomeo_of_wordDesignAtlas atlas
    Psi_mem_handleBoundary_iff := atlas.PsiFun_mem_handleBoundary_iff
    Psi_collarMinus := atlas.PsiFun_collarMinus
    gapPlus_compat := fun x idx =>
      (U.extendedHomeo_mem_iff_of_dense_fin (hgap_dense_S idx) (hhole_dense_H idx)
        (fun a => (hgap_compat_fin a idx).symm) x).symm
    gapPlus_cover := gapPlus_cover
    collarData := collarData }

/-- **Master Theorem 27.1 Standardness from Separated RBCs + Uniform Finite-Word Design**:
Immediate corollary proving `S.IsStandard` unconditionally! -/
theorem skyscraper_isStandard_of_separated_rbcs_and_uniformFinDesign
    {M : Type} [MetricSpace M] {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (S : EmbeddedSkyscraper b)
    (bdryS attachingBdryS verticalBdryS : Set S.carrier)
    (isClosed_bdryS : IsClosed bdryS)
    (isClosed_attachingBdryS : IsClosed attachingBdryS)
    (bdryS_eq_union : bdryS = attachingBdryS ∪ verticalBdryS)
    (interiorSet_eq : S.interiorSet = bdrySᶜ)
    (attachingHomeo : attachingRegion ≃ₜ attachingBdryS)
    (attaching_eq : ∀ p : attachingRegion, S.attaching p = (attachingHomeo p).1)
    (collarMinusS : attachingBdryS → I → S.carrier)
    (collarMinusS_isEmbedding : Topology.IsEmbedding (Function.uncurry collarMinusS))
    (collarMinusS_zero : ∀ p : attachingBdryS, collarMinusS p 0 = p.1)
    (branch : FinWord → ℕ)
    (hole shell : HoleIndex branch → Set StandardHandleH)
    (hrbc : ∀ i, IsRedBloodCell (hole i))
    (hshell_open : ∀ i, IsOpen (shell i))
    (hhole_sub : ∀ i, hole i ⊆ shell i)
    (hshell_core : ∀ i, shell i ⊆ handleCoreOpen)
    (hshell_disj : Pairwise fun i j => Disjoint (shell i) (shell j))
    (hnull : IsNullCollection (Set.range hole))
    (U : UniformFinWordDesign S.carrier bdryS attachingBdryS attachingHomeo collarMinusS branch
      (standardHandleRBCData_of_separated_rbcs hole shell hrbc hshell_open hhole_sub
        hshell_core hshell_disj hnull))
    (tree : @SkyscraperBranchTree S.carrier (U.metric.replaceTopology U.metric_top_eq.symm))
    (gapPlus : HoleIndex branch → Set S.carrier)
    (gapPlus_closed : ∀ idx : HoleIndex branch, IsClosed (gapPlus idx))
    (gapPlus_pairwiseDisjoint : Pairwise fun idx₁ idx₂ => Disjoint (gapPlus idx₁) (gapPlus idx₂))
    (gapPlus_subset_branchBall : ∀ idx : HoleIndex branch,
      ∃ B ∈ @SkyscraperBranchTree.branchBalls S.carrier
        (U.metric.replaceTopology U.metric_top_eq.symm) tree idx.1,
        gapPlus idx ⊆ B)
    (hgap_dense_S : ∀ idx : HoleIndex branch,
      closure (gapPlus idx ∩ U.D_fin) = gapPlus idx ∩ U.Design_S)
    (hhole_dense_H : ∀ idx : HoleIndex branch,
      closure (hole idx ∩ U.D_fin_H) =
        hole idx ∩ (standardHandleRBCData_of_separated_rbcs hole shell hrbc hshell_open
          hhole_sub hshell_core hshell_disj hnull).Design_H)
    (hgap_compat_fin : ∀ (a : U.D_fin) (idx : HoleIndex branch),
      a.1 ∈ gapPlus idx ↔ (U.e_fin a).1 ∈ hole idx)
    (gapPlus_cover : ∀ x : S.carrier, x ∉ U.Design_S → ∃ idx : HoleIndex branch, x ∈ gapPlus idx)
    (collarData : KirbyCollarAddingData S.carrier bdryS) :
    S.IsStandard :=
  generalKirbySkyscraper_isStandard
    (generalKirbySkyscraper_of_separated_rbcs_and_uniformFinDesign
      S bdryS attachingBdryS verticalBdryS
      isClosed_bdryS isClosed_attachingBdryS bdryS_eq_union interiorSet_eq
      attachingHomeo attaching_eq collarMinusS collarMinusS_isEmbedding collarMinusS_zero
      branch hole shell hrbc hshell_open hhole_sub hshell_core hshell_disj hnull
      U tree gapPlus gapPlus_closed gapPlus_pairwiseDisjoint gapPlus_subset_branchBall
      hgap_dense_S hhole_dense_H hgap_compat_fin gapPlus_cover collarData)

/-! ### Non-Vacuity Sanity Check on `StandardHandleH = D² × D²` -/

/-- Concrete non-vacuity witness showing `UniformFinWordDesign` and `toWordDesignAtlas` instantiate
cleanly on `StandardHandleH = D² × D²` for ANY branching multiplicity `branch : FinWord → ℕ`. -/
def standardHandleUniformFinWordDesign (branch : FinWord → ℕ) :
    UniformFinWordDesign StandardHandleH HandleBoundary attachingBoundaryH
      attachingRegionEquivH collarMinus branch (canonicalStandardHandleDesign branch) :=
  let A := standardHandleWordDesignAtlas branch
  { metric := inferInstance
    metric_top_eq := rfl
    Design_S := A.Design_S
    isClosed_Design_S := A.isClosed_Design_S
    bdryS_subset_Design_S := A.bdryS_subset_Design_S
    attachingCollarS_subset_Design_S := A.attachingCollarS_subset_Design_S
    D_fin := A.Design_S
    D_fin_subset_Design_S := Subset.rfl
    closure_D_fin := A.isClosed_Design_S.closure_eq
    D_fin_H := (canonicalStandardHandleDesign branch).Design_H
    D_fin_H_subset_Design_H := Subset.rfl
    closure_D_fin_H := (canonicalStandardHandleDesign branch).isClosed_Design_H.closure_eq
    wordDom := A.wordDom
    wordCollar := A.wordCollar
    wordCollar_mem_D_fin := fun w x t => A.D_fin_subset_Design_S (A.wordCollar_mem_D_fin w x t)
    wordSliceMap := A.wordSliceMap
    e_fin := Equiv.refl _
    e_fin_uniformContinuous := fun ε hε => ⟨ε, hε, fun _ _ h => h⟩
    e_fin_symm_uniformContinuous := fun ε hε => ⟨ε, hε, fun _ _ h => h⟩
    e_fin_wordChart := fun w x t => A.PsiFun_wordChart w x t
    closure_bdryS_inter_D_fin := by
      rw [Set.inter_eq_left.mpr A.bdryS_subset_Design_S]
      exact isClosed_handleBoundary.closure_eq
    closure_handleBoundary_inter_D_fin_H := by
      rw [Set.inter_eq_left.mpr (canonicalStandardHandleDesign branch).handleBoundary_subset_Design_H]
      exact isClosed_handleBoundary.closure_eq
    e_fin_mem_handleBoundary_iff := fun _ => Iff.rfl
    attachingCollarS_subset_D_fin := A.attachingCollarS_subset_Design_S
    e_fin_collarMinus := fun p t => A.PsiFun_collarMinus p t }

end MasterSkyscraperAssembly

end Poincare4DModern.Core
