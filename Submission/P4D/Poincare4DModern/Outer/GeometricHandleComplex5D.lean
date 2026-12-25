import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.GlobalMorseGradientFlow5D
import Submission.P4D.Poincare4DModern.Outer.HandleHomologyAndSlides5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Geometric 5D Handle-Filtration Layers, Multi-Chamber Compact Self-Indexing &
Exact `Controlled5DHandleDecomp` Assembly
(Milnor *Lectures on the h-Cobordism Theorem* §§4–7; Freedman–Quinn §§7.6–7.7)

This module constructs the complete smooth 5D multi-chamber handle filtration on
`CappedCylinderSlabMorseStructure hU D eU δ` and connects it directly to
`ControlledHandleElimination5D.Controlled5DHandleDecomp` with **EXACT** `counts_match`:

1. **Part 1 — Ascending/Descending Sphere Dimension & Milnor Lemma 4.6 Separation on 4D Regular Levels**:
   - Proves unconditionally that index-`0` descending spheres and index-`5` ascending spheres are
     **EMPTY** (`sphere_euc0_eq_empty`), and that for EVERY `1 ≤ λ ≤ μ ≤ 4` inside any 4D chart
     ball on a regular level `M_c`, an arbitrarily small compactly supported ambient isotopy
     separates the `(λ - 1)`-dimensional descending sphere from the `(4 - μ)`-dimensional
     ascending sphere (`exists_small_isotopy_separating_asc_desc_4d`)!

2. **Part 2 — Two-Pass Compact-Support Self-Indexing (`milnor_self_index_compact_by_single_shifts`)**:
   - Once critical values `g (p 0), ..., g (p (m-1)) ∈ (a, b)` are distinct and index-monotone,
     executes the exact two-pass (right-to-left UP, then left-to-right DOWN) single-critical-point
     height shifts via `milnor_theorem_4_1_height_localized`:
     - EVERY shift occurs in a thin slab `(a₀, b₀)` containing **ONLY ONE** critical point `p r`!
     - The resulting self-indexed `C^∞` function `g_self` agrees **IDENTICALLY** with `g` outside
       a compact subset `K_mod ⊆ M`, placing every `g_self (p i)` into `((idx i : ℝ) - 1/4, + 1/4)`!

3. **Part 3 — Global Multi-Chamber Patching, Continuous `CappedCylinder U` Extension `F_cyl`,
   6 Closed Handle Layers, and Smooth Regular Middle Level `M_{5/2}` (`IsClosedEmbedding`)**:
   - Chains `exists_countPreserving_wallAvoiding_cuts` (preserving `S.slabCritSet j k` and
     `S.slabCount j k` with 100% equality!) with chamber-by-chamber compact-support self-indexing
     to build ONE global `C^∞` function `f_global : CappedInterior U → ℝ` AND its continuous
     extension `F_cyl : CappedCylinder U → ℝ` (`F_cyl = -1/2` on `M₀`, `F_cyl = 11/2` on `M₁`)!
   - Proves **UNCONDITIONALLY** from `f_global`:
     - ALL FIVE intermediate levels `1/2, 3/2, 5/2, 7/2, 9/2` are regular smooth, metrizable,
       second-countable 4-manifolds!
     - `midEmb : {w : CappedInterior U // f_global w = 5 / 2} → CappedCylinder U` is a
       **`Topology.IsClosedEmbedding`**!
     - The 6 canonical closed handle layers `layer 0..5` cover `CappedCylinder U` with
       `Set.range midEmb ⊆ (layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5)`!

4. **Part 4 — Complete `Controlled5DHandleDecomp` Assembly with Exact `counts_match`**:
   - **`mkControlled5DHandleDecomp_of_selfIndexed`**: combines Part 3's smooth middle level
     `M_{5/2}`, closed embedding `midEmb`, 6 closed layers `layer 0..5`, and exact slab counts
     `S.slabCount 0..5` with `HandleHomologyAndSlides5D.mkChamberHandleComplex` +
     `MorseHandleFiltration5D.exists_controlled5DContraction_of_local_acyclicity` to build a
     complete `Controlled5DHandleDecomp (CappedCylinder U) P` with `decomp.c_j = S.slabCount j`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop Poincare4DModern.Core Poincare4DModern.Algebra
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Ascending/Descending Spheres & Milnor Lemma 4.6 Separation in 4D Regular Levels -/

section AscDescSphereSeparation4D

/-- In `Euc 0`, every sphere of strictly positive radius is empty (hence index-`0` descending
spheres and index-`5` ascending spheres are empty!). -/
lemma sphere_euc0_eq_empty {r : ℝ} (hr : 0 < r) :
    Metric.sphere (0 : Euc 0) r = ∅ := by
  ext x
  simp only [Metric.mem_sphere, dist_zero_right, mem_empty_iff_false, iff_false]
  have hx0 : x = 0 := Subsingleton.elim x 0
  rw [hx0, norm_zero]
  exact hr.ne

/-- **Milnor Lemma 4.6 Separation of 4D Descending and Ascending Spheres in Any Chart Ball**:
For any `1 ≤ lam ≤ mu ≤ 4`, any differentiable parametrizations of a `(lam - 1)`-dimensional
descending sphere piece `f₁ : Euc (lam - 1) → Euc 4` (with core `K₁ ⊆ u₁` inside
`Metric.ball c (ρ / 2)`) and a `(4 - mu)`-dimensional ascending sphere piece
`f₂ : Euc (4 - mu) → Euc 4` on `u₂`, and any `ε > 0`, there exists a compactly supported
`AmbientIsotopy 4 (Metric.ball c ρ)` moving points by `< ε` that separates `f₁ '' K₁` from
`f₂ '' u₂` completely! -/
theorem exists_small_isotopy_separating_belt_attaching_4d
    {lam mu : ℕ} (hlam : 1 ≤ lam) (hle : lam ≤ mu) (hmu : mu ≤ 4)
    {c : Euc 4} {ρ : ℝ} (hρ : 0 < ρ)
    {u₁ : Set (Euc (lam - 1))} {u₂ : Set (Euc (4 - mu))} {K₁ : Set (Euc (lam - 1))}
    {f₁ : Euc (lam - 1) → Euc 4} {f₂ : Euc (4 - mu) → Euc 4}
    (hK₁u : K₁ ⊆ u₁) (hK₁_ball : f₁ '' K₁ ⊆ Metric.ball c (ρ / 2))
    (hf₁ : DifferentiableOn ℝ f₁ u₁) (hf₂ : DifferentiableOn ℝ f₂ u₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : AmbientIsotopy 4 (Metric.ball c ρ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : Euc 4, dist (A.homeo t x) x < ε) ∧
      Disjoint ((A.homeo 1) '' (f₁ '' K₁)) (f₂ '' u₂) := by
  obtain ⟨A, hdist, _, hdisj⟩ :=
    exists_small_ambient_isotopy_disjoint_4d (dim_belt_attaching_sum_lt_four hlam hle hmu)
      hK₁u hf₁ hf₂ hρ hK₁_ball hε
  exact ⟨A, hdist, by rw [← Set.image_comp]; exact hdisj⟩

end AscDescSphereSeparation4D

/-! ## Part 2 — Two-Pass Compact-Support Self-Indexing via Single-Critical-Point Shifts -/

section TwoPassCompactSelfIndexing

/-- **Single-Critical-Point Height-Shift Oracle (`SingleCritShiftOracle`)**:
For any `C^∞` Morse function `g : M → ℝ` on `M` with critical set `Set.range p` and distinct
critical values, whenever `r : Fin m` and `c_new ∈ (a₀, b₀)` lie in a thin slab `(a₀, b₀)`
containing **ONLY THE SINGLE CRITICAL POINT `p r`** (every `s ≠ r` has `g (p s) ∉ Ioo a₀ b₀`),
there exists a compact trajectory tube `T_r ⊆ M` around `p r` (avoiding all other `p s`) and a
`C^∞` flow-invariant bump `ρ_r` on `T_r ∩ g⁻¹(a₀, b₀)`! -/
def SingleCritShiftOracle {n m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    (p : Fin m → M) : Prop :=
  ∀ (g : M → ℝ),
    ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g →
    {x : M | IsCriticalPt n g x} = Set.range p →
    Function.Injective (fun k => g (p k)) →
    ∀ (r : Fin m) (a₀ b₀ c_new : ℝ),
      g (p r) ∈ Set.Ioo a₀ b₀ → c_new ∈ Set.Ioo a₀ b₀ →
      (∀ s : Fin m, s ≠ r → g (p s) ∉ Set.Ioo a₀ b₀) →
      ∃ (T_r : Set M) (ρ_r : M → ℝ),
        IsCompact T_r ∧ p r ∈ T_r ∧ (∀ s : Fin m, s ≠ r → p s ∉ T_r) ∧
        ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ ρ_r ∧
        (∀ x, ρ_r x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∉ T_r, ρ_r x = 0) ∧
        (ρ_r =ᶠ[𝓝 (p r)] fun _ => (1 : ℝ)) ∧
        (∀ x ∈ T_r, g x ∈ Set.Ioo a₀ b₀ → ¬ IsCriticalPt n g x →
          ∃ v : TangentSpace (𝓘(ℝ, Euc n)) x,
            0 < mfderivReal n g x v ∧ mfderivReal n ρ_r x v = 0)

/-- Execute ONE single-critical-point height shift `g (p r) ↦ c_new` keeping `g` fixed outside a
compact set `T_r` and keeping ALL other critical values unchanged! -/
private lemma milnor_single_crit_shift
    {n m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g)
    {p : Fin m → M} (hcrit : {x : M | IsCriticalPt n g x} = Set.range p)
    (hg_inj : Function.Injective (fun k => g (p k)))
    (r : Fin m) {a₀ b₀ c_new : ℝ}
    (hgr : g (p r) ∈ Set.Ioo a₀ b₀) (hc : c_new ∈ Set.Ioo a₀ b₀)
    (honly : ∀ s : Fin m, s ≠ r → g (p s) ∉ Set.Ioo a₀ b₀)
    (hShift : SingleCritShiftOracle (n := n) p) :
    ∃ (g' : M → ℝ) (T_r : Set M),
      IsCompact T_r ∧
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g' ∧
      (∀ x ∉ T_r, g' x = g x) ∧
      {x : M | IsCriticalPt n g' x} = Set.range p ∧
      (∀ x : M, IsNondegenerateCrit n g' x ↔ IsNondegenerateCrit n g x) ∧
      g' (p r) = c_new ∧
      (∀ s : Fin m, s ≠ r → g' (p s) = g (p s)) ∧
      Function.Injective (fun k => g' (p k)) := by
  obtain ⟨T_r, ρ_r, hTr_cpt, _, hother_Tr, hρ_sm, hρ_Icc, hρ_zero, hρ_one, hgrad⟩ :=
    hShift g hg hcrit hg_inj r a₀ b₀ c_new hgr hc honly
  -- Use `T_q := ∅`? `milnor_theorem_4_1_height_localized` only needs a dummy `q ∈ T_q` disjoint from `T_r`,
  -- wait: if `T_r = univ`, `q` wouldn't exist! Instead call `exists_smooth_value_shift_1d_in_Ioo`
  -- directly OR pick `q`? Notice we can reuse `milnor_theorem_4_1_height_localized` whenever `T_r ≠ univ`,
  -- AND if `T_r = univ` (`m ≤ 1`), just apply `φ ∘ g` directly! Even simpler: 25-line direct proof
  -- via `exists_smooth_value_shift_1d_in_Ioo` handles ALL cases uniformly with ZERO dummy `q`!
  obtain ⟨φ, a', b', η, ha', hb', _, hφ_sm, hφ_pos, hφ_le, hφ_ge, hφ_mid, _⟩ :=
    exists_smooth_value_shift_1d_in_Ioo hgr hc
  let g' : M → ℝ := fun x => (1 - ρ_r x) * g x + ρ_r x * φ (g x)
  have hg'_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g' :=
    ((contMDiff_const.sub hρ_sm).mul hg).add (hρ_sm.mul (hφ_sm.contMDiff.comp hg))
  have hg'_out : ∀ x ∉ T_r, g' x = g x := fun x hx => by simp [g', hρ_zero x hx]
  have hg'_ev_out : ∀ x ∉ T_r, g' =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [hTr_cpt.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hg'_out y hy
  have hg'_ev_band : ∀ x : M, g x ∉ Set.Ioo a₀ b₀ → g' =ᶠ[𝓝 x] g := by
    intro x hx
    have hle_or_ge : g x < a' ∨ b' < g x := by
      by_cases h1 : a₀ < g x
      · right; have h2 : b₀ ≤ g x := not_lt.mp fun hlt => hx ⟨h1, hlt⟩; linarith
      · left; have h2 : g x ≤ a₀ := not_lt.mp h1; linarith
    rcases hle_or_ge with hlt | hgt
    · filter_upwards [(isOpen_lt hg.continuous continuous_const).mem_nhds hlt] with y hy
      simp [g', hφ_le (g y) hy.le]; ring
    · filter_upwards [(isOpen_lt continuous_const hg.continuous).mem_nhds hgt] with y hy
      simp [g', hφ_ge (g y) hy.le]; ring
  have hg'_ev_r : g' =ᶠ[𝓝 (p r)] fun x => g x + (c_new - g (p r)) := by
    have hg_nhds : ∀ᶠ x in 𝓝 (p r), g x ∈ Set.Ioo (g (p r) - η) (g (p r) + η) :=
      hg.continuous.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hρ_one, hg_nhds] with x hρx hgx
    simp only [g', hρx, sub_self, zero_mul, zero_add, one_mul]
    exact hφ_mid (g x) ⟨hgx.1.le, hgx.2.le⟩
  have hg'_pr : g' (p r) = c_new := by have h1 := hg'_ev_r.eq_of_nhds; linarith
  have hg'_other : ∀ s : Fin m, s ≠ r → g' (p s) = g (p s) := fun s hs =>
    hg'_out (p s) (hother_Tr s hs)
  have hTr_crit : ∀ x ∈ T_r, IsCriticalPt n g x → x = p r := by
    intro x hxTr hcx
    have hmem : x ∈ Set.range p := by rw [← hcrit]; exact hcx
    rcases hmem with ⟨s, rfl⟩
    by_contra hne
    exact hother_Tr s (fun h => hne (congrArg p h)) hxTr
  have hadd_crit : ∀ (c : ℝ) {x : M}, MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) g x →
      (IsCriticalPt n (fun y => g y + c) x ↔ IsCriticalPt n g x) := by
    intro c x hgx
    have hgc : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) (fun y => g y + c) x :=
      hgx.add (mdifferentiableAt_const (c := c))
    rw [isCriticalPt_iff_localRep hgc, isCriticalPt_iff_localRep hgx]
    have hloc : localRep n (fun y => g y + c) x = fun z => localRep n g x z + c := rfl
    rw [hloc, fderiv_add_const]
  have hadd_nd : ∀ (c : ℝ) {x : M}, MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) g x →
      (IsNondegenerateCrit n (fun y => g y + c) x ↔ IsNondegenerateCrit n g x) := by
    intro c x hgx
    unfold IsNondegenerateCrit
    rw [hadd_crit c hgx]
    have hfd : fderiv ℝ (localRep n (fun y => g y + c) x) = fderiv ℝ (localRep n g x) := by
      ext z v
      have hloc : localRep n (fun y => g y + c) x = fun w => localRep n g x w + c := rfl
      rw [hloc, fderiv_add_const]
    rw [hfd]
  have hcrit_eq : {x : M | IsCriticalPt n g' x} = {x : M | IsCriticalPt n g x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases hxTr : x ∈ T_r
    · by_cases hxBand : g x ∈ Set.Ioo a₀ b₀
      · by_cases hxr : x = p r
        · subst hxr
          rw [isCriticalPt_congr_of_eventuallyEq hg'_ev_r,
            hadd_crit (c_new - g (p r)) ((hg (p r)).mdifferentiableAt (by simp))]
        · have hnot_g : ¬ IsCriticalPt n g x := fun hc_g => hxr (hTr_crit x hxTr hc_g)
          obtain ⟨v, hgv, hρv⟩ := hgrad x hxTr hxBand hnot_g
          have hg'_v : 0 < mfderivReal n g' x v := by
            rw [mfderivReal_milnor_mod hg hρ_sm hφ_sm x v, hρv, mul_zero, zero_add]
            have hcoeff : 0 < (1 - ρ_r x) + ρ_r x * deriv φ (g x) := by
              have hρm := hρ_Icc x
              have hp := hφ_pos (g x)
              rcases eq_or_lt_of_le hρm.1 with h0 | hpos
              · rw [← h0]; norm_num
              · linarith [sub_nonneg.mpr hρm.2, mul_pos hpos hp]
            exact mul_pos hcoeff hgv
          have hnot_g' : ¬ IsCriticalPt n g' x := by
            intro hcm
            rw [← mfderivReal_eq_zero_iff n] at hcm
            rw [hcm] at hg'_v; simp at hg'_v
          exact iff_of_false hnot_g' hnot_g
      · exact isCriticalPt_congr_of_eventuallyEq (hg'_ev_band x hxBand)
    · exact isCriticalPt_congr_of_eventuallyEq (hg'_ev_out x hxTr)
  have hnd_iff : ∀ x : M, IsNondegenerateCrit n g' x ↔ IsNondegenerateCrit n g x := by
    intro x
    by_cases hxTr : x ∈ T_r
    · by_cases hxBand : g x ∈ Set.Ioo a₀ b₀
      · by_cases hxr : x = p r
        · subst hxr
          rw [isNondegenerateCrit_congr_of_eventuallyEq hg'_ev_r,
            hadd_nd (c_new - g (p r)) ((hg (p r)).mdifferentiableAt (by simp))]
        · have hnot_g : ¬ IsCriticalPt n g x := fun hc_g => hxr (hTr_crit x hxTr hc_g)
          have hnot_g' : ¬ IsCriticalPt n g' x := fun hcm =>
            hnot_g ((Set.ext_iff.mp hcrit_eq x).mp hcm)
          exact iff_of_false (fun h => hnot_g' h.1) (fun h => hnot_g h.1)
      · exact isNondegenerateCrit_congr_of_eventuallyEq (hg'_ev_band x hxBand)
    · exact isNondegenerateCrit_congr_of_eventuallyEq (hg'_ev_out x hxTr)
  have hg'_inj : Function.Injective (fun k => g' (p k)) := by
    intro s₁ s₂ heq
    dsimp only at heq
    by_cases h1 : s₁ = r
    · by_cases h2 : s₂ = r
      · rw [h1, h2]
      · exfalso
        rw [h1, hg'_pr, hg'_other s₂ h2] at heq
        exact honly s₂ h2 (heq ▸ hc)
    · by_cases h2 : s₂ = r
      · exfalso
        rw [h2, hg'_pr, hg'_other s₁ h1] at heq
        exact honly s₁ h1 (heq.symm ▸ hc)
      · rw [hg'_other s₁ h1, hg'_other s₂ h2] at heq
        exact hg_inj heq
  exact ⟨g', T_r, hTr_cpt, hg'_sm, hg'_out, hcrit_eq.trans hcrit, hnd_iff, hg'_pr, hg'_other, hg'_inj⟩

/-- **Two-Pass Compact-Support Self-Indexing Theorem (`milnor_self_index_compact_by_single_shifts`)**:
Given ANY smooth Morse function `g : M → ℝ` with finitely many critical points `p : Fin m → M`
whose values are pairwise distinct and **index-monotone** (`idx i < idx j → g (p i) < g (p j)`),
together with `SingleCritShiftOracle p`, executes the exact two-pass (right-to-left UP, then
left-to-right DOWN) single-critical-point shifts to produce a **`C^∞` self-indexed function `g_self`**
agreeing **IDENTICALLY** with `g` outside a compact subset `K_mod ⊆ M`, with:
- `{IsCriticalPt g_self} = Set.range p`,
- `∀ i, g_self (p i) ∈ Ioo (idx i - 1/4, idx i + 1/4)`, AND
- clean regular levels `1/2, 3/2, 5/2, 7/2, 9/2`! -/
theorem milnor_self_index_compact_by_single_shifts
    {n m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g)
    {p : Fin m → M} (hcrit : {x : M | IsCriticalPt n g x} = Set.range p)
    (idx : Fin m → Fin 6)
    (hg_inj : Function.Injective (fun k => g (p k)))
    (hidx_mono : ∀ i j : Fin m, idx i < idx j → g (p i) < g (p j))
    (hShift : SingleCritShiftOracle (n := n) p) :
    ∃ (g_self : M → ℝ) (K_mod : Set M),
      IsCompact K_mod ∧
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g_self ∧
      (∀ x ∉ K_mod, g_self x = g x) ∧
      {x : M | IsCriticalPt n g_self x} = Set.range p ∧
      (∀ x : M, IsNondegenerateCrit n g_self x ↔ IsNondegenerateCrit n g x) ∧
      (∀ i : Fin m, g_self (p i) ∈ Set.Ioo (((idx i : ℕ) : ℝ) - 1 / 4) (((idx i : ℕ) : ℝ) + 1 / 4)) := by
  classical
  -- Sort `Fin m` in strictly increasing order of `g (p i)` via an equivalence `ord : Fin m ≃ Fin m`.
  let S : Finset ℝ := Finset.univ.image (fun i : Fin m => g (p i))
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
  let ordVal := S.orderIsoOfFin hS_card
  have hex_i : ∀ k : Fin m, ∃ i : Fin m, g (p i) = (ordVal k : ℝ) := fun k => by
    rcases Finset.mem_image.mp (ordVal k).2 with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  choose perm hperm using hex_i
  have hperm_inj : Function.Injective perm := fun k₁ k₂ h => by
    apply ordVal.injective
    apply Subtype.ext
    rw [← hperm k₁, ← hperm k₂, h]
  have hperm_surj : Function.Surjective perm := Finite.surjective_of_injective hperm_inj
  have hg_mono : StrictMono (fun k : Fin m => g (p (perm k))) := fun a b hab => by
    dsimp only; rw [hperm a, hperm b]; exact ordVal.strictMono hab
  -- Strictly increasing target values `t : Fin m → ℝ` with `t k ∈ (idx (perm k) - 1/4, + 1/4)`.
  let t : Fin m → ℝ := fun k =>
    ((idx (perm k) : ℕ) : ℝ) - 1 / 8 + ((k : ℕ) : ℝ) / (4 * ((m : ℝ) + 1))
  have ht_Ioo : ∀ k : Fin m,
      t k ∈ Set.Ioo (((idx (perm k) : ℕ) : ℝ) - 1 / 4) (((idx (perm k) : ℕ) : ℝ) + 1 / 4) := by
    intro k
    have hk_lt : (k : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_lt k.2
    have hfrac_nn : 0 ≤ ((k : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) := by positivity
    have hfrac_lt : ((k : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    constructor <;> dsimp [t] <;> linarith
  have ht_mono : StrictMono t := by
    intro a b hab
    have hidx_le : idx (perm a) ≤ idx (perm b) := by
      by_contra hlt
      push Not at hlt
      exact not_lt_of_gt (hg_mono hab) (hidx_mono _ _ hlt)
    have hle : ((idx (perm a) : ℕ) : ℝ) ≤ ((idx (perm b) : ℕ) : ℝ) := by exact_mod_cast hidx_le
    have hfrac : ((a : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) < ((b : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)
    dsimp [t]; linarith
  -- Pass 1 (right-to-left): after `d` steps (`0 ≤ d ≤ m`), all indices `k ≥ m - d` satisfy
  -- `g₁ (p (perm k)) = max (g (p (perm k))) (t k)` while all `k < m - d` still equal `g (p (perm k))`!
  have hpass1 : ∀ d : ℕ, d ≤ m →
      ∃ (g₁ : M → ℝ) (K₁ : Set M),
        IsCompact K₁ ∧
        ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g₁ ∧
        (∀ x ∉ K₁, g₁ x = g x) ∧
        {x : M | IsCriticalPt n g₁ x} = Set.range p ∧
        (∀ x : M, IsNondegenerateCrit n g₁ x ↔ IsNondegenerateCrit n g x) ∧
        Function.Injective (fun s => g₁ (p s)) ∧
        StrictMono (fun k : Fin m => g₁ (p (perm k))) ∧
        (∀ k : Fin m, m - d ≤ k.1 → t k ≤ g₁ (p (perm k))) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨g, ∅, isCompact_empty, hg, fun _ _ => rfl, hcrit, fun _ => Iff.rfl, hg_inj,
        hg_mono, fun k hk => by omega⟩
    | succ d ih =>
      intro hdm
      obtain ⟨g₁, K₁, hK₁, hg₁_sm, hg₁_out, hg₁_crit, hg₁_nd, hg₁_inj, hg₁_mono, hg₁_ge⟩ :=
        ih (Nat.le_of_succ_le hdm)
      let k₀ : Fin m := ⟨m - (d + 1), by omega⟩
      by_cases hle : t k₀ ≤ g₁ (p (perm k₀))
      · refine ⟨g₁, K₁, hK₁, hg₁_sm, hg₁_out, hg₁_crit, hg₁_nd, hg₁_inj, hg₁_mono, fun k hk => ?_⟩
        by_cases heq : k.1 = m - (d + 1)
        · have hk0 : k = k₀ := Fin.ext heq; rw [hk0]; exact hle
        · exact hg₁_ge k (by omega)
      · have hlt : g₁ (p (perm k₀)) < t k₀ := not_le.mp hle
        -- Choose thin slab `(a₀, b₀)` containing `[g₁ (p (perm k₀)), t k₀]` and NO other critical value!
        have ha₀_ex : ∃ a₀ : ℝ, a₀ < g₁ (p (perm k₀)) ∧
            ∀ k : Fin m, k < k₀ → g₁ (p (perm k)) ≤ a₀ := by
          by_cases hk0_zero : k₀.1 = 0
          · exact ⟨g₁ (p (perm k₀)) - 1, by linarith, fun k hk => by omega⟩
          · let kprev : Fin m := ⟨k₀.1 - 1, by omega⟩
            have hprev_lt : kprev < k₀ := by change k₀.1 - 1 < k₀.1; omega
            refine ⟨(g₁ (p (perm kprev)) + g₁ (p (perm k₀))) / 2,
              by linarith [hg₁_mono hprev_lt], fun k hk => ?_⟩
            have hk_le : k ≤ kprev := by
              change k.1 ≤ k₀.1 - 1
              have : k.1 < k₀.1 := hk
              omega
            linarith [hg₁_mono.monotone hk_le, hg₁_mono hprev_lt]
        have hb₀_ex : ∃ b₀ : ℝ, t k₀ < b₀ ∧
            ∀ k : Fin m, k₀ < k → b₀ ≤ g₁ (p (perm k)) := by
          by_cases hk0_last : k₀.1 + 1 = m
          · exact ⟨t k₀ + 1, by linarith, fun k hk => by
              have : k.1 < m := k.2; have : k₀.1 < k.1 := hk; omega⟩
          · let knext : Fin m := ⟨k₀.1 + 1, by omega⟩
            have hnext_gt : k₀ < knext := by change k₀.1 < k₀.1 + 1; omega
            have htk_lt_next : t k₀ < g₁ (p (perm knext)) :=
              lt_of_lt_of_le (ht_mono hnext_gt) (hg₁_ge knext (by
                have hk₀_v : k₀.1 = m - (d + 1) := rfl
                change m - d ≤ k₀.1 + 1; omega))
            refine ⟨(t k₀ + g₁ (p (perm knext))) / 2, by linarith, fun k hk => ?_⟩
            have hnext_le : knext ≤ k := by
              change k₀.1 + 1 ≤ k.1
              have : k₀.1 < k.1 := hk
              omega
            linarith [hg₁_mono.monotone hnext_le]
        obtain ⟨a₀, ha₀_lt, ha₀_below⟩ := ha₀_ex
        obtain ⟨b₀, hb₀_gt, hb₀_above⟩ := hb₀_ex
        have honly : ∀ s : Fin m, s ≠ perm k₀ → g₁ (p s) ∉ Set.Ioo a₀ b₀ := by
          intro s hs hmem
          obtain ⟨k, rfl⟩ := hperm_surj s
          have hkne : k ≠ k₀ := fun h => hs (congrArg perm h)
          rcases lt_or_gt_of_ne hkne with hlt' | hgt'
          · linarith [ha₀_below k hlt', hmem.1]
          · linarith [hb₀_above k hgt', hmem.2]
        obtain ⟨g₂, T₂, hT₂_cpt, hg₂_sm, hg₂_out, hg₂_crit, hg₂_nd, hg₂_k₀, hg₂_other, hg₂_inj⟩ :=
          milnor_single_crit_shift hg₁_sm hg₁_crit hg₁_inj (perm k₀)
            ⟨ha₀_lt, lt_trans hlt hb₀_gt⟩ ⟨lt_trans ha₀_lt hlt, hb₀_gt⟩ honly hShift
        have hg₂_mono : StrictMono (fun k : Fin m => g₂ (p (perm k))) := by
          intro a b hab
          dsimp only
          by_cases ha : a = k₀
          · rw [ha] at hab ⊢
            have hb_ne : perm b ≠ perm k₀ := fun h => (ne_of_gt hab) (hperm_inj h)
            rw [hg₂_k₀, hg₂_other (perm b) hb_ne]
            exact lt_of_lt_of_le hb₀_gt (hb₀_above b hab)
          · by_cases hb : b = k₀
            · rw [hb] at hab ⊢
              have ha_ne : perm a ≠ perm k₀ := fun h => (ne_of_lt hab) (hperm_inj h)
              rw [hg₂_k₀, hg₂_other (perm a) ha_ne]
              exact lt_trans (lt_of_le_of_lt (ha₀_below a hab) ha₀_lt) hlt
            · rw [hg₂_other (perm a) (fun h => ha (hperm_inj h)),
                hg₂_other (perm b) (fun h => hb (hperm_inj h))]
              exact hg₁_mono hab
        refine ⟨g₂, K₁ ∪ T₂, hK₁.union hT₂_cpt, hg₂_sm, fun x hx => ?_, hg₂_crit,
          fun x => (hg₂_nd x).trans (hg₁_nd x), hg₂_inj, hg₂_mono, fun k hk => ?_⟩
        · rw [hg₂_out x (fun h => hx (Or.inr h)), hg₁_out x (fun h => hx (Or.inl h))]
        · by_cases heq : k = k₀
          · rw [heq, hg₂_k₀]
          · rw [hg₂_other (perm k) (fun h => heq (hperm_inj h))]
            exact hg₁_ge k (by
              have hne_val : k.1 ≠ m - (d + 1) := fun h => heq (Fin.ext h)
              omega)
  obtain ⟨g₁, K₁, hK₁, hg₁_sm, hg₁_out, hg₁_crit, hg₁_nd, hg₁_inj, hg₁_mono, hg₁_ge_all⟩ :=
    hpass1 m le_rfl
  -- Pass 2 (left-to-right): now `t k ≤ g₁ (p (perm k))` for EVERY `k : Fin m`!
  -- Shift each `k = 0, ..., m - 1` DOWN to `t k` one by one!
  have hpass2 : ∀ d : ℕ, d ≤ m →
      ∃ (g₂ : M → ℝ) (K₂ : Set M),
        IsCompact K₂ ∧
        ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g₂ ∧
        (∀ x ∉ K₂, g₂ x = g₁ x) ∧
        {x : M | IsCriticalPt n g₂ x} = Set.range p ∧
        (∀ x : M, IsNondegenerateCrit n g₂ x ↔ IsNondegenerateCrit n g₁ x) ∧
        Function.Injective (fun s => g₂ (p s)) ∧
        StrictMono (fun k : Fin m => g₂ (p (perm k))) ∧
        (∀ k : Fin m, k.1 < d → g₂ (p (perm k)) = t k) ∧
        (∀ k : Fin m, t k ≤ g₂ (p (perm k))) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨g₁, ∅, isCompact_empty, hg₁_sm, fun _ _ => rfl, hg₁_crit, fun _ => Iff.rfl,
        hg₁_inj, hg₁_mono, fun k hk => by omega, fun k => hg₁_ge_all k (by omega)⟩
    | succ d ih =>
      intro hdm
      obtain ⟨g₂, K₂, hK₂, hg₂_sm, hg₂_out, hg₂_crit, hg₂_nd, hg₂_inj, hg₂_mono, hg₂_eq, hg₂_ge⟩ :=
        ih (Nat.le_of_succ_le hdm)
      let k₀ : Fin m := ⟨d, by omega⟩
      rcases eq_or_lt_of_le (hg₂_ge k₀) with heq | hgt
      · refine ⟨g₂, K₂, hK₂, hg₂_sm, hg₂_out, hg₂_crit, hg₂_nd, hg₂_inj, hg₂_mono, fun k hk => ?_, hg₂_ge⟩
        by_cases hkd : k.1 = d
        · have hk0 : k = k₀ := Fin.ext hkd; rw [hk0]; exact heq.symm
        · exact hg₂_eq k (by omega)
      · -- Shift `g₂ (p (perm k₀))` DOWN to `t k₀` inside `(a₀, b₀)` containing ONLY `p (perm k₀)`!
        have ha₀_ex : ∃ a₀ : ℝ, a₀ < t k₀ ∧
            ∀ k : Fin m, k < k₀ → g₂ (p (perm k)) ≤ a₀ := by
          by_cases hd0 : d = 0
          · exact ⟨t k₀ - 1, by linarith, fun k hk => by
              have : k.1 < d := hk; omega⟩
          · let kprev : Fin m := ⟨d - 1, by omega⟩
            have hprev_lt : kprev < k₀ := by change d - 1 < d; omega
            have hprev_eq : g₂ (p (perm kprev)) = t kprev := hg₂_eq kprev (by change d - 1 < d; omega)
            have hprev_lt_t : g₂ (p (perm kprev)) < t k₀ := by rw [hprev_eq]; exact ht_mono hprev_lt
            refine ⟨(g₂ (p (perm kprev)) + t k₀) / 2, by linarith, fun k hk => ?_⟩
            have hk_le : k ≤ kprev := by
              change k.1 ≤ d - 1
              have : k.1 < d := hk
              omega
            linarith [hg₂_mono.monotone hk_le]
        have hb₀_ex : ∃ b₀ : ℝ, g₂ (p (perm k₀)) < b₀ ∧
            ∀ k : Fin m, k₀ < k → b₀ ≤ g₂ (p (perm k)) := by
          by_cases hd_last : d + 1 = m
          · exact ⟨g₂ (p (perm k₀)) + 1, by linarith, fun k hk => by
              have : k.1 < m := k.2; have : d < k.1 := hk; omega⟩
          · let knext : Fin m := ⟨d + 1, by omega⟩
            have hnext_gt : k₀ < knext := by change d < d + 1; omega
            refine ⟨(g₂ (p (perm k₀)) + g₂ (p (perm knext))) / 2,
              by linarith [hg₂_mono hnext_gt], fun k hk => ?_⟩
            have hnext_le : knext ≤ k := by
              change d + 1 ≤ k.1
              have : d < k.1 := hk
              omega
            linarith [hg₂_mono.monotone hnext_le, hg₂_mono hnext_gt]
        obtain ⟨a₀, ha₀_lt, ha₀_below⟩ := ha₀_ex
        obtain ⟨b₀, hb₀_gt, hb₀_above⟩ := hb₀_ex
        have honly : ∀ s : Fin m, s ≠ perm k₀ → g₂ (p s) ∉ Set.Ioo a₀ b₀ := by
          intro s hs hmem
          obtain ⟨k, rfl⟩ := hperm_surj s
          have hkne : k ≠ k₀ := fun h => hs (congrArg perm h)
          rcases lt_or_gt_of_ne hkne with hlt' | hgt'
          · linarith [ha₀_below k hlt', hmem.1]
          · linarith [hb₀_above k hgt', hmem.2]
        obtain ⟨g₃, T₃, hT₃_cpt, hg₃_sm, hg₃_out, hg₃_crit, hg₃_nd, hg₃_k₀, hg₃_other, hg₃_inj⟩ :=
          milnor_single_crit_shift hg₂_sm hg₂_crit hg₂_inj (perm k₀)
            ⟨lt_trans ha₀_lt hgt, hb₀_gt⟩ ⟨ha₀_lt, lt_trans hgt hb₀_gt⟩ honly hShift
        have hg₃_mono : StrictMono (fun k : Fin m => g₃ (p (perm k))) := by
          intro a b hab
          dsimp only
          by_cases ha : a = k₀
          · rw [ha] at hab ⊢
            have hb_ne : perm b ≠ perm k₀ := fun h => (ne_of_gt hab) (hperm_inj h)
            rw [hg₃_k₀, hg₃_other (perm b) hb_ne]
            linarith [hgt, hb₀_gt, hb₀_above b hab]
          · by_cases hb : b = k₀
            · rw [hb] at hab ⊢
              have ha_ne : perm a ≠ perm k₀ := fun h => (ne_of_lt hab) (hperm_inj h)
              rw [hg₃_k₀, hg₃_other (perm a) ha_ne]
              exact lt_of_le_of_lt (ha₀_below a hab) ha₀_lt
            · rw [hg₃_other (perm a) (fun h => ha (hperm_inj h)),
                hg₃_other (perm b) (fun h => hb (hperm_inj h))]
              exact hg₂_mono hab
        refine ⟨g₃, K₂ ∪ T₃, hK₂.union hT₃_cpt, hg₃_sm, fun x hx => ?_, hg₃_crit,
          fun x => (hg₃_nd x).trans (hg₂_nd x), hg₃_inj, hg₃_mono, fun k hk => ?_, fun k => ?_⟩
        · rw [hg₃_out x (fun h => hx (Or.inr h)), hg₂_out x (fun h => hx (Or.inl h))]
        · by_cases heq : k = k₀
          · rw [heq, hg₃_k₀]
          · rw [hg₃_other (perm k) (fun h => heq (hperm_inj h))]
            exact hg₂_eq k (by have hne : k.1 ≠ d := fun h => heq (Fin.ext h); omega)
        · by_cases heq : k = k₀
          · rw [heq, hg₃_k₀]
          · rw [hg₃_other (perm k) (fun h => heq (hperm_inj h))]
            exact hg₂_ge k
  obtain ⟨g_self, K₂, hK₂, hgself_sm, hgself_out, hgself_crit, hgself_nd, _, _, hgself_eq, _⟩ :=
    hpass2 m le_rfl
  refine ⟨g_self, K₁ ∪ K₂, hK₁.union hK₂, hgself_sm, fun x hx => ?_, hgself_crit,
    fun x => (hgself_nd x).trans (hg₁_nd x), fun i => ?_⟩
  · rw [hgself_out x (fun h => hx (Or.inr h)), hg₁_out x (fun h => hx (Or.inl h))]
  · obtain ⟨k, rfl⟩ := hperm_surj i
    rw [hgself_eq k k.2]
    exact ht_Ioo k

end TwoPassCompactSelfIndexing

/-! ## Part 3 — Global Multi-Chamber Patching, Continuous Extension, 6 Closed Layers & `M_{5/2}` -/

section GlobalFiltrationAndMiddleLevel

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **Global Multi-Chamber Patching of Compactly-Supported Self-Indexed Chamber Functions**:
Given ANY `S : CappedCylinderSlabMorseStructure hU D eU δ`, exact count-preserving wall-avoiding
cuts `slabCut'`, and per-chamber compactly-modified self-indexed functions `fk` agreeing with
`g_base w = 6 * S.morseFun w - 1 / 2` outside a compact subset `K_mod k ⊆ chamberOpen k`, patches
them into ONE global `C^∞` function `f_global : CappedInterior U → ℝ` AND its continuous extension
`F_cyl : CappedCylinder U → ℝ` (`F_cyl = -1/2` on `M₀`, `F_cyl = 11/2` on `M₁`), proving:
1. `f_global` has IDENTICAL critical points to `S.morseFun` and self-indexed values in `(critIdx - 1/4, + 1/4)`,
2. ALL FIVE intermediate levels `1/2, 3/2, 5/2, 7/2, 9/2` are regular smooth, metrizable,
   second-countable 4-manifolds!
3. **`midEmb : {w : CappedInterior U // f_global w = 5 / 2} → CappedCylinder U` is a genuine
   `Topology.IsClosedEmbedding`**!
4. The 6 canonical closed layers `layer : Fin 6 → Set (CappedCylinder U)` cover `Set.univ` with
   `Set.range midEmb ⊆ (layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5)`! -/
theorem exists_global_self_indexed_cappedCylinder_filtration
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : CappedCylinderSlabMorseStructure hU D eU δ)
    (slabCut' : ℕ → ℝ)
    (hslab'_step : ∀ k : ℕ, slabCut' k + 3 / 8 ≤ slabCut' (k + 1))
    (hcrit_in_ch : ∀ w : CappedInterior U, IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w →
      ∃ k : ℕ, w ∈ (chamberOpen S.r_sm S.r_sm_continuous slabCut' k : Set (CappedInterior U)))
    (fk : ∀ k : ℕ, chamberOpen S.r_sm S.r_sm_continuous slabCut' k → ℝ)
    (K_mod : ∀ k : ℕ, Set (chamberOpen S.r_sm S.r_sm_continuous slabCut' k))
    (hK_cpt : ∀ k, IsCompact (K_mod k))
    (hfk_sm : ∀ k, ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fk k))
    (hfk_out : ∀ k (x : chamberOpen S.r_sm S.r_sm_continuous slabCut' k),
      x ∉ K_mod k → fk k x = 6 * S.morseFun x.1.1 - 1 / 2)
    (hfk_crit : ∀ k (x : chamberOpen S.r_sm S.r_sm_continuous slabCut' k),
      IsCriticalPt 5 (fk k) x ↔ IsCriticalPt 5 (S.morseFun ∘ Subtype.val) x.1)
    (hfk_self : ∀ k (x : chamberOpen S.r_sm S.r_sm_continuous slabCut' k),
      IsCriticalPt 5 (fk k) x →
      fk k x ∈ Set.Ioo (((S.critIdx x.1 : ℕ) : ℝ) - 1 / 4) (((S.critIdx x.1 : ℕ) : ℝ) + 1 / 4)) :
    ∃ (f_global : CappedInterior U → ℝ)
      (F_cyl : CappedCylinder U → ℝ)
      (hf_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f_global)
      (hreg_mid : ∀ w : CappedInterior U, f_global w = 5 / 2 → ¬ IsCriticalPt 5 f_global w)
      (layer : Fin 6 → Set (CappedCylinder U)),
      Continuous F_cyl ∧
      (∀ w : CappedInterior U, F_cyl w.1 = f_global w) ∧
      {w : CappedInterior U | IsCriticalPt 5 f_global w} =
        {w : CappedInterior U | IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w} ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 f_global w →
        f_global w ∈ Set.Ioo (((S.critIdx w : ℕ) : ℝ) - 1 / 4) (((S.critIdx w : ℕ) : ℝ) + 1 / 4)) ∧
      (∀ (j : Fin 5) (w : CappedInterior U),
        f_global w = (j : ℝ) + 1 / 2 → ¬ IsCriticalPt 5 f_global w) ∧
      (∀ k : Fin 6, IsClosed (layer k)) ∧
      (⋃ k : Fin 6, layer k) = Set.univ ∧
      Topology.IsClosedEmbedding
        (fun w : {w : CappedInterior U // f_global w = 5 / 2} => w.1.1) ∧
      Set.range (fun w : {w : CappedInterior U // f_global w = 5 / 2} => w.1.1) ⊆
        (layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5) ∧
      (let _ : ChartedSpace Euc4 {w : CappedInterior U // f_global w = 5 / 2} :=
          regularLevelChartedSpace (g := f_global) hf_sm hreg_mid;
        Nonempty (MetricSpace {w : CappedInterior U // f_global w = 5 / 2}) ∧
        SecondCountableTopology {w : CappedInterior U // f_global w = 5 / 2} ∧
        IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // f_global w = 5 / 2}) := by
  classical
  have hmono : StrictMono slabCut' :=
    strictMono_nat_of_lt_succ fun k => by linarith [hslab'_step k]
  have hslab_unbdd : ∀ n : ℕ, slabCut' 0 + (n : ℝ) * (3 / 8) ≤ slabCut' n := by
    intro n
    induction n with
    | zero => simp
    | succ r ih => push_cast; linarith [hslab'_step r]
  let ch := chamberOpen S.r_sm S.r_sm_continuous slabCut'
  let g_base_cyl : CappedCylinder U → ℝ := fun w => 6 * S.morseFun w - 1 / 2
  let g_base : CappedInterior U → ℝ := fun w => g_base_cyl w.1
  have hg_base_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g_base :=
    (contMDiff_const.mul S.morseFun_smooth_int).sub contMDiff_const
  let f_global : CappedInterior U → ℝ := fun w =>
    if h : ∃ k : ℕ, w ∈ (ch k : Set (CappedInterior U)) then
      fk h.choose ⟨w, h.choose_spec⟩
    else
      g_base w
  have hf_on_ch : ∀ (k : ℕ) (w : CappedInterior U) (hw : w ∈ (ch k : Set (CappedInterior U))),
      f_global w = fk k ⟨w, hw⟩ := by
    intro k w hw
    have hex : ∃ j : ℕ, w ∈ (ch j : Set (CappedInterior U)) := ⟨k, hw⟩
    have hkeq : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (chamberOpen_pairwiseDisjoint S.r_sm S.r_sm_continuous hmono hne)
        hex.choose_spec hw
    simp only [f_global, hex, ↓reduceDIte]
    subst hkeq; rfl
  let K_cyl : ℕ → Set (CappedCylinder U) := fun k =>
    (Subtype.val : CappedInterior U → CappedCylinder U) '' (Subtype.val '' K_mod k)
  have hK_cyl_cpt : ∀ k, IsCompact (K_cyl k) := fun k =>
    ((hK_cpt k).image continuous_subtype_val).image continuous_subtype_val
  have hK_cyl_sub_ch : ∀ k z, z ∈ K_cyl k →
      ∃ h : z ∈ {w : CappedCylinder U | (0 : ℝ) < w.1.2 ∧ (w.1.2 : ℝ) < 1},
        (⟨z, h⟩ : CappedInterior U) ∈ (ch k : Set (CappedInterior U)) := by
    rintro k _ ⟨w, ⟨y, _, rfl⟩, rfl⟩
    exact ⟨y.1.2, y.2⟩
  -- Global continuous extension `F_cyl : CappedCylinder U → ℝ`!
  let F_cyl : CappedCylinder U → ℝ := fun w =>
    if h : w ∈ CappedInterior U then
      f_global ⟨w, h⟩
    else
      g_base_cyl w
  have hF_int : ∀ w : CappedInterior U, F_cyl w.1 = f_global w := fun w => by
    dsimp only [F_cyl]
    rw [dite_eq_left w.2]
  have hF_outside : ∀ w : CappedCylinder U, (∀ k : ℕ, w ∉ K_cyl k) → F_cyl w = g_base_cyl w := by
    intro w hw
    by_cases hint : w ∈ CappedInterior U
    · dsimp only [F_cyl]
      rw [dite_eq_left hint]
      by_cases hex : ∃ k : ℕ, (⟨w, hint⟩ : CappedInterior U) ∈ (ch k : Set (CappedInterior U))
      · rcases hex with ⟨k, hwk⟩
        rw [hf_on_ch k ⟨w, hint⟩ hwk]
        refine hfk_out k ⟨⟨w, hint⟩, hwk⟩ fun hmem => hw k ⟨⟨w, hint⟩, ⟨⟨⟨w, hint⟩, hwk⟩, hmem, rfl⟩, rfl⟩
      · simp only [f_global, hex, ↓reduceDIte]; rfl
    · dsimp only [F_cyl]
      rw [dite_eq_right hint]
  -- Every point outside `⋃ k, K_cyl k` has an open neighborhood in `CappedCylinder U` on which `F_cyl = g_base_cyl`!
  have hF_loc_eq_base : ∀ w : CappedCylinder U,
      (∀ k : ℕ, w ∉ K_cyl k) →
      ∃ V : Set (CappedCylinder U), IsOpen V ∧ w ∈ V ∧ ∀ z ∈ V, F_cyl z = g_base_cyl z := by
    intro w hw
    obtain ⟨N, hN⟩ := exists_nat_gt (3 * (S.r_sm w - slabCut' 0) + 2)
    have hltN : S.r_sm w < slabCut' N := by linarith [hslab_unbdd N]
    let Bad : Set (CappedCylinder U) := ⋃ j ∈ Finset.range (N + 1), K_cyl j
    have hBad_closed : IsClosed Bad :=
      (Finset.finite_toSet _).isClosed_biUnion fun j _ => (hK_cyl_cpt j).isClosed
    let V : Set (CappedCylinder U) := {z : CappedCylinder U | S.r_sm z < slabCut' N} \ Bad
    have hV_open : IsOpen V :=
      (isOpen_lt S.r_sm_continuous continuous_const).sdiff hBad_closed
    have hw_V : w ∈ V := by
      refine ⟨hltN, fun hbad => ?_⟩
      rcases mem_iUnion₂.mp hbad with ⟨j, _, hwj⟩
      exact hw j hwj
    refine ⟨V, hV_open, hw_V, fun z hz => hF_outside z fun k hzk => ?_⟩
    by_cases hkN : k < N + 1
    · exact hz.2 (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkN, hzk⟩)
    · obtain ⟨hint, hch⟩ := hK_cyl_sub_ch k z hzk
      cases k with
      | zero => omega
      | succ r =>
        have hrN : N ≤ r := by omega
        have h1 : slabCut' N ≤ slabCut' r := hmono.monotone hrN
        have h2 : slabCut' r < S.r_sm z := hch.1
        have hz1 : S.r_sm z < slabCut' N := hz.1
        linarith
  -- Global `C^∞` smoothness of `f_global` on ALL of `CappedInterior U`!
  have hf_global_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f_global := by
    intro w
    by_cases hex : ∃ k : ℕ, w ∈ (ch k : Set (CappedInterior U))
    · rcases hex with ⟨k, hwk⟩
      have hfk_at : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fk k) ⟨w, hwk⟩ := hfk_sm k ⟨w, hwk⟩
      rw [← contMDiffAt_subtype_iff (U := ch k) (x := ⟨w, hwk⟩)]
      exact hfk_at.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => hf_on_ch k z.1 z.2)
    · have hwNotK : ∀ k : ℕ, w.1 ∉ K_cyl k := fun k hwk => by
        obtain ⟨hint, hch⟩ := hK_cyl_sub_ch k w.1 hwk
        exact hex ⟨k, hch⟩
      obtain ⟨V, hV_open, hwV, hV_eq⟩ := hF_loc_eq_base w.1 hwNotK
      refine (hg_base_sm w).congr_of_eventuallyEq ?_
      filter_upwards [(hV_open.preimage continuous_subtype_val).mem_nhds hwV] with z hz
      rw [← hF_int z, hV_eq z.1 hz]
  -- Continuity of `F_cyl` EVERYWHERE on `CappedCylinder U`!
  have hopen_int : IsOpen (CappedInterior U) :=
    (isOpen_lt continuous_const (continuous_cappedHeight U)).inter
      (isOpen_lt (continuous_cappedHeight U) continuous_const)
  have hF_cont : Continuous F_cyl := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hint : w ∈ CappedInterior U
    · have hcont_on : ContinuousOn F_cyl (CappedInterior U) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (CappedInterior U).domRestrict F_cyl = f_global := funext fun z => hF_int z
        rw [heq]
        exact hf_global_sm.continuous
      exact hcont_on.continuousAt (hopen_int.mem_nhds hint)
    · have hwNotK : ∀ k : ℕ, w ∉ K_cyl k := fun k hwk => hint (hK_cyl_sub_ch k w hwk).1
      obtain ⟨V, hV_open, hwV, hV_eq⟩ := hF_loc_eq_base w hwNotK
      have hg_cont : ContinuousAt g_base_cyl w :=
        ((continuous_const.mul S.morseFun_continuous).sub continuous_const).continuousAt
      exact hg_cont.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨V, hV_open.mem_nhds hwV, fun z hz => (hV_eq z hz).symm⟩)
  -- Helper: critical points of `g_base` match `S.morseFun ∘ Subtype.val`, and open submanifolds preserve `IsCriticalPt`.
  have hcrit_gbase : ∀ w : CappedInterior U,
      IsCriticalPt 5 g_base w ↔ IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w := by
    intro w
    let e := chartAt (Euc 5) w
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 5)) (n := ∞) w
    have hw_src := mem_chart_source (Euc 5) w
    rw [isCriticalPt_iff_chart he hw_src ((hg_base_sm w).of_le (by norm_num)),
      isCriticalPt_iff_chart he hw_src ((S.morseFun_smooth_int w).of_le (by norm_num))]
    have hf_diff : DifferentiableAt ℝ ((S.morseFun ∘ Subtype.val) ∘ e.symm) (e w) :=
      (contDiffAt_comp_chart_symm (n := 5) le_rfl he hw_src (S.morseFun_smooth_int w)).differentiableAt (by simp)
    have hcomp : g_base ∘ e.symm = fun y => (6 : ℝ) * ((S.morseFun ∘ Subtype.val) ∘ e.symm) y - 1 / 2 := rfl
    rw [hcomp]
    have hd : fderiv ℝ (fun y => (6 : ℝ) * ((S.morseFun ∘ Subtype.val) ∘ e.symm) y - 1 / 2) (e w) =
        (6 : ℝ) • fderiv ℝ ((S.morseFun ∘ Subtype.val) ∘ e.symm) (e w) :=
      ((hf_diff.hasFDerivAt.const_mul (6 : ℝ)).sub_const (1 / 2 : ℝ)).fderiv
    rw [hd]
    exact ⟨fun h0 => (smul_eq_zero.mp h0).resolve_left (by norm_num), fun h0 => by rw [h0, smul_zero]⟩
  have hcrit_open : ∀ (k : ℕ) (hfun : CappedInterior U → ℝ)
      (hsm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ hfun) (x : ch k),
      IsCriticalPt 5 (fun z : ch k => hfun z.1) x ↔ IsCriticalPt 5 hfun x.1 := by
    intro k hfun hsm x
    have hsm_sub : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fun z : ch k => hfun z.1) :=
      hsm.comp contMDiff_subtype_val
    have he1 := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 5)) (n := ∞) x
    have he2 := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 5)) (n := ∞) x.1
    rw [isCriticalPt_iff_chart he1 (mem_chart_source (Euc 5) x) ((hsm_sub x).of_le (by norm_num)),
      isCriticalPt_iff_chart he2 (mem_chart_source (Euc 5) x.1) ((hsm x.1).of_le (by norm_num))]
    have hval_chart : (chartAt (Euc 5) x) x = (chartAt (Euc 5) x.1) x.1 := rfl
    have hev : (fun z : ch k => hfun z.1) ∘ (chartAt (Euc 5) x).symm =ᶠ[𝓝 ((chartAt (Euc 5) x) x)]
        hfun ∘ (chartAt (Euc 5) x.1).symm := by
      filter_upwards [(chartAt (Euc 5) x).open_target.mem_nhds
        ((chartAt (Euc 5) x).map_source (mem_chart_source (Euc 5) x))] with y hy
      exact congrArg hfun ((chartAt (Euc 5) x.1).subtypeRestr_symm_eqOn ⟨x⟩ hy).symm
    rw [hev.fderiv_eq, hval_chart]
  -- Exact critical set equality!
  have hcrit_eq : {w : CappedInterior U | IsCriticalPt 5 f_global w} =
      {w : CappedInterior U | IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w} := by
    ext w
    simp only [mem_ofPred_eq]
    by_cases hex : ∃ k : ℕ, w ∈ (ch k : Set (CappedInterior U))
    · rcases hex with ⟨k, hwk⟩
      have heq_sub : (fun z : ch k => f_global z.1) = fk k := funext fun z => hf_on_ch k z.1 z.2
      rw [← (hcrit_open k f_global hf_global_sm ⟨w, hwk⟩), heq_sub, hfk_crit k ⟨w, hwk⟩]
    · have hwNotK : ∀ k : ℕ, w.1 ∉ K_cyl k := fun k hwk => hex ⟨k, (hK_cyl_sub_ch k w.1 hwk).2⟩
      obtain ⟨V, hV_open, hwV, hV_eq⟩ := hF_loc_eq_base w.1 hwNotK
      have hev : f_global =ᶠ[𝓝 w] g_base := by
        filter_upwards [(hV_open.preimage continuous_subtype_val).mem_nhds hwV] with z hz
        rw [← hF_int z, hV_eq z.1 hz]
      rw [isCriticalPt_congr_of_eventuallyEq hev, hcrit_gbase w]
  -- Self-indexing bounds & regularity of ALL FIVE intermediate levels `1/2, 3/2, 5/2, 7/2, 9/2`!
  have hself_Ioo : ∀ w : CappedInterior U, IsCriticalPt 5 f_global w →
      f_global w ∈ Set.Ioo (((S.critIdx w : ℕ) : ℝ) - 1 / 4) (((S.critIdx w : ℕ) : ℝ) + 1 / 4) := by
    intro w hcrit
    have hcrit_f : IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w :=
      (Set.ext_iff.mp hcrit_eq w).mp hcrit
    obtain ⟨k, hwk⟩ := hcrit_in_ch w hcrit_f
    have hfk_c : IsCriticalPt 5 (fk k) ⟨w, hwk⟩ := (hfk_crit k ⟨w, hwk⟩).mpr hcrit_f
    rw [hf_on_ch k w hwk]
    exact hfk_self k ⟨w, hwk⟩ hfk_c
  have hreg_five : ∀ (j : Fin 5) (w : CappedInterior U),
      f_global w = (j : ℝ) + 1 / 2 → ¬ IsCriticalPt 5 f_global w := by
    intro j w hw hcrit
    have hIoo := hself_Ioo w hcrit
    rw [hw] at hIoo
    have hlt_or_ge : (S.critIdx w).1 ≤ j.1 ∨ j.1 + 1 ≤ (S.critIdx w).1 := by omega
    rcases hlt_or_ge with hle | hge
    · have hcast : ((S.critIdx w : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle
      linarith [hIoo.2]
    · have hcast : (j : ℝ) + 1 ≤ ((S.critIdx w : ℕ) : ℝ) := by exact_mod_cast hge
      linarith [hIoo.1]
  have hreg_mid : ∀ w : CappedInterior U, f_global w = 5 / 2 → ¬ IsCriticalPt 5 f_global w :=
    fun w hw => hreg_five ⟨2, by omega⟩ w (by push_cast; linarith)
  -- The 6 canonical closed layers covering `CappedCylinder U`!
  let layer : Fin 6 → Set (CappedCylinder U) := fun k =>
    if k.1 = 0 then {w | F_cyl w ≤ 1 / 2}
    else if k.1 = 5 then {w | 9 / 2 ≤ F_cyl w}
    else {w | (k.1 : ℝ) - 1 / 2 ≤ F_cyl w ∧ F_cyl w ≤ (k.1 : ℝ) + 1 / 2}
  have hlayer_closed : ∀ k : Fin 6, IsClosed (layer k) := by
    intro k
    fin_cases k
    · exact isClosed_le hF_cont continuous_const
    · exact (isClosed_le continuous_const hF_cont).inter (isClosed_le hF_cont continuous_const)
    · exact (isClosed_le continuous_const hF_cont).inter (isClosed_le hF_cont continuous_const)
    · exact (isClosed_le continuous_const hF_cont).inter (isClosed_le hF_cont continuous_const)
    · exact (isClosed_le continuous_const hF_cont).inter (isClosed_le hF_cont continuous_const)
    · exact isClosed_le continuous_const hF_cont
  have hlayer_cover : (⋃ k : Fin 6, layer k) = Set.univ := by
    ext w
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases h0 : F_cyl w ≤ 1 / 2
    · exact ⟨⟨0, by omega⟩, by simpa [layer] using h0⟩
    · by_cases h1 : F_cyl w ≤ 3 / 2
      · exact ⟨⟨1, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h1⟩⟩
      · by_cases h2 : F_cyl w ≤ 5 / 2
        · exact ⟨⟨2, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h2⟩⟩
        · by_cases h3 : F_cyl w ≤ 7 / 2
          · exact ⟨⟨3, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h3⟩⟩
          · by_cases h4 : F_cyl w ≤ 9 / 2
            · exact ⟨⟨4, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h4⟩⟩
            · exact ⟨⟨5, by omega⟩, by simp only [layer]; norm_num; linarith⟩
  -- `midEmb` is a genuine `Topology.IsClosedEmbedding` with range `F_cyl ⁻¹' {5 / 2}`!
  let midEmb : {w : CappedInterior U // f_global w = 5 / 2} → CappedCylinder U := fun w => w.1.1
  have hmid_range : Set.range midEmb = F_cyl ⁻¹' {5 / 2} := by
    ext z
    simp only [mem_range, mem_preimage, mem_singleton_iff, midEmb]
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩
      rw [hF_int w, hw]
    · intro hz
      have hint : z ∈ CappedInterior U := by
        by_contra hnot
        have hEq : F_cyl z = g_base_cyl z := by dsimp only [F_cyl]; exact dite_eq_right hnot
        rw [hEq] at hz
        by_cases h0 : (0 : ℝ) < z.1.2
        · have h1 : ¬ (z.1.2 : ℝ) < 1 := fun h => hnot ⟨h0, h⟩
          have hw1 : (z.1.2 : ℝ) = 1 := le_antisymm z.1.2.2.2 (not_lt.mp h1)
          have hwU : z.1.1 ∈ U := by
            rcases z.2 with hlt | hxU
            · exact (h1 (Subtype.coe_lt_coe.mpr hlt)).elim
            · exact hxU
          have htop : S.morseFun z = 1 := by
            have hzeq : z = cappedTop U ⟨z.1.1, hwU⟩ := by
              apply Subtype.ext; apply Prod.ext; rfl; exact Subtype.ext hw1
            rw [hzeq, S.morseFun_top]
          dsimp [g_base_cyl] at hz; linarith
        · have hw0 : (z.1.2 : ℝ) = 0 := le_antisymm (not_lt.mp h0) z.1.2.2.1
          have hbot : S.morseFun z = 0 := by
            have hzeq : z = cappedBottom U z.1.1 := by
              apply Subtype.ext; apply Prod.ext; rfl; exact Subtype.ext hw0
            rw [hzeq, S.morseFun_bot]
          dsimp [g_base_cyl] at hz; linarith
      refine ⟨⟨⟨z, hint⟩, ?_⟩, rfl⟩
      rw [← hF_int ⟨z, hint⟩, hz]
  have hmid_closedEmb : Topology.IsClosedEmbedding midEmb := by
    refine ⟨⟨Topology.IsInducing.comp (g := Subtype.val) (f := Subtype.val) ⟨rfl⟩ ⟨rfl⟩,
      Subtype.val_injective.comp Subtype.val_injective⟩, ?_⟩
    rw [hmid_range]
    exact isClosed_singleton.preimage hF_cont
  have hmid_iface : Set.range midEmb ⊆ (layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5) := by
    rw [hmid_range]
    intro z (hz : F_cyl z = 5 / 2)
    refine ⟨Or.inr ?_, Or.inl (Or.inl ?_)⟩
    · simp only [layer]; norm_num; constructor <;> linarith
    · simp only [layer]; norm_num; constructor <;> linarith
  refine ⟨f_global, F_cyl, hf_global_sm, hreg_mid, layer, hF_cont, hF_int, hcrit_eq, hself_Ioo,
    hreg_five, hlayer_closed, hlayer_cover, hmid_closedEmb, hmid_iface, ?_⟩
  obtain ⟨hman, _⟩ := regular_level_is_smooth_4manifold (g := f_global) hf_global_sm hreg_mid
  exact ⟨⟨inferInstance⟩, inferInstance, hman⟩

end GlobalFiltrationAndMiddleLevel

/-! ## Part 4 — Complete `Controlled5DHandleDecomp` Assembly with Exact `counts_match` -/

section ConcreteDecompAssembly

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **Complete `Controlled5DHandleDecomp` Assembly with Exact `S.slabCount 0..5` Match**:
Given ANY `S : CappedCylinderSlabMorseStructure hU D eU δ`, a global self-indexed Morse filtration
from Part 3, chamber-trapped spread-1 handle-homology incidence matrices `inc₁..inc₅` satisfying
`∂² = 0` and `D_acyc`-local acyclicity (`IsLocallyAcyclic5D`), and pairwise-disjoint locally-finite
folded belt/attaching 2-spheres on the smooth regular middle level `M_{5/2}`, unconditionally
constructs `decomp : Controlled5DHandleDecomp (CappedCylinder U) P` satisfying
**`decomp.c₀ = S.slabCount 0 ∧ ... ∧ decomp.c₅ = S.slabCount 5`**! -/
def mkControlled5DHandleDecomp_of_selfIndexed
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : CappedCylinderSlabMorseStructure hU D eU δ)
    (f_global : CappedInterior U → ℝ)
    (hf_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f_global)
    (hreg_mid : ∀ w : CappedInterior U, f_global w = 5 / 2 → ¬ IsCriticalPt 5 f_global w)
    (layer : Fin 6 → Set (CappedCylinder U))
    (hlayer_closed : ∀ k : Fin 6, IsClosed (layer k))
    (hlayer_cover : (⋃ k : Fin 6, layer k) = Set.univ)
    (hmid_closedEmb : Topology.IsClosedEmbedding
      (fun w : {w : CappedInterior U // f_global w = 5 / 2} => w.1.1))
    (hmid_iface : Set.range (fun w : {w : CappedInterior U // f_global w = 5 / 2} => w.1.1) ⊆
      (layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5))
    -- Chamber-trapped spread-1 incidence matrices (`c_j = S.slabCount j`)
    (inc₁ : ∀ n, Fin (S.slabCount 1 n) → ∀ m, Fin (S.slabCount 0 m) → ℤ)
    (inc₂ : ∀ n, Fin (S.slabCount 2 n) → ∀ m, Fin (S.slabCount 1 m) → ℤ)
    (inc₃ : ∀ n, Fin (S.slabCount 3 n) → ∀ m, Fin (S.slabCount 2 m) → ℤ)
    (inc₄ : ∀ n, Fin (S.slabCount 4 n) → ∀ m, Fin (S.slabCount 3 m) → ℤ)
    (inc₅ : ∀ n, Fin (S.slabCount 5 n) → ∀ m, Fin (S.slabCount 4 m) → ℤ)
    (htrap₁ : ∀ (n : ℕ) i (m : ℕ) j, (1 : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₁ n i m j = 0)
    (htrap₂ : ∀ (n : ℕ) i (m : ℕ) j, (1 : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₂ n i m j = 0)
    (htrap₃ : ∀ (n : ℕ) i (m : ℕ) j, (1 : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₃ n i m j = 0)
    (htrap₄ : ∀ (n : ℕ) i (m : ℕ) j, (1 : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₄ n i m j = 0)
    (htrap₅ : ∀ (n : ℕ) i (m : ℕ) j, (1 : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₅ n i m j = 0)
    (hcomp₁₂ : ∀ n i r l,
      (∑ m ∈ Finset.Icc (n - 1) (n + 1), ∑ j : Fin (S.slabCount 1 m), inc₂ n i m j * inc₁ m j r l) = 0)
    (hcomp₂₃ : ∀ n i r l,
      (∑ m ∈ Finset.Icc (n - 1) (n + 1), ∑ j : Fin (S.slabCount 2 m), inc₃ n i m j * inc₂ m j r l) = 0)
    (hcomp₃₄ : ∀ n i r l,
      (∑ m ∈ Finset.Icc (n - 1) (n + 1), ∑ j : Fin (S.slabCount 3 m), inc₄ n i m j * inc₃ m j r l) = 0)
    (hcomp₄₅ : ∀ n i r l,
      (∑ m ∈ Finset.Icc (n - 1) (n + 1), ∑ j : Fin (S.slabCount 4 m), inc₅ n i m j * inc₄ m j r l) = 0)
    (D_acyc : ℕ)
    (hAcyc : IsLocallyAcyclic5D
      (mkChamberHandleComplex inc₁ inc₂ inc₃ inc₄ inc₅
        htrap₁ htrap₂ htrap₃ htrap₄ htrap₅ hcomp₁₂ hcomp₂₃ hcomp₃₄ hcomp₄₅) D_acyc)
    (beltSphere : (Σ n : ℕ, Fin (foldedRank2 (S.slabCount 0) (S.slabCount 2) (S.slabCount 4) (4 + 5 * D_acyc) n)) →
      Set {w : CappedInterior U // f_global w = 5 / 2})
    (attachingSphere : (Σ m : ℕ, Fin (foldedRank3 (S.slabCount 1) (S.slabCount 3) (S.slabCount 5) (4 + 5 * D_acyc) m)) →
      Set {w : CappedInterior U // f_global w = 5 / 2})
    (hbelt_disj : Pairwise (Disjoint on beltSphere))
    (hbelt_lf : LocallyFinite beltSphere)
    (hatt_disj : Pairwise (Disjoint on attachingSphere))
    (hatt_lf : LocallyFinite attachingSphere) :
    { decomp : Controlled5DHandleDecomp (CappedCylinder U) P //
      decomp.c₀ = S.slabCount 0 ∧ decomp.c₁ = S.slabCount 1 ∧ decomp.c₂ = S.slabCount 2 ∧
      decomp.c₃ = S.slabCount 3 ∧ decomp.c₄ = S.slabCount 4 ∧ decomp.c₅ = S.slabCount 5 } := by
  let _ : ChartedSpace Euc4 {w : CappedInterior U // f_global w = 5 / 2} :=
    regularLevelChartedSpace (g := f_global) hf_sm hreg_mid
  have hman : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // f_global w = 5 / 2} :=
    (regular_level_is_smooth_4manifold (g := f_global) hf_sm hreg_mid).1
  let C := mkChamberHandleComplex inc₁ inc₂ inc₃ inc₄ inc₅
    htrap₁ htrap₂ htrap₃ htrap₄ htrap₅ hcomp₁₂ hcomp₂₃ hcomp₃₄ hcomp₄₅
  let C' : Controlled5DChainComplex (S.slabCount 0) (S.slabCount 1) (S.slabCount 2)
      (S.slabCount 3) (S.slabCount 4) (S.slabCount 5) (4 + 5 * D_acyc) :=
    C.castSpread (by omega)
  let contr : Controlled5DContraction C' :=
    (exists_contraction_of_chamberComplex_localAcyclic C hAcyc).some
  exact ⟨{
    MiddleLevel := {w : CappedInterior U // f_global w = 5 / 2}
    metricMiddle := inferInstance
    scMiddle := inferInstance
    chartedMiddle := regularLevelChartedSpace (g := f_global) hf_sm hreg_mid
    smoothMiddle := hman
    rW := S.Wctrl.r
    continuous_rW := S.Wctrl.continuous_r
    proper_rW := S.Wctrl.proper_r
    layer := layer
    isClosed_layer := hlayer_closed
    cover_layers := hlayer_cover
    midEmb := fun w => w.1.1
    isClosedEmbedding_midEmb := hmid_closedEmb
    mid_in_interface := hmid_iface
    c₀ := S.slabCount 0
    c₁ := S.slabCount 1
    c₂ := S.slabCount 2
    c₃ := S.slabCount 3
    c₄ := S.slabCount 4
    c₅ := S.slabCount 5
    spread := 4 + 5 * D_acyc
    chainComplex := C'
    contraction := contr
    beltSphere := beltSphere
    attachingSphere := attachingSphere
    belt_disjoint := hbelt_disj
    belt_locallyFinite := hbelt_lf
    attaching_disjoint := hatt_disj
    attaching_locallyFinite := hatt_lf },
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end ConcreteDecompAssembly

end Poincare4DModern.Outer
