import Poincare4DModern.DiffTop.SardTransversality
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Pillar 2B Step 1B — Codimension-2 Non-Disconnection in 5D (`Pure23ClosurePart2A`)

Proves the pure geometric/topological non-disconnection lemmas used by 0/5-handle elimination:
1. `isPathConnected_convex_posVol_diff_3dTrace_euc5`: removing any countable union of
   `DifferentiableOn` images of `Euc 3` from any convex subset `E ⊆ Euc 5` of positive Lebesgue
   measure leaves a **path-connected** set (via the 4D cone `ℝ × Euc 3 → Euc 5` and
   `volume_image_eq_zero_of_lt (by decide : 4 < 5)`).
2. `isPreconnected_ball_diff_3dTrace_euc5` & `isPreconnected_halfBall_diff_3dTrace_euc5`:
   immediate specializations to interior 5-balls and boundary/wall 5-half-balls.
3. `eq_empty_of_isClopen_diff_codim2_disj_ground` & `eq_empty_of_isClopen_retract_disj_ground`:
   pure point-set topology showing that if every connected component of `K` meets `M₀`, `Z ⊆ K` is
   closed disjoint from `M₀` with locally preconnected dense complements `V \ Z`, and `π : K \ Z → L`
   is a continuous retraction fixing `M₀ ⊆ L`, then NO nonempty clopen subset of `L` can be disjoint
   from `M₀`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5
private abbrev Euc4' := Poincare4DModern.DiffTop.Euc 4
private abbrev Euc3 := Poincare4DModern.DiffTop.Euc 3

/-! ## Part 1 — 3D Traces in 5D Do Not Disconnect Convex Positive-Volume Sets -/

/-- A subset `Z` of a smooth 5-manifold is a smooth 3D trace if it is covered by countably many
`MDifferentiableOn` images of `Euc 3`. -/
def IsSmooth3DTrace5D {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M] (Z : Set M) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (s : ι → Set Euc3) (φ : ι → Euc3 → M),
    (∀ i, MDifferentiableOn (𝓘(ℝ, Euc3)) (𝓘(ℝ, Euc5)) (φ i) (s i)) ∧
    Z ⊆ ⋃ i : ι, φ i '' s i

/-- Drop the 0-th coordinate `Euc 4 →L[ℝ] Euc 3`. -/
private def drop0Euc4 : Euc4' →L[ℝ] Euc3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin 3 =>
      EuclideanSpace.proj (𝕜 := ℝ) (j.succ))

/-- Insert a 0-th coordinate `ℝ × Euc 3 → Euc 4`. -/
private def insert0Euc4 (t : ℝ) (x : Euc3) : Euc4' :=
  WithLp.toLp 2 (Fin.cons t (fun j : Fin 3 => x j))

private lemma drop0Euc4_insert0Euc4 (t : ℝ) (x : Euc3) :
    drop0Euc4 (insert0Euc4 t x) = x := by
  ext j
  simp [drop0Euc4, insert0Euc4]

private lemma insert0Euc4_zero (t : ℝ) (x : Euc3) :
    (insert0Euc4 t x) 0 = t := by
  simp [insert0Euc4]

/-- **Core 5D Codimension-2 Non-Disconnection Theorem**:
Removing any countable union `Z` of `DifferentiableOn` images of `Euc 3` from ANY convex subset
`E ⊆ Euc 5` with `volume E ≠ 0` leaves a **path-connected** set! -/
theorem isPathConnected_convex_posVol_diff_3dTrace_euc5
    {E : Set Euc5} (hE_conv : Convex ℝ E) (hE_vol : volume E ≠ 0)
    {ι : Type*} [Countable ι] {s : ι → Set Euc3} {φ : ι → Euc3 → Euc5}
    (hφ : ∀ i, DifferentiableOn ℝ (φ i) (s i))
    {Z : Set Euc5} (hZ_sub : Z ⊆ ⋃ i : ι, φ i '' s i) :
    IsPathConnected (E \ Z) := by
  have hZ_null : volume Z = 0 :=
    measure_mono_null hZ_sub
      (measure_iUnion_null fun i => volume_image_eq_zero_of_lt (by decide : 3 < 5) (hφ i))
  have hEZ_ne : (E \ Z).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    exact hE_vol (measure_mono_null hemp hZ_null)
  obtain ⟨u₀, hu₀⟩ := hEZ_ne
  refine ⟨u₀, hu₀, fun {v} hv => ?_⟩
  -- For any anchor `a ∈ E \ Z`, the cone `{(t, x) | 1 ≤ t, x ∈ s i} ↦ a + t • (φ i x - a)` is a 4D
  -- differentiable image in `Euc 5`, hence has Lebesgue measure zero!
  let dom : ι → Set Euc4' := fun i => {z : Euc4' | 1 ≤ z 0 ∧ drop0Euc4 z ∈ s i}
  let cone : Euc5 → ι → Euc4' → Euc5 := fun a i z => a + (z 0) • (φ i (drop0Euc4 z) - a)
  have hcone_diff : ∀ (a : Euc5) (i : ι), DifferentiableOn ℝ (cone a i) (dom i) := by
    intro a i
    have hproj0 : DifferentiableOn ℝ (fun z : Euc4' => z 0) (dom i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiable.differentiableOn
    have hcomp : DifferentiableOn ℝ (fun z : Euc4' => φ i (drop0Euc4 z)) (dom i) :=
      (hφ i).comp drop0Euc4.differentiable.differentiableOn (fun z hz => hz.2)
    exact (differentiableOn_const a).add (hproj0.smul (hcomp.sub (differentiableOn_const a)))
  let Bad : Set Euc5 := (⋃ i : ι, cone u₀ i '' dom i) ∪ (⋃ i : ι, cone v i '' dom i)
  have hBad_null : volume Bad = 0 :=
    measure_union_null
      (measure_iUnion_null fun i => volume_image_eq_zero_of_lt (by decide : 4 < 5) (hcone_diff u₀ i))
      (measure_iUnion_null fun i => volume_image_eq_zero_of_lt (by decide : 4 < 5) (hcone_diff v i))
  have hgood_ne : (E \ Bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    exact hE_vol (measure_mono_null hemp hBad_null)
  obtain ⟨w, hwE, hwNotBad⟩ := hgood_ne
  have hseg_avoid : ∀ (a : Euc5), a ∈ E \ Z → (∀ i, w ∉ cone a i '' dom i) →
      ∀ t : unitInterval, (1 - (t : ℝ)) • a + (t : ℝ) • w ∈ E \ Z := by
    intro a ha hwa t
    refine ⟨hE_conv ha.1 hwE (sub_nonneg.mpr t.2.2) t.2.1 (by ring), fun hmem => ?_⟩
    by_cases ht0 : (t : ℝ) = 0
    · simp only [ht0, sub_zero, one_smul, zero_smul, add_zero] at hmem
      exact ha.2 hmem
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      rcases Set.mem_iUnion.mp (hZ_sub hmem) with ⟨i, x, hxs, hEq⟩
      apply hwa i
      refine ⟨insert0Euc4 (t : ℝ)⁻¹ x, ⟨one_le_inv₀ ht_pos |>.mpr t.2.2, by rwa [drop0Euc4_insert0Euc4]⟩, ?_⟩
      dsimp only [cone]
      rw [insert0Euc4_zero, drop0Euc4_insert0Euc4, hEq]
      have hsub : (1 - (t : ℝ)) • a + (t : ℝ) • w - a = (t : ℝ) • (w - a) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, add_sub_cancel]
  have hw_not_u₀ : ∀ i, w ∉ cone u₀ i '' dom i := fun i hi =>
    hwNotBad (Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩))
  have hw_not_v : ∀ i, w ∉ cone v i '' dom i := fun i hi =>
    hwNotBad (Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩))
  have hseg1 := hseg_avoid u₀ hu₀ hw_not_u₀
  have hseg2 := hseg_avoid v hv hw_not_v
  let p₁ : Path u₀ w := {
    toFun := fun t => (1 - (t : ℝ)) • u₀ + (t : ℝ) • w
    continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
    source' := by simp
    target' := by simp }
  let p₂ : Path w v := {
    toFun := fun t => (1 - (unitInterval.symm t : ℝ)) • v + (unitInterval.symm t : ℝ) • w
    continuous_toFun :=
      ((continuous_const.sub (continuous_subtype_val.comp unitInterval.continuous_symm)).smul continuous_const).add
        ((continuous_subtype_val.comp unitInterval.continuous_symm).smul continuous_const)
    source' := by simp
    target' := by simp }
  refine ⟨p₁.trans p₂, fun t => ?_⟩
  rw [Path.trans_apply]; split_ifs
  · exact hseg1 _
  · exact hseg2 _

/-- Removing any 3D trace from an open 5-ball leaves a preconnected dense subset. -/
theorem isPreconnected_ball_diff_3dTrace_euc5
    {c : Euc5} {r : ℝ} (hr : 0 < r)
    {ι : Type*} [Countable ι] {s : ι → Set Euc3} {φ : ι → Euc3 → Euc5}
    (hφ : ∀ i, DifferentiableOn ℝ (φ i) (s i))
    {Z : Set Euc5} (hZ_sub : Z ⊆ ⋃ i : ι, φ i '' s i) :
    IsPreconnected (Metric.ball c r \ Z) ∧ (Metric.ball c r \ Z).Nonempty := by
  have hvol : volume (Metric.ball c r) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hr)
  have hpc := isPathConnected_convex_posVol_diff_3dTrace_euc5 (convex_ball c r) hvol hφ hZ_sub
  exact ⟨hpc.isConnected.isPreconnected, hpc.nonempty⟩

/-- Removing any 3D trace from a convex half-ball `{y ∈ ball c r | 0 ≤ y j}` (or `y j ≤ 0`)
containing a nonempty open ball leaves a preconnected dense subset. -/
theorem isPreconnected_halfBall_diff_3dTrace_euc5
    {c : Euc5} {r : ℝ} (hr : 0 < r) (j : Fin 5) (sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    {ι : Type*} [Countable ι] {s : ι → Set Euc3} {φ : ι → Euc3 → Euc5}
    (hφ : ∀ i, DifferentiableOn ℝ (φ i) (s i))
    {Z : Set Euc5} (hZ_sub : Z ⊆ ⋃ i : ι, φ i '' s i) :
    let H : Set Euc5 := Metric.ball c r ∩ {y : Euc5 | 0 ≤ sign * (y j - c j)}
    IsPreconnected (H \ Z) ∧ (H \ Z).Nonempty := by
  intro H
  have hH_conv : Convex ℝ H := by
    refine (convex_ball c r).inter ?_
    intro x hx y hy a b ha hb hab
    change 0 ≤ sign * ((a • x + b • y) j - c j)
    have h1 : (a • x + b • y) j - c j = a * (x j - c j) + b * (y j - c j) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc a * x j + b * y j - c j = a * x j + b * y j - (a + b) * c j := by rw [hab, one_mul]
        _ = a * (x j - c j) + b * (y j - c j) := by ring
    rw [h1, mul_add]
    have hx' : 0 ≤ sign * (x j - c j) := hx
    have hy' : 0 ≤ sign * (y j - c j) := hy
    nlinarith
  have hH_vol : volume H ≠ 0 := by
    let c' : Euc5 := c + (sign * (r / 2)) • EuclideanSpace.single j (1 : ℝ)
    have hsub : Metric.ball c' (r / 4) ⊆ H := by
      intro y hy
      have hdist : ‖y - c'‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hcc' : ‖c' - c‖ = r / 2 := by
        have h1 : c' - c = (sign * (r / 2)) • EuclideanSpace.single j (1 : ℝ) := by simp [c']
        rw [h1, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one,
          abs_mul, abs_of_pos (half_pos hr)]
        rcases hsign with rfl | rfl <;> simp
      constructor
      · rw [Metric.mem_ball, dist_eq_norm]
        calc ‖y - c‖ = ‖(y - c') + (c' - c)‖ := by abel_nf
          _ ≤ ‖y - c'‖ + ‖c' - c‖ := norm_add_le _ _
          _ < r / 4 + r / 2 := by linarith
          _ < r := by linarith
      · change 0 ≤ sign * (y j - c j)
        have hcoord : |y j - c' j| ≤ ‖y - c'‖ := by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - c') j
        have hc'j : c' j = c j + sign * (r / 2) := by
          simp [c', PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
        rw [hc'j] at hcoord
        have hbd := abs_le.mp (le_trans hcoord hdist.le)
        rcases hsign with rfl | rfl <;> nlinarith
    have hne0 : volume (Metric.ball c' (r / 4)) ≠ 0 :=
      Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr (by linarith))
    exact fun h0 => hne0 (measure_mono_null hsub h0)
  have hpc := isPathConnected_convex_posVol_diff_3dTrace_euc5 hH_conv hH_vol hφ hZ_sub
  exact ⟨hpc.isConnected.isPreconnected, hpc.nonempty⟩

/-! ## Part 2 — Pure Point-Set Topology: Non-Disconnection Under Codimension-2 Cuts & Retractions -/

/-- **Codimension-2 Clopen Vanishing Lemma**:
Let `K` be a topological space with ground set `M₀ ⊆ K` meeting every connected component of `K`.
Suppose `Z ⊆ K` is closed and disjoint from `M₀` such that:
1. `K \ Z` is dense in `K`, and
2. every `z ∈ Z` has an open neighborhood `V ∋ z` in `K` with `IsPreconnected (V \ Z)`.
Then ANY clopen subset `C` of `K \ Z` (in the subspace topology) disjoint from `M₀` is EMPTY! -/
theorem eq_empty_of_isClopen_diff_codim2_disj_ground
    {K : Type*} [TopologicalSpace K]
    {M₀ Z : Set K} (hZ_closed : IsClosed Z) (hM₀_disj : Disjoint M₀ Z)
    (hground : ∀ x : K, (connectedComponent x ∩ M₀).Nonempty)
    (hdense : Dense (Zᶜ : Set K))
    (hloc_conn : ∀ z ∈ Z, ∃ V : Set K, IsOpen V ∧ z ∈ V ∧ IsPreconnected (V \ Z))
    {C : Set (Zᶜ : Set K)} (hC_clopen : IsClopen C)
    (hC_disj : ∀ x : (Zᶜ : Set K), x.1 ∈ M₀ → x ∉ C) :
    C = ∅ := by
  let A : Set K := Subtype.val '' C
  let B : Set K := Subtype.val '' Cᶜ
  have hZc_open : IsOpen (Zᶜ : Set K) := hZ_closed.isOpen_compl
  have hA_open : IsOpen A := hZc_open.isOpenMap_subtype_val C hC_clopen.isOpen
  have hB_open : IsOpen B := hZc_open.isOpenMap_subtype_val Cᶜ hC_clopen.isClosed.isOpen_compl
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxC, rfl⟩ ⟨y, hyC, hxy⟩
    exact hyC (Subtype.ext hxy ▸ hxC)
  have hAB_union : A ∪ B = Zᶜ := by
    ext x; constructor
    · rintro (⟨y, _, rfl⟩ | ⟨y, _, rfl⟩) <;> exact y.2
    · intro hx
      by_cases hmem : (⟨x, hx⟩ : (Zᶜ : Set K)) ∈ C
      · exact Or.inl ⟨⟨x, hx⟩, hmem, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, hmem, rfl⟩
  -- `closure A` and `closure B` are DISJOINT everywhere in `K`!
  have hcl_disj : Disjoint (closure A) (closure B) := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    by_cases hzZ : z ∈ Z
    · obtain ⟨V, hV_open, hzV, hVZ_conn⟩ := hloc_conn z hzZ
      have hcov : V \ Z ⊆ A ∪ B := by
        intro w hw; rw [hAB_union]; exact hw.2
      have hdisjV : (V \ Z ∩ (A ∩ B)).Nonempty → False := fun ⟨w, _, hA, hB⟩ =>
        Set.disjoint_left.mp hAB_disj hA hB
      have hsplit := hVZ_conn A B hA_open hB_open hcov
      have hVA : (V \ Z ∩ A).Nonempty := by
        obtain ⟨w, hwV, hwA⟩ := mem_closure_iff.mp hzA V hV_open hzV
        rcases hwA with ⟨y, hyC, rfl⟩
        exact ⟨y.1, ⟨hwV, y.2⟩, ⟨y, hyC, rfl⟩⟩
      have hVB : (V \ Z ∩ B).Nonempty := by
        obtain ⟨w, hwV, hwB⟩ := mem_closure_iff.mp hzB V hV_open hzV
        rcases hwB with ⟨y, hyC, rfl⟩
        exact ⟨y.1, ⟨hwV, y.2⟩, ⟨y, hyC, rfl⟩⟩
      exact hdisjV (hsplit hVA hVB)
    · have hzZc : z ∈ Zᶜ := hzZ
      rw [← hAB_union] at hzZc
      rcases hzZc with hzA' | hzB'
      · obtain ⟨w, hwA, hwB⟩ := mem_closure_iff.mp hzB A hA_open hzA'
        exact Set.disjoint_left.mp hAB_disj hwA hwB
      · obtain ⟨w, hwB, hwA⟩ := mem_closure_iff.mp hzA B hB_open hzB'
        exact Set.disjoint_left.mp hAB_disj hwA hwB
  have hcl_union : closure A ∪ closure B = Set.univ := by
    rw [← closure_union, hAB_union, hdense.closure_eq]
  have hclA_clopen : IsClopen (closure A) := by
    refine ⟨isClosed_closure, ?_⟩
    have hEq : closure A = (closure B)ᶜ := by
      ext x; constructor
      · intro hxA hxB; exact Set.disjoint_left.mp hcl_disj hxA hxB
      · intro hnotB
        have hx : x ∈ closure A ∪ closure B := by rw [hcl_union]; trivial
        exact hx.resolve_right hnotB
    rw [hEq]; exact isClosed_closure.isOpen_compl
  have hclA_disj_M₀ : Disjoint (closure A) M₀ := by
    rw [Set.disjoint_left]
    intro x hxcl hxM₀
    have hxZc : x ∈ Zᶜ := Set.disjoint_left.mp hM₀_disj hxM₀
    have hxB : x ∈ B := ⟨⟨x, hxZc⟩, hC_disj ⟨x, hxZc⟩ hxM₀, rfl⟩
    exact Set.disjoint_left.mp hcl_disj hxcl (subset_closure hxB)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hxC
  have hxclA : x.1 ∈ closure A := subset_closure ⟨x, hxC, rfl⟩
  obtain ⟨m, hm_comp, hm_M₀⟩ := hground x.1
  have hcomp_sub : connectedComponent x.1 ⊆ closure A := by
    have hconn : IsPreconnected (connectedComponent x.1) := isPreconnected_connectedComponent
    by_contra hnot
    obtain ⟨y, hy_comp, hy_not⟩ := Set.not_subset.mp hnot
    have hsplit := hconn (closure A) (closure A)ᶜ hclA_clopen.isOpen hclA_clopen.isClosed.isOpen_compl
      (fun w _ => em (w ∈ closure A))
      ⟨x.1, mem_connectedComponent, hxclA⟩ ⟨y, hy_comp, hy_not⟩
    rcases hsplit with ⟨w, _, hw1, hw2⟩
    exact hw2 hw1
  exact Set.disjoint_left.mp hclA_disj_M₀ (hcomp_sub hm_comp) hm_M₀

/-- **Retraction Corollary**:
If `π : (Zᶜ : Set K) → L` is a continuous retraction onto `L ⊆ K` (`M₀ ⊆ L`, `Z ∩ L = ∅`,
`∀ x ∈ L, π ⟨x, _⟩ = ⟨x, _⟩`), then NO nonempty clopen subset `B ⊆ L` can be disjoint from `M₀`! -/
theorem eq_empty_of_isClopen_retract_disj_ground
    {K : Type*} [TopologicalSpace K]
    {M₀ Z L : Set K} (hZ_closed : IsClosed Z) (hM₀_L : M₀ ⊆ L) (hL_disj : Disjoint L Z)
    (hground : ∀ x : K, (connectedComponent x ∩ M₀).Nonempty)
    (hdense : Dense (Zᶜ : Set K))
    (hloc_conn : ∀ z ∈ Z, ∃ V : Set K, IsOpen V ∧ z ∈ V ∧ IsPreconnected (V \ Z))
    (π : (Zᶜ : Set K) → L) (hπ_cont : Continuous π)
    (hπ_fix : ∀ x : L, π ⟨x.1, Set.disjoint_left.mp hL_disj x.2⟩ = x)
    {B : Set L} (hB_clopen : IsClopen B)
    (hB_disj : ∀ x : L, x.1 ∈ M₀ → x ∉ B) :
    B = ∅ := by
  have hC_emp : π ⁻¹' B = ∅ :=
    eq_empty_of_isClopen_diff_codim2_disj_ground hZ_closed (hL_disj.mono_left hM₀_L) hground hdense hloc_conn
      (hB_clopen.preimage hπ_cont) (fun x hxM hxpre => by
        have hxL : x.1 ∈ L := hM₀_L hxM
        have hfix := hπ_fix ⟨x.1, hxL⟩
        have hxEq : x = ⟨x.1, Set.disjoint_left.mp hL_disj hxL⟩ := Subtype.ext rfl
        rw [Set.mem_preimage, hxEq, hfix] at hxpre
        exact hB_disj ⟨x.1, hxL⟩ hxM hxpre)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hxB
  have hmem : (⟨x.1, Set.disjoint_left.mp hL_disj x.2⟩ : (Zᶜ : Set K)) ∈ π ⁻¹' B := by
    rw [Set.mem_preimage, hπ_fix x]; exact hxB
  rw [hC_emp] at hmem
  exact hmem

#print axioms isPathConnected_convex_posVol_diff_3dTrace_euc5
#print axioms isPreconnected_ball_diff_3dTrace_euc5
#print axioms isPreconnected_halfBall_diff_3dTrace_euc5
#print axioms eq_empty_of_isClopen_diff_codim2_disj_ground
#print axioms eq_empty_of_isClopen_retract_disj_ground

end Poincare4DModern.Outer
