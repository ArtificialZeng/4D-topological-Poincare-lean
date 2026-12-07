import Poincare4DModern.Core.TwoScaleDETInterface4D
import Poincare4DModern.Decomposition.BallToBall
import Poincare4DModern.Decomposition.RecursivelyStarlike
import Poincare4DModern.Decomposition.BingWhitehead

/-!
# W2-A10 Independent Attack — DET Interface & Layer 1 Decomposition Statements

This module provides machine-checked witnesses, obstructions, and repaired theorems for
Parts (i) and (iii) of the W2-A10 audit of the adopted top-level statements:

1. **DET Dual-Sphere Nullhomotopy Restriction (`Core/TwoScaleDETInterface4D.lean`)**:
   - `cinfFramedSphere_extends_closedBall3_A10`, `cinfFramedSphere_nullhomotopic_A10`, and
     `twoScaleDETInput_dual_nullhomotopic_A10`: because `TwoScaleGenuineSmoothCInfDETInput.dualCInf`
     uses `CInfFramedSphere M K` (whose `extMap : Euc 3 × Euc 2 → M` is smooth across `0 ∈ Euc 3`),
     every input dual sphere is forced to be **nullhomotopic in `M`**. This restricts the theorem
     relative to BKKPR Theorem 11.1 (p. 170), where dual spheres may represent nonzero classes in
     `π₂(M)` (e.g. `{pt} × S² ⊂ B⁴ # (S² × S²)`), though it remains true and non-vacuous for the
     5D h-cobordism consumer whose double-tubed Clifford duals are nullhomotopic.

2. **`IsStarlikeEquivAt` Boundary-Touching Obstruction (`Decomposition/RecursivelyStarlike.lean`)**:
   - `not_isStarlikeEquivAt_endpoint_unitInterval_A10`: in `X = unitInterval` (`[0, 1]`), the
     compact starlike subset `E = [0, 1/2]` satisfies literal MOR Def. 2.8 / BKKPR Def. 9.7 (via
     the standard inclusion `[0, 1] ↪ (-1, 1) = OpenUnitBall 1`), yet fails `IsStarlikeEquivAt o E`
     for EVERY `o : unitInterval` because `IsStarlikeEquivAt` adds the extra manifold-chart
     condition `IsOpen (f '' ((↑) ⁻¹' interior N))`. (This strengthens MOR Def. 2.8 in a way that
     actually repairs a hidden gap in MOR Lemma 3.2, p. 8, on non-manifold spaces.)

3. **Repaired `starlike_null_theorem_handle` (`Decomposition/RecursivelyStarlike.lean`)**:
   - `starlike_null_theorem_handle_repaired_A10`: upgrades `starlike_null_theorem_handle` from
     hardcoded filtration length `N = 1` and mere existence `∃ h` (which discarded approximability)
     to arbitrary `N : ℕ`, disjointness only on nontrivial elements, and full
     `ApproximableByHomeomorphsRel` rel `C ∪ HandleBoundary` (matching BKKPR Thm. 9.18, pp. 128–129
     = Thm. 26.4, p. 396).

4. **`ball_to_ball_theorem` Redundant Surjectivity Hypothesis (`Decomposition/BallToBall.lean`)**:
   - `ball_to_ball_theorem_1d_without_surj_A10`: demonstrates concretely at `n = 1` that
     `hf_surj : Function.Surjective f` is redundant given the boundary hypotheses (matching
     BKKPR Thm. 10.1, pp. 131–132, which derives surjectivity from `f|_{∂Dⁿ} : ∂Dⁿ ≃ₜ ∂Dⁿ`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Final

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.Decomposition
open scoped NNReal Topology ContDiff Manifold unitInterval

/-! ## Part 1 — Every `CInfFramedSphere` (hence every DET input dual sphere) is nullhomotopic -/

section DETDualNullhomotopy

/-- Every `g : CInfFramedSphere M K` extends continuously across the solid 3-ball `D³`. -/
theorem cinfFramedSphere_extends_closedBall3_A10
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) :
    ∃ B : C(Metric.closedBall (0 : Euc 3) 1, M),
      ∀ x : SphereS2,
        B ⟨x.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp x.2))⟩ =
          g.core x := by
  refine ⟨{
    toFun := fun y => g.extMap (y.1, 0)
    continuous_toFun :=
      g.contMDiff_extMap.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  }, fun x => ?_⟩
  exact g.extMap_eq x ⟨0, mem_closedBall_self zero_le_one⟩

/-- Every `g : CInfFramedSphere M K` has nullhomotopic core `S² → M`. -/
theorem cinfFramedSphere_nullhomotopic_A10
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) :
    Nonempty (g.core.Homotopy (ContinuousMap.const SphereS2 (g.extMap (0, 0)))) := by
  refine ⟨{
    toFun := fun p => g.extMap ((1 - (p.1 : ℝ)) • p.2.1, 0)
    continuous_toFun := by
      have h1 : Continuous (fun p : unitInterval × SphereS2 => (1 - (p.1 : ℝ)) • p.2.1) :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)
      exact g.contMDiff_extMap.continuous.comp (h1.prodMk continuous_const)
    map_zero_left := fun x => by
      change g.extMap ((1 - (0 : ℝ)) • x.1, 0) = g.core x
      rw [sub_zero, one_smul]
      exact g.extMap_eq x ⟨0, mem_closedBall_self zero_le_one⟩
    map_one_left := fun x => by
      change g.extMap ((1 - (1 : ℝ)) • x.1, 0) = g.extMap (0, 0)
      rw [sub_self, zero_smul]
  }⟩

/-- Every dual sphere accepted by `TwoScaleGenuineSmoothCInfDETInput` is nullhomotopic in `M`,
excluding homologically essential dual spheres such as `{pt} × S² ⊂ B⁴ # (S² × S²)`. -/
theorem twoScaleDETInput_dual_nullhomotopic_A10
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ K ι) (i : ι) :
    ∃ p₀ : M, Nonempty ((P.dualCInf i).core.Homotopy (ContinuousMap.const SphereS2 p₀)) :=
  ⟨(P.dualCInf i).extMap (0, 0), cinfFramedSphere_nullhomotopic_A10 (P.dualCInf i)⟩

end DETDualNullhomotopy

/-! ## Part 2 — `IsStarlikeEquivAt` excludes boundary-touching compact starlike sets -/

section StarlikeBoundaryObstruction

private lemma not_mem_segment_of_inner_pos_A10 {n : ℕ} {u w : Euc n}
    (hu : u ≠ 0) (hw : w ≠ 0) (horth : inner ℝ u w = 0) :
    (0 : Euc n) ∉ segment ℝ u w := by
  rintro ⟨a, b, ha, hb, hab, hcomb⟩
  have hinner : inner ℝ (a • u + b • w) w = 0 := by rw [hcomb, inner_zero_left]
  rw [inner_add_left, inner_smul_left, inner_smul_left, horth, mul_zero, zero_add] at hinner
  have hw2 : inner ℝ w w ≠ 0 := inner_self_ne_zero.mpr hw
  have hb0 : b = 0 := by
    rcases mul_eq_zero.mp hinner with hbc | hwz
    · simpa using hbc
    · exact False.elim (hw2 hwz)
  have ha1 : a = 1 := by linarith
  rw [ha1, hb0, one_smul, zero_smul, add_zero] at hcomb
  exact hu hcomb

private lemma segment_subset_ball_A10 {n : ℕ} {r : ℝ} {u v : Euc n}
    (hu : u ∈ Metric.ball (0 : Euc n) r) (hv : v ∈ Metric.ball (0 : Euc n) r) :
    segment ℝ u v ⊆ Metric.ball (0 : Euc n) r :=
  (convex_ball (0 : Euc n) r).segment_subset hu hv

private lemma exists_nonzero_orth_of_ge_two_A10 {n : ℕ} (hn : 2 ≤ n) (u : Euc n) :
    ∃ w : Euc n, w ≠ 0 ∧ inner ℝ u w = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    norm_num [i0, i1] at this
  by_cases h01 : u i0 = 0 ∧ u i1 = 0
  · let e : Euc n := WithLp.toLp 2 (Pi.single i0 (1 : ℝ))
    refine ⟨e, ?_, ?_⟩
    · intro h0
      have := congrArg (fun z : Euc n => z i0) h0
      simp [e] at this
    · rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = i0
      · subst hj; simp [e, h01.1]
      · simp [e, Pi.single_eq_of_ne hj]
  · let w : Euc n := WithLp.toLp 2 (fun j => if j = i0 then -u i1 else if j = i1 then u i0 else 0)
    refine ⟨w, ?_, ?_⟩
    · intro hw0
      have c0 := congrArg (fun z : Euc n => z i0) hw0
      have c1 := congrArg (fun z : Euc n => z i1) hw0
      simp only [w, PiLp.zero_apply, ↓reduceIte,
        ite_eq_right hi01.symm, neg_eq_zero] at c0 c1
      exact h01 ⟨c1, c0⟩
    · rw [PiLp.inner_apply]
      have hsub : ∀ j ∈ Finset.univ, j ∉ ({i0, i1} : Finset (Fin n)) →
          inner ℝ (u j) (w j) = 0 := fun j _ hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [w, ite_eq_right hj.1, ite_eq_right hj.2]
      rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}) hsub,
        Finset.sum_pair hi01]
      simp only [w, ↓reduceIte, ite_eq_right hi01.symm,
        RCLike.inner_apply, conj_trivial]
      ring

private lemma joinedIn_punctured_ball_A10 {n : ℕ} (hn : 2 ≤ n) {x₀ a b : Euc n} {r : ℝ}
    (ha : a ∈ Metric.ball x₀ r \ {x₀}) (hb : b ∈ Metric.ball x₀ r \ {x₀}) :
    JoinedIn (Metric.ball x₀ r \ {x₀}) a b := by
  let u : Euc n := a - x₀
  let v : Euc n := b - x₀
  have hu_ball : u ∈ Metric.ball (0 : Euc n) r := by
    simpa [u, Metric.mem_ball, dist_eq_norm] using ha.1
  have hv_ball : v ∈ Metric.ball (0 : Euc n) r := by
    simpa [v, Metric.mem_ball, dist_eq_norm] using hb.1
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr ha.2
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hb.2
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg u) (mem_ball_zero_iff.mp hu_ball)
  have hseg : ∀ {p q : Euc n}, p ∈ Metric.ball (0 : Euc n) r → q ∈ Metric.ball (0 : Euc n) r →
      (0 : Euc n) ∉ segment ℝ p q →
      JoinedIn (Metric.ball x₀ r \ {x₀}) (x₀ + p) (x₀ + q) := by
    intro p q hp hq h0
    refine ⟨{
      toFun := fun t => x₀ + ((1 - (t : ℝ)) • p + (t : ℝ) • q)
      continuous_toFun := continuous_const.add
        (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const))
      source' := by simp
      target' := by simp
    }, fun t => ?_⟩
    have hmem : (1 - (t : ℝ)) • p + (t : ℝ) • q ∈ segment ℝ p q :=
      ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1, by ring, rfl⟩
    have hball : (1 - (t : ℝ)) • p + (t : ℝ) • q ∈ Metric.ball (0 : Euc n) r :=
      segment_subset_ball_A10 hp hq hmem
    refine ⟨?_, ?_⟩
    · simpa [Metric.mem_ball, dist_eq_norm] using hball
    · intro heq
      have hz : (1 - (t : ℝ)) • p + (t : ℝ) • q = 0 := by
        have := congrArg (fun z : Euc n => z - x₀) heq
        simpa using this
      exact h0 (hz ▸ hmem)
  have hxa : x₀ + u = a := by simp [u]
  have hxb : x₀ + v = b := by simp [v]
  by_cases h0uv : (0 : Euc n) ∉ segment ℝ u v
  · rw [← hxa, ← hxb]
    exact hseg hu_ball hv_ball h0uv
  · push Not at h0uv
    rcases h0uv with ⟨s₁, s₂, hs₁, hs₂, hs12, huv0⟩
    have hs₂_ne : s₂ ≠ 0 := by
      intro h0
      have hs₁1 : s₁ = 1 := by linarith
      rw [hs₁1, h0, one_smul, zero_smul, add_zero] at huv0
      exact hu_ne huv0
    have hv_smul : v = (-(s₁ / s₂)) • u := by
      have h1 : s₂ • v = (-s₁) • u := by
        calc
          s₂ • v = (s₁ • u + s₂ • v) - s₁ • u := by abel
          _ = 0 - s₁ • u := by rw [huv0]
          _ = (-s₁) • u := by simp [neg_smul]
      calc
        v = s₂⁻¹ • (s₂ • v) := by rw [inv_smul_smul₀ hs₂_ne]
        _ = s₂⁻¹ • ((-s₁) • u) := by rw [h1]
        _ = (-(s₁ / s₂)) • u := by rw [smul_smul]; congr 1; ring
    obtain ⟨w₀, hw₀_ne, hw₀_orth⟩ := exists_nonzero_orth_of_ge_two_A10 hn u
    have hwn_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    let w : Euc n := (r / (2 * ‖w₀‖)) • w₀
    have hw_ne : w ≠ 0 := smul_ne_zero (div_pos hr_pos (by positivity)).ne' hw₀_ne
    have hw_ball : w ∈ Metric.ball (0 : Euc n) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos (by positivity))]
      have hmul : r / (2 * ‖w₀‖) * ‖w₀‖ = r / 2 := by field_simp [hwn_pos.ne']
      rw [hmul]
      linarith
    have huw : inner ℝ u w = 0 := by
      simp [w, inner_smul_right, hw₀_orth]
    have hvw : inner ℝ v w = 0 := by
      rw [hv_smul, inner_smul_left, huw, mul_zero]
    have h0uw : (0 : Euc n) ∉ segment ℝ u w := not_mem_segment_of_inner_pos_A10 hu_ne hw_ne huw
    have h0wv : (0 : Euc n) ∉ segment ℝ w v := by
      rw [segment_symm]
      exact not_mem_segment_of_inner_pos_A10 hv_ne hw_ne hvw
    rw [← hxa, ← hxb]
    exact (hseg hu_ball hw_ball h0uw).trans (hseg hw_ball hv_ball h0wv)

/-- In `X = unitInterval` (`[0, 1]`), the compact starlike subset `E = [0, 1/2]` satisfies literal
MOR Def. 2.8 / BKKPR Def. 9.7 (via `[0, 1] ↪ (-1, 1)`), yet fails `IsStarlikeEquivAt o E` for
every `o : unitInterval` because `IsStarlikeEquivAt` requires `IsOpen (f '' ((↑) ⁻¹' interior N))`
in `Euc n`. -/
theorem not_isStarlikeEquivAt_endpoint_unitInterval_A10 (o : unitInterval) :
    ¬ IsStarlikeEquivAt o {t : unitInterval | (t : ℝ) ≤ 1 / 2} := by
  intro h
  rcases h with ⟨_, n, N, f, hE_int, _, hf_emb, hf_open, _, _⟩
  let E : Set unitInterval := {t : unitInterval | (t : ℝ) ≤ 1 / 2}
  have h0E : (0 : unitInterval) ∈ E := by change (0 : ℝ) ≤ 1 / 2; norm_num
  have hhalfE : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∈ E := by
    change (1 / 2 : ℝ) ≤ 1 / 2; norm_num
  have h0_int : (0 : unitInterval) ∈ interior N := hE_int h0E
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : unitInterval) h0_int
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
  have hδ'_le : δ' ≤ 1 / 2 := min_le_right _ _
  let J : Set unitInterval := {t : unitInterval | (t : ℝ) < δ'}
  have hJ_open : IsOpen J := isOpen_Iio.preimage continuous_subtype_val
  have hJ_sub : J ⊆ interior N := fun t ht => by
    apply hδ_ball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
      abs_of_nonneg t.2.1]
    exact lt_of_lt_of_le ht (min_le_left _ _)
  let J_N : Set N := ((↑) : N → unitInterval) ⁻¹' J
  have hJN_open : IsOpen J_N := hJ_open.preimage continuous_subtype_val
  have hJN_sub : J_N ⊆ ((↑) : N → unitInterval) ⁻¹' interior N := fun x hx => hJ_sub hx
  have hW_open : IsOpen (f '' J_N) := by
    obtain ⟨U, hU_open, hU_eq⟩ := hf_emb.isOpen_iff.mp hJN_open
    have hEq : f '' J_N = U ∩ f '' (((↑) : N → unitInterval) ⁻¹' interior N) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hfxU : f x ∈ U := by
          have : x ∈ f ⁻¹' U := by rwa [hU_eq]
          exact this
        exact ⟨hfxU, x, hJN_sub hx, rfl⟩
      · rintro ⟨hyU, x, _, rfl⟩
        have hx : x ∈ J_N := by rwa [← hU_eq]
        exact ⟨x, hx, rfl⟩
    rw [hEq]
    exact hU_open.inter hf_open
  by_cases hn0 : n = 0
  · subst hn0
    let p0 : N := ⟨0, interior_subset h0_int⟩
    let p1 : N := ⟨⟨1 / 2, by norm_num, by norm_num⟩, interior_subset (hE_int hhalfE)⟩
    have hfeq : f p0 = f p1 := PiLp.ext fun i => i.elim0
    have hp_eq : p0 = p1 := hf_emb.injective hfeq
    have hval := congrArg (fun q : N => (q.1 : ℝ)) hp_eq
    norm_num [p0, p1] at hval
  · by_cases hn1 : n = 1
    · subst hn1
      let x0 : N := ⟨0, interior_subset h0_int⟩
      have hx0_JN : x0 ∈ J_N := by change (0 : ℝ) < δ'; exact hδ'_pos
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hW_open (f x0) ⟨x0, hx0_JN, rfl⟩
      let e0 : Euc 1 := WithLp.toLp 2 ![(1 : ℝ)]
      have he0_0 : e0 0 = 1 := rfl
      have he0_norm : ‖e0‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [e0]
      let yM : Euc 1 := f x0 - (r / 2) • e0
      let yP : Euc 1 := f x0 + (r / 2) • e0
      have hyM0 : yM 0 = f x0 0 - r / 2 := by
        change f x0 0 - (r / 2) * e0 0 = f x0 0 - r / 2; rw [he0_0, mul_one]
      have hyP0 : yP 0 = f x0 0 + r / 2 := by
        change f x0 0 + (r / 2) * e0 0 = f x0 0 + r / 2; rw [he0_0, mul_one]
      have hyM_mem : yM ∈ f '' J_N \ {f x0} := by
        refine ⟨hr_ball ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have : yM - f x0 = -(r / 2) • e0 := by simp [yM]
          rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr_pos),
            he0_norm, mul_one]
          linarith
        · intro hEq
          have h0 := congrArg (fun z : Euc 1 => z 0) hEq
          rw [hyM0] at h0; linarith
      have hyP_mem : yP ∈ f '' J_N \ {f x0} := by
        refine ⟨hr_ball ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have : yP - f x0 = (r / 2) • e0 := by simp [yP]
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos),
            he0_norm, mul_one]
          linarith
        · intro hEq
          have h0 := congrArg (fun z : Euc 1 => z 0) hEq
          rw [hyP0] at h0; linarith
      -- Show `f '' J_N \ {f x0}` is preconnected as the continuous image of `Set.Ioo 0 δ'`.
      let ιN : Set.Ioo (0 : ℝ) δ' → N := fun s =>
        ⟨⟨s.1, s.2.1.le, le_trans s.2.2.le (by linarith)⟩,
          interior_subset (hJ_sub (show (s.1 : ℝ) < δ' from s.2.2))⟩
      have hιN_cont : Continuous ιN :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      have hW_sdiff_eq : f '' J_N \ {f x0} = Set.range (f ∘ ιN) := by
        ext y
        constructor
        · rintro ⟨⟨x, hxJ, rfl⟩, hyne⟩
          have hpos : 0 < (x.1 : ℝ) := lt_of_le_of_ne x.1.2.1 fun h0 => by
            apply hyne
            congr 1
            exact Subtype.ext (Subtype.ext h0.symm)
          refine ⟨⟨(x.1 : ℝ), hpos, hxJ⟩, ?_⟩
          congr 1
        · rintro ⟨s, rfl⟩
          refine ⟨⟨ιN s, s.2.2, rfl⟩, fun hEq => ?_⟩
          have hxe := hf_emb.injective hEq
          have hval := congrArg (fun q : N => (q.1 : ℝ)) hxe
          change s.1 = 0 at hval
          linarith [s.2.1]
      have hpre_Ioo : IsPreconnected (Set.univ : Set (Set.Ioo (0 : ℝ) δ')) := by
        have : PreconnectedSpace (Set.Ioo (0 : ℝ) δ') :=
          isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
        exact isPreconnected_univ
      have hpre_W : IsPreconnected (f '' J_N \ {f x0}) := by
        rw [hW_sdiff_eq, ← Set.image_univ]
        exact hpre_Ioo.image (f ∘ ιN) (hf_emb.continuous.comp hιN_cont).continuousOn
      have hpre_proj : IsPreconnected ((fun z : Euc 1 => z 0) '' (f '' J_N \ {f x0})) :=
        hpre_W.image (fun z : Euc 1 => z 0) (PiLp.continuous_apply 2 _ (0 : Fin 1)).continuousOn
      have hmem0 : f x0 0 ∈ (fun z : Euc 1 => z 0) '' (f '' J_N \ {f x0}) := by
        apply hpre_proj.Icc_subset ⟨yM, hyM_mem, rfl⟩ ⟨yP, hyP_mem, rfl⟩
        dsimp only; rw [hyM0, hyP0]; constructor <;> linarith
      rcases hmem0 with ⟨y, ⟨_, hyne⟩, hy0⟩
      apply hyne
      exact PiLp.ext fun i => by fin_cases i; exact hy0
    · have hn2 : 2 ≤ n := by omega
      let t0 : unitInterval := ⟨δ' / 2, by linarith, by linarith⟩
      have ht0_J : t0 ∈ J := by change δ' / 2 < δ'; linarith
      let x0 : N := ⟨t0, interior_subset (hJ_sub ht0_J)⟩
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hW_open (f x0) ⟨x0, ht0_J, rfl⟩
      have hpre_open : IsOpen (f ⁻¹' Metric.ball (f x0) r) :=
        Metric.isOpen_ball.preimage hf_emb.continuous
      obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hpre_open x0 (Metric.mem_ball_self hr_pos)
      let ε : ℝ := min (η / 2) (δ' / 4)
      have hε_pos : 0 < ε := lt_min (half_pos hη_pos) (by linarith)
      have hε_lt_η : ε < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
      have hε_le_q : ε ≤ δ' / 4 := min_le_right _ _
      let tL : unitInterval := ⟨δ' / 2 - ε, by linarith, by linarith⟩
      let tR : unitInterval := ⟨δ' / 2 + ε, by linarith, by linarith⟩
      have htL_J : tL ∈ J := by change δ' / 2 - ε < δ'; linarith
      have htR_J : tR ∈ J := by change δ' / 2 + ε < δ'; linarith
      let xL : N := ⟨tL, interior_subset (hJ_sub htL_J)⟩
      let xR : N := ⟨tR, interior_subset (hJ_sub htR_J)⟩
      have hxL_ball : f xL ∈ Metric.ball (f x0) r \ {f x0} := by
        refine ⟨hη_ball ?_, fun hEq => ?_⟩
        · rw [Metric.mem_ball, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq]
          change |(δ' / 2 - ε) - δ' / 2| < η
          rw [show (δ' / 2 - ε) - δ' / 2 = -ε by ring, abs_neg, abs_of_pos hε_pos]
          exact hε_lt_η
        · have hval := congrArg (fun q : N => (q.1 : ℝ)) (hf_emb.injective hEq)
          change δ' / 2 - ε = δ' / 2 at hval
          linarith
      have hxR_ball : f xR ∈ Metric.ball (f x0) r \ {f x0} := by
        refine ⟨hη_ball ?_, fun hEq => ?_⟩
        · rw [Metric.mem_ball, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq]
          change |(δ' / 2 + ε) - δ' / 2| < η
          rw [show (δ' / 2 + ε) - δ' / 2 = ε by ring, abs_of_pos hε_pos]
          exact hε_lt_η
        · have hval := congrArg (fun q : N => (q.1 : ℝ)) (hf_emb.injective hEq)
          change δ' / 2 + ε = δ' / 2 at hval
          linarith
      obtain ⟨γ, hγ⟩ := joinedIn_punctured_ball_A10 hn2 hxL_ball hxR_ball
      -- Lift `γ` back along the embedding `f` to `N` and apply IVT to the `ℝ`-coordinate!
      have hγ_mem : ∀ s : unitInterval, ∃ x : N, f x = γ s ∧ x ≠ x0 := fun s => by
        obtain ⟨x, _, hfx⟩ := hr_ball (hγ s).1
        exact ⟨x, hfx, fun hx0 => (hγ s).2 (hfx.symm.trans (congrArg f hx0))⟩
      choose α hα_eq hα_ne using hγ_mem
      have hα_cont : Continuous α := by
        rw [hf_emb.continuous_iff]
        have hcomp : f ∘ α = γ := funext hα_eq
        rw [hcomp]
        exact γ.continuous
      have hα0 : α 0 = xL := hf_emb.injective ((hα_eq 0).trans γ.source)
      have hα1 : α 1 = xR := hf_emb.injective ((hα_eq 1).trans γ.target)
      let g : ℝ → ℝ := fun s => ((α ⟨max 0 (min 1 s), le_max_left _ _,
        max_le zero_le_one (min_le_left _ _)⟩).1 : ℝ)
      have hg_cont : Continuous g :=
        continuous_subtype_val.comp (continuous_subtype_val.comp
          (hα_cont.comp (Continuous.subtype_mk
            (continuous_const.max (continuous_const.min continuous_id)) _)))
      have hg0 : g 0 = δ' / 2 - ε := by
        have hpt : (⟨max 0 (min 1 (0 : ℝ)), le_max_left _ _,
            max_le zero_le_one (min_le_left _ _)⟩ : unitInterval) = 0 := by
          ext; norm_num
        dsimp only [g]
        rw [hpt, hα0]
      have hg1 : g 1 = δ' / 2 + ε := by
        have hpt : (⟨max 0 (min 1 (1 : ℝ)), le_max_left _ _,
            max_le zero_le_one (min_le_left _ _)⟩ : unitInterval) = 1 := by
          ext; norm_num
        dsimp only [g]
        rw [hpt, hα1]
      have hmid : δ' / 2 ∈ Set.Icc (g 0) (g 1) := by rw [hg0, hg1]; constructor <;> linarith
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hmid
      let sI : unitInterval := ⟨s, hs.1, hs.2⟩
      have hclamp : (⟨max 0 (min 1 s), le_max_left _ _,
          max_le zero_le_one (min_le_left _ _)⟩ : unitInterval) = sI := by
        ext; dsimp [sI]; rw [min_eq_right hs.2, max_eq_right hs.1]
      dsimp only [g] at hgs
      rw [hclamp] at hgs
      exact hα_ne sI (Subtype.ext (Subtype.ext hgs))

end StarlikeBoundaryObstruction

/-! ## Part 3 — Repaired `starlike_null_theorem_handle` (BKKPR Thm. 9.18 = Thm. 26.4) -/

section RepairedStarlikeHandle

/-- **Repaired BKKPR Theorem 9.18 / Theorem 26.4**: for ANY filtration length `N : ℕ`, any null
recursively starlike-equivalent decomposition `D` of `D² × D²` whose nontrivial elements avoid
`C ∪ ∂(D² × D²)` (for closed `C`), and any compatible metric `m` on `D.QuotSpace`, the quotient
projection `D.proj` is **approximable by homeomorphisms rel `C ∪ HandleBoundary`**. -/
theorem starlike_null_theorem_handle_repaired_A10
    (N : ℕ)
    (D : Decomposition (ClosedUnitBall 2 × ClosedUnitBall 2))
    (hnull : IsNullCollection D.elements)
    (hrec : ∀ Δ ∈ D.elements, IsRecursivelyStarlikeEquiv N Δ)
    (hdisj_bdry : ∀ Δ ∈ D.elements, Δ.Nontrivial → Disjoint Δ HandleBoundary)
    {C : Set (ClosedUnitBall 2 × ClosedUnitBall 2)} (hC : IsClosed C)
    (hdisj_C : ∀ Δ ∈ D.elements, Δ.Nontrivial → Disjoint Δ C)
    (m : MetricSpace D.QuotSpace)
    (hm : m.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace D.QuotSpace)) :
    @ApproximableByHomeomorphsRel (ClosedUnitBall 2 × ClosedUnitBall 2) D.QuotSpace _
      (m.replaceTopology hm.symm)
      ⟨D.proj, D.proj_continuous⟩ (C ∪ HandleBoundary) := by
  have hclosed : IsClosed (C ∪ HandleBoundary) := hC.union isClosed_handleBoundary
  have hDU : ∀ Δ ∈ D.elements, Δ.Nontrivial → Δ ⊆ (C ∪ HandleBoundary)ᶜ := fun Δ hΔ hnt x hx hmem =>
    Set.disjoint_left.mp ((hdisj_C Δ hΔ hnt).union_right (hdisj_bdry Δ hΔ hnt)) hx hmem
  have happrox :=
    null_recursivelyStarlikeEquiv_shrinks N D hnull hrec hclosed.isOpen_compl hDU m hm
  simpa only [compl_compl] using happrox

end RepairedStarlikeHandle

/-! ## Part 4 — Concrete 1D Witness That `hf_surj` in `ball_to_ball_theorem` Is Redundant -/

section BallToBallRedundantSurj

/-- At `n = 1`, `ball_to_ball_theorem` holds **without** assuming `hf_surj : Function.Surjective f`,
since `hf_bdry` and injectivity on `E ⊇ ∂D¹` already force surjectivity via the Intermediate Value
Theorem (illustrating BKKPR Thm. 10.1, pp. 131–132, which derives surjectivity from the boundary
homeomorphism in every dimension `n ≥ 1`). -/
theorem ball_to_ball_theorem_1d_without_surj_A10
    (f : C(ClosedUnitBall 1, ClosedUnitBall 1))
    (hf_bdry : ∀ x : ClosedUnitBall 1, (f x : Euc 1) ∈ UnitSphere 1 ↔ (x : Euc 1) ∈ UnitSphere 1)
    (E : Set (ClosedUnitBall 1)) (hE_closed : IsClosed E)
    (hE_bdry : {x : ClosedUnitBall 1 | (x : Euc 1) ∈ UnitSphere 1} ⊆ E)
    (hnull : IsNullCollection {S : Set (ClosedUnitBall 1) | ∃ y ∈ SingularValues f, S = f ⁻¹' {y}})
    (hND : IsNowhereDense (SingularValues f))
    (hE_inj : ∀ x₁ x₂, f x₁ = f x₂ → f x₁ ∈ E → x₁ = x₂) :
    ApproximableByHomeomorphsRel f (f ⁻¹' E) := by
  have hmk_norm : ∀ t : ℝ, ‖(WithLp.toLp 2 ![t] : Euc 1)‖ = |t| := fun t => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs]
  have hmem_ball : ∀ {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 → (WithLp.toLp 2 ![t] : Euc 1) ∈ ClosedUnitBall 1 :=
    fun ht => by rw [ClosedUnitBall, mem_closedBall_zero_iff, hmk_norm]; exact abs_le.mpr ht
  let bNeg : ClosedUnitBall 1 := ⟨WithLp.toLp 2 ![(-1 : ℝ)], hmem_ball ⟨le_rfl, by norm_num⟩⟩
  let bPos : ClosedUnitBall 1 := ⟨WithLp.toLp 2 ![(1 : ℝ)], hmem_ball ⟨by norm_num, le_rfl⟩⟩
  have hbNeg_sph : (bNeg : Euc 1) ∈ UnitSphere 1 := by
    rw [UnitSphere, mem_sphere_zero_iff_norm, hmk_norm]; norm_num
  have hbPos_sph : (bPos : Euc 1) ∈ UnitSphere 1 := by
    rw [UnitSphere, mem_sphere_zero_iff_norm, hmk_norm]; norm_num
  have hf_sph : ∀ b : ClosedUnitBall 1, (b : Euc 1) ∈ UnitSphere 1 →
      (f b : Euc 1) 0 = -1 ∨ (f b : Euc 1) 0 = 1 := fun b hb => by
    have hs : (f b : Euc 1) ∈ UnitSphere 1 := (hf_bdry b).mpr hb
    have hn : |(f b : Euc 1) 0| = 1 := by
      have h1 := mem_sphere_zero_iff_norm.mp hs
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at h1
      simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using h1
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hn with hp | hm
    · exact Or.inr hp
    · exact Or.inl hm
  have hne_val : (f bNeg : Euc 1) 0 ≠ (f bPos : Euc 1) 0 := by
    intro hEq
    have hfb : f bNeg = f bPos := Subtype.ext (PiLp.ext fun i => by fin_cases i; exact hEq)
    have hE_mem : f bNeg ∈ E := hE_bdry ((hf_bdry bNeg).mpr hbNeg_sph)
    have hb_eq := hE_inj bNeg bPos hfb hE_mem
    have hv := congrArg (fun x : ClosedUnitBall 1 => (x : Euc 1) 0) hb_eq
    norm_num [bNeg, bPos] at hv
  let g : ℝ → ℝ := fun t =>
    (f ⟨WithLp.toLp 2 ![max (-1) (min 1 t)], hmem_ball ⟨le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩⟩ : Euc 1) 0
  have hg_cont : Continuous g := by
    have hc : Continuous (fun t : ℝ => (WithLp.toLp 2 ![max (-1) (min 1 t)] : Euc 1)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact continuous_const.max (continuous_const.min continuous_id))
    exact (PiLp.continuous_apply 2 _ (0 : Fin 1)).comp
      (continuous_subtype_val.comp (f.continuous.comp (Continuous.subtype_mk hc _)))
  have hgNeg : g (-1) = (f bNeg : Euc 1) 0 := by
    have hpt : (⟨WithLp.toLp 2 ![max (-1) (min 1 (-1 : ℝ))], hmem_ball ⟨le_max_left _ _,
        max_le (by norm_num) (min_le_left _ _)⟩⟩ : ClosedUnitBall 1) = bNeg :=
      Subtype.ext (PiLp.ext fun i => by fin_cases i; norm_num [bNeg])
    dsimp only [g]; rw [hpt]
  have hgPos : g 1 = (f bPos : Euc 1) 0 := by
    have hpt : (⟨WithLp.toLp 2 ![max (-1) (min 1 (1 : ℝ))], hmem_ball ⟨le_max_left _ _,
        max_le (by norm_num) (min_le_left _ _)⟩⟩ : ClosedUnitBall 1) = bPos :=
      Subtype.ext (PiLp.ext fun i => by fin_cases i; norm_num [bPos])
    dsimp only [g]; rw [hpt]
  have hf_surj : Function.Surjective f := fun y => by
    have hy_abs : |(y : Euc 1) 0| ≤ 1 := by
      have h1 := mem_closedBall_zero_iff.mp y.2
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at h1
      simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using h1
    obtain ⟨hy_lo, hy_hi⟩ := abs_le.mp hy_abs
    have hex : ∃ t ∈ Set.Icc (-1 : ℝ) 1, g t = (y : Euc 1) 0 := by
      rcases hf_sph bNeg hbNeg_sph with hN | hN <;> rcases hf_sph bPos hbPos_sph with hP | hP
      · exact False.elim (hne_val (hN.trans hP.symm))
      · exact intermediate_value_Icc (by norm_num) hg_cont.continuousOn
          (by rw [hgNeg, hgPos, hN, hP]; exact ⟨hy_lo, hy_hi⟩)
      · exact intermediate_value_Icc' (by norm_num) hg_cont.continuousOn
          (by rw [hgNeg, hgPos, hN, hP]; exact ⟨hy_lo, hy_hi⟩)
      · exact False.elim (hne_val (hN.trans hP.symm))
    rcases hex with ⟨t, ht, hgt⟩
    refine ⟨⟨WithLp.toLp 2 ![t], hmem_ball ht⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    fin_cases i
    have hclamp : max (-1 : ℝ) (min 1 t) = t := by
      rw [min_eq_right ht.2, max_eq_right ht.1]
    have hpt : (⟨WithLp.toLp 2 ![max (-1) (min 1 t)], hmem_ball ⟨le_max_left _ _,
        max_le (by norm_num) (min_le_left _ _)⟩⟩ : ClosedUnitBall 1) =
        ⟨WithLp.toLp 2 ![t], hmem_ball ht⟩ :=
      Subtype.ext (PiLp.ext fun j => by fin_cases j; exact hclamp)
    change (f ⟨WithLp.toLp 2 ![t], hmem_ball ht⟩ : Euc 1) 0 = (y : Euc 1) 0
    simpa only [g, hpt] using hgt
  exact ball_to_ball_theorem le_rfl f hf_surj hf_bdry E hE_closed hE_bdry hnull hND hE_inj

end BallToBallRedundantSurj

#print axioms cinfFramedSphere_extends_closedBall3_A10
#print axioms cinfFramedSphere_nullhomotopic_A10
#print axioms twoScaleDETInput_dual_nullhomotopic_A10
#print axioms not_isStarlikeEquivAt_endpoint_unitInterval_A10
#print axioms starlike_null_theorem_handle_repaired_A10
#print axioms ball_to_ball_theorem_1d_without_surj_A10

end Poincare4DModern.Final
