import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_101_EmptyRawPairBranch4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03A_OnePassCorridorStepC4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold Classical

section
variable {M : Type} [MetricSpace M]

/-- Sequential version of the native finite square surgery engine:
the old filling may already contact the guard away from B-hit routes.
Only original corridors and the exterior continuation BELOW each newly
B-hitting cap square are required. No global guard avoidance of the
unmodified part of the filling is needed. -/
theorem cdx24_patch_preserve_existing_corridors
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    {N : ℕ} {p : Fin N → Euc 2} {r_sq : Fin N → ℝ}
    (hr0 : ∀ a, 0 < r_sq a)
    (hSq_int : ∀ a, r2bClosedSq (p a) (r_sq a) ⊆ parabLensInt2D)
    (hStrip_pw : Pairwise fun a b : Fin N =>
      Disjoint (Set.Icc (p a 0 - r_sq a) (p a 0 + r_sq a))
        (Set.Icc (p b 0 - r_sq b) (p b 0 + r_sq b)))
    {K_bB K_MB : Set M}
    (hf_vert : ∀ q ∈ parabLens2D, f q ∈ K_MB →
      ∀ τ ∈ Icc (0 : ℝ) 1, f (v0VertArcPt q τ) ∉ K_bB)
    (hf_noMB_above : ∀ a, ∀ q ∈ parabLens2D,
      |q 0 - p a 0| ≤ r_sq a → p a 1 + r_sq a ≤ q 1 → f q ∉ K_MB)
    (G : Fin N → Euc 2 → M)
    (hG_cont : ∀ a, ContinuousOn (G a) r2bUnitSq)
    (hG_bdry : ∀ a, ∀ u ∈ r2bUnitSqBdry, G a u = f (p a + r_sq a • u))
    (hG_vert : ∀ a, ∀ u ∈ r2bUnitSq, G a u ∈ K_MB →
      ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G a (WithLp.toLp 2 ![u 0, v']) ∉ K_bB)
    (hG_below : ∀ a, ∀ u ∈ r2bUnitSq, G a u ∈ K_MB →
      ∀ q ∈ parabLens2D, q 0 = p a 0 + r_sq a * u 0 →
        q 1 ≤ p a 1 - r_sq a → f q ∉ K_bB) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ q ∈ parabLens2D, (∀ a, q ∉ r2bOpenSq (p a) (r_sq a)) → f' q = f q) ∧
      (∀ q ∈ parabLensBdry2D, f' q = f q) ∧
      f' '' parabLens2D ⊆
        f '' (parabLens2D \ ⋃ a, r2bOpenSq (p a) (r_sq a)) ∪ ⋃ a, G a '' r2bUnitSq ∧
      (∀ q ∈ parabLens2D, f' q ∈ K_MB →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          f' (parabGuidingArcDiffeo (q 0) (q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) := by
  -- Construct the exact closed-piece patched map `f'` directly so `hf'_on_sq` is explicit:
  have hSq_pw : Pairwise fun a b : Fin N => Disjoint (r2bClosedSq (p a) (r_sq a)) (r2bClosedSq (p b) (r_sq b)) := by
    intro a b hab
    rw [Set.disjoint_left]; intro q hqa hqb
    have h1a := abs_le.mp hqa.1
    have h1b := abs_le.mp hqb.1
    exact Set.disjoint_left.mp (hStrip_pw hab)
      (show q 0 ∈ Set.Icc (p a 0 - r_sq a) (p a 0 + r_sq a) from ⟨by linarith, by linarith⟩)
      (show q 0 ∈ Set.Icc (p b 0 - r_sq b) (p b 0 + r_sq b) from ⟨by linarith, by linarith⟩)
  let scaleA (a : Fin N) (q : Euc 2) : Euc 2 := (r_sq a)⁻¹ • (q - p a)
  have hscale_mem : ∀ a q, q ∈ r2bClosedSq (p a) (r_sq a) → scaleA a q ∈ r2bUnitSq := fun a q hq => by
    constructor
    · change |(r_sq a)⁻¹ * (q 0 - p a 0)| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hr0 a)), inv_mul_le_iff₀ (hr0 a), mul_one]; exact hq.1
    · change |(r_sq a)⁻¹ * (q 1 - p a 1)| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hr0 a)), inv_mul_le_iff₀ (hr0 a), mul_one]; exact hq.2
  have hscale_inv : ∀ a q, p a + r_sq a • scaleA a q = q := fun a q => by
    dsimp only [scaleA]; rw [smul_smul, mul_inv_cancel₀ (hr0 a).ne', one_smul, add_sub_cancel]
  let f' : Euc 2 → M := fun q =>
    if h : ∃ a : Fin N, q ∈ r2bClosedSq (p a) (r_sq a) then
      G (Classical.choose h) (scaleA (Classical.choose h) q)
    else f q
  have hf'_on_sq : ∀ a q, q ∈ r2bClosedSq (p a) (r_sq a) → f' q = G a (scaleA a q) := fun a q hq => by
    have hex : ∃ b : Fin N, q ∈ r2bClosedSq (p b) (r_sq b) := ⟨a, hq⟩
    dsimp only [f']; rw [dite_eq_left hex]
    have hch_eq : Classical.choose hex = a := by
      by_contra hne
      exact Set.disjoint_left.mp (hSq_pw hne) (Classical.choose_spec hex) hq
    rw [hch_eq]
  have hf'_out : ∀ q, (∀ a, q ∉ r2bOpenSq (p a) (r_sq a)) → f' q = f q := fun q hq => by
    by_cases hex : ∃ a : Fin N, q ∈ r2bClosedSq (p a) (r_sq a)
    · rcases hex with ⟨a, hqa⟩
      rw [hf'_on_sq a q hqa]
      have hbdry : scaleA a q ∈ r2bUnitSqBdry := by
        have hnot_open := hq a
        have hsc := hscale_mem a q hqa
        have hor : |q 0 - p a 0| = r_sq a ∨ |q 1 - p a 1| = r_sq a := by
          by_cases h1 : |q 0 - p a 0| < r_sq a
          · right; exact le_antisymm hqa.2 (not_lt.mp fun h2 => hnot_open ⟨h1, h2⟩)
          · left; exact le_antisymm hqa.1 (not_lt.mp h1)
        have h0eq : |(scaleA a q) 0| = (r_sq a)⁻¹ * |q 0 - p a 0| := by
          change |(r_sq a)⁻¹ * (q 0 - p a 0)| = _; rw [abs_mul, abs_of_pos (inv_pos.mpr (hr0 a))]
        have h1eq : |(scaleA a q) 1| = (r_sq a)⁻¹ * |q 1 - p a 1| := by
          change |(r_sq a)⁻¹ * (q 1 - p a 1)| = _; rw [abs_mul, abs_of_pos (inv_pos.mpr (hr0 a))]
        change max |(scaleA a q) 0| |(scaleA a q) 1| = 1
        refine le_antisymm (max_le hsc.1 hsc.2) ?_
        rcases hor with h0 | h1
        · exact le_trans (by rw [h0eq, h0, inv_mul_cancel₀ (hr0 a).ne']) (le_max_left _ _)
        · exact le_trans (by rw [h1eq, h1, inv_mul_cancel₀ (hr0 a).ne']) (le_max_right _ _)
      rw [hG_bdry a (scaleA a q) hbdry, hscale_inv a q]
    · dsimp only [f']; rw [dite_eq_right hex]
  have hClosedSq_cl : ∀ a, IsClosed (r2bClosedSq (p a) (r_sq a)) := fun a =>
    (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
      (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)
  have hOpenSq_open : ∀ a, IsOpen (r2bOpenSq (p a) (r_sq a)) := fun a =>
    (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)
  have hf'_cont : ContinuousOn f' parabLens2D := by
    let F_out : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N, r2bOpenSq (p a) (r_sq a)
    have hFout_cl : IsClosed F_out :=
      isCompact_parabLens2D.isClosed.inter (isOpen_iUnion hOpenSq_open).isClosed_compl
    have hFout_cont : ContinuousOn f' F_out :=
      (hf_cont.mono Set.sdiff_subset).congr fun q hq =>
        hf'_out q fun a ha => hq.2 (Set.mem_iUnion.mpr ⟨a, ha⟩)
    have hSq_cont : ∀ a : Fin N, ContinuousOn f' (r2bClosedSq (p a) (r_sq a)) := fun a => by
      have hsc_c : Continuous (scaleA a) := (continuous_id.sub continuous_const).const_smul (r_sq a)⁻¹
      exact ((hG_cont a).comp hsc_c.continuousOn (hscale_mem a)).congr fun q hq => hf'_on_sq a q hq
    have hcov : parabLens2D ⊆ F_out ∪ ⋃ a : Fin N, r2bClosedSq (p a) (r_sq a) := fun q hq => by
      by_cases h : q ∈ ⋃ a : Fin N, r2bOpenSq (p a) (r_sq a)
      · rcases Set.mem_iUnion.mp h with ⟨a, ha⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨a, ha.1.le, ha.2.le⟩)
      · exact Or.inl ⟨hq, h⟩
    have hU_cont : ContinuousOn f' (F_out ∪ ⋃ a : Fin N, r2bClosedSq (p a) (r_sq a)) := by
      refine ContinuousOn.union_of_isClosed hFout_cont ?_ hFout_cl (isClosed_iUnion_of_finite hClosedSq_cl)
      have hcov_fin : (⋃ a : Fin N, r2bClosedSq (p a) (r_sq a)) = ⋃ a ∈ (Finset.univ : Finset (Fin N)),
          r2bClosedSq (p a) (r_sq a) := by simp
      rw [hcov_fin]
      exact Finset.induction_on (Finset.univ : Finset (Fin N))
        (by simp [continuousOn_empty])
        (fun a s _ ih => by
          rw [Finset.set_biUnion_insert]
          exact (hSq_cont a).union_of_isClosed ih (hClosedSq_cl a)
            (isClosed_biUnion_finset fun b _ => hClosedSq_cl b))
    exact hU_cont.mono hcov
  have hf'_bdry : ∀ q ∈ parabLensBdry2D, f' q = f q := fun q hq =>
    hf'_out q fun a ha => by
      have hint := hSq_int a ⟨ha.1.le, ha.2.le⟩
      rcases hq.2 with hlo | hhi
      · linarith [hint.2.1]
      · linarith [hint.2.2]
  have hf'_img : f' '' parabLens2D ⊆
      f '' (parabLens2D \ ⋃ a, r2bOpenSq (p a) (r_sq a)) ∪ ⋃ a, G a '' r2bUnitSq := by
    rintro _ ⟨q, hq, rfl⟩
    by_cases h : ∃ a : Fin N, q ∈ r2bOpenSq (p a) (r_sq a)
    · rcases h with ⟨a, ha⟩
      right
      refine Set.mem_iUnion.mpr ⟨a, scaleA a q, hscale_mem a q ⟨ha.1.le, ha.2.le⟩, ?_⟩
      exact (hf'_on_sq a q ⟨ha.1.le, ha.2.le⟩).symm
    · push Not at h
      left
      refine ⟨q, ⟨hq, fun hu => by rcases Set.mem_iUnion.mp hu with ⟨a, ha⟩; exact h a ha⟩, ?_⟩
      exact (hf'_out q h).symm
  refine ⟨f', hf'_cont, fun q _ hq => hf'_out q hq, hf'_bdry, hf'_img, fun q hq hfq τ hτ => ?_⟩
  let q' : Euc 2 := parabGuidingArcDiffeo (q 0) (q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])
  have hq'_coords : q' 0 = q 0 ∧ q' 1 = q 0 ^ 2 - 1 + τ * (q 1 - (q 0 ^ 2 - 1)) :=
    v0VertArcPt_coords q τ
  have hq'_lens : q' ∈ parabLens2D := v0VertArcPt_mem_parabLens2D hq hτ
  have hq'_le_q1 : q' 1 ≤ q 1 := by
    have hL : 0 ≤ q 1 - (q 0 ^ 2 - 1) := by linarith [hq.2.1]
    rw [hq'_coords.2]; nlinarith [hτ.2]
  by_cases hq'_in : ∃ a : Fin N, q' ∈ r2bOpenSq (p a) (r_sq a)
  · rcases hq'_in with ⟨a, ha'⟩
    have hq0_lt : |q 0 - p a 0| < r_sq a := by rw [← hq'_coords.1]; exact ha'.1
    have hq1_gt : p a 1 - r_sq a < q 1 := by linarith [(abs_lt.mp ha'.2).1]
    by_cases hq1_hi : p a 1 + r_sq a ≤ q 1
    · exfalso
      have hq_out : ∀ b : Fin N, q ∉ r2bOpenSq (p b) (r_sq b) := fun b hb => by
        by_cases hba : b = a
        · subst hba; linarith [(abs_lt.mp hb.2).2]
        · have h1a := abs_le.mp hq0_lt.le
          have h1b := abs_le.mp hb.1.le
          exact Set.disjoint_left.mp (hStrip_pw hba)
            (show q 0 ∈ Set.Icc (p b 0 - r_sq b) (p b 0 + r_sq b) from ⟨by linarith, by linarith⟩)
            (show q 0 ∈ Set.Icc (p a 0 - r_sq a) (p a 0 + r_sq a) from ⟨by linarith, by linarith⟩)
      rw [hf'_out q hq_out] at hfq
      exact hf_noMB_above a q hq hq0_lt.le hq1_hi hfq
    · push Not at hq1_hi
      have hq_cl : q ∈ r2bClosedSq (p a) (r_sq a) := ⟨hq0_lt.le, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      have hq'_cl : q' ∈ r2bClosedSq (p a) (r_sq a) := ⟨ha'.1.le, ha'.2.le⟩
      rw [hf'_on_sq a q hq_cl] at hfq
      rw [hf'_on_sq a q' hq'_cl]
      let u : Euc 2 := scaleA a q
      let v' : ℝ := (r_sq a)⁻¹ * (q' 1 - p a 1)
      have hu_mem : u ∈ r2bUnitSq := hscale_mem a q hq_cl
      have hv'_mem : v' ∈ Set.Icc (-1 : ℝ) (u 1) := by
        have h1 : -r_sq a ≤ q' 1 - p a 1 := by linarith [(abs_lt.mp ha'.2).1]
        have hr_inv : 0 < (r_sq a)⁻¹ := inv_pos.mpr (hr0 a)
        constructor
        · calc (-1 : ℝ) = (r_sq a)⁻¹ * (-r_sq a) := by field_simp [(hr0 a).ne']
            _ ≤ (r_sq a)⁻¹ * (q' 1 - p a 1) := mul_le_mul_of_nonneg_left h1 hr_inv.le
        · change (r_sq a)⁻¹ * (q' 1 - p a 1) ≤ (r_sq a)⁻¹ * (q 1 - p a 1)
          exact mul_le_mul_of_nonneg_left (by linarith) hr_inv.le
      have hsc_eq : scaleA a q' = WithLp.toLp 2 ![u 0, v'] := by
        ext i; fin_cases i
        · change (r_sq a)⁻¹ * (q' 0 - p a 0) = (r_sq a)⁻¹ * (q 0 - p a 0); rw [hq'_coords.1]
        · rfl
      rw [hsc_eq]
      exact hG_vert a u hu_mem hfq v' hv'_mem
  · push Not at hq'_in
    rw [hf'_out q' hq'_in]
    by_cases hq_in : ∃ a : Fin N, q ∈ r2bOpenSq (p a) (r_sq a)
    · obtain ⟨a, ha⟩ := hq_in
      have hq_cl : q ∈ r2bClosedSq (p a) (r_sq a) := ⟨ha.1.le,ha.2.le⟩
      rw [hf'_on_sq a q hq_cl] at hfq
      have hqx : q' 0 = p a 0 + r_sq a * (scaleA a q) 0 := by
        rw [hq'_coords.1]
        have he := congrArg (fun z : Euc 2 => z 0) (hscale_inv a q)
        simpa using he.symm
      have hqlo : q' 1 ≤ p a 1 - r_sq a := by
        by_contra! hh
        have hq'_x : |q' 0 - p a 0| < r_sq a := by rw [hq'_coords.1]; exact ha.1
        have hq'_y : |q' 1 - p a 1| < r_sq a := by
          apply abs_lt.mpr
          constructor
          · linarith
          · linarith [(abs_lt.mp ha.2).2]
        exact hq'_in a ⟨hq'_x,hq'_y⟩
      exact hG_below a (scaleA a q) (hscale_mem a q hq_cl) hfq q' hq'_lens hqx hqlo
    · push Not at hq_in
      rw [hf'_out q hq_in] at hfq
      exact hf_vert q hq hfq τ hτ


end
#print axioms cdx24_patch_preserve_existing_corridors
end Poincare4DModern.Core
