import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2WallSafeCancellation5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Wall-safe local cancellation along arbitrary stable and unstable rays

The orthogonal chart alignments preserve the endpoint Morse balls and hence
the prescribed safe neighborhood.
-/

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc4 := Poincare4DModern.DiffTop.Euc 4
private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

set_option maxHeartbeats 1200000 in
/-- Wall-safe local Milnor cancellation in Morse charts having arbitrary
connecting stable/unstable directions. -/
theorem w2_exists_local_milnor_cancellation_rotated_preserving_field_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M}
    {W₀ K_cut₀ : Set M} (hW₀_open : IsOpen W₀) (hKcut₀_cpt : IsCompact K_cut₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    (hXcut₀_van : ∀ x ∉ K_cut₀, X_cut₀.toFun x = 0)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x)
    (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {a b r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hT₀ : 0 < T₀)
    (hFa_p : a < F p - r_p ^ 2)
    (hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2)
    (hFq_b : F q + r_q ^ 2 < b)
    (hX_nn : ∀ x ∈ W₀, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x ∈ W₀, x ≠ p → x ≠ q → 0 < X.lieDeriv F x)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hp_zero : φ_p.symm 0 = p) (hq_zero : φ_q.symm 0 = q)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
    (hφp_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = F p + morseQuad k.1 5 y)
    (hφq_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q.symm y) = F q + morseQuad (k.1 + 1) 5 y)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    {v_p v_q : Euc5} (hvp_norm : ‖v_p‖ = 1) (hvq_norm : ‖v_q‖ = 1)
    (hvp_block : ∀ i : Fin 5, i.1 < k.1 → v_p i = 0)
    (hvq_block : ∀ i : Fin 5, k.1 < i.1 → v_q i = 0)
    (hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (s_p • v_p)) ∈ W₀)
    (hγ₀_end : Φ₀ T₀ (φ_p.symm (s_p • v_p)) = φ_q.symm (s_q • v_q))
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (s_p • v_p))))
    (htrans : ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ w) (φ_p.symm ((orthoAlignRay5 k v_p).symm (insertCoord k (w, s_p)))) =
          φ_q.symm ((orthoAlignRay5 k v_q).symm (insertCoord k (P w, s_q)))) →
      ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0)
    (hSu_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      (∀ i : Fin 5, i.1 < k.1 → y i = 0) → y ≠ (3 * r_p / 4) • v_p →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_p.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_p.symm y)))
    (hSu_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      (∀ i : Fin 5, i.1 < k.1 + 1 → y i = 0) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_q.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_q.symm y)))
    (hSs_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      (∀ i : Fin 5, k.1 < i.1 → y i = 0) → y ≠ (3 * r_q / 4) • v_q →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_q.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_q.symm y)) < a)
    (hSs_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      (∀ i : Fin 5, k.1 ≤ i.1 → y i = 0) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a)
    (V : Set M) (hV : IsOpen V)
    (hφp_V : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ V)
    (hφq_V : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ V)
    (hγ₀_V : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (s_p • v_p)) ∈ V) :
    ∃ (F_new : M → ℝ) (X_new : SmoothVectorField 5 M) (K_supp : Set M),
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      IsCompact K_supp ∧
      K_supp ⊆ W₀ ∧
      K_supp ⊆ {x : M | a < F x ∧ F x < b} ∧
      (∀ x ∉ K_supp, F_new x = F x) ∧
      (∀ x ∉ K_supp, X_new.toFun x = X.toFun x) ∧
      (∀ x ∈ W₀, 0 < X_new.lieDeriv F_new x) ∧
      (∀ x ∈ W₀, ¬ IsCriticalPt 5 F_new x) ∧
      (∀ x ∉ K_supp, X_new.lieDeriv F_new x = X.lieDeriv F x) ∧
      (∀ x : M, 0 ≤ X.lieDeriv F x → 0 ≤ X_new.lieDeriv F_new x) ∧
      (∀ x : M, (∀ z : M, 0 < X.lieDeriv F z ↔ ¬ IsCriticalPt 5 F z) →
        (0 < X_new.lieDeriv F_new x ↔ ¬ IsCriticalPt 5 F_new x)) ∧
      (IsMorse 5 F → IsMorse 5 F_new) ∧
      (∃ K_field : Set M, IsCompact K_field ∧ K_field ⊆ V ∧ K_field ⊆ K_supp ∧
        (∀ x ∉ K_field, X_new.toFun x = X.toFun x)) := by
  let O_p := orthoAlignRay5 k v_p
  let O_q := orthoAlignRay5 k v_q
  obtain ⟨hOp_norm, hOp_vp, hOp_mq, hOp_mg⟩ := orthoAlignRay5_props k true hvp_norm (by simpa using hvp_block)
  obtain ⟨hOq_norm, hOq_vq, hOq_mq, hOq_mg⟩ := orthoAlignRay5_props k false hvq_norm (by simpa using hvq_block)
  change ∀ y : Euc5, morseQuad k.1 5 (O_p y) = morseQuad k.1 5 y at hOp_mq
  change ∀ y : Euc5, morseGrad2 k.1 (O_p y) = O_p (morseGrad2 k.1 y) at hOp_mg
  change ∀ y : Euc5, morseQuad (k.1 + 1) 5 (O_q y) = morseQuad (k.1 + 1) 5 y at hOq_mq
  change ∀ y : Euc5, morseGrad2 (k.1 + 1) (O_q y) = O_q (morseGrad2 (k.1 + 1) y) at hOq_mg
  have hOp_snorm : ∀ y, ‖O_p.symm y‖ = ‖y‖ := fun y => by rw [← hOp_norm (O_p.symm y), O_p.apply_symm_apply]
  have hOq_snorm : ∀ y, ‖O_q.symm y‖ = ‖y‖ := fun y => by rw [← hOq_norm (O_q.symm y), O_q.apply_symm_apply]
  let φ_p' := φ_p.trans O_p.toHomeomorph.toOpenPartialHomeomorph
  let φ_q' := φ_q.trans O_q.toHomeomorph.toOpenPartialHomeomorph
  obtain ⟨hφp'_ma, _, hφp'_tgt, _, hφp'_symm, hφp'_cv⟩ := compose_chart_cle_5d φ_p hφp_ma O_p
  obtain ⟨hφq'_ma, _, hφq'_tgt, _, hφq'_symm, hφq'_cv⟩ := compose_chart_cle_5d φ_q hφq_ma O_q
  have hcb_p' : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p'.target := fun y hy => by
    rw [hφp'_tgt]; refine ⟨O_p.symm y, hcb_p ?_, O_p.apply_symm_apply y⟩
    rw [Metric.mem_closedBall, dist_zero_right, hOp_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy
  have hcb_q' : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q'.target := fun y hy => by
    rw [hφq'_tgt]; refine ⟨O_q.symm y, hcb_q ?_, O_q.apply_symm_apply y⟩
    rw [Metric.mem_closedBall, dist_zero_right, hOq_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy
  have hφp'_img : φ_p'.symm '' Metric.closedBall (0 : Euc5) r_p = φ_p.symm '' Metric.closedBall (0 : Euc5) r_p := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; rw [hφp'_symm]
      exact ⟨O_p.symm y, by rw [Metric.mem_closedBall, dist_zero_right, hOp_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨O_p y, by rw [Metric.mem_closedBall, dist_zero_right, hOp_norm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy, ?_⟩
      rw [hφp'_symm, O_p.symm_apply_apply]
  have hφq'_img : φ_q'.symm '' Metric.closedBall (0 : Euc5) r_q = φ_q.symm '' Metric.closedBall (0 : Euc5) r_q := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; rw [hφq'_symm]
      exact ⟨O_q.symm y, by rw [Metric.mem_closedBall, dist_zero_right, hOq_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨O_q y, by rw [Metric.mem_closedBall, dist_zero_right, hOq_norm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy, ?_⟩
      rw [hφq'_symm, O_q.symm_apply_apply]
  have hOp_symm_ek : O_p.symm (EuclideanSpace.single k (1 : ℝ)) = v_p := by rw [← hOp_vp, O_p.symm_apply_apply]
  have hOq_symm_ek : O_q.symm (EuclideanSpace.single k (1 : ℝ)) = v_q := by rw [← hOq_vq, O_q.symm_apply_apply]
  have hins_sp : insertCoord k (0, s_p) = s_p • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [insertCoord_apply_same, euc5_single_apply]
    · simp [insertCoord_apply_ne k hik, euc5_single_apply, hik]
  have hins_sq : insertCoord k (0, s_q) = s_q • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [insertCoord_apply_same, euc5_single_apply]
    · simp [insertCoord_apply_ne k hik, euc5_single_apply, hik]
  have hγp_eq : φ_p'.symm (insertCoord k (0, s_p)) = φ_p.symm (s_p • v_p) := by
    rw [hφp'_symm, hins_sp, map_smul, hOp_symm_ek]
  have hγq_eq : φ_q'.symm (insertCoord k (0, s_q)) = φ_q.symm (s_q • v_q) := by
    rw [hφq'_symm, hins_sq, map_smul, hOq_symm_ek]
  -- Helper: `O_p` preserves `{∀ i < k, y i = 0}` and `O_q` preserves `{∀ i > k, y i = 0}` (via `morseGrad2` eigenspace!)
  have hOp_fix_lt : ∀ y : Euc5, (∀ i : Fin 5, i.1 < k.1 → y i = 0) → ∀ i : Fin 5, i.1 < k.1 → O_p.symm y i = 0 := by
    intro y hy i hi
    have h1 := hOp_mg (O_p.symm y)
    rw [O_p.apply_symm_apply] at h1
    have h2 : O_p (morseGrad2 k.1 (O_p.symm y)) = morseGrad2 k.1 y := h1.symm
    have h3 : morseGrad2 k.1 (O_p.symm y) = O_p.symm (morseGrad2 k.1 y) := by
      rw [← h2, O_p.symm_apply_apply]
    have hmg_y : morseGrad2 k.1 y = (2 : ℝ) • y := by
      ext j; dsimp [morseGrad2, morseGradVec]
      by_cases hj : j.1 < k.1
      · simp [hj, hy j hj]
      · simp [hj]
    rw [hmg_y, map_smul] at h3
    have hi_eq := congrArg (fun u : Euc5 => u i) h3
    dsimp [morseGrad2, morseGradVec] at hi_eq; simp only [hi, ↓reduceIte] at hi_eq
    linarith only [hi_eq]
  have hOp_fix_ge : ∀ y : Euc5, (∀ i : Fin 5, k.1 ≤ i.1 → y i = 0) → ∀ i : Fin 5, k.1 ≤ i.1 → O_p.symm y i = 0 := by
    intro y hy i hi
    have h1 := hOp_mg (O_p.symm y)
    rw [O_p.apply_symm_apply] at h1
    have h3 : morseGrad2 k.1 (O_p.symm y) = O_p.symm (morseGrad2 k.1 y) := by rw [h1, O_p.symm_apply_apply]
    have hmg_y : morseGrad2 k.1 y = (-2 : ℝ) • y := by
      ext j; dsimp [morseGrad2, morseGradVec]
      by_cases hj : j.1 < k.1
      · simp [hj]
      · simp [hj, hy j (not_lt.mp hj)]
    rw [hmg_y, map_smul] at h3
    have hi_eq := congrArg (fun u : Euc5 => u i) h3
    dsimp [morseGrad2, morseGradVec] at hi_eq; simp only [not_lt.mpr hi, ↓reduceIte] at hi_eq
    linarith only [hi_eq]
  have hOq_fix_gt : ∀ y : Euc5, (∀ i : Fin 5, k.1 < i.1 → y i = 0) → ∀ i : Fin 5, k.1 < i.1 → O_q.symm y i = 0 := by
    intro y hy i hi
    have h1 := hOq_mg (O_q.symm y)
    rw [O_q.apply_symm_apply] at h1
    have h3 : morseGrad2 (k.1 + 1) (O_q.symm y) = O_q.symm (morseGrad2 (k.1 + 1) y) := by rw [h1, O_q.symm_apply_apply]
    have hmg_y : morseGrad2 (k.1 + 1) y = (-2 : ℝ) • y := by
      ext j; dsimp [morseGrad2, morseGradVec]
      by_cases hj : j.1 < k.1 + 1
      · simp [hj]
      · simp [hj, hy j (by omega)]
    rw [hmg_y, map_smul] at h3
    have hi_eq := congrArg (fun u : Euc5 => u i) h3
    dsimp [morseGrad2, morseGradVec] at hi_eq; simp only [show ¬ (i.1 < k.1 + 1) by omega, ↓reduceIte] at hi_eq
    linarith only [hi_eq]
  have hOq_fix_le : ∀ y : Euc5, (∀ i : Fin 5, i.1 < k.1 + 1 → y i = 0) → ∀ i : Fin 5, i.1 < k.1 + 1 → O_q.symm y i = 0 := by
    intro y hy i hi
    have h1 := hOq_mg (O_q.symm y)
    rw [O_q.apply_symm_apply] at h1
    have h3 : morseGrad2 (k.1 + 1) (O_q.symm y) = O_q.symm (morseGrad2 (k.1 + 1) y) := by rw [h1, O_q.symm_apply_apply]
    have hmg_y : morseGrad2 (k.1 + 1) y = (2 : ℝ) • y := by
      ext j; dsimp [morseGrad2, morseGradVec]
      by_cases hj : j.1 < k.1 + 1
      · simp [hj, hy j hj]
      · simp [hj]
    rw [hmg_y, map_smul] at h3
    have hi_eq := congrArg (fun u : Euc5 => u i) h3
    dsimp [morseGrad2, morseGradVec] at hi_eq; simp only [hi, ↓reduceIte] at hi_eq
    linarith only [hi_eq]
  exact w2_exists_local_milnor_cancellation_preserving_field_5d hF hW₀_open hKcut₀_cpt hXcut₀_eq hXcut₀_van
    hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp hsp_lt hsq hsq_lt hT₀ hFa_p hFpq_lt hFq_b hX_nn hX_pos
    hφp'_ma hφq'_ma hcb_p' hcb_q' (by rw [hφp'_symm, map_zero, hp_zero]) (by rw [hφq'_symm, map_zero, hq_zero])
    (hφp'_img ▸ hφp_W₀) (hφq'_img ▸ hφq_W₀) (by rw [hφp'_img, hφq'_img]; exact hφpq_disj)
    (fun y hy => by rw [hφp'_symm, hφp_F (O_p.symm y) (by rw [Metric.mem_closedBall, dist_zero_right, hOp_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy), ← hOp_mq (O_p.symm y), O_p.apply_symm_apply])
    (fun y hy => by rw [hφq'_symm, hφq_F (O_q.symm y) (by rw [Metric.mem_closedBall, dist_zero_right, hOq_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy), ← hOq_mq (O_q.symm y), O_q.apply_symm_apply])
    (fun y hy => by
      have hcb1 : O_p.symm y ∈ Metric.closedBall (0 : Euc5) r_p := by rw [Metric.mem_closedBall, dist_zero_right, hOp_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy
      rw [hφp'_cv X y (hcb_p' hy), hφp_X _ hcb1, ← hOp_mg, O_p.apply_symm_apply])
    (fun y hy => by
      have hcb1 : O_q.symm y ∈ Metric.closedBall (0 : Euc5) r_q := by rw [Metric.mem_closedBall, dist_zero_right, hOq_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy
      rw [hφq'_cv X y (hcb_q' hy), hφq_X _ hcb1, ← hOq_mg, O_q.apply_symm_apply])
    (by rw [hγp_eq]; exact hγ₀_W₀) (by rw [hγp_eq, hγq_eq]; exact hγ₀_end) (by rw [hγp_eq]; exact hγ₀_pos)
    (fun P τ L_P r_P hrP hP0 hτ0 hPfd hPhit => htrans P τ L_P r_P hrP hP0 hτ0 hPfd fun w hw => by
      simpa [hφp'_symm, hφq'_symm] using hPhit w hw)
    (fun y hy hu hnot => by
      rw [hφp'_symm]
      refine hSu_p_transit (O_p.symm y) (by rw [Metric.mem_sphere, dist_zero_right, hOp_snorm]; rwa [Metric.mem_sphere, dist_zero_right] at hy)
        (hOp_fix_lt y fun i hi => by
          have := congrArg (fun w : Euc4 => w ⟨i.1, by omega⟩) hu
          have hp : projU4 k (dropCoord k y) ⟨i.1, by omega⟩ = y i := by
            rw [projU4_apply]; simp only [hi, ↓reduceIte]; rw [dropCoord_apply_coord]
            exact congrArg (fun idx : Fin 5 => y idx) (by
              rw [Fin.succAbove_of_castSucc_lt k ⟨i.1, by omega⟩ (by exact hi)]
              exact Fin.ext rfl)
          rwa [hp] at this)
        fun hEq => hnot ?_
      have hyEq : y = (3 * r_p / 4) • EuclideanSpace.single k (1 : ℝ) := by
        have := congrArg O_p hEq; rw [O_p.apply_symm_apply, map_smul, hOp_vp] at this; exact this
      rw [hyEq]; exact ⟨by ext j; simp [dropCoord_apply_coord, euc5_single_apply, k.succAbove_ne j], by simp [euc5_single_apply]; positivity⟩)
    (fun y hy hu hk => by
      rw [hφq'_symm]
      refine hSu_q_transit (O_q.symm y) (by rw [Metric.mem_sphere, dist_zero_right, hOq_snorm]; rwa [Metric.mem_sphere, dist_zero_right] at hy)
        (hOq_fix_le y fun i hi => by
          by_cases hik : i = k
          · exact hik ▸ hk
          · have hilt : i.1 < k.1 := by have := Fin.val_ne_of_ne hik; omega
            have := congrArg (fun w : Euc4 => w ⟨i.1, by omega⟩) hu
            have hp : projU4 k (dropCoord k y) ⟨i.1, by omega⟩ = y i := by
              rw [projU4_apply]; simp only [hilt, ↓reduceIte]; rw [dropCoord_apply_coord]
              exact congrArg (fun idx : Fin 5 => y idx) (by
                rw [Fin.succAbove_of_castSucc_lt k ⟨i.1, by omega⟩ (by exact hilt)]
                exact Fin.ext rfl)
            rwa [hp] at this))
    (fun y hy hv hnot => by
      rw [hφq'_symm]
      refine hSs_q_transit (O_q.symm y) (by rw [Metric.mem_sphere, dist_zero_right, hOq_snorm]; rwa [Metric.mem_sphere, dist_zero_right] at hy)
        (hOq_fix_gt y fun i hi => by
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt hi).symm
          have hge : k.1 ≤ j.1 := by
            by_contra hlt; push Not at hlt
            have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
            omega
          have := congrArg (fun w : Euc4 => w j) hv
          have hp : projV4 k (dropCoord k y) j = y (k.succAbove j) := by rw [projV4_apply, if_neg (not_lt.mpr hge)]; rfl
          rwa [hp] at this)
        fun hEq => hnot ?_
      have hyEq : y = (3 * r_q / 4) • EuclideanSpace.single k (1 : ℝ) := by
        have := congrArg O_q hEq; rw [O_q.apply_symm_apply, map_smul, hOq_vq] at this; exact this
      rw [hyEq]; exact ⟨by ext j; simp [dropCoord_apply_coord, euc5_single_apply, k.succAbove_ne j], by simp [euc5_single_apply]; positivity⟩)
    (fun y hy hv hk => by
      rw [hφp'_symm]
      refine hSs_p_transit (O_p.symm y) (by rw [Metric.mem_sphere, dist_zero_right, hOp_snorm]; rwa [Metric.mem_sphere, dist_zero_right] at hy)
        (hOp_fix_ge y fun i hi => by
          by_cases hik : i = k
          · exact hik ▸ hk
          · have higt : k.1 < i.1 := by have := Fin.val_ne_of_ne hik; omega
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
            have hge : k.1 ≤ j.1 := by
              by_contra hlt; push Not at hlt
              have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
              omega
            have := congrArg (fun w : Euc4 => w j) hv
            have hp : projV4 k (dropCoord k y) j = y (k.succAbove j) := by rw [projV4_apply, if_neg (not_lt.mpr hge)]; rfl
            rwa [hp] at this))
    V hV (hφp'_img ▸ hφp_V) (hφq'_img ▸ hφq_V) (by rw [hγp_eq]; exact hγ₀_V)

#print axioms w2_exists_local_milnor_cancellation_rotated_preserving_field_5d

end Poincare4DModern.Outer
