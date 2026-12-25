import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B1_CrossGeneric4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 13 — Part 2B2a: Cutoff Collar-Preserving Cross-Genericity Engine

Domain-localized, `U_fix`-freezing, collar-preserving (`R ≤ ‖p.1‖`), band-preserving perturbation
engine for a single regular framed disc `D : CInfFramedDisc b` relative to a compact protected
domain set `K_prot ⊆ Euc 2` (used in Part 2B2 for `K_body k ∪ {pre.x_sym k}`):

1. `swarmW13_exists_compact_cutoff`: builds a `C^∞` cutoff `χ : Euc 2 → ℝ` vanishing on an open
   neighborhood `U_fix ⊇ K_prot`, equal to `1` outside a compact `K_cut ⊆ U_cut`, with globally
   bounded derivative `‖fderiv ℝ χ u‖ ≤ B_χ`.
2. `BandRadialScaled`: collar-radial-scaling invariant preserved under `collarShearDisc`, giving
   uniform `C⁰`-small avoidance of `W₀.framing '' {p | R ≤ ‖p.1‖}` on `{‖x‖ < R}` without
   requiring `K_prot ⊆ {‖u‖ < R}`!
3. `swarmW13_scaleDiscNormal`: normal-fiber rescaling `D_s` (over scaled boundary `b_s`) whose
   framing avoids any finite family of closed sets disjoint from `Set.range D.core`.
4. Three cutoff perturbation substeps + unified `swarmW13_cutoff_singleDisc_step`:
   - `swarmW13_cutoff_make_self_transverse`,
   - `swarmW13_cutoff_make_transverse_to_discs_and_avoid`,
   - `swarmW13_cutoff_eliminate_bad_self_dp`,
   - `swarmW13_cutoff_singleDisc_step`.
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Topology Manifold ContDiff
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

section CutoffCrossGenericEngine

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1: Basic `C⁰` Compactness, Cutoff, Normal Scaling, and Band-Radial Helpers -/

lemma swarmW13_finset_fold_min_mem {α : Type*} (s : Finset α) (ε₀ : ℝ) (f : α → ℝ)
    (hε₀ : 0 < ε₀) (hf : ∀ a, 0 < f a) :
    0 < s.fold min ε₀ f ∧ s.fold min ε₀ f ≤ ε₀ ∧ ∀ a ∈ s, s.fold min ε₀ f ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hε₀, le_rfl, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    refine ⟨lt_min (hf a) ih.1, (min_le_right _ _).trans ih.2.1, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih.2.2 b hbs)

lemma swarmW13_finset_fold_min {α : Type*} [Fintype α] (ε₀ : ℝ) (f : α → ℝ)
    (hε₀ : 0 < ε₀) (hf : ∀ a, 0 < f a) :
    0 < Finset.univ.fold min ε₀ f ∧
    Finset.univ.fold min ε₀ f ≤ ε₀ ∧
    ∀ a : α, Finset.univ.fold min ε₀ f ≤ f a := by
  obtain ⟨h1, h2, h3⟩ := swarmW13_finset_fold_min_mem Finset.univ ε₀ f hε₀ hf
  exact ⟨h1, h2, fun a => h3 a (Finset.mem_univ a)⟩

lemma swarmW13_disc_extMap_core {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (x : ClosedD2) :
    D.extMap (euc2ProdToEuc4 (x.1, 0)) = D.core x :=
  D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)

lemma swarmW13_compactSpace_attachingRegion : CompactSpace attachingRegion :=
  isCompact_iff_compactSpace.mp
    ((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)) (Set.subset_univ _))

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma swarmW13_c0_avoid_closed {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {F : A × Euc 2 → M} (hF : Continuous F)
    {C : Set M} (hC : IsClosed C) (h0 : ∀ a : A, F (a, 0) ∉ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : A, ∀ v : Euc 2, ‖v‖ < ε → F (a, v) ∉ C := by
  classical
  have hopen : IsOpen (F ⁻¹' Cᶜ) := hC.isOpen_compl.preimage hF
  have hcov : ∀ a : A, ∃ (U : Set A) (δ : ℝ), IsOpen U ∧ a ∈ U ∧ 0 < δ ∧
      U ×ˢ Metric.ball (0 : Euc 2) δ ⊆ F ⁻¹' Cᶜ := fun a => by
    have hmem : (a, (0 : Euc 2)) ∈ F ⁻¹' Cᶜ := h0 a
    obtain ⟨U, V, hUo, hVo, haU, h0V, hUV⟩ := isOpen_prod_iff.mp hopen a 0 hmem
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hVo 0 h0V
    exact ⟨U, δ, hUo, haU, hδ, (Set.prod_mono Set.Subset.rfl hB).trans hUV⟩
  choose U δ hUo haU hδ hsub using hcov
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo fun a _ =>
    Set.mem_iUnion.mpr ⟨a, haU a⟩
  obtain ⟨hε_pos, _, hε_le⟩ := swarmW13_finset_fold_min_mem s 1 δ zero_lt_one hδ
  refine ⟨s.fold min 1 δ, hε_pos, fun a v hv => ?_⟩
  obtain ⟨b, hbs, hab⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ a))
  exact hsub b ⟨hab, mem_ball_zero_iff.mpr (lt_of_lt_of_le hv (hε_le b hbs))⟩

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma swarmW13_c0_compl_disj {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {F₁ : A × Euc 2 → M} {F₂ : B × Euc 2 → M}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {S : Set (A × B)} (hS : IsCompact S)
    (h0 : ∀ p ∈ S, F₁ (p.1, 0) ≠ F₂ (p.2, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ S, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < ε → ‖v₂‖ < ε →
      F₁ (p.1, v₁) ≠ F₂ (p.2, v₂) := by
  classical
  have hcov : ∀ p : S, ∃ (U : Set (A × B)) (δ : ℝ), IsOpen U ∧ p.1 ∈ U ∧ 0 < δ ∧
      ∀ q ∈ U, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < δ → ‖v₂‖ < δ → F₁ (q.1, v₁) ≠ F₂ (q.2, v₂) := fun p => by
    obtain ⟨W₁, W₂, hW₁o, hW₂o, h1, h2, hdisj⟩ := t2_separation (h0 p.1 p.2)
    obtain ⟨U₁, V₁, hU₁o, hV₁o, hp₁, h0V₁, hUV₁⟩ :=
      isOpen_prod_iff.mp (hW₁o.preimage hF₁) p.1.1 0 h1
    obtain ⟨U₂, V₂, hU₂o, hV₂o, hp₂, h0V₂, hUV₂⟩ :=
      isOpen_prod_iff.mp (hW₂o.preimage hF₂) p.1.2 0 h2
    obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hV₁o 0 h0V₁
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.isOpen_iff.mp hV₂o 0 h0V₂
    refine ⟨U₁ ×ˢ U₂, min δ₁ δ₂, hU₁o.prod hU₂o, ⟨hp₁, hp₂⟩, lt_min hδ₁ hδ₂,
      fun q hq v₁ v₂ hv₁ hv₂ => ?_⟩
    have hm₁ : F₁ (q.1, v₁) ∈ W₁ :=
      hUV₁ ⟨hq.1, hB₁ (mem_ball_zero_iff.mpr (lt_of_lt_of_le hv₁ (min_le_left _ _)))⟩
    have hm₂ : F₂ (q.2, v₂) ∈ W₂ :=
      hUV₂ ⟨hq.2, hB₂ (mem_ball_zero_iff.mpr (lt_of_lt_of_le hv₂ (min_le_right _ _)))⟩
    exact fun hEq => Set.disjoint_left.mp hdisj hm₁ (hEq ▸ hm₂)
  choose U δ hUo hpU hδ hsub using hcov
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover U hUo fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩
  obtain ⟨hε_pos, _, hε_le⟩ := swarmW13_finset_fold_min_mem s 1 δ zero_lt_one hδ
  refine ⟨s.fold min 1 δ, hε_pos, fun p hp v₁ v₂ hv₁ hv₂ => ?_⟩
  obtain ⟨a, has, hpa⟩ := Set.mem_iUnion₂.mp (hs hp)
  exact hsub a p hpa v₁ v₂ (lt_of_lt_of_le hv₁ (hε_le a has)) (lt_of_lt_of_le hv₂ (hε_le a has))

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma swarmW13_c0_dist_small_of_cont {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {F : A × Euc 2 → M} (hF : Continuous F) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : A) (v : Euc 2), ‖v‖ < ε → dist (F (a, v)) (F (a, 0)) < η := by
  classical
  have hcov : ∀ x : A, ∃ (U : Set A) (δ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < δ ∧
      ∀ y ∈ U, ∀ v : Euc 2, ‖v‖ < δ → dist (F (y, v)) (F (y, 0)) < η := fun x => by
    have hη2 : 0 < η / 2 := half_pos hη
    have hW : IsOpen (Metric.ball (F (x, 0)) (η / 2)) := Metric.isOpen_ball
    obtain ⟨U₁, V, hU₁o, hVo, hxU₁, h0V, hUV⟩ :=
      isOpen_prod_iff.mp (hW.preimage hF) x 0 (Metric.mem_ball_self hη2)
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hVo 0 h0V
    refine ⟨U₁, δ, hU₁o, hxU₁, hδ, fun y hy v hv => ?_⟩
    have h1 : dist (F (y, v)) (F (x, 0)) < η / 2 :=
      Metric.mem_ball.mp (hUV ⟨hy, hB (mem_ball_zero_iff.mpr hv)⟩)
    have h2 : dist (F (y, 0)) (F (x, 0)) < η / 2 :=
      Metric.mem_ball.mp (hUV ⟨hy, hB (Metric.mem_ball_self hδ)⟩)
    calc dist (F (y, v)) (F (y, 0))
        ≤ dist (F (y, v)) (F (x, 0)) + dist (F (x, 0)) (F (y, 0)) := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add h1 (by rwa [dist_comm])
      _ = η := add_halves η
  choose U δ hUo hxU hδ hsub using hcov
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo fun x _ =>
    Set.mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨hε_pos, _, hε_le⟩ := swarmW13_finset_fold_min_mem s 1 δ zero_lt_one hδ
  refine ⟨s.fold min 1 δ, hε_pos, fun x v hv => ?_⟩
  obtain ⟨a, has, hxa⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact hsub a x hxa v (lt_of_lt_of_le hv (hε_le a has))

lemma swarmW13_c0_dist_small {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x : ClosedD2) (v : Euc 2), ‖v‖ < ε →
      dist (D.extMap (euc2ProdToEuc4 (x.1, v))) (D.core x) < η := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hF : Continuous fun p : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (p.1.1, p.2)) :=
    D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨ε, hε, hspec⟩ := swarmW13_c0_dist_small_of_cont hF hη
  refine ⟨ε, hε, fun x v hv => ?_⟩
  simpa only [swarmW13_disc_extMap_core D x] using hspec x v hv

lemma swarmW13_fderiv_smul_norm_le {χ : Euc 2 → ℝ} {φ : Euc 2 → Euc 2}
    (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiff ℝ ∞ φ) (u : Euc 2) :
    ‖fderiv ℝ (fun w => χ w • φ w) u‖ ≤
      ‖fderiv ℝ χ u‖ * ‖φ u‖ + |χ u| * ‖fderiv ℝ φ u‖ := by
  have hd1 := (hχ.differentiable (by simp) u).hasFDerivAt
  have hd2 := (hφ.differentiable (by simp) u).hasFDerivAt
  have hsm := hd1.smul hd2
  change ‖fderiv ℝ (χ • φ) u‖ ≤ _
  rw [hsm.fderiv, add_comm]
  refine (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    have hle : |fderiv ℝ χ u v| ≤ ‖fderiv ℝ χ u‖ * ‖v‖ := by
      simpa only [Real.norm_eq_abs] using (fderiv ℝ χ u).le_opNorm v
    calc |fderiv ℝ χ u v| * ‖φ u‖ ≤ (‖fderiv ℝ χ u‖ * ‖v‖) * ‖φ u‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = ‖fderiv ℝ χ u‖ * ‖φ u‖ * ‖v‖ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) fun v => ?_
    simp only [smul_apply, norm_smul, Real.norm_eq_abs]
    calc |χ u| * ‖fderiv ℝ φ u v‖ ≤ |χ u| * (‖fderiv ℝ φ u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((fderiv ℝ φ u).le_opNorm v) (abs_nonneg _)
      _ = |χ u| * ‖fderiv ℝ φ u‖ * ‖v‖ := by ring

lemma swarmW13_fderiv_smul_const_norm_le {f : Euc 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (c : Euc 2) (u : Euc 2) :
    ‖fderiv ℝ (fun w => f w • c) u‖ ≤ ‖fderiv ℝ f u‖ * ‖c‖ := by
  have h := swarmW13_fderiv_smul_norm_le hf (contDiff_const (c := c)) u
  rw [fderiv_const_apply, norm_zero, mul_zero, add_zero] at h
  exact h

/-- **Smooth Compact Cutoff in `Euc 2`**:
Given ANY compact set `K_prot ⊆ Euc 2` inside an open set `U_cut ⊆ Euc 2`, builds an open
neighborhood `U_fix ⊇ K_prot`, a compact set `K_cut ⊆ U_cut` (`U_fix ⊆ K_cut`), a smooth cutoff
`χ : Euc 2 → ℝ` with values in `[0, 1]`, `χ = 0` on `U_fix`, `χ = 1` outside `K_cut`, and a global
derivative bound `‖fderiv ℝ χ u‖ ≤ B_χ`! -/
lemma swarmW13_exists_compact_cutoff {K_prot U_cut : Set (Euc 2)}
    (hK_cpt : IsCompact K_prot) (hU_open : IsOpen U_cut) (hKU : K_prot ⊆ U_cut) :
    ∃ (U_fix K_cut : Set (Euc 2)) (χ : Euc 2 → ℝ) (B_χ : ℝ),
      IsOpen U_fix ∧ K_prot ⊆ U_fix ∧ IsCompact K_cut ∧ U_fix ⊆ K_cut ∧ K_cut ⊆ U_cut ∧
      ContDiff ℝ ∞ χ ∧ (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) ∧
      (∀ u ∈ U_fix, χ u = 0) ∧ (∀ u ∉ K_cut, χ u = 1) ∧
      0 < B_χ ∧ (∀ u, ‖fderiv ℝ χ u‖ ≤ B_χ) := by
  classical
  have hrad : ∀ a : K_prot, ∃ r : ℝ, 0 < r ∧ Metric.closedBall a.1 r ⊆ U_cut := fun a => by
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hU_open a.1 (hKU a.2)
    exact ⟨δ / 2, half_pos hδ, (Metric.closedBall_subset_ball (by linarith)).trans hB⟩
  choose rad hrad_pos hrad_sub using hrad
  obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover
    (fun a : K_prot => Metric.ball a.1 (rad a / 4)) (fun _ => Metric.isOpen_ball)
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith [hrad_pos ⟨x, hx⟩])⟩
  let U_fix : Set (Euc 2) := ⋃ a ∈ s, Metric.ball a.1 (rad a / 4)
  let K_cut : Set (Euc 2) := ⋃ a ∈ s, Metric.closedBall a.1 (3 / 4 * rad a)
  let χ : Euc 2 → ℝ := fun u => ∏ a ∈ s, (1 - radialBump2D a.1 (rad a) u)
  have hUfix_open : IsOpen U_fix := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hKcut_cpt : IsCompact K_cut := s.isCompact_biUnion fun a _ => isCompact_closedBall _ _
  have hUfix_sub : U_fix ⊆ K_cut := Set.iUnion₂_mono fun a _ =>
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [hrad_pos a]))
  have hKcut_sub : K_cut ⊆ U_cut := Set.iUnion₂_subset fun a _ =>
    (Metric.closedBall_subset_closedBall (by linarith [hrad_pos a])).trans (hrad_sub a)
  have hχ_cd : ContDiff ℝ ∞ χ := by
    have hprod : ∀ t : Finset K_prot, ContDiff ℝ ∞ (fun u => ∏ a ∈ t, (1 - radialBump2D a.1 (rad a) u)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using (contDiff_const (c := (1 : ℝ)))
      | @insert a t ha ih =>
        have hEq : (fun u => ∏ b ∈ insert a t, (1 - radialBump2D b.1 (rad b) u)) =
            fun u => (1 - radialBump2D a.1 (rad a) u) * ∏ b ∈ t, (1 - radialBump2D b.1 (rad b) u) := by
          funext u; exact Finset.prod_insert ha
        rw [hEq]
        exact (contDiff_const.sub (radialBump2D_contDiff a.1 (rad a))).mul ih
    exact hprod s
  have hχ_Icc : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1 := fun u => by
    have haux : ∀ t : Finset K_prot,
        0 ≤ ∏ a ∈ t, (1 - radialBump2D a.1 (rad a) u) ∧
        ∏ a ∈ t, (1 - radialBump2D a.1 (rad a) u) ≤ 1 := fun t => by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        have hIcc := radialBump2D_mem_Icc a.1 (rad a) u
        exact ⟨mul_nonneg (by linarith) ih.1, (mul_le_mul_of_nonneg_left ih.2 (by linarith)).trans (by linarith)⟩
    exact haux s
  have hχ_zero : ∀ u ∈ U_fix, χ u = 0 := fun u hu => by
    obtain ⟨a, has, hua⟩ := Set.mem_iUnion₂.mp hu
    have hle : ‖u - a.1‖ ≤ rad a / 2 := by
      have : ‖u - a.1‖ < rad a / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hua
      linarith [hrad_pos a]
    exact Finset.prod_eq_zero has (by rw [radialBump2D_one_of_le (hrad_pos a) hle, sub_self])
  have hχ_one : ∀ u ∉ K_cut, χ u = 1 := fun u hu => by
    refine Finset.prod_eq_one fun a has => ?_
    have hgt : 3 / 4 * rad a < ‖u - a.1‖ := by
      by_contra hle; push Not at hle
      exact hu (Set.mem_iUnion₂.mpr ⟨a, has, by simpa [Metric.mem_closedBall, dist_eq_norm] using hle⟩)
    rw [radialBump2D_zero_of_ge (hrad_pos a) hgt.le, sub_zero]
  have hB_ex : ∃ B_χ : ℝ, 0 < B_χ ∧ ∀ u, ‖fderiv ℝ χ u‖ ≤ B_χ := by
    have hcont : Continuous fun u => ‖fderiv ℝ χ u‖ := (hχ_cd.continuous_fderiv (by simp)).norm
    by_cases hne : K_cut.Nonempty
    · obtain ⟨u₀, _, hu₀⟩ := hKcut_cpt.exists_isMaxOn hne hcont.continuousOn
      refine ⟨‖fderiv ℝ χ u₀‖ + 1, by positivity, fun u => ?_⟩
      by_cases huK : u ∈ K_cut
      · have hle : ‖fderiv ℝ χ u‖ ≤ ‖fderiv ℝ χ u₀‖ := hu₀ huK
        linarith
      · have hev : χ =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
          filter_upwards [hKcut_cpt.isClosed.isOpen_compl.mem_nhds huK] with w hw
          exact hχ_one w hw
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; positivity
    · refine ⟨1, zero_lt_one, fun u => ?_⟩
      have hev : χ =ᶠ[𝓝 u] fun _ => (1 : ℝ) := Filter.Eventually.of_forall fun w =>
        hχ_one w (fun hw => hne ⟨w, hw⟩)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; norm_num
  obtain ⟨B_χ, hB_pos, hB_le⟩ := hB_ex
  exact ⟨U_fix, K_cut, χ, B_χ, hUfix_open, hs, hKcut_cpt, hUfix_sub, hKcut_sub,
    hχ_cd, hχ_Icc, hχ_zero, hχ_one, hB_pos, hB_le⟩

/-- Uniform normal-fiber rescaling of a regular framed disc `D` over the scaled boundary `b_s`,
keeping `.core` and `discCoreMap4D` identically equal to `D` while making `Set.range D_s.framing`
disjoint from finitely many closed sets `Bdy j` disjoint from `Set.range D.core`! -/
lemma swarmW13_scaleDiscNormal_avoid_closed {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {mE : ℕ} (Bdy : Fin mE → Set M) (hBdy_cl : ∀ j, IsClosed (Bdy j))
    (hBdy_disj : ∀ j, Disjoint (Set.range D.core) (Bdy j)) :
    ∃ (s : ℝ) (_ : 0 < s) (_ : s ≤ 1) (b_s : FramedDiskBoundary M K) (D_s : CInfFramedDisc b_s),
      (∀ z : Euc4, D_s.extMap z = D.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s • (euc4ToEuc2Prod z).2))) ∧
      D_s.core = D.core ∧
      discCoreMap4D D_s = discCoreMap4D D ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_s.extMap (handleToEuc4 p)) ∘ D_s.extMap) (handleToEuc4 p))) ∧
      (∀ j, Disjoint (Set.range D_s.framing) (Bdy j)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hF_cont : Continuous fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)) :=
    D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  choose ε hε_pos hε_spec using fun j : Fin mE =>
    swarmW13_c0_avoid_closed hF_cont (hBdy_cl j) fun x hx => by
      rw [swarmW13_disc_extMap_core D x] at hx
      exact Set.disjoint_left.mp (hBdy_disj j) ⟨x, rfl⟩ hx
  obtain ⟨hεm_pos, hεm_le1, hεm_le⟩ := swarmW13_finset_fold_min (1 : ℝ) ε zero_lt_one hε_pos
  let s : ℝ := Finset.univ.fold min (1 : ℝ) ε / 2
  have hs_pos : 0 < s := half_pos hεm_pos
  have hs_le1 : s ≤ 1 := by dsimp only [s]; linarith
  let scaleV : ClosedD2 → ClosedD2 := fun v =>
    ⟨s • v.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.2) hs_pos.le).trans (by linarith))⟩
  let scaleH : StandardHandle → StandardHandle := fun p => (p.1, scaleV p.2)
  have hscaleH_cont : Continuous scaleH :=
    continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).const_smul s).subtype_mk _)
  have hscaleH_inj : Function.Injective scaleH := fun p₁ p₂ hEq => by
    have hEq' : (p₁.1, scaleV p₁.2) = (p₂.1, scaleV p₂.2) := hEq
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hEq').1
    have h2 : s • (p₁.2 : Euc 2) = s • (p₂.2 : Euc 2) :=
      congrArg Subtype.val (Prod.mk.inj hEq').2
    exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) hs_pos.ne' h2))
  let scaleAtt : attachingRegion → attachingRegion := fun p => ⟨scaleH p.1, p.2⟩
  have hscaleAtt_emb : IsEmbedding scaleAtt := by
    have hcomp : CompactSpace attachingRegion := swarmW13_compactSpace_attachingRegion
    have hcont : Continuous scaleAtt := (hscaleH_cont.comp continuous_subtype_val).subtype_mk _
    have hinj : Function.Injective scaleAtt := fun a b h => Subtype.ext (hscaleH_inj (congrArg Subtype.val h))
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  let b_s : FramedDiskBoundary M K := {
    map := b.map ∘ scaleAtt
    isEmbedding := b.isEmbedding.comp hscaleAtt_emb
    disjoint_obstacle := b.disjoint_obstacle.mono_left (Set.range_comp_subset_range _ _) }
  let L_s_lin : Euc4 →ₗ[ℝ] Euc4 := {
    toFun := fun z => WithLp.toLp 2 ![z 0, z 1, s * z 2, s * z 3]
    map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
    map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_left_comm] }
  let L_s : Euc4 →L[ℝ] Euc4 := L_s_lin.toContinuousLinearMap
  have hLs_apply : ∀ z : Euc4, L_s z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s • (euc4ToEuc2Prod z).2) := fun z => by
    ext i; fin_cases i <;> simp [L_s, L_s_lin, euc2ProdToEuc4, euc4ToEuc2Prod]
  have hLs_bij : Function.Bijective L_s := by
    let L_inv_lin : Euc4 →ₗ[ℝ] Euc4 := {
      toFun := fun z => WithLp.toLp 2 ![z 0, z 1, s⁻¹ * z 2, s⁻¹ * z 3]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_left_comm] }
    refine Function.bijective_iff_has_inverse.mpr ⟨L_inv_lin, fun z => ?_, fun z => ?_⟩
    · ext i; fin_cases i <;> simp [L_s, L_s_lin, L_inv_lin, inv_mul_cancel_left₀ hs_pos.ne']
    · ext i; fin_cases i <;> simp [L_s, L_s_lin, L_inv_lin, mul_inv_cancel_left₀ hs_pos.ne']
  let D_s : CInfFramedDisc b_s := {
    framing := D.framing.comp ⟨scaleH, hscaleH_cont⟩
    agrees_boundary := fun p => D.agrees_boundary (scaleAtt p)
    disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨scaleH p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU, hInj⟩ := D.locally_injective (scaleH p)
      exact ⟨scaleH ⁻¹' U, hscaleH_cont.continuousAt.preimage_mem_nhds hU,
        fun a ha b hb hEq => hscaleH_inj (hInj ha hb hEq)⟩
    extMap := D.extMap ∘ L_s
    contMDiff_extMap := D.contMDiff_extMap.comp L_s.contDiff.contMDiff
    extMap_eq := fun p => by
      change D.extMap (L_s (handleToEuc4 p)) = D.framing (scaleH p)
      have hL : L_s (handleToEuc4 p) = handleToEuc4 (scaleH p) := by
        rw [hLs_apply]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      rw [hL, D.extMap_eq] }
  have hDs_core : D_s.core = D.core := by
    ext x; change D.framing (x, scaleV ⟨0, _⟩) = D.framing (x, ⟨0, _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero s))
  have hDs_map : discCoreMap4D D_s = discCoreMap4D D := by
    funext u; change D.extMap (L_s (euc2ProdToEuc4 (u, 0))) = D.extMap (euc2ProdToEuc4 (u, 0))
    rw [hLs_apply, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  have hDs_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_s.extMap (handleToEuc4 p)) ∘ D_s.extMap) (handleToEuc4 p)) := by
    intro p
    have hL : L_s (handleToEuc4 p) = handleToEuc4 (scaleH p) := by
      rw [hLs_apply]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    have heq : D_s.extMap (handleToEuc4 p) = D.extMap (handleToEuc4 (scaleH p)) := by
      change D.extMap (L_s (handleToEuc4 p)) = _; rw [hL]
    let e := chartAt Euc4 (D.extMap (handleToEuc4 (scaleH p)))
    have hchart_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (D.extMap (handleToEuc4 (scaleH p))) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := D.extMap (handleToEuc4 (scaleH p)))).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source _ _))
    have hda : DifferentiableAt ℝ (e ∘ D.extMap) (handleToEuc4 (scaleH p)) :=
      ((hchart_at.comp (handleToEuc4 (scaleH p)) D.contMDiff_extMap.contMDiffAt).mdifferentiableAt (by simp)).differentiableAt
    have hcomp : fderiv ℝ (e ∘ D.extMap ∘ L_s) (handleToEuc4 p) =
        (fderiv ℝ (e ∘ D.extMap) (handleToEuc4 (scaleH p))).comp L_s := by
      have h1 := HasFDerivAt.comp (handleToEuc4 p)
        (by rw [hL]; exact hda.hasFDerivAt) L_s.hasFDerivAt
      exact h1.fderiv
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (D_s.extMap (handleToEuc4 p)) ∘ (D.extMap ∘ L_s)) (handleToEuc4 p))
    rw [heq]
    change Function.Bijective (fderiv ℝ (e ∘ D.extMap ∘ L_s) (handleToEuc4 p))
    rw [hcomp]
    exact (hD_bij (scaleH p)).comp hLs_bij
  have hDs_disj : ∀ j, Disjoint (Set.range D_s.framing) (Bdy j) := by
    intro j; rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hmem
    have h1 : D_s.framing p = D.extMap (euc2ProdToEuc4 (p.1.1, s • p.2.1)) := by
      change D.framing (scaleH p) = _
      rw [← D.extMap_eq (scaleH p)]; rfl
    rw [h1] at hmem
    have hlt : ‖s • (p.2 : Euc 2)‖ < ε j := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      have hp2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      have hle : Finset.univ.fold min (1 : ℝ) ε ≤ ε j := hεm_le j
      have hmul : s * ‖(p.2 : Euc 2)‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hp2 hs_pos.le
      dsimp only [s] at hmul ⊢; linarith
    exact hε_spec j p.1 (s • p.2.1) hlt hmem
  exact ⟨s, hs_pos, hs_le1, b_s, D_s, fun z => congrArg D.extMap (hLs_apply z), hDs_core, hDs_map, hDs_bij, hDs_disj⟩

/-! ## Section 2: Collar-Radial-Scaling Invariant `BandRadialScaled` & Band-Avoidance Engine -/

/-- Near the outer band `{R ≤ ‖p.1‖}`, `D.framing` agrees with `W₀.framing` up to radially
contractive normal-fiber scaling (keeping `p.1` unchanged!). Preserved under `collarShearDisc`! -/
def BandRadialScaled {K : Set M} {b : FramedDiskBoundary M K}
    (W₀ D : CInfFramedDisc b) (R : ℝ) : Prop :=
  ∃ R_in : ℝ, R_in < R ∧ ∀ p : StandardHandle, R_in < ‖(p.1 : Euc 2)‖ →
    ∃ v : ClosedD2, ‖(v : Euc 2)‖ ≤ ‖(p.2 : Euc 2)‖ ∧ D.framing p = W₀.framing (p.1, v)

lemma swarmW13_bandRadialScaled_collarShear {K : Set M} {b : FramedDiskBoundary M K}
    {W₀ D : CInfFramedDisc b} {R r₀ : ℝ}
    (hBR : BandRadialScaled W₀ D R)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    BandRadialScaled W₀ (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij) R := by
  obtain ⟨R_in, hRin_lt, hRin⟩ := hBR
  refine ⟨max R_in r₀, max_lt hRin_lt hr₀_lt, fun p hp => ?_⟩
  have hp_in : R_in < ‖(p.1 : Euc 2)‖ := lt_of_le_of_lt (le_max_left _ _) hp
  have hp_r0 : r₀ < ‖(p.1 : Euc 2)‖ := lt_of_le_of_lt (le_max_right _ _) hp
  let sc : ℝ := collarNormalScaleFactor r₀ R p.1.1
  have hsc_bd := collarNormalScaleFactor_bounds r₀ R p.1.1
  let w : ClosedD2 := ⟨sc • p.2.1, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hsc_bd.1])]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (by linarith [hsc_bd.1])).trans
      (by linarith [hsc_bd.2]))⟩
  have hfr_eq : (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij).framing p =
      D.framing (p.1, w) := by
    rw [← (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij).extMap_eq p,
      ← D.extMap_eq (p.1, w)]
    change D.extMap (collarShearMap4D r₀ R φ (handleToEuc4 p)) = D.extMap (handleToEuc4 (p.1, w))
    congr 1
    simp only [collarShearMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hφ_supp p.1.1 hp_r0, add_zero]
    rfl
  obtain ⟨v, hv_le, hv_eq⟩ := hRin (p.1, w) hp_in
  refine ⟨v, hv_le.trans ?_, hfr_eq.trans hv_eq⟩
  change ‖sc • (p.2 : Euc 2)‖ ≤ ‖(p.2 : Euc 2)‖
  rw [norm_smul, Real.norm_of_nonneg (by linarith [hsc_bd.1])]
  nlinarith [norm_nonneg (p.2 : Euc 2), hsc_bd.2]

/-- **Uniform `C⁰`-Small Band Avoidance**:
Given `BandRadialScaled W₀ D R`, `hD_band_avoid`, and `W₀`'s band regularity (`band_regular_injective`
+ `W_self_band_clear`), returns `ε_band > 0` such that for ANY `v` with `‖v‖ < ε_band`,
`D.extMap (x.1, v) ∉ W₀.framing '' {q | R ≤ ‖q.1‖}` for ALL `x : ClosedD2` with `‖x.1‖ < R`! -/
lemma swarmW13_exists_band_clear_eps {K : Set M} {b : FramedDiskBoundary M K}
    (W₀ D : CInfFramedDisc b) {R : ℝ}
    (hBR : BandRadialScaled W₀ D R)
    (hD_band_eq : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D.framing p = W₀.framing p)
    (hD_band_avoid : ∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
      D.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖})
    (hW0_band_reg : ∀ p q : StandardHandle,
      ((p.2 : Euc 2) = 0 ∨ R ≤ ‖(p.1 : Euc 2)‖) → ((q.2 : Euc 2) = 0 ∨ R ≤ ‖(q.1 : Euc 2)‖) →
      ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) → W₀.framing p = W₀.framing q → p = q)
    (hW0_self_band : ∀ x y : ClosedD2, x ≠ y → W₀.core x = W₀.core y →
      ‖(x : Euc 2)‖ < R ∧ ‖(y : Euc 2)‖ < R) :
    ∃ ε_band : ℝ, 0 < ε_band ∧ ∀ (x : ClosedD2) (v : Euc 2), ‖(x : Euc 2)‖ < R → ‖v‖ < ε_band →
      D.extMap (euc2ProdToEuc4 (x.1, v)) ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖} := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨R_in, hRin_lt, hRin⟩ := hBR
  -- 1. Uniform local injectivity radius `δ_loc > 0` for `W₀.framing` on compact `{u | R ≤ ‖u‖} × {0}`!
  let BandU : Set ClosedD2 := {u : ClosedD2 | R ≤ ‖(u : Euc 2)‖}
  have hBandU_cpt : IsCompact BandU := (isClosed_le continuous_const continuous_subtype_val.norm).isCompact
  have hloc : ∀ u : BandU, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ p₁ p₂ : StandardHandle,
        ‖(p₁.1 : Euc 2) - u.1.1‖ < ρ → ‖(p₁.2 : Euc 2)‖ < ρ →
        ‖(p₂.1 : Euc 2) - u.1.1‖ < ρ → ‖(p₂.2 : Euc 2)‖ < ρ →
        W₀.framing p₁ = W₀.framing p₂ → p₁ = p₂ := fun u => by
    let p₀ : StandardHandle := (u.1, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨U, hU_nhds, hU_inj⟩ := W₀.locally_injective p₀
    obtain ⟨ρ, hρ_pos, hB⟩ := Metric.mem_nhds_iff.mp hU_nhds
    refine ⟨ρ, hρ_pos, fun p₁ p₂ h11 h12 h21 h22 hEq => hU_inj (hB ?_) (hB ?_) hEq⟩
    · rw [Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      simpa only [p₀, sub_zero] using max_lt h11 h12
    · rw [Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      simpa only [p₀, sub_zero] using max_lt h21 h22
  choose ρ_loc hρ_pos hρ_inj using hloc
  obtain ⟨s, hs⟩ := hBandU_cpt.elim_finite_subcover
    (fun u : BandU => Metric.ball u.1 (ρ_loc u / 2)) (fun _ => Metric.isOpen_ball)
    fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (half_pos (hρ_pos ⟨u, hu⟩))⟩
  let δ_min : ℝ := s.fold min (min 1 (R - R_in)) (fun u => ρ_loc u / 2)
  have hδ_pos : 0 < δ_min := by
    have haux : ∀ t : Finset BandU, 0 < t.fold min (min 1 (R - R_in)) (fun u => ρ_loc u / 2) := fun t => by
      induction t using Finset.induction_on with
      | empty => exact lt_min zero_lt_one (sub_pos.mpr hRin_lt)
      | @insert a t ha ih => rw [Finset.fold_insert ha]; exact lt_min (half_pos (hρ_pos a)) ih
    exact haux s
  have hδ_le_base : δ_min ≤ min 1 (R - R_in) := by
    have haux : ∀ t : Finset BandU, t.fold min (min 1 (R - R_in)) (fun u => ρ_loc u / 2) ≤ min 1 (R - R_in) := fun t => by
      induction t using Finset.induction_on with
      | empty => exact le_rfl
      | @insert a t ha ih => rw [Finset.fold_insert ha]; exact (min_le_right _ _).trans ih
    exact haux s
  have hδ_le_s : ∀ a ∈ s, δ_min ≤ ρ_loc a / 2 := by
    have haux : ∀ t : Finset BandU, ∀ a ∈ t,
        t.fold min (min 1 (R - R_in)) (fun u => ρ_loc u / 2) ≤ ρ_loc a / 2 := fun t => by
      induction t using Finset.induction_on with
      | empty => intro a ha; exact absurd ha (Finset.notMem_empty a)
      | @insert b t hb ih =>
        intro a ha; rw [Finset.fold_insert hb]
        rcases Finset.mem_insert.mp ha with rfl | hat
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih a hat)
    exact haux s
  -- 2. Compact far set `K_far`: `D.core x ≠ W₀.framing q` everywhere on `K_far`!
  let K_far : Set (ClosedD2 × StandardHandle) :=
    {z | R ≤ ‖(z.2.1 : Euc 2)‖ ∧ (δ_min ≤ ‖(z.1 : Euc 2) - z.2.1.1‖ ∨ δ_min ≤ ‖(z.2.2 : Euc 2)‖)}
  have hKfar_cpt : IsCompact K_far := by
    have hcl : IsClosed K_far :=
      (isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).comp continuous_snd).norm).inter
        ((isClosed_le continuous_const
          ((continuous_subtype_val.comp continuous_fst).sub
            ((continuous_subtype_val.comp continuous_fst).comp continuous_snd)).norm).union
          (isClosed_le continuous_const
            ((continuous_subtype_val.comp continuous_snd).comp continuous_snd).norm))
    exact (isCompact_univ : IsCompact (Set.univ : Set (ClosedD2 × StandardHandle))).of_isClosed_subset hcl (Set.subset_univ _)
  obtain ⟨ε_far, hεfar_pos, hεfar⟩ := swarmW13_c0_compl_disj
    (F₁ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (F₂ := fun zv : StandardHandle × Euc 2 => W₀.framing zv.1)
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (W₀.framing.continuous.comp continuous_fst)
    hKfar_cpt
    (fun ⟨x, q⟩ hzq hEq => by
      rw [swarmW13_disc_extMap_core D x] at hEq
      by_cases hxR : ‖(x : Euc 2)‖ < R
      · exact hD_band_avoid x hxR ⟨q, hzq.1, hEq.symm⟩
      · push Not at hxR
        have hx0 : D.core x = W₀.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          hD_band_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxR
        rw [hx0] at hEq
        by_cases hq2 : (q.2 : Euc 2) = 0
        · rcases hzq.2 with hdist | hqnorm
          · have hne : x ≠ q.1 := fun h => by rw [h, sub_self, norm_zero] at hdist; linarith
            have hqcore : W₀.framing q = W₀.core q.1 := by
              change W₀.framing (q.1, q.2) = W₀.framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
              congr 1; exact Prod.ext rfl (Subtype.ext hq2)
            rw [hqcore] at hEq
            linarith [(hW0_self_band x q.1 hne hEq).1]
          · rw [hq2, norm_zero] at hqnorm; linarith
        · have hpeq := hW0_band_reg (x, ⟨0, mem_closedBall_self zero_le_one⟩) q
            (Or.inr hxR) (Or.inr hzq.1) (Or.inr hq2) hEq
          exact hq2 (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hpeq).symm)
  -- 3. Combine `min ε_far δ_min`!
  refine ⟨min ε_far δ_min, lt_min hεfar_pos hδ_pos, fun x v hxR hv ⟨q, hqR, hqEq⟩ => ?_⟩
  have hv_far : ‖v‖ < ε_far := lt_of_lt_of_le hv (min_le_left _ _)
  have hv_δ : ‖v‖ < δ_min := lt_of_lt_of_le hv (min_le_right _ _)
  have hv_le1 : ‖v‖ ≤ 1 := hv_δ.le.trans (hδ_le_base.trans (min_le_left _ _))
  have hnear : ‖(x : Euc 2) - q.1.1‖ < δ_min ∧ ‖(q.2 : Euc 2)‖ < δ_min := by
    by_contra hnot
    have hmem : (x, q) ∈ K_far := ⟨hqR, by
      by_cases h1 : δ_min ≤ ‖(x : Euc 2) - q.1.1‖
      · exact Or.inl h1
      · push Not at h1
        exact Or.inr (not_lt.mp fun h2 => hnot ⟨h1, h2⟩)⟩
    exact hεfar (x, q) hmem v 0 hv_far (by simp [hεfar_pos]) hqEq.symm
  have hx_gt_Rin : R_in < ‖(x : Euc 2)‖ := by
    have htri : ‖(q.1 : Euc 2)‖ ≤ ‖(x : Euc 2) - q.1.1‖ + ‖(x : Euc 2)‖ := by
      have := norm_add_le (q.1.1 - x.1) x.1; rw [sub_add_cancel, norm_sub_rev] at this; exact this
    have hδR : δ_min ≤ R - R_in := hδ_le_base.trans (min_le_right _ _)
    change R ≤ ‖(q.1 : Euc 2)‖ at hqR
    linarith [hnear.1]
  let p_x : StandardHandle := (x, ⟨v, mem_closedBall_zero_iff.mpr hv_le1⟩)
  obtain ⟨w, hw_le, hw_eq⟩ := hRin p_x hx_gt_Rin
  have hD_eq_W0 : D.extMap (euc2ProdToEuc4 (x.1, v)) = W₀.framing (x, w) := by
    have h1 : D.extMap (euc2ProdToEuc4 (x.1, v)) = D.framing p_x := by
      simpa only [handleToEuc4] using D.extMap_eq p_x
    exact h1.trans hw_eq
  rw [hD_eq_W0] at hqEq
  obtain ⟨a, has, hqa⟩ := Set.mem_iUnion₂.mp (hs hqR)
  have hq_dist : ‖(q.1 : Euc 2) - a.1.1‖ < ρ_loc a / 2 := by
    simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hqa
  have hδ_a : δ_min ≤ ρ_loc a / 2 := hδ_le_s a has
  have hx_dist : ‖(x : Euc 2) - a.1.1‖ < ρ_loc a := by
    have htri : ‖(x : Euc 2) - a.1.1‖ ≤ ‖(x : Euc 2) - q.1.1‖ + ‖(q.1 : Euc 2) - a.1.1‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x.1 - q.1.1) (q.1.1 - a.1.1)
    linarith [hnear.1]
  have hw_lt : ‖(w : Euc 2)‖ < ρ_loc a := by
    have h1 : ‖(w : Euc 2)‖ ≤ ‖v‖ := hw_le
    linarith [hρ_pos a]
  have hq2_lt : ‖(q.2 : Euc 2)‖ < ρ_loc a := by linarith [hnear.2, hρ_pos a]
  have hpeq := hρ_inj a (x, w) q hx_dist hw_lt (by linarith [hρ_pos a]) hq2_lt hqEq.symm
  have hx_eq_q : x = q.1 := congrArg Prod.fst hpeq
  change R ≤ ‖(q.1 : Euc 2)‖ at hqR
  rw [← hx_eq_q] at hqR
  linarith

/-! ## Section 3: Cutoff Collar-Preserving Perturbation Substeps (1–3) & Combined Step -/

/-- **Cutoff Substep 1 — Self-Transversality Freezing `U_fix`**:
Wraps `swarmW09B_disc_make_self_transverse_collar` by multiplying `φ` by the smooth cutoff `χ`
(`χ = 0` on `U_fix`, `χ = 1` outside `K_cut`), preserving `U_fix`, `{R ≤ ‖p.1‖}`, `BandRadialScaled`,
`ClosedAvoidAll` (everywhere), `ClosedAvoidInt` (on `{‖x‖ < R}`), and `W₀`-band clearance! -/
theorem swarmW13_cutoff_make_self_transverse
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (W₀ D : CInfFramedDisc b)
    {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hBR : BandRadialScaled W₀ D R)
    (hD_band_eq : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D.framing p = W₀.framing p)
    (hD_band_avoid : ∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
      D.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖})
    (hW0_band_reg : ∀ p q : StandardHandle,
      ((p.2 : Euc 2) = 0 ∨ R ≤ ‖(p.1 : Euc 2)‖) → ((q.2 : Euc 2) = 0 ∨ R ≤ ‖(q.1 : Euc 2)‖) →
      ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) → W₀.framing p = W₀.framing q → p = q)
    (hW0_self_band : ∀ x y : ClosedD2, x ≠ y → W₀.core x = W₀.core y →
      ‖(x : Euc 2)‖ < R ∧ ‖(y : Euc 2)‖ < R)
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R)
    {ClosedAvoidAll ClosedAvoidInt : Set M}
    (hClAll_cl : IsClosed ClosedAvoidAll) (hClAll_av : ∀ x : ClosedD2, D.core x ∉ ClosedAvoidAll)
    (hClInt_cl : IsClosed ClosedAvoidInt)
    (hClInt_av : ∀ x : ClosedD2, ‖x.1‖ < R → D.core x ∉ ClosedAvoidInt)
    {U_fix K_cut : Set (Euc 2)} {χ : Euc 2 → ℝ} {B_χ : ℝ}
    (hKcut_cpt : IsCompact K_cut)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_Icc : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1)
    (hχ_zero : ∀ u ∈ U_fix, χ u = 0) (hχ_one : ∀ u ∉ K_cut, χ u = 1)
    (hBχ_pos : 0 < B_χ) (hBχ_le : ∀ u, ‖fderiv ℝ χ u‖ ≤ B_χ)
    (hKcut_no_self : ∀ x y : ClosedD2, x.1 ∈ K_cut → x ≠ y → D.core x ≠ D.core y)
    (hKcut_av_int : ∀ x : ClosedD2, x.1 ∈ K_cut → D.core x ∉ ClosedAvoidInt)
    {ε_dist : ℝ} (hε_dist : 0 < ε_dist) :
    ∃ D' : CInfFramedDisc b,
      Set.range D'.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = D.framing p) ∧
      BandRadialScaled W₀ D' R ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
        D'.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖}) ∧
      (∀ u ∈ U_fix, discCoreMap4D D' u = discCoreMap4D D u) ∧
      (∀ x : ClosedD2, dist (D'.core x) (D.core x) < ε_dist) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x.1 y.1 ≠ 0) ∧
      (∀ x : ClosedD2, D'.core x ∉ ClosedAvoidAll) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → D'.core x ∉ ClosedAvoidInt) ∧
      (∀ x y : ClosedD2, x.1 ∈ K_cut → x ≠ y → D'.core x ≠ D'.core y) ∧
      (∀ x : ClosedD2, x.1 ∈ K_cut → D'.core x ∉ ClosedAvoidInt) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hF_cont : Continuous fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)) :=
    D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj D hD_bij
  obtain ⟨ε_dist_φ, hεdist_pos, hεdist⟩ := swarmW13_c0_dist_small D hε_dist
  obtain ⟨ε_band, hεband_pos, hεband⟩ :=
    swarmW13_exists_band_clear_eps W₀ D hBR hD_band_eq hD_band_avoid hW0_band_reg hW0_self_band
  obtain ⟨ε_all, hεall_pos, hεall⟩ := swarmW13_c0_avoid_closed hF_cont hClAll_cl fun x => by
    rw [swarmW13_disc_extMap_core D x]; exact hClAll_av x
  let K_cutD : Set ClosedD2 := {x : ClosedD2 | x.1 ∈ K_cut}
  have hKcutD_cpt : IsCompact K_cutD :=
    (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (hKcut_cpt.isClosed.preimage continuous_subtype_val) (Set.subset_univ _)
  have : CompactSpace K_cutD := isCompact_iff_compactSpace.mp hKcutD_cpt
  obtain ⟨ε_kInt, hεkInt_pos, hεkInt⟩ := swarmW13_c0_avoid_closed
    (F := fun zv : K_cutD × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
    hClInt_cl fun x => by
      rw [swarmW13_disc_extMap_core D x.1]; exact hKcut_av_int x.1 x.2
  let K_cutSelf : Set (ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧ (p.1.1 ∈ K_cut ∨ p.2.1 ∈ K_cut)}
  have hKcutSelf_cpt : IsCompact K_cutSelf :=
    ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm)).inter
      ((hKcut_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).union
        (hKcut_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_snd)))).isCompact
  obtain ⟨ε_kSelf, hεkSelf_pos, hεkSelf⟩ := swarmW13_c0_compl_disj hF_cont hF_cont hKcutSelf_cpt
    fun p hp hEq => by
      rw [swarmW13_disc_extMap_core D p.1, swarmW13_disc_extMap_core D p.2] at hEq
      have hne : p.1 ≠ p.2 := fun h => by
        have hge := hp.1; rw [h, sub_self, norm_zero] at hge; linarith
      rcases hp.2 with h1 | h2
      · exact hKcut_no_self p.1 p.2 h1 hne hEq
      · exact hKcut_no_self p.2 p.1 h2 hne.symm hEq.symm
  let ε_lim : ℝ := min (min (min ε_inj ε_dist_φ) (min ε_band ε_all)) (min ε_kInt ε_kSelf)
  have hεlim_pos : 0 < ε_lim :=
    lt_min (lt_min (lt_min hε_inj_pos hεdist_pos) (lt_min hεband_pos hεall_pos))
      (lt_min hεkInt_pos hεkSelf_pos)
  let ε_bound : ℝ := min ε_lim (ε_lim / (B_χ + 2))
  have hεb_pos : 0 < ε_bound := lt_min hεlim_pos (div_pos hεlim_pos (by linarith))
  -- Call 09B1 self-transversality engine on `D` with `ClosedAvoid := ClosedAvoidAll ∪ ClosedAvoidInt`:
  obtain ⟨r₀, hr₀_pos, hr₀_lt, φ, hφ_cd, hφ_supp, hφ_bd, hφ_sm, hFull_selfC, hFull_selfTr, hFull_cl, _⟩ :=
    swarmW09B_disc_make_self_transverse_collar orient (mS := 0) (K_S := (∅ : Set M)) Fin.elim0
      (fun j => j.elim0) D hR_pos hR_le hD_bij hD_self_central (hClAll_cl.union hClInt_cl)
      (fun x hx hmem => hmem.elim (hClAll_av x) (hClInt_av x hx)) (fun j => j.elim0) hεb_pos
  let ψ : Euc 2 → Euc 2 := fun u => χ u • φ u
  have hψ_cd : ContDiff ℝ ∞ ψ := hχ_cd.smul hφ_cd
  have hψ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → ψ u = 0 := fun u hu => by
    dsimp only [ψ]; rw [hφ_supp u hu, smul_zero]
  have hψ_norm : ∀ u : Euc 2, ‖ψ u‖ < ε_lim := fun u => by
    dsimp only [ψ]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_Icc u).1]
    have h1 : ‖φ u‖ < ε_lim := lt_of_lt_of_le (hφ_sm u).1 (min_le_left _ _)
    nlinarith [(hχ_Icc u).2, norm_nonneg (φ u)]
  have hψ_fd : ∀ u : Euc 2, ‖fderiv ℝ ψ u‖ < ε_lim := fun u => by
    have h1 := swarmW13_fderiv_smul_norm_le hχ_cd hφ_cd u
    have h2 : |χ u| ≤ 1 := by rw [abs_of_nonneg (hχ_Icc u).1]; exact (hχ_Icc u).2
    have h3 : ‖φ u‖ < ε_lim / (B_χ + 2) := lt_of_lt_of_le (hφ_sm u).1 (min_le_right _ _)
    have h4 : ‖fderiv ℝ φ u‖ < ε_lim / (B_χ + 2) := lt_of_lt_of_le (hφ_sm u).2 (min_le_right _ _)
    have hB2 : 0 < B_χ + 2 := by linarith
    calc ‖fderiv ℝ ψ u‖ ≤ ‖fderiv ℝ χ u‖ * ‖φ u‖ + |χ u| * ‖fderiv ℝ φ u‖ := h1
      _ ≤ B_χ * ‖φ u‖ + 1 * ‖fderiv ℝ φ u‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hBχ_le u) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ < B_χ * (ε_lim / (B_χ + 2)) + 1 * (ε_lim / (B_χ + 2)) :=
          add_lt_add (mul_lt_mul_of_pos_left h3 hBχ_pos) (by linarith)
      _ = (B_χ + 1) * (ε_lim / (B_χ + 2)) := by ring
      _ < (B_χ + 2) * (ε_lim / (B_χ + 2)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hεlim_pos hB2)
      _ = ε_lim := mul_div_cancel₀ _ hB2.ne'
  have hψ_bd : ∀ u : Euc 2, ‖ψ u‖ ≤ 1 / 4 := fun u => by
    dsimp only [ψ]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_Icc u).1]
    nlinarith [(hχ_Icc u).2, hφ_bd u, norm_nonneg (φ u)]
  let D_full := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij
  have hD'_core := collarShearDisc_core_eq D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij
  have hD'_map := collarShearDisc_discCoreMap4D_eq D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij
  have hDF_core := collarShearDisc_core_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hDF_map := collarShearDisc_discCoreMap4D_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_noKcut : ∀ x y : ClosedD2, x.1 ∈ K_cut → x ≠ y → D'.core x ≠ D'.core y := by
    intro x y hxK hne hEq
    rw [hD'_core x, hD'_core y] at hEq
    by_cases hlt : ‖(x : Euc 2) - y.1‖ < δ_inj
    · exact hinj ψ hψ_cd
        (fun u _ => lt_of_lt_of_le (hψ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
        (fun u _ => lt_of_lt_of_le (hψ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
        x y hlt hne hEq
    · push Not at hlt
      exact hεkSelf (x, y) ⟨hlt, Or.inl hxK⟩ (ψ x.1) (ψ y.1)
        (lt_of_lt_of_le (hψ_norm x.1) ((min_le_right _ _).trans (min_le_right _ _)))
        (lt_of_lt_of_le (hψ_norm y.1) ((min_le_right _ _).trans (min_le_right _ _))) hEq
  have hD'_out_ev : ∀ u : Euc 2, u ∉ K_cut → discCoreMap4D D' =ᶠ[𝓝 u] discCoreMap4D D_full := by
    intro u hu
    filter_upwards [hKcut_cpt.isClosed.isOpen_compl.mem_nhds hu] with w hw
    rw [hD'_map, hDF_map]; dsimp only [ψ]; rw [hχ_one w hw, one_smul]
  refine ⟨D', collarShearDisc_range_subset D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij,
    fun p hp => collarShearDisc_framing_eq_of_norm_ge D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij hp,
    swarmW13_bandRadialScaled_collarShear hBR hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij,
    fun x hx => by
      rw [hD'_core x]
      exact hεband x (ψ x.1) hx
        (lt_of_lt_of_le (hψ_norm x.1) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
    fun u hu => by
      rw [hD'_map]; dsimp only [ψ]; rw [hχ_zero u hu, zero_smul]; rfl,
    fun x => by
      rw [hD'_core x]
      exact hεdist x (ψ x.1)
        (lt_of_lt_of_le (hψ_norm x.1) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))),
    collarShearDisc_bijective_fderiv D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij,
    ?_, ?_, ?_, ?_, hD'_noKcut, ?_⟩
  · intro x y hne hEq
    have hxnot : x.1 ∉ K_cut := fun h => hD'_noKcut x y h hne hEq
    have hynot : y.1 ∉ K_cut := fun h => hD'_noKcut y x h hne.symm hEq.symm
    have hEqF : D_full.core x = D_full.core y := by
      rw [hDF_core x, hDF_core y]; rw [hD'_core x, hD'_core y] at hEq
      dsimp only [ψ] at hEq; rwa [hχ_one x.1 hxnot, hχ_one y.1 hynot, one_smul, one_smul] at hEq
    exact hFull_selfC x y hne hEqF
  · intro x y hne hEq
    have hxnot : x.1 ∉ K_cut := fun h => hD'_noKcut x y h hne hEq
    have hynot : y.1 ∉ K_cut := fun h => hD'_noKcut y x h hne.symm hEq.symm
    have hEqF : D_full.core x = D_full.core y := by
      rw [hDF_core x, hDF_core y]; rw [hD'_core x, hD'_core y] at hEq
      dsimp only [ψ] at hEq; rwa [hχ_one x.1 hxnot, hχ_one y.1 hynot, one_smul, one_smul] at hEq
    have htrF := (manifoldTransverseSign4D_ne_zero_iff_transverse orient
      (by simpa only [discCoreMap4D_eq_core] using hEqF)).mp (hFull_selfTr x y hne hEqF)
    rw [manifoldTransverseSign4D_ne_zero_iff_transverse orient (by simpa only [discCoreMap4D_eq_core] using hEq)]
    have hevx := hD'_out_ev x.1 hxnot
    have hevy := hD'_out_ev y.1 hynot
    intro hMapEq
    have hMapF : discCoreMap4D D_full x.1 = discCoreMap4D D_full y.1 :=
      hevx.self_of_nhds.symm.trans (hMapEq.trans hevy.self_of_nhds)
    have htr0 := htrF hMapF
    dsimp only at htr0 ⊢
    have he_eq : chartAt Euc4 (discCoreMap4D D' x.1) = chartAt Euc4 (discCoreMap4D D_full x.1) := by
      rw [hevx.self_of_nhds]
    have hfd1 : fderiv ℝ (chartAt Euc4 (discCoreMap4D D' x.1) ∘ discCoreMap4D D') x.1 =
        fderiv ℝ (chartAt Euc4 (discCoreMap4D D_full x.1) ∘ discCoreMap4D D_full) x.1 := by
      rw [he_eq]; exact (hevx.fun_comp _).fderiv_eq
    have hfd2 : fderiv ℝ (chartAt Euc4 (discCoreMap4D D' x.1) ∘ discCoreMap4D D') y.1 =
        fderiv ℝ (chartAt Euc4 (discCoreMap4D D_full x.1) ∘ discCoreMap4D D_full) y.1 := by
      rw [he_eq]; exact (hevy.fun_comp _).fderiv_eq
    rw [hfd1, hfd2]; exact htr0
  · intro x
    rw [hD'_core x]
    exact hεall x (ψ x.1)
      (lt_of_lt_of_le (hψ_norm x.1) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  · intro x hx
    by_cases hxK : x.1 ∈ K_cut
    · rw [hD'_core x]
      exact hεkInt ⟨x, hxK⟩ (ψ x.1)
        (lt_of_lt_of_le (hψ_norm x.1) ((min_le_right _ _).trans (min_le_left _ _)))
    · have hEq : D'.core x = D_full.core x := by
        rw [hD'_core x, hDF_core x]; dsimp only [ψ]; rw [hχ_one x.1 hxK, one_smul]
      rw [hEq]; exact fun h => hFull_cl x hx (Or.inr h)
  · intro x hxK
    rw [hD'_core x]
    exact hεkInt ⟨x, hxK⟩ (ψ x.1)
      (lt_of_lt_of_le (hψ_norm x.1) ((min_le_right _ _).trans (min_le_left _ _)))

/-- **Cutoff Substep 2 — Mutual Transversality & Finite Point Avoidance Freezing `U_fix`**:
Uses `swarmW13_scaleDiscNormal_avoid_closed` (`D_s`) + `swarmW09B_disc_make_transverse_to_discs_and_avoid_collar`
+ cutoff `ψ := χ • (s • φ)`! Only needs `Set.range D.core` disjoint from `Set.range (bE j).map`! -/
theorem swarmW13_cutoff_make_transverse_to_discs_and_avoid
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    {mE : ℕ} {KE : Fin mE → Set M} {bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j)}
    (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (W₀ D : CInfFramedDisc b)
    {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hBR : BandRadialScaled W₀ D R)
    (hD_band_eq : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D.framing p = W₀.framing p)
    (hD_band_avoid : ∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
      D.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖})
    (hW0_band_reg : ∀ p q : StandardHandle,
      ((p.2 : Euc 2) = 0 ∨ R ≤ ‖(p.1 : Euc 2)‖) → ((q.2 : Euc 2) = 0 ∨ R ≤ ‖(q.1 : Euc 2)‖) →
      ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) → W₀.framing p = W₀.framing q → p = q)
    (hW0_self_band : ∀ x y : ClosedD2, x ≠ y → W₀.core x = W₀.core y →
      ‖(x : Euc 2)‖ < R ∧ ‖(y : Euc 2)‖ < R)
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R)
    (hD_self_tr : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (hD_E_central : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1)
    (hD_core_bdy_E : ∀ j : Fin mE, Disjoint (Set.range D.core) (Set.range (bE j).map))
    (hZ_central : ∀ x : ClosedD2, D.core x ∈ Z_avoid → ‖x.1‖ < R)
    {ClosedAvoidAll ClosedAvoidInt : Set M}
    (hClAll_cl : IsClosed ClosedAvoidAll) (hClAll_av : ∀ x : ClosedD2, D.core x ∉ ClosedAvoidAll)
    (hClInt_cl : IsClosed ClosedAvoidInt)
    (hClInt_av : ∀ x : ClosedD2, ‖x.1‖ < R → D.core x ∉ ClosedAvoidInt)
    {U_fix K_cut : Set (Euc 2)} {χ : Euc 2 → ℝ} {B_χ : ℝ}
    (hKcut_cpt : IsCompact K_cut)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_Icc : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1)
    (hχ_zero : ∀ u ∈ U_fix, χ u = 0) (hχ_one : ∀ u ∉ K_cut, χ u = 1)
    (hBχ_pos : 0 < B_χ) (hBχ_le : ∀ u, ‖fderiv ℝ χ u‖ ≤ B_χ)
    (hKcut_no_self : ∀ x y : ClosedD2, x.1 ∈ K_cut → x ≠ y → D.core x ≠ D.core y)
    (hKcut_av_E : ∀ (j : Fin mE) (x y : ClosedD2), x.1 ∈ K_cut → D.core x ≠ (E j).core y)
    (hKcut_av_Z : ∀ x : ClosedD2, x.1 ∈ K_cut → D.core x ∉ Z_avoid)
    (hKcut_av_int : ∀ x : ClosedD2, x.1 ∈ K_cut → D.core x ∉ ClosedAvoidInt)
    {ε_dist : ℝ} (hε_dist : 0 < ε_dist) :
    ∃ D' : CInfFramedDisc b,
      Set.range D'.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = D.framing p) ∧
      BandRadialScaled W₀ D' R ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
        D'.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖}) ∧
      (∀ u ∈ U_fix, discCoreMap4D D' u = discCoreMap4D D u) ∧
      (∀ x : ClosedD2, dist (D'.core x) (D.core x) < ε_dist) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x.1 y.1 ≠ 0) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) x.1 y.1 ≠ 0) ∧
      Disjoint (Set.range D'.core) Z_avoid ∧
      (∀ x : ClosedD2, D'.core x ∉ ClosedAvoidAll) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → D'.core x ∉ ClosedAvoidInt) ∧
      (∀ x y : ClosedD2, x.1 ∈ K_cut → x ≠ y → D'.core x ≠ D'.core y) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAtt_cpt : CompactSpace attachingRegion := swarmW13_compactSpace_attachingRegion
  -- 1. Build normal-rescaled disc `D_s` avoiding all `Set.range (bE j).map`!
  obtain ⟨s, hs_pos, hs_le1, b_s, D_s, hDs_ext, hDs_core, hDs_map, hDs_bij, hDs_bdyE⟩ :=
    swarmW13_scaleDiscNormal_avoid_closed D hD_bij (fun j => Set.range (bE j).map)
      (fun j => (isCompact_range (bE j).isEmbedding.continuous).isClosed) hD_core_bdy_E
  -- 2. Compute `C⁰`/`C¹` thresholds on `D`!
  have hF_cont : Continuous fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)) :=
    D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hD_open : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := fun x y hne hEq =>
    ⟨(hD_self_central x y hne hEq).1.trans_le hR_le, (hD_self_central x y hne hEq).2.trans_le hR_le⟩
  obtain ⟨_, ε_self, hεself_pos, hstab_self⟩ :=
    disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant D hD_bij hD_open hD_self_tr
  obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj D hD_bij
  obtain ⟨ε_dist_φ, hεdist_pos, hεdist⟩ := swarmW13_c0_dist_small D hε_dist
  obtain ⟨ε_band, hεband_pos, hεband⟩ :=
    swarmW13_exists_band_clear_eps W₀ D hBR hD_band_eq hD_band_avoid hW0_band_reg hW0_self_band
  obtain ⟨ε_all, hεall_pos, hεall⟩ := swarmW13_c0_avoid_closed hF_cont hClAll_cl fun x => by
    rw [swarmW13_disc_extMap_core D x]; exact hClAll_av x
  let K_cutD : Set ClosedD2 := {x : ClosedD2 | x.1 ∈ K_cut}
  have hKcutD_cpt : IsCompact K_cutD :=
    (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (hKcut_cpt.isClosed.preimage continuous_subtype_val) (Set.subset_univ _)
  have : CompactSpace K_cutD := isCompact_iff_compactSpace.mp hKcutD_cpt
  have hFk_cont : Continuous fun zv : K_cutD × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)) :=
    D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd))
  obtain ⟨ε_kInt, hεkInt_pos, hεkInt⟩ := swarmW13_c0_avoid_closed hFk_cont hClInt_cl fun x => by
    rw [swarmW13_disc_extMap_core D x.1]; exact hKcut_av_int x.1 x.2
  obtain ⟨ε_kZ, hεkZ_pos, hεkZ⟩ := swarmW13_c0_avoid_closed hFk_cont hZ_fin.isClosed fun x => by
    rw [swarmW13_disc_extMap_core D x.1]; exact hKcut_av_Z x.1 x.2
  choose ε_kE hεkE_pos hεkE using fun j : Fin mE =>
    swarmW13_c0_avoid_closed hFk_cont (isCompact_range (E j).core.continuous).isClosed fun x ⟨y, hy⟩ => by
      rw [swarmW13_disc_extMap_core D x.1] at hy; exact hKcut_av_E j x.1 y x.2 hy.symm
  obtain ⟨hεkE_all_pos, _, hεkE_all_le⟩ := swarmW13_finset_fold_min (1 : ℝ) ε_kE zero_lt_one hεkE_pos
  let K_cutSelf : Set (ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧ (p.1.1 ∈ K_cut ∨ p.2.1 ∈ K_cut)}
  have hKcutSelf_cpt : IsCompact K_cutSelf :=
    ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm)).inter
      ((hKcut_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).union
        (hKcut_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_snd)))).isCompact
  obtain ⟨ε_kSelf, hεkSelf_pos, hεkSelf⟩ := swarmW13_c0_compl_disj hF_cont hF_cont hKcutSelf_cpt
    fun p hp hEq => by
      rw [swarmW13_disc_extMap_core D p.1, swarmW13_disc_extMap_core D p.2] at hEq
      have hne : p.1 ≠ p.2 := fun h => by
        have hge := hp.1; rw [h, sub_self, norm_zero] at hge; linarith
      rcases hp.2 with h1 | h2
      · exact hKcut_no_self p.1 p.2 h1 hne hEq
      · exact hKcut_no_self p.2 p.1 h2 hne.symm hEq.symm
  let ε_lim : ℝ :=
    min (min (min ε_self ε_inj) (min ε_dist_φ ε_band))
      (min (min ε_all ε_kInt) (min (min ε_kZ (Finset.univ.fold min (1 : ℝ) ε_kE)) ε_kSelf))
  have hεlim_pos : 0 < ε_lim :=
    lt_min (lt_min (lt_min hεself_pos hε_inj_pos) (lt_min hεdist_pos hεband_pos))
      (lt_min (lt_min hεall_pos hεkInt_pos) (lt_min (lt_min hεkZ_pos hεkE_all_pos) hεkSelf_pos))
  let ε_bound : ℝ := min ε_lim (ε_lim / (B_χ + 2))
  have hεb_pos : 0 < ε_bound := lt_min hεlim_pos (div_pos hεlim_pos (by linarith))
  -- 3. Call 09B1 mutual transversality engine on `D_s`!
  obtain ⟨r₀, hr₀_pos, hr₀_lt, φ, hφ_cd, hφ_supp, hφ_bd, hφ_sm, hFull_selfC, hFull_EC, hFull_cl,
      hFull_Z, _, _, hFull_Etr⟩ :=
    swarmW09B_disc_make_transverse_to_discs_and_avoid_collar orient (mS := 0) (K_S := (∅ : Set M))
      Fin.elim0 E hZ_fin D_s hR_pos hR_le (fun j => j.elim0) hDs_bij
      (by simpa only [hDs_core] using hD_self_central)
      (by simpa only [hDs_core] using hD_E_central)
      hDs_bdyE (by simpa only [hDs_core] using hZ_central)
      (hClAll_cl.union hClInt_cl)
      (fun x hx hmem => by rw [hDs_core] at hmem; exact hmem.elim (hClAll_av x) (hClInt_av x hx))
      (by simpa only [hDs_core, hDs_map] using hD_self_tr)
      (fun j => j.elim0) hεb_pos
  -- 4. Form cutoff shear `ψ u := χ u • (s • φ u)` on original `D`!
  let ψ : Euc 2 → Euc 2 := fun u => χ u • (s • φ u)
  have hsφ_cd : ContDiff ℝ ∞ (fun u => s • φ u) := hφ_cd.const_smul s
  have hψ_cd : ContDiff ℝ ∞ ψ := hχ_cd.smul hsφ_cd
  have hψ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → ψ u = 0 := fun u hu => by
    dsimp only [ψ]; rw [hφ_supp u hu, smul_zero, smul_zero]
  have hsφ_norm : ∀ u : Euc 2, ‖s • φ u‖ < ε_bound := fun u => by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    nlinarith [(hφ_sm u).1, norm_nonneg (φ u)]
  have hsφ_fd : ∀ u : Euc 2, ‖fderiv ℝ (fun w => s • φ w) u‖ < ε_bound := fun u => by
    have h1 := ((hφ_cd.differentiable (by simp) u).hasFDerivAt.const_smul s).fderiv
    change ‖fderiv ℝ (s • φ) u‖ < ε_bound
    rw [h1, norm_smul, Real.norm_of_nonneg hs_pos.le]
    nlinarith [(hφ_sm u).2, norm_nonneg (fderiv ℝ φ u)]
  have hψ_norm : ∀ u : Euc 2, ‖ψ u‖ < ε_lim := fun u => by
    dsimp only [ψ]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_Icc u).1]
    have h1 : ‖s • φ u‖ < ε_lim := lt_of_lt_of_le (hsφ_norm u) (min_le_left _ _)
    nlinarith [(hχ_Icc u).2, norm_nonneg (s • φ u)]
  have hψ_fd : ∀ u : Euc 2, ‖fderiv ℝ ψ u‖ < ε_lim := fun u => by
    have h1 := swarmW13_fderiv_smul_norm_le hχ_cd hsφ_cd u
    have h2 : |χ u| ≤ 1 := by rw [abs_of_nonneg (hχ_Icc u).1]; exact (hχ_Icc u).2
    have h3 : ‖s • φ u‖ < ε_lim / (B_χ + 2) := lt_of_lt_of_le (hsφ_norm u) (min_le_right _ _)
    have h4 : ‖fderiv ℝ (fun w => s • φ w) u‖ < ε_lim / (B_χ + 2) := lt_of_lt_of_le (hsφ_fd u) (min_le_right _ _)
    have hB2 : 0 < B_χ + 2 := by linarith
    calc ‖fderiv ℝ ψ u‖ ≤ ‖fderiv ℝ χ u‖ * ‖s • φ u‖ + |χ u| * ‖fderiv ℝ (fun w => s • φ w) u‖ := h1
      _ ≤ B_χ * ‖s • φ u‖ + 1 * ‖fderiv ℝ (fun w => s • φ w) u‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hBχ_le u) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ < B_χ * (ε_lim / (B_χ + 2)) + 1 * (ε_lim / (B_χ + 2)) :=
          add_lt_add (mul_lt_mul_of_pos_left h3 hBχ_pos) (by linarith)
      _ = (B_χ + 1) * (ε_lim / (B_χ + 2)) := by ring
      _ < (B_χ + 2) * (ε_lim / (B_χ + 2)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hεlim_pos hB2)
      _ = ε_lim := mul_div_cancel₀ _ hB2.ne'
  have hψ_bd : ∀ u : Euc 2, ‖ψ u‖ ≤ 1 / 4 := fun u => by
    dsimp only [ψ]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_Icc u).1,
      norm_smul, Real.norm_of_nonneg hs_pos.le]
    have h1 : s * ‖φ u‖ ≤ 1 / 4 := by nlinarith [hφ_bd u, norm_nonneg (φ u)]
    nlinarith [(hχ_Icc u).2, mul_nonneg hs_pos.le (norm_nonneg (φ u))]
  let D_full := collarShearDisc D_s hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDs_bij
  let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij
  have hD'_core := collarShearDisc_core_eq D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij
  have hD'_map := collarShearDisc_discCoreMap4D_eq D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij
  have hDF_core : ∀ x : ClosedD2, D_full.core x = D.extMap (euc2ProdToEuc4 (x.1, s • φ x.1)) := fun x => by
    rw [collarShearDisc_core_eq, hDs_ext, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hDF_map : ∀ u : Euc 2, discCoreMap4D D_full u = D.extMap (euc2ProdToEuc4 (u, s • φ u)) := fun u => by
    rw [collarShearDisc_discCoreMap4D_eq]; dsimp only; rw [hDs_ext, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hD'_noKcut : ∀ x y : ClosedD2, x.1 ∈ K_cut → x ≠ y → D'.core x ≠ D'.core y := by
    intro x y hxK hne hEq
    rw [hD'_core x, hD'_core y] at hEq
    by_cases hlt : ‖(x : Euc 2) - y.1‖ < δ_inj
    · exact hinj ψ hψ_cd
        (fun u _ => lt_of_lt_of_le (hψ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
        (fun u _ => lt_of_lt_of_le (hψ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
        x y hlt hne hEq
    · push Not at hlt
      exact hεkSelf (x, y) ⟨hlt, Or.inl hxK⟩ (ψ x.1) (ψ y.1)
        (lt_of_lt_of_le (hψ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        (lt_of_lt_of_le (hψ_norm y.1) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hEq
  have hD'_noKcutE : ∀ (j : Fin mE) (x y : ClosedD2), x.1 ∈ K_cut → D'.core x ≠ (E j).core y := by
    intro j x y hxK hEq
    rw [hD'_core x] at hEq
    exact hεkE j ⟨x, hxK⟩ (ψ x.1)
      (lt_of_lt_of_le (hψ_norm x.1)
        (((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))).trans
          (hεkE_all_le j)))
      ⟨y, hEq.symm⟩
  have hD'_out_ev : ∀ u : Euc 2, u ∉ K_cut → discCoreMap4D D' =ᶠ[𝓝 u] discCoreMap4D D_full := by
    intro u hu
    filter_upwards [hKcut_cpt.isClosed.isOpen_compl.mem_nhds hu] with w hw
    rw [hD'_map, hDF_map]; dsimp only [ψ]; rw [hχ_one w hw, one_smul]
  obtain ⟨e_self, he_self⟩ := hstab_self hr₀_pos (hr₀_lt.trans_le hR_le) ψ hψ_cd hψ_supp hψ_bd fun u _ =>
    ⟨lt_of_lt_of_le (hψ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
     lt_of_lt_of_le (hψ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
  refine ⟨D', collarShearDisc_range_subset D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij,
    fun p hp => collarShearDisc_framing_eq_of_norm_ge D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij hp,
    swarmW13_bandRadialScaled_collarShear hBR hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij,
    fun x hx => by
      rw [hD'_core x]
      exact hεband x (ψ x.1) hx
        (lt_of_lt_of_le (hψ_norm x.1) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))),
    fun u hu => by
      rw [hD'_map]; dsimp only [ψ]; rw [hχ_zero u hu, zero_smul]; rfl,
    fun x => by
      rw [hD'_core x]
      exact hεdist x (ψ x.1)
        (lt_of_lt_of_le (hψ_norm x.1) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
    collarShearDisc_bijective_fderiv D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hD'_noKcut⟩
  · intro x y hne hEq
    have hxnot : x.1 ∉ K_cut := fun h => hD'_noKcut x y h hne hEq
    have hynot : y.1 ∉ K_cut := fun h => hD'_noKcut y x h hne.symm hEq.symm
    have hEqF : D_full.core x = D_full.core y := by
      rw [hDF_core x, hDF_core y]; rw [hD'_core x, hD'_core y] at hEq
      dsimp only [ψ] at hEq; rwa [hχ_one x.1 hxnot, hχ_one y.1 hynot, one_smul, one_smul] at hEq
    exact hFull_selfC x y hne hEqF
  · intro j x y hEq
    have hxnot : x.1 ∉ K_cut := fun h => hD'_noKcutE j x y h hEq
    have hEqF : D_full.core x = (E j).core y := by
      rw [hDF_core x]; rw [hD'_core x] at hEq
      dsimp only [ψ] at hEq; rwa [hχ_one x.1 hxnot, one_smul] at hEq
    exact hFull_EC j x y hEqF
  · intro x y hne hEq
    have hcore_ns := collarShearDisc_core_eq_normalShearDisc D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij
    have hmap_ns := collarShearDisc_discCoreMap4D_eq_normalShearDisc D hr₀_pos hr₀_lt hR_le ψ hψ_cd hψ_supp hψ_bd hD_bij
    have hEq_ns : (normalShearDisc D hr₀_pos (hr₀_lt.trans_le hR_le) ψ hψ_cd hψ_supp hψ_bd hD_bij).core x =
        (normalShearDisc D hr₀_pos (hr₀_lt.trans_le hR_le) ψ hψ_cd hψ_supp hψ_bd hD_bij).core y := by
      rw [← hcore_ns]; exact hEq
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (normalShearDisc D hr₀_pos (hr₀_lt.trans_le hR_le) ψ hψ_cd hψ_supp hψ_bd hD_bij).core p.1 =
          (normalShearDisc D hr₀_pos (hr₀_lt.trans_le hR_le) ψ hψ_cd hψ_supp hψ_bd hD_bij).core p.2} :=
      ⟨(x, y), hne, hEq_ns⟩
    have h := he_self (e_self.symm q)
    rw [Equiv.apply_symm_apply] at h
    rw [hmap_ns, h]
    exact hD_self_tr _ _ (e_self.symm q).2.1 (e_self.symm q).2.2
  · intro j x y hEq
    have hxnot : x.1 ∉ K_cut := fun h => hD'_noKcutE j x y h hEq
    have hEqF : D_full.core x = (E j).core y := by
      rw [hDF_core x]; rw [hD'_core x] at hEq
      dsimp only [ψ] at hEq; rwa [hχ_one x.1 hxnot, one_smul] at hEq
    have htrF := (manifoldTransverseSign4D_ne_zero_iff_transverse orient
      (by simpa only [discCoreMap4D_eq_core] using hEqF)).mp (hFull_Etr j x y hEqF)
    rw [manifoldTransverseSign4D_ne_zero_iff_transverse orient (by simpa only [discCoreMap4D_eq_core] using hEq)]
    have hevx := hD'_out_ev x.1 hxnot
    intro hMapEq
    have hMapF : discCoreMap4D D_full x.1 = discCoreMap4D (E j) y.1 :=
      hevx.self_of_nhds.symm.trans hMapEq
    have htr0 := htrF hMapF
    dsimp only at htr0 ⊢
    have he_eq : chartAt Euc4 (discCoreMap4D D' x.1) = chartAt Euc4 (discCoreMap4D D_full x.1) := by
      rw [hevx.self_of_nhds]
    have hfd1 : fderiv ℝ (chartAt Euc4 (discCoreMap4D D' x.1) ∘ discCoreMap4D D') x.1 =
        fderiv ℝ (chartAt Euc4 (discCoreMap4D D_full x.1) ∘ discCoreMap4D D_full) x.1 := by
      rw [he_eq]; exact (hevx.fun_comp _).fderiv_eq
    rw [hfd1, he_eq]; exact htr0
  · rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxZ
    by_cases hxK : x.1 ∈ K_cut
    · rw [hD'_core x] at hxZ
      exact hεkZ ⟨x, hxK⟩ (ψ x.1)
        (lt_of_lt_of_le (hψ_norm x.1)
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))) hxZ
    · have hEqF : D'.core x = D_full.core x := by
        rw [hD'_core x, hDF_core x]; dsimp only [ψ]; rw [hχ_one x.1 hxK, one_smul]
      rw [hEqF] at hxZ
      exact Set.disjoint_left.mp hFull_Z ⟨x, rfl⟩ hxZ
  · intro x
    rw [hD'_core x]
    exact hεall x (ψ x.1)
      (lt_of_lt_of_le (hψ_norm x.1) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  · intro x hx
    by_cases hxK : x.1 ∈ K_cut
    · rw [hD'_core x]
      exact hεkInt ⟨x, hxK⟩ (ψ x.1)
        (lt_of_lt_of_le (hψ_norm x.1) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    · have hEqF : D'.core x = D_full.core x := by
        rw [hD'_core x, hDF_core x]; dsimp only [ψ]; rw [hχ_one x.1 hxK, one_smul]
      rw [hEqF]; exact fun h => hFull_cl x hx (Or.inr h)

private lemma swarmW13_collar_stability_disc_empty
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : CInfFramedDisc b₁)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (E : CInfFramedDisc b₂)
    (hint : ∀ (x y : ClosedD2), D.core x = E.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htransv : ∀ (x y : ClosedD2), D.core x = E.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) x.1 y.1 ≠ 0) :
    {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
        ∃ e : {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D'.core p.1 = E.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D E) (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.1.2.1 := by
  let b₁e : FramedDiskBoundary M (∅ : Set M) :=
    { map := b₁.map, isEmbedding := b₁.isEmbedding, disjoint_obstacle := disjoint_empty _ }
  let b₂e : FramedDiskBoundary M (∅ : Set M) :=
    { map := b₂.map, isEmbedding := b₂.isEmbedding, disjoint_obstacle := disjoint_empty _ }
  let De : CInfFramedDisc b₁e :=
    { framing := D.framing, agrees_boundary := D.agrees_boundary, disjoint_K := disjoint_empty _,
      locally_injective := D.locally_injective, extMap := D.extMap,
      contMDiff_extMap := D.contMDiff_extMap, extMap_eq := D.extMap_eq }
  let Ee : CInfFramedDisc b₂e :=
    { framing := E.framing, agrees_boundary := E.agrees_boundary, disjoint_K := disjoint_empty _,
      locally_injective := E.locally_injective, extMap := E.extMap,
      contMDiff_extMap := E.contMDiff_extMap, extMap_eq := E.extMap_eq }
  obtain ⟨hfin, ε, hε_pos, hstab⟩ :=
    disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant De hD_bij Ee hint htransv
  refine ⟨hfin, ε, hε_pos, fun hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hφ_sm => ?_⟩
  obtain ⟨e, he⟩ := hstab hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hφ_sm
  have hcore_eq : (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij).core =
      (normalShearDisc De hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hD_bij).core := by
    ext u; rw [collarShearDisc_core_eq, normalShearDisc_core_eq]
  have hmap_eq : discCoreMap4D (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij) =
      discCoreMap4D (normalShearDisc De hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hD_bij) := by
    funext u; rw [collarShearDisc_discCoreMap4D_eq]
    simp [discCoreMap4D, normalShearDisc, cinfFramedDisc_of_global_immersion_4d,
      normalShearMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, De]
  dsimp only; rw [hcore_eq, hmap_eq]; exact ⟨e, he⟩

set_option maxHeartbeats 1600000 in
/-- **Cutoff Substep 3 — Triple-Point Elimination Freezing `U_fix`**:
Finite induction on bad self-double points of `D`, placing each tiny `radialBump2D p₀.1.1 r • cv`
disjoint from `K_cut` (since no self-double point lies in `K_cut`)! -/
theorem swarmW13_cutoff_eliminate_bad_self_dp
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    {mE : ℕ} {KE : Fin mE → Set M} {bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j)}
    (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (W₀ D : CInfFramedDisc b)
    {R : ℝ} (_hR_pos : 0 < R) (hR_le : R ≤ 1)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hBR : BandRadialScaled W₀ D R)
    (hD_band_eq : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D.framing p = W₀.framing p)
    (hD_band_avoid : ∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
      D.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖})
    (hW0_band_reg : ∀ p q : StandardHandle,
      ((p.2 : Euc 2) = 0 ∨ R ≤ ‖(p.1 : Euc 2)‖) → ((q.2 : Euc 2) = 0 ∨ R ≤ ‖(q.1 : Euc 2)‖) →
      ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) → W₀.framing p = W₀.framing q → p = q)
    (hW0_self_band : ∀ x y : ClosedD2, x ≠ y → W₀.core x = W₀.core y →
      ‖(x : Euc 2)‖ < R ∧ ‖(y : Euc 2)‖ < R)
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R)
    (hD_E_central : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1)
    (hD_core_bdy_E : ∀ j : Fin mE, Disjoint (Set.range D.core) (Set.range (bE j).map))
    (hD_self_tr : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (hD_E_tr : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) x.1 y.1 ≠ 0)
    (hD_Z : Disjoint (Set.range D.core) Z_avoid)
    {ClosedAvoidAll ClosedAvoidInt : Set M}
    (hClAll_cl : IsClosed ClosedAvoidAll) (hClAll_av : ∀ x : ClosedD2, D.core x ∉ ClosedAvoidAll)
    (hClInt_cl : IsClosed ClosedAvoidInt)
    (hClInt_av : ∀ x : ClosedD2, ‖x.1‖ < R → D.core x ∉ ClosedAvoidInt)
    {U_fix K_cut : Set (Euc 2)}
    (hKcut_cpt : IsCompact K_cut) (hUfix_sub : U_fix ⊆ K_cut)
    (hKcut_no_self : ∀ x y : ClosedD2, x.1 ∈ K_cut → x ≠ y → D.core x ≠ D.core y)
    {ε_dist : ℝ} (hε_dist : 0 < ε_dist) :
    ∃ D' : CInfFramedDisc b,
      Set.range D'.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = D.framing p) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
        D'.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖}) ∧
      (∀ u ∈ U_fix, discCoreMap4D D' u = discCoreMap4D D u) ∧
      (∀ x : ClosedD2, dist (D'.core x) (D.core x) < ε_dist) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x.1 y.1 ≠ 0) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) x.1 y.1 ≠ 0) ∧
      Disjoint (Set.range D'.core) Z_avoid ∧
      (∀ x : ClosedD2, D'.core x ∉ ClosedAvoidAll) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → D'.core x ∉ ClosedAvoidInt) ∧
      (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
      (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAtt_cpt : CompactSpace attachingRegion := swarmW13_compactSpace_attachingRegion
  let isBad (Dc : CInfFramedDisc b) (p : ClosedD2 × ClosedD2) : Prop :=
    (p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2) ∧
      ((∃ x₃ : ClosedD2, x₃ ≠ p.1 ∧ x₃ ≠ p.2 ∧ Dc.core p.1 = Dc.core x₃) ∨
       (∃ (j : Fin mE) (y : ClosedD2), Dc.core p.1 = (E j).core y))
  have hmain : ∀ (k : ℕ) (Dc : CInfFramedDisc b) (ε_d : ℝ), 0 < ε_d →
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Dc.extMap (handleToEuc4 p)) ∘ Dc.extMap) (handleToEuc4 p))) →
      BandRadialScaled W₀ Dc R →
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → Dc.framing p = W₀.framing p) →
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
        Dc.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖}) →
      (∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) →
      (∀ (j : Fin mE) (x y : ClosedD2), Dc.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) →
      (∀ j : Fin mE, Disjoint (Set.range Dc.core) (Set.range (bE j).map)) →
      (∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) x.1 y.1 ≠ 0) →
      (∀ (j : Fin mE) (x y : ClosedD2), Dc.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (E j)) x.1 y.1 ≠ 0) →
      Disjoint (Set.range Dc.core) Z_avoid →
      (∀ x : ClosedD2, Dc.core x ∉ ClosedAvoidAll) →
      (∀ x : ClosedD2, ‖x.1‖ < R → Dc.core x ∉ ClosedAvoidInt) →
      (∀ x y : ClosedD2, x.1 ∈ K_cut → x ≠ y → Dc.core x ≠ Dc.core y) →
      ∀ (hbad_fin : {p | isBad Dc p}.Finite), hbad_fin.toFinset.card ≤ k →
      ∃ D' : CInfFramedDisc b,
        Set.range D'.framing ⊆ Set.range Dc.framing ∧
        (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = Dc.framing p) ∧
        (∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
          D'.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖}) ∧
        (∀ u ∈ K_cut, discCoreMap4D D' u = discCoreMap4D Dc u) ∧
        (∀ x : ClosedD2, dist (D'.core x) (Dc.core x) < ε_d) ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
        (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
        (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) ∧
        (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
          manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x.1 y.1 ≠ 0) ∧
        (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
          manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) x.1 y.1 ≠ 0) ∧
        Disjoint (Set.range D'.core) Z_avoid ∧
        (∀ x : ClosedD2, D'.core x ∉ ClosedAvoidAll) ∧
        (∀ x : ClosedD2, ‖x.1‖ < R → D'.core x ∉ ClosedAvoidInt) ∧
        (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
        (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) := by
    intro k
    induction k with
    | zero =>
      intro Dc ε_d hε_d hDc_bij _ _ hDc_bAv hDc_selfC hDc_EC _ hDc_self hDc_E hDc_Z hDc_all hDc_int _ hbad_fin hcard0
      have hbad_empty : ∀ p, ¬ isBad Dc p := fun p hp => by
        have hpos : 0 < hbad_fin.toFinset.card := Finset.card_pos.mpr ⟨p, hbad_fin.mem_toFinset.mpr hp⟩
        omega
      refine ⟨Dc, Set.Subset.rfl, fun _ _ => rfl, hDc_bAv, fun _ _ => rfl,
        fun _ => by simpa [dist_self] using hε_d, hDc_bij, hDc_selfC, hDc_EC, hDc_self, hDc_E,
        hDc_Z, hDc_all, hDc_int,
        fun x₁ x₂ x₃ h12 h13 h23 hEq12 hEq13 =>
          hbad_empty (x₁, x₂) ⟨⟨h12, hEq12⟩, Or.inl ⟨x₃, h13.symm, h23.symm, hEq13⟩⟩,
        fun j x₁ x₂ y h12 hEq12 hEqE =>
          hbad_empty (x₁, x₂) ⟨⟨h12, hEq12⟩, Or.inr ⟨j, y, hEqE⟩⟩⟩
    | succ k ih =>
      intro Dc ε_d hε_d hDc_bij hDc_BR hDc_bEq hDc_bAv hDc_selfC hDc_EC hDc_bdyE hDc_self hDc_E
        hDc_Z hDc_all hDc_int hDc_kSelf hbad_fin hcard_le
      by_cases hemp : hbad_fin.toFinset = ∅
      · exact ih Dc ε_d hε_d hDc_bij hDc_BR hDc_bEq hDc_bAv hDc_selfC hDc_EC hDc_bdyE hDc_self hDc_E
          hDc_Z hDc_all hDc_int hDc_kSelf hbad_fin (by simp [hemp])
      obtain ⟨p₀, hp₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hp₀_bad : isBad Dc p₀ := hbad_fin.mem_toFinset.mp hp₀_mem
      have ⟨hp01_ltR, _⟩ := hDc_selfC p₀.1 p₀.2 hp₀_bad.1.1 hp₀_bad.1.2
      have hp01_notK : p₀.1.1 ∉ K_cut := fun hK => hDc_kSelf p₀.1 p₀.2 hK hp₀_bad.1.1 hp₀_bad.1.2
      obtain ⟨r_K, hrK_pos, hrK_sub⟩ := Metric.isOpen_iff.mp hKcut_cpt.isClosed.isOpen_compl p₀.1.1 hp01_notK
      have hDc_open : ∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := fun x y hne hEq =>
        ⟨(hDc_selfC x y hne hEq).1.trans_le hR_le, (hDc_selfC x y hne hEq).2.trans_le hR_le⟩
      obtain ⟨hDP_fin, ε_self, hεself_pos, hstab_self⟩ :=
        disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant Dc hDc_bij hDc_open hDc_self
      choose hE_fin ε_E hεE_pos hstab_E using fun j : Fin mE =>
        swarmW13_collar_stability_disc_empty orient Dc hDc_bij (E j)
          (fun x y hEq => ⟨(hDc_EC j x y hEq).1.trans_le hR_le, (hDc_EC j x y hEq).2⟩) (hDc_E j)
      obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj Dc hDc_bij
      have hF_cont : Continuous fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)) :=
        Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      obtain ⟨ε_Z, hεZ_pos, hεZ⟩ := swarmW13_c0_avoid_closed hF_cont hZ_fin.isClosed fun x hxZ => by
        rw [swarmW13_disc_extMap_core Dc x] at hxZ; exact Set.disjoint_left.mp hDc_Z ⟨x, rfl⟩ hxZ
      obtain ⟨ε_all, hεall_pos, hεall⟩ := swarmW13_c0_avoid_closed hF_cont hClAll_cl fun x => by
        rw [swarmW13_disc_extMap_core Dc x]; exact hDc_all x
      obtain ⟨ε_band, hεband_pos, hεband⟩ :=
        swarmW13_exists_band_clear_eps W₀ Dc hDc_BR hDc_bEq hDc_bAv hW0_band_reg hW0_self_band
      obtain ⟨ε_dist_φ, hεdist_pos, hεdist⟩ := swarmW13_c0_dist_small Dc (half_pos hε_d)
      choose ε_bdyE hεbdyE_pos hεbdyE using fun j : Fin mE =>
        swarmW13_c0_avoid_closed hF_cont (isCompact_range (bE j).isEmbedding.continuous).isClosed fun x hx => by
          rw [swarmW13_disc_extMap_core Dc x] at hx; exact Set.disjoint_left.mp (hDc_bdyE j) ⟨x, rfl⟩ hx
      -- Radius `r > 0` isolating `p₀.1` from `P_self \ {p₀.1}`, `{‖u‖ ≥ R}`, AND `K_cut`!
      let DP : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2}
      let P_self : Set ClosedD2 := Prod.fst '' DP
      have hP_other_fin : (P_self \ {p₀.1}).Finite := (hDP_fin.image Prod.fst).sdiff
      have : Fintype (P_self \ {p₀.1} : Set ClosedD2) := hP_other_fin.fintype
      let r_base : ℝ := min (min (δ_inj / 2) ((R - ‖(p₀.1 : Euc 2)‖) / 2)) r_K
      have hrbase_pos : 0 < r_base := lt_min (lt_min (half_pos hδ_inj_pos) (by linarith)) hrK_pos
      let r : ℝ := Finset.univ.fold min r_base (fun x : (P_self \ {p₀.1} : Set ClosedD2) => dist p₀.1 x.1 / 2)
      obtain ⟨hr_pos, hr_le_base, hr_le_other⟩ :=
        swarmW13_finset_fold_min r_base (fun x : (P_self \ {p₀.1} : Set ClosedD2) => dist p₀.1 x.1 / 2)
          hrbase_pos (fun x => half_pos (dist_pos.mpr (Ne.symm x.2.2)))
      have hr_le_R : r ≤ (R - ‖(p₀.1 : Euc 2)‖) / 2 := hr_le_base.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hr_le_K : r ≤ r_K := hr_le_base.trans (min_le_right _ _)
      let r₀_supp : ℝ := ‖(p₀.1 : Euc 2)‖ + 3 / 4 * r
      have hr₀_pos : 0 < r₀_supp := by dsimp only [r₀_supp]; linarith [norm_nonneg (p₀.1 : Euc 2)]
      have hr₀_lt : r₀_supp < R := by dsimp only [r₀_supp]; linarith
      let CB : Set ClosedD2 := {x : ClosedD2 | ‖x.1‖ ≤ r₀_supp}
      have hCB_cpt : IsCompact CB := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
      have : CompactSpace CB := isCompact_iff_compactSpace.mp hCB_cpt
      obtain ⟨ε_int, hεint_pos, hεint⟩ := swarmW13_c0_avoid_closed
        (F := fun zv : CB × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
        hClInt_cl fun x => by
          rw [swarmW13_disc_extMap_core Dc x.1]; exact hDc_int x.1 (lt_of_le_of_lt x.2 hr₀_lt)
      -- Keep self-double points inside tiny `r_box2` balls around `DP` (avoiding `K_cut` and `{‖x‖ ≥ R}`)!
      have : Fintype DP := hDP_fin.fintype
      let r_box : ℝ := min (r / 4) ((R - ‖(p₀.1 : Euc 2)‖) / 4)
      have hrbox_pos : 0 < r_box := lt_min (by linarith) (by linarith)
      have hDP_Kdist : ∀ p : DP, ∃ d : ℝ, 0 < d ∧
          Metric.ball p.1.1.1 d ⊆ K_cutᶜ ∧ Metric.ball p.1.2.1 d ⊆ K_cutᶜ := fun p => by
        have h1 : p.1.1.1 ∉ K_cut := fun hK => hDc_kSelf p.1.1 p.1.2 hK p.2.1 p.2.2
        have h2 : p.1.2.1 ∉ K_cut := fun hK => hDc_kSelf p.1.2 p.1.1 hK p.2.1.symm p.2.2.symm
        obtain ⟨d1, hd1, hb1⟩ := Metric.isOpen_iff.mp hKcut_cpt.isClosed.isOpen_compl _ h1
        obtain ⟨d2, hd2, hb2⟩ := Metric.isOpen_iff.mp hKcut_cpt.isClosed.isOpen_compl _ h2
        exact ⟨min d1 d2, lt_min hd1 hd2, (Metric.ball_subset_ball (min_le_left _ _)).trans hb1,
          (Metric.ball_subset_ball (min_le_right _ _)).trans hb2⟩
      choose dK hdK_pos hdK1 hdK2 using hDP_Kdist
      let r_box2 : ℝ := Finset.univ.fold min r_box
        (fun p : DP => min (min (R - ‖(p.1.1 : Euc 2)‖) (R - ‖(p.1.2 : Euc 2)‖)) (dK p))
      obtain ⟨hrbox2_pos, hrbox2_le_box, hrbox2_le_p⟩ :=
        swarmW13_finset_fold_min r_box
          (fun p : DP => min (min (R - ‖(p.1.1 : Euc 2)‖) (R - ‖(p.1.2 : Euc 2)‖)) (dK p))
          hrbox_pos (fun p => lt_min (lt_min (sub_pos.mpr (hDc_selfC p.1.1 p.1.2 p.2.1 p.2.2).1)
            (sub_pos.mpr (hDc_selfC p.1.1 p.1.2 p.2.1 p.2.2).2)) (hdK_pos p))
      let K_out2 : Set (ClosedD2 × ClosedD2) :=
        {z : ClosedD2 × ClosedD2 | δ_inj ≤ ‖z.1.1 - z.2.1‖} \ (⋃ p ∈ DP, Metric.ball p r_box2)
      have hKout2_cpt : IsCompact K_out2 :=
        (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm)).isCompact.diff
          (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
      obtain ⟨ε_box2, hεbox2_pos, hεbox2⟩ := swarmW13_c0_compl_disj hF_cont hF_cont hKout2_cpt
        fun z hz hEq => by
          rw [swarmW13_disc_extMap_core Dc z.1, swarmW13_disc_extMap_core Dc z.2] at hEq
          have hne : z.1 ≠ z.2 := fun h => by
            have hge : δ_inj ≤ ‖z.1.1 - z.2.1‖ := hz.1; rw [h, sub_self, norm_zero] at hge; linarith
          exact hz.2 (Set.mem_iUnion₂.mpr ⟨z, ⟨hne, hEq⟩, Metric.mem_ball_self hrbox2_pos⟩)
      -- Avoid `W_dp` on transition annulus `A_tr`:
      let W_dp : Set M := (fun p : ClosedD2 × ClosedD2 => Dc.core p.1) '' DP
      let W_E : Set M := ⋃ j : Fin mE, (fun p : ClosedD2 × ClosedD2 => Dc.core p.1) ''
        {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (E j).core p.2}
      let W_all : Set M := W_dp ∪ W_E
      have hW_dp_fin : W_dp.Finite := hDP_fin.image _
      have hW_all_fin : W_all.Finite := hW_dp_fin.union (Set.finite_iUnion fun j => (hE_fin j).image _)
      let A_tr : Set ClosedD2 := {x : ClosedD2 | r / 2 ≤ ‖x.1 - p₀.1.1‖ ∧ ‖x.1 - p₀.1.1‖ ≤ 3 / 4 * r}
      have hAtr_cpt : IsCompact A_tr :=
        ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
          (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact
      have : CompactSpace A_tr := isCompact_iff_compactSpace.mp hAtr_cpt
      obtain ⟨ε_tr, hεtr_pos, hεtr⟩ := swarmW13_c0_avoid_closed
        (F := fun zv : A_tr × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
        (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
          (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
        hW_dp_fin.isClosed fun x hmem => by
          rw [swarmW13_disc_extMap_core Dc x.1] at hmem
          obtain ⟨q, hqDP, hqEq⟩ := hmem
          have hx_P : x.1 ∈ P_self := by
            by_cases hxq : x.1 = q.1
            · exact hxq ▸ ⟨q, hqDP, rfl⟩
            · exact ⟨(x.1, q.1), ⟨hxq, hqEq.symm⟩, rfl⟩
          by_cases h0 : x.1 = p₀.1
          · have hx1 : r / 2 ≤ ‖x.1.1 - p₀.1.1‖ := x.2.1; rw [h0, sub_self, norm_zero] at hx1; linarith
          · have hle := hr_le_other ⟨x.1, hx_P, h0⟩
            have hdist : dist p₀.1 x.1 = ‖x.1.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
            linarith [x.2.2]
      -- Combine thresholds and pick normal shift `cv`!
      obtain ⟨hεE_all_pos, _, hεE_all_le⟩ := swarmW13_finset_fold_min (1 : ℝ) ε_E zero_lt_one hεE_pos
      obtain ⟨hεbE_all_pos, _, hεbE_all_le⟩ := swarmW13_finset_fold_min (1 : ℝ) ε_bdyE zero_lt_one hεbdyE_pos
      let ε_all_t : ℝ :=
        min (min (min ε_self ε_inj) (min (Finset.univ.fold min (1 : ℝ) ε_E) (Finset.univ.fold min (1 : ℝ) ε_bdyE)))
          (min (min (min ε_Z ε_box2) (min ε_tr (1 / 4))) (min (min ε_all ε_int) (min ε_band ε_dist_φ)))
      have hεallt_pos : 0 < ε_all_t :=
        lt_min (lt_min (lt_min hεself_pos hε_inj_pos) (lt_min hεE_all_pos hεbE_all_pos))
          (lt_min (lt_min (lt_min hεZ_pos hεbox2_pos) (lt_min hεtr_pos (by norm_num)))
            (lt_min (lt_min hεall_pos hεint_pos) (lt_min hεband_pos hεdist_pos)))
      obtain ⟨B_bump, hB_pos, hB_le⟩ := radialBump2D_fderiv_bounded p₀.1.1 hr_pos
      let η : ℝ := min ε_all_t (ε_all_t / (B_bump + 1))
      have hη_pos : 0 < η := lt_min hεallt_pos (div_pos hεallt_pos (by linarith))
      have hK0_D2 : ∀ u ∈ Metric.closedBall p₀.1.1 (r / 2), u ∈ ClosedD2 := fun u hu => by
        rw [ClosedD2, mem_closedBall_zero_iff]
        have h1 : ‖u - p₀.1.1‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        have htr := norm_add_le (u - p₀.1.1) p₀.1.1; rw [sub_add_cancel] at htr
        linarith [hr_le_R, hR_le]
      obtain ⟨cv, hcv_lt, _, hcv_avoid⟩ := exists_small_normal_shift_transverse_and_avoiding
        Dc.contMDiff_extMap (isCompact_closedBall p₀.1.1 (r / 2))
        (fun u hu => hDc_bij (⟨u, hK0_D2 u hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
        (m := 0) (V := Fin.elim0) (surf := Fin.elim0) (fun j => j.elim0) (fun j => j.elim0)
        hW_all_fin hη_pos
      let φ : Euc 2 → Euc 2 := fun u => radialBump2D p₀.1.1 r u • cv
      have hφ_cd : ContDiff ℝ ∞ φ := (radialBump2D_contDiff p₀.1.1 r).smul contDiff_const
      have hφ_supp : ∀ u : Euc 2, r₀_supp < ‖u‖ → φ u = 0 := fun u hu => by
        have hge : 3 / 4 * r ≤ ‖u - p₀.1.1‖ := by
          have htr := norm_add_le (u - p₀.1.1) p₀.1.1; rw [sub_add_cancel] at htr
          dsimp only [r₀_supp] at hu; linarith
        dsimp only [φ]; rw [radialBump2D_zero_of_ge hr_pos hge, zero_smul]
      have hφ_norm : ∀ u : Euc 2, ‖φ u‖ < ε_all_t := fun u => by
        have hIcc := radialBump2D_mem_Icc p₀.1.1 r u
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
        have hc1 : ‖cv‖ < ε_all_t := lt_of_lt_of_le hcv_lt (min_le_left _ _)
        nlinarith [norm_nonneg cv]
      have hφ_fd : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ < ε_all_t := fun u => by
        have h1 := swarmW13_fderiv_smul_const_norm_le (radialBump2D_contDiff p₀.1.1 r) cv u
        have hc2 : ‖cv‖ < ε_all_t / (B_bump + 1) := lt_of_lt_of_le hcv_lt (min_le_right _ _)
        have hB1 : 0 < B_bump + 1 := by linarith
        calc ‖fderiv ℝ φ u‖ ≤ ‖fderiv ℝ (radialBump2D p₀.1.1 r) u‖ * ‖cv‖ := h1
          _ ≤ B_bump * ‖cv‖ := mul_le_mul_of_nonneg_right (hB_le u) (norm_nonneg cv)
          _ ≤ (B_bump + 1) * ‖cv‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg cv)
          _ < (B_bump + 1) * (ε_all_t / (B_bump + 1)) := mul_lt_mul_of_pos_left hc2 hB1
          _ = ε_all_t := mul_div_cancel₀ _ hB1.ne'
      have hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u =>
        (hφ_norm u).le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      let D₁ := collarShearDisc Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_core := collarShearDisc_core_eq Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_map := collarShearDisc_discCoreMap4D_eq Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_sub := collarShearDisc_range_subset Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_bij := collarShearDisc_bijective_fderiv Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D₁.framing p = Dc.framing p :=
        fun p hp => collarShearDisc_framing_eq_of_norm_ge Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij hp
      have hD₁_Kcut_eq : ∀ u ∈ K_cut, discCoreMap4D D₁ u = discCoreMap4D Dc u := fun u hu => by
        have hge : 3 / 4 * r ≤ ‖u - p₀.1.1‖ := by
          by_contra hlt; push Not at hlt
          have hmem : u ∈ Metric.ball p₀.1.1 r_K := by
            rw [Metric.mem_ball, dist_eq_norm]; linarith
          exact hrK_sub hmem hu
        rw [hD₁_map]; dsimp only [φ]; rw [radialBump2D_zero_of_ge hr_pos hge, zero_smul]; rfl
      have hD₁_dist : ∀ x : ClosedD2, dist (D₁.core x) (Dc.core x) < ε_d / 2 := fun x => by
        rw [hD₁_core x]
        exact hεdist x (φ x.1)
          (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      have hD₁_in_box : ∀ z : ClosedD2 × ClosedD2, z.1 ≠ z.2 → D₁.core z.1 = D₁.core z.2 →
          ∃ p ∈ DP, z ∈ Metric.ball p r_box2 := fun z hne hEq => by
        have hsep : δ_inj ≤ ‖z.1.1 - z.2.1‖ := by
          by_contra hlt; push Not at hlt
          rw [hD₁_core z.1, hD₁_core z.2] at hEq
          exact hinj φ hφ_cd
            (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            z.1 z.2 hlt hne hEq
        by_contra hnot
        have hzK : z ∈ K_out2 := ⟨hsep, fun hm => by
          obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp hm; exact hnot ⟨p, hp, hzp⟩⟩
        rw [hD₁_core z.1, hD₁_core z.2] at hEq
        exact hεbox2 z hzK (φ z.1.1) (φ z.2.1)
          (lt_of_lt_of_le (hφ_norm z.1.1) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
          (lt_of_lt_of_le (hφ_norm z.2.1) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
          hEq
      have hD₁_selfC : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R := fun x y hne hEq => by
        obtain ⟨p, hp, hzp⟩ := hD₁_in_box (x, y) hne hEq
        have hdist := Metric.mem_ball.mp hzp
        have hd1 : dist x.1 p.1.1 < r_box2 := lt_of_le_of_lt (le_max_left _ _) hdist
        have hd2 : dist y.1 p.2.1 < r_box2 := lt_of_le_of_lt (le_max_right _ _) hdist
        have hle := (hrbox2_le_p ⟨p, hp⟩).trans (min_le_left _ _)
        have htr1 : ‖x.1‖ ≤ ‖p.1.1‖ + dist x.1 p.1.1 := by
          rw [dist_eq_norm]; have := norm_add_le (x.1 - p.1.1) p.1.1; rw [sub_add_cancel] at this; linarith
        have htr2 : ‖y.1‖ ≤ ‖p.2.1‖ + dist y.1 p.2.1 := by
          rw [dist_eq_norm]; have := norm_add_le (y.1 - p.2.1) p.2.1; rw [sub_add_cancel] at this; linarith
        exact ⟨by linarith [hle.trans (min_le_left _ _)], by linarith [hle.trans (min_le_right _ _)]⟩
      have hD₁_kSelf : ∀ x y : ClosedD2, x.1 ∈ K_cut → x ≠ y → D₁.core x ≠ D₁.core y := fun x y hxK hne hEq => by
        obtain ⟨p, hp, hzp⟩ := hD₁_in_box (x, y) hne hEq
        have hd1 : dist x.1 p.1.1 < r_box2 := lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.mp hzp)
        have hle : r_box2 ≤ dK ⟨p, hp⟩ := (hrbox2_le_p ⟨p, hp⟩).trans (min_le_right _ _)
        exact hdK1 ⟨p, hp⟩ (Metric.mem_ball.mpr (lt_of_lt_of_le hd1 hle)) hxK
      have hD₁_bdyE : ∀ j : Fin mE, Disjoint (Set.range D₁.core) (Set.range (bE j).map) := fun j => by
        rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hx
        rw [hD₁_core x] at hx
        exact hεbdyE j x (φ x.1)
          (lt_of_lt_of_le (hφ_norm x.1)
            (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hεbE_all_le j))) hx
      have hD₁_EC : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1 := fun j x y hEq => by
        constructor
        · by_contra hge; push Not at hge
          have hDc_x : D₁.core x = Dc.core x := hD₁_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
          exact not_lt.mpr hge (hDc_EC j x y (hDc_x.symm.trans hEq)).1
        · by_contra hge
          have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
          let q_att : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
          exact Set.disjoint_left.mp (hD₁_bdyE j) ⟨x, rfl⟩ ⟨q_att, (hEq.trans ((E j).agrees_boundary q_att)).symm⟩
      have hD₁_self : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) x.1 y.1 ≠ 0 := by
        obtain ⟨e1_self, he1_self⟩ := hstab_self hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd fun u _ =>
          ⟨lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
           lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
        intro x y hne hEq
        have hcore_ns := collarShearDisc_core_eq_normalShearDisc Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
        have hmap_ns := collarShearDisc_discCoreMap4D_eq_normalShearDisc Dc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij
        let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (normalShearDisc Dc hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hDc_bij).core p.1 =
              (normalShearDisc Dc hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hDc_bij).core p.2} :=
          ⟨(x, y), hne, by rw [← hcore_ns]; exact hEq⟩
        have h := he1_self (e1_self.symm q); rw [Equiv.apply_symm_apply] at h
        rw [hmap_ns, h]; exact hDc_self _ _ (e1_self.symm q).2.1 (e1_self.symm q).2.2
      have hD₁_E : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E j).core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D (E j)) x.1 y.1 ≠ 0 := by
        choose e1_E he1_E using fun j : Fin mE => hstab_E j hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
          ⟨lt_of_lt_of_le (hφ_norm u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hεE_all_le j)),
           lt_of_lt_of_le (hφ_fd u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hεE_all_le j))⟩
        intro j x y hEq
        let q : {p : ClosedD2 × ClosedD2 | D₁.core p.1 = (E j).core p.2} := ⟨(x, y), hEq⟩
        have h := he1_E j ((e1_E j).symm q); rw [Equiv.apply_symm_apply] at h
        rw [h]; exact hDc_E j _ _ ((e1_E j).symm q).2
      -- Key drop: `isBad D₁ ⊆ isBad Dc \ {p₀}`!
      have hD₁_out_eq : ∀ u : ClosedD2, 3 / 4 * r ≤ ‖u.1 - p₀.1.1‖ → D₁.core u = Dc.core u := fun u hu => by
        rw [hD₁_core u]; dsimp only [φ]; rw [radialBump2D_zero_of_ge hr_pos hu, zero_smul]
        exact swarmW13_disc_extMap_core Dc u
      have hD₁_moved_avoid_Wall : ∀ u : ClosedD2, ‖u.1 - p₀.1.1‖ ≤ r / 2 → D₁.core u ∉ W_all := fun u hu => by
        rw [hD₁_core u]; dsimp only [φ]; rw [radialBump2D_one_of_le hr_pos hu, one_smul]
        exact hcv_avoid u.1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
      have hD₁_tr_avoid_Wdp : ∀ u : ClosedD2, r / 2 ≤ ‖u.1 - p₀.1.1‖ → ‖u.1 - p₀.1.1‖ ≤ 3 / 4 * r →
          D₁.core u ∉ W_dp := fun u h1 h2 => by
        rw [hD₁_core u]
        exact hεtr ⟨u, h1, h2⟩ (φ u.1)
          (lt_of_lt_of_le (hφ_norm u.1) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have hbad1_sub : {z | isBad D₁ z} ⊆ {p | isBad Dc p} \ {p₀} := by
        intro z hz
        obtain ⟨p, hpDP, hzp⟩ := hD₁_in_box z hz.1.1 hz.1.2
        have hdist_p := Metric.mem_ball.mp hzp
        have hd1 : ‖z.1.1 - p.1.1‖ < r / 4 := by
          have : dist z.1 p.1 < r_box2 := lt_of_le_of_lt (le_max_left _ _) hdist_p
          rw [Subtype.dist_eq, dist_eq_norm] at this
          linarith [hrbox2_le_box, min_le_left (r / 4) ((R - ‖(p₀.1 : Euc 2)‖) / 4)]
        have hd2 : ‖z.2.1 - p.2.1‖ < r / 4 := by
          have : dist z.2 p.2 < r_box2 := lt_of_le_of_lt (le_max_right _ _) hdist_p
          rw [Subtype.dist_eq, dist_eq_norm] at this
          linarith [hrbox2_le_box, min_le_left (r / 4) ((R - ‖(p₀.1 : Euc 2)‖) / 4)]
        have hnot_near : ∀ (a b : ClosedD2), a ≠ b → D₁.core a = D₁.core b →
            ‖a.1 - p₀.1.1‖ < r / 4 →
            ¬ ((∃ x₃ : ClosedD2, x₃ ≠ a ∧ x₃ ≠ b ∧ D₁.core a = D₁.core x₃) ∨
               (∃ (j : Fin mE) (y : ClosedD2), D₁.core a = (E j).core y)) := by
          intro a b hab hEqab ha_lt hbad
          have hbd_far : 3 / 4 * r ≤ ‖b.1 - p₀.1.1‖ := by
            by_contra hlt; push Not at hlt
            have hlt_inj : ‖a.1 - b.1‖ < δ_inj := by
              have htr : ‖a.1 - b.1‖ ≤ ‖a.1 - p₀.1.1‖ + ‖b.1 - p₀.1.1‖ := by
                have := norm_add_le (a.1 - p₀.1.1) (p₀.1.1 - b.1)
                rw [sub_add_sub_cancel, norm_sub_rev p₀.1.1 b.1] at this; exact this
              have hr_inj : r ≤ δ_inj / 2 := hr_le_base.trans ((min_le_left _ _).trans (min_le_left _ _))
              linarith
            rw [hD₁_core a, hD₁_core b] at hEqab
            exact hinj φ hφ_cd
              (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
              (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
              a b hlt_inj hab hEqab
          have hb_eq : D₁.core b = Dc.core b := hD₁_out_eq b hbd_far
          rcases hbad with ⟨x₃, hx3a, hx3b, hEq3⟩ | ⟨j, y, hEqE⟩
          · have hx3_far : 3 / 4 * r ≤ ‖x₃.1 - p₀.1.1‖ := by
              by_contra hlt; push Not at hlt
              have hlt_inj : ‖a.1 - x₃.1‖ < δ_inj := by
                have htr : ‖a.1 - x₃.1‖ ≤ ‖a.1 - p₀.1.1‖ + ‖x₃.1 - p₀.1.1‖ := by
                  have := norm_add_le (a.1 - p₀.1.1) (p₀.1.1 - x₃.1)
                  rw [sub_add_sub_cancel, norm_sub_rev p₀.1.1 x₃.1] at this; exact this
                have hr_inj : r ≤ δ_inj / 2 := hr_le_base.trans ((min_le_left _ _).trans (min_le_left _ _))
                linarith
              rw [hD₁_core a, hD₁_core x₃] at hEq3
              exact hinj φ hφ_cd
                (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                a x₃ hlt_inj hx3a.symm hEq3
            have hx3_eq : D₁.core x₃ = Dc.core x₃ := hD₁_out_eq x₃ hx3_far
            have hbc : Dc.core b = Dc.core x₃ := hb_eq.symm.trans (hEqab.symm.trans (hEq3.trans hx3_eq))
            exact hD₁_moved_avoid_Wall a (by linarith)
              (Or.inl ⟨(b, x₃), ⟨hx3b.symm, hbc⟩, (hEqab.trans hb_eq).symm⟩)
          · exact hD₁_moved_avoid_Wall a (by linarith)
              (Or.inr (Set.mem_iUnion.mpr ⟨j, (b, y), hb_eq.symm.trans (hEqab.symm.trans hEqE),
                (hEqab.trans hb_eq).symm⟩))
        have hp1_ne : p.1 ≠ p₀.1 := fun h => hnot_near z.1 z.2 hz.1.1 hz.1.2 (h ▸ hd1) hz.2
        have hp2_ne : p.2 ≠ p₀.1 := fun h => by
          have hz2' : (∃ x₃ : ClosedD2, x₃ ≠ z.2 ∧ x₃ ≠ z.1 ∧ D₁.core z.2 = D₁.core x₃) ∨
              (∃ (j : Fin mE) (y : ClosedD2), D₁.core z.2 = (E j).core y) := by
            rcases hz.2 with ⟨x₃, h1, h2, h3⟩ | ⟨j, y, h3⟩
            · exact Or.inl ⟨x₃, h2, h1, hz.1.2.symm.trans h3⟩
            · exact Or.inr ⟨j, y, hz.1.2.symm.trans h3⟩
          exact hnot_near z.2 z.1 hz.1.1.symm hz.1.2.symm (h ▸ hd2) hz2'
        have hz1_far : 3 / 4 * r ≤ ‖z.1.1 - p₀.1.1‖ := by
          have hle := hr_le_other ⟨p.1, ⟨p, hpDP, rfl⟩, hp1_ne⟩
          have htr : ‖p.1.1 - p₀.1.1‖ ≤ ‖p.1.1 - z.1.1‖ + ‖z.1.1 - p₀.1.1‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (p.1.1 - z.1.1) (z.1.1 - p₀.1.1)
          have hd : dist p₀.1 p.1 = ‖p.1.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
          rw [norm_sub_rev p.1.1 z.1.1] at htr; linarith
        have hz2_far : 3 / 4 * r ≤ ‖z.2.1 - p₀.1.1‖ := by
          have hle := hr_le_other ⟨p.2, ⟨(p.2, p.1), ⟨hpDP.1.symm, hpDP.2.symm⟩, rfl⟩, hp2_ne⟩
          have htr : ‖p.2.1 - p₀.1.1‖ ≤ ‖p.2.1 - z.2.1‖ + ‖z.2.1 - p₀.1.1‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (p.2.1 - z.2.1) (z.2.1 - p₀.1.1)
          have hd : dist p₀.1 p.2 = ‖p.2.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
          rw [norm_sub_rev p.2.1 z.2.1] at htr; linarith
        have hz1_eq : D₁.core z.1 = Dc.core z.1 := hD₁_out_eq z.1 hz1_far
        have hz2_eq : D₁.core z.2 = Dc.core z.2 := hD₁_out_eq z.2 hz2_far
        have hz_DP_Dc : z ∈ DP := ⟨hz.1.1, hz1_eq.symm.trans (hz.1.2.trans hz2_eq)⟩
        have hz_ne_p0 : z ≠ p₀ := fun h => by
          rw [h, sub_self, norm_zero] at hz1_far; linarith
        refine ⟨⟨hz_DP_Dc, ?_⟩, hz_ne_p0⟩
        rcases hz.2 with ⟨x₃, h1, h2, h3⟩ | ⟨j, y, h3⟩
        · by_cases hx3_far : 3 / 4 * r ≤ ‖x₃.1 - p₀.1.1‖
          · exact Or.inl ⟨x₃, h1, h2, hz1_eq.symm.trans (h3.trans (hD₁_out_eq x₃ hx3_far))⟩
          · push Not at hx3_far
            have hm_Wdp : D₁.core x₃ ∈ W_dp := ⟨z, hz_DP_Dc, hz1_eq.symm.trans h3⟩
            by_cases hmid : r / 2 ≤ ‖x₃.1 - p₀.1.1‖
            · exact absurd hm_Wdp (hD₁_tr_avoid_Wdp x₃ hmid hx3_far.le)
            · exact absurd (Or.inl hm_Wdp) (hD₁_moved_avoid_Wall x₃ (le_of_not_ge hmid))
        · exact Or.inr ⟨j, y, hz1_eq.symm.trans h3⟩
      have hbad1_fin : {z | isBad D₁ z}.Finite := (hbad_fin.sdiff).subset hbad1_sub
      have hcard_lt : hbad1_fin.toFinset.card < hbad_fin.toFinset.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun hEq => ?_⟩)
        · exact hbad_fin.mem_toFinset.mpr (hbad1_sub (hbad1_fin.mem_toFinset.mp hz)).1
        · have hp₀_in1 : p₀ ∈ hbad1_fin.toFinset := hEq ▸ hp₀_mem
          exact (hbad1_sub (hbad1_fin.mem_toFinset.mp hp₀_in1)).2 rfl
      have hD₁_all : ∀ x : ClosedD2, D₁.core x ∉ ClosedAvoidAll := fun x => by
        rw [hD₁_core x]
        exact hεall x (φ x.1)
          (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
      have hD₁_int : ∀ x : ClosedD2, ‖x.1‖ < R → D₁.core x ∉ ClosedAvoidInt := fun x hx => by
        by_cases hle : ‖x.1‖ ≤ r₀_supp
        · rw [hD₁_core x]
          exact hεint ⟨x, hle⟩ (φ x.1)
            (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
        · push Not at hle
          rw [hD₁_core x, hφ_supp x.1 hle, swarmW13_disc_extMap_core Dc x]
          exact hDc_int x hx
      have hD₁_Z : Disjoint (Set.range D₁.core) Z_avoid := by
        rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxZ
        rw [hD₁_core x] at hxZ
        exact hεZ x (φ x.1)
          (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))) hxZ
      have hD₁_bAv : ∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
          D₁.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖} := fun x hx => by
        rw [hD₁_core x]
        exact hεband x (φ x.1) hx
          (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      obtain ⟨D', hD'_sub, hD'_col, hD'_bAv, hD'_Keq, hD'_dist, hD'_bij, hD'_selfC, hD'_EC,
          hD'_self, hD'_E, hD'_Z, hD'_all, hD'_int, hD'_nt1, hD'_nt2⟩ :=
        ih D₁ (ε_d / 2) (half_pos hε_d) hD₁_bij
          (swarmW13_bandRadialScaled_collarShear hDc_BR hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hDc_bij)
          (fun p hp => (hD₁_col p hp).trans (hDc_bEq p hp)) hD₁_bAv hD₁_selfC hD₁_EC hD₁_bdyE
          hD₁_self hD₁_E hD₁_Z hD₁_all hD₁_int hD₁_kSelf hbad1_fin (by omega)
      refine ⟨D', hD'_sub.trans hD₁_sub, fun p hp => (hD'_col p hp).trans (hD₁_col p hp),
        hD'_bAv, fun u hu => (hD'_Keq u hu).trans (hD₁_Kcut_eq u hu),
        fun x => (dist_triangle (D'.core x) (D₁.core x) (Dc.core x)).trans_lt
          (by linarith [hD'_dist x, hD₁_dist x]),
        hD'_bij, hD'_selfC, hD'_EC, hD'_self, hD'_E, hD'_Z, hD'_all, hD'_int, hD'_nt1, hD'_nt2⟩
  have hDP_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}.Finite :=
    (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant D hD_bij
      (fun x y hne hEq => ⟨(hD_self_central x y hne hEq).1.trans_le hR_le,
        (hD_self_central x y hne hEq).2.trans_le hR_le⟩) hD_self_tr).1
  have hbad_fin : {p | isBad D p}.Finite := hDP_fin.subset (by exact fun _ hp => hp.1)
  obtain ⟨D', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    hmain hbad_fin.toFinset.card D ε_dist hε_dist hD_bij hBR hD_band_eq hD_band_avoid hD_self_central
      hD_E_central hD_core_bdy_E hD_self_tr hD_E_tr hD_Z hClAll_av hClInt_av hKcut_no_self hbad_fin le_rfl
  exact ⟨D', h1, h2, h3, fun u hu => h4 u (hUfix_sub hu), h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- **Unified Single-Disc Cutoff Cross-Genericity Step (`swarmW13_cutoff_singleDisc_step`)**:
Composes Substeps 1, 2, and 3 into a single clean call producing `D'` freezing an open neighborhood
`U_fix ⊇ K_prot` and `{R ≤ ‖p.1‖}`, achieving full self-transversality, mutual transversality with
all `E j`, avoidance of finite `Z_avoid`, elimination of all triple self-hits and `(self-dp) ∩ E j`,
while staying within `ε_dist` of `D.core` and preserving `ClosedAvoidAll`, `ClosedAvoidInt`, and
`W₀`-band clearance! -/
theorem swarmW13_cutoff_singleDisc_step
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    {mE : ℕ} {KE : Fin mE → Set M} {bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j)}
    (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (W₀ D : CInfFramedDisc b)
    {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hBR : BandRadialScaled W₀ D R)
    (hD_band_eq : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D.framing p = W₀.framing p)
    (hD_band_avoid : ∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
      D.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖})
    (hW0_band_reg : ∀ p q : StandardHandle,
      ((p.2 : Euc 2) = 0 ∨ R ≤ ‖(p.1 : Euc 2)‖) → ((q.2 : Euc 2) = 0 ∨ R ≤ ‖(q.1 : Euc 2)‖) →
      ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) → W₀.framing p = W₀.framing q → p = q)
    (hW0_self_band : ∀ x y : ClosedD2, x ≠ y → W₀.core x = W₀.core y →
      ‖(x : Euc 2)‖ < R ∧ ‖(y : Euc 2)‖ < R)
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R)
    (hD_E_central : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1)
    (hD_core_bdy_E : ∀ j : Fin mE, Disjoint (Set.range D.core) (Set.range (bE j).map))
    (hZ_central : ∀ x : ClosedD2, D.core x ∈ Z_avoid → ‖x.1‖ < R)
    {ClosedAvoidAll ClosedAvoidInt ClosedAvoidOut : Set M}
    (hClAll_cl : IsClosed ClosedAvoidAll) (hClAll_av : ∀ x : ClosedD2, D.core x ∉ ClosedAvoidAll)
    (hClInt_cl : IsClosed ClosedAvoidInt)
    (hClInt_av : ∀ x : ClosedD2, ‖x.1‖ < R → D.core x ∉ ClosedAvoidInt)
    (hClOut_cl : IsClosed ClosedAvoidOut)
    {K_prot : Set (Euc 2)} (hKprot_cpt : IsCompact K_prot)
    (hClOut_prot : ∀ x : ClosedD2, D.core x ∈ ClosedAvoidOut → x.1 ∈ K_prot)
    (hKprot_no_self : ∀ x y : ClosedD2, x.1 ∈ K_prot → x ≠ y → D.core x ≠ D.core y)
    (hKprot_av_E : ∀ (j : Fin mE) (x y : ClosedD2), x.1 ∈ K_prot → D.core x ≠ (E j).core y)
    (hKprot_av_Z : ∀ x : ClosedD2, x.1 ∈ K_prot → D.core x ∉ Z_avoid)
    (hKprot_av_int : ∀ x : ClosedD2, x.1 ∈ K_prot → D.core x ∉ ClosedAvoidInt)
    {ε_dist : ℝ} (hε_dist : 0 < ε_dist) :
    ∃ (U_fix : Set (Euc 2)) (D' : CInfFramedDisc b),
      IsOpen U_fix ∧ K_prot ⊆ U_fix ∧
      Set.range D'.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = D.framing p) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
        D'.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖}) ∧
      (∀ u ∈ U_fix, discCoreMap4D D' u = discCoreMap4D D u) ∧
      (∀ x : ClosedD2, D'.core x ∈ ClosedAvoidOut → x.1 ∈ U_fix ∧ D'.core x = D.core x) ∧
      (∀ x : ClosedD2, dist (D'.core x) (D.core x) < ε_dist) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x.1 y.1 ≠ 0) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) x.1 y.1 ≠ 0) ∧
      Disjoint (Set.range D'.core) Z_avoid ∧
      (∀ x : ClosedD2, D'.core x ∉ ClosedAvoidAll) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → D'.core x ∉ ClosedAvoidInt) ∧
      (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
      (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAtt_cpt : CompactSpace attachingRegion := swarmW13_compactSpace_attachingRegion
  -- 1. Build open `U_cut ⊇ K_prot` avoiding all bad loci of `D` (self-double points, `E j`, `Z_avoid`, `ClosedAvoidInt`)!
  obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj D hD_bij
  let BadSelf : Set (Euc 2) :=
    (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2)) ''
      {p : ClosedD2 × ClosedD2 | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧ D.core p.1 = D.core p.2}
  have hBadSelf_cl : IsClosed BadSelf := by
    have hcpt : IsCompact {p : ClosedD2 × ClosedD2 | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧ D.core p.1 = D.core p.2} :=
      ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm)).inter
        (isClosed_eq (D.core.continuous.comp continuous_fst) (D.core.continuous.comp continuous_snd))).isCompact
    exact (hcpt.image (continuous_subtype_val.comp continuous_fst)).isClosed
  let BadImg : Set M := (⋃ j : Fin mE, Set.range (E j).core) ∪ Z_avoid ∪ ClosedAvoidInt
  have hBadImg_cl : IsClosed BadImg :=
    ((isClosed_iUnion_of_finite fun j => (isCompact_range (E j).core.continuous).isClosed).union
      hZ_fin.isClosed).union hClInt_cl
  let BadD : Set (Euc 2) := (fun x : ClosedD2 => (x : Euc 2)) '' (D.core ⁻¹' BadImg)
  have hBadD_cl : IsClosed BadD :=
    ((hBadImg_cl.preimage D.core.continuous).isCompact.image continuous_subtype_val).isClosed
  let U_cut : Set (Euc 2) := (BadSelf ∪ BadD)ᶜ
  have hUcut_open : IsOpen U_cut := (hBadSelf_cl.union hBadD_cl).isOpen_compl
  have hKprot_sub : K_prot ⊆ U_cut := fun u hu hbad => by
    rcases hbad with ⟨⟨x, y⟩, ⟨hsep, hEq⟩, rfl⟩ | ⟨x, hxB, rfl⟩
    · have hne : x ≠ y := fun h => by rw [h, sub_self, norm_zero] at hsep; linarith
      exact hKprot_no_self x y hu hne hEq
    · rcases hxB with (hE | hZ) | hI
      · obtain ⟨j, y, hy⟩ := Set.mem_iUnion.mp hE
        exact hKprot_av_E j x y hu hy.symm
      · exact hKprot_av_Z x hu hZ
      · exact hKprot_av_int x hu hI
  obtain ⟨U_fix, K_cut, χ, B_χ, hUfix_open, hKprot_Ufix, hKcut_cpt, hUfix_Kcut, hKcut_Ucut,
      hχ_cd, hχ_Icc, hχ_zero, hχ_one, hBχ_pos, hBχ_le⟩ :=
    swarmW13_exists_compact_cutoff hKprot_cpt hUcut_open hKprot_sub
  have hKcut_no_self : ∀ x y : ClosedD2, x.1 ∈ K_cut → x ≠ y → D.core x ≠ D.core y := fun x y hxK hne hEq => by
    have hsep : δ_inj ≤ ‖(x : Euc 2) - y.1‖ := by
      by_contra hlt; push Not at hlt
      have hne0 := hinj (fun _ => 0) contDiff_const
        (fun _ _ => by simp [hε_inj_pos]) (fun _ _ => by rw [fderiv_const_apply]; simp [hε_inj_pos]) x y hlt hne
      exact hne0 ((swarmW13_disc_extMap_core D x).trans (hEq.trans (swarmW13_disc_extMap_core D y).symm))
    exact hKcut_Ucut hxK (Or.inl ⟨(x, y), ⟨hsep, hEq⟩, rfl⟩)
  have hKcut_av_E : ∀ (j : Fin mE) (x y : ClosedD2), x.1 ∈ K_cut → D.core x ≠ (E j).core y := fun j x y hxK hEq =>
    hKcut_Ucut hxK (Or.inr ⟨x, Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, y, hEq.symm⟩)), rfl⟩)
  have hKcut_av_Z : ∀ x : ClosedD2, x.1 ∈ K_cut → D.core x ∉ Z_avoid := fun x hxK hxZ =>
    hKcut_Ucut hxK (Or.inr ⟨x, Or.inl (Or.inr hxZ), rfl⟩)
  have hKcut_av_int : ∀ x : ClosedD2, x.1 ∈ K_cut → D.core x ∉ ClosedAvoidInt := fun x hxK hxI =>
    hKcut_Ucut hxK (Or.inr ⟨x, Or.inr hxI, rfl⟩)
  -- 2. Compute `C⁰` distance bound `ε₁` so Substep 1 keeps `D₁.core '' K_cut` disjoint from `E j`, `Z_avoid`,
  --    and `D₁.core` disjoint from `(bE j).map`, and `D₁ ∩ E j` / `D₁ ∩ Z_avoid` inside `{‖x‖ < R}`!
  let K_cutD : Set ClosedD2 := {x : ClosedD2 | x.1 ∈ K_cut}
  have hKcutD_cpt : IsCompact K_cutD :=
    (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (hKcut_cpt.isClosed.preimage continuous_subtype_val) (Set.subset_univ _)
  have hdist_pos_closed : ∀ {A : Set ClosedD2} {C : Set M}, IsCompact A → IsClosed C →
      (∀ x ∈ A, D.core x ∉ C) → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, ∀ y : M, dist y (D.core x) < δ → y ∉ C := by
    intro A C hA hC hav
    by_cases hne : A.Nonempty
    · have hcov : ∀ x : A, ∃ (U : Set ClosedD2) (δ : ℝ), IsOpen U ∧ x.1 ∈ U ∧ 0 < δ ∧
          ∀ z ∈ U, ∀ y : M, dist y (D.core z) < δ → y ∉ C := fun x => by
        obtain ⟨ρ, hρ, hB⟩ := Metric.isOpen_iff.mp hC.isOpen_compl (D.core x.1) (hav x.1 x.2)
        refine ⟨D.core ⁻¹' Metric.ball (D.core x.1) (ρ / 2), ρ / 2,
          Metric.isOpen_ball.preimage D.core.continuous, Metric.mem_ball_self (half_pos hρ), half_pos hρ,
          fun z hz y hy => hB (Metric.mem_ball.mpr ((dist_triangle y (D.core z) (D.core x.1)).trans_lt
            (by linarith [Metric.mem_ball.mp hz])))⟩
      choose U δ hUo hxU hδ hsub using hcov
      obtain ⟨s, hs⟩ := hA.elim_finite_subcover U hUo fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
      let δ₀ : ℝ := s.fold min 1 δ
      have hδ₀_pos : 0 < δ₀ := by
        have haux : ∀ t : Finset A, 0 < t.fold min 1 δ := fun t => by
          induction t using Finset.induction_on with
          | empty => exact zero_lt_one
          | @insert a t ha ih => rw [Finset.fold_insert ha]; exact lt_min (hδ a) ih
        exact haux s
      have hδ₀_le : ∀ a ∈ s, δ₀ ≤ δ a := by
        have haux : ∀ t : Finset A, ∀ a ∈ t, t.fold min 1 δ ≤ δ a := fun t => by
          induction t using Finset.induction_on with
          | empty => intro a ha; exact absurd ha (Finset.notMem_empty a)
          | @insert b t hb ih =>
            intro a ha; rw [Finset.fold_insert hb]
            rcases Finset.mem_insert.mp ha with rfl | hat
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (ih a hat)
        exact haux s
      refine ⟨δ₀, hδ₀_pos, fun x hx y hy => ?_⟩
      obtain ⟨a, has, hxa⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact hsub a x hxa y (lt_of_lt_of_le hy (hδ₀_le a has))
    · exact ⟨1, zero_lt_one, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  let BdyAll : Set M := ⋃ j : Fin mE, Set.range (bE j).map
  have hBdyAll_cl : IsClosed BdyAll :=
    isClosed_iUnion_of_finite fun j => (isCompact_range (bE j).isEmbedding.continuous).isClosed
  obtain ⟨δ_bdy, hδbdy_pos, hδbdy⟩ := hdist_pos_closed isCompact_univ hBdyAll_cl fun x _ hmem => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    exact Set.disjoint_left.mp (hD_core_bdy_E j) ⟨x, rfl⟩ hj
  obtain ⟨δ_kEZ, hδkEZ_pos, hδkEZ⟩ := hdist_pos_closed hKcutD_cpt
    ((isClosed_iUnion_of_finite fun j => (isCompact_range (E j).core.continuous).isClosed).union hZ_fin.isClosed)
    fun x hx hmem => hmem.elim (fun hE => by obtain ⟨j, y, hy⟩ := Set.mem_iUnion.mp hE; exact hKcut_av_E j x y hx hy.symm)
      (hKcut_av_Z x hx)
  let OutU : Set ClosedD2 := {x : ClosedD2 | x.1 ∉ U_fix}
  have hOutU_cpt : IsCompact OutU :=
    (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (hUfix_open.isClosed_compl.preimage continuous_subtype_val) (Set.subset_univ _)
  obtain ⟨δ_out, hδout_pos, hδout⟩ := hdist_pos_closed hOutU_cpt hClOut_cl fun x hx hmem =>
    hx (hKprot_Ufix (hClOut_prot x hmem))
  let ε_tot : ℝ := min ε_dist δ_out
  have hεtot_pos : 0 < ε_tot := lt_min hε_dist hδout_pos
  -- Substep 1 (`ε₁ < min (ε_tot / 3) (min δ_bdy δ_kEZ)`):
  let ε₁ : ℝ := min (ε_tot / 3) (min δ_bdy δ_kEZ)
  have hε₁_pos : 0 < ε₁ := lt_min (by linarith) (lt_min hδbdy_pos hδkEZ_pos)
  obtain ⟨D₁, hD1_sub, hD1_col, hD1_BR, hD1_bAv, hD1_Ufix, hD1_dist, hD1_bij, hD1_selfC, hD1_selfTr,
      hD1_all, hD1_int, hD1_kSelf, hD1_kInt⟩ :=
    swarmW13_cutoff_make_self_transverse orient W₀ D hR_pos hR_le hD_bij hBR hD_band_eq hD_band_avoid
      hW0_band_reg hW0_self_band hD_self_central hClAll_cl hClAll_av hClInt_cl hClInt_av
      hKcut_cpt hχ_cd hχ_Icc hχ_zero hχ_one hBχ_pos hBχ_le hKcut_no_self hKcut_av_int hε₁_pos
  have hD1_bdyE : ∀ j : Fin mE, Disjoint (Set.range D₁.core) (Set.range (bE j).map) := fun j => by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hj
    exact hδbdy x (Set.mem_univ _) (D₁.core x)
      ((hD1_dist x).trans_le ((min_le_right _ _).trans (min_le_left _ _))) (Set.mem_iUnion.mpr ⟨j, hj⟩)
  have hD1_EC : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1 := fun j x y hEq => by
    constructor
    · by_contra hge; push Not at hge
      have h0 : D₁.core x = D.core x := hD1_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      exact not_lt.mpr hge (hD_E_central j x y (h0.symm.trans hEq)).1
    · by_contra hge
      have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
      let q_att : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      exact Set.disjoint_left.mp (hD1_bdyE j) ⟨x, rfl⟩ ⟨q_att, (hEq.trans ((E j).agrees_boundary q_att)).symm⟩
  have hD1_Z_central : ∀ x : ClosedD2, D₁.core x ∈ Z_avoid → ‖x.1‖ < R := fun x hx => by
    by_contra hge; push Not at hge
    have h0 : D₁.core x = D.core x := hD1_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
    exact not_lt.mpr hge (hZ_central x (h0 ▸ hx))
  have hD1_kE : ∀ (j : Fin mE) (x y : ClosedD2), x.1 ∈ K_cut → D₁.core x ≠ (E j).core y := fun j x y hxK hEq =>
    hδkEZ x hxK (D₁.core x) ((hD1_dist x).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      (Or.inl (Set.mem_iUnion.mpr ⟨j, y, hEq.symm⟩))
  have hD1_kZ : ∀ x : ClosedD2, x.1 ∈ K_cut → D₁.core x ∉ Z_avoid := fun x hxK hxZ =>
    hδkEZ x hxK (D₁.core x) ((hD1_dist x).trans_le ((min_le_right _ _).trans (min_le_right _ _))) (Or.inr hxZ)
  -- Substep 2 (also preserve `D₂.core` disjoint from `(bE j).map` by adding `BdyAll` into `ClosedAvoidAll`!):
  obtain ⟨D₂, hD2_sub, hD2_col, hD2_BR, hD2_bAv, hD2_Ufix, hD2_dist, hD2_bij, hD2_selfC, hD2_EC,
      hD2_selfTr, hD2_Etr, hD2_Z, hD2_allB, hD2_int, hD2_kSelf⟩ :=
    swarmW13_cutoff_make_transverse_to_discs_and_avoid orient E hZ_fin W₀ D₁ hR_pos hR_le hD1_bij hD1_BR
      (fun p hp => (hD1_col p hp).trans (hD_band_eq p hp)) hD1_bAv hW0_band_reg hW0_self_band
      hD1_selfC hD1_selfTr hD1_EC hD1_bdyE hD1_Z_central
      (hClAll_cl.union hBdyAll_cl)
      (fun x hmem => hmem.elim (hD1_all x) (fun hB => by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hB; exact Set.disjoint_left.mp (hD1_bdyE j) ⟨x, rfl⟩ hj))
      hClInt_cl hD1_int hKcut_cpt hχ_cd hχ_Icc hχ_zero hχ_one hBχ_pos hBχ_le
      hD1_kSelf hD1_kE hD1_kZ hD1_kInt (show 0 < ε_tot / 3 by linarith)
  have hD2_bdyE : ∀ j : Fin mE, Disjoint (Set.range D₂.core) (Set.range (bE j).map) := fun j => by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hj
    exact hD2_allB x (Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩))
  -- Substep 3:
  obtain ⟨D₃, hD3_sub, hD3_col, hD3_bAv, hD3_Ufix, hD3_dist, hD3_bij, hD3_selfC, hD3_EC,
      hD3_selfTr, hD3_Etr, hD3_Z, hD3_all, hD3_int, hD3_nt1, hD3_nt2⟩ :=
    swarmW13_cutoff_eliminate_bad_self_dp orient E hZ_fin W₀ D₂ hR_pos hR_le hD2_bij hD2_BR
      (fun p hp => (hD2_col p hp).trans ((hD1_col p hp).trans (hD_band_eq p hp))) hD2_bAv
      hW0_band_reg hW0_self_band hD2_selfC hD2_EC hD2_bdyE hD2_selfTr hD2_Etr hD2_Z
      hClAll_cl (fun x h => hD2_allB x (Or.inl h)) hClInt_cl hD2_int
      hKcut_cpt hUfix_Kcut hD2_kSelf (show 0 < ε_tot / 3 by linarith)
  have hD3_Ufix_tot : ∀ u ∈ U_fix, discCoreMap4D D₃ u = discCoreMap4D D u := fun u hu =>
    (hD3_Ufix u hu).trans ((hD2_Ufix u hu).trans (hD1_Ufix u hu))
  have hD3_dist_tot : ∀ x : ClosedD2, dist (D₃.core x) (D.core x) < ε_tot := fun x => by
    have h1 := dist_triangle (D₃.core x) (D₂.core x) (D.core x)
    have h2 := dist_triangle (D₂.core x) (D₁.core x) (D.core x)
    have h3 := (hD1_dist x).trans_le (min_le_left _ _)
    linarith [hD3_dist x, hD2_dist x]
  refine ⟨U_fix, D₃, hUfix_open, hKprot_Ufix,
    hD3_sub.trans (hD2_sub.trans hD1_sub),
    fun p hp => (hD3_col p hp).trans ((hD2_col p hp).trans (hD1_col p hp)),
    hD3_bAv, hD3_Ufix_tot,
    fun x hxOut => by
      have hxU : x.1 ∈ U_fix := by
        by_contra hnotU
        exact hδout x hnotU (D₃.core x) ((hD3_dist_tot x).trans_le (min_le_right _ _)) hxOut
      refine ⟨hxU, ?_⟩
      simpa only [discCoreMap4D_eq_core] using hD3_Ufix_tot x.1 hxU,
    fun x => (hD3_dist_tot x).trans_le (min_le_left _ _),
    hD3_bij, hD3_selfC, hD3_EC, hD3_selfTr, hD3_Etr, hD3_Z, hD3_all, hD3_int, hD3_nt1, hD3_nt2⟩

end CutoffCrossGenericEngine

end Poincare4DModern.Core
