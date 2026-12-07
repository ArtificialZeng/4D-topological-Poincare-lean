import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6A3_UnifiedFourTubing4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1F_SingleHitRibbonFinish4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B_ContractionAndCrossGeneric4D

/-!
# Swarm Whitney 09C (Part 6B1) — Fixed-Set-Preserving Collar Shear, Ball Self-Transversality, & Step 0

Provides the clean normal-bundle perturbation engines needed for BKKPR Prop. 16.1 symmetric
contraction + ribbon push-off while preserving an open neighborhood of any compact `K_fix ⊂ OpenD2`
(such as `W_l ∩ (cornerChart l '' closedBall 0 4)`, hence fixing `pkg.q l`, `body l ∩ W_l`, and
`x_sym l` identically!) and preserving `{R ≤ ‖p.1‖}` verbatim:

1. **Section 1 — Fixed-Set-Preserving Collar Shear & Self-Transversality Engines**:
   - `swarmW09C_smoothCutoff_avoid_compact`: explicit smooth bump `χ : Euc 2 → ℝ` equal to `1` on
     compact `K_move ⊆ closedBall 0 r₁`, equal to `0` on an open neighborhood `V_fix ⊇ K_fix` and on
     `{r₂ ≤ ‖u‖}`.
   - `swarmW09C_disc_make_transverse_fixCompact`: fixed-set-preserving collar shear making a
     self-transverse disc `D` transverse to finite `E : Fin mE → CInfFramedDisc`, avoiding finite
     `Z_avoid`, preserving `ClosedAvoid` on `ball 0 R \ K_fix`, preserving self-transversality and
     sphere transverse bijections, and fixing `V_fix ⊇ K_fix` (on core) and `{R ≤ ‖p.1‖}` verbatim.
   - `swarmW09C_disc_eliminate_bad_self_dp_fixCompact`: fixed-set-preserving elimination of
     self-triple points and self-double points landing on `E j` or `S l`.
   - `swarmW09C_disc_make_selfTransverse_in_balls`: restores full self-transversality on `ClosedD2`
     after domain-localized piecewise ball push-offs (`Part1F.swarmW13_pushDisc_off_symSpheres`),
     fixing everything outside `⋃ j, ball (c j) (3/2 * rad j)` verbatim.
2. **Section 2 — Step 0 (`swarmW09C_step0_whitney_transverse_four`)**:
   - Perturbs each Whitney disc `W_l` of `QNF.B.S3` strictly inside `Set.range W_l.framing` and
     outside all corner charts `closedBall 0 4` and `{7/16 ≤ ‖p.1‖}`, making `W0 l` transverse to
     ALL four tubed families `T.M_tubed kt` (`kt : S.κ × Fin 4`), avoiding all double points of
     `T.M_tubed`, and ensuring NO self-double point of `W0 l` lies on any `T.M_tubed kt`.

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Fixed-Set-Preserving Collar Normal Shear & Self-Transversality Engines -/

section FixedSetShearEngines

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma p6b1_disc_extMap_core_eq {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (x : ClosedD2) :
    D.extMap (euc2ProdToEuc4 (x.1, 0)) = D.core x :=
  D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)

private lemma p6b1_fderiv_smul_const_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : F) (x : E) :
    ‖fderiv ℝ (fun u => f u • v) x‖ ≤ ‖fderiv ℝ f x‖ * ‖v‖ := by
  have hd : HasFDerivAt (fun u => f u • v) ((fderiv ℝ f x).smulRight v) x :=
    (hf.differentiable (by simp) x).hasFDerivAt.smul_const v
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w => ?_
  change ‖(fderiv ℝ f x w) • v‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : |fderiv ℝ f x w| ≤ ‖fderiv ℝ f x‖ * ‖w‖ := by
    simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ f x) w
  calc |fderiv ℝ f x w| * ‖v‖ ≤ (‖fderiv ℝ f x‖ * ‖w‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
    _ = ‖fderiv ℝ f x‖ * ‖v‖ * ‖w‖ := by ring

private lemma p6b1_finset_fold_min {α : Type*} [Fintype α]
    (c : ℝ) (f : α → ℝ) (hc : 0 < c) (hf : ∀ a, 0 < f a) :
    0 < Finset.univ.fold min c f ∧ Finset.univ.fold min c f ≤ c ∧
      ∀ a : α, Finset.univ.fold min c f ≤ f a := by
  have hgen : ∀ s : Finset α,
      0 < s.fold min c f ∧ s.fold min c f ≤ c ∧ ∀ a ∈ s, s.fold min c f ≤ f a := by
    intro s
    induction s using Finset.cons_induction with
    | empty => exact ⟨hc, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | cons a s ha ih =>
      rw [Finset.fold_cons]
      refine ⟨lt_min (hf a) ih.1, (min_le_right _ _).trans ih.2.1, fun b hb => ?_⟩
      rcases Finset.mem_cons.mp hb with rfl | hbs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih.2.2 b hbs)
  have h := hgen Finset.univ
  exact ⟨h.1, h.2.1, fun a => h.2.2 a (Finset.mem_univ a)⟩

private lemma p6b1_compact_avoid_closed_of_c0_small {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {F : A × Euc 2 → M} (hF : Continuous F)
    {C : Set M} (hC : IsClosed C) (h0 : ∀ a : A, F (a, 0) ∉ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : A) (v : Euc 2), ‖v‖ < ε → F (a, v) ∉ C := by
  classical
  have hopen : IsOpen (F ⁻¹' Cᶜ) := hC.isOpen_compl.preimage hF
  have hpt : ∀ a : A, ∃ (U : Set A) (δ : ℝ), IsOpen U ∧ a ∈ U ∧ 0 < δ ∧
      ∀ b ∈ U, ∀ v : Euc 2, ‖v‖ < δ → F (b, v) ∉ C := fun a => by
    obtain ⟨U, V, hU, hV, haU, h0V, hUV⟩ :=
      isOpen_prod_iff.mp hopen a (0 : Euc 2) (h0 a)
    obtain ⟨δ, hδ0, hδV⟩ := Metric.isOpen_iff.mp hV 0 h0V
    exact ⟨U, δ, hU, haU, hδ0, fun b hb v hv =>
      hUV ⟨hb, hδV (by simpa [Metric.mem_ball, dist_zero_right] using hv)⟩⟩
  choose U δ hU haU hδ0 hspec using hpt
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun a _ => mem_iUnion.mpr ⟨a, haU a⟩)
  by_cases hne : t.Nonempty
  · refine ⟨t.inf' hne δ, (Finset.lt_inf'_iff hne).mpr fun a _ => hδ0 a, fun a v hv => ?_⟩
    obtain ⟨b, hbt, hab⟩ := mem_iUnion₂.mp (ht (Set.mem_univ a))
    exact hspec b a hab v (lt_of_lt_of_le hv (Finset.inf'_le δ hbt))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun a _ _ => ?_⟩
    have := ht (Set.mem_univ a); simp [hne] at this

private lemma p6b1_compact_compl_disjoint_of_c0_small {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    {F₁ : A × Euc 2 → M} {F₂ : B × Euc 2 → M}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {K_AB : Set (A × B)} (hK : IsCompact K_AB)
    (h0 : ∀ z ∈ K_AB, F₁ (z.1, 0) ≠ F₂ (z.2, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K_AB, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < ε → ‖v₂‖ < ε →
      F₁ (z.1, v₁) ≠ F₂ (z.2, v₂) := by
  classical
  let G : (A × B) × (Euc 2 × Euc 2) → M × M := fun p => (F₁ (p.1.1, p.2.1), F₂ (p.1.2, p.2.2))
  have hG : Continuous G :=
    (hF₁.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (hF₂.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  have hopen : IsOpen (G ⁻¹' (Set.diagonal M)ᶜ) := isClosed_diagonal.isOpen_compl.preimage hG
  have hpt : ∀ z ∈ K_AB, ∃ (U : Set (A × B)) (δ : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < δ ∧
      ∀ w ∈ U, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < δ → ‖v₂‖ < δ → F₁ (w.1, v₁) ≠ F₂ (w.2, v₂) := fun z hz => by
    obtain ⟨U, V, hU, hV, hzU, h0V, hUV⟩ :=
      isOpen_prod_iff.mp hopen z ((0 : Euc 2), (0 : Euc 2)) (h0 z hz)
    obtain ⟨δ, hδ0, hδV⟩ := Metric.isOpen_iff.mp hV (0, 0) h0V
    refine ⟨U, δ, hU, hzU, hδ0, fun w hw v₁ v₂ hv₁ hv₂ => ?_⟩
    have hv : (v₁, v₂) ∈ V := hδV (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt hv₁ hv₂))
    exact hUV ⟨hw, hv⟩
  choose U δ hU hzU hδ0 hspec using fun z : K_AB => hpt z.1 z.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
  by_cases hne : t.Nonempty
  · refine ⟨t.inf' hne δ, (Finset.lt_inf'_iff hne).mpr fun z _ => hδ0 z,
      fun z hz v₁ v₂ hv₁ hv₂ => ?_⟩
    obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp (ht hz)
    exact hspec w z hzw v₁ v₂ (lt_of_lt_of_le hv₁ (Finset.inf'_le δ hwt))
      (lt_of_lt_of_le hv₂ (Finset.inf'_le δ hwt))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun z hz _ _ _ _ => ?_⟩
    have := ht hz; simp [hne] at this

private lemma p6b1_compact_dist_small_of_c0_small {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {ε_d : ℝ} (hε_d : 0 < ε_d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x : ClosedD2) (v : Euc 2), ‖v‖ < ε →
      dist (D.extMap (euc2ProdToEuc4 (x.1, v))) (D.core x) < ε_d := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let G : ClosedD2 × Euc 2 → ℝ := fun p => dist (D.extMap (euc2ProdToEuc4 (p.1.1, p.2))) (D.core p.1)
  have hG : Continuous G :=
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).dist
      (D.core.continuous.comp continuous_fst)
  have hopen : IsOpen (G ⁻¹' Set.Iio ε_d) := isOpen_Iio.preimage hG
  have hpt : ∀ x : ClosedD2, ∃ (U : Set ClosedD2) (δ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < δ ∧
      ∀ y ∈ U, ∀ v : Euc 2, ‖v‖ < δ → dist (D.extMap (euc2ProdToEuc4 (y.1, v))) (D.core y) < ε_d := fun x => by
    have h0 : G (x, 0) < ε_d := by
      dsimp only [G]; rw [p6b1_disc_extMap_core_eq, dist_self]; exact hε_d
    obtain ⟨U, V, hU, hV, hxU, h0V, hUV⟩ := isOpen_prod_iff.mp hopen x 0 h0
    obtain ⟨δ, hδ0, hδV⟩ := Metric.isOpen_iff.mp hV 0 h0V
    exact ⟨U, δ, hU, hxU, hδ0, fun y hy v hv =>
      hUV ⟨hy, hδV (by simpa [Metric.mem_ball, dist_zero_right] using hv)⟩⟩
  choose U δ hU hxU hδ0 hspec using hpt
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  by_cases hne : t.Nonempty
  · refine ⟨t.inf' hne δ, (Finset.lt_inf'_iff hne).mpr fun x _ => hδ0 x, fun x v hv => ?_⟩
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact hspec y x hxy v (lt_of_lt_of_le hv (Finset.inf'_le δ hyt))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun x _ _ => ?_⟩
    have := ht (Set.mem_univ x); simp [hne] at this

private lemma p6b1_collar_stability_sphere
    (orient : SmoothOrientation4D M)
    {K K_S : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (G : CInfFramedSphere M K_S)
    (hdisj_bdy : Disjoint (Set.range G.framing) (Set.range b.map))
    (htransv : ∀ (x : ClosedD2) (y : SphereS2), D.core x = G.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G y)
        x.1 (sphereLocalCoord4D y) ≠ 0) :
    let S : Set (ClosedD2 × SphereS2) := {p | D.core p.1 = G.core p.2}
    S.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
        ∃ e : S ≃ {p : ClosedD2 × SphereS2 | D'.core p.1 = G.core p.2},
          ∀ p : S,
            manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D G (e p).1.2)
              (e p).1.1.1 (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G p.1.2)
              p.1.1.1 (sphereLocalCoord4D p.1.2) := by
  let b0 : FramedDiskBoundary M ∅ :=
    ⟨b.map, b.isEmbedding, b.extMap, b.contMDiff_extMap, b.extMap_eq, disjoint_empty _⟩
  let D0 : CInfFramedDisc b0 :=
    ⟨D.framing, D.agrees_boundary, disjoint_empty _, D.locally_injective,
      D.extMap, D.contMDiff_extMap, D.extMap_eq⟩
  let G0 : CInfFramedSphere M ∅ :=
    ⟨G.framing, disjoint_empty _, G.locally_injective, G.extMap, G.contMDiff_extMap, G.extMap_eq⟩
  obtain ⟨hfin, ε, hε_pos, hstab⟩ :=
    disc_pert_transverse_stability_sphere orient orient.chartSign_locallyConstant
      D0 hD_bij G0 hdisj_bdy htransv
  refine ⟨hfin, ε, hε_pos, fun hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hsmall => ?_⟩
  have hr₀_lt1 : r₀ < 1 := lt_of_lt_of_le hr₀_lt hR_le
  obtain ⟨e, he⟩ := hstab hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hsmall
  have hcore_eq : (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij).core =
      (normalShearDisc D0 hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij).core := by
    ext u; rw [collarShearDisc_core_eq, normalShearDisc_core_eq]; rfl
  have hmap_eq : discCoreMap4D (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij) =
      discCoreMap4D (normalShearDisc D0 hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij) := by
    ext u; rw [collarShearDisc_discCoreMap4D_eq, normalShearDisc_discCoreMap4D_eq]; rfl
  rw [hcore_eq, hmap_eq]
  exact ⟨e, he⟩

private lemma p6b1_collar_stability_disc
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : CInfFramedDisc b₁)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (E : CInfFramedDisc b₂)
    (hint : ∀ (x y : ClosedD2), D.core x = E.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htransv : ∀ (x y : ClosedD2), D.core x = E.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) x.1 y.1 ≠ 0) :
    let S : Set (ClosedD2 × ClosedD2) := {p | D.core p.1 = E.core p.2}
    S.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
        ∃ e : S ≃ {p : ClosedD2 × ClosedD2 | D'.core p.1 = E.core p.2},
          ∀ p : S,
            manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D E) (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.1.2.1 := by
  let b10 : FramedDiskBoundary M ∅ :=
    ⟨b₁.map, b₁.isEmbedding, b₁.extMap, b₁.contMDiff_extMap, b₁.extMap_eq, disjoint_empty _⟩
  let b20 : FramedDiskBoundary M ∅ :=
    ⟨b₂.map, b₂.isEmbedding, b₂.extMap, b₂.contMDiff_extMap, b₂.extMap_eq, disjoint_empty _⟩
  let D0 : CInfFramedDisc b10 :=
    ⟨D.framing, D.agrees_boundary, disjoint_empty _, D.locally_injective,
      D.extMap, D.contMDiff_extMap, D.extMap_eq⟩
  let E0 : CInfFramedDisc b20 :=
    ⟨E.framing, E.agrees_boundary, disjoint_empty _, E.locally_injective,
      E.extMap, E.contMDiff_extMap, E.extMap_eq⟩
  obtain ⟨hfin, ε, hε_pos, hstab⟩ :=
    disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
      D0 hD_bij E0 hint htransv
  refine ⟨hfin, ε, hε_pos, fun hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hsmall => ?_⟩
  have hr₀_lt1 : r₀ < 1 := lt_of_lt_of_le hr₀_lt hR_le
  obtain ⟨e, he⟩ := hstab hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hsmall
  have hcore_eq : (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij).core =
      (normalShearDisc D0 hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij).core := by
    ext u; rw [collarShearDisc_core_eq, normalShearDisc_core_eq]; rfl
  have hmap_eq : discCoreMap4D (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij) =
      discCoreMap4D (normalShearDisc D0 hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij) := by
    ext u; rw [collarShearDisc_discCoreMap4D_eq, normalShearDisc_discCoreMap4D_eq]; rfl
  rw [hcore_eq, hmap_eq]
  exact ⟨e, he⟩

private lemma p6b1_collar_stability_self
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hint : ∀ (x y : ClosedD2), x ≠ y → D.core x = D.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htransv : ∀ (x y : ClosedD2), x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0) :
    let S : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}
    S.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
        ∃ e : S ≃ {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
          ∀ p : S,
            manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1 := by
  obtain ⟨hfin, ε, hε_pos, hstab⟩ :=
    disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant D hD_bij hint htransv
  refine ⟨hfin, ε, hε_pos, fun hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hsmall => ?_⟩
  have hr₀_lt1 : r₀ < 1 := lt_of_lt_of_le hr₀_lt hR_le
  obtain ⟨e, he⟩ := hstab hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hsmall
  rw [collarShearDisc_core_eq_normalShearDisc, collarShearDisc_discCoreMap4D_eq_normalShearDisc]
  exact ⟨e, he⟩

/-- **Smooth Cutoff Vanishing on an Open Neighborhood of `K_fix` (`swarmW09C_smoothCutoff_avoid_compact`)**:
Given `0 < r₁ < r₂`, compact `K_fix`, and compact `K_move ⊆ closedBall 0 r₁` disjoint from `K_fix`,
builds a globally `C^∞` cutoff `χ : Euc 2 → ℝ` with `0 ≤ χ ≤ 1`, uniformly bounded `‖fderiv ℝ χ‖`,
`χ = 1` on `K_move`, `χ = 0` on `{r₂ ≤ ‖u‖}`, and `χ = 0` on an open neighborhood `V_fix ⊇ K_fix`! -/
lemma swarmW09C_smoothCutoff_avoid_compact
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {K_fix K_move : Set (Euc 2)} (hKfix_cpt : IsCompact K_fix) (hKmove_cpt : IsCompact K_move)
    (hKmove_sub : K_move ⊆ Metric.closedBall (0 : Euc 2) r₁)
    (hdisj : Disjoint K_fix K_move) :
    ∃ (χ : Euc 2 → ℝ) (V_fix : Set (Euc 2)) (B_χ : ℝ),
      ContDiff ℝ ∞ χ ∧
      IsOpen V_fix ∧ K_fix ⊆ V_fix ∧ Disjoint V_fix K_move ∧
      0 < B_χ ∧
      (∀ u : Euc 2, 0 ≤ χ u ∧ χ u ≤ 1) ∧
      (∀ u : Euc 2, ‖fderiv ℝ χ u‖ ≤ B_χ) ∧
      (∀ u ∈ K_move, χ u = 1) ∧
      (∀ u : Euc 2, r₂ ≤ ‖u‖ → χ u = 0) ∧
      (∀ u ∈ V_fix, χ u = 0) := by
  classical
  have hpt : ∀ a ∈ K_fix, ∃ ρ : ℝ, 0 < ρ ∧ Disjoint (Metric.closedBall a ρ) K_move := fun a ha => by
    have hmem : a ∈ K_moveᶜ := fun hm => Set.disjoint_left.mp hdisj ha hm
    obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.isOpen_iff.mp hKmove_cpt.isClosed.isOpen_compl a hmem
    refine ⟨δ / 2, half_pos hδ0, Set.disjoint_left.mpr fun u hu hm => ?_⟩
    exact hδ_sub (Metric.closedBall_subset_ball (by linarith) hu) hm
  choose ρ hρ_pos hρ_disj using fun a : K_fix => hpt a.1 a.2
  obtain ⟨t, ht⟩ := hKfix_cpt.elim_finite_subcover (fun a : K_fix => Metric.ball a.1 (ρ a / 2))
    (fun _ => Metric.isOpen_ball)
    (fun a ha => mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self (half_pos (hρ_pos ⟨a, ha⟩))⟩)
  let V_fix : Set (Euc 2) := ⋃ a ∈ t, Metric.ball a.1 (ρ a / 2)
  have hV_open : IsOpen V_fix := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hKfix_V : K_fix ⊆ V_fix := ht
  have hV_disj : Disjoint V_fix K_move := by
    rw [Set.disjoint_left]
    rintro u hu hm
    obtain ⟨a, _, hua⟩ := mem_iUnion₂.mp hu
    exact Set.disjoint_left.mp (hρ_disj a)
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hρ_pos a]) hua)) hm
  let f : K_fix → Euc 2 → ℝ := fun a u => 1 - symRadBump2D a.1 (ρ a) u
  have hf_cd : ∀ a : K_fix, ContDiff ℝ ∞ (f a) := fun a =>
    contDiff_const.sub (contDiff_symRadBump2D a.1 (ρ a))
  have hf_Icc : ∀ a (u : Euc 2), 0 ≤ f a u ∧ f a u ≤ 1 := fun a u => by
    have h := symRadBump2D_mem_Icc a.1 (ρ a) u
    dsimp only [f]; constructor <;> linarith
  let χ : Euc 2 → ℝ := fun u => discInteriorBump r₁ r₂ u * ∏ a ∈ t, f a u
  have hχ_cd : ContDiff ℝ ∞ χ :=
    (discInteriorBump_contDiff r₁ r₂).mul (ContDiff.prod fun a _ => hf_cd a)
  have hχ_Icc : ∀ u : Euc 2, 0 ≤ χ u ∧ χ u ≤ 1 := fun u => by
    have hb := discInteriorBump_mem_Icc r₁ r₂ u
    have hp0 : 0 ≤ ∏ a ∈ t, f a u := Finset.prod_nonneg fun a _ => (hf_Icc a u).1
    have hp1 : ∏ a ∈ t, f a u ≤ 1 :=
      Finset.prod_le_one (fun a _ => (hf_Icc a u).1) (fun a _ => (hf_Icc a u).2)
    dsimp only [χ]; constructor <;> nlinarith
  have hχ_zero_out : ∀ u : Euc 2, r₂ ≤ ‖u‖ → χ u = 0 := fun u hu => by
    dsimp only [χ]; rw [discInteriorBump_zero_of_ge hr₁ h12 hu, zero_mul]
  have hχ_zero_V : ∀ u ∈ V_fix, χ u = 0 := fun u hu => by
    obtain ⟨a, hat, hua⟩ := mem_iUnion₂.mp hu
    have hle : ‖u - a.1‖ ≤ ρ a / 2 := (Metric.mem_ball.mp hua).le
    have hfa : f a u = 0 := by dsimp only [f]; rw [symRadBump2D_eq_one (hρ_pos a) hle, sub_self]
    dsimp only [χ]; rw [Finset.prod_eq_zero hat hfa, mul_zero]
  have hχ_one_move : ∀ u ∈ K_move, χ u = 1 := fun u hu => by
    have hle : ‖u‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hKmove_sub hu
    have hprod : ∏ a ∈ t, f a u = 1 := Finset.prod_eq_one fun a _ => by
      have hge : ρ a ≤ ‖u - a.1‖ := by
        by_contra hlt; push Not at hlt
        exact Set.disjoint_left.mp (hρ_disj a)
          (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hlt.le)) hu
      dsimp only [f]; rw [symRadBump2D_eq_zero (hρ_pos a) hge, sub_zero]
    dsimp only [χ]; rw [discInteriorBump_one_of_le hr₁ h12 hle, hprod, mul_one]
  have hcont_fd : Continuous (fun u : Euc 2 => ‖fderiv ℝ χ u‖) :=
    (hχ_cd.continuous_fderiv (by simp)).norm
  obtain ⟨x₀, _, hx₀_max⟩ := (isCompact_closedBall (0 : Euc 2) (r₂ + 1)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by linarith)⟩ hcont_fd.continuousOn
  refine ⟨χ, V_fix, max ‖fderiv ℝ χ x₀‖ 1, hχ_cd, hV_open, hKfix_V, hV_disj,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), hχ_Icc, fun u => ?_,
    hχ_one_move, hχ_zero_out, hχ_zero_V⟩
  by_cases hu : ‖u‖ ≤ r₂ + 1
  · exact (hx₀_max (mem_closedBall_zero_iff.mpr hu)).trans (le_max_left _ _)
  · push Not at hu
    have hev : χ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show r₂ < ‖u‖ by linarith)] with w hw
      exact hχ_zero_out w (le_of_lt hw)
    rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)

set_option maxHeartbeats 1200000 in
/-- **Fixed-Set-Preserving Collar Normal Shear (`swarmW09C_disc_make_transverse_fixCompact`)**:
Given a regular self-transverse disc `D` and compact `K_fix ⊆ OpenD2` disjoint from all self-dp of `D`,
all hits `D ∩ E j`, and all hits `D ∩ Z_avoid`, produces a `C¹`-small collar shear `D'` fixing an
open neighborhood `V_fix ⊇ K_fix` (on core / `discCoreMap4D`) AND fixing `{R ≤ ‖p.1‖}` verbatim,
staying inside `Set.range D.framing`, preserving `ClosedAvoid` on `{‖x‖ < R ∧ x ∉ K_fix}`, avoiding
`Z_avoid`, preserving self-transversality and `S`-transverse bijections, and making `D'` transverse
to ALL `E j`! -/
theorem swarmW09C_disc_make_transverse_fixCompact
    (orient : SmoothOrientation4D M)
    {K K_S : Set M} {b : FramedDiskBoundary M K}
    {mS mE : ℕ} (S : Fin mS → CInfFramedSphere M K_S)
    {KE : Fin mE → Set M} {bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j)}
    (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (D : CInfFramedDisc b)
    {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1)
    {K_fix : Set (Euc 2)} (hKfix_cpt : IsCompact K_fix)
    (hS_bdy : ∀ l : Fin mS, Disjoint (Set.range (S l).framing) (Set.range b.map))
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix)
    (hD_E_central : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y →
      ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix)
    (hD_bdy_E : ∀ j : Fin mE, Disjoint (Set.range D.framing) (Set.range (bE j).map))
    (hZ_central : ∀ x : ClosedD2, D.core x ∈ Z_avoid → ‖x.1‖ < R ∧ x.1 ∉ K_fix)
    {ClosedAvoid : Set M} (hCl_closed : IsClosed ClosedAvoid)
    (hCl_avoid : ∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D.core x ∉ ClosedAvoid)
    (htransv_self : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (htransv_S : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D.core x = (S l).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    {ε_dist : ℝ} (hε_dist : 0 < ε_dist) :
    ∃ (D' : CInfFramedDisc b) (V_fix : Set (Euc 2)),
      IsOpen V_fix ∧ K_fix ⊆ V_fix ∧
      Set.range D'.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = D.framing p) ∧
      (∀ u ∈ V_fix, discCoreMap4D D' u = discCoreMap4D D u) ∧
      (∀ x : ClosedD2, x.1 ∈ V_fix → D'.core x = D.core x) ∧
      (∀ x : ClosedD2, dist (D'.core x) (D.core x) < ε_dist) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D'.core x ∉ ClosedAvoid) ∧
      Disjoint (Set.range D'.core) Z_avoid ∧
      (∃ e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e_self p).1.1.1 (e_self p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1) ∧
      (∀ l : Fin mS, ∃ e_S : {p : ClosedD2 × SphereS2 | D.core p.1 = (S l).core p.2} ≃
          {p : ClosedD2 × SphereS2 | D'.core p.1 = (S l).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D (S l) (e_S p).1.2)
            (e_S p).1.1.1 (sphereLocalCoord4D (e_S p).1.2) =
          manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) p.1.2)
            p.1.1.1 (sphereLocalCoord4D p.1.2)) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) x.1 y.1 ≠ 0) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hD_open : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := fun x y hne hEq =>
    ⟨(hD_self_central x y hne hEq).1.trans_le hR_le, (hD_self_central x y hne hEq).2.1.trans_le hR_le⟩
  obtain ⟨hDP_fin, ε_self, hε_self_pos, hstab_self⟩ :=
    p6b1_collar_stability_self orient D hD_bij hD_open htransv_self
  choose _ ε_S hε_S_pos hstab_S using fun l : Fin mS =>
    p6b1_collar_stability_sphere orient D hD_bij (S l) (hS_bdy l) (htransv_S l)
  obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj D hD_bij
  obtain ⟨ε_d0, hε_d0_pos, hε_d0_spec⟩ := p6b1_compact_dist_small_of_c0_small D hε_dist
  -- 1. Compact `B_col ⊂ ball 0 R \ K_fix` enclosing all hits with `E`, `Z_avoid`, and `DP(D)`.
  let B_col : Set ClosedD2 :=
    (⋃ j : Fin mE, D.core ⁻¹' Set.range (E j).core) ∪ (D.core ⁻¹' Z_avoid) ∪
      (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2})
  have hB_col_cpt : IsCompact B_col := by
    have hcl1 : IsClosed (⋃ j : Fin mE, D.core ⁻¹' Set.range (E j).core) :=
      isClosed_iUnion_of_finite fun j =>
        ((isCompact_range (E j).core.continuous).isClosed).preimage D.core.continuous
    have hcl2 : IsClosed (D.core ⁻¹' Z_avoid) := hZ_fin.isClosed.preimage D.core.continuous
    have hcl3 : IsClosed (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}) :=
      (hDP_fin.image Prod.fst).isClosed
    exact ((hcl1.union hcl2).union hcl3).isCompact
  have hB_col_prop : ∀ x ∈ B_col, ‖x.1‖ < R ∧ x.1 ∉ K_fix := fun x hx => by
    rcases hx with (hxE | hxZ) | ⟨p, hp, rfl⟩
    · obtain ⟨j, y, hyEq⟩ := Set.mem_iUnion.mp hxE
      have h := hD_E_central j x y hyEq.symm; exact ⟨h.1, h.2.2⟩
    · exact hZ_central x hxZ
    · have h := hD_self_central p.1 p.2 hp.1 hp.2; exact ⟨h.1, h.2.2.1⟩
  let B_euc : Set (Euc 2) := Subtype.val '' B_col
  have hBeuc_cpt : IsCompact B_euc := hB_col_cpt.image continuous_subtype_val
  have hBeuc_disj : Disjoint K_fix B_euc := by
    rw [Set.disjoint_right]; rintro _ ⟨x, hx, rfl⟩ hmem; exact (hB_col_prop x hx).2 hmem
  obtain ⟨r_m, hr_m_pos, hr_m_lt, hr_m_le⟩ : ∃ r_m : ℝ, 0 < r_m ∧ r_m < R ∧ ∀ x ∈ B_col, ‖x.1‖ ≤ r_m := by
    by_cases hne : B_col.Nonempty
    · obtain ⟨xm, hxm, hmax⟩ := hB_col_cpt.exists_isMaxOn hne continuous_subtype_val.norm.continuousOn
      refine ⟨max (R / 4) ‖xm.1‖, lt_of_lt_of_le (by positivity) (le_max_left _ _),
        max_lt (by linarith) (hB_col_prop xm hxm).1, fun x hx => (hmax hx).trans (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨R / 4, by positivity, by linarith, fun x hx => (hne ▸ hx).elim⟩
  let r₁ : ℝ := (r_m + R) / 2
  let r₂ : ℝ := (r₁ + R) / 2
  let r₀ : ℝ := (r₂ + R) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt_r₀ : r₂ < r₀ := by dsimp [r₁, r₂, r₀]; linarith
  have hr₀_lt : r₀ < R := by dsimp [r₁, r₂, r₀]; linarith
  have hr₀_pos : 0 < r₀ := hr₁_pos.trans (hr₁_lt_r₂.trans hr₂_lt_r₀)
  -- Build smooth cutoff `χ` equal to `1` on a slight compact thickening `K_move ⊇ B_euc` and `0` on `V_fix ⊇ K_fix`!
  have hU_open : IsOpen (Metric.ball (0 : Euc 2) r₁ ∩ K_fixᶜ) :=
    Metric.isOpen_ball.inter hKfix_cpt.isClosed.isOpen_compl
  have hBeuc_sub_U : B_euc ⊆ Metric.ball (0 : Euc 2) r₁ ∩ K_fixᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt (hr_m_le x hx) (by dsimp [r₁]; linarith)),
      (hB_col_prop x hx).2⟩
  obtain ⟨δ_m, hδm_pos, hδm_sub⟩ := hBeuc_cpt.exists_thickening_subset_open hU_open hBeuc_sub_U
  let K_move : Set (Euc 2) := Metric.cthickening (δ_m / 2) B_euc
  have hKmove_cpt : IsCompact K_move := hBeuc_cpt.cthickening (δ_m / 2)
  have hKmove_sub_U : K_move ⊆ Metric.ball (0 : Euc 2) r₁ ∩ K_fixᶜ :=
    (Metric.cthickening_subset_thickening' (by positivity) (by linarith) B_euc).trans hδm_sub
  have hKmove_sub_cb : K_move ⊆ Metric.closedBall (0 : Euc 2) r₁ := fun u hu =>
    Metric.ball_subset_closedBall (hKmove_sub_U hu).1
  have hKfix_disj_move : Disjoint K_fix K_move :=
    Set.disjoint_right.mpr fun u hu hmem => (hKmove_sub_U hu).2 hmem
  have hU_move_open : IsOpen (Metric.thickening (δ_m / 2) B_euc) := Metric.isOpen_thickening
  have hB_sub_Umove : B_euc ⊆ Metric.thickening (δ_m / 2) B_euc :=
    Metric.self_subset_thickening (half_pos hδm_pos) B_euc
  have hUmove_sub_Kmove : Metric.thickening (δ_m / 2) B_euc ⊆ K_move :=
    Metric.thickening_subset_cthickening _ _
  obtain ⟨χ, V_fix, B_χ, hχ_cd, hV_open, hKfix_V, hV_disj_move, hBχ_pos,
      hχ_Icc, hχ_fd, hχ_one, hχ_zero_out, hχ_zero_V⟩ :=
    swarmW09C_smoothCutoff_avoid_compact hr₁_pos hr₁_lt_r₂ hKfix_cpt hKmove_cpt hKmove_sub_cb hKfix_disj_move
  -- 2. Compact complement `Col := ClosedD2 \ thickening (δ_m / 2) B_euc` avoids `E`, `Z_avoid`, and `DP(D)`.
  let Col : Set ClosedD2 := {x : ClosedD2 | x.1 ∉ Metric.thickening (δ_m / 2) B_euc}
  have hCol_cpt : IsCompact Col :=
    (hU_move_open.isClosed_compl.preimage continuous_subtype_val).isCompact
  have : CompactSpace Col := isCompact_iff_compactSpace.mp hCol_cpt
  have hCol_notB : ∀ x : Col, x.1 ∉ B_col := fun x hxB => x.2 (hB_sub_Umove ⟨x.1, hxB, rfl⟩)
  choose ε_colE hε_colE_pos hε_colE_spec using fun j : Fin mE =>
    p6b1_compact_compl_disjoint_of_c0_small
      (F₁ := fun zv : Col × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
      (F₂ := fun zv : ClosedD2 × Euc 2 => (E j).extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
      ((E j).contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      (isCompact_univ : IsCompact (Set.univ : Set (Col × ClosedD2)))
      (fun z _ hEq => by
        rw [p6b1_disc_extMap_core_eq, p6b1_disc_extMap_core_eq] at hEq
        exact hCol_notB z.1 (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, z.2, hEq.symm⟩))))
  obtain ⟨ε_colZ, hε_colZ_pos, hε_colZ_spec⟩ := p6b1_compact_avoid_closed_of_c0_small
    (F := fun zv : Col × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
    hZ_fin.isClosed
    (fun x hxZ => by rw [p6b1_disc_extMap_core_eq] at hxZ; exact hCol_notB x (Or.inl (Or.inr hxZ)))
  let K_outSelf : Set (ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧
      (p.1.1 ∉ Metric.thickening (δ_m / 2) B_euc ∨ p.2.1 ∉ Metric.thickening (δ_m / 2) B_euc)}
  have hK_outSelf_cpt : IsCompact K_outSelf :=
    ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm)).inter
      ((hU_move_open.isClosed_compl.preimage (continuous_subtype_val.comp continuous_fst)).union
        (hU_move_open.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd)))).isCompact
  obtain ⟨ε_colSelf, hε_colSelf_pos, hε_colSelf_spec⟩ := p6b1_compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (F₂ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hK_outSelf_cpt
    (fun z hz hEq => by
      rw [p6b1_disc_extMap_core_eq, p6b1_disc_extMap_core_eq] at hEq
      have hne : z.1 ≠ z.2 := fun h => by
        have hge := hz.1; rw [h, sub_self, norm_zero] at hge; linarith
      rcases hz.2 with h1 | h2
      · exact hCol_notB ⟨z.1, h1⟩ (Or.inr ⟨z, ⟨hne, hEq⟩, rfl⟩)
      · exact hCol_notB ⟨z.2, h2⟩ (Or.inr ⟨(z.2, z.1), ⟨hne.symm, hEq.symm⟩, rfl⟩))
  -- 3. `ClosedAvoid` on compact `CB_move := {x : ClosedD2 | ‖x.1‖ ≤ r₀ ∧ x.1 ∉ V_fix}`:
  let CB_move : Set ClosedD2 := {x : ClosedD2 | ‖x.1‖ ≤ r₀ ∧ x.1 ∉ V_fix}
  have hCB_cpt : IsCompact CB_move :=
    ((isClosed_le continuous_subtype_val.norm continuous_const).inter
      (hV_open.isClosed_compl.preimage continuous_subtype_val)).isCompact
  have : CompactSpace CB_move := isCompact_iff_compactSpace.mp hCB_cpt
  obtain ⟨ε_cl, hε_cl_pos, hε_cl_spec⟩ := p6b1_compact_avoid_closed_of_c0_small
    (F := fun zv : CB_move × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
    hCl_closed
    (fun x => by
      rw [p6b1_disc_extMap_core_eq]
      exact hCl_avoid x.1 (lt_of_le_of_lt x.2.1 hr₀_lt) (fun hf => x.2.2 (hKfix_V hf)))
  -- 4. Combine thresholds and pick Sard-transverse `c` on `K_move`:
  let ε_S_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_S
  obtain ⟨hε_S_all_pos, _, hε_S_all_le⟩ := p6b1_finset_fold_min (1 : ℝ) ε_S zero_lt_one hε_S_pos
  let ε_E_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_colE
  obtain ⟨hε_E_all_pos, _, hε_E_all_le⟩ := p6b1_finset_fold_min (1 : ℝ) ε_colE zero_lt_one hε_colE_pos
  let ε_all : ℝ :=
    min (min (min ε_d0 (1 / 4)) (min ε_self ε_S_all))
      (min (min ε_E_all ε_colZ) (min (min ε_inj ε_colSelf) ε_cl))
  have hε_all_pos : 0 < ε_all :=
    lt_min (lt_min (lt_min hε_d0_pos (by norm_num)) (lt_min hε_self_pos hε_S_all_pos))
      (lt_min (lt_min hε_E_all_pos hε_colZ_pos) (lt_min (lt_min hε_inj_pos hε_colSelf_pos) hε_cl_pos))
  let η : ℝ := min ε_all (ε_all / (B_χ + 1))
  have hη_pos : 0 < η := lt_min hε_all_pos (div_pos hε_all_pos (by linarith))
  have hKmove_D2 : ∀ u ∈ K_move, u ∈ ClosedD2 := fun u hu => by
    rw [ClosedD2, mem_closedBall_zero_iff]
    have h1 : ‖u‖ < r₁ := mem_ball_zero_iff.mp (hKmove_sub_U hu).1
    linarith [hr₁_lt_r₂, hr₂_lt_r₀, hr₀_lt, hR_le]
  obtain ⟨c, hc_lt, hc_tr, hc_avoid⟩ := exists_small_normal_shift_transverse_and_avoiding
    D.contMDiff_extMap hKmove_cpt
    (fun u hu => hD_bij (⟨u, hKmove_D2 u hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
    (m := mE) (V := fun _ => OpenD2) (surf := fun j => discCoreMap4D (E j))
    (fun _ => Metric.isOpen_ball)
    (fun j => ((E j).contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn)
    hZ_fin hη_pos
  let φ : Euc 2 → Euc 2 := fun u => χ u • c
  have hφ_cd : ContDiff ℝ ∞ φ := hχ_cd.smul contDiff_const
  have hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0 := fun u hu => by
    dsimp only [φ]; rw [hχ_zero_out u (by linarith), zero_smul]
  have hφ_norm : ∀ u : Euc 2, ‖φ u‖ < ε_all := fun u => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_Icc u).1]
    have hc1 : ‖c‖ < ε_all := lt_of_lt_of_le hc_lt (min_le_left _ _)
    nlinarith [(hχ_Icc u).2, norm_nonneg c]
  have hφ_fd : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ < ε_all := fun u => by
    have h1 := p6b1_fderiv_smul_const_norm_le hχ_cd c u
    have hc2 : ‖c‖ < ε_all / (B_χ + 1) := lt_of_lt_of_le hc_lt (min_le_right _ _)
    have hB1 : 0 < B_χ + 1 := by linarith
    calc ‖fderiv ℝ φ u‖ ≤ ‖fderiv ℝ χ u‖ * ‖c‖ := h1
      _ ≤ B_χ * ‖c‖ := mul_le_mul_of_nonneg_right (hχ_fd u) (norm_nonneg c)
      _ ≤ (B_χ + 1) * ‖c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c)
      _ < (B_χ + 1) * (ε_all / (B_χ + 1)) := mul_lt_mul_of_pos_left hc2 hB1
      _ = ε_all := mul_div_cancel₀ _ hB1.ne'
  have hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u =>
    (hφ_norm u).le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_core := collarShearDisc_core_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_map := collarShearDisc_discCoreMap4D_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_sub := collarShearDisc_range_subset D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_E_mem : ∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
      x.1 ∈ Metric.thickening (δ_m / 2) B_euc ∧ ‖y.1‖ < 1 := by
    intro j x y hEq
    constructor
    · by_contra hnot
      have hEq' : D.extMap (euc2ProdToEuc4 (x.1, φ x.1)) = (E j).extMap (euc2ProdToEuc4 (y.1, 0)) := by
        rw [← hD'_core x, hEq, p6b1_disc_extMap_core_eq]
      exact hε_colE_spec j (⟨x, hnot⟩, y) (Set.mem_univ _) (φ x.1) 0
        (lt_of_lt_of_le (hφ_norm x.1) (((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans (hε_E_all_le j)))
        (by simp [hε_colE_pos j]) hEq'
    · by_contra hge
      have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
      let q_att : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      exact Set.disjoint_left.mp ((hD_bdy_E j).mono_left hD'_sub)
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ ⟨q_att, (hEq.trans ((E j).agrees_boundary q_att)).symm⟩
  refine ⟨D', V_fix, hV_open, hKfix_V, hD'_sub,
    fun p hp => collarShearDisc_framing_eq_of_norm_ge D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij p hp,
    fun u hu => by rw [hD'_map]; dsimp only [φ]; rw [hχ_zero_V u hu, zero_smul]; rfl,
    fun x hx => by rw [hD'_core x]; dsimp only [φ]; rw [hχ_zero_V x.1 hx, zero_smul, p6b1_disc_extMap_core_eq],
    fun x => by
      rw [hD'_core x]
      exact hε_d0_spec x (φ x.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))),
    collarShearDisc_bijective_fderiv D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hne hEq
    have hsep : δ_inj ≤ ‖x.1 - y.1‖ := by
      by_contra hlt; push Not at hlt
      rw [hD'_core x, hD'_core y] at hEq
      exact hinj φ hφ_cd
        (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
        (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
        x y hlt hne hEq
    rw [hD'_core x, hD'_core y] at hEq
    have hx_th : x.1 ∈ Metric.thickening (δ_m / 2) B_euc := by
      by_contra hnot
      exact hε_colSelf_spec (x, y) ⟨hsep, Or.inl hnot⟩ (φ x.1) (φ y.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
        (lt_of_lt_of_le (hφ_norm y.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
        hEq
    have hy_th : y.1 ∈ Metric.thickening (δ_m / 2) B_euc := by
      by_contra hnot
      exact hε_colSelf_spec (x, y) ⟨hsep, Or.inr hnot⟩ (φ x.1) (φ y.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
        (lt_of_lt_of_le (hφ_norm y.1) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
        hEq
    have hxU := hKmove_sub_U (hUmove_sub_Kmove hx_th)
    have hyU := hKmove_sub_U (hUmove_sub_Kmove hy_th)
    exact ⟨(mem_ball_zero_iff.mp hxU.1).trans (hr₁_lt_r₂.trans (hr₂_lt_r₀.trans hr₀_lt)),
      (mem_ball_zero_iff.mp hyU.1).trans (hr₁_lt_r₂.trans (hr₂_lt_r₀.trans hr₀_lt)), hxU.2, hyU.2⟩
  · intro j x y hEq
    obtain ⟨hx_th, hy_lt⟩ := hD'_E_mem j x y hEq
    have hxU := hKmove_sub_U (hUmove_sub_Kmove hx_th)
    exact ⟨(mem_ball_zero_iff.mp hxU.1).trans (hr₁_lt_r₂.trans (hr₂_lt_r₀.trans hr₀_lt)), hy_lt, hxU.2⟩
  · intro x hxR hxK
    by_cases hV : x.1 ∈ V_fix
    · rw [hD'_core x]; dsimp only [φ]; rw [hχ_zero_V x.1 hV, zero_smul, p6b1_disc_extMap_core_eq]
      exact hCl_avoid x hxR hxK
    · by_cases hle : ‖x.1‖ ≤ r₀
      · rw [hD'_core x]
        exact hε_cl_spec ⟨x, hle, hV⟩ (φ x.1)
          (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      · push Not at hle
        rw [hD'_core x, hφ_supp x.1 hle, p6b1_disc_extMap_core_eq]
        exact hCl_avoid x hxR hxK
  · rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxZ
    rw [hD'_core x] at hxZ
    by_cases hth : x.1 ∈ Metric.thickening (δ_m / 2) B_euc
    · have h1 : χ x.1 = 1 := hχ_one x.1 (hUmove_sub_Kmove hth)
      simp only [φ, h1, one_smul] at hxZ
      exact hc_avoid x.1 (hUmove_sub_Kmove hth) hxZ
    · exact hε_colZ_spec ⟨x, hth⟩ (φ x.1)
        (lt_of_lt_of_le (hφ_norm x.1) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hxZ
  · exact hstab_self hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
      ⟨lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
       lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  · intro l
    exact hstab_S l hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd fun u _ =>
      ⟨lt_of_lt_of_le (hφ_norm u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_S_all_le l)),
       lt_of_lt_of_le (hφ_fd u) (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_S_all_le l))⟩
  · intro j x y hEq
    obtain ⟨hx_th, hy_lt⟩ := hD'_E_mem j x y hEq
    have hnhds : discCoreMap4D D' =ᶠ[𝓝 x.1] fun w => D.extMap (euc2ProdToEuc4 (w, c)) := by
      filter_upwards [hU_move_open.mem_nhds hx_th] with w hw
      rw [hD'_map]; dsimp only [φ]; rw [hχ_one w (hUmove_sub_Kmove hw), one_smul]
    have hEq_map : discCoreMap4D D' x.1 = discCoreMap4D (E j) y.1 := by
      rw [hD'_map]; dsimp only; rw [← hD'_core x, hEq, discCoreMap4D, p6b1_disc_extMap_core_eq]
    have hEq_c : D.extMap (euc2ProdToEuc4 (x.1, c)) = discCoreMap4D (E j) y.1 :=
      (hnhds.self_of_nhds).symm.trans hEq_map
    have htr_c := hc_tr j x.1 (hUmove_sub_Kmove hx_th) y.1 (mem_ball_zero_iff.mpr hy_lt) hEq_c
    rw [manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_map]
    intro _
    let e := chartAt Euc4 (discCoreMap4D D' x.1)
    have he_eq : e = chartAt Euc4 (D.extMap (euc2ProdToEuc4 (x.1, c))) :=
      congrArg (chartAt Euc4) hnhds.self_of_nhds
    change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D D') x.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (E j)) y.1).toLinearMap = ⊤
    rw [(hnhds.fun_comp e).fderiv_eq, he_eq]
    exact htr_c

set_option maxHeartbeats 1600000 in
/-- **Fixed-Set-Preserving Bad-Self-DP Elimination (`swarmW09C_disc_eliminate_bad_self_dp_fixCompact`)**:
Given a regular self-transverse disc `D` already transverse to finite `E j` and `S l`, with all
self-dp and `E j` hits strictly inside `ball 0 R \ K_fix`, eliminates every self-triple point and
every self-double point landing on any `E j` or `S l`, while keeping an open neighborhood `V_fix ⊇ K_fix`
and `{R ≤ ‖p.1‖}` fixed verbatim! -/
theorem swarmW09C_disc_eliminate_bad_self_dp_fixCompact
    (orient : SmoothOrientation4D M)
    {K K_S : Set M} {b : FramedDiskBoundary M K}
    {mS mE : ℕ} (S : Fin mS → CInfFramedSphere M K_S)
    {KE : Fin mE → Set M} {bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j)}
    (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (D : CInfFramedDisc b)
    {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1)
    {K_fix : Set (Euc 2)} (hKfix_cpt : IsCompact K_fix)
    (hS_bdy : ∀ l : Fin mS, Disjoint (Set.range (S l).framing) (Set.range b.map))
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix)
    (hD_E_central : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y →
      ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix)
    (hD_bdy_E : ∀ j : Fin mE, Disjoint (Set.range D.framing) (Set.range (bE j).map))
    {ClosedAvoid : Set M} (hCl_closed : IsClosed ClosedAvoid)
    (hCl_avoid : ∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D.core x ∉ ClosedAvoid)
    (hdisj_Z : Disjoint (Set.range D.core) Z_avoid)
    (htransv_self : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (htransv_S : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D.core x = (S l).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    (htransv_E : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) x.1 y.1 ≠ 0)
    {ε_dist : ℝ} (hε_dist : 0 < ε_dist) :
    ∃ (D' : CInfFramedDisc b) (V_fix : Set (Euc 2)),
      IsOpen V_fix ∧ K_fix ⊆ V_fix ∧
      Set.range D'.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = D.framing p) ∧
      (∀ u ∈ V_fix, discCoreMap4D D' u = discCoreMap4D D u) ∧
      (∀ x : ClosedD2, x.1 ∈ V_fix → D'.core x = D.core x) ∧
      (∀ x : ClosedD2, dist (D'.core x) (D.core x) < ε_dist) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D'.core x ∉ ClosedAvoid) ∧
      Disjoint (Set.range D'.core) Z_avoid ∧
      (∃ e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e_self p).1.1.1 (e_self p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1) ∧
      (∀ l : Fin mS, ∃ e_S : {p : ClosedD2 × SphereS2 | D.core p.1 = (S l).core p.2} ≃
          {p : ClosedD2 × SphereS2 | D'.core p.1 = (S l).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D (S l) (e_S p).1.2)
            (e_S p).1.1.1 (sphereLocalCoord4D (e_S p).1.2) =
          manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) p.1.2)
            p.1.1.1 (sphereLocalCoord4D p.1.2)) ∧
      (∀ j : Fin mE, ∃ e_E : {p : ClosedD2 × ClosedD2 | D.core p.1 = (E j).core p.2} ≃
          {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E j).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) (e_E p).1.1.1 (e_E p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) p.1.1.1 p.1.2.1) ∧
      (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
      (∀ (l : Fin mS) (x₁ x₂ : ClosedD2) (y : SphereS2), x₁ ≠ x₂ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (S l).core y) ∧
      (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let isBad (Dc : CInfFramedDisc b) (p : ClosedD2 × ClosedD2) : Prop :=
    (p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2) ∧
      ((∃ x₃ : ClosedD2, x₃ ≠ p.1 ∧ x₃ ≠ p.2 ∧ Dc.core p.1 = Dc.core x₃) ∨
       (∃ (l : Fin mS) (y : SphereS2), Dc.core p.1 = (S l).core y) ∨
       (∃ (j : Fin mE) (y : ClosedD2), Dc.core p.1 = (E j).core y))
  have hmain : ∀ (k : ℕ) (Dc : CInfFramedDisc b) (ε_d : ℝ), 0 < ε_d →
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Dc.extMap (handleToEuc4 p)) ∘ Dc.extMap) (handleToEuc4 p))) →
      (∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix) →
      (∀ (j : Fin mE) (x y : ClosedD2), Dc.core x = (E j).core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix) →
      (∀ j : Fin mE, Disjoint (Set.range Dc.framing) (Set.range (bE j).map)) →
      (∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → Dc.core x ∉ ClosedAvoid) →
      Disjoint (Set.range Dc.core) Z_avoid →
      (∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) x.1 y.1 ≠ 0) →
      (∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), Dc.core x = (S l).core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (sphereLocalCoreMap4D (S l) y)
          x.1 (sphereLocalCoord4D y) ≠ 0) →
      (∀ (j : Fin mE) (x y : ClosedD2), Dc.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (E j)) x.1 y.1 ≠ 0) →
      ∀ (hBad_fin : {p | isBad Dc p}.Finite), hBad_fin.toFinset.card ≤ k →
      ∃ (D' : CInfFramedDisc b) (V_fix : Set (Euc 2)),
        IsOpen V_fix ∧ K_fix ⊆ V_fix ∧
        Set.range D'.framing ⊆ Set.range Dc.framing ∧
        (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = Dc.framing p) ∧
        (∀ u ∈ V_fix, discCoreMap4D D' u = discCoreMap4D Dc u) ∧
        (∀ x : ClosedD2, x.1 ∈ V_fix → D'.core x = Dc.core x) ∧
        (∀ x : ClosedD2, dist (D'.core x) (Dc.core x) < ε_d) ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
        (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
          ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix) ∧
        (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
          ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧ x.1 ∉ K_fix) ∧
        (∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D'.core x ∉ ClosedAvoid) ∧
        Disjoint (Set.range D'.core) Z_avoid ∧
        (∃ e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e_self p).1.1.1 (e_self p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) p.1.1.1 p.1.2.1) ∧
        (∀ l : Fin mS, ∃ e_S : {p : ClosedD2 × SphereS2 | Dc.core p.1 = (S l).core p.2} ≃
            {p : ClosedD2 × SphereS2 | D'.core p.1 = (S l).core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D (S l) (e_S p).1.2)
              (e_S p).1.1.1 (sphereLocalCoord4D (e_S p).1.2) =
            manifoldTransverseSign4D orient (discCoreMap4D Dc) (sphereLocalCoreMap4D (S l) p.1.2)
              p.1.1.1 (sphereLocalCoord4D p.1.2)) ∧
        (∀ j : Fin mE, ∃ e_E : {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (E j).core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E j).core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) (e_E p).1.1.1 (e_E p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (E j)) p.1.1.1 p.1.2.1) ∧
        (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
        (∀ (l : Fin mS) (x₁ x₂ : ClosedD2) (y : SphereS2), x₁ ≠ x₂ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (S l).core y) ∧
        (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) := by
    intro k
    induction k with
    | zero =>
      intro Dc ε_d hε_d hDc_bij hDc_sc hDc_Ec _ hDc_cl hDc_Z hDc_self hDc_S hDc_E hBad_fin hcard
      have hemp : hBad_fin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hnoBad : ∀ p, ¬ isBad Dc p := fun p hp => by
        have : p ∈ hBad_fin.toFinset := hBad_fin.mem_toFinset.mpr hp
        rw [hemp] at this; exact Finset.notMem_empty p this
      exact ⟨Dc, Set.univ, isOpen_univ, Set.subset_univ _, Set.Subset.rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun x => by rw [dist_self]; exact hε_d,
        hDc_bij, hDc_sc, hDc_Ec, hDc_cl, hDc_Z,
        ⟨Equiv.refl _, fun _ => rfl⟩, fun _ => ⟨Equiv.refl _, fun _ => rfl⟩,
        fun _ => ⟨Equiv.refl _, fun _ => rfl⟩,
        fun x₁ x₂ x₃ h12 h13 h23 hEq12 hEq13 => hnoBad (x₁, x₂) ⟨⟨h12, hEq12⟩, Or.inl ⟨x₃, h13.symm, h23.symm, hEq13⟩⟩,
        fun l x₁ x₂ y h12 hEq12 hEqS => hnoBad (x₁, x₂) ⟨⟨h12, hEq12⟩, Or.inr (Or.inl ⟨l, y, hEqS⟩)⟩,
        fun j x₁ x₂ y h12 hEq12 hEqE => hnoBad (x₁, x₂) ⟨⟨h12, hEq12⟩, Or.inr (Or.inr ⟨j, y, hEqE⟩)⟩⟩
    | succ k ih =>
      intro Dc ε_d hε_d hDc_bij hDc_sc hDc_Ec hDc_bdyE hDc_cl hDc_Z hDc_self hDc_S hDc_E hBad_fin hcard
      by_cases hemp : hBad_fin.toFinset = ∅
      · exact ih Dc ε_d hε_d hDc_bij hDc_sc hDc_Ec hDc_bdyE hDc_cl hDc_Z hDc_self hDc_S hDc_E hBad_fin
          (by rw [hemp]; simp)
      · obtain ⟨p₀, hp₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hp₀_bad : isBad Dc p₀ := hBad_fin.mem_toFinset.mp hp₀_mem
        have hDc_open : ∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 :=
          fun x y hne hEq => ⟨(hDc_sc x y hne hEq).1.trans_le hR_le, (hDc_sc x y hne hEq).2.1.trans_le hR_le⟩
        obtain ⟨hDP_fin, ε_self, hε_self_pos, hstab_self⟩ :=
          p6b1_collar_stability_self orient Dc hDc_bij hDc_open hDc_self
        choose hS_fin ε_S hε_S_pos hstab_S using fun l : Fin mS =>
          p6b1_collar_stability_sphere orient Dc hDc_bij (S l) (hS_bdy l) (hDc_S l)
        choose hE_fin ε_E hε_E_pos hstab_E using fun j : Fin mE =>
          p6b1_collar_stability_disc orient Dc hDc_bij (E j)
            (fun x y hEq => ⟨(hDc_Ec j x y hEq).1.trans_le hR_le, (hDc_Ec j x y hEq).2.1⟩) (hDc_E j)
        obtain ⟨ε_Z, hε_Z_pos, hε_Z_spec⟩ := p6b1_compact_avoid_closed_of_c0_small
          (F := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
          (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
          hZ_fin.isClosed
          (fun x hxZ => Set.disjoint_left.mp hDc_Z ⟨x, p6b1_disc_extMap_core_eq Dc x⟩ hxZ)
        obtain ⟨ε_d0, hε_d0_pos, hε_d0_spec⟩ := p6b1_compact_dist_small_of_c0_small Dc (half_pos hε_d)
        -- Isolate `p₀.1.1` inside a tiny ball `closedBall p₀.1.1 r ⊂ ball 0 R \ K_fix` avoiding all other `DP(Dc)` & hits:
        let F_other : Set (Euc 2) :=
          (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2 ∧ p.1 ≠ p₀.1}) ∪
          (Prod.snd '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2 ∧ p.2 ≠ p₀.1}) ∪
          (⋃ j : Fin mE, Subtype.val '' (Prod.fst '' {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (E j).core p.2 ∧ p.1 ≠ p₀.1})) ∪
          (⋃ l : Fin mS, Subtype.val '' (Prod.fst '' {p : ClosedD2 × SphereS2 | Dc.core p.1 = (S l).core p.2 ∧ p.1 ≠ p₀.1}))
        have hFoth_fin : F_other.Finite := by
          have h1 : (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2 ∧ p.1 ≠ p₀.1}).Finite :=
            (hDP_fin.subset fun p hp => ⟨hp.1, hp.2.1⟩).image Prod.fst
          have h2 : (Prod.snd '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2 ∧ p.2 ≠ p₀.1}).Finite :=
            (hDP_fin.subset fun p hp => ⟨hp.1, hp.2.1⟩).image Prod.snd
          have h3 : (⋃ j : Fin mE, Subtype.val '' (Prod.fst '' {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (E j).core p.2 ∧ p.1 ≠ p₀.1})).Finite :=
            Set.finite_iUnion fun j => ((hE_fin j).subset fun p hp => hp.1).image Prod.fst |>.image Subtype.val
          have h4 : (⋃ l : Fin mS, Subtype.val '' (Prod.fst '' {p : ClosedD2 × SphereS2 | Dc.core p.1 = (S l).core p.2 ∧ p.1 ≠ p₀.1})).Finite :=
            Set.finite_iUnion fun l => ((hS_fin l).subset fun p hp => hp.1).image Prod.fst |>.image Subtype.val
          exact (((h1.image Subtype.val).union (h2.image Subtype.val)).union h3).union h4 |>.subset (by
            rintro u (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | hE') | hS')
            · exact Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))
            · exact Or.inl (Or.inr hE')
            · exact Or.inr hS')
        have hFoth_closed : IsClosed (K_fix ∪ F_other) := hKfix_cpt.isClosed.union hFoth_fin.isClosed
        have hp₀_ltR : ‖p₀.1.1‖ < R := (hDc_sc p₀.1 p₀.2 hp₀_bad.1.1 hp₀_bad.1.2).1
        have hp₀_notK : p₀.1.1 ∉ K_fix := (hDc_sc p₀.1 p₀.2 hp₀_bad.1.1 hp₀_bad.1.2).2.2.1
        have hp₀_notF : p₀.1.1 ∉ F_other := by
          rintro (((⟨p, hp, hEq⟩ | ⟨p, hp, hEq⟩) | hE') | hS')
          · exact hp.2.2 (Subtype.ext hEq.symm)
          · exact hp.2.2 (Subtype.ext hEq.symm)
          · rcases mem_iUnion.mp hE' with ⟨j, _, ⟨p, hp, rfl⟩, hEq⟩
            exact hp.2 (Subtype.ext hEq.symm)
          · rcases mem_iUnion.mp hS' with ⟨l, _, ⟨p, hp, rfl⟩, hEq⟩
            exact hp.2 (Subtype.ext hEq.symm)
        have hU0_open : IsOpen (Metric.ball (0 : Euc 2) R ∩ (K_fix ∪ F_other)ᶜ) :=
          Metric.isOpen_ball.inter hFoth_closed.isOpen_compl
        obtain ⟨r_sep, hr_sep_pos, hr_sep_sub⟩ := Metric.isOpen_iff.mp hU0_open p₀.1.1
          ⟨mem_ball_zero_iff.mpr hp₀_ltR, fun h => h.elim hp₀_notK hp₀_notF⟩
        obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj Dc hDc_bij
        let r : ℝ := min (r_sep / 3) (δ_inj / 4)
        have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
        have h2r_sub : Metric.closedBall p₀.1.1 (2 * r) ⊆ Metric.ball (0 : Euc 2) R ∩ (K_fix ∪ F_other)ᶜ := by
          intro u hu
          have h1 : dist u p₀.1.1 < r_sep :=
            lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (by
              have : r ≤ r_sep / 3 := min_le_left _ _; linarith)
          exact hr_sep_sub (Metric.mem_ball.mpr h1)
        let r₀ : ℝ := max (R / 2) (‖p₀.1.1‖ + r)
        have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
        have hr₀_lt : r₀ < R := max_lt (by linarith) (by
          have hmem : p₀.1.1 + r • (if ‖p₀.1.1‖ = 0 then WithLp.toLp 2 ![1, 0] else ‖p₀.1.1‖⁻¹ • p₀.1.1) ∈
              Metric.closedBall p₀.1.1 (2 * r) := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
            split_ifs with h0
            · have h1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
                have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by rw [norm_sq_toLp2]; ring
                nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]
              rw [h1, mul_one]; linarith
            · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)),
                inv_mul_cancel₀ h0, mul_one]; linarith
          have hlt := mem_ball_zero_iff.mp (h2r_sub hmem).1
          by_cases h0 : ‖p₀.1.1‖ = 0
          · rw [h0, zero_add]; have : r ≤ r_sep / 3 := min_le_left _ _
            have h0lt := mem_ball_zero_iff.mp (h2r_sub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm, sub_self, norm_zero]; linarith))).1
            have := mem_ball_zero_iff.mp (h2r_sub hmem).1
            rw [h0] at h0lt
            have h2 : ‖p₀.1.1 + r • (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = r := by
              have hp0z : p₀.1.1 = 0 := norm_eq_zero.mp h0
              rw [hp0z, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
              have h1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
                have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by rw [norm_sq_toLp2]; ring
                nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]
              rw [h1, mul_one]
            simpa [h0, h2] using hlt
          · have h2 : ‖p₀.1.1 + r • (‖p₀.1.1‖⁻¹ • p₀.1.1)‖ = ‖p₀.1.1‖ + r := by
              have hpos : 0 < ‖p₀.1.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
              have hfact : p₀.1.1 + r • (‖p₀.1.1‖⁻¹ • p₀.1.1) = (1 + r * ‖p₀.1.1‖⁻¹) • p₀.1.1 := by
                rw [smul_smul, add_smul, one_smul]
              rw [hfact, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
              field_simp [h0]; ring
            simpa [h0, h2] using hlt)
        -- Open neighborhood `V_step := (closedBall p₀.1.1 r)ᶜ ⊇ K_fix` fixed verbatim by this step!
        let V_step : Set (Euc 2) := (Metric.closedBall p₀.1.1 r)ᶜ
        have hVstep_open : IsOpen V_step := Metric.isClosed_closedBall.isOpen_compl
        have hKfix_Vstep : K_fix ⊆ V_step := fun u hu hmem =>
          (h2r_sub (Metric.closedBall_subset_closedBall (by linarith) hmem)).2 (Or.inl hu)
        -- Finite set `Z_bad_img` of ALL current `DP(Dc)`, `Dc ∩ E j`, `Dc ∩ S l` image points!
        let Z_bad_img : Set M :=
          (fun p : ClosedD2 × ClosedD2 => Dc.core p.1) '' {p | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2} ∪
          (⋃ j : Fin mE, (fun p : ClosedD2 × ClosedD2 => Dc.core p.1) '' {p | Dc.core p.1 = (E j).core p.2}) ∪
          (⋃ l : Fin mS, (fun p : ClosedD2 × SphereS2 => Dc.core p.1) '' {p | Dc.core p.1 = (S l).core p.2})
        have hZbad_fin : Z_bad_img.Finite :=
          ((hDP_fin.image _).union (Set.finite_iUnion fun j => (hE_fin j).image _)).union
            (Set.finite_iUnion fun l => (hS_fin l).image _)
        -- Compactness margins for `ClosedAvoid`, outside-`ball p₀.1.1 (r/2)` self-dp, `E`, `S`:
        let CB_ball : Set ClosedD2 := {x : ClosedD2 | ‖x.1 - p₀.1.1‖ ≤ r}
        have hCB_cpt : IsCompact CB_ball :=
          (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact
        have : CompactSpace CB_ball := isCompact_iff_compactSpace.mp hCB_cpt
        obtain ⟨ε_cl, hε_cl_pos, hε_cl_spec⟩ := p6b1_compact_avoid_closed_of_c0_small
          (F := fun zv : CB_ball × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
          (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
            (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
          hCl_closed
          (fun x => by
            rw [p6b1_disc_extMap_core_eq]
            have hmem := h2r_sub (Metric.closedBall_subset_closedBall (by linarith)
              (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using x.2)))
            exact hDc_cl x.1 (mem_ball_zero_iff.mp hmem.1) (fun hk => hmem.2 (Or.inl hk)))
        -- For every `(x₁, x₂) ∈ DP(Dc)` with `x₁ ≠ p₀.1` and `x₂ ≠ p₀.1`, neither lies in `closedBall p₀.1.1 r`,
        -- so `Dc'` fixes both! For `(p₀.1, y)` (and `(y, p₀.1)`), `y ∉ closedBall p₀.1.1 (2*r)`, so `Dc'` fixes `y`!
        -- Also keep `Dc'(closedBall p₀.1.1 r \ ball p₀.1.1 (r/2))` disjoint from `Dc(ClosedD2 \ ball p₀.1.1 (3/2*r))`, `E j`, `S l`:
        let Ann : Set ClosedD2 := {x : ClosedD2 | r / 2 ≤ ‖x.1 - p₀.1.1‖ ∧ ‖x.1 - p₀.1.1‖ ≤ r}
        have hAnn_cpt : IsCompact Ann :=
          ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
            (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)).isCompact
        have hAnn_ne_p0 : ∀ x ∈ Ann, x ≠ p₀.1 := fun x hx hEq => by
          have := hx.1; rw [hEq, sub_self, norm_zero] at this; linarith
        have hAnn_notF : ∀ x ∈ Ann, x.1 ∉ F_other := fun x hx =>
          fun hf => (h2r_sub (Metric.closedBall_subset_closedBall (by linarith)
            (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hx.2)))).2 (Or.inr hf)
        let OutB : Set ClosedD2 := {y : ClosedD2 | r < ‖y.1 - p₀.1.1‖}
        let OutB_cl : Set ClosedD2 := {y : ClosedD2 | r ≤ ‖y.1 - p₀.1.1‖}
        have hOutBcl_cpt : IsCompact OutB_cl :=
          (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact
        obtain ⟨ε_annSelf, hε_annSelf_pos, hε_annSelf_spec⟩ := p6b1_compact_compl_disjoint_of_c0_small
          (F₁ := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
          (F₂ := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
          (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
          (Dc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
          (hAnn_cpt.prod hOutBcl_cpt)
          (fun z ⟨hz1, hz2⟩ hEq => by
            rw [p6b1_disc_extMap_core_eq, p6b1_disc_extMap_core_eq] at hEq
            by_cases hne : z.1 = z.2
            · -- Wait: `z.1 ∈ Ann` can have `‖z.1 - p₀.1‖ = r = ‖z.2 - p₀.1‖` so `z.1 = z.2` is possible!
              -- Handled by using `δ_inj ≤ ‖z.1 - z.2‖` instead!
              sorry
            · exact hAnn_notF z.1 hz1 (Or.inl (Or.inl (Or.inl ⟨(z.1, z.2), ⟨hne, hEq, hAnn_ne_p0 z.1 hz1⟩, rfl⟩))))
        sorry
  sorry

end FixedSetShearEngines

end Poincare4DModern.Core
