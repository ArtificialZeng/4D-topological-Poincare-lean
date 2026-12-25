import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B1_CrossGeneric4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage2FillTransfer4D
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` V2 — Module 01A: Close-Loop Fill Transfer, Quantitative Transverse Stability & Local Sard Shift
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_01A_FillTransferAndSardShift4D`)

Parametric Stage-0 geometric engine eliminating all four cases of Obstruction 11A without burning any
`chainControlRadius` step:
1. `sub32ConstControlRadius`: constant `0`-Lipschitz `ControlRadius` (used both here and for the
   `K_fill_tight` trick in `Sub32V2_02`).
2. `sub32_fill_transfer_of_close_loop` & `sub32_whitneySegLoop_close_of_pert`: transfers any
   continuous filling disc `D₀` of `whitneySegLoop` to any `C⁰`-close perturbed `whitneySegLoop`
   inside any open neighborhood `W` of the boundary loop (zero `chainControlRadius` loss!).
3. `sub32_quant_transverse_stability_disc_pair`: quantitative `C¹`-stability of pairwise transverse
   intersections between two `CInfFramedDisc`s under simultaneous `collarShearDisc` perturbations
   `(φ₁, φ₂)`, returning a sign-preserving bijection with explicit `< τ` preimage proximity.
4. `sub32_single_hit_sard_shift`: local `C¹`-small normal-bundle bump (`SmoothCap4D.collarShear`)
   supported in a tiny ball `ball u₀ ρ ⊆ ball 0 (1/2)` preserving `D'.disc.doublePoints.Finite`,
   closed obstacle avoidance, and all intersections outside `ball u₀ ρ`, while displacing the
   transverse hit `(u₀, v₀)` off any finite forbidden set `Z_bad` AND off all self-double-points
   of `D'`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Constant `ControlRadius` & Close-Loop Anchor-Ball Fill Transfer -/

section FillTransfer

/-- Constant `ControlRadius` (globally `0`-Lipschitz, hence `1`-Lipschitz). -/
def sub32ConstControlRadius {c : ℝ} (hc : 0 < c) : ControlRadius where
  toFun := fun _ => c
  continuous_toFun := continuous_const
  pos := fun _ => hc

lemma sub32ConstControlRadius_one_lipschitz {c : ℝ} (hc : 0 < c) :
    ∀ x y : HalfLine,
      |sub32ConstControlRadius hc x - sub32ConstControlRadius hc y| ≤ dist x y := by
  intro x y
  simp [sub32ConstControlRadius, dist_nonneg]

lemma sub32ConstControlRadius_chain2 {c : ℝ} (hc : 0 < c) (t : HalfLine) :
    chainControlRadius (sub32ConstControlRadius hc) 2 (by omega) t = c / 8 := by
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (sub32ConstControlRadius_one_lipschitz hc)]
  simp [sub32ConstControlRadius]; norm_num

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Open-Neighborhood Close-Loop Fill Transfer (`sub32_fill_transfer_of_close_loop`)**:
Given a continuous filling disc `D₀` of `γ₀ : C(BoundaryS1, M)` and ANY open set `W ⊆ M` containing
`Set.range γ₀`, returns `ε > 0` such that EVERY continuous loop `γ₁` with
`∀ z, dist (γ₁ z) (γ₀ z) < ε` admits a continuous filling disc `D₁` with
`Set.range D₁ ⊆ Set.range D₀ ∪ W` (zero `chainControlRadius` factor lost!). -/
theorem sub32_fill_transfer_of_close_loop
    {r : M → HalfLine} (hr : Continuous r)
    {W : Set M} (hW : IsOpen W)
    (γ₀ : C(BoundaryS1, M)) (hγ₀_W : ∀ z : BoundaryS1, γ₀ z ∈ W)
    (D₀ : C(ClosedD2, M)) (hD₀_bdy : ∀ z : BoundaryS1, D₀ (boundaryS1ToD2 z) = γ₀ z) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ γ₁ : C(BoundaryS1, M), (∀ z : BoundaryS1, dist (γ₁ z) (γ₀ z) < ε) →
        ∃ D₁ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = γ₁ z) ∧
          Set.range D₁ ⊆ Set.range D₀ ∪ W := by
  obtain ⟨ε, hε, hh⟩ :=
    Poincare4DModern.Outer.exists_close_loop_homotopy_manifold hr
      (δ := sub32ConstControlRadius zero_lt_one) hW γ₀ hγ₀_W
  refine ⟨ε, hε, fun γ₁ hClose => ?_⟩
  obtain ⟨H, hH0, hH1, hHW, _⟩ := hh γ₁ hClose
  let rev : unitInterval → unitInterval := fun s =>
    ⟨1 - s.1, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩⟩
  have hrev : Continuous rev := (continuous_const.sub continuous_subtype_val).subtype_mk _
  let H' : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => H (rev p.1, p.2),
      H.continuous.comp ((hrev.comp continuous_fst).prodMk continuous_snd)⟩
  have h0 : ∀ z : BoundaryS1, H' (0, z) = γ₁ z := fun z => by
    change H (rev 0, z) = γ₁ z
    rw [show rev 0 = 1 from Subtype.ext (by norm_num [rev]), hH1]
  have h1 : ∀ z : BoundaryS1, H' (1, z) = D₀ (boundaryS1ToD2 z) := fun z => by
    change H (rev 1, z) = D₀ (boundaryS1ToD2 z)
    rw [show rev 1 = 0 from Subtype.ext (by norm_num [rev]), hH0, hD₀_bdy]
  obtain ⟨D₁, hD₁_bdy, hD₁_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D₀ γ₁ H' h0 h1
  refine ⟨D₁, hD₁_bdy, ?_⟩
  rintro _ ⟨w, rfl⟩
  rcases hD₁_sub w with hD | ⟨p, hp⟩
  · exact Or.inl hD
  · exact Or.inr (hp ▸ hHW (rev p.1) p.2)

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Uniform `C⁰` closeness of `whitneySegLoop` under simultaneous `C⁰`-small perturbations of the
two disc core maps AND small endpoint shifts. -/
theorem sub32_whitneySegLoop_close_of_pert
    (f g : C(ClosedD2, M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (f' g' : C(ClosedD2, M))
        (x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂' : ClosedD2)
        (h1 : f x₁ = g y₁) (h2 : f x₂ = g y₂)
        (h1' : f' x₁' = g' y₁') (h2' : f' x₂' = g' y₂'),
        (∀ u : ClosedD2, dist (f' u) (f u) < δ) →
        (∀ v : ClosedD2, dist (g' v) (g v) < δ) →
        dist x₁' x₁ < δ → dist x₂' x₂ < δ →
        dist y₁' y₁ < δ → dist y₂' y₂ < δ →
        ∀ z : BoundaryS1,
          dist (whitneySegLoop f' g' x₁' x₂' y₁' y₂' h1' h2' z)
            (whitneySegLoop f g x₁ x₂ y₁ y₂ h1 h2 z) < ε := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨δf, hδf0, hucf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  obtain ⟨δg, hδg0, hucg⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 2) (half_pos hε)
  refine ⟨min (ε / 2) (min δf δg), lt_min (half_pos hε) (lt_min hδf0 hδg0), ?_⟩
  intro f' g' x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂' h1 h2 h1' h2' hf' hg' hx1 hx2 hy1 hy2 z
  have hseg_dist : ∀ (a₁ a₂ b₁ b₂ : ClosedD2) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (d : ℝ),
      dist b₁ a₁ < d → dist b₂ a₂ < d →
      dist (closedD2Seg b₁ b₂ t ht0 ht1) (closedD2Seg a₁ a₂ t ht0 ht1) < d := by
    intro a₁ a₂ b₁ b₂ t ht0 ht1 d hba1 hba2
    rw [Subtype.dist_eq, dist_eq_norm] at hba1 hba2 ⊢
    change ‖((1 - t) • b₁.1 + t • b₂.1) - ((1 - t) • a₁.1 + t • a₂.1)‖ < d
    have hdiff : ((1 - t) • b₁.1 + t • b₂.1) - ((1 - t) • a₁.1 + t • a₂.1) =
        (1 - t) • (b₁.1 - a₁.1) + t • (b₂.1 - a₂.1) := by module
    rw [hdiff]
    have hle : ‖(1 - t) • (b₁.1 - a₁.1) + t • (b₂.1 - a₂.1)‖ ≤
        (1 - t) * ‖b₁.1 - a₁.1‖ + t * ‖b₂.1 - a₂.1‖ := by
      calc _ ≤ ‖(1 - t) • (b₁.1 - a₁.1)‖ + ‖t • (b₂.1 - a₂.1)‖ := norm_add_le _ _
        _ = (1 - t) * ‖b₁.1 - a₁.1‖ + t * ‖b₂.1 - a₂.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    by_cases ht : t = 0
    · subst ht; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith
  have h0 : |(z : Euc 2) 0| ≤ 1 := by
    simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2)
  have ht0 : 0 ≤ (1 - (z : Euc 2) 0) / 2 := by linarith [(abs_le.mp h0).2]
  have ht1 : (1 - (z : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp h0).1]
  by_cases hz : (0 : ℝ) ≤ (z : Euc 2) 1
  · simp only [whitneySegLoop, ContinuousMap.coe_mk, ite_eq_left hz]
    have h1d := hf' (closedD2Seg x₁' x₂' ((1 - (z : Euc 2) 0) / 2) ht0 ht1)
    have h2d := hucf (hseg_dist x₁ x₂ x₁' x₂' _ ht0 ht1 δf
      (hx1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (hx2.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have h1d' : dist (f' (closedD2Seg x₁' x₂' ((1 - (z : Euc 2) 0) / 2) ht0 ht1))
        (f (closedD2Seg x₁' x₂' ((1 - (z : Euc 2) 0) / 2) ht0 ht1)) < ε / 2 :=
      h1d.trans_le (min_le_left _ _)
    linarith [dist_triangle (f' (closedD2Seg x₁' x₂' ((1 - (z : Euc 2) 0) / 2) ht0 ht1))
      (f (closedD2Seg x₁' x₂' ((1 - (z : Euc 2) 0) / 2) ht0 ht1))
      (f (closedD2Seg x₁ x₂ ((1 - (z : Euc 2) 0) / 2) ht0 ht1))]
  · simp only [whitneySegLoop, ContinuousMap.coe_mk, ite_eq_right hz]
    have h1d := hg' (closedD2Seg y₁' y₂' ((1 - (z : Euc 2) 0) / 2) ht0 ht1)
    have h2d := hucg (hseg_dist y₁ y₂ y₁' y₂' _ ht0 ht1 δg
      (hy1.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      (hy2.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    have h1d' : dist (g' (closedD2Seg y₁' y₂' ((1 - (z : Euc 2) 0) / 2) ht0 ht1))
        (g (closedD2Seg y₁' y₂' ((1 - (z : Euc 2) 0) / 2) ht0 ht1)) < ε / 2 :=
      h1d.trans_le (min_le_left _ _)
    linarith [dist_triangle (g' (closedD2Seg y₁' y₂' ((1 - (z : Euc 2) 0) / 2) ht0 ht1))
      (g (closedD2Seg y₁' y₂' ((1 - (z : Euc 2) 0) / 2) ht0 ht1))
      (g (closedD2Seg y₁ y₂ ((1 - (z : Euc 2) 0) / 2) ht0 ht1))]

end FillTransfer

/-! ## Section 2: Quantitative `C¹`-Stability of Pairwise Transverse Disc Intersections -/

section QuantStability

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma sub32_compact_compl_disjoint_of_c0_small {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    {F₁ : A × Euc 2 → M} {F₂ : B × Euc 2 → M}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {C : Set (A × B)} (hC : IsCompact C)
    (hne : ∀ z ∈ C, F₁ (z.1, 0) ≠ F₂ (z.2, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ C, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < ε → ‖v₂‖ < ε → F₁ (z.1, v₁) ≠ F₂ (z.2, v₂) := by
  classical
  let G₁ : (A × B) × Euc4 → M := fun q => F₁ (q.1.1, euc4FstCLM q.2)
  let G₂ : (A × B) × Euc4 → M := fun q => F₂ (q.1.2, euc4SndCLM q.2)
  have hG₁ : Continuous G₁ :=
    hF₁.comp ((continuous_fst.comp continuous_fst).prodMk (euc4FstCLM.continuous.comp continuous_snd))
  have hG₂ : Continuous G₂ :=
    hF₂.comp ((continuous_snd.comp continuous_fst).prodMk (euc4SndCLM.continuous.comp continuous_snd))
  have hopen : IsOpen {q : (A × B) × Euc4 | G₁ q ≠ G₂ q} := (isClosed_eq hG₁ hG₂).isOpen_compl
  have hpt : ∀ z : C, ∃ U : Set (A × B), IsOpen U ∧ z.1 ∈ U ∧ ∃ r : ℝ, 0 < r ∧
      ∀ z' ∈ U, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < r → ‖v₂‖ < r → F₁ (z'.1, v₁) ≠ F₂ (z'.2, v₂) := by
    intro z
    have h0 : G₁ (z.1, 0) ≠ G₂ (z.1, 0) := by
      dsimp only [G₁, G₂]; rw [map_zero, map_zero]; exact hne z.1 z.2
    have hmem : {q : (A × B) × Euc4 | G₁ q ≠ G₂ q} ∈ 𝓝 (z.1, (0 : Euc4)) := hopen.mem_nhds h0
    rw [nhds_prod_eq] at hmem
    obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨W, hW_sub, hW_open, hzW⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨W, hW_open, hzW, r / 2, half_pos hr, fun z' hz' v₁ v₂ hv₁ hv₂ => ?_⟩
    have hnorm4 : ‖euc2ProdToEuc4 (v₁, v₂)‖ < r := by
      have hsq : ‖euc2ProdToEuc4 (v₁, v₂)‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg (euc2ProdToEuc4 (v₁, v₂)), norm_nonneg v₁, norm_nonneg v₂]
    have hres : G₁ (z', euc2ProdToEuc4 (v₁, v₂)) ≠ G₂ (z', euc2ProdToEuc4 (v₁, v₂)) :=
      hsub ⟨hW_sub hz', hr_sub (by rw [Metric.mem_ball, dist_zero_right]; exact hnorm4)⟩
    have hfst : euc4FstCLM (euc2ProdToEuc4 (v₁, v₂)) = v₁ := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (v₁, v₂))).1 = v₁; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (v₁, v₂)) = v₂ := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (v₁, v₂))).2 = v₂; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    simpa [G₁, G₂, hfst, hsnd] using hres
  choose U hU_open hzU r hr_pos hr_spec using hpt
  obtain ⟨t, ht_cov⟩ := hC.elim_finite_subcover (fun z : C => U z) (fun z => hU_open z)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
  by_cases hne_t : t.Nonempty
  · let ε := t.inf' hne_t r
    refine ⟨ε, (Finset.lt_inf'_iff hne_t).mpr fun z _ => hr_pos z, fun z hz v₁ v₂ hv₁ hv₂ => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hz) with ⟨b, hbt, hzU'⟩
    exact hr_spec b z hzU' v₁ v₂ (lt_of_lt_of_le hv₁ (Finset.inf'_le _ hbt))
      (lt_of_lt_of_le hv₂ (Finset.inf'_le _ hbt))
  · refine ⟨1, zero_lt_one, fun z hz _ _ _ _ => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hz) with ⟨b, hbt, _⟩
    exact False.elim (hne_t ⟨b, hbt⟩)

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma sub32_compact_closed_avoid_of_c0_small {A : Type*}
    [TopologicalSpace A] [CompactSpace A]
    {F : A × Euc 2 → M} (hF : Continuous F)
    {Z : Set M} (hZ : IsClosed Z) (hdisj : ∀ a : A, F (a, 0) ∉ Z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : A, ∀ v : Euc 2, ‖v‖ < ε → F (a, v) ∉ Z := by
  classical
  have hopen : IsOpen (F ⁻¹' Zᶜ) := hZ.isOpen_compl.preimage hF
  have hpt : ∀ a : A, ∃ U : Set A, IsOpen U ∧ a ∈ U ∧ ∃ r : ℝ, 0 < r ∧
      ∀ a' ∈ U, ∀ v : Euc 2, ‖v‖ < r → F (a', v) ∉ Z := by
    intro a
    have hmem : F ⁻¹' Zᶜ ∈ 𝓝 (a, (0 : Euc 2)) := hopen.mem_nhds (hdisj a)
    rw [nhds_prod_eq] at hmem
    obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨W, hW_sub, hW_open, haW⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨W, hW_open, haW, r, hr_pos, fun a' ha' v hv => hsub ⟨hW_sub ha', hr_sub (mem_ball_zero_iff.mpr hv)⟩⟩
  choose U hU_open haU r hr_pos hr_spec using hpt
  obtain ⟨t, ht_cov⟩ := (isCompact_univ : IsCompact (Set.univ : Set A)).elim_finite_subcover U hU_open
    (fun a _ => mem_iUnion.mpr ⟨a, haU a⟩)
  by_cases hne : t.Nonempty
  · let ε := t.inf' hne r
    refine ⟨ε, (Finset.lt_inf'_iff hne).mpr fun a _ => hr_pos a, fun a v hv => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov (Set.mem_univ a)) with ⟨b, hbt, haU'⟩
    exact hr_spec b a haU' v (lt_of_lt_of_le hv (Finset.inf'_le _ hbt))
  · refine ⟨1, zero_lt_one, fun a _ _ => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov (Set.mem_univ a)) with ⟨b, hbt, _⟩
    exact False.elim (hne ⟨b, hbt⟩)

private lemma sub32_extMap_core_eq {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (x : ClosedD2) :
    D.extMap (euc2ProdToEuc4 (x.1, 0)) = D.core x :=
  D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)

private lemma sub32_finset_fold_min {α : Type*} [Fintype α] (ε₀ : ℝ) (f : α → ℝ)
    (hε₀ : 0 < ε₀) (hf : ∀ i, 0 < f i) :
    let ε := Finset.univ.fold min ε₀ f
    0 < ε ∧ ε ≤ ε₀ ∧ ∀ i, ε ≤ f i := by
  classical
  have hgen : ∀ s : Finset α,
      0 < s.fold min ε₀ f ∧ s.fold min ε₀ f ≤ ε₀ ∧ ∀ i ∈ s, s.fold min ε₀ f ≤ f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨hε₀, le_rfl, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      refine ⟨lt_min (hf a) ih.1, (min_le_right _ _).trans ih.2.1, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih.2.2 i his)
  have h := hgen Finset.univ
  exact ⟨h.1, h.2.1, fun i => h.2.2 i (Finset.mem_univ i)⟩

/-- **Quantitative `C¹`-Stability of Pairwise Transverse Disc Intersections
(`sub32_quant_transverse_stability_disc_pair`)**:
Given two regular smooth framed discs `D₁, D₂` whose intersections all lie strictly inside
`{‖x‖ < R₁ ∧ ‖y‖ < R₂}` and are transverse, for ANY proximity bound `τ > 0` there exists `ε > 0`
such that EVERY pair of `C¹`-small `collarShearDisc` perturbations `(φ₁, φ₂)` (`< ε` everywhere)
yields perturbed discs `(D₁', D₂')` whose intersections:
1. All still lie strictly inside `{‖x'‖ < R₁ ∧ ‖y'‖ < R₂}`,
2. Admit a sign-preserving bijection `e : Hits(D₁, D₂) ≃ Hits(D₁', D₂')` with
   `dist (e p).1.1 p.1.1 < τ` and `dist (e p).1.2 p.1.2 < τ`! -/
theorem sub32_quant_transverse_stability_disc_pair
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    {R₁ R₂ : ℝ} (hR₁_le : R₁ ≤ 1) (hR₂_le : R₂ ≤ 1)
    (hD₁_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D₁.extMap (handleToEuc4 p)) ∘ D₁.extMap) (handleToEuc4 p)))
    (hD₂_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D₂.extMap (handleToEuc4 p)) ∘ D₂.extMap) (handleToEuc4 p)))
    (hInner : ∀ (x y : ClosedD2), D₁.core x = D₂.core y → ‖x.1‖ < R₁ ∧ ‖y.1‖ < R₂)
    (hTransv : ∀ (x y : ClosedD2), D₁.core x = D₂.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₂) x.1 y.1 ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) :
    {p : ClosedD2 × ClosedD2 | D₁.core p.1 = D₂.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₁ r₂ : ℝ} (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < R₁)
        (hr₂_pos : 0 < r₂) (hr₂_lt : r₂ < R₂)
        (φ₁ φ₂ : Euc 2 → Euc 2) (hφ₁_cd : ContDiff ℝ ∞ φ₁) (hφ₂_cd : ContDiff ℝ ∞ φ₂)
        (hφ₁_supp : ∀ u : Euc 2, r₁ < ‖u‖ → φ₁ u = 0)
        (hφ₂_supp : ∀ v : Euc 2, r₂ < ‖v‖ → φ₂ v = 0)
        (hφ₁_bd : ∀ u : Euc 2, ‖φ₁ u‖ ≤ 1 / 4)
        (hφ₂_bd : ∀ v : Euc 2, ‖φ₂ v‖ ≤ 1 / 4),
        (∀ u : Euc 2, ‖φ₁ u‖ < ε ∧ ‖fderiv ℝ φ₁ u‖ < ε) →
        (∀ v : Euc 2, ‖φ₂ v‖ < ε ∧ ‖fderiv ℝ φ₂ v‖ < ε) →
        let D₁' := collarShearDisc D₁ hr₁_pos hr₁_lt hR₁_le φ₁ hφ₁_cd hφ₁_supp hφ₁_bd hD₁_bij
        let D₂' := collarShearDisc D₂ hr₂_pos hr₂_lt hR₂_le φ₂ hφ₂_cd hφ₂_supp hφ₂_bd hD₂_bij
        (∀ (x y : ClosedD2), D₁'.core x = D₂'.core y → ‖x.1‖ < R₁ ∧ ‖y.1‖ < R₂) ∧
        ∃ e : {p : ClosedD2 × ClosedD2 | D₁.core p.1 = D₂.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D₁'.core p.1 = D₂'.core p.2},
          ∀ p,
            dist (e p).1.1 p.1.1 < τ ∧
            dist (e p).1.2 p.1.2 < τ ∧
            manifoldTransverseSign4D orient (discCoreMap4D D₁') (discCoreMap4D D₂')
              (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₂)
              p.1.1.1 p.1.2.1 := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let S : Set (ClosedD2 × ClosedD2) := {p | D₁.core p.1 = D₂.core p.2}
  have hS_fin : S.Finite := by
    have hsm1 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D₁) :=
      D₁.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hsm2 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D₂) :=
      D₂.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hfinE : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
        discCoreMap4D D₁ p.1 = discCoreMap4D D₂ p.2}.Finite :=
      finite_manifold_transverse_intersections (by norm_num)
        (isCompact_closedBall _ _) isOpen_univ (subset_univ _) hsm1.contMDiffOn
        (isCompact_closedBall _ _) isOpen_univ (subset_univ _) hsm2.contMDiffOn
        fun x hx y hy hEq => ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp <| by
          have hEq' : D₁.core ⟨x, hx⟩ = D₂.core ⟨y, hy⟩ := by
            rw [← discCoreMap4D_eq_core D₁, ← discCoreMap4D_eq_core D₂]; exact hEq
          exact hTransv ⟨x, hx⟩ ⟨y, hy⟩ hEq') hEq
    let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
    have hf : Function.Injective f := fun p q h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    refine (hfinE.preimage hf.injOn).subset fun p hp => ⟨p.1.2, p.2.2, ?_⟩
    rw [discCoreMap4D_eq_core D₁, discCoreMap4D_eq_core D₂]; exact hp
  refine ⟨hS_fin, ?_⟩
  let _ : Fintype S := hS_fin.fintype
  have hloc : ∀ p : S, ∃ (ρ ε : ℝ), 0 < ρ ∧ 0 < ε ∧
      ρ < τ ∧ ‖p.1.1.1‖ + ρ < R₁ ∧ ‖p.1.2.1‖ + ρ < R₂ ∧
      (∀ q : S, q ≠ p → 2 * ρ < max (dist p.1.1.1 q.1.1.1) (dist p.1.2.1 q.1.2.1)) ∧
      ∀ (φ₁ φ₂ : Euc 2 → Euc 2), ContDiff ℝ ∞ φ₁ → ContDiff ℝ ∞ φ₂ →
        (∀ u : Euc 2, ‖φ₁ u‖ < ε ∧ ‖fderiv ℝ φ₁ u‖ < ε) →
        (∀ v : Euc 2, ‖φ₂ v‖ < ε ∧ ‖fderiv ℝ φ₂ v‖ < ε) →
        ∃ q : Euc 2 × Euc 2,
          q.1 ∈ Metric.ball p.1.1.1 ρ ∧ q.2 ∈ Metric.ball p.1.2.1 ρ ∧
          D₁.extMap (euc2ProdToEuc4 (q.1, φ₁ q.1)) = D₂.extMap (euc2ProdToEuc4 (q.2, φ₂ q.2)) ∧
          manifoldTransverseSign4D orient
            (fun u => D₁.extMap (euc2ProdToEuc4 (u, φ₁ u)))
            (fun v => D₂.extMap (euc2ProdToEuc4 (v, φ₂ v))) q.1 q.2 =
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₂) p.1.1.1 p.1.2.1 ∧
          ∀ q' : Euc 2 × Euc 2,
            q'.1 ∈ Metric.closedBall p.1.1.1 ρ → q'.2 ∈ Metric.closedBall p.1.2.1 ρ →
            D₁.extMap (euc2ProdToEuc4 (q'.1, φ₁ q'.1)) = D₂.extMap (euc2ProdToEuc4 (q'.2, φ₂ q'.2)) →
            q' = q := by
    intro p
    have hEq : D₁.extMap (euc2ProdToEuc4 (p.1.1.1, 0)) = D₂.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
      rw [sub32_extMap_core_eq D₁ p.1.1, sub32_extMap_core_eq D₂ p.1.2]
      exact p.2
    obtain ⟨ρ₀, ε₀, hρ₀, hε₀, hst⟩ :=
      local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
        D₁.contMDiff_extMap D₂.contMDiff_extMap hEq (hTransv p.1.1 p.1.2 p.2)
    have hIn := hInner p.1.1 p.1.2 p.2
    let others : Finset S := Finset.univ.erase p
    have hsep_ex : ∃ d : ℝ, 0 < d ∧
        ∀ q : S, q ≠ p → 2 * d < max (dist p.1.1.1 q.1.1.1) (dist p.1.2.1 q.1.2.1) := by
      by_cases hne : others.Nonempty
      · let m := others.inf' hne fun q => max (dist p.1.1.1 q.1.1.1) (dist p.1.2.1 q.1.2.1)
        have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun q hq => by
          have hqne : q ≠ p := Finset.ne_of_mem_erase hq
          by_cases h1 : p.1.1.1 = q.1.1.1
          · have h2 : p.1.2.1 ≠ q.1.2.1 := fun h2 =>
              hqne (Subtype.ext (Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)))
            exact lt_of_lt_of_le (dist_pos.mpr h2) (le_max_right _ _)
          · exact lt_of_lt_of_le (dist_pos.mpr h1) (le_max_left _ _)
        refine ⟨m / 3, by positivity, fun q hq => ?_⟩
        have hle : m ≤ max (dist p.1.1.1 q.1.1.1) (dist p.1.2.1 q.1.2.1) :=
          Finset.inf'_le (f := fun q : S => max (dist p.1.1.1 q.1.1.1) (dist p.1.2.1 q.1.2.1))
            (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩)
        linarith
      · refine ⟨1, zero_lt_one, fun q hq => ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact False.elim (by
          have : q ∈ others := Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩
          rw [hne] at this; exact Finset.notMem_empty q this)
    obtain ⟨d_sep, hd_sep0, hd_sep⟩ := hsep_ex
    let ρ := min (min ρ₀ (τ / 2)) (min (min ((R₁ - ‖p.1.1.1‖) / 2) ((R₂ - ‖p.1.2.1‖) / 2)) d_sep)
    have hρ0 : 0 < ρ := lt_min (lt_min hρ₀ (half_pos hτ))
      (lt_min (lt_min (half_pos (sub_pos.mpr hIn.1)) (half_pos (sub_pos.mpr hIn.2))) hd_sep0)
    have hρ_le_ρ0 : ρ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hρ_lt_τ : ρ < τ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hτ)
    have hρ_R1 : ‖p.1.1.1‖ + ρ < R₁ := by
      have : ρ ≤ (R₁ - ‖p.1.1.1‖) / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      linarith [hIn.1]
    have hρ_R2 : ‖p.1.2.1‖ + ρ < R₂ := by
      have : ρ ≤ (R₂ - ‖p.1.2.1‖) / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      linarith [hIn.2]
    have hρ_sep : ρ ≤ d_sep := (min_le_right _ _).trans (min_le_right _ _)
    let Shell : Set (Euc 2 × Euc 2) :=
      (Metric.closedBall p.1.1.1 ρ₀ ×ˢ Metric.closedBall p.1.2.1 ρ₀) \
        (Metric.ball p.1.1.1 ρ ×ˢ Metric.ball p.1.2.1 ρ)
    have hShell_cpt : IsCompact Shell :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff
        (Metric.isOpen_ball.prod Metric.isOpen_ball)
    have hShell_ne : ∀ z ∈ Shell,
        D₁.extMap (euc2ProdToEuc4 (z.1, 0)) ≠ D₂.extMap (euc2ProdToEuc4 (z.2, 0)) := by
      intro z hz hEqz
      have h0_is := (hst (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
        (fun _ _ => by simp [hε₀]) (fun _ _ => by simp [hε₀])).choose_spec
      have h1 := h0_is.2.2.2.2 (p.1.1.1, p.1.2.1) (Metric.mem_closedBall_self hρ₀.le)
        (Metric.mem_closedBall_self hρ₀.le) hEq
      have h2 := h0_is.2.2.2.2 z hz.1.1 hz.1.2 hEqz
      have hzp : z = (p.1.1.1, p.1.2.1) := h2.trans h1.symm
      rw [hzp] at hz
      exact hz.2 ⟨Metric.mem_ball_self hρ0, Metric.mem_ball_self hρ0⟩
    obtain ⟨ε_sh, hε_sh0, hsh⟩ := sub32_compact_compl_disjoint_of_c0_small
      (D₁.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
      (D₂.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
      hShell_cpt hShell_ne
    refine ⟨ρ, min ε₀ ε_sh, hρ0, lt_min hε₀ hε_sh0, hρ_lt_τ, hρ_R1, hρ_R2,
      fun q hq => lt_of_le_of_lt (by linarith [hρ_sep]) (hd_sep q hq), ?_⟩
    intro φ₁ φ₂ hφ₁ hφ₂ h1 h2
    obtain ⟨q, hq1, hq2, hqEq, hqsgn, hquniq⟩ := hst φ₁ φ₂ hφ₁ hφ₂
      (fun u _ => ⟨(h1 u).1.trans_le (min_le_left _ _), (h1 u).2.trans_le (min_le_left _ _)⟩)
      (fun v _ => ⟨(h2 v).1.trans_le (min_le_left _ _), (h2 v).2.trans_le (min_le_left _ _)⟩)
    have hq_in : q.1 ∈ Metric.ball p.1.1.1 ρ ∧ q.2 ∈ Metric.ball p.1.2.1 ρ := by
      by_contra hnot
      have hqS : q ∈ Shell := ⟨⟨Metric.ball_subset_closedBall hq1, Metric.ball_subset_closedBall hq2⟩, hnot⟩
      exact hsh q hqS (φ₁ q.1) (φ₂ q.2) ((h1 q.1).1.trans_le (min_le_right _ _))
        ((h2 q.2).1.trans_le (min_le_right _ _)) hqEq
    exact ⟨q, hq_in.1, hq_in.2, hqEq, hqsgn, fun q' h1' h2' hEq' =>
      hquniq q' (Metric.closedBall_subset_closedBall hρ_le_ρ0 h1')
        (Metric.closedBall_subset_closedBall hρ_le_ρ0 h2') hEq'⟩
  choose ρ ε_loc hρ0 hε_loc0 hρτ hρR1 hρR2 hρsep hst_loc using hloc
  -- Compact complement outside `⋃ p : S, ball p.1.1 (ρ p) × ball p.1.2 (ρ p)`
  let U_balls : Set (ClosedD2 × ClosedD2) :=
    ⋃ p : S, {q : ClosedD2 × ClosedD2 | q.1.1 ∈ Metric.ball p.1.1.1 (ρ p) ∧ q.2.1 ∈ Metric.ball p.1.2.1 (ρ p)}
  have hUb_open : IsOpen U_balls :=
    isOpen_iUnion fun p =>
      (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd))
  let C_out : Set (ClosedD2 × ClosedD2) := Set.univ \ U_balls
  have hCout_cpt : IsCompact C_out := isCompact_univ.diff hUb_open
  have hCout_ne : ∀ z ∈ C_out,
      D₁.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠ D₂.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
    intro z hz hEq
    have hEq' : D₁.core z.1 = D₂.core z.2 := by
      rw [← sub32_extMap_core_eq D₁ z.1, ← sub32_extMap_core_eq D₂ z.2]
      exact hEq
    exact hz.2 (mem_iUnion.mpr ⟨⟨z, hEq'⟩, Metric.mem_ball_self (hρ0 ⟨z, hEq'⟩),
      Metric.mem_ball_self (hρ0 ⟨z, hEq'⟩)⟩)
  obtain ⟨ε_out, hε_out0, hout⟩ := sub32_compact_compl_disjoint_of_c0_small
    (D₁.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (D₂.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hCout_cpt hCout_ne
  obtain ⟨hε_all0, hε_all_out, hε_all_loc⟩ := sub32_finset_fold_min ε_out ε_loc hε_out0 hε_loc0
  let ε := Finset.univ.fold min ε_out ε_loc
  refine ⟨ε, hε_all0, fun hr₁_pos hr₁_lt hr₂_pos hr₂_lt φ₁ φ₂ hφ₁_cd hφ₂_cd hφ₁_supp hφ₂_supp
      hφ₁_bd hφ₂_bd hφ₁_sm hφ₂_sm => ?_⟩
  let D₁' := collarShearDisc D₁ hr₁_pos hr₁_lt hR₁_le φ₁ hφ₁_cd hφ₁_supp hφ₁_bd hD₁_bij
  let D₂' := collarShearDisc D₂ hr₂_pos hr₂_lt hR₂_le φ₂ hφ₂_cd hφ₂_supp hφ₂_bd hD₂_bij
  let S' : Set (ClosedD2 × ClosedD2) := {p | D₁'.core p.1 = D₂'.core p.2}
  have hhit_in_ball : ∀ q : ClosedD2 × ClosedD2, D₁'.core q.1 = D₂'.core q.2 →
      ∃ p : S, q.1.1 ∈ Metric.ball p.1.1.1 (ρ p) ∧ q.2.1 ∈ Metric.ball p.1.2.1 (ρ p) := by
    intro q hEq
    rw [collarShearDisc_core_eq, collarShearDisc_core_eq] at hEq
    by_contra hnot
    have hqC : q ∈ C_out := ⟨mem_univ _, fun hU => by
      rcases mem_iUnion.mp hU with ⟨p, hp⟩; exact hnot ⟨p, hp⟩⟩
    exact hout q hqC (φ₁ q.1.1) (φ₂ q.2.1) ((hφ₁_sm q.1.1).1.trans_le hε_all_out)
      ((hφ₂_sm q.2.1).1.trans_le hε_all_out) hEq
  have hInner' : ∀ x y : ClosedD2, D₁'.core x = D₂'.core y → ‖x.1‖ < R₁ ∧ ‖y.1‖ < R₂ := by
    intro x y hEq
    obtain ⟨p, h1, h2⟩ := hhit_in_ball (x, y) hEq
    rw [Metric.mem_ball, dist_eq_norm] at h1 h2
    have hn1 : ‖x.1‖ ≤ ‖p.1.1.1‖ + ‖x.1 - p.1.1.1‖ := by
      have := norm_add_le p.1.1.1 (x.1 - p.1.1.1); simpa using this
    have hn2 : ‖y.1‖ ≤ ‖p.1.2.1‖ + ‖y.1 - p.1.2.1‖ := by
      have := norm_add_le p.1.2.1 (y.1 - p.1.2.1); simpa using this
    exact ⟨by linarith [hρR1 p], by linarith [hρR2 p]⟩
  -- For each `p : S`, extract the unique nearby hit in `S'`
  have hex_p : ∀ p : S, ∃ q : S',
      q.1.1.1 ∈ Metric.ball p.1.1.1 (ρ p) ∧ q.1.2.1 ∈ Metric.ball p.1.2.1 (ρ p) ∧
      manifoldTransverseSign4D orient (discCoreMap4D D₁') (discCoreMap4D D₂') q.1.1.1 q.1.2.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₂) p.1.1.1 p.1.2.1 ∧
      ∀ q' : S', q'.1.1.1 ∈ Metric.closedBall p.1.1.1 (ρ p) →
        q'.1.2.1 ∈ Metric.closedBall p.1.2.1 (ρ p) → q' = q := by
    intro p
    obtain ⟨q, hq1, hq2, hqEq, hqsgn, hquniq⟩ := hst_loc p φ₁ φ₂ hφ₁_cd hφ₂_cd
      (fun u => ⟨(hφ₁_sm u).1.trans_le (hε_all_loc p), (hφ₁_sm u).2.trans_le (hε_all_loc p)⟩)
      (fun v => ⟨(hφ₂_sm v).1.trans_le (hε_all_loc p), (hφ₂_sm v).2.trans_le (hε_all_loc p)⟩)
    have hq1n : ‖q.1‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hq1
      have := norm_add_le p.1.1.1 (q.1 - p.1.1.1); simp only [add_sub_cancel] at this
      linarith [hρR1 p, hR₁_le]
    have hq2n : ‖q.2‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hq2
      have := norm_add_le p.1.2.1 (q.2 - p.1.2.1); simp only [add_sub_cancel] at this
      linarith [hρR2 p, hR₂_le]
    let q_cl : ClosedD2 × ClosedD2 :=
      (⟨q.1, mem_closedBall_zero_iff.mpr hq1n⟩, ⟨q.2, mem_closedBall_zero_iff.mpr hq2n⟩)
    have hq_mem : q_cl ∈ S' := by
      change D₁'.core q_cl.1 = D₂'.core q_cl.2
      rw [collarShearDisc_core_eq, collarShearDisc_core_eq]; exact hqEq
    refine ⟨⟨q_cl, hq_mem⟩, hq1, hq2, ?_, fun q' h1' h2' => ?_⟩
    · rw [collarShearDisc_discCoreMap4D_eq, collarShearDisc_discCoreMap4D_eq]; exact hqsgn
    · have hEq' : D₁.extMap (euc2ProdToEuc4 (q'.1.1.1, φ₁ q'.1.1.1)) =
          D₂.extMap (euc2ProdToEuc4 (q'.1.2.1, φ₂ q'.1.2.1)) := by
        rw [← collarShearDisc_core_eq, ← collarShearDisc_core_eq]; exact q'.2
      have hpair := hquniq (q'.1.1.1, q'.1.2.1) h1' h2' hEq'
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hpair))
        (Subtype.ext (congrArg Prod.snd hpair)))
  choose toFun hto1 hto2 hto_sgn hto_uniq using hex_p
  have hbij : Function.Bijective toFun := by
    constructor
    · intro p₁ p₂ hEq
      by_contra hne
      have hsep := hρsep p₁ p₂ (Ne.symm hne)
      have hsep2 := hρsep p₂ p₁ hne
      rw [dist_comm p₂.1.1.1, dist_comm p₂.1.2.1] at hsep2
      have h1a : dist (toFun p₁).1.1.1 p₁.1.1.1 < ρ p₁ := Metric.mem_ball.mp (hto1 p₁)
      have h1b : dist (toFun p₁).1.2.1 p₁.1.2.1 < ρ p₁ := Metric.mem_ball.mp (hto2 p₁)
      have h2a : dist (toFun p₁).1.1.1 p₂.1.1.1 < ρ p₂ := hEq ▸ Metric.mem_ball.mp (hto1 p₂)
      have h2b : dist (toFun p₁).1.2.1 p₂.1.2.1 < ρ p₂ := hEq ▸ Metric.mem_ball.mp (hto2 p₂)
      have hd1 : dist p₁.1.1.1 p₂.1.1.1 < ρ p₁ + ρ p₂ := by
        rw [dist_comm] at h1a
        linarith [dist_triangle p₁.1.1.1 (toFun p₁).1.1.1 p₂.1.1.1]
      have hd2 : dist p₁.1.2.1 p₂.1.2.1 < ρ p₁ + ρ p₂ := by
        rw [dist_comm] at h1b
        linarith [dist_triangle p₁.1.2.1 (toFun p₁).1.2.1 p₂.1.2.1]
      have hmax : max (dist p₁.1.1.1 p₂.1.1.1) (dist p₁.1.2.1 p₂.1.2.1) < ρ p₁ + ρ p₂ :=
        max_lt hd1 hd2
      linarith
    · intro q
      obtain ⟨p, h1, h2⟩ := hhit_in_ball q.1 q.2
      exact ⟨p, (hto_uniq p q (Metric.ball_subset_closedBall h1) (Metric.ball_subset_closedBall h2)).symm⟩
  refine ⟨hInner', Equiv.ofBijective toFun hbij, fun p => ?_⟩
  exact ⟨(Metric.mem_ball.mp (hto1 p)).trans (hρτ p),
    (Metric.mem_ball.mp (hto2 p)).trans (hρτ p), hto_sgn p⟩

end QuantStability

/-! ## Section 3: Local Sard Shift Avoiding Finite Sets & Eliminating Self-DP Hits -/

section LocalSardShift

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Arbitrarily small regular value of a differentiable map `f : Euc n → Euc n` on open `U`
additionally avoiding any finite set `Z_bad : Set (Euc n)`. -/
theorem sub32_exists_small_regular_value_avoiding_finite
    {n : ℕ} [NeZero n] {f : Euc n → Euc n} {U : Set (Euc n)}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U)
    {Z_bad : Set (Euc n)} (hZ_fin : Z_bad.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Euc n, ‖y‖ < ε ∧ y ∉ Z_bad ∧
      ∀ x ∈ U, f x = y → Function.Bijective (fderiv ℝ f x) := by
  let critVal : Set (Euc n) := f '' {x ∈ U | LinearMap.det (fderiv ℝ f x).toLinearMap = 0}
  have : Nontrivial (Euc n) := by
    refine ⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), fun h => ?_⟩
    have h0 := congrArg (fun v : Euc n => v ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) h
    simp at h0
  have hzero : volume (critVal ∪ Z_bad) = 0 :=
    measure_union_null (volume_image_critical_eq_zero hU hf) (hZ_fin.measure_zero volume)
  have hball_ne : volume (Metric.ball (0 : Euc n) ε) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hε)
  have hnot_sub : ¬ Metric.ball (0 : Euc n) ε ⊆ critVal ∪ Z_bad := fun hsub =>
    hball_ne (measure_mono_null hsub hzero)
  obtain ⟨y, hy_ball, hy_not⟩ := Set.not_subset.1 hnot_sub
  refine ⟨y, by simpa [Metric.mem_ball, dist_zero_right] using hy_ball,
    fun hyZ => hy_not (Or.inr hyZ), fun x hxU hfx => ?_⟩
  refine (det_ne_zero_iff_bijective _).1 fun hdet => hy_not (Or.inl ⟨x, ⟨hxU, hdet⟩, hfx⟩)

private lemma sub32_exists_pos_sep_from_finite
    {S : Set (Euc 2)} (hS : S.Finite) (u₀ : Euc 2) (hu₀ : u₀ ∉ S) :
    ∃ d : ℝ, 0 < d ∧ ∀ u ∈ S, 4 * d < ‖u - u₀‖ := by
  classical
  let s : Finset (Euc 2) := hS.toFinset
  by_cases hne : s.Nonempty
  · let m : ℝ := s.inf' hne fun a => ‖a - u₀‖
    have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun a ha => by
      have haS : a ∈ S := (Set.Finite.mem_toFinset hS).mp ha
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hu₀ (h ▸ haS)))
    refine ⟨m / 5, by positivity, fun u hu => ?_⟩
    have hle : m ≤ ‖u - u₀‖ := Finset.inf'_le (f := fun a => ‖a - u₀‖) ((Set.Finite.mem_toFinset hS).mpr hu)
    linarith
  · refine ⟨1, zero_lt_one, fun u hu => ?_⟩
    exfalso
    exact hne ⟨u, (Set.Finite.mem_toFinset hS).mpr hu⟩

set_option maxHeartbeats 1200000 in
/-- **Local `C¹`-Small Sard Shift at a Single Transverse Hit (`sub32_single_hit_sard_shift`)**:
Given a smooth cap `D : SmoothCap4D b` with `D.disc.doublePoints.Finite`, a transverse intersection
`D.disc.core u₀ = E.disc.core v₀` with `‖u₀‖ < 1/2` and `‖v₀‖ < 1/2`, a finite forbidden set
`Z_bad ⊆ M`, a closed obstacle `ClosedAvoid` avoided by `D.disc.core '' ball 0 (1/2)`, and ANY
`ε_c1 > 0`, constructs a `C¹`-small normal-bundle bump `φ` supported in a tiny ball
`ball u₀ ρ ⊆ ball 0 (1/2)` such that `D' := D.collarShear ... φ` satisfies:
1. `∀ u, ‖φ u‖ < ε_c1 ∧ ‖fderiv ℝ φ u‖ < ε_c1` and `∀ u, ρ ≤ ‖u - u₀‖ → φ u = 0`,
2. `D'.disc.doublePoints.Finite`,
3. `∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → D'.disc.core x ∉ ClosedAvoid`,
4. There is a unique hit `(u₁, v₁)` of `D' ∩ E` inside `ball u₀ (ρ / 2) × ball v₀ ρ`, and it
   satisfies `D'.disc.core u₁ ∉ Z_bad` AND has NO self-double-point of `D'` (`∀ u', D'.disc.core u' = D'.disc.core u₁ → u' = u₁`)! -/
theorem sub32_single_hit_sard_shift
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : SmoothCap4D b₁) (E : SmoothCap4D b₂)
    (hD_finDP : D.disc.doublePoints.Finite)
    {u₀ v₀ : ClosedD2} (hu₀_half : ‖u₀.1‖ < 1 / 2) (hv₀_half : ‖v₀.1‖ < 1 / 2)
    (hMeet : D.disc.core u₀ = E.disc.core v₀)
    (hTransv : manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D E.disc)
      u₀.1 v₀.1 ≠ 0)
    (hDE_fin : {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = E.disc.core p.2}.Finite)
    {Z_bad : Set M} (hZ_fin : Z_bad.Finite)
    {ClosedAvoid : Set M} (hCl_closed : IsClosed ClosedAvoid)
    (hCl_avoid : ∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → D.disc.core x ∉ ClosedAvoid)
    {ρ_max ε_c1 : ℝ} (hρ_max : 0 < ρ_max) (hε_c1 : 0 < ε_c1) :
    ∃ (r₀ ρ : ℝ) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1 / 2)
      (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
      (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
      (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
      0 < ρ ∧ ρ ≤ ρ_max ∧
      (∀ u : Euc 2, ρ ≤ ‖u - u₀.1‖ → φ u = 0) ∧
      (∀ u : Euc 2, ‖φ u‖ < ε_c1 ∧ ‖fderiv ℝ φ u‖ < ε_c1) ∧
      let D' := D.collarShear hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd
      D'.disc.doublePoints.Finite ∧
      (∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → D'.disc.core x ∉ ClosedAvoid) ∧
      (∀ u : ClosedD2, u.1 ∈ Metric.ball u₀.1 (ρ / 2) → D'.disc.core u ∉ Z_bad) ∧
      (D.disc.core u₀ ∈ Z_bad → ∀ u : ClosedD2, u.1 ∈ Metric.closedBall u₀.1 ρ → D'.disc.core u ≠ D.disc.core u₀) ∧
      ∃ (u₁ v₁ : ClosedD2),
        u₁.1 ∈ Metric.ball u₀.1 (ρ / 2) ∧ v₁.1 ∈ Metric.ball v₀.1 ρ ∧
        D'.disc.core u₁ = E.disc.core v₁ ∧
        D'.disc.core u₁ ∉ Z_bad ∧
        (∀ u' : ClosedD2, D'.disc.core u' = D'.disc.core u₁ → u' = u₁) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Step 1: Build local inverse diffeomorphism `ph` of `chartAt Euc4 (D.disc.core u₀) ∘ D.disc.extMap` at `(u₀, 0)`.
  let z₀ : Euc4 := euc2ProdToEuc4 (u₀.1, 0)
  let e := chartAt Euc4 (D.disc.core u₀)
  let F_loc : Euc4 → Euc4 := e ∘ D.disc.extMap
  have hFz₀_src : D.disc.extMap z₀ ∈ e.source := by
    have h0 : D.disc.extMap z₀ = D.disc.core u₀ := D.disc.extMap_eq (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [h0]; exact mem_chart_source Euc4 _
  have hFloc_sm_at : ContDiffAt ℝ ∞ F_loc z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds hFz₀_src)).comp z₀ D.disc.contMDiff_extMap.contMDiffAt)
  have hFloc_bij0 : Function.Bijective (fderiv ℝ F_loc z₀) := by
    have h0 : D.disc.extMap z₀ = D.disc.core u₀ := D.disc.extMap_eq (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    simpa [F_loc, e, h0, z₀, handleToEuc4] using D.bij_fderiv (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  let L₀ : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ F_loc z₀).toLinearMap hFloc_bij0).toContinuousLinearEquiv
  have hFloc_strict : HasStrictFDerivAt F_loc (L₀ : Euc4 →L[ℝ] Euc4) z₀ := by
    have hL : (L₀ : Euc4 →L[ℝ] Euc4) = fderiv ℝ F_loc z₀ := by ext v; rfl
    rw [hL]; exact hFloc_sm_at.hasStrictFDerivAt_fderiv (by simp)
  let ph := hFloc_strict.toOpenPartialHomeomorph F_loc
  have hz₀_ph : z₀ ∈ ph.source := hFloc_strict.mem_toOpenPartialHomeomorph_source
  -- Open neighborhood `V_ph ⊆ ph.source ∩ D.disc.extMap ⁻¹' e.source` where `F_loc` is `C^∞` with invertible derivative
  have hU_e_open : IsOpen (D.disc.extMap ⁻¹' e.source) := e.open_source.preimage D.disc.contMDiff_extMap.continuous
  have hFloc_sm_on : ContDiffOn ℝ ∞ F_loc (D.disc.extMap ⁻¹' e.source) := fun z hz =>
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds hz)).comp z D.disc.contMDiff_extMap.contMDiffAt)).contDiffWithinAt
  have hdet_cont : ContinuousOn (fun z : Euc4 => LinearMap.det (fderiv ℝ F_loc z).toLinearMap)
      (D.disc.extMap ⁻¹' e.source) := by
    have hfd : ContinuousOn (fderiv ℝ F_loc) (D.disc.extMap ⁻¹' e.source) :=
      hFloc_sm_on.continuousOn_fderiv_of_isOpen hU_e_open (by simp)
    have hentry : ∀ i j : Fin 4, ContinuousOn (fun z : Euc4 =>
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fderiv ℝ F_loc z).toLinearMap i j)
        (D.disc.extMap ⁻¹' e.source) := fun i j => by
      have heval : ContinuousOn (fun z : Euc4 =>
          (fderiv ℝ F_loc z) (EuclideanSpace.single j (1 : ℝ)) i) (D.disc.extMap ⁻¹' e.source) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn hfd)
      refine heval.congr fun z _ => ?_
      rw [LinearMap.toMatrix_apply]
      have hb : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j = EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [hb]; rfl
    have hdet_eq : ∀ z : Euc4, LinearMap.det (fderiv ℝ F_loc z).toLinearMap =
        Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fderiv ℝ F_loc z).toLinearMap) := fun z =>
      (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _).symm
    simp_rw [hdet_eq, Matrix.det_apply']
    exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => hentry (σ i) i)
  let V_ph : Set Euc4 :=
    ph.source ∩ (D.disc.extMap ⁻¹' e.source) ∩
      ((D.disc.extMap ⁻¹' e.source) ∩ (fun z => LinearMap.det (fderiv ℝ F_loc z).toLinearMap) ⁻¹' {t : ℝ | t ≠ 0})
  have hVph_open : IsOpen V_ph :=
    (ph.open_source.inter hU_e_open).inter (hdet_cont.isOpen_inter_preimage hU_e_open isOpen_ne)
  have hz₀_Vph : z₀ ∈ V_ph :=
    ⟨⟨hz₀_ph, hFz₀_src⟩, hFz₀_src, (det_ne_zero_iff_bijective _).2 hFloc_bij0⟩
  obtain ⟨r_ph, hrph0, hrph_sub⟩ := Metric.isOpen_iff.mp hVph_open z₀ hz₀_Vph
  -- `ph.symm` is `C^∞` on the open set `W_tgt := ph.target ∩ ph.symm ⁻¹' Metric.ball z₀ r_ph`!
  let W_tgt : Set Euc4 := ph.target ∩ ph.symm ⁻¹' Metric.ball z₀ r_ph
  have hWtgt_open : IsOpen W_tgt := ph.continuousOn_symm.isOpen_inter_preimage ph.open_target Metric.isOpen_ball
  have hph_symm_sm : ContDiffOn ℝ ∞ ph.symm W_tgt := by
    intro y hy
    let x := ph.symm y
    have hx_ball : x ∈ Metric.ball z₀ r_ph := hy.2
    have hx_V : x ∈ V_ph := hrph_sub hx_ball
    have hh_at : ContDiffAt ℝ ∞ F_loc x := hFloc_sm_on.contDiffAt (hU_e_open.mem_nhds hx_V.1.2)
    have hbij_x : Function.Bijective (fderiv ℝ F_loc x) := (det_ne_zero_iff_bijective _).1 hx_V.2.2
    let ex : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective (fderiv ℝ F_loc x).toLinearMap hbij_x).toContinuousLinearEquiv
    have hex_eq : (ex : Euc4 →L[ℝ] Euc4) = fderiv ℝ F_loc x := by ext v; rfl
    have hfd_x : HasFDerivAt F_loc (ex : Euc4 →L[ℝ] Euc4) x := by
      rw [hex_eq]; exact (hh_at.differentiableAt (by simp)).hasFDerivAt
    have hstrict_x : HasStrictFDerivAt F_loc (ex : Euc4 →L[ℝ] Euc4) x := hh_at.hasStrictFDerivAt' hfd_x (by simp)
    have hloc_sm : ContDiffAt ℝ ∞ (hh_at.localInverse hfd_x (by simp)) (F_loc x) :=
      hh_at.to_localInverse hfd_x (by simp)
    have hFx_eq : F_loc x = y := ph.right_inv hy.1
    rw [hFx_eq] at hloc_sm
    have hev_left : ∀ᶠ z in 𝓝 x, hh_at.localInverse hfd_x (by simp) (F_loc z) = z :=
      hstrict_x.eventually_left_inverse
    have hcont_symm : ContinuousAt ph.symm y := ph.continuousOn_symm.continuousAt (ph.open_target.mem_nhds hy.1)
    have hev_eq : ph.symm =ᶠ[𝓝 y] hh_at.localInverse hfd_x (by simp) := by
      filter_upwards [hcont_symm.eventually hev_left, ph.open_target.mem_nhds hy.1] with y' hy'1 hy'2
      have hhy' : F_loc (ph.symm y') = y' := ph.right_inv hy'2
      rw [hhy'] at hy'1; exact hy'1.symm
    exact (hloc_sm.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  -- Step 2: Local transverse stability at `(u₀, v₀)` gives `ρ_st, ε_st > 0`.
  have hEq0 : D.disc.extMap (euc2ProdToEuc4 (u₀.1, 0)) = E.disc.extMap (euc2ProdToEuc4 (v₀.1, 0)) := by
    rw [sub32_extMap_core_eq D.disc u₀, sub32_extMap_core_eq E.disc v₀]
    exact hMeet
  obtain ⟨ρ_st, ε_st, hρst0, hεst0, hst⟩ :=
    local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
      D.disc.contMDiff_extMap E.disc.contMDiff_extMap hEq0 hTransv
  -- Step 3: Distance from `u₀` to every OTHER self-DP preimage of `D.disc`!
  let OtherDP : Set (Euc 2) := ((fun p : ClosedD2 × ClosedD2 => p.1.1) '' D.disc.doublePoints) \ {u₀.1}
  have hODP_fin : OtherDP.Finite := (hD_finDP.image _).sdiff
  obtain ⟨d_dp, hddp0, hddp⟩ := sub32_exists_pos_sep_from_finite hODP_fin u₀.1 (fun h => h.2 rfl)
  -- Choose `ρ > 0` small enough for `ρ_max`, `ball u₀ (2 * ρ) ⊆ ball 0 (1/2)`, `ph.source`, `ρ_st`, and `d_dp`!
  let ρ : ℝ := min ρ_max (min (min (r_ph / 8) (min ((1 / 2 - ‖u₀.1‖) / 4) ((1 / 2 - ‖v₀.1‖) / 4))) (min (ρ_st / 2) d_dp))
  have hρ0 : 0 < ρ := lt_min hρ_max (lt_min (lt_min (by positivity)
      (lt_min (by linarith) (by linarith))) (lt_min (half_pos hρst0) hddp0))
  have hρ_le_max : ρ ≤ ρ_max := min_le_left _ _
  have hρ_ph : 4 * ρ < r_ph := by
    have : ρ ≤ r_ph / 8 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _); linarith
  have hρ_u0 : ‖u₀.1‖ + 2 * ρ < 1 / 2 := by
    have : ρ ≤ (1 / 2 - ‖u₀.1‖) / 4 := (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have hρ_v0 : ‖v₀.1‖ + 2 * ρ < 1 / 2 := by
    have : ρ ≤ (1 / 2 - ‖v₀.1‖) / 4 := (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  have hρ_st : 2 * ρ ≤ ρ_st := by
    have : ρ ≤ ρ_st / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
  have hρ_dp : ρ ≤ d_dp := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let r₀ : ℝ := ‖u₀.1‖ + ρ
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [norm_nonneg u₀.1]
  have hr₀_lt : r₀ < 1 / 2 := by dsimp [r₀]; linarith
  -- Bump `χ : ContDiffBump u₀` with `rIn = ρ / 2`, `rOut = ρ`
  let χ : ContDiffBump u₀.1 := ⟨ρ / 2, ρ, half_pos hρ0, by linarith⟩
  -- Bound `‖fderiv ℝ χ u‖` uniformly on `Euc 2` via compactness of `closedBall u₀ ρ`!
  have hχ_deriv_bd : ∃ L : ℝ, 1 ≤ L ∧ ∀ u : Euc 2, ‖fderiv ℝ (fun x => (χ x : ℝ)) u‖ ≤ L := by
    have hcont : Continuous (fun u : Euc 2 => ‖fderiv ℝ (fun x => (χ x : ℝ)) u‖) :=
      ((χ.contDiff (n := (2 : ℕ∞))).continuous_fderiv (by decide)).norm
    obtain ⟨umax, -, humax⟩ := (isCompact_closedBall u₀.1 ρ).exists_isMaxOn
      (nonempty_closedBall.mpr hρ0.le) hcont.continuousOn
    refine ⟨max 1 ‖fderiv ℝ (fun x => (χ x : ℝ)) umax‖, le_max_left _ _, fun u => ?_⟩
    by_cases hu : ‖u - u₀.1‖ ≤ ρ
    · exact (humax (by rwa [Metric.mem_closedBall, dist_eq_norm])).trans (le_max_right _ _)
    · have hev : (fun x => (χ x : ℝ)) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
          (not_le.mp hu)] with w hw
        exact χ.zero_of_le_dist (by rw [dist_eq_norm]; exact hw.le)
      rw [hev.fderiv_eq, fderiv_const_apply]; simp
  obtain ⟨L_χ, hLχ1, hLχ_bd⟩ := hχ_deriv_bd
  -- Step 4: Compactness thresholds on `c ∈ ball 0 δ`:
  -- (4a) Avoid `ClosedAvoid` on `closedBall u₀ ρ`
  let B_supp : Set ClosedD2 := {x : ClosedD2 | x.1 ∈ Metric.closedBall u₀.1 ρ}
  have hBsupp_cpt : IsCompact B_supp :=
    (isClosed_closedBall.preimage continuous_subtype_val).isCompact
  have : CompactSpace B_supp := isCompact_iff_compactSpace.mp hBsupp_cpt
  obtain ⟨ε_cl, hεcl0, hεcl⟩ := sub32_compact_closed_avoid_of_c0_small
    (A := B_supp) (F := fun q => D.disc.extMap (euc2ProdToEuc4 (q.1.1.1, q.2)))
    (D.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)))
    hCl_closed (fun a => by
      have ha_half : ‖a.1.1‖ < 1 / 2 := by
        have hmem : a.1.1 ∈ Metric.closedBall u₀.1 ρ := a.2
        have hd : ‖a.1.1 - u₀.1‖ ≤ ρ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hmem
        have := norm_add_le u₀.1 (a.1.1 - u₀.1); simp only [add_sub_cancel] at this; linarith
      rw [sub32_extMap_core_eq D.disc a.1]
      exact hCl_avoid a.1 ha_half)
  -- (4b) Keep the transition annulus `A_ann = {ρ/2 ≤ ‖x - u₀‖ ≤ ρ}` disjoint from `B_far = ClosedD2 \ ball u₀ (2 * ρ)`!
  let A_ann : Set ClosedD2 := {x : ClosedD2 | ρ / 2 ≤ ‖x.1 - u₀.1‖ ∧ ‖x.1 - u₀.1‖ ≤ ρ}
  let B_far : Set ClosedD2 := {y : ClosedD2 | 2 * ρ ≤ ‖y.1 - u₀.1‖}
  have hAann_cpt : IsCompact A_ann :=
    ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
      (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)).isCompact
  have hBfar_cpt : IsCompact B_far :=
    (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact
  have hAB_ne : ∀ z ∈ A_ann ×ˢ B_far,
      D.disc.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠ D.disc.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hEq
    rw [sub32_extMap_core_eq D.disc x, sub32_extMap_core_eq D.disc y] at hEq
    have hy' : 2 * ρ ≤ ‖y.1 - u₀.1‖ := hy
    have hxy_ne : x ≠ y := fun h => by subst h; linarith [hx.2, hy', hρ0]
    have hx_ne_u0 : x.1 ≠ u₀.1 := fun h => by
      have : ‖x.1 - u₀.1‖ = 0 := by rw [h, sub_self, norm_zero]
      linarith [hx.1]
    have hx_ODP : x.1 ∈ OtherDP := ⟨⟨(x, y), ⟨hxy_ne, hEq⟩, rfl⟩, hx_ne_u0⟩
    have hgt := hddp x.1 hx_ODP
    linarith [hx.2, hρ_dp]
  obtain ⟨ε_ann, hεann0, hεann⟩ := sub32_compact_compl_disjoint_of_c0_small
    (D.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (D.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (hAann_cpt.prod hBfar_cpt) hAB_ne
  -- (4c) Keep the unique hit `(u₁, v₁)` inside `ball u₀ (ρ / 2) × ball v₀ ρ` (shrinking from `ρ_st`)!
  let Shell_E : Set (Euc 2 × Euc 2) :=
    (Metric.closedBall u₀.1 ρ_st ×ˢ Metric.closedBall v₀.1 ρ_st) \
      (Metric.ball u₀.1 (ρ / 2) ×ˢ Metric.ball v₀.1 ρ)
  have hShE_cpt : IsCompact Shell_E :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff
      (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hShE_ne : ∀ z ∈ Shell_E,
      D.disc.extMap (euc2ProdToEuc4 (z.1, 0)) ≠ E.disc.extMap (euc2ProdToEuc4 (z.2, 0)) := by
    intro z hz hEqz
    have h0_is := (hst (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
      (fun _ _ => by simp [hεst0]) (fun _ _ => by simp [hεst0])).choose_spec
    have h1 := h0_is.2.2.2.2 (u₀.1, v₀.1) (Metric.mem_closedBall_self hρst0.le)
      (Metric.mem_closedBall_self hρst0.le) hEq0
    have h2 := h0_is.2.2.2.2 z hz.1.1 hz.1.2 hEqz
    have hzp : z = (u₀.1, v₀.1) := h2.trans h1.symm
    rw [hzp] at hz
    exact hz.2 ⟨Metric.mem_ball_self (half_pos hρ0), Metric.mem_ball_self hρ0⟩
  obtain ⟨ε_shE, hεshE0, hεshE⟩ := sub32_compact_compl_disjoint_of_c0_small
    (D.disc.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
    (E.disc.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
    hShE_cpt hShE_ne
  -- Step 5: Build the finite forbidden set of `c ∈ Euc 2` and apply Sard's theorem!
  let B_all : Set M := Z_bad ∪
    (fun p : ClosedD2 × ClosedD2 => D.disc.core p.1) ''
      {p : ClosedD2 × ClosedD2 | 2 * ρ ≤ ‖p.1.1 - u₀.1‖ ∧ D.disc.core p.1 = E.disc.core p.2}
  have hBall_fin : B_all.Finite :=
    hZ_fin.union ((hDE_fin.subset (by exact fun p hp => (by exact hp.2))).image _)
  let U_out : Set (Euc 2) :=
    (discCoreMap4D D.disc ⁻¹' e.source) ∩ ((e ∘ discCoreMap4D D.disc) ⁻¹' W_tgt)
  have hDcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D.disc) :=
    D.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hUout_open : IsOpen U_out := by
    have h1 : IsOpen (discCoreMap4D D.disc ⁻¹' e.source) := e.open_source.preimage hDcore_sm.continuous
    have hcont : ContinuousOn (e ∘ discCoreMap4D D.disc) (discCoreMap4D D.disc ⁻¹' e.source) :=
      e.continuousOn_toFun.comp hDcore_sm.continuous.continuousOn fun _ hy => hy
    exact hcont.isOpen_inter_preimage h1 hWtgt_open
  let g_out : Euc 2 → Euc 2 := fun y => euc4SndCLM (ph.symm (e (discCoreMap4D D.disc y)))
  have hg_out_cd : ContDiffOn ℝ ∞ g_out U_out := by
    intro y hy
    have h1 : ContDiffAt ℝ ∞ (e ∘ discCoreMap4D D.disc) y :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds hy.1)).comp y hDcore_sm.contMDiffAt)
    have h2 : ContDiffAt ℝ ∞ ph.symm (e (discCoreMap4D D.disc y)) :=
      hph_symm_sm.contDiffAt (hWtgt_open.mem_nhds hy.2)
    exact ((euc4SndCLM.contDiff.contDiffAt.comp _ h2).comp y h1).contDiffWithinAt
  have hg_out_diff : DifferentiableOn ℝ g_out U_out := hg_out_cd.differentiableOn (by simp)
  let Z_c : Set (Euc 2) := (fun q : M => euc4SndCLM (ph.symm (e q))) '' B_all
  have hZc_fin : Z_c.Finite := hBall_fin.image _
  let δ_c : ℝ := min (min (1 / 4 : ℝ) (r_ph / 8))
    (min (min ε_cl ε_ann) (min ε_shE (min (ε_c1 / (2 * L_χ)) (ε_st / (2 * L_χ)))))
  have hδc0 : 0 < δ_c := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (lt_min hεcl0 hεann0) (lt_min hεshE0 (lt_min (by positivity) (by positivity))))
  obtain ⟨c, hc_lt, hc_not_Z, hc_reg⟩ :=
    sub32_exists_small_regular_value_avoiding_finite hUout_open hg_out_diff hZc_fin hδc0
  have hc_4 : ‖c‖ ≤ 1 / 4 := (hc_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hc_ph : ‖c‖ < r_ph / 8 := hc_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hc_cl : ‖c‖ < ε_cl := hc_lt.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hc_ann : ‖c‖ < ε_ann := hc_lt.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hc_shE : ‖c‖ < ε_shE := hc_lt.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hc_c1 : ‖c‖ < ε_c1 / (2 * L_χ) :=
    hc_lt.trans_le ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hc_st : ‖c‖ < ε_st / (2 * L_χ) :=
    hc_lt.trans_le ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
  let φ : Euc 2 → Euc 2 := fun u => (χ u : ℝ) • c
  have hφ_cd : ContDiff ℝ ∞ φ := χ.contDiff.smul contDiff_const
  have hφ_out_ball : ∀ u : Euc 2, ρ ≤ ‖u - u₀.1‖ → φ u = 0 := fun u hu => by
    dsimp only [φ]
    rw [χ.zero_of_le_dist (by rw [dist_eq_norm]; exact hu), zero_smul]
  have hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0 := fun u hu => by
    apply hφ_out_ball u
    have htri := norm_add_le u₀.1 (u - u₀.1)
    simp only [add_sub_cancel] at htri
    dsimp [r₀] at hu; linarith
  have hφ_norm_le_c : ∀ u : Euc 2, ‖φ u‖ ≤ ‖c‖ := fun u => by
    dsimp only [φ]
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg c) χ.le_one
  have hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u => (hφ_norm_le_c u).trans hc_4
  have hφ_fderiv_le : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ ≤ L_χ * ‖c‖ := fun u => by
    have hhd : HasFDerivAt (fun x => (χ x : ℝ)) (fderiv ℝ (fun x => (χ x : ℝ)) u) u :=
      ((χ.contDiff (n := (1 : ℕ∞))).differentiable (by decide) u).hasFDerivAt
    have hfd : fderiv ℝ φ u = (fderiv ℝ (fun x => (χ x : ℝ)) u).smulRight c :=
      (hhd.smul_const c).fderiv
    rw [hfd]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc ‖(fderiv ℝ (fun x => (χ x : ℝ)) u) v‖ * ‖c‖
        ≤ (‖fderiv ℝ (fun x => (χ x : ℝ)) u‖ * ‖v‖) * ‖c‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg c)
      _ ≤ (L_χ * ‖v‖) * ‖c‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hLχ_bd u) (norm_nonneg v)) (norm_nonneg c)
      _ = (L_χ * ‖c‖) * ‖v‖ := by ring
  have hLχ_c_lt_c1 : L_χ * ‖c‖ < ε_c1 := by
    have h1 : L_χ * ‖c‖ < L_χ * (ε_c1 / (2 * L_χ)) := mul_lt_mul_of_pos_left hc_c1 (by linarith)
    have h2 : L_χ * (ε_c1 / (2 * L_χ)) = ε_c1 / 2 := by field_simp [show L_χ ≠ 0 by linarith]
    linarith
  have hLχ_c_lt_st : L_χ * ‖c‖ < ε_st := by
    have h1 : L_χ * ‖c‖ < L_χ * (ε_st / (2 * L_χ)) := mul_lt_mul_of_pos_left hc_st (by linarith)
    have h2 : L_χ * (ε_st / (2 * L_χ)) = ε_st / 2 := by field_simp [show L_χ ≠ 0 by linarith]
    linarith
  have hφ_c1 : ∀ u : Euc 2, ‖φ u‖ < ε_c1 ∧ ‖fderiv ℝ φ u‖ < ε_c1 := fun u =>
    ⟨lt_of_le_of_lt (hφ_norm_le_c u) (by nlinarith [hLχ1, norm_nonneg c]),
     lt_of_le_of_lt (hφ_fderiv_le u) hLχ_c_lt_c1⟩
  have hφ_st : ∀ u : Euc 2, ‖φ u‖ < ε_st ∧ ‖fderiv ℝ φ u‖ < ε_st := fun u =>
    ⟨lt_of_le_of_lt (hφ_norm_le_c u) (by nlinarith [hLχ1, norm_nonneg c]),
     lt_of_le_of_lt (hφ_fderiv_le u) hLχ_c_lt_st⟩
  -- Helper: any `(u, v)` with `‖u - u₀‖ < 2 * ρ` and `‖v‖ ≤ ‖c‖` sits in `ball z₀ r_ph`!
  have hpair_in_ph : ∀ u v : Euc 2, ‖u - u₀.1‖ < 2 * ρ → ‖v‖ ≤ ‖c‖ →
      euc2ProdToEuc4 (u, v) ∈ Metric.ball z₀ r_ph := fun u v hu hv => by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : euc2ProdToEuc4 (u, v) - z₀ = euc2ProdToEuc4 (u - u₀.1, v) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, z₀]
    rw [hdiff]
    have hsq : ‖euc2ProdToEuc4 (u - u₀.1, v)‖ ^ 2 = ‖u - u₀.1‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    have h1 : ‖u - u₀.1‖ ≤ r_ph / 2 := by linarith [hρ_ph]
    have h2 : ‖v‖ ≤ r_ph / 8 := hv.trans hc_ph.le
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u₀.1, v)), norm_nonneg (u - u₀.1), norm_nonneg v, hrph0]
  -- Assemble `D' := D.collarShear ... φ`
  let D' := D.collarShear hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd
  have hD'_core : ∀ x : ClosedD2, D'.disc.core x = D.disc.extMap (euc2ProdToEuc4 (x.1, φ x.1)) :=
    fun x => collarShearDisc_core_eq D.disc hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd D.bij_fderiv x
  -- Conclusion 1: `ClosedAvoid` preservation on `ball 0 (1/2)`
  have hCl_avoid' : ∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → D'.disc.core x ∉ ClosedAvoid := by
    intro x hx
    rw [hD'_core x]
    by_cases hbx : ‖x.1 - u₀.1‖ ≤ ρ
    · exact hεcl ⟨x, show x.1 ∈ Metric.closedBall u₀.1 ρ from Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩ (φ x.1)
        (lt_of_le_of_lt (hφ_norm_le_c x.1) hc_cl)
    · rw [hφ_out_ball x.1 (le_of_not_ge hbx), sub32_extMap_core_eq D.disc x]
      exact hCl_avoid x hx
  -- Conclusion 2: Unique displaced hit `(u₁, v₁)` in `ball u₀ (ρ/2) × ball v₀ ρ`, avoiding `Z_bad` & all self-DPs!
  obtain ⟨q, hq1, hq2, hqEq, _, _⟩ := hst φ (fun _ => 0) hφ_cd contDiff_const
    (fun u _ => hφ_st u) (fun _ _ => by simp [hεst0])
  have hq_in : q.1 ∈ Metric.ball u₀.1 (ρ / 2) ∧ q.2 ∈ Metric.ball v₀.1 ρ := by
    by_contra hnot
    have hqS : q ∈ Shell_E := ⟨⟨Metric.ball_subset_closedBall hq1, Metric.ball_subset_closedBall hq2⟩, hnot⟩
    exact hεshE q hqS (φ q.1) 0 (lt_of_le_of_lt (hφ_norm_le_c q.1) hc_shE) (by simpa using hεshE0) hqEq
  have hq1_le : ‖q.1‖ ≤ 1 := by
    have hd : ‖q.1 - u₀.1‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hq_in.1
    have := norm_add_le u₀.1 (q.1 - u₀.1); simp only [add_sub_cancel] at this; linarith
  have hq2_le : ‖q.2‖ ≤ 1 := by
    have hd : ‖q.2 - v₀.1‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hq_in.2
    have := norm_add_le v₀.1 (q.2 - v₀.1); simp only [add_sub_cancel] at this; linarith
  let u₁ : ClosedD2 := ⟨q.1, mem_closedBall_zero_iff.mpr hq1_le⟩
  let v₁ : ClosedD2 := ⟨q.2, mem_closedBall_zero_iff.mpr hq2_le⟩
  have hφ_u1 : φ u₁.1 = c := by
    dsimp only [φ]
    have h1 : χ u₁.1 = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hq_in.1)
    rw [h1, one_smul]
  have hMeet₁ : D'.disc.core u₁ = E.disc.core v₁ := by
    rw [hD'_core u₁, ← sub32_extMap_core_eq E.disc v₁]
    exact hqEq
  have hball_not_Ball : ∀ u : ClosedD2, u.1 ∈ Metric.ball u₀.1 (ρ / 2) → D'.disc.core u ∉ B_all := by
    intro u hu hmem
    have hφu : φ u.1 = c := by
      dsimp only [φ]; rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hu), one_smul]
    have hzu_ball : euc2ProdToEuc4 (u.1, c) ∈ Metric.ball z₀ r_ph :=
      hpair_in_ph u.1 c (lt_trans (by simpa [Metric.mem_ball, dist_eq_norm] using hu) (by linarith [hρ0])) le_rfl
    have hzu_ph : euc2ProdToEuc4 (u.1, c) ∈ ph.source := (hrph_sub hzu_ball).1.1
    have hpt : D'.disc.core u = D.disc.extMap (euc2ProdToEuc4 (u.1, c)) := by
      rw [hD'_core u, hφu]
    have hleft : ph.symm (e (D'.disc.core u)) = euc2ProdToEuc4 (u.1, c) := by
      rw [hpt]; exact ph.left_inv hzu_ph
    have hsnd : euc4SndCLM (ph.symm (e (D'.disc.core u))) = c := by
      rw [hleft]; change (euc4ToEuc2Prod (euc2ProdToEuc4 (u.1, c))).2 = c; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact hc_not_Z ⟨D'.disc.core u, hmem, hsnd⟩
  have hu1_not_Ball : D'.disc.core u₁ ∉ B_all := hball_not_Ball u₁ hq_in.1
  have hcl_ne_u0 : D.disc.core u₀ ∈ Z_bad → ∀ u : ClosedD2, u.1 ∈ Metric.closedBall u₀.1 ρ → D'.disc.core u ≠ D.disc.core u₀ := by
    intro hu0Z u hu hEq
    have hd : ‖u.1 - u₀.1‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hzu_ball : euc2ProdToEuc4 (u.1, φ u.1) ∈ Metric.ball z₀ r_ph :=
      hpair_in_ph u.1 (φ u.1) (by linarith [hρ0]) (hφ_norm_le_c u.1)
    have hz0_ball : z₀ ∈ Metric.ball z₀ r_ph := Metric.mem_ball_self hrph0
    rw [hD'_core u, ← sub32_extMap_core_eq D.disc u₀] at hEq
    have hzeq := ph.injOn (hrph_sub hzu_ball).1.1 (hrph_sub hz0_ball).1.1 (congrArg e hEq)
    have hu_eq : u.1 = u₀.1 := by
      have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hzeq
      simpa [z₀, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
    have hφ0 : φ u.1 = 0 := by
      have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hzeq
      simpa [z₀, euc4ToEuc2Prod_euc2ProdToEuc4] using h2
    have hc0 : c = 0 := by
      have hφu : φ u.1 = c := by
        dsimp only [φ]; rw [hu_eq, χ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hρ0).le), one_smul]
      exact hφu.symm.trans hφ0
    have h0Z : (0 : Euc 2) ∈ Z_c := by
      refine ⟨D.disc.core u₀, Or.inl hu0Z, ?_⟩
      rw [← sub32_extMap_core_eq D.disc u₀]
      change euc4SndCLM (ph.symm (ph z₀)) = 0
      rw [ph.left_inv (hrph_sub hz0_ball).1.1]
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀.1, 0))).2 = 0
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact hc_not_Z (hc0 ▸ h0Z)
  have hu1_noDP : ∀ u' : ClosedD2, D'.disc.core u' = D'.disc.core u₁ → u' = u₁ := by
    intro u' hEq
    by_cases hnear : ‖u'.1 - u₀.1‖ < 2 * ρ
    · have hz'_ball : euc2ProdToEuc4 (u'.1, φ u'.1) ∈ Metric.ball z₀ r_ph :=
        hpair_in_ph u'.1 (φ u'.1) hnear (hφ_norm_le_c u'.1)
      have hz1_ball : euc2ProdToEuc4 (u₁.1, φ u₁.1) ∈ Metric.ball z₀ r_ph :=
        hpair_in_ph u₁.1 (φ u₁.1)
          (lt_trans (by simpa [Metric.mem_ball, dist_eq_norm] using hq_in.1) (by linarith [hρ0]))
          (hφ_norm_le_c u₁.1)
      rw [hD'_core u', hD'_core u₁] at hEq
      have hpeq : ph (euc2ProdToEuc4 (u'.1, φ u'.1)) = ph (euc2ProdToEuc4 (u₁.1, φ u₁.1)) :=
        congrArg e hEq
      have hzeq := ph.injOn (hrph_sub hz'_ball).1.1 (hrph_sub hz1_ball).1.1 hpeq
      exact Subtype.ext (by
        have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hzeq
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h1)
    · push Not at hnear
      have hφ' : φ u'.1 = 0 := hφ_out_ball u'.1 (by linarith)
      have hDu' : D'.disc.core u' = D.disc.core u' := by
        rw [hD'_core u', hφ', sub32_extMap_core_eq D.disc u']
      have hDE : D.disc.core u' = E.disc.core v₁ := hDu'.symm.trans (hEq.trans hMeet₁)
      have hmemB : D'.disc.core u₁ ∈ B_all := by
        rw [← hEq, hDu']
        exact Or.inr ⟨(u', v₁), ⟨hnear, hDE⟩, rfl⟩
      exact False.elim (hu1_not_Ball hmemB)
  -- Conclusion 3: `D'.disc.doublePoints.Finite` via Case 1 (outside), Case 2 (ph injective), Case 3 (annulus), Case 4 (Sard regular value)!
  have hDP'_fin : D'.disc.doublePoints.Finite := by
    let K_c : Set ClosedD2 :=
      {y : ClosedD2 | 2 * ρ ≤ ‖y.1 - u₀.1‖ ∧
        ∃ x ∈ Metric.closedBall u₀.1 (ρ / 2), D.disc.extMap (euc2ProdToEuc4 (x, c)) = D.disc.core y}
    have hKc_cpt : IsCompact K_c := by
      have hImg_cpt : IsCompact ((fun x : Euc 2 => D.disc.extMap (euc2ProdToEuc4 (x, c))) '' Metric.closedBall u₀.1 (ρ / 2)) :=
        (isCompact_closedBall u₀.1 (ρ / 2)).image
          (D.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))
      have hcl : IsClosed K_c :=
        (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
          (hImg_cpt.isClosed.preimage D.disc.core.continuous)
      exact hcl.isCompact
    have hKc_fin : K_c.Finite := by
      -- Every `y ∈ K_c` lies in `U_out` with `g_out y.1 = c`, hence `fderiv ℝ g_out y.1` is bijective → isolated in `K_c`!
      have hiso : ∀ y : K_c, ∃ U : Set ClosedD2, IsOpen U ∧ y.1 ∈ U ∧ ∀ y' ∈ U ∩ K_c, y' = y.1 := by
        intro y
        obtain ⟨x, hx_cl, hxEq⟩ := y.2.2
        have hxc_ball : euc2ProdToEuc4 (x, c) ∈ Metric.ball z₀ r_ph :=
          hpair_in_ph x c (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_cl) (by linarith [hρ0])) le_rfl
        have hxc_V : euc2ProdToEuc4 (x, c) ∈ V_ph := hrph_sub hxc_ball
        have hy_esrc : discCoreMap4D D.disc y.1.1 ∈ e.source := by
          rw [discCoreMap4D_eq_core D.disc y.1, ← hxEq]; exact hxc_V.1.2
        have hy_eq_ph : e (discCoreMap4D D.disc y.1.1) = ph (euc2ProdToEuc4 (x, c)) := by
          rw [discCoreMap4D_eq_core D.disc y.1, ← hxEq]; rfl
        have hy_Wtgt : e (discCoreMap4D D.disc y.1.1) ∈ W_tgt := by
          rw [hy_eq_ph]
          exact ⟨ph.map_source hxc_V.1.1, by simp only [Set.mem_preimage]; rw [ph.left_inv hxc_V.1.1]; exact hxc_ball⟩
        have hy_Uout : y.1.1 ∈ U_out := ⟨hy_esrc, hy_Wtgt⟩
        have hg_y : g_out y.1.1 = c := by
          dsimp only [g_out]; rw [hy_eq_ph, ph.left_inv hxc_V.1.1]
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (x, c))).2 = c; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hbij_g : Function.Bijective (fderiv ℝ g_out y.1.1) := hc_reg y.1.1 hy_Uout hg_y
        have hg_at : ContDiffAt ℝ ∞ g_out y.1.1 := hg_out_cd.contDiffAt (hUout_open.mem_nhds hy_Uout)
        let Lg : Euc 2 ≃L[ℝ] Euc 2 :=
          (LinearEquiv.ofBijective (fderiv ℝ g_out y.1.1).toLinearMap hbij_g).toContinuousLinearEquiv
        have hg_strict : HasStrictFDerivAt g_out (Lg : Euc 2 →L[ℝ] Euc 2) y.1.1 := by
          have hL : (Lg : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ g_out y.1.1 := by ext v; rfl
          rw [hL]; exact hg_at.hasStrictFDerivAt_fderiv (by simp)
        let pg := hg_strict.toOpenPartialHomeomorph g_out
        refine ⟨Subtype.val ⁻¹' pg.source, pg.open_source.preimage continuous_subtype_val,
          hg_strict.mem_toOpenPartialHomeomorph_source, fun y' ⟨hy'src, hy'K⟩ => ?_⟩
        obtain ⟨x', hx'_cl, hx'Eq⟩ := hy'K.2
        have hx'c_ball : euc2ProdToEuc4 (x', c) ∈ Metric.ball z₀ r_ph :=
          hpair_in_ph x' c (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx'_cl) (by linarith [hρ0])) le_rfl
        have hg_y' : g_out y'.1 = c := by
          dsimp only [g_out]
          have hEq' : e (discCoreMap4D D.disc y'.1) = ph (euc2ProdToEuc4 (x', c)) := by
            rw [discCoreMap4D_eq_core D.disc y', ← hx'Eq]; rfl
          rw [hEq', ph.left_inv (hrph_sub hx'c_ball).1.1]
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (x', c))).2 = c; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact Subtype.ext (pg.injOn hy'src hg_strict.mem_toOpenPartialHomeomorph_source (hg_y'.trans hg_y.symm))
      choose U hU_open hyU hU_iso using hiso
      obtain ⟨t, ht_cov⟩ := hKc_cpt.elim_finite_subcover (fun y : K_c => U y) (fun y => hU_open y)
        (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hyU ⟨y, hy⟩⟩)
      refine (t.finite_toSet.image Subtype.val).subset fun y hy => ?_
      rcases mem_iUnion₂.mp (ht_cov hy) with ⟨b, hbt, hyUb⟩
      exact ⟨b, hbt, (hU_iso b y ⟨hyUb, hy⟩).symm⟩
    -- Map each `y ∈ K_c` to its UNIQUE partner `x ∈ closedBall u₀ (ρ/2)` via `ph.symm (e (D.disc.core y))`!
    let toPair : ClosedD2 → ClosedD2 × ClosedD2 := fun y =>
      let x0 := euc4FstCLM (ph.symm (e (D.disc.core y)))
      if hx : ‖x0‖ ≤ 1 then (⟨x0, mem_closedBall_zero_iff.mpr hx⟩, y) else (u₀, y)
    let S4 : Set (ClosedD2 × ClosedD2) := toPair '' K_c
    have hS4_fin : S4.Finite := hKc_fin.image toPair
    have hS4_swap_fin : (Prod.swap '' S4).Finite := hS4_fin.image Prod.swap
    refine ((hD_finDP.union hS4_fin).union hS4_swap_fin).subset ?_
    rintro ⟨x, y⟩ ⟨hxy_ne, hxy_eq⟩
    have hboth_near : ¬ (‖x.1 - u₀.1‖ < 2 * ρ ∧ ‖y.1 - u₀.1‖ < 2 * ρ) := by
      rintro ⟨hx, hy⟩
      have hzx := hpair_in_ph x.1 (φ x.1) hx (hφ_norm_le_c x.1)
      have hzy := hpair_in_ph y.1 (φ y.1) hy (hφ_norm_le_c y.1)
      rw [hD'_core x, hD'_core y] at hxy_eq
      have hzeq := ph.injOn (hrph_sub hzx).1.1 (hrph_sub hzy).1.1 (congrArg e hxy_eq)
      exact hxy_ne (Subtype.ext (by
        have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hzeq
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h1))
    have hcase4 : ∀ a b : ClosedD2, ‖a.1 - u₀.1‖ < ρ / 2 → 2 * ρ ≤ ‖b.1 - u₀.1‖ →
        D'.disc.core a = D'.disc.core b → (a, b) ∈ S4 := by
      intro a b ha hb hEq
      have hφa : φ a.1 = c := by
        dsimp only [φ]
        rw [χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_eq_norm]; exact ha.le), one_smul]
      have hφb : φ b.1 = 0 := hφ_out_ball b.1 (by linarith)
      have hEq' : D.disc.extMap (euc2ProdToEuc4 (a.1, c)) = D.disc.core b := by
        rw [hD'_core a, hD'_core b, hφa, hφb, sub32_extMap_core_eq D.disc b] at hEq
        exact hEq
      have hbK : b ∈ K_c := ⟨hb, a.1, by rw [Metric.mem_closedBall, dist_eq_norm]; exact ha.le, hEq'⟩
      refine ⟨b, hbK, ?_⟩
      have hza := hpair_in_ph a.1 c (by linarith) le_rfl
      have hfst : euc4FstCLM (ph.symm (e (D.disc.core b))) = a.1 := by
        rw [← hEq']; change euc4FstCLM (ph.symm (ph (euc2ProdToEuc4 (a.1, c)))) = a.1
        rw [ph.left_inv (hrph_sub hza).1.1]
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (a.1, c))).1 = a.1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      dsimp only [toPair]
      rw [dite_eq_left (by rw [hfst]; exact mem_closedBall_zero_iff.mp a.2)]
      exact Prod.ext (Subtype.ext hfst) rfl
    by_cases hx_out : ρ ≤ ‖x.1 - u₀.1‖
    · by_cases hy_out : ρ ≤ ‖y.1 - u₀.1‖
      · refine Or.inl (Or.inl ⟨hxy_ne, ?_⟩)
        rw [hD'_core x, hD'_core y, hφ_out_ball x.1 hx_out, hφ_out_ball y.1 hy_out,
          sub32_extMap_core_eq D.disc x, sub32_extMap_core_eq D.disc y] at hxy_eq
        exact hxy_eq
      · push Not at hy_out
        have hx_far : 2 * ρ ≤ ‖x.1 - u₀.1‖ := by
          by_contra hx2; push Not at hx2; exact hboth_near ⟨hx2, by linarith⟩
        by_cases hy_in : ‖y.1 - u₀.1‖ < ρ / 2
        · exact Or.inr ⟨(y, x), hcase4 y x hy_in hx_far hxy_eq.symm, rfl⟩
        · push Not at hy_in
          rw [hD'_core x, hD'_core y, hφ_out_ball x.1 hx_out] at hxy_eq
          exact False.elim (hεann (y, x) ⟨⟨hy_in, hy_out.le⟩, hx_far⟩ (φ y.1) 0
            (lt_of_le_of_lt (hφ_norm_le_c y.1) hc_ann) (by simpa using hεann0) hxy_eq.symm)
    · push Not at hx_out
      have hy_far : 2 * ρ ≤ ‖y.1 - u₀.1‖ := by
        by_contra hy2; push Not at hy2; exact hboth_near ⟨by linarith, hy2⟩
      by_cases hx_in : ‖x.1 - u₀.1‖ < ρ / 2
      · exact Or.inl (Or.inr (hcase4 x y hx_in hy_far hxy_eq))
      · push Not at hx_in
        rw [hD'_core x, hD'_core y, hφ_out_ball y.1 (by linarith)] at hxy_eq
        exact False.elim (hεann (x, y) ⟨⟨hx_in, hx_out.le⟩, hy_far⟩ (φ x.1) 0
          (lt_of_le_of_lt (hφ_norm_le_c x.1) hc_ann) (by simpa using hεann0) hxy_eq)
  exact ⟨r₀, ρ, hr₀_pos, hr₀_lt, φ, hφ_cd, hφ_supp, hφ_bd, hρ0, hρ_le_max, hφ_out_ball, hφ_c1,
    hDP'_fin, hCl_avoid', fun u hu hZ => hball_not_Ball u hu (Or.inl hZ), hcl_ne_u0,
    u₁, v₁, hq_in.1, hq_in.2, hMeet₁, fun hZ => hu1_not_Ball (Or.inl hZ), hu1_noDP⟩

end LocalSardShift

#print axioms sub32ConstControlRadius_chain2
#print axioms sub32_fill_transfer_of_close_loop
#print axioms sub32_whitneySegLoop_close_of_pert
#print axioms sub32_quant_transverse_stability_disc_pair
#print axioms sub32_exists_small_regular_value_avoiding_finite
#print axioms sub32_single_hit_sard_shift

end Poincare4DModern.Core
