import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.SkyscraperDesignFromThm18_10
import Submission.P4D.Poincare4DModern.Core.CapSeparationAndHeightRaising4D
import Submission.P4D.Poincare4DModern.Core.BKKPR16_1GeometricCasson4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Single-Neighborhood BKKPR Ch. 18 & Ch. 25–28 Skyscraper Standardness & Perturbed RBC Engine
(Behrens–Kalmár–Kim–Powell–Ray 2021, Chapters 18, 25, 26, 27, 28)

This module formalizes the single-neighborhood BKKPR Chapters 18 & 25–28 bridge turning a
squeezed skyscraper / 1-storey capped tower inside a single isolated compact 4D neighborhood
`N ⊆ M \ K_obs` into a `GeneralKirbySkyscraper b` and a `FlatFramedDiskEmbedding b` inside `N`:

1. **Part 1 — BKKPR §§28.4.1–28.4.2 Quantitative Word-Design Metric Bounds, Shrinking-Basis
   Oscillation, and Lemma 28.14 Automatic Shrinking**:
   - **`dist_wordDesignPoint_le`** & **`diam_wordDesignPoint_image_le`**: sharp metric bounds
     `dist (wordDesignPoint w p₁ t₁) (wordDesignPoint w p₂ t₂) ≤ dist p₁ p₂ + (1/3)^(|w|+1)`
     and `Metric.diam (wordDesignPoint w '' (A × I)) ≤ Metric.diam A + (1/3)^(|w|+1)`.
   - **`vanishing_oscillation_of_shrinking_open_basis`**: verifies the vanishing-oscillation
     criterion of `UniformFinWordDesign.ofVanishingOscillation` from any shrinking open-neighborhood
     basis.
   - **`automatic_shrinking_solidTorus_diam_tendsto_zero`** (**BKKPR Lemma 28.14**): for ANY
     `spec : RamifiedBWSpec` following `skyscraperStageHeight`, the Scholium 26.2 shrinking limit
     `G_inf : C(SolidTorus, SolidTorus)` maps every stage-`k` solid torus to sets whose diameters
     converge uniformly to `0` (`∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ T ∈ stage k, diam (G_inf '' T) < ε`).

2. **Part 2 — BKKPR §28.5 Whitehead Clasp Perturbation (Lemma 28.17, Scholium 28.18, Lemma 28.19)
   & General Perturbed Topological Red Blood Cells**:
   - Explicit BKKPR Figure 28.9 radial bump `bkkpr28_5_bump` and radial perturbation
     `bkkpr28_5_phi w dHat dTop : ClosedD2 → ℝ` pushing `B_{1/8}(+3/4, 0)` to Cantor radius `dTop`
     and `B_{1/8}(-3/4, 0)` to Cantor radius `dHat`.
   - **`bkkpr28_5_lemma_28_17_desingularize_disc`** (**BKKPR Lemma 28.17 + Scholium 28.18**):
     proves that ANY continuous immersed Whitehead spanning disc `Δ : ClosedD2 → SolidTorus` whose
     clasp self-intersections are separated by `B̊_{1/4}(±3/4, 0)` lifts under `bkkpr28_5_phi` to a
     genuine **topological embedding `ClosedD2 ↪ StandardHandleH`** inside
     `{p | ‖p.2‖ ∈ [dHat, dTop]} ⊆ {p | ‖p.2‖ ∈ (handleRadius w 1, handleRadius w 0)}`.
   - **`PerturbedRBCHoleData branch`**: general topological 4-ball-embedded Red Blood Cell holes⁺
     family in `handleCoreOpen ⊆ D² × D²`, unconditionally constructing
     `StandardHandleRBCData (HoleIndex branch)` and discharging **α-shrink (Prop. 28.21)** and
     **nowhere-dense singular image (Prop. 28.23)**.

3. **Part 3 — BKKPR Ch. 18 + Prop. 26.7 + Ch. 25 General Collar-Adding & Single-Neighborhood
   Skyscraper Design (`SingleNhdSkyscraperDesignData`)**:
   - **`kirbyCollarAddingData_of_general_prop26_7_quotient`**: builds `KirbyCollarAddingData` for
     arbitrary (including non-trivial interior) `CollaredDefiningSequence`s matching BKKPR
     Lemmas 25.1–25.3.
   - **`SingleNhdSkyscraperDesignData b N`**: single-neighborhood package combining a squeezed
     `EmbeddedSkyscraper b` (`Set.range ⊆ N`), a `SkyscraperBranchTree`, a `PerturbedRBCHoleData`,
     a finite-word collar bijection with shrinking-basis oscillation, and a Proposition 26.7 /
     Lemma 25.1 collar-adding quotient.
   - **`generalKirbySkyscraper_of_singleNhdDesign`** & **`flatFramedDiskEmbedding_of_singleNhdDesign`**:
     unconditionally builds `GeneralKirbySkyscraper b` and `FlatFramedDiskEmbedding b` inside `N`
     via BKKPR Theorem 27.1!

4. **Part 4 — Global Controlled DET Plug-In & Non-Vacuity Witnesses**:
   - **`exists_disjoint_flat_whitney_discs_of_gropes_and_singleNhdDesign`**: plugs directly into
     `BKKPR16_1GeometricCasson4D.exists_disjoint_flat_whitney_discs_of_gropes_and_local_skyscrapers`.
   - **`controlledDETOutput_of_separated_prop16_2_and_singleNhdDesign`**: plugs directly into
     `CapSeparationAndHeightRaising4D.controlledDETOutput_of_separated_prop16_2_and_local_skyscraper`.
   - Concrete non-vacuity witnesses for BKKPR Lemma 28.17 Whitehead clasp desingularization and
     non-empty branching `PerturbedRBCHoleData` inside `handleCoreOpen ⊆ D² × D²`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff

/-! ## Part 1 — Word-Design Metric Bounds, Shrinking-Basis Oscillation & Lemma 28.14 Automatic Shrinking -/

section WordDesignMetricAndAutoShrinking

/-- Quantitative Lipschitz-plus-Cantor-width metric bound for `wordDesignPoint w` in
`StandardHandleH = ClosedUnitBall 2 × ClosedUnitBall 2` (BKKPR §28.4.1–28.4.2). -/
theorem dist_wordDesignPoint_le (w : FinWord) (p₁ p₂ : SolidTorus) (t₁ t₂ : unitInterval) :
    dist (wordDesignPoint w p₁ t₁) (wordDesignPoint w p₂ t₂) ≤
      dist p₁ p₂ + (1 / 3 : ℝ) ^ (w.length + 1) := by
  have h1 : dist (wordDesignPoint w p₁ t₁).1 (wordDesignPoint w p₂ t₂).1 ≤ dist p₁ p₂ :=
    le_max_left _ _
  have hr₁_nn : 0 ≤ handleRadius w (t₁ : ℝ) := (handleRadius_pos_of_unit_I w t₁).le
  have hr₁_le1 : handleRadius w (t₁ : ℝ) ≤ 1 := handleRadius_le_one_of_unit_I w t₁
  have hdiff_r : |handleRadius w (t₁ : ℝ) - handleRadius w (t₂ : ℝ)| ≤
      (1 / 3 : ℝ) ^ (w.length + 1) := by
    have hm₁ := handleRadius_mem_handleCantorInterval_of_unit w t₁
    have hm₂ := handleRadius_mem_handleCantorInterval_of_unit w t₂
    have hwidth : handleRadius w 0 - handleRadius w 1 = (1 / 3 : ℝ) ^ (w.length + 1) := by
      rw [handleRadius, handleRadius, cantorWidth, pow_succ]
      ring
    rw [abs_le]
    exact ⟨by linarith [hm₁.1, hm₂.2], by linarith [hm₁.2, hm₂.1]⟩
  have h2 : dist (wordDesignPoint w p₁ t₁).2 (wordDesignPoint w p₂ t₂).2 ≤
      dist p₁ p₂ + (1 / 3 : ℝ) ^ (w.length + 1) := by
    change dist (handleRadius w (t₁ : ℝ) • p₁.2.1) (handleRadius w (t₂ : ℝ) • p₂.2.1) ≤ _
    rw [dist_eq_norm]
    have hsplit : handleRadius w (t₁ : ℝ) • p₁.2.1 - handleRadius w (t₂ : ℝ) • p₂.2.1 =
        handleRadius w (t₁ : ℝ) • (p₁.2.1 - p₂.2.1) +
        (handleRadius w (t₁ : ℝ) - handleRadius w (t₂ : ℝ)) • p₂.2.1 := by
      rw [smul_sub, sub_smul]
      abel
    rw [hsplit]
    have hnorm2 : ‖p₂.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p₂.2.2
    have hdp2 : ‖p₁.2.1 - p₂.2.1‖ ≤ dist p₁ p₂ := by
      have : dist p₁.2 p₂.2 ≤ dist p₁ p₂ := le_max_right _ _
      rwa [Subtype.dist_eq, dist_eq_norm] at this
    calc ‖handleRadius w (t₁ : ℝ) • (p₁.2.1 - p₂.2.1) +
            (handleRadius w (t₁ : ℝ) - handleRadius w (t₂ : ℝ)) • p₂.2.1‖
        ≤ ‖handleRadius w (t₁ : ℝ) • (p₁.2.1 - p₂.2.1)‖ +
          ‖(handleRadius w (t₁ : ℝ) - handleRadius w (t₂ : ℝ)) • p₂.2.1‖ := norm_add_le _ _
      _ = handleRadius w (t₁ : ℝ) * ‖p₁.2.1 - p₂.2.1‖ +
          |handleRadius w (t₁ : ℝ) - handleRadius w (t₂ : ℝ)| * ‖p₂.2.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr₁_nn]
      _ ≤ 1 * dist p₁ p₂ + (1 / 3 : ℝ) ^ (w.length + 1) * 1 := by
            rw [hnorm2]
            have hmul : handleRadius w (t₁ : ℝ) * ‖p₁.2.1 - p₂.2.1‖ ≤ 1 * dist p₁ p₂ :=
              mul_le_mul hr₁_le1 hdp2 (norm_nonneg _) zero_le_one
            linarith
      _ = dist p₁ p₂ + (1 / 3 : ℝ) ^ (w.length + 1) := by ring
  have hpow_nn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (w.length + 1) := by positivity
  exact max_le (by linarith) h2

/-- **BKKPR §28.4.2 Word-Collar Diameter Bound**:
The diameter in `StandardHandleH` of any `wordDesignPoint w` collar over `A ⊆ SolidTorus` is at
most `Metric.diam A + (1 / 3) ^ (w.length + 1)`. -/
theorem diam_wordDesignPoint_image_le (w : FinWord) {A : Set SolidTorus}
    (hA : Bornology.IsBounded A) :
    Metric.diam (Function.uncurry (wordDesignPoint w) '' (A ×ˢ Set.univ)) ≤
      Metric.diam A + (1 / 3 : ℝ) ^ (w.length + 1) := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨⟨p₁, t₁⟩, ⟨hp₁, -⟩, rfl⟩ _ ⟨⟨p₂, t₂⟩, ⟨hp₂, -⟩, rfl⟩
  exact (dist_wordDesignPoint_le w p₁ p₂ t₁ t₂).trans
    (add_le_add (Metric.dist_le_diam_of_mem hA hp₁ hp₂) le_rfl)

/-- **Shrinking-Open-Basis Vanishing Oscillation Criterion**:
On any metric spaces `(X, Y)` with subset `A ⊆ X`, if every point `x : X` and every `ε > 0` admits
an open neighborhood `U` of `x` in `X` on which `f : A → Y` varies by `< ε`, then `f` satisfies the
exact pointwise metric vanishing-oscillation hypothesis of
`UniformFinWordDesign.ofVanishingOscillation`! -/
theorem vanishing_oscillation_of_shrinking_open_basis
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {A : Set X} {f : A → Y}
    (hbasis : ∀ (x : X) (ε : ℝ), 0 < ε → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ a₁ a₂ : A, a₁.1 ∈ U → a₂.1 ∈ U → dist (f a₁) (f a₂) < ε) :
    ∀ (x : X) (ε : ℝ), 0 < ε → ∃ δ > 0,
      ∀ a₁ a₂ : A, dist a₁.1 x < δ → dist a₂.1 x < δ → dist (f a₁) (f a₂) < ε := by
  intro x ε hε
  obtain ⟨U, hU_open, hxU, hU_osc⟩ := hbasis x ε hε
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
  exact ⟨δ, hδ_pos, fun a₁ a₂ h1 h2 => hU_osc a₁ a₂ (hball h1) (hball h2)⟩

/-- **BKKPR Lemma 28.14 (Quantitative Automatic Shrinking Diameter Decay on `SolidTorus`)**:
For ANY `spec : RamifiedBWSpec` following the skyscraper stage-height schedule
`spec.sched = bwSchedule skyscraperStageHeight`, the Scholium 26.2 shrinking limit
`G_inf : C(SolidTorus, SolidTorus)` satisfies uniform stage-diameter decay to `0`:
`∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ T ∈ spec.definingSequence.stage k, Metric.diam (G_inf '' T) < ε`!
Combined with `diam_wordDesignPoint_image_le`, every nested `wordDesignPoint` collar neighborhood
of an infinite-word endpoint shrinks uniformly to diameter `< ε` in `StandardHandleH`! -/
theorem automatic_shrinking_solidTorus_diam_tendsto_zero
    (spec : RamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight) :
    ∃ (G_inf : C(SolidTorus, SolidTorus))
      (e : spec.definingSequence.decomp.QuotSpace ≃ₜ SolidTorus),
      Function.Surjective G_inf ∧
      (∀ x ∈ solidTorusBoundary, G_inf x = x) ∧
      (∀ x y : SolidTorus, G_inf x = G_inf y ↔ spec.definingSequence.decomp.rel x y) ∧
      (∀ x : SolidTorus, e (spec.definingSequence.decomp.proj x) = G_inf x) ∧
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ T ∈ spec.definingSequence.stage k,
        Metric.diam (G_inf '' T) < ε) := by
  classical
  obtain ⟨_, G_inf, e, _, _, hsurj, _, hfixB, hfib, hfac, _⟩ :=
    bw_automatic_shrinking_from_stageHeight spec hsched
  refine ⟨G_inf, e, hsurj, hfixB, hfib, hfac, ?_⟩
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hbad_pair : ∀ n : ℕ, ∃ (k : ℕ) (T : Set SolidTorus) (x y : SolidTorus),
      n ≤ k ∧ T ∈ spec.definingSequence.stage k ∧ x ∈ T ∧ y ∈ T ∧
      ε / 2 ≤ dist (G_inf x) (G_inf y) := by
    intro n
    obtain ⟨k, hnk, T, hTk, hdiam_ge⟩ := hnot n
    by_contra hall
    push Not at hall
    have hdiam_le : Metric.diam (G_inf '' T) ≤ ε / 2 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x, hxT, rfl⟩ _ ⟨y, hyT, rfl⟩
      exact (hall k T x y hnk hTk hxT hyT).le
    linarith
  choose kn Tn xn yn hkn_ge hTn_mem hxn_mem hyn_mem hdist_ge using hbad_pair
  obtain ⟨⟨x₀, y₀⟩, -, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (SolidTorus × SolidTorus))).tendsto_subseq
      (fun n : ℕ => Set.mem_univ (xn n, yn n))
  have hx_tend : Tendsto (fun m => xn (φ m)) atTop (𝓝 x₀) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hy_tend : Tendsto (fun m => yn (φ m)) atTop (𝓝 y₀) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hdist0 : ε / 2 ≤ dist (G_inf x₀) (G_inf y₀) := by
    have hdt : Tendsto (fun m => dist (G_inf (xn (φ m))) (G_inf (yn (φ m)))) atTop
        (𝓝 (dist (G_inf x₀) (G_inf y₀))) :=
      (G_inf.continuous.continuousAt.tendsto.comp hx_tend).dist
        (G_inf.continuous.continuousAt.tendsto.comp hy_tend)
    exact ge_of_tendsto' hdt fun m => hdist_ge (φ m)
  have hsame_stage : ∀ s : ℕ, ∃ U ∈ spec.definingSequence.stage s, x₀ ∈ U ∧ y₀ ∈ U := by
    intro s
    have hex_U : ∀ m : ℕ, s ≤ m → ∃ U ∈ spec.definingSequence.stage s,
        xn (φ m) ∈ U ∧ yn (φ m) ∈ U := by
      intro m hsm
      have hs_le : s ≤ kn (φ m) := le_trans (le_trans hsm (hφ_mono.id_le m)) (hkn_ge (φ m))
      obtain ⟨U, hUs, hsub⟩ :=
        spec.definingSequence.exists_ancestor hs_le (hTn_mem (φ m))
      exact ⟨U, hUs, hsub (hxn_mem (φ m)), hsub (hyn_mem (φ m))⟩
    have hinf_mem : ∃ U ∈ spec.definingSequence.stage s,
        {m : ℕ | s ≤ m ∧ xn (φ m) ∈ U ∧ yn (φ m) ∈ U}.Infinite := by
      by_contra hfin
      push Not at hfin
      have hU_fin : (⋃ U ∈ spec.definingSequence.stage s,
          {m : ℕ | s ≤ m ∧ xn (φ m) ∈ U ∧ yn (φ m) ∈ U}).Finite :=
        (spec.definingSequence.stage s).finite_toSet.biUnion fun U hU => hfin U hU
      have hcov : {m : ℕ | s ≤ m} ⊆ ⋃ U ∈ spec.definingSequence.stage s,
          {m : ℕ | s ≤ m ∧ xn (φ m) ∈ U ∧ yn (φ m) ∈ U} := by
        intro m hsm
        obtain ⟨U, hUs, hxU, hyU⟩ := hex_U m hsm
        exact mem_iUnion₂.mpr ⟨U, hUs, hsm, hxU, hyU⟩
      have hge_inf : {m : ℕ | s ≤ m}.Infinite := Set.infinite_of_forall_exists_gt fun a =>
        ⟨max a s + 1, le_trans (le_max_right a s) (Nat.le_succ _),
          lt_of_le_of_lt (le_max_left a s) (Nat.lt_succ_self _)⟩
      exact hge_inf (hU_fin.subset hcov)
    obtain ⟨U, hUs, hU_inf⟩ := hinf_mem
    have hU_closed : IsClosed U := (spec.definingSequence.compact s U hUs).isClosed
    have hmem_of_inf : ∀ {z : SolidTorus} {seq : ℕ → SolidTorus},
        Tendsto seq atTop (𝓝 z) →
        (∀ N : ℕ, ∃ m ≥ N, seq m ∈ U) → z ∈ U := by
      intro z seq hz hfreq
      rw [← hU_closed.closure_eq, Metric.mem_closure_iff]
      intro r hr
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz r hr
      obtain ⟨m, hmN, hmU⟩ := hfreq N
      exact ⟨seq m, hmU, by rw [dist_comm]; exact hN m hmN⟩
    have hfreq_x : ∀ N : ℕ, ∃ m ≥ N, xn (φ m) ∈ U := fun N => by
      obtain ⟨m, hm, hgt⟩ := hU_inf.exists_gt N
      exact ⟨m, hgt.le, hm.2.1⟩
    have hfreq_y : ∀ N : ℕ, ∃ m ≥ N, yn (φ m) ∈ U := fun N => by
      obtain ⟨m, hm, hgt⟩ := hU_inf.exists_gt N
      exact ⟨m, hgt.le, hm.2.2⟩
    exact ⟨U, hUs, hmem_of_inf hx_tend hfreq_x, hmem_of_inf hy_tend hfreq_y⟩
  have hrel : spec.definingSequence.decomp.rel x₀ y₀ :=
    (spec.definingSequence.rel_iff).mpr (Or.inr hsame_stage)
  have hGeq : G_inf x₀ = G_inf y₀ := (hfib x₀ y₀).mpr hrel
  rw [hGeq, dist_self] at hdist0
  linarith

/-- **BKKPR Lemma 28.14 Combined Word-Collar Diameter Decay**:
Combining `automatic_shrinking_solidTorus_diam_tendsto_zero` with `diam_wordDesignPoint_image_le`:
for ANY `spec : RamifiedBWSpec` following `skyscraperStageHeight`, as both stage depth `k` and
word length `|w|` grow, the `wordDesignPoint w` collars over `G_inf '' T` (`T ∈ stage k`) shrink
uniformly to diameter `< ε` in `StandardHandleH`! -/
theorem automatic_shrinking_wordDesign_diam_tendsto_zero
    (spec : RamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight) :
    ∃ G_inf : C(SolidTorus, SolidTorus),
      (∀ x y : SolidTorus, G_inf x = G_inf y ↔ spec.definingSequence.decomp.rel x y) ∧
      ∀ ε > 0, ∃ K : ℕ, ∀ (w : FinWord) (k : ℕ), K ≤ w.length → K ≤ k →
        ∀ T ∈ spec.definingSequence.stage k,
          Metric.diam (Function.uncurry (wordDesignPoint w) '' ((G_inf '' T) ×ˢ Set.univ)) < ε := by
  obtain ⟨G_inf, _, _, _, hfib, _, hdiam⟩ :=
    automatic_shrinking_solidTorus_diam_tendsto_zero spec hsched
  refine ⟨G_inf, hfib, fun ε hε => ?_⟩
  obtain ⟨K₁, hK₁⟩ := hdiam (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 3 : ℝ) < 1 by norm_num)
  refine ⟨max K₁ K₂, fun w k hw hk T hT => ?_⟩
  have h1 : Metric.diam (G_inf '' T) < ε / 2 := hK₁ k (le_trans (le_max_left _ _) hk) T hT
  have h2 : (1 / 3 : ℝ) ^ (w.length + 1) < ε / 2 := by
    have hpow_le : (1 / 3 : ℝ) ^ (w.length + 1) ≤ (1 / 3 : ℝ) ^ K₂ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact lt_of_le_of_lt hpow_le hK₂
  have hbd : Bornology.IsBounded (G_inf '' T) :=
    ((spec.definingSequence.compact k T hT).image G_inf.continuous).isBounded
  exact lt_of_le_of_lt (diam_wordDesignPoint_image_le w hbd) (by linarith)

end WordDesignMetricAndAutoShrinking

/-! ## Part 2 — BKKPR §28.5 Whitehead Clasp Perturbation (Lemma 28.17) & Perturbed Topological RBCs -/

section PerturbedWhiteheadDiscAndRBCs

/-- Positive clasp-disc center `(+3/4, 0) ∈ D²` in BKKPR Figure 28.8(b) & 28.9. -/
def claspCenterPos : Euc 2 := mkEuc2 (3 / 4) 0

/-- Negative clasp-disc center `(-3/4, 0) ∈ D²` in BKKPR Figure 28.8(b) & 28.9. -/
def claspCenterNeg : Euc 2 := mkEuc2 (-(3 / 4)) 0

/-- The open radius-`1/4` disc `B̊_{1/4}(+3/4, 0)` in `ClosedD2` (BKKPR §28.5, p. 431). -/
def claspOpenBallPos : Set ClosedD2 :=
  {s : ClosedD2 | dist (s : Euc 2) claspCenterPos < 1 / 4}

/-- The open radius-`1/4` disc `B̊_{1/4}(-3/4, 0)` in `ClosedD2` (BKKPR §28.5, p. 431). -/
def claspOpenBallNeg : Set ClosedD2 :=
  {s : ClosedD2 | dist (s : Euc 2) claspCenterNeg < 1 / 4}

lemma dist_claspCenterPos_claspCenterNeg : dist claspCenterPos claspCenterNeg = 3 / 2 := by
  rw [dist_eq_norm]
  have hsq : ‖claspCenterPos - claspCenterNeg‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
    rw [euc2_norm_sq]
    change (claspCenterPos 0 - claspCenterNeg 0) ^ 2 + (claspCenterPos 1 - claspCenterNeg 1) ^ 2 = _
    simp [claspCenterPos, claspCenterNeg]
    norm_num
  nlinarith [norm_nonneg (claspCenterPos - claspCenterNeg)]

/-- The two open clasp balls `B̊_{1/4}(+3/4, 0)` and `B̊_{1/4}(-3/4, 0)` are completely disjoint! -/
theorem disjoint_claspOpenBalls : Disjoint claspOpenBallPos claspOpenBallNeg := by
  rw [Set.disjoint_left]
  intro s hsPos hsNeg
  have htri : dist claspCenterPos claspCenterNeg ≤
      dist claspCenterPos (s : Euc 2) + dist (s : Euc 2) claspCenterNeg :=
    dist_triangle _ _ _
  rw [dist_claspCenterPos_claspCenterNeg, dist_comm claspCenterPos] at htri
  linarith [show dist (s : Euc 2) claspCenterPos < 1 / 4 from hsPos,
    show dist (s : Euc 2) claspCenterNeg < 1 / 4 from hsNeg]

/-- Explicit piecewise-linear radial bump function `b_c : D² → [0, 1]` matching BKKPR Figure 28.9:
`b_c ≡ 1` on `B_{1/8}(c)`, `b_c > 0` on `B̊_{1/4}(c)`, and `b_c ≡ 0` outside `B̊_{1/4}(c)`. -/
def bkkpr28_5_bump (c : Euc 2) (s : ClosedD2) : ℝ :=
  max 0 (min 1 (2 - 8 * dist (s : Euc 2) c))

lemma continuous_bkkpr28_5_bump (c : Euc 2) : Continuous (bkkpr28_5_bump c) := by
  unfold bkkpr28_5_bump
  exact continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_const.mul (continuous_subtype_val.dist continuous_const))))

lemma bkkpr28_5_bump_nonneg (c : Euc 2) (s : ClosedD2) : 0 ≤ bkkpr28_5_bump c s :=
  le_max_left _ _

lemma bkkpr28_5_bump_le_one (c : Euc 2) (s : ClosedD2) : bkkpr28_5_bump c s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma bkkpr28_5_bump_eq_one_of_le (c : Euc 2) {s : ClosedD2} (h : dist (s : Euc 2) c ≤ 1 / 8) :
    bkkpr28_5_bump c s = 1 := by
  unfold bkkpr28_5_bump
  have hge : (1 : ℝ) ≤ 2 - 8 * dist (s : Euc 2) c := by linarith
  rw [min_eq_left hge, max_eq_right zero_le_one]

lemma bkkpr28_5_bump_pos_iff (c : Euc 2) (s : ClosedD2) :
    0 < bkkpr28_5_bump c s ↔ dist (s : Euc 2) c < 1 / 4 := by
  unfold bkkpr28_5_bump
  constructor
  · intro h
    rcases lt_max_iff.mp h with h0 | h1
    · linarith
    · linarith [(lt_min_iff.mp h1).2]
  · intro h
    exact lt_max_of_lt_right (lt_min zero_lt_one (by linarith))

lemma bkkpr28_5_bump_eq_zero_of_ge (c : Euc 2) {s : ClosedD2} (h : 1 / 4 ≤ dist (s : Euc 2) c) :
    bkkpr28_5_bump c s = 0 := by
  unfold bkkpr28_5_bump
  have hle : 2 - 8 * dist (s : Euc 2) c ≤ 0 := by linarith
  rw [min_eq_right (by linarith : 2 - 8 * dist (s : Euc 2) c ≤ 1), max_eq_left hle]

/-- **BKKPR §28.5 Radial Perturbation Map `ϕ_w : D² → [dHat, dTop]` (p. 432)**:
Pushes `B_{1/8}(+3/4, 0)` up to Cantor radius `dTop`, pushes `B_{1/8}(-3/4, 0)` down to Cantor
radius `dHat`, and keeps `D² \ (B̊_{1/4}(+3/4, 0) ∪ B̊_{1/4}(-3/4, 0))` fixed at `gapMidRadius w`. -/
def bkkpr28_5_phi (w : FinWord) (dHat dTop : ℝ) (s : ClosedD2) : ℝ :=
  gapMidRadius w +
    bkkpr28_5_bump claspCenterPos s * (dTop - gapMidRadius w) +
    bkkpr28_5_bump claspCenterNeg s * (dHat - gapMidRadius w)

lemma continuous_bkkpr28_5_phi (w : FinWord) (dHat dTop : ℝ) :
    Continuous (bkkpr28_5_phi w dHat dTop) := by
  unfold bkkpr28_5_phi
  exact (continuous_const.add ((continuous_bkkpr28_5_bump claspCenterPos).mul continuous_const)).add
    ((continuous_bkkpr28_5_bump claspCenterNeg).mul continuous_const)

lemma bkkpr28_5_phi_mem_Icc (w : FinWord) {dHat dTop : ℝ}
    (hlo : dHat ≤ gapMidRadius w) (hhi : gapMidRadius w ≤ dTop) (s : ClosedD2) :
    bkkpr28_5_phi w dHat dTop s ∈ Set.Icc dHat dTop := by
  unfold bkkpr28_5_phi
  have hp0 := bkkpr28_5_bump_nonneg claspCenterPos s
  have hp1 := bkkpr28_5_bump_le_one claspCenterPos s
  have hn0 := bkkpr28_5_bump_nonneg claspCenterNeg s
  have hn1 := bkkpr28_5_bump_le_one claspCenterNeg s
  constructor <;> nlinarith

lemma bkkpr28_5_phi_eq_dTop_of_posBall (w : FinWord) (dHat dTop : ℝ) {s : ClosedD2}
    (hs : dist (s : Euc 2) claspCenterPos ≤ 1 / 8) :
    bkkpr28_5_phi w dHat dTop s = dTop := by
  have hsPos : s ∈ claspOpenBallPos := lt_of_le_of_lt hs (by norm_num)
  have hsNotNeg : ¬ (dist (s : Euc 2) claspCenterNeg < 1 / 4) := fun h =>
    Set.disjoint_left.mp disjoint_claspOpenBalls hsPos h
  unfold bkkpr28_5_phi
  rw [bkkpr28_5_bump_eq_one_of_le claspCenterPos hs,
    bkkpr28_5_bump_eq_zero_of_ge claspCenterNeg (not_lt.mp hsNotNeg)]
  ring

lemma bkkpr28_5_phi_eq_dHat_of_negBall (w : FinWord) (dHat dTop : ℝ) {s : ClosedD2}
    (hs : dist (s : Euc 2) claspCenterNeg ≤ 1 / 8) :
    bkkpr28_5_phi w dHat dTop s = dHat := by
  have hsNeg : s ∈ claspOpenBallNeg := lt_of_le_of_lt hs (by norm_num)
  have hsNotPos : ¬ (dist (s : Euc 2) claspCenterPos < 1 / 4) := fun h =>
    Set.disjoint_left.mp disjoint_claspOpenBalls h hsNeg
  unfold bkkpr28_5_phi
  rw [bkkpr28_5_bump_eq_zero_of_ge claspCenterPos (not_lt.mp hsNotPos),
    bkkpr28_5_bump_eq_one_of_le claspCenterNeg hs]
  ring

lemma bkkpr28_5_phi_gt_mid_iff (w : FinWord) {dHat dTop : ℝ}
    (hlo : dHat < gapMidRadius w) (hhi : gapMidRadius w < dTop) (s : ClosedD2) :
    gapMidRadius w < bkkpr28_5_phi w dHat dTop s ↔ s ∈ claspOpenBallPos := by
  unfold bkkpr28_5_phi
  constructor
  · intro hgt
    by_contra hnot
    have hp0 : bkkpr28_5_bump claspCenterPos s = 0 :=
      bkkpr28_5_bump_eq_zero_of_ge claspCenterPos (not_lt.mp hnot)
    rw [hp0, zero_mul, add_zero] at hgt
    have hn0 := bkkpr28_5_bump_nonneg claspCenterNeg s
    nlinarith
  · intro hsPos
    have hsNotNeg : ¬ (dist (s : Euc 2) claspCenterNeg < 1 / 4) := fun h =>
      Set.disjoint_left.mp disjoint_claspOpenBalls hsPos h
    have hn0 : bkkpr28_5_bump claspCenterNeg s = 0 :=
      bkkpr28_5_bump_eq_zero_of_ge claspCenterNeg (not_lt.mp hsNotNeg)
    have hpPos : 0 < bkkpr28_5_bump claspCenterPos s :=
      (bkkpr28_5_bump_pos_iff claspCenterPos s).mpr hsPos
    rw [hn0, zero_mul, add_zero]
    nlinarith

lemma bkkpr28_5_phi_lt_mid_iff (w : FinWord) {dHat dTop : ℝ}
    (hlo : dHat < gapMidRadius w) (hhi : gapMidRadius w < dTop) (s : ClosedD2) :
    bkkpr28_5_phi w dHat dTop s < gapMidRadius w ↔ s ∈ claspOpenBallNeg := by
  unfold bkkpr28_5_phi
  constructor
  · intro hlt
    by_contra hnot
    have hn0 : bkkpr28_5_bump claspCenterNeg s = 0 :=
      bkkpr28_5_bump_eq_zero_of_ge claspCenterNeg (not_lt.mp hnot)
    rw [hn0, zero_mul, add_zero] at hlt
    have hp0 := bkkpr28_5_bump_nonneg claspCenterPos s
    nlinarith
  · intro hsNeg
    have hsNotPos : ¬ (dist (s : Euc 2) claspCenterPos < 1 / 4) := fun h =>
      Set.disjoint_left.mp disjoint_claspOpenBalls h hsNeg
    have hp0 : bkkpr28_5_bump claspCenterPos s = 0 :=
      bkkpr28_5_bump_eq_zero_of_ge claspCenterPos (not_lt.mp hsNotPos)
    have hnPos : 0 < bkkpr28_5_bump claspCenterNeg s :=
      (bkkpr28_5_bump_pos_iff claspCenterNeg s).mpr hsNeg
    rw [hp0, zero_mul, add_zero]
    nlinarith

/-- **BKKPR Lemma 28.17 + Scholium 28.18 (Perturbed Whitehead Spanning Disc Desingularization)**:
Given ANY finite binary word `w`, Cantor perturbation radii `dHat < gapMidRadius w < dTop` inside
`(handleRadius w 1, handleRadius w 0)` (as produced by `exists_cantor_perturbation_pairs`), and ANY
continuous immersed spanning disc `Δ : ClosedD2 → SolidTorus` whose clasp self-intersections are
separated by the two open clasp balls `claspOpenBallPos = B̊_{1/4}(+3/4, 0)` and
`claspOpenBallNeg = B̊_{1/4}(-3/4, 0)` (matching BKKPR Figure 28.8(b)), lifting `Δ` along the
explicit radial perturbation `bkkpr28_5_phi w dHat dTop` produces a **TOPOLOGICAL EMBEDDING
`Δ̃ : ClosedD2 ↪ StandardHandleH`** lying entirely inside
`{p | ‖p.2‖ ∈ Set.Icc dHat dTop} ⊆ {p | ‖p.2‖ ∈ Set.Ioo (handleRadius w 1) (handleRadius w 0)}`! -/
theorem bkkpr28_5_lemma_28_17_desingularize_disc
    (w : FinWord) {dHat dTop : ℝ}
    (hdHat_pos : 0 < dHat) (hdHat_lt : dHat < gapMidRadius w)
    (hdTop_gt : gapMidRadius w < dTop) (hdTop_le1 : dTop ≤ 1)
    (Δ : ClosedD2 → SolidTorus) (hΔ_cont : Continuous Δ)
    (hsep : ∀ s₁ s₂ : ClosedD2, s₁ ≠ s₂ → Δ s₁ = Δ s₂ →
      (s₁ ∈ claspOpenBallPos ∧ s₂ ∉ claspOpenBallPos) ∨
      (s₂ ∈ claspOpenBallPos ∧ s₁ ∉ claspOpenBallPos) ∨
      (s₁ ∈ claspOpenBallNeg ∧ s₂ ∉ claspOpenBallNeg) ∨
      (s₂ ∈ claspOpenBallNeg ∧ s₁ ∉ claspOpenBallNeg)) :
    let Δ' : ClosedD2 → StandardHandleH := fun s =>
      radialHandlePoint (Δ s) (bkkpr28_5_phi w dHat dTop s)
        (le_trans hdHat_pos.le (bkkpr28_5_phi_mem_Icc w hdHat_lt.le hdTop_gt.le s).1)
        (le_trans (bkkpr28_5_phi_mem_Icc w hdHat_lt.le hdTop_gt.le s).2 hdTop_le1)
    Topology.IsEmbedding Δ' ∧
    (∀ s : ClosedD2, ‖((Δ' s).2 : Euc 2)‖ ∈ Set.Icc dHat dTop) ∧
    (∀ s : ClosedD2, dist (s : Euc 2) claspCenterPos ≤ 1 / 8 → ‖((Δ' s).2 : Euc 2)‖ = dTop) ∧
    (∀ s : ClosedD2, dist (s : Euc 2) claspCenterNeg ≤ 1 / 8 → ‖((Δ' s).2 : Euc 2)‖ = dHat) := by
  intro Δ'
  have hcont : Continuous Δ' := by
    refine Continuous.prodMk (continuous_fst.comp hΔ_cont) (Continuous.subtype_mk ?_ _)
    exact (continuous_bkkpr28_5_phi w dHat dTop).smul
      (continuous_subtype_val.comp (continuous_snd.comp hΔ_cont))
  have hinj : Function.Injective Δ' := by
    intro s₁ s₂ hEq
    by_contra hne
    have hpos₁ : 0 < bkkpr28_5_phi w dHat dTop s₁ :=
      lt_of_lt_of_le hdHat_pos (bkkpr28_5_phi_mem_Icc w hdHat_lt.le hdTop_gt.le s₁).1
    obtain ⟨hΔeq, hφeq⟩ := radialHandlePoint_inj_of_pos hpos₁ hEq
    rcases hsep s₁ s₂ hne hΔeq with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩
    · have hgt := (bkkpr28_5_phi_gt_mid_iff w hdHat_lt hdTop_gt s₁).mpr h1
      exact h2 ((bkkpr28_5_phi_gt_mid_iff w hdHat_lt hdTop_gt s₂).mp (hφeq ▸ hgt))
    · have hgt := (bkkpr28_5_phi_gt_mid_iff w hdHat_lt hdTop_gt s₂).mpr h2
      exact h1 ((bkkpr28_5_phi_gt_mid_iff w hdHat_lt hdTop_gt s₁).mp (hφeq.symm ▸ hgt))
    · have hlt := (bkkpr28_5_phi_lt_mid_iff w hdHat_lt hdTop_gt s₁).mpr h1
      exact h2 ((bkkpr28_5_phi_lt_mid_iff w hdHat_lt hdTop_gt s₂).mp (hφeq ▸ hlt))
    · have hlt := (bkkpr28_5_phi_lt_mid_iff w hdHat_lt hdTop_gt s₂).mpr h2
      exact h1 ((bkkpr28_5_phi_lt_mid_iff w hdHat_lt hdTop_gt s₁).mp (hφeq.symm ▸ hlt))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine ⟨(hcont.isClosedEmbedding hinj).isEmbedding, ?_, ?_, ?_⟩
  · intro s
    rw [norm_snd_radialHandlePoint]
    exact bkkpr28_5_phi_mem_Icc w hdHat_lt.le hdTop_gt.le s
  · intro s hs
    rw [norm_snd_radialHandlePoint]
    exact bkkpr28_5_phi_eq_dTop_of_posBall w dHat dTop hs
  · intro s hs
    rw [norm_snd_radialHandlePoint]
    exact bkkpr28_5_phi_eq_dHat_of_negBall w dHat dTop hs

/-- **General Ball-Embedded Perturbed Topological Red Blood Cell Holes⁺ Family (BKKPR §28.5 &
Lemma 26.3)**:
Packages ANY finite-multiplicity family `branch : FinWord → ℕ` of 4-ball embeddings
`ballEmb idx : ClosedUnitBall 4 ↪ StandardHandleH` separated by pairwise disjoint open shells
`shell idx ⊆ handleCoreOpen` whose diameters decay to `0` with word length `|w| → ∞`.
Unconditionally produces topological Red Blood Cells `hole idx := ballEmb idx '' ModelRBC`,
a complete `StandardHandleRBCData (HoleIndex branch)`, **α-shrink (Prop. 28.21)**, and
**nowhere-dense singular image (Prop. 28.23)**! -/
structure PerturbedRBCHoleData (branch : FinWord → ℕ) where
  /-- Pairwise disjoint open separating neighborhoods in `handleCoreOpen`. -/
  shell : HoleIndex branch → Set StandardHandleH
  shell_open : ∀ idx, IsOpen (shell idx)
  shell_core : ∀ idx, shell idx ⊆ handleCoreOpen
  shell_disjoint : Pairwise fun idx₁ idx₂ => Disjoint (shell idx₁) (shell idx₂)
  /-- Topological 4-ball embedding carrying `ModelRBC` to the perturbed topological RBC `hole⁺`. -/
  ballEmb : HoleIndex branch → ClosedUnitBall 4 → StandardHandleH
  ballEmb_isEmbedding : ∀ idx, Topology.IsEmbedding (ballEmb idx)
  ballEmb_openInt : ∀ idx,
    IsOpen (ballEmb idx '' {z : ClosedUnitBall 4 | ‖(z : Euc 4)‖ < 1})
  ballEmb_subset_shell : ∀ idx, Set.range (ballEmb idx) ⊆ shell idx
  /-- Word-length diameter decay ensuring nullity (`IsNullCollection`). -/
  diam_decay : ∀ ε > 0, ∃ K : ℕ, ∀ w : FinWord, K ≤ w.length →
    ∀ j : Fin (branch w), Metric.diam (Set.range (ballEmb ⟨w, j⟩)) < ε

namespace PerturbedRBCHoleData

variable {branch : FinWord → ℕ}

/-- The topological Red Blood Cell `hole⁺ idx := ballEmb idx '' {z | z.1 ∈ ModelRBC}`. -/
def hole (P : PerturbedRBCHoleData branch) (idx : HoleIndex branch) : Set StandardHandleH :=
  P.ballEmb idx '' {z : ClosedUnitBall 4 | (z : Euc 4) ∈ ModelRBC}

theorem isRedBloodCell_hole (P : PerturbedRBCHoleData branch) (idx : HoleIndex branch) :
    IsRedBloodCell (P.hole idx) :=
  isRedBloodCell_of_ball_embedding (P.ballEmb_isEmbedding idx) (P.ballEmb_openInt idx)

theorem hole_subset_shell (P : PerturbedRBCHoleData branch) (idx : HoleIndex branch) :
    P.hole idx ⊆ P.shell idx :=
  (Set.image_subset_range _ _).trans (P.ballEmb_subset_shell idx)

theorem hole_isNull (P : PerturbedRBCHoleData branch) :
    IsNullCollection (Set.range P.hole) := by
  classical
  let E : FinWord → Finset (Set StandardHandleH) := fun w =>
    Finset.univ.image (fun j : Fin (branch w) => P.hole ⟨w, j⟩)
  have hEq : (⋃ w : FinWord, (E w : Set (Set StandardHandleH))) = Set.range P.hole := by
    ext S
    simp only [mem_iUnion, Finset.mem_coe, E, Finset.mem_image, Finset.mem_univ, true_and,
      mem_range, Sigma.exists]
  rw [← hEq]
  refine isNullCollection_of_finWord_decay E fun ε hε => ?_
  obtain ⟨K, hK⟩ := P.diam_decay ε hε
  refine ⟨K, fun w hw S hS => ?_⟩
  rcases Finset.mem_image.mp hS with ⟨j, -, rfl⟩
  have hbd : Bornology.IsBounded (Set.range (P.ballEmb ⟨w, j⟩)) := by
    have : CompactSpace (ClosedUnitBall 4) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (isCompact_range (P.ballEmb_isEmbedding ⟨w, j⟩).continuous).isBounded
  exact lt_of_le_of_lt (Metric.diam_mono (Set.image_subset_range _ _) hbd) (hK w hw j)

/-- Unconditional `StandardHandleRBCData (HoleIndex branch)` constructed from ANY
`PerturbedRBCHoleData branch` (BKKPR §28.5, Props. 28.21 & 28.23)! -/
def toStandardHandleRBCData (P : PerturbedRBCHoleData branch) :
    StandardHandleRBCData (HoleIndex branch) :=
  standardHandleRBCData_of_separated_rbcs P.hole P.shell P.isRedBloodCell_hole
    P.shell_open P.hole_subset_shell P.shell_core P.shell_disjoint P.hole_isNull

/-- **BKKPR Proposition 28.21 (α-Shrink)** for ANY `PerturbedRBCHoleData branch`. -/
theorem alpha_shrink (P : PerturbedRBCHoleData branch) :
    ∃ α : StandardHandleH ≃ₜ P.toStandardHandleRBCData.H_plus.QuotSpace,
      ∀ p ∈ stdAttachingCollar ∪ HandleBoundary,
        α p = P.toStandardHandleRBCData.H_plus.proj p :=
  P.toStandardHandleRBCData.alpha_shrink

/-- **BKKPR Proposition 28.23 (Nowhere-Dense Singular Image)** for ANY `PerturbedRBCHoleData branch`. -/
theorem isNowhereDense_singularImage (P : PerturbedRBCHoleData branch) :
    IsNowhereDense
      {y : P.toStandardHandleRBCData.H_plus.QuotSpace |
        (P.toStandardHandleRBCData.H_plus.proj ⁻¹' {y}).Nontrivial} :=
  P.toStandardHandleRBCData.isNowhereDense_singularImage

end PerturbedRBCHoleData

end PerturbedWhiteheadDiscAndRBCs

/-! ## Part 3 — General Prop. 26.7 / Lemma 25.1 Collar-Adding & Single-Neighborhood Skyscraper Assembly -/

section SingleNhdSkyscraperAssembly

/-- **General BKKPR Proposition 26.7 + Chapter 25 Collar-Adding Builder**:
Given ANY compact Hausdorff `(S, bdryS)`, ANY `spec : RamifiedBWSpec` following
`skyscraperStageHeight`, ANY USC decomposition `D : Decomposition Ball4` presenting
`(S, bdryS) ≃ₜ (Ball4 / D, ∂(Ball4 / D))` whose boundary restriction `∂D` along `c(·, 0)` matches
`spec`, and ANY `CollaredDefiningSequence` realizing the repositioned decomposition `D'` (including
arbitrary non-trivial interior slice-disc continua as in BKKPR Figure 25.1 & Lemma 25.3!),
unconditionally produces `KirbyCollarAddingData S bdryS` discharging `(H4)`! -/
def kirbyCollarAddingData_of_general_prop26_7_quotient
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] {bdryS : Set S}
    (spec : RamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight)
    (D : Decomposition Ball4) (hD : D.IsUSC)
    (qH : S ≃ₜ D.QuotSpace)
    (hqH_bdry : qH '' bdryS = D.proj '' Set.range sphereToBall4)
    (c : UnitSphere 4 × I → Ball4)
    (hc_emb : IsEmbedding c)
    (hc_zero : ∀ u : UnitSphere 4, c (u, 0) = sphereToBall4 u)
    (hc_open : IsOpen (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1})))
    (hbdry_eq : ∀ u₁ u₂ : UnitSphere 4,
      D.rel (c (u₁, 0)) (c (u₂, 0)) ↔
        u₁ = u₂ ∨ ∃ x₁ x₂ : SolidTorus,
          verticalSolidTorusEmb x₁ = u₁ ∧ verticalSolidTorusEmb x₂ = u₂ ∧
          spec.definingSequence.decomp.rel x₁ x₂)
    (collaredSeq : CollaredDefiningSequence)
    (hCollaredSeq : ∀ x y : Ball4,
      collaredSeq.ball4Decomp.rel x y ↔
        (repositionedDecomp c hc_emb
          (taperedBWBoundaryIsotopy_of_not_summable spec hsched
            not_summable_skyscraperStageHeight verticalSolidTorusEmb
            isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).H
          (taperedBWBoundaryIsotopy_of_not_summable spec hsched
            not_summable_skyscraperStageHeight verticalSolidTorusEmb
            isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).G_inf
          D
          (fun u₁ u₂ =>
            ((taperedBWBoundaryIsotopy_of_not_summable spec hsched
              not_summable_skyscraperStageHeight verticalSolidTorusEmb
              isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).hfib_bw u₁ u₂).trans
              (hbdry_eq u₁ u₂).symm)).rel x y) :
    KirbyCollarAddingData S bdryS :=
  KirbyCollarAddingData.ofRamifiedBW spec skyscraperStageHeight hsched
    not_summable_skyscraperStageHeight verticalSolidTorusEmb
    isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int
    D hD qH hqH_bdry c hc_emb hc_zero hc_open hbdry_eq collaredSeq hCollaredSeq

/-- **Single-Neighborhood BKKPR Ch. 18 + Ch. 25–28 Skyscraper Design Data**:
Minimal, completely self-contained single-neighborhood package inside ONE compact neighborhood
`N ⊆ M \ K_obs` combining:
1. A squeezed embedded skyscraper `embedSky : EmbeddedSkyscraper b` with `Set.range embedSky.embed ⊆ N`
   (as produced by BKKPR Theorem 18.9 / `squeezed_skyscraper_of_cap_replacement`),
2. Its BKKPR §28.3 binary skyscraper tree `tree : SkyscraperBranchTree` + closed pairwise-disjoint
   gaps⁺ confined to `tree.branchBalls`,
3. Its BKKPR §28.5 perturbed topological Red Blood Cell holes⁺ `rbcData : PerturbedRBCHoleData branch`
   inside `handleCoreOpen ⊆ StandardHandleH`,
4. Its BKKPR §28.4 finite-word collar bijection `e_fin : D_fin ≃ D_fin_H` with shrinking open-basis
   oscillation (discharging `UniformFinWordDesign` and Lemmas 28.14–28.15 automatically!), and
5. Its BKKPR Prop. 26.7 / Lemma 25.1 collar-adding quotient `collarData : KirbyCollarAddingData`! -/
structure SingleNhdSkyscraperDesignData
    {M : Type} [MetricSpace M] {K_obs : Set M}
    (b : FramedDiskBoundary M K_obs) (N : Set M) where
  /-- The squeezed embedded skyscraper inside `N \ K_obs`. -/
  embedSky : EmbeddedSkyscraper b
  embed_subset_N : Set.range embedSky.embed ⊆ N
  /-- Compatible metric on `S := embedSky.carrier`. -/
  metric : MetricSpace embedSky.carrier
  metric_top_eq : metric.toUniformSpace.toTopologicalSpace = embedSky.topSpace
  /-- Boundary split `∂S = ∂₋S ∪ ∂₊S` with `embedSky.interiorSet = (∂S)ᶜ`. -/
  bdryS : Set embedSky.carrier
  attachingBdryS : Set embedSky.carrier
  verticalBdryS : Set embedSky.carrier
  isClosed_bdryS : IsClosed bdryS
  isClosed_attachingBdryS : IsClosed attachingBdryS
  bdryS_eq_union : bdryS = attachingBdryS ∪ verticalBdryS
  interiorSet_eq : embedSky.interiorSet = bdrySᶜ
  /-- Attaching homeomorphism `S¹ × D² ≃ₜ ∂₋S` and collar `c₋ : ∂₋S × [0, 1] ↪ S`. -/
  attachingHomeo : attachingRegion ≃ₜ attachingBdryS
  attaching_eq : ∀ p : attachingRegion, embedSky.attaching p = (attachingHomeo p).1
  collarMinusS : attachingBdryS → I → embedSky.carrier
  collarMinusS_isEmbedding : Topology.IsEmbedding (Function.uncurry collarMinusS)
  collarMinusS_zero : ∀ p : attachingBdryS, collarMinusS p 0 = p.1
  /-- BKKPR §28.3 binary skyscraper tree and finite word-branching multiplicities. -/
  tree : @SkyscraperBranchTree embedSky.carrier (metric.replaceTopology metric_top_eq.symm)
  branch : FinWord → ℕ
  /-- BKKPR §28.5 perturbed topological Red Blood Cell holes⁺ in `handleCoreOpen ⊆ D² × D²`. -/
  rbcData : PerturbedRBCHoleData branch
  /-- Closed design `Design_S ⊆ S` and dense finite-word sub-designs `D_fin`, `D_fin_H`. -/
  Design_S : Set embedSky.carrier
  isClosed_Design_S : IsClosed Design_S
  bdryS_subset_Design_S : bdryS ⊆ Design_S
  attachingCollarS_subset_Design_S : Set.range (Function.uncurry collarMinusS) ⊆ Design_S
  D_fin : Set embedSky.carrier
  D_fin_subset_Design_S : D_fin ⊆ Design_S
  closure_D_fin : closure D_fin = Design_S
  D_fin_H : Set StandardHandleH
  D_fin_H_subset_Design_H : D_fin_H ⊆ rbcData.toStandardHandleRBCData.Design_H
  closure_D_fin_H : closure D_fin_H = rbcData.toStandardHandleRBCData.Design_H
  /-- BKKPR §28.4.1 finite-word collar slices and finite-word bijection `e_fin : D_fin ≃ D_fin_H`. -/
  wordDom : FinWord → Set embedSky.carrier
  wordCollar : ∀ w : FinWord, wordDom w → I → embedSky.carrier
  wordCollar_mem_D_fin : ∀ (w : FinWord) (x : wordDom w) (t : I), wordCollar w x t ∈ D_fin
  wordSliceMap : ∀ w : FinWord, wordDom w → SolidTorus
  e_fin : D_fin ≃ D_fin_H
  /-- BKKPR §28.4.2 two-sided shrinking-open-basis oscillation criterion! -/
  hbasis_fwd : ∀ (x : embedSky.carrier) (ε : ℝ), 0 < ε →
    ∃ U : Set embedSky.carrier, IsOpen U ∧ x ∈ U ∧
      ∀ a₁ a₂ : D_fin, a₁.1 ∈ U → a₂.1 ∈ U → dist (e_fin a₁).1 (e_fin a₂).1 < ε
  hbasis_inv : ∀ (y : StandardHandleH) (ε : ℝ), 0 < ε →
    ∃ V : Set StandardHandleH, IsOpen V ∧ y ∈ V ∧
      ∀ b₁ b₂ : D_fin_H, b₁.1 ∈ V → b₂.1 ∈ V →
        @dist embedSky.carrier (metric.replaceTopology metric_top_eq.symm).toDist
          (e_fin.symm b₁).1 (e_fin.symm b₂).1 < ε
  e_fin_wordChart : ∀ (w : FinWord) (x : wordDom w) (t : I),
    (e_fin ⟨wordCollar w x t, wordCollar_mem_D_fin w x t⟩).1 =
      wordDesignPoint w (wordSliceMap w x) t
  closure_bdryS_inter_D_fin : closure (bdryS ∩ D_fin) = bdryS
  closure_handleBoundary_inter_D_fin_H : closure (HandleBoundary ∩ D_fin_H) = HandleBoundary
  e_fin_mem_handleBoundary_iff : ∀ a : D_fin, (e_fin a).1 ∈ HandleBoundary ↔ a.1 ∈ bdryS
  attachingCollarS_subset_D_fin : Set.range (Function.uncurry collarMinusS) ⊆ D_fin
  e_fin_collarMinus : ∀ (p : attachingRegion) (t : I),
    (e_fin ⟨collarMinusS (attachingHomeo p) t,
      attachingCollarS_subset_D_fin ⟨(attachingHomeo p, t), rfl⟩⟩).1 =
      collarMinus (attachingRegionEquivH p) t
  /-- BKKPR §28.5 closed pairwise-disjoint gaps⁺ confined to `tree.branchBalls`, matching
  `rbcData.hole` densely across `D_fin`. -/
  gapPlus : HoleIndex branch → Set embedSky.carrier
  gapPlus_closed : ∀ idx : HoleIndex branch, IsClosed (gapPlus idx)
  gapPlus_pairwiseDisjoint : Pairwise fun idx₁ idx₂ => Disjoint (gapPlus idx₁) (gapPlus idx₂)
  gapPlus_subset_branchBall : ∀ idx : HoleIndex branch,
    ∃ B ∈ @SkyscraperBranchTree.branchBalls embedSky.carrier
      (metric.replaceTopology metric_top_eq.symm) tree idx.1,
      gapPlus idx ⊆ B
  gapPlus_dense_S : ∀ idx : HoleIndex branch,
    closure (gapPlus idx ∩ D_fin) = gapPlus idx ∩ Design_S
  hole_dense_H : ∀ idx : HoleIndex branch,
    closure (rbcData.hole idx ∩ D_fin_H) =
      rbcData.hole idx ∩ rbcData.toStandardHandleRBCData.Design_H
  gapPlus_compat_fin : ∀ (a : D_fin) (idx : HoleIndex branch),
    a.1 ∈ gapPlus idx ↔ (e_fin a).1 ∈ rbcData.hole idx
  gapPlus_cover : ∀ x : embedSky.carrier, x ∉ Design_S →
    ∃ idx : HoleIndex branch, x ∈ gapPlus idx
  /-- BKKPR Prop. 26.7 / Lemma 25.1 collar-adding witness on `(S, bdryS)`. -/
  collarData : KirbyCollarAddingData embedSky.carrier bdryS

/-- **Unconditional `GeneralKirbySkyscraper b` inside `N` from `SingleNhdSkyscraperDesignData`**:
Chains Part 1 (`vanishing_oscillation_of_shrinking_open_basis`), Part 2 (`PerturbedRBCHoleData`),
and `SkyscraperDesignFromThm18_10.generalKirbySkyscraper_of_separated_rbcs_and_uniformFinDesign`! -/
def generalKirbySkyscraper_of_singleNhdDesign
    {M : Type} [MetricSpace M] {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    (D : SingleNhdSkyscraperDesignData b N) :
    { S : GeneralKirbySkyscraper b // Set.range S.embedSky.embed ⊆ N } :=
  let mS : MetricSpace D.embedSky.carrier := D.metric.replaceTopology D.metric_top_eq.symm
  let U : UniformFinWordDesign D.embedSky.carrier D.bdryS D.attachingBdryS D.attachingHomeo
      D.collarMinusS D.branch D.rbcData.toStandardHandleRBCData :=
    UniformFinWordDesign.ofVanishingOscillation
      D.metric D.metric_top_eq D.Design_S D.isClosed_Design_S D.bdryS_subset_Design_S
      D.attachingCollarS_subset_Design_S D.D_fin D.D_fin_subset_Design_S D.closure_D_fin
      D.D_fin_H D.D_fin_H_subset_Design_H D.closure_D_fin_H D.wordDom D.wordCollar
      D.wordCollar_mem_D_fin D.wordSliceMap D.e_fin
      (@vanishing_oscillation_of_shrinking_open_basis D.embedSky.carrier StandardHandleH mS _
        D.D_fin (fun a => (D.e_fin a).1) D.hbasis_fwd)
      (@vanishing_oscillation_of_shrinking_open_basis StandardHandleH D.embedSky.carrier _ mS
        D.D_fin_H (fun b => (D.e_fin.symm b).1) D.hbasis_inv)
      D.e_fin_wordChart D.closure_bdryS_inter_D_fin D.closure_handleBoundary_inter_D_fin_H
      D.e_fin_mem_handleBoundary_iff D.attachingCollarS_subset_D_fin D.e_fin_collarMinus
  ⟨generalKirbySkyscraper_of_separated_rbcs_and_uniformFinDesign
      D.embedSky D.bdryS D.attachingBdryS D.verticalBdryS D.isClosed_bdryS
      D.isClosed_attachingBdryS D.bdryS_eq_union D.interiorSet_eq D.attachingHomeo
      D.attaching_eq D.collarMinusS D.collarMinusS_isEmbedding D.collarMinusS_zero
      D.branch D.rbcData.hole D.rbcData.shell D.rbcData.isRedBloodCell_hole
      D.rbcData.shell_open D.rbcData.hole_subset_shell D.rbcData.shell_core
      D.rbcData.shell_disjoint D.rbcData.hole_isNull U D.tree D.gapPlus D.gapPlus_closed
      D.gapPlus_pairwiseDisjoint D.gapPlus_subset_branchBall D.gapPlus_dense_S D.hole_dense_H
      D.gapPlus_compat_fin D.gapPlus_cover D.collarData,
    D.embed_subset_N⟩

/-- **Unconditional Single-Neighborhood Flat Framed Disc Embedding (BKKPR Theorem 27.1 +
Flat Embedding Extraction)**:
Given `SingleNhdSkyscraperDesignData b N`, invokes `generalKirbySkyscraper_isStandard` (Theorem 27.1)
and `FlatFramedDiskEmbedding.ofStandardSkyscraper` to produce a genuine locally flat framed
embedding `F : FlatFramedDiskEmbedding b` with `Set.range F.map ⊆ N`! -/
def flatFramedDiskEmbedding_of_singleNhdDesign
    {M : Type} [MetricSpace M] {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    (D : SingleNhdSkyscraperDesignData b N) :
    { F : FlatFramedDiskEmbedding b // Set.range F.map ⊆ N } :=
  let S := generalKirbySkyscraper_of_singleNhdDesign D
  let hStd : S.1.embedSky.IsStandard := generalKirbySkyscraper_isStandard S.1
  ⟨FlatFramedDiskEmbedding.ofStandardSkyscraper S.1.embedSky hStd, by
    rw [FlatFramedDiskEmbedding.range_ofStandardSkyscraper S.1.embedSky hStd]
    exact S.2⟩

end SingleNhdSkyscraperAssembly

/-! ## Part 4 — Direct Plug-In to Global Controlled DET & Concrete Non-Vacuity Witnesses -/

section GlobalPlugInAndNonVacuity

/-- **Direct Plug-In to `BKKPR16_1GeometricCasson4D.exists_disjoint_flat_whitney_discs_of_gropes_and_local_skyscrapers`**:
Isolating compact Whitney gropes `G_W k` into pairwise disjoint controlled 4D neighborhoods
`N_W k ⊆ M \ K_W` and supplying `SingleNhdSkyscraperDesignData (b_W k) (N_W k)` inside each single
neighborhood unconditionally yields pairwise disjoint, locally finite, `ε`-controlled flat embedded
Whitney discs avoiding `K_W = K ∪ ⋃ i, Set.range (F' i).core`! -/
theorem exists_disjoint_flat_whitney_discs_of_gropes_and_singleNhdDesign
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι κ : Type}
    (P : SmoothCInfDETInput r δ K ι)
    (F' : ∀ i, CInfFramedDisc (P.boundary i))
    (hF'_lf : LocallyFinite (fun i => Set.range (F' i).framing))
    (b_W : κ → FramedDiskBoundary M (K ∪ ⋃ i : ι, Set.range (F' i).core))
    {G_W : κ → Set M}
    (hGW_bdy : ∀ k, Set.range (b_W k).map ⊆ G_W k)
    (hGW_cpt : ∀ k, IsCompact (G_W k))
    (hGW_disjKW : ∀ k, Disjoint (G_W k) (K ∪ ⋃ i : ι, Set.range (F' i).core))
    (hGW_pw : Pairwise (Disjoint on G_W))
    (hGW_lf : LocallyFinite G_W)
    (hGW_small : ∀ k, HasControlDiameter r (chainControlRadius ε 3 (by omega)) (G_W k))
    (hLocalDesign : ∀ (k : κ) (N : Set M),
      IsCompact N → G_W k ⊆ interior N →
      Disjoint N (K ∪ ⋃ i : ι, Set.range (F' i).core) →
      HasControlDiameter r ε N →
      Nonempty (SingleNhdSkyscraperDesignData (b_W k) N)) :
    let K_W : Set M := K ∪ ⋃ i : ι, Set.range (F' i).core
    ∃ W : ∀ k : κ, FlatFramedDiskEmbedding (b_W k),
      (∀ k, Disjoint (Set.range (W k).map) K_W) ∧
      Pairwise (fun k₁ k₂ => Disjoint (Set.range (W k₁).map) (Set.range (W k₂).map)) ∧
      LocallyFinite (fun k => Set.range (W k).map) ∧
      (∀ k, HasControlDiameter r ε (Set.range (W k).map)) :=
  exists_disjoint_flat_whitney_discs_of_gropes_and_local_skyscrapers P F' hF'_lf b_W
    hGW_bdy hGW_cpt hGW_disjKW hGW_pw hGW_lf hGW_small fun k N hN_cpt hG_int hN_disj hN_small => by
      obtain ⟨D⟩ := hLocalDesign k N hN_cpt hG_int hN_disj hN_small
      exact ⟨(generalKirbySkyscraper_of_singleNhdDesign D).1,
        (generalKirbySkyscraper_of_singleNhdDesign D).2⟩

/-- **Direct Plug-In to `CapSeparationAndHeightRaising4D.controlledDETOutput_of_separated_prop16_2_and_local_skyscraper`**:
Isolating separated Prop. 16.2 configurations `A i` into pairwise disjoint controlled 4D
neighborhoods `N i ⊆ M \ K` and supplying `SingleNhdSkyscraperDesignData (P.boundary i) (N i)`
inside each single neighborhood unconditionally yields a global `ControlledDETOutput P ε`! -/
theorem controlledDETOutput_of_separated_prop16_2_and_singleNhdDesign
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι)
    {A : ι → Set M}
    (hA_bdy : ∀ i, Set.range (P.boundary i).map ⊆ A i)
    (hA_cpt : ∀ i, IsCompact (A i))
    (hA_disjK : ∀ i, Disjoint (A i) K)
    (hA_pw : Pairwise (Disjoint on A))
    (hA_lf : LocallyFinite A)
    (hA_small : ∀ i, HasControlDiameter r (chainControlRadius ε 3 (by omega)) (A i))
    (hLocalDesign : ∀ (i : ι) (N : Set M),
      IsCompact N → A i ⊆ interior N → Disjoint N K → HasControlDiameter r ε N →
      Nonempty (SingleNhdSkyscraperDesignData (P.boundary i) N)) :
    Nonempty (ControlledDETOutput P.toControlledSmoothFramedDETInput.toControlledDETInput ε) :=
  controlledDETOutput_of_separated_prop16_2_and_local_skyscraper P hA_bdy hA_cpt hA_disjK hA_pw
    hA_lf hA_small fun i N hN_cpt hA_int hN_disj hN_small => by
      obtain ⟨D⟩ := hLocalDesign i N hN_cpt hA_int hN_disj hN_small
      exact ⟨(generalKirbySkyscraper_of_singleNhdDesign D).1,
        (generalKirbySkyscraper_of_singleNhdDesign D).2⟩

/-! ### Concrete Non-Vacuity Witnesses (BKKPR Lemma 28.17 Clasp + Non-Empty Branching RBCs) -/

/-- Explicit immersed Whitehead clasp disc on `SolidTorus = D² × S¹` identifying the two clasp
centers `(+3/4, 0) ∈ B_{1/8}(+3/4, 0)` and `(-3/4, 0) ∈ B_{1/8}(-3/4, 0)` (modelling the clasp
self-intersection of BKKPR Fig. 28.8(b)), desingularized by `bkkpr28_5_phi` into a genuine
topological embedding inside the Cantor-perturbed shell `{‖p.2‖ ∈ [dHat [], dTop []]}`! -/
theorem nonvacuity_bkkpr28_5_desingularized_whitehead_disc :
    ∃ (ωHat ωTop : InfWord) (Δ : ClosedD2 → SolidTorus),
      let dHat := handleInfRadius ωHat
      let dTop := handleInfRadius ωTop
      (∃ s₁ s₂ : ClosedD2, s₁ ≠ s₂ ∧ Δ s₁ = Δ s₂) ∧
      (0 < dHat ∧ dHat < gapMidRadius [] ∧ gapMidRadius [] < dTop ∧ dTop ≤ 1) ∧
      Set.Icc dHat dTop ⊆ Set.Ioo (handleRadius [] 1) (handleRadius [] 0) ∧
      ∃ Δ' : ClosedD2 → StandardHandleH,
        Topology.IsEmbedding Δ' ∧
        (∀ s : ClosedD2, ‖((Δ' s).2 : Euc 2)‖ ∈ Set.Icc dHat dTop) := by
  obtain ⟨ωHat, ωTop, _, _, hHat, hTop, hScholium, _, _, _⟩ := exists_cantor_perturbation_pairs
  let dHat : ℝ := handleInfRadius (ωHat [])
  let dTop : ℝ := handleInfRadius (ωTop [])
  have hmid_in : gapMidRadius [] ∈ handleGapInterval [] := gapMidRadius_mem_handleGapInterval []
  have hdHat_lt : dHat < gapMidRadius [] := lt_trans (hHat []).2 hmid_in.1
  have hdTop_gt : gapMidRadius [] < dTop := lt_trans hmid_in.2 (hTop []).1
  have hdHat_pos : 0 < dHat := by
    have hmem := (handleInfRadius_mem_Icc (ωHat [])).1
    linarith
  have hdTop_le1 : dTop ≤ 1 := (handleInfRadius_mem_Icc (ωTop [])).2
  let rFn : ClosedD2 → ℝ := fun s => min (dist (s : Euc 2) claspCenterPos) (dist (s : Euc 2) claspCenterNeg)
  have hrFn_cont : Continuous rFn :=
    (continuous_subtype_val.dist continuous_const).min (continuous_subtype_val.dist continuous_const)
  have hrFn_nonneg : ∀ s : ClosedD2, 0 ≤ rFn s := fun s => le_min dist_nonneg dist_nonneg
  have hnorm_cPos : ‖claspCenterPos‖ = 3 / 4 := by
    have hsq : ‖claspCenterPos‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
      rw [euc2_norm_sq]; simp [claspCenterPos]
    nlinarith [norm_nonneg claspCenterPos]
  have hnorm_cNeg : ‖claspCenterNeg‖ = 3 / 4 := by
    have hsq : ‖claspCenterNeg‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
      rw [euc2_norm_sq]; simp [claspCenterNeg]
    nlinarith [norm_nonneg claspCenterNeg]
  have hrFn_le : ∀ s : ClosedD2, rFn s ≤ 7 / 4 := fun s => by
    refine le_trans (min_le_left _ _) ?_
    rw [dist_eq_norm]
    have h1 : ‖(s : Euc 2) - claspCenterPos‖ ≤ ‖(s : Euc 2)‖ + ‖claspCenterPos‖ := norm_sub_le _ _
    have hs1 : ‖(s : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 s
    linarith
  let Δ : ClosedD2 → SolidTorus := fun s =>
    (⟨(rFn s / 4) • (s : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (hrFn_nonneg s) (by norm_num))]
        have hs1 : ‖(s : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 s
        have hr1 : rFn s / 4 ≤ 1 := by linarith [hrFn_le s]
        nlinarith [norm_nonneg (s : Euc 2)]⟩,
     ⟨mkEuc2 (Real.cos (rFn s)) (Real.sin (rFn s)), by
        rw [UnitSphere, mem_sphere_zero_iff_norm]
        have hsq : ‖mkEuc2 (Real.cos (rFn s)) (Real.sin (rFn s))‖ ^ 2 = 1 := by
          rw [euc2_norm_sq, mkEuc2_apply_0, mkEuc2_apply_1, Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (mkEuc2 (Real.cos (rFn s)) (Real.sin (rFn s)))]⟩)
  have hΔ_cont : Continuous Δ := by
    refine Continuous.prodMk ?_ ?_
    · exact ((hrFn_cont.div_const 4).smul continuous_subtype_val).subtype_mk _
    · have hmk : Continuous (fun s : ClosedD2 => mkEuc2 (Real.cos (rFn s)) (Real.sin (rFn s))) := by
        unfold mkEuc2
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact Real.continuous_cos.comp hrFn_cont
        · exact Real.continuous_sin.comp hrFn_cont
      exact hmk.subtype_mk _
  let sPos : ClosedD2 := ⟨claspCenterPos, mem_closedBall_zero_iff.mpr (by linarith)⟩
  let sNeg : ClosedD2 := ⟨claspCenterNeg, mem_closedBall_zero_iff.mpr (by linarith)⟩
  have hrPos : rFn sPos = 0 := by
    change min (dist claspCenterPos claspCenterPos) (dist claspCenterPos claspCenterNeg) = 0
    rw [dist_self, min_eq_left dist_nonneg]
  have hrNeg : rFn sNeg = 0 := by
    change min (dist claspCenterNeg claspCenterPos) (dist claspCenterNeg claspCenterNeg) = 0
    rw [dist_self, min_eq_right dist_nonneg]
  have hs_ne : sPos ≠ sNeg := by
    intro h
    have h0 := congrArg (fun u : ClosedD2 => (u : Euc 2) 0) h
    simp [sPos, sNeg, claspCenterPos, claspCenterNeg] at h0
    norm_num at h0
  have hΔ_eq : Δ sPos = Δ sNeg := by
    apply Prod.ext <;> apply Subtype.ext
    · change (rFn sPos / 4) • claspCenterPos = (rFn sNeg / 4) • claspCenterNeg
      rw [hrPos, hrNeg, zero_div, zero_smul, zero_smul]
    · change mkEuc2 (Real.cos (rFn sPos)) (Real.sin (rFn sPos)) =
        mkEuc2 (Real.cos (rFn sNeg)) (Real.sin (rFn sNeg))
      rw [hrPos, hrNeg]
  have hsep : ∀ s₁ s₂ : ClosedD2, s₁ ≠ s₂ → Δ s₁ = Δ s₂ →
      (s₁ ∈ claspOpenBallPos ∧ s₂ ∉ claspOpenBallPos) ∨
      (s₂ ∈ claspOpenBallPos ∧ s₁ ∉ claspOpenBallPos) ∨
      (s₁ ∈ claspOpenBallNeg ∧ s₂ ∉ claspOpenBallNeg) ∨
      (s₂ ∈ claspOpenBallNeg ∧ s₁ ∉ claspOpenBallNeg) := by
    intro s₁ s₂ hne hEq
    have hcos : Real.cos (rFn s₁) = Real.cos (rFn s₂) := by
      have h2 := congrArg (fun p : SolidTorus => (p.2 : Euc 2) 0) hEq
      simpa [Δ] using h2
    have hpi : (7 / 4 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have hr1_Icc : rFn s₁ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hrFn_nonneg s₁, (hrFn_le s₁).trans hpi⟩
    have hr2_Icc : rFn s₂ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hrFn_nonneg s₂, (hrFn_le s₂).trans hpi⟩
    have hrEq : rFn s₁ = rFn s₂ := Real.injOn_cos hr1_Icc hr2_Icc hcos
    have hr0 : rFn s₁ = 0 := by
      by_contra hnz
      have hpos : 0 < rFn s₁ := lt_of_le_of_ne (hrFn_nonneg s₁) (Ne.symm hnz)
      have h1 : (rFn s₁ / 4) • (s₁ : Euc 2) = (rFn s₂ / 4) • (s₂ : Euc 2) :=
        congrArg (fun p : SolidTorus => (p.1 : Euc 2)) hEq
      rw [← hrEq] at h1
      have hsEq : (s₁ : Euc 2) = (s₂ : Euc 2) :=
        smul_right_injective (Euc 2) (div_pos hpos (by norm_num)).ne' h1
      exact hne (Subtype.ext hsEq)
    have hr0₂ : rFn s₂ = 0 := hrEq ▸ hr0
    have hor : ∀ s : ClosedD2, rFn s = 0 → s = sPos ∨ s = sNeg := fun s hrs => by
      rcases min_eq_iff.mp hrs with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (Subtype.ext (dist_eq_zero.mp h1))
      · exact Or.inr (Subtype.ext (dist_eq_zero.mp h2))
    have hsPos_in : sPos ∈ claspOpenBallPos := by
      change dist claspCenterPos claspCenterPos < 1 / 4; rw [dist_self]; norm_num
    have hsNeg_out : sNeg ∉ claspOpenBallPos := by
      change ¬ (dist claspCenterNeg claspCenterPos < 1 / 4)
      rw [dist_comm, dist_claspCenterPos_claspCenterNeg]; norm_num
    rcases hor s₁ hr0 with rfl | rfl <;> rcases hor s₂ hr0₂ with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl ⟨hsPos_in, hsNeg_out⟩
    · exact Or.inr (Or.inl ⟨hsPos_in, hsNeg_out⟩)
    · exact absurd rfl hne
  obtain ⟨hEmb, hIcc, _, _⟩ := bkkpr28_5_lemma_28_17_desingularize_disc [] hdHat_pos hdHat_lt
    hdTop_gt hdTop_le1 Δ hΔ_cont hsep
  exact ⟨ωHat [], ωTop [], Δ, ⟨sPos, sNeg, hs_ne, hΔ_eq⟩,
    ⟨hdHat_pos, hdHat_lt, hdTop_gt, hdTop_le1⟩, hScholium [], _, hEmb, hIcc⟩

/-- **Concrete Non-Empty Branching Non-Vacuity of `PerturbedRBCHoleData`**:
Constructs a genuine `PerturbedRBCHoleData branch` with `branch [] = 1` (non-empty topological
Red Blood Cell hole⁺ in `gapShell [] ⊆ handleCoreOpen`), certifying `StandardHandleRBCData`,
**α-shrink (Prop. 28.21)**, and **nowhere-dense singular image (Prop. 28.23)**! -/
theorem nonvacuity_perturbedRBCHoleData_nonempty_branch :
    let branch : FinWord → ℕ := fun w => if w = [] then 1 else 0
    ∃ P : PerturbedRBCHoleData branch,
      (P.hole ⟨[], ⟨0, by simp [branch]⟩⟩).Nonempty ∧
      (∃ α : StandardHandleH ≃ₜ P.toStandardHandleRBCData.H_plus.QuotSpace,
        ∀ p ∈ stdAttachingCollar ∪ HandleBoundary,
          α p = P.toStandardHandleRBCData.H_plus.proj p) ∧
      IsNowhereDense
        {y : P.toStandardHandleRBCData.H_plus.QuotSpace |
          (P.toStandardHandleRBCData.H_plus.proj ⁻¹' {y}).Nontrivial} := by
  intro branch
  let idx0 : HoleIndex branch := ⟨[], ⟨0, by simp [branch]⟩⟩
  let c0 : Euc 4 := holeCenter branch idx0
  let ρ0 : ℝ := holeRadius branch []
  have hρ0_pos : 0 < ρ0 := holeRadius_pos branch []
  let ρ : ℝ := ρ0 / 2
  have hρ_pos : 0 < ρ := half_pos hρ0_pos
  have hball_sub_core : ∀ z : ClosedUnitBall 4,
      c0 + ρ • (z : Euc 4) ∈ Metric.ball c0 ρ0 := fun z => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ_pos]
    have hz1 : ‖(z : Euc 4)‖ ≤ 1 := norm_le_one_of_closedUnitBall z
    dsimp only [ρ]
    nlinarith
  have hcore_pt : ∀ z : ClosedUnitBall 4,
      ‖(euc4ToEuc2Prod (c0 + ρ • (z : Euc 4))).1‖ < 2 / 3 ∧
      ‖(euc4ToEuc2Prod (c0 + ρ • (z : Euc 4))).2‖ < 1 := fun z =>
    holeBall_core branch idx0 (hball_sub_core z)
  let Φ0 : ClosedUnitBall 4 → StandardHandleH := fun z =>
    let q := euc4ToEuc2Prod (c0 + ρ • (z : Euc 4))
    (⟨q.1, mem_closedBall_zero_iff.mpr (by linarith [(hcore_pt z).1])⟩,
     ⟨q.2, mem_closedBall_zero_iff.mpr (hcore_pt z).2.le⟩)
  have hΦ0_euc : ∀ z : ClosedUnitBall 4, handleToEuc4 (Φ0 z) = c0 + ρ • (z : Euc 4) := fun z =>
    euc2ProdToEuc4_euc4ToEuc2Prod _
  have hΦ0_cont : Continuous Φ0 := by
    have haff : Continuous (fun z : ClosedUnitBall 4 => c0 + ρ • (z : Euc 4)) :=
      continuous_const.add (continuous_subtype_val.const_smul ρ)
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.comp (continuous_euc4ToEuc2Prod.comp haff)).subtype_mk _
    · exact (continuous_snd.comp (continuous_euc4ToEuc2Prod.comp haff)).subtype_mk _
  have hΦ0_inj : Function.Injective Φ0 := fun z₁ z₂ h => by
    have h1 : c0 + ρ • (z₁ : Euc 4) = c0 + ρ • (z₂ : Euc 4) := by
      rw [← hΦ0_euc z₁, ← hΦ0_euc z₂, h]
    exact Subtype.ext (smul_right_injective (Euc 4) hρ_pos.ne' (add_left_cancel h1))
  have : CompactSpace (ClosedUnitBall 4) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hΦ0_emb : Topology.IsEmbedding Φ0 := (hΦ0_cont.isClosedEmbedding hΦ0_inj).isEmbedding
  have hΦ0_open : IsOpen (Φ0 '' {z : ClosedUnitBall 4 | ‖(z : Euc 4)‖ < 1}) := by
    have hEq : Φ0 '' {z : ClosedUnitBall 4 | ‖(z : Euc 4)‖ < 1} =
        handleToEuc4 ⁻¹' Metric.ball c0 ρ := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_preimage, hΦ0_euc z, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        have hz' : ‖(z : Euc 4)‖ < 1 := hz
        nlinarith
      · intro hp
        rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hp
        let u : Euc 4 := ρ⁻¹ • (handleToEuc4 p - c0)
        have hu_lt : ‖u‖ < 1 := by
          dsimp only [u]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos, inv_mul_lt_iff₀ hρ_pos]
          linarith
        refine ⟨⟨u, mem_closedBall_zero_iff.mpr hu_lt.le⟩, hu_lt, ?_⟩
        apply isEmbedding_handleToEuc4.injective
        rw [hΦ0_euc]
        change c0 + ρ • (ρ⁻¹ • (handleToEuc4 p - c0)) = handleToEuc4 p
        rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul, add_sub_cancel]
    rw [hEq]
    exact Metric.isOpen_ball.preimage isEmbedding_handleToEuc4.continuous
  have huniq : ∀ idx : HoleIndex branch, idx = idx0 := by
    rintro ⟨w, j⟩
    have hw : w = [] := by
      by_contra hne
      have hj := j.2
      simp [branch, hne] at hj
    subst hw
    have hj0 : j = ⟨0, by simp [branch]⟩ := by
      apply Fin.ext
      have hj := j.2
      simp only [branch, ↓reduceIte] at hj
      change j.1 = 0
      omega
    subst hj0
    rfl
  let P : PerturbedRBCHoleData branch :=
    { shell := fun _ => handleToEuc4 ⁻¹' Metric.ball c0 ρ0
      shell_open := fun _ => Metric.isOpen_ball.preimage isEmbedding_handleToEuc4.continuous
      shell_core := fun _ p hp => by
        have hc := holeBall_core branch idx0 hp
        simpa [handleCoreOpen, euc4ToEuc2Prod_handleToEuc4] using hc
      shell_disjoint := fun i j hij => False.elim (hij ((huniq i).trans (huniq j).symm))
      ballEmb := fun _ => Φ0
      ballEmb_isEmbedding := fun _ => hΦ0_emb
      ballEmb_openInt := fun _ => hΦ0_open
      ballEmb_subset_shell := by
        rintro _ _ ⟨z, rfl⟩
        rw [mem_preimage, hΦ0_euc z]
        exact hball_sub_core z
      diam_decay := fun _ _ => ⟨1, fun w hw j => by
        have hne : w ≠ [] := by intro h; rw [h] at hw; simp at hw
        have hj := j.2
        simp [branch, hne] at hj⟩ }
  exact ⟨P, (P.isRedBloodCell_hole idx0).nonempty, P.alpha_shrink, P.isNowhereDense_singularImage⟩

end GlobalPlugInAndNonVacuity

end Poincare4DModern.Core
