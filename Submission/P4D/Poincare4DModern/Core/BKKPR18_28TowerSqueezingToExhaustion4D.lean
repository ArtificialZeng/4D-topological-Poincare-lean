import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16Interface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR18_26TowerToSkyscraperDesign4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SymContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 18 → Ch. 28 Skyscraper Exhaustion Bridge & Pillar 1B Outer-Collar Assembly
(`BKKPR18_28TowerSqueezingToExhaustion4D`)

Closes the Ch. 18 → Ch. 28 skyscraper exhaustion seam for Pillar 1B inside ONE compact smooth
4-manifold neighborhood `N_k`, bridging smooth single-step tower squeezing (`BKKPR17_18*` via
`SeamCollarAndGlue4D` + `SymContract4D` + `AsymContract4D`) to literal `KirbyTowerExhaustionData`,
BKKPR Theorem 27.1 standardness (`isStandard_of_kirbyExhaustion`), overlap-free outer collar gluing
(`FlatFramedDiskEmbedding.glueOuterCollar`), and the exact conclusion of `hP1B` in
`TwoScaleProp16Interface4D.twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18`:

1. **Part 1 — Chart-Ball Contraction into Arbitrary Open Neighborhoods & Off-Path Smooth Cap Step**:
   - `exists_ball_contraction_into_open_nhds` and `exists_simultaneous_chart_contraction_into_open`:
     contracts finitely many compact cap sets inside pairwise disjoint `SmoothChart4D` balls into
     any prescribed open neighborhoods of their chart centers using `CollarAdding.radialContractHomeomorph`
     and `CollarAdding.extendBallHomeomorph`, fixing the complement pointwise.
   - `RawCapReplacementData` and `offPathSmoothCapReplacement`: discharges all axioms of
     `SmoothCapReplacementStep` unconditionally for any off-path `FiniteCappedTower` satisfying
     `HasOpenCapCores T₀ T`, eliminating any need for Pillar 1B smooth geometry to act on arbitrary
     non-smooth topological `FiniteCappedTower`s!

2. **Part 2 — Minimal Single-Step Smooth Squeezing Interface (`SingleNhdTowerSqueezingStep4D`)**:
   - Purely recursive (`initStage : Stage 0`, `nextStage : Stage k → Stage (k + 1)`) smooth tower
     squeezing interface inside ONE compact smooth 4-manifold neighborhood `N` containing
     `T₀ : OneStoreyCappedTower M (Set.range b.map) n`, with disjoint smooth cap charts, smooth
     collar seams, and BKKPR Theorem 13.2 finite-stage Kirby-model homeomorphisms.
   - Zero arbitrary-`FiniteCappedTower` quantifier and zero manual `< 2⁻ⁿ` metric burden on the
     caller (BKKPR Lemma 18.7 `< 1 / 2^k` cap squeezing is executed automatically at every stage!).

3. **Part 3 — Pure `Nat.rec` Construction of Literal `KirbyTowerExhaustionData`, `IsStandard`,
   and Interior-Preserving `FlatFramedDiskEmbedding`**:
   - **`kirbyTowerExhaustionData_of_singleNhdStep`**: builds literal
     `KirbyTowerExhaustionData b N T₀ hT₀_sub hDisjK` by `Nat.rec` from
     `SingleNhdTowerSqueezingStep4D`, maintaining the exact cumulative squeezing homeomorphism `H_k`
     and `squeezedTowerSeq (towerBuildingPermit_of_squeezed_step T₀ step) k = (recState k).T`.
   - **`isStandard_of_singleNhdStep`**: invokes
     `BKKPR13_28UnconditionalSkyscraper4D.isStandard_of_kirbyExhaustion` to obtain
     `(squeezedSkyscraperOfStep b T₀ hDisjK E.step).IsStandard`.
   - **`flatFramedDiskEmbedding_of_singleNhdStep`** & **`subset_handleInterior_of_singleNhdStep`**:
     extracts `F : FlatFramedDiskEmbedding b` inside `T₀.carrier ⊆ N` with shrinking `< 1 / 2^k`
     nonempty caps at every stage AND proves that ANY open collar subset `U_base ⊆ S.openInt S.initStage`
     disjoint from the stage-0 cap charts stays inside `F.map '' handleInterior`!

4. **Part 4 — `hP1B` Seam Verification, `FlatFramedDiskEmbedding.glueOuterCollar`, and Master
   `FlatFramedDiskFamilyOutput` Assembly**:
   - Proves from the exact 12 hypotheses of `hP1B` in `TwoScaleProp16Interface4D.lean`:
     - `hP1B_sdiff_bdy_subset_compl_obstacleWExt`: `N₀ k \ Set.range (OG.b_W k).map ⊆ (OG.obstacleWExt)ᶜ`,
     - `hP1B_disjoint_outerCollarOuterHalf_of_subset`: any `N_k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ` is
       disjoint from `OG.obstacleW` and ALL `(OG.outerCollar k₂).collarMap '' outerCollarOuterHalf`,
     - `hP1B_gropeHeightRaisingRadius_le_epsInt`: full control-radius monotonicity along the `hP1B`
       scale ladder,
     - `glueOuterCollar_of_singleNhdStep`: invokes `FlatFramedDiskEmbedding.glueOuterCollar`
       explicitly verifying BOTH `hOuter_disj` and `hInner_sub` from `hP1B`, plus pairwise
       disjointness of the glued `W_full k`!
   - **`flatFramedDiskFamilyOutput_of_hP1B_and_singleNhdSqueezingSteps`**: matches the EXACT
     conclusion `Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)` of `hP1B` in
     `TwoScaleProp16Interface4D.lean` lines 1394–1429!
   - **`twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_singleNhdSqueezingSteps`**: compiles
     directly into `TwoScaleProp16Interface4D.twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18`
     verifying 100% definitional signature alignment with `hP1B`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Chart-Ball Contraction into Arbitrary Open Neighborhoods & Off-Path Smooth Cap Step -/

section ChartContractionAndOffPathStep

private lemma homeo_mapsTo_of_fix_compl' {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X)
    {U : Set X} (hfix : ∀ x ∉ U, h x = x) {x : X} (hx : x ∈ U) :
    h x ∈ U := by
  by_contra hnot
  have h1 : h (h x) = h x := hfix (h x) hnot
  have h2 : h x = x := h.injective h1
  exact hnot (h2.symm ▸ hx)

private lemma norm_radialContractMap_le_of_le (n : ℕ) {r ε : ℝ}
    (hr0 : 0 < r) (hε0 : 0 < ε) {x : Decomposition.Euc n} (hx : ‖x‖ ≤ r) :
    ‖radialContractMap n r ε x‖ ≤ ε := by
  unfold radialContractMap radialScale
  rw [max_eq_right (sub_nonpos.mpr hx), mul_zero, add_zero, max_eq_right hx]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε0 hr0)]
  have h1 : ε / r * ‖x‖ ≤ ε / r * r :=
    mul_le_mul_of_nonneg_left hx (div_nonneg hε0.le hr0.le)
  rwa [div_mul_cancel₀ ε hr0.ne'] at h1

/-- **Single-Chart Radial Contraction into ANY Open Neighborhood of the Chart Center**:
Given a `SmoothChart4D M ∅` `C` (`C.scale ≤ C.radius`), a compact subset
`A ⊆ C.scaledEmbed '' Metric.ball 0 1`, and ANY open neighborhood `U` of `C.scaledEmbed 0`,
constructs a global homeomorphism `φ : M ≃ₜ M` fixing `(C.scaledEmbed '' Metric.ball 0 1)ᶜ`
pointwise, preserving `C.scaledEmbed '' Metric.ball 0 1`, and sending `φ '' A ⊆ U`! -/
theorem exists_ball_contraction_into_open_nhds
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (C : SmoothChart4D M (∅ : Set M)) (hScale : C.scale ≤ C.radius)
    {A : Set M} (hA_cpt : IsCompact A)
    (hA_sub : A ⊆ C.scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1)
    {U : Set M} (hU_open : IsOpen U) (hU0 : C.scaledEmbed 0 ∈ U) :
    ∃ φ : M ≃ₜ M,
      (∀ x ∉ C.scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1, φ x = x) ∧
      (∀ x ∈ C.scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1,
        φ x ∈ C.scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1) ∧
      φ '' A ⊆ U := by
  let b : EmbeddedClosedBall M 4 := C.toEmbeddedClosedBall hScale
  have : CompactSpace (ClosedUnitBall 4) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Decomposition.Euc 4) 1)
  have hb0_mem : (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedUnitBall 4) ∈ b.toFun ⁻¹' U := by
    simpa [b, SmoothChart4D.toEmbeddedClosedBall] using hU0
  have hpreU_open : IsOpen (b.toFun ⁻¹' U) := hU_open.preimage b.isEmbedding.continuous
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp hpreU_open
    (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedUnitBall 4) hb0_mem
  let ε : ℝ := min (1 / 2) (ρ₀ / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hρ₀_pos)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_lt_ρ₀ : ε < ρ₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ₀_pos)
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨Homeomorph.refl M, fun _ _ => rfl, fun _ hx => hx, by simp⟩
  · let A_pre : Set (ClosedUnitBall 4) := b.toFun ⁻¹' A
    have hA_pre_cpt : IsCompact A_pre :=
      (hA_cpt.isClosed.preimage b.isEmbedding.continuous).isCompact
    have hA_pre_ne : A_pre.Nonempty := by
      obtain ⟨y, hyA⟩ := hAne
      have hy_core : y ∈ b.openCore := by
        rw [C.toEmbeddedClosedBall_openCore hScale]; exact hA_sub hyA
      rcases hy_core with ⟨u, _, rfl⟩
      exact ⟨u, hyA⟩
    obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
      hA_pre_cpt.exists_isMaxOn hA_pre_ne (continuous_norm.comp continuous_subtype_val).continuousOn
    have hu₀_lt : ‖(u₀ : Decomposition.Euc 4)‖ < 1 := by
      have hy_core : b.toFun u₀ ∈ b.openCore := by
        rw [C.toEmbeddedClosedBall_openCore hScale]; exact hA_sub hu₀_mem
      rcases hy_core with ⟨v, hv, hEq⟩
      have huv : v = u₀ := b.isEmbedding.injective hEq
      subst huv
      simpa [ballInterior, OpenUnitBall, Metric.mem_ball, dist_zero_right] using hv
    let r : ℝ := (‖(u₀ : Decomposition.Euc 4)‖ + 1) / 2
    have hr0 : 0 < r := by
      have : 0 ≤ ‖(u₀ : Decomposition.Euc 4)‖ := norm_nonneg _
      dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    let g := radialContractHomeomorph 4 hr0 hr1 hε0 hε1
    obtain ⟨φ, hφ_emb, hφ_out⟩ :=
      extendBallHomeomorph b g (fun u hu => radialContractHomeomorph_fixes_boundary 4 hr0 hr1 hε0 hε1 hu)
    have hφ_out' : ∀ x ∉ C.scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1, φ x = x :=
      fun x hx => hφ_out x (by rwa [C.toEmbeddedClosedBall_openCore hScale])
    refine ⟨φ, hφ_out', fun x hx => homeo_mapsTo_of_fix_compl' φ hφ_out' hx, ?_⟩
    rintro _ ⟨y, hyA, rfl⟩
    have hy_core : y ∈ b.openCore := by
      rw [C.toEmbeddedClosedBall_openCore hScale]; exact hA_sub hyA
    rcases hy_core with ⟨u, _, rfl⟩
    rw [hφ_emb u]
    have hu_le_r : ‖(u : Decomposition.Euc 4)‖ ≤ r := by
      have h1 : ‖(u : Decomposition.Euc 4)‖ ≤ ‖(u₀ : Decomposition.Euc 4)‖ := hu₀_max hyA
      dsimp [r]; linarith
    have hgu_norm : ‖(g u : Decomposition.Euc 4)‖ ≤ ε :=
      norm_radialContractMap_le_of_le 4 hr0 hε0 hu_le_r
    have hdist : dist (g u) (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedUnitBall 4) < ρ₀ := by
      rw [Subtype.dist_eq, dist_zero_right]
      exact lt_of_le_of_lt hgu_norm hε_lt_ρ₀
    exact hρ₀_sub hdist

/-- **Simultaneous Disjoint Chart-Ball Contraction into Prescribed Open Neighborhoods**:
Pastes finitely many pairwise-disjoint single-chart contractions `exists_ball_contraction_into_open_nhds`
into ONE global homeomorphism `Φ : M ≃ₜ M` fixing `(⋃ j, (C j).scaledEmbed '' Metric.ball 0 1)ᶜ`
pointwise, preserving each open chart ball, and sending `Φ '' A j ⊆ U j` for every `j : Fin m`! -/
theorem exists_simultaneous_chart_contraction_into_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {m : ℕ}
    (C : Fin m → SmoothChart4D M (∅ : Set M))
    (hC_scale : ∀ j, (C j).scale ≤ (C j).radius)
    (hC_disj : Pairwise (fun i j => Disjoint (C i).imgBall (C j).imgBall))
    (A : Fin m → Set M)
    (hA_cpt : ∀ j, IsCompact (A j))
    (hA_sub : ∀ j, A j ⊆ (C j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1)
    (U : Fin m → Set M)
    (hU_open : ∀ j, IsOpen (U j))
    (hU0 : ∀ j, (C j).scaledEmbed 0 ∈ U j) :
    ∃ Φ : M ≃ₜ M,
      (∀ x ∉ ⋃ j, (C j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1, Φ x = x) ∧
      (∀ j, ∀ x ∈ (C j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1,
        Φ x ∈ (C j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1) ∧
      (∀ j, Φ '' A j ⊆ U j) := by
  induction m with
  | zero =>
    exact ⟨Homeomorph.refl M, fun _ _ => rfl, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨Φ₁, hΦ₁_out, hΦ₁_pres, hΦ₁_maps⟩ :=
      ih (fun j => C j.castSucc) (fun j => hC_scale j.castSucc)
        (fun i j hij => hC_disj (fun h => hij (Fin.castSucc_injective n h)))
        (fun j => A j.castSucc) (fun j => hA_cpt j.castSucc) (fun j => hA_sub j.castSucc)
        (fun j => U j.castSucc) (fun j => hU_open j.castSucc) (fun j => hU0 j.castSucc)
    obtain ⟨φ₂, hφ₂_out, hφ₂_pres, hφ₂_maps⟩ :=
      exists_ball_contraction_into_open_nhds (C (Fin.last n)) (hC_scale (Fin.last n))
        (hA_cpt (Fin.last n)) (hA_sub (Fin.last n)) (hU_open (Fin.last n)) (hU0 (Fin.last n))
    have hdisj_ball : ∀ j : Fin n,
        Disjoint ((C j.castSucc).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1)
          ((C (Fin.last n)).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1) := fun j =>
      (hC_disj (Fin.castSucc_lt_last j).ne).mono
        ((C j.castSucc).scaledEmbed_ball_one_subset_imgBall (hC_scale j.castSucc))
        ((C (Fin.last n)).scaledEmbed_ball_one_subset_imgBall (hC_scale (Fin.last n)))
    let Φ : M ≃ₜ M := Φ₁.trans φ₂
    refine ⟨Φ, ?_, ?_, ?_⟩
    · intro x hx
      have hx1 : x ∉ ⋃ j : Fin n, (C j.castSucc).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 := by
        intro hmem; rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
        exact hx (Set.mem_iUnion.mpr ⟨j.castSucc, hj⟩)
      have hx2 : x ∉ (C (Fin.last n)).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 :=
        fun h => hx (Set.mem_iUnion.mpr ⟨Fin.last n, h⟩)
      change φ₂ (Φ₁ x) = x
      rw [hΦ₁_out x hx1, hφ₂_out x hx2]
    · intro j x hx
      refine Fin.lastCases ?_ (fun i => ?_) j hx
      · intro hxLast
        have hx1 : x ∉ ⋃ l : Fin n, (C l.castSucc).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 := by
          intro hmem; rcases Set.mem_iUnion.mp hmem with ⟨l, hl⟩
          exact Set.disjoint_left.mp (hdisj_ball l) hl hxLast
        change φ₂ (Φ₁ x) ∈ _
        rw [hΦ₁_out x hx1]
        exact hφ₂_pres x hxLast
      · intro hxi
        have h1 : Φ₁ x ∈ (C i.castSucc).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 :=
          hΦ₁_pres i x hxi
        have hnotLast : Φ₁ x ∉ (C (Fin.last n)).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 :=
          fun h => Set.disjoint_left.mp (hdisj_ball i) h1 h
        change φ₂ (Φ₁ x) ∈ _
        rw [hφ₂_out (Φ₁ x) hnotLast]
        exact h1
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rintro _ ⟨x, hxA, rfl⟩
        have hxLast := hA_sub (Fin.last n) hxA
        have hx1 : x ∉ ⋃ l : Fin n, (C l.castSucc).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 := by
          intro hmem; rcases Set.mem_iUnion.mp hmem with ⟨l, hl⟩
          exact Set.disjoint_left.mp (hdisj_ball l) hl hxLast
        change φ₂ (Φ₁ x) ∈ U (Fin.last n)
        rw [hΦ₁_out x hx1]
        exact hφ₂_maps ⟨x, hxA, rfl⟩
      · rintro _ ⟨x, hxA, rfl⟩
        have hxi := hA_sub i.castSucc hxA
        have h1 : Φ₁ x ∈ (C i.castSucc).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 :=
          hΦ₁_pres i x hxi
        have hnotLast : Φ₁ x ∉ (C (Fin.last n)).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 :=
          fun h => Set.disjoint_left.mp (hdisj_ball i) h1 h
        change φ₂ (Φ₁ x) ∈ U i.castSucc
        rw [hφ₂_out (Φ₁ x) hnotLast]
        exact hΦ₁_maps i ⟨x, hxA, rfl⟩

/-- Bundled unsqueezed cap-replacement data for a single `T : FiniteCappedTower M bdy T₀.carrier k`,
avoiding dependent `Fin` casts when branching between on-path and off-path towers inside
`SmoothCapReplacementStep`. -/
structure RawCapReplacementData
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {bdy : Set M} {h : ℕ} (T₀ : OneStoreyCappedTower M bdy h)
    {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k) where
  body : Set M
  body_compact : IsCompact body
  body_mono : T.body ⊆ body
  body_subset : body ⊆ T.body ∪ ⋃ C ∈ T.caps, C
  openInt : Set M
  openInt_open : IsOpen openInt
  openInt_mono : T.openInt ⊆ openInt
  openInt_subset : openInt ⊆ body
  capHit : ∀ C ∈ T.caps, ((C \ T.body) ∩ body).Nonempty
  capCount : ℕ
  charts : Fin capCount → SmoothChart4D M (∅ : Set M)
  charts_scale : ∀ j, (charts j).scale ≤ (charts j).radius
  charts_sub_int : ∀ j, (charts j).imgBall ⊆ T₀.intSet
  charts_disj : Pairwise (fun i j => Disjoint (charts i).imgBall (charts j).imgBall)
  charts_nested : ∀ j, ∃ C ∈ T.caps, (charts j).imgBall ⊆ C ∧ Disjoint T.body (charts j).imgBall
  caps : Fin capCount → Set M
  caps_compact : ∀ j, IsCompact (caps j)
  caps_sub_ball : ∀ j, caps j ⊆ (charts j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
  caps_core : ∀ j, ∃ U : Set M, IsOpen U ∧ U.Nonempty ∧ U ⊆ caps j \ body

/-- **Unconditional Off-Path Smooth Cap Replacement**:
Discharges ALL fields of `RawCapReplacementData T₀ T` for ANY `T : FiniteCappedTower M bdy T₀.carrier k`
satisfying `HasOpenCapCores T₀ T` using purely local `SmoothChart4D` balls inside each open cap core!
This allows our `Nat.rec` construction of `SmoothCapReplacementStep` to apply the genuine Ch. 18
smooth step on-path while handling arbitrary off-path topological `FiniteCappedTower`s unconditionally. -/
def offPathSmoothCapReplacement
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {bdy : Set M} {h : ℕ} (T₀ : OneStoreyCappedTower M bdy h)
    {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k) (hT : HasOpenCapCores T₀ T) :
    RawCapReplacementData T₀ T := by
  classical
  let eCap : {C : Set M // C ∈ T.caps} ≃ Fin T.caps.card := T.caps.equivFin
  let capAt : Fin T.caps.card → Set M := fun j => (eCap.symm j).1
  have hcapAt_mem : ∀ j, capAt j ∈ T.caps := fun j => (eCap.symm j).2
  have hcapAt_disj : Pairwise (fun i j => Disjoint (capAt i) (capAt j)) := fun i j hij => by
    have hne : capAt i ≠ capAt j := fun hEq => hij (eCap.symm.injective (Subtype.ext hEq))
    exact T.caps_disjoint (hcapAt_mem i) (hcapAt_mem j) hne
  have hbuild : ∀ j : Fin T.caps.card,
      ∃ (hitBall : Set M) (ch2 : SmoothChart4D M (∅ : Set M)) (cap2 : Set M),
        IsCompact hitBall ∧
        hitBall ⊆ (capAt j \ T.body) ∩ T₀.intSet ∧
        hitBall.Nonempty ∧
        ch2.scale ≤ ch2.radius ∧
        ch2.imgBall ⊆ (capAt j \ T.body) ∩ T₀.intSet ∧
        Disjoint ch2.imgBall hitBall ∧
        IsCompact cap2 ∧
        cap2 ⊆ ch2.scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 ∧
        (∃ V : Set M, IsOpen V ∧ V.Nonempty ∧ V ⊆ cap2) := by
    intro j
    obtain ⟨U, hU_open, ⟨x₀, hx₀U⟩, hU_sub⟩ := hT (capAt j) (hcapAt_mem j)
    obtain ⟨ch1, hch1_0, hch1_10, hch1_sub, _, _, _, _, _⟩ :=
      exists_smoothChart4D_at isClosed_empty hU_open hx₀U (Set.notMem_empty _) zero_lt_one
    have hScale1 : ch1.scale ≤ ch1.radius := by linarith [ch1.scale_pos]
    let b1 : EmbeddedClosedBall M 4 := ch1.toEmbeddedClosedBall hScale1
    have : CompactSpace (ClosedUnitBall 4) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Decomposition.Euc 4) 1)
    let S14 : Set (ClosedUnitBall 4) := {u | ‖(u : Decomposition.Euc 4)‖ ≤ 1 / 4}
    have hS14_cpt : IsCompact S14 :=
      (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact
    let hitBall : Set M := b1.toFun '' S14
    have hhit_cpt : IsCompact hitBall := hS14_cpt.image b1.isEmbedding.continuous
    have hhit_sub_ball : hitBall ⊆ ch1.scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u.1, mem_ball_zero_iff.mpr (by linarith [show ‖(u : Decomposition.Euc 4)‖ ≤ 1 / 4 from hu]), rfl⟩
    have hhit_sub_U : hitBall ⊆ U :=
      (hhit_sub_ball.trans (ch1.scaledEmbed_ball_one_subset_imgBall hScale1)).trans
        (hch1_sub.trans Set.sdiff_subset)
    have hhit_ne : hitBall.Nonempty :=
      ⟨b1.toFun ⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩, by change ‖(0 : Decomposition.Euc 4)‖ ≤ 1 / 4; simp, rfl⟩
    -- Pick a point at radius 1/2 inside `ch1`, strictly inside `U \ hitBall`:
    let zHalf : Decomposition.Euc 4 := WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0, 0]
    have hzHalf_norm : ‖zHalf‖ = 1 / 2 := by
      have hsq : ‖zHalf‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [zHalf]
      nlinarith [norm_nonneg zHalf]
    let uHalf : ClosedUnitBall 4 := ⟨zHalf, mem_closedBall_zero_iff.mpr (by linarith)⟩
    have huHalf_mem_U : b1.toFun uHalf ∈ U := by
      have hball : b1.toFun uHalf ∈ ch1.scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 :=
        ⟨zHalf, mem_ball_zero_iff.mpr (by linarith), rfl⟩
      exact (hch1_sub (ch1.scaledEmbed_ball_one_subset_imgBall hScale1 hball)).1
    have huHalf_not_hit : b1.toFun uHalf ∉ hitBall := by
      rintro ⟨u, hu, hEq⟩
      have heq := b1.isEmbedding.injective hEq
      have hnorm : ‖(u : Decomposition.Euc 4)‖ = 1 / 2 := by rw [heq]; exact hzHalf_norm
      linarith [show ‖(u : Decomposition.Euc 4)‖ ≤ 1 / 4 from hu]
    let W2 : Set M := U \ hitBall
    have hW2_open : IsOpen W2 := hU_open.sdiff hhit_cpt.isClosed
    obtain ⟨ch2, _, hch2_10, hch2_sub, _, _, _, _, _⟩ :=
      exists_smoothChart4D_at isClosed_empty hW2_open ⟨huHalf_mem_U, huHalf_not_hit⟩
        (Set.notMem_empty _) zero_lt_one
    have hScale2 : ch2.scale ≤ ch2.radius := by linarith [ch2.scale_pos]
    let b2 : EmbeddedClosedBall M 4 := ch2.toEmbeddedClosedBall hScale2
    let S12 : Set (ClosedUnitBall 4) := {u | ‖(u : Decomposition.Euc 4)‖ ≤ 1 / 2}
    have hS12_cpt : IsCompact S12 :=
      (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact
    let cap2 : Set M := b2.toFun '' S12
    have hcap2_cpt : IsCompact cap2 := hS12_cpt.image b2.isEmbedding.continuous
    have hcap2_sub_ball : cap2 ⊆ ch2.scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u.1, mem_ball_zero_iff.mpr (by linarith [show ‖(u : Decomposition.Euc 4)‖ ≤ 1 / 2 from hu]), rfl⟩
    let V2 : Set M := ch2.scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) (1 / 2)
    have hV2_open : IsOpen V2 := by
      have hle : (1 / 2 : ℝ) ≤ ch2.radius / ch2.scale := by
        rw [le_div_iff₀ ch2.scale_pos]; linarith [ch2.scale_pos]
      exact ch2.scaledEmbed_isOpen_of_subset_ball Metric.isOpen_ball (Metric.ball_subset_ball hle)
    have hV2_ne : V2.Nonempty := ⟨ch2.scaledEmbed 0, 0, Metric.mem_ball_self (by norm_num), rfl⟩
    have hV2_sub : V2 ⊆ cap2 := by
      rintro _ ⟨z, hz, rfl⟩
      have hzn : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
      exact ⟨⟨z, mem_closedBall_zero_iff.mpr (by linarith)⟩, hzn.le, rfl⟩
    refine ⟨hitBall, ch2, cap2, hhit_cpt, hhit_sub_U.trans hU_sub, hhit_ne, hScale2,
      (hch2_sub.trans Set.sdiff_subset).trans (Set.sdiff_subset.trans hU_sub), ?_,
      hcap2_cpt, hcap2_sub_ball, ⟨V2, hV2_open, hV2_ne, hV2_sub⟩⟩
    rw [Set.disjoint_left]
    intro y hyCh2 hyHit
    exact (hch2_sub hyCh2).1.2 hyHit
  choose hitBall ch2 cap2 hhit_cpt hhit_sub hhit_ne hch2_scale hch2_sub hch2_disj_hit
    hcap2_cpt hcap2_sub hcap2_core using hbuild
  let body' : Set M := T.body ∪ ⋃ j : Fin T.caps.card, hitBall j
  have hch2_disj_body' : ∀ j : Fin T.caps.card, Disjoint (ch2 j).imgBall body' := by
    intro j
    rw [Set.disjoint_left]
    intro y hyCh2 hyB'
    rcases hyB' with hyB | hyH
    · exact (hch2_sub j hyCh2).1.2 hyB
    · rcases Set.mem_iUnion.mp hyH with ⟨i, hyi⟩
      by_cases hij : i = j
      · subst hij; exact Set.disjoint_left.mp (hch2_disj_hit i) hyCh2 hyi
      · exact Set.disjoint_left.mp (hcapAt_disj hij) (hhit_sub i hyi).1.1 (hch2_sub j hyCh2).1.1
  exact
    { body := body'
      body_compact := T.isCompact_body.union (isCompact_iUnion hhit_cpt)
      body_mono := subset_union_left
      body_subset := union_subset subset_union_left (iUnion_subset fun j =>
        (hhit_sub j).trans (Set.inter_subset_left.trans (Set.sdiff_subset.trans
          ((subset_biUnion_of_mem (u := fun C => C) (hcapAt_mem j)).trans subset_union_right))))
      openInt := T.openInt
      openInt_open := T.isOpen_openInt
      openInt_mono := Subset.rfl
      openInt_subset := T.openInt_subset.trans subset_union_left
      capHit := fun C hC => by
        let j : Fin T.caps.card := eCap ⟨C, hC⟩
        have hj_eq : capAt j = C := congrArg Subtype.val (eCap.symm_apply_apply ⟨C, hC⟩)
        obtain ⟨x, hx⟩ := hhit_ne j
        refine ⟨x, ?_, Or.inr (Set.mem_iUnion.mpr ⟨j, hx⟩)⟩
        simpa [hj_eq] using (hhit_sub j hx).1
      capCount := T.caps.card
      charts := ch2
      charts_scale := hch2_scale
      charts_sub_int := fun j => (hch2_sub j).trans Set.inter_subset_right
      charts_disj := fun i j hij =>
        (hcapAt_disj hij).mono ((hch2_sub i).trans (Set.inter_subset_left.trans Set.sdiff_subset))
          ((hch2_sub j).trans (Set.inter_subset_left.trans Set.sdiff_subset))
      charts_nested := fun j =>
        ⟨capAt j, hcapAt_mem j,
          (hch2_sub j).trans (Set.inter_subset_left.trans Set.sdiff_subset),
          Set.disjoint_left.mpr fun x hxB hxCh => (hch2_sub j hxCh).1.2 hxB⟩
      caps := cap2
      caps_compact := hcap2_cpt
      caps_sub_ball := hcap2_sub
      caps_core := fun j => by
        obtain ⟨V, hV_open, hV_ne, hV_sub⟩ := hcap2_core j
        refine ⟨V, hV_open, hV_ne, fun y hyV => ⟨hV_sub hyV, fun hyB' => ?_⟩⟩
        exact Set.disjoint_left.mp (hch2_disj_body' j)
          ((ch2 j).scaledEmbed_ball_one_subset_imgBall (hch2_scale j) (hcap2_sub j (hV_sub hyV)))
          hyB' }

end ChartContractionAndOffPathStep

/-! ## Part 2 — Minimal Single-Step Smooth Squeezing Interface (`SingleNhdTowerSqueezingStep4D`) -/

section SingleNhdTowerSqueezingInterface

/-- **Minimal Single-Neighborhood Smooth Tower-Squeezing Step (`SingleNhdTowerSqueezingStep4D`)**:
Matches the exact single-step smooth output of BKKPR Ch. 17–18 (`SeamCollarAndGlue4D` +
`SymContract4D` + `AsymContract4D` + Ch. 13.2 Kirby dotted-unlink model) inside ONE compact smooth
4-manifold neighborhood `N` containing a 1-storey capped tower `T₀ : OneStoreyCappedTower M (Set.range b.map) n`:
- Purely recursive (`initStage : Stage 0`, `nextStage : Stage k → Stage (k + 1)`): NEVER quantifies
  over arbitrary/degenerate topological `FiniteCappedTower`s!
- Each `s : Stage k` carries its compact `k`-storey body `body s ⊆ T₀.carrier ⊆ N`, open interior
  `openInt s`, BKKPR Thm. 13.2 homeomorphism `stageHomeo s : body s ≃ₜ kirbyTowerCompactBody spec (depth s)`,
  and pairwise disjoint smooth 4D chart balls `capChart s p hp ⊆ T₀.intSet` isolating each cap
  `cap s p hp` with an open nonempty 4D core outside `body s`.
- Metric `< 1 / 2^k` cap squeezing (BKKPR Lemma 18.7) is performed **AUTOMATICALLY** inside each
  `capChart` during the `Nat.rec` tower exhaustion in Part 3, producing literal
  `KirbyTowerExhaustionData b N T₀ hT₀_sub hDisjK`! -/
structure SingleNhdTowerSqueezingStep4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} (b : FramedDiskBoundary M K_obs) (N : Set M)
    {n : ℕ} (T₀ : OneStoreyCappedTower M (Set.range b.map) n)
    (hT₀_sub : T₀.carrier ⊆ N)
    (hDisjK : Disjoint T₀.carrier K_obs)
    (spec : RamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight) where
  /-- Smooth `k`-storey tower state inside `T₀` (carrying smooth surface stages, caps, collar seams,
  and Ch. 13.2 dotted-unlink Kirby model data). -/
  Stage : ℕ → Type
  /-- Strictly increasing Kirby-model Bing–Whitehead stage depth (`1 ≤ depth initStage`). -/
  depth : ∀ {k : ℕ}, Stage k → ℕ
  /-- Compact `k`-storey tower body inside `T₀.carrier ⊆ N`. -/
  body : ∀ {k : ℕ}, Stage k → Set M
  body_compact : ∀ {k : ℕ} (s : Stage k), IsCompact (body s)
  body_subset : ∀ {k : ℕ} (s : Stage k), body s ⊆ T₀.carrier
  bdy_subset : ∀ {k : ℕ} (s : Stage k), Set.range b.map ⊆ body s
  /-- Open 4D interior of the `k`-storey tower body. -/
  openInt : ∀ {k : ℕ}, Stage k → Set M
  openInt_open : ∀ {k : ℕ} (s : Stage k), IsOpen (openInt s)
  openInt_subset : ∀ {k : ℕ} (s : Stage k), openInt s ⊆ body s
  /-- BKKPR Theorem 13.2 finite-stage dotted-unlink Kirby-model homeomorphism. -/
  stageHomeo : ∀ {k : ℕ} (s : Stage k),
    (body s : Set M) ≃ₜ (kirbyTowerCompactBody spec (depth s) : Set StandardHandleH)
  stageHomeo_openInt : ∀ {k : ℕ} (s : Stage k) (x : body s),
    x.1 ∈ openInt s ↔ (stageHomeo s x).1 ∈ kirbyTowerBody spec (depth s) ∩ handleInterior
  /-- Pairwise disjoint smooth 4D chart balls isolating the top-stage caps inside `T₀.intSet`. -/
  capChart : ∀ {k : ℕ} (s : Stage k) (p : List ℕ), p ∈ spec.paths (depth s) → SmoothChart4D M (∅ : Set M)
  capChart_scale : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    (capChart s p hp).scale ≤ (capChart s p hp).radius
  capChart_sub_int : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    (capChart s p hp).imgBall ⊆ T₀.intSet
  capChart_disj : ∀ {k : ℕ} (s : Stage k) {p₁ p₂ : List ℕ}
    (hp₁ : p₁ ∈ spec.paths (depth s)) (hp₂ : p₂ ∈ spec.paths (depth s)),
    p₁ ≠ p₂ → Disjoint (capChart s p₁ hp₁).imgBall (capChart s p₂ hp₂).imgBall
  /-- Compact stage-`k` cap neighborhood for path `p ∈ spec.paths (depth s)` inside `capChart`. -/
  cap : ∀ {k : ℕ} (s : Stage k) (p : List ℕ), p ∈ spec.paths (depth s) → Set M
  cap_compact : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    IsCompact (cap s p hp)
  cap_sub_ball : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    cap s p hp ⊆ (capChart s p hp).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
  cap_openCore : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    ∃ U : Set M, IsOpen U ∧ U.Nonempty ∧ U ⊆ cap s p hp \ body s
  /-- Stage 0: initial 1-storey smooth capped tower inside `T₀`. -/
  initStage : Stage 0
  initDepth_pos : 1 ≤ depth initStage
  initHomeo_attaching : ∀ p : attachingRegion,
    (stageHomeo initStage ⟨b.map p, bdy_subset initStage ⟨p, rfl⟩⟩).1 = p.1
  initChart_disj_bdy : ∀ (p : List ℕ) (hp : p ∈ spec.paths (depth initStage)),
    Disjoint (Set.range b.map) (capChart initStage p hp).imgBall
  /-- **Single-Step Smooth Tower Extension (`nextStage`, BKKPR Prop. 18.1 + Thm. 13.2)**:
  Extends `s : Stage k` to `nextStage s : Stage (k + 1)` strictly inside `body s ∪ ⋃ p, cap s p hp`,
  extending `stageHomeo s`, hitting every `cap s p hp \ body s`, nesting child cap charts strictly
  inside parent caps away from `body s`, and mapping collar tubes of `spec` into parent caps. -/
  nextStage : ∀ {k : ℕ}, Stage k → Stage (k + 1)
  nextDepth_gt : ∀ {k : ℕ} (s : Stage k), depth s < depth (nextStage s)
  nextBody_mono : ∀ {k : ℕ} (s : Stage k), body s ⊆ body (nextStage s)
  nextBody_subset : ∀ {k : ℕ} (s : Stage k),
    body (nextStage s) ⊆ body s ∪ ⋃ (p : List ℕ) (hp : p ∈ spec.paths (depth s)), cap s p hp
  nextOpenInt_mono : ∀ {k : ℕ} (s : Stage k), openInt s ⊆ openInt (nextStage s)
  nextCap_hit : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    ((cap s p hp \ body s) ∩ body (nextStage s)).Nonempty
  nextHomeo_compat : ∀ {k : ℕ} (s : Stage k) (x : body s),
    (stageHomeo (nextStage s) ⟨x.1, nextBody_mono s x.2⟩).1 = (stageHomeo s x).1
  nextChart_nested : ∀ {k : ℕ} (s : Stage k) (q : List ℕ) (hq : q ∈ spec.paths (depth (nextStage s))),
    (capChart (nextStage s) q hq).imgBall ⊆
      cap s (q.drop (depth (nextStage s) - depth s))
        (collarTube_subset_openCollarTube_of_lt spec (nextDepth_gt s) hq).1 ∧
    Disjoint (body s) (capChart (nextStage s) q hq).imgBall
  nextHomeo_mem_prevCap : ∀ {k : ℕ} (s : Stage k) (x : body (nextStage s))
    (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    (stageHomeo (nextStage s) x).1 ∈ collarTube (spec.emb p) (towerCarveDepth_pos (depth s)) le_rfl →
    x.1 ∈ cap s p hp

namespace SingleNhdTowerSqueezingStep4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
  {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
  {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
  {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}

/-- Pure `Nat.rec` sequence of smooth finite-storey tower states generated by `S`. -/
def stageSeq (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    (k : ℕ) → S.Stage k
  | 0 => S.initStage
  | k + 1 => S.nextStage (stageSeq S k)

/-- Stage depth sequence `k ↦ S.depth (S.stageSeq k)`. -/
abbrev depthSeq (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) : ℕ :=
  S.depth (S.stageSeq k)

lemma depthSeq_pos (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    1 ≤ S.depthSeq 0 :=
  S.initDepth_pos

lemma depthSeq_strictMono (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    StrictMono S.depthSeq :=
  strictMono_nat_of_lt_succ fun k => S.nextDepth_gt (S.stageSeq k)

lemma cap_disjoint (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k : ℕ} (s : S.Stage k) {p₁ p₂ : List ℕ}
    (hp₁ : p₁ ∈ spec.paths (S.depth s)) (hp₂ : p₂ ∈ spec.paths (S.depth s)) (hne : p₁ ≠ p₂) :
    Disjoint (S.cap s p₁ hp₁) (S.cap s p₂ hp₂) :=
  (S.capChart_disj s hp₁ hp₂ hne).mono
    ((S.cap_sub_ball s p₁ hp₁).trans
      ((S.capChart s p₁ hp₁).scaledEmbed_ball_one_subset_imgBall (S.capChart_scale s p₁ hp₁)))
    ((S.cap_sub_ball s p₂ hp₂).trans
      ((S.capChart s p₂ hp₂).scaledEmbed_ball_one_subset_imgBall (S.capChart_scale s p₂ hp₂)))

lemma cap_subset_int (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k : ℕ} (s : S.Stage k) (p : List ℕ) (hp : p ∈ spec.paths (S.depth s)) :
    S.cap s p hp ⊆ T₀.intSet :=
  ((S.cap_sub_ball s p hp).trans
    ((S.capChart s p hp).scaledEmbed_ball_one_subset_imgBall (S.capChart_scale s p hp))).trans
    (S.capChart_sub_int s p hp)

/-- Canonical cardinality of distinct stage-`k` paths in `spec.paths (S.depthSeq k)`. -/
def pathCount (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) : ℕ :=
  (spec.paths (S.depthSeq k)).toFinset.card

/-- Canonical bijection between `{p // p ∈ (spec.paths (S.depthSeq k)).toFinset}` and `Fin (S.pathCount k)`. -/
def pathEquiv (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset} ≃ Fin (S.pathCount k) :=
  (spec.paths (S.depthSeq k)).toFinset.equivFin

def pathOfIdx (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (j : Fin (S.pathCount k)) : List ℕ :=
  ((S.pathEquiv k).symm j).1

lemma pathOfIdx_mem (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (j : Fin (S.pathCount k)) :
    S.pathOfIdx k j ∈ spec.paths (S.depthSeq k) :=
  List.mem_toFinset.mp ((S.pathEquiv k).symm j).2

def idxOfPath (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) : Fin (S.pathCount k) :=
  S.pathEquiv k ⟨p, List.mem_toFinset.mpr hp⟩

lemma pathOfIdx_idxOfPath (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) :
    S.pathOfIdx k (S.idxOfPath k p hp) = p :=
  congrArg Subtype.val ((S.pathEquiv k).symm_apply_apply ⟨p, List.mem_toFinset.mpr hp⟩)

lemma pathOfIdx_inj (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    Function.Injective (S.pathOfIdx k) := fun _ _ hEq =>
  (S.pathEquiv k).symm.injective (Subtype.ext hEq)

lemma idxOfPath_inj (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    {p₁ p₂ : List ℕ} (hp₁ : p₁ ∈ spec.paths (S.depthSeq k)) (hp₂ : p₂ ∈ spec.paths (S.depthSeq k))
    (hne : p₁ ≠ p₂) :
    S.idxOfPath k p₁ hp₁ ≠ S.idxOfPath k p₂ hp₂ := fun hEq =>
  hne (by rw [← S.pathOfIdx_idxOfPath k p₁ hp₁, ← S.pathOfIdx_idxOfPath k p₂ hp₂, hEq])

end SingleNhdTowerSqueezingStep4D

end SingleNhdTowerSqueezingInterface

/-! ## Part 3 — Pure `Nat.rec` Construction of Literal `KirbyTowerExhaustionData`, `IsStandard`,
& Interior-Preserving `FlatFramedDiskEmbedding` -/

section RecursiveTowerExhaustion4D

private lemma finiteCappedTower_ext {M : Type*} [MetricSpace M] {bdy carrier₀ : Set M} {k : ℕ}
    {T₁ T₂ : FiniteCappedTower M bdy carrier₀ k}
    (hsh : T₁.stageHeight = T₂.stageHeight)
    (hbody : T₁.body = T₂.body)
    (hopen : T₁.openInt = T₂.openInt)
    (hcaps : T₁.caps = T₂.caps) : T₁ = T₂ := by
  cases T₁
  cases T₂
  simp only at hsh hbody hopen hcaps
  subst hsh; subst hbody; subst hopen; subst hcaps
  rfl

/-- Internal `Nat.rec` squeezed stage state tracking the exact `FiniteCappedTower` produced by
`towerBuildingPermit_of_squeezed_step`, together with the cumulative ambient homeomorphism `H : M ≃ₜ M`
conjugating the un-distorted smooth stage `S.stageSeq k` onto `T`. -/
private structure RecSqueezedState
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) where
  T : FiniteCappedTower M (Set.range b.map) T₀.carrier (k + 1)
  hT : HasOpenCapCores T₀ T
  H : M ≃ₜ M
  hH_body : T.body = H '' S.body (S.stageSeq k)
  hH_open : T.openInt = H '' S.openInt (S.stageSeq k)
  hH_caps : T.caps = Finset.univ.image
    (fun j : Fin (S.pathCount k) => H '' S.cap (S.stageSeq k) (S.pathOfIdx k j) (S.pathOfIdx_mem k j))
  hH_fix_compl_int : ∀ x ∉ T₀.intSet, H x = x
  hH_fix_bdy : ∀ x ∈ Set.range b.map, H x = x

/-- Internal single-step transition record from `prev : RecSqueezedState S k` to `RecSqueezedState S (k + 1)`,
bundling BOTH the exact `RawCapReplacementData T₀ prev.T` fed into `SmoothCapReplacementStep` AND the
resulting squeezed `RecSqueezedState S (k + 1)` with its exact 1-step compatibility proofs! -/
private structure RecSqueezedTransition
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (prev : RecSqueezedState S k) where
  raw : RawCapReplacementData T₀ prev.T
  next : RecSqueezedState S (k + 1)
  hs : M ≃ₜ M
  hs_eq : hs = (exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    raw.charts raw.charts_scale
    (fun j => fun y hy => ⟨raw.charts_sub_int j hy, Set.notMem_empty y⟩)
    raw.charts_disj raw.caps raw.caps_compact raw.caps_sub_ball
    (show (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) by positivity)).choose
  next_stageHeight : next.T.stageHeight = fun i =>
    if hi : i.1 < k + 1 then prev.T.stageHeight ⟨i.1, hi⟩ else skyscraperStageHeight (k + 1)
  next_body_eq : next.T.body = hs '' raw.body
  next_open_eq : next.T.openInt = hs '' raw.openInt
  next_caps_eq : next.T.caps = Finset.univ.image (fun j => hs '' raw.caps j)
  H_agree_prev : ∀ x ∈ S.body (S.stageSeq k), next.H x = prev.H x
  cap_nested : ∀ (q : List ℕ) (hq : q ∈ spec.paths (S.depthSeq (k + 1))),
    next.H '' S.cap (S.stageSeq (k + 1)) q hq ⊆
      prev.H '' S.cap (S.stageSeq k) (q.drop (S.depthSeq (k + 1) - S.depthSeq k))
        (collarTube_subset_openCollarTube_of_lt spec (S.depthSeq_strictMono (Nat.lt_succ_self k)) hq).1
  next_H_pres_prevCap : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) {x : M},
    x ∈ S.cap (S.stageSeq k) p hp → next.H x ∈ prev.H '' S.cap (S.stageSeq k) p hp

/-- Base case (`k = 0`) of the `Nat.rec` squeezed stage construction. -/
private def mkRecSqueezedStateZero
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    RecSqueezedState S 0 := by
  classical
  let charts0 : Fin (S.pathCount 0) → SmoothChart4D M (∅ : Set M) :=
    fun j => S.capChart (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  let caps0 : Fin (S.pathCount 0) → Set M :=
    fun j => S.cap (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  have hcharts0_scale : ∀ j, (charts0 j).scale ≤ (charts0 j).radius :=
    fun j => S.capChart_scale (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  have hcharts0_sub : ∀ j, (charts0 j).imgBall ⊆ T₀.intSet \ (∅ : Set M) :=
    fun j y hy => ⟨S.capChart_sub_int (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j) hy,
      Set.notMem_empty y⟩
  have hcharts0_disj : Pairwise (fun i j => Disjoint (charts0 i).imgBall (charts0 j).imgBall) :=
    fun i j hij => S.capChart_disj (S.stageSeq 0) (S.pathOfIdx_mem 0 i) (S.pathOfIdx_mem 0 j)
      (fun h => hij (S.pathOfIdx_inj 0 h))
  have hcaps0_cpt : ∀ j, IsCompact (caps0 j) :=
    fun j => S.cap_compact (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  have hcaps0_sub : ∀ j, caps0 j ⊆ (charts0 j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 :=
    fun j => S.cap_sub_ball (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  have hex := exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    charts0 hcharts0_scale hcharts0_sub hcharts0_disj caps0 hcaps0_cpt hcaps0_sub
    (show (0 : ℝ) < 1 / (2 : ℝ) ^ 0 by positivity)
  let hs₀ : M ≃ₜ M := hex.choose
  have hhs₀_out := hex.choose_spec.1
  have hhs₀_outW := hex.choose_spec.2.1
  have hhs₀_maps := hex.choose_spec.2.2.2.1
  have hhs₀_disj := hex.choose_spec.2.2.2.2.2
  have hhs₀_fix_compl : ∀ x ∉ T₀.intSet, hs₀ x = x := fun x hx =>
    hhs₀_outW x (fun h => hx h.1)
  have hhs₀_fix_bdy : ∀ x ∈ Set.range b.map, hs₀ x = x := fun x hx => by
    apply hhs₀_out x
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hxj⟩
    exact Set.disjoint_left.mp (S.initChart_disj_bdy (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)) hx
      ((charts0 j).scaledEmbed_ball_one_subset_imgBall (hcharts0_scale j) hxj)
  have hhs₀_body_sub : hs₀ '' S.body (S.stageSeq 0) ⊆ T₀.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxU : x ∈ T₀.intSet \ (∅ : Set M)
    · exact T₀.intSet_subset (homeo_mapsTo_of_fix_compl' hs₀ hhs₀_outW hxU).1
    · rw [hhs₀_outW x hxU]
      exact S.body_subset (S.stageSeq 0) hx
  let T0 : FiniteCappedTower M (Set.range b.map) T₀.carrier 1 :=
    { stageHeight := fun _ => skyscraperStageHeight 0
      stageHeight_ge_four := fun _ => skyscraperStageHeight_ge_four 0
      body := hs₀ '' S.body (S.stageSeq 0)
      isCompact_body := (S.body_compact (S.stageSeq 0)).image hs₀.continuous
      body_subset := hhs₀_body_sub
      bdy_subset := fun x hx => ⟨x, S.bdy_subset (S.stageSeq 0) hx, hhs₀_fix_bdy x hx⟩
      openInt := hs₀ '' S.openInt (S.stageSeq 0)
      isOpen_openInt := hs₀.isOpenMap _ (S.openInt_open (S.stageSeq 0))
      openInt_subset := Set.image_mono (S.openInt_subset (S.stageSeq 0))
      caps := Finset.univ.image (fun j => hs₀ '' caps0 j)
      caps_compact := fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        exact (hcaps0_cpt j).image hs₀.continuous
      caps_subset := fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        exact ((hhs₀_maps j).trans
          ((charts0 j).scaledEmbed_ball_one_subset_imgBall (hcharts0_scale j))).trans
          ((S.capChart_sub_int (S.stageSeq 0) _ _).trans T₀.intSet_subset)
      caps_disjoint := fun C₁ hC₁ C₂ hC₂ hne => by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁) with ⟨j₁, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨j₂, -, rfl⟩
        exact hhs₀_disj (fun hEq => hne (by rw [hEq])) }
  have hT0 : HasOpenCapCores T₀ T0 := fun C hC => by
    rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
    obtain ⟨U, hU_open, hU_ne, hU_sub⟩ :=
      S.cap_openCore (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
    refine ⟨hs₀ '' U, hs₀.isOpenMap _ hU_open, hU_ne.image hs₀, ?_⟩
    rintro _ ⟨x, hxU, rfl⟩
    have hx := hU_sub hxU
    refine ⟨⟨⟨x, hx.1, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨y, hyB, hyx⟩
      exact hx.2 (hs₀.injective hyx ▸ hyB)
    · exact S.capChart_sub_int (S.stageSeq 0) _ _
        ((charts0 j).scaledEmbed_ball_one_subset_imgBall (hcharts0_scale j) (hhs₀_maps j ⟨x, hx.1, rfl⟩))
  exact
    { T := T0
      hT := hT0
      H := hs₀
      hH_body := rfl
      hH_open := rfl
      hH_caps := rfl
      hH_fix_compl_int := hhs₀_fix_compl
      hH_fix_bdy := hhs₀_fix_bdy }

/-- Inductive step (`k → k + 1`) of the `Nat.rec` squeezed stage construction. -/
private def mkRecSqueezedTransition
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (prev : RecSqueezedState S k) :
    RecSqueezedTransition S k prev := by
  classical
  let s_k := S.stageSeq k
  let s_next := S.stageSeq (k + 1)
  let m := S.pathCount (k + 1)
  let ch_raw : Fin m → SmoothChart4D M (∅ : Set M) :=
    fun j => S.capChart s_next (S.pathOfIdx (k + 1) j) (S.pathOfIdx_mem (k + 1) j)
  let A_raw : Fin m → Set M :=
    fun j => S.cap s_next (S.pathOfIdx (k + 1) j) (S.pathOfIdx_mem (k + 1) j)
  let p_par : Fin m → List ℕ :=
    fun j => (S.pathOfIdx (k + 1) j).drop (S.depthSeq (k + 1) - S.depthSeq k)
  have hp_par : ∀ j : Fin m, p_par j ∈ spec.paths (S.depthSeq k) := fun j =>
    (collarTube_subset_openCollarTube_of_lt spec (S.depthSeq_strictMono (Nat.lt_succ_self k))
      (S.pathOfIdx_mem (k + 1) j)).1
  have hch_raw_scale : ∀ j, (ch_raw j).scale ≤ (ch_raw j).radius :=
    fun j => S.capChart_scale s_next _ _
  have hch_raw_disj : Pairwise (fun i j => Disjoint (ch_raw i).imgBall (ch_raw j).imgBall) :=
    fun i j hij => S.capChart_disj s_next (S.pathOfIdx_mem (k + 1) i) (S.pathOfIdx_mem (k + 1) j)
      (fun h => hij (S.pathOfIdx_inj (k + 1) h))
  have hch_raw_nested : ∀ j, (ch_raw j).imgBall ⊆ S.cap s_k (p_par j) (hp_par j) ∧
      Disjoint (S.body s_k) (ch_raw j).imgBall :=
    fun j => S.nextChart_nested s_k (S.pathOfIdx (k + 1) j) (S.pathOfIdx_mem (k + 1) j)
  have hH_maps_int : ∀ x ∈ T₀.intSet, prev.H x ∈ T₀.intSet :=
    fun _ hx => homeo_mapsTo_of_fix_compl' prev.H prev.hH_fix_compl_int hx
  -- Open images `W j := prev.H '' ((ch_raw j).scaledEmbed '' Metric.ball 0 1)` inside `T₀.intSet`:
  let W : Fin m → Set M :=
    fun j => prev.H '' ((ch_raw j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1)
  have hW_open : ∀ j, IsOpen (W j) := fun j => by
    have hopen_ball : IsOpen ((ch_raw j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1) := by
      rw [← (ch_raw j).toEmbeddedClosedBall_openCore (hch_raw_scale j)]
      exact ((ch_raw j).toEmbeddedClosedBall (hch_raw_scale j)).isOpen_interior
    exact prev.H.isOpenMap _ hopen_ball
  have hW_mem0 : ∀ j, prev.H ((ch_raw j).scaledEmbed 0) ∈ W j :=
    fun j => ⟨(ch_raw j).scaledEmbed 0, ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩, rfl⟩
  have hW_sub_int : ∀ j, W j ⊆ T₀.intSet := fun j => by
    rintro _ ⟨x, hx, rfl⟩
    exact hH_maps_int x (S.capChart_sub_int s_next _ _
      ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) hx))
  have hW_sub_prevCap : ∀ j, W j ⊆ prev.H '' S.cap s_k (p_par j) (hp_par j) := fun j =>
    Set.image_mono (((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j)).trans
      (hch_raw_nested j).1)
  have hW_disj_prevBody : ∀ j, Disjoint prev.T.body (W j) := fun j => by
    rw [prev.hH_body]
    exact Set.disjoint_image_of_injective prev.H.injective
      ((hch_raw_nested j).2.mono_right ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j)))
  have hW_pw : Pairwise (fun i j => Disjoint (W i) (W j)) := fun i j hij =>
    Set.disjoint_image_of_injective prev.H.injective
      ((hch_raw_disj hij).mono
        ((ch_raw i).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale i))
        ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j)))
  -- Fresh ambient smooth coordinate balls `ch_M j` centered at `prev.H ((ch_raw j).scaledEmbed 0)` inside `W j`:
  have hchM_ex : ∀ j : Fin m,
      ∃ ch : SmoothChart4D M (∅ : Set M),
        ch.scaledEmbed 0 = prev.H ((ch_raw j).scaledEmbed 0) ∧
        ch.scale ≤ ch.radius ∧
        ch.imgBall ⊆ W j := fun j => by
    obtain ⟨ch, h0, h10, hsub, _, _, _, _, _⟩ :=
      exists_smoothChart4D_at isClosed_empty (hW_open j) (hW_mem0 j) (Set.notMem_empty _) zero_lt_one
    exact ⟨ch, h0, by linarith [ch.scale_pos], hsub.trans Set.sdiff_subset⟩
  choose ch_M hchM_0 hchM_scale hchM_subW using hchM_ex
  -- Pull back each open ball `(ch_M j).scaledEmbed '' Metric.ball 0 1` by `prev.H`:
  let U_tgt : Fin m → Set M :=
    fun j => prev.H ⁻¹' ((ch_M j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1)
  have hU_tgt_open : ∀ j, IsOpen (U_tgt j) := fun j => by
    have hopen : IsOpen ((ch_M j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1) := by
      rw [← (ch_M j).toEmbeddedClosedBall_openCore (hchM_scale j)]
      exact ((ch_M j).toEmbeddedClosedBall (hchM_scale j)).isOpen_interior
    exact hopen.preimage prev.H.continuous
  have hU_tgt_0 : ∀ j, (ch_raw j).scaledEmbed 0 ∈ U_tgt j := fun j => by
    change prev.H ((ch_raw j).scaledEmbed 0) ∈
      (ch_M j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
    rw [← hchM_0 j]
    exact ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
  -- Simultaneous smooth-ball radial contraction `φ` sending `A_raw j` into `U_tgt j`:
  have hexΦ :=
    exists_simultaneous_chart_contraction_into_open ch_raw hch_raw_scale hch_raw_disj
      A_raw (fun j => S.cap_compact s_next _ _) (fun j => S.cap_sub_ball s_next _ _)
      U_tgt hU_tgt_open hU_tgt_0
  let φ : M ≃ₜ M := hexΦ.choose
  have hφ_out := hexΦ.choose_spec.1
  have hφ_pres := hexΦ.choose_spec.2.1
  have hφ_maps := hexΦ.choose_spec.2.2
  have hφ_fix_prevBody : ∀ x ∈ S.body s_k, φ x = x := fun x hx => by
    apply hφ_out x
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hxj⟩
    exact Set.disjoint_left.mp (hch_raw_nested j).2 hx
      ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) hxj)
  have hφ_fix_compl_int : ∀ x ∉ T₀.intSet, φ x = x := fun x hx => by
    apply hφ_out x
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hxj⟩
    exact hx (S.capChart_sub_int s_next _ _
      ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) hxj))
  have hφ_pres_prevCap : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) {x : M},
      x ∈ S.cap s_k p hp → φ x ∈ S.cap s_k p hp := fun p hp x hx => by
    by_cases hxU : x ∈ ⋃ j : Fin m, (ch_raw j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
    · rcases Set.mem_iUnion.mp hxU with ⟨j, hxj⟩
      have hx_par : x ∈ S.cap s_k (p_par j) (hp_par j) :=
        (hch_raw_nested j).1 ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) hxj)
      have hp_eq : p_par j = p := by
        by_contra hne
        exact Set.disjoint_left.mp (S.cap_disjoint s_k (hp_par j) hp hne) hx_par hx
      have hφx := (hch_raw_nested j).1
        ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) (hφ_pres j x hxj))
      have hcap_eq : S.cap s_k (p_par j) (hp_par j) = S.cap s_k p hp := by congr 1
      exact hcap_eq ▸ hφx
    · rw [hφ_out x hxU]; exact hx
  -- Combined pre-squeeze homeomorphism `G := φ.trans prev.H`:
  let G : M ≃ₜ M := φ.trans prev.H
  have hG_eq_prevBody : ∀ x ∈ S.body s_k, G x = prev.H x := fun x hx => by
    change prev.H (φ x) = prev.H x
    rw [hφ_fix_prevBody x hx]
  have hprevCap_mem : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)),
      prev.H '' S.cap s_k p hp ∈ prev.T.caps := fun p hp => by
    rw [prev.hH_caps]
    refine Finset.mem_image.mpr ⟨S.idxOfPath k p hp, Finset.mem_univ _, ?_⟩
    congr 2
    exact S.pathOfIdx_idxOfPath k p hp
  let raw : RawCapReplacementData T₀ prev.T :=
    { body := G '' S.body s_next
      body_compact := (S.body_compact s_next).image G.continuous
      body_mono := by
        rw [prev.hH_body]
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, S.nextBody_mono s_k hx, hG_eq_prevBody x hx⟩
      body_subset := by
        rintro _ ⟨x, hx, rfl⟩
        rcases S.nextBody_subset s_k hx with hxB | hxC
        · left
          rw [prev.hH_body, hG_eq_prevBody x hxB]
          exact ⟨x, hxB, rfl⟩
        · right
          rcases Set.mem_iUnion₂.mp hxC with ⟨p, hp, hxp⟩
          exact Set.mem_iUnion₂.mpr ⟨prev.H '' S.cap s_k p hp, hprevCap_mem p hp,
            ⟨φ x, hφ_pres_prevCap p hp hxp, rfl⟩⟩
      openInt := G '' S.openInt s_next
      openInt_open := G.isOpenMap _ (S.openInt_open s_next)
      openInt_mono := by
        rw [prev.hH_open]
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, S.nextOpenInt_mono s_k hx, hG_eq_prevBody x (S.openInt_subset s_k hx)⟩
      openInt_subset := Set.image_mono (S.openInt_subset s_next)
      capHit := fun C hC => by
        rw [prev.hH_caps] at hC
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        let p := S.pathOfIdx k j
        let hp := S.pathOfIdx_mem k j
        obtain ⟨x, ⟨hxp, hxnotB⟩, hxNext⟩ := S.nextCap_hit s_k p hp
        refine ⟨G x, ⟨⟨φ x, hφ_pres_prevCap p hp hxp, rfl⟩, ?_⟩, ⟨x, hxNext, rfl⟩⟩
        rw [prev.hH_body]
        rintro ⟨x', hx'B, hEq⟩
        have hφ_eq : φ x = x' := prev.H.injective hEq.symm
        have hx_eq : x = x' := φ.injective (hφ_eq.trans (hφ_fix_prevBody x' hx'B).symm)
        exact hxnotB (hx_eq ▸ hx'B)
      capCount := m
      charts := ch_M
      charts_scale := hchM_scale
      charts_sub_int := fun j => (hchM_subW j).trans (hW_sub_int j)
      charts_disj := fun i j hij => (hW_pw hij).mono (hchM_subW i) (hchM_subW j)
      charts_nested := fun j =>
        ⟨prev.H '' S.cap s_k (p_par j) (hp_par j), hprevCap_mem (p_par j) (hp_par j),
          (hchM_subW j).trans (hW_sub_prevCap j),
          (hW_disj_prevBody j).mono_right (hchM_subW j)⟩
      caps := fun j => G '' A_raw j
      caps_compact := fun j => (S.cap_compact s_next _ _).image G.continuous
      caps_sub_ball := fun j => by
        rintro _ ⟨x, hxA, rfl⟩
        exact hφ_maps j ⟨x, hxA, rfl⟩
      caps_core := fun j => by
        obtain ⟨V, hV_open, hV_ne, hV_sub⟩ :=
          S.cap_openCore s_next (S.pathOfIdx (k + 1) j) (S.pathOfIdx_mem (k + 1) j)
        refine ⟨G '' V, G.isOpenMap _ hV_open, hV_ne.image G, ?_⟩
        rintro _ ⟨x, hxV, rfl⟩
        have hx := hV_sub hxV
        refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
        rintro ⟨y, hyB, hyx⟩
        exact hx.2 (G.injective hyx ▸ hyB) }
  -- Apply the EXACT `exists_simultaneous_cap_squeezing_homeo` at tolerance `1 / 2^(k + 1)`:
  have hex := exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    raw.charts raw.charts_scale
    (fun j => fun y hy => ⟨raw.charts_sub_int j hy, Set.notMem_empty y⟩)
    raw.charts_disj raw.caps raw.caps_compact raw.caps_sub_ball
    (show (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) by positivity)
  let hs : M ≃ₜ M := hex.choose
  have hhs_out := hex.choose_spec.1
  have hhs_outW := hex.choose_spec.2.1
  have hhs_pres_open := hex.choose_spec.2.2.1
  have hhs_maps := hex.choose_spec.2.2.2.1
  have hhs_disj := hex.choose_spec.2.2.2.2.2
  have hhs_fix_prevBody : ∀ y ∈ prev.T.body, hs y = y := fun y hy => by
    apply hhs_out y
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hyj⟩
    obtain ⟨_, _, _, hdisjB⟩ := raw.charts_nested j
    exact Set.disjoint_left.mp hdisjB hy
      ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j) hyj)
  have hhs_pres_prevCap : ∀ C ∈ prev.T.caps, ∀ y ∈ C, hs y ∈ C := fun C hC y hyC => by
    by_cases hyU : y ∈ ⋃ j : Fin raw.capCount,
        (raw.charts j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
    · rcases Set.mem_iUnion.mp hyU with ⟨j, hyj⟩
      obtain ⟨C₁, hC₁, hsubC₁, _⟩ := raw.charts_nested j
      have hyC₁ : y ∈ C₁ := hsubC₁
        ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j) hyj)
      have hEq : C₁ = C := by
        by_contra hne
        exact Set.disjoint_left.mp (prev.T.caps_disjoint hC₁ hC hne) hyC₁ hyC
      subst hEq
      exact hsubC₁
        ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j) (hhs_pres_open j y hyj))
    · rw [hhs_out y hyU]; exact hyC
  have hhs_body_sub : hs '' raw.body ⊆ prev.T.body ∪ ⋃ C ∈ prev.T.caps, C := by
    rintro _ ⟨y, hy, rfl⟩
    rcases raw.body_subset hy with hyB | hyC
    · rw [hhs_fix_prevBody y hyB]; exact Or.inl hyB
    · rcases Set.mem_iUnion₂.mp hyC with ⟨C, hC, hyC'⟩
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨C, hC, hhs_pres_prevCap C hC y hyC'⟩)
  have hhs_body_mono : prev.T.body ⊆ hs '' raw.body :=
    fun y hy => ⟨y, raw.body_mono hy, hhs_fix_prevBody y hy⟩
  let T_next : FiniteCappedTower M (Set.range b.map) T₀.carrier (k + 2) :=
    { stageHeight := fun i =>
        if hi : i.1 < k + 1 then prev.T.stageHeight ⟨i.1, hi⟩ else skyscraperStageHeight (k + 1)
      stageHeight_ge_four := fun i => by
        by_cases hi : i.1 < k + 1
        · simp only [dite_eq_left hi]; exact prev.T.stageHeight_ge_four ⟨i.1, hi⟩
        · simp only [dite_eq_right hi]; exact skyscraperStageHeight_ge_four (k + 1)
      body := hs '' raw.body
      isCompact_body := raw.body_compact.image hs.continuous
      body_subset := hhs_body_sub.trans (union_subset prev.T.body_subset (iUnion₂_subset prev.T.caps_subset))
      bdy_subset := prev.T.bdy_subset.trans hhs_body_mono
      openInt := hs '' raw.openInt
      isOpen_openInt := hs.isOpenMap _ raw.openInt_open
      openInt_subset := Set.image_mono raw.openInt_subset
      caps := Finset.univ.image (fun j => hs '' raw.caps j)
      caps_compact := fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        exact (raw.caps_compact j).image hs.continuous
      caps_subset := fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        exact ((hhs_maps j).trans
          ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j))).trans
          ((raw.charts_sub_int j).trans T₀.intSet_subset)
      caps_disjoint := fun C₁ hC₁ C₂ hC₂ hne => by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁) with ⟨j₁, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨j₂, -, rfl⟩
        exact hhs_disj (fun hEq => hne (by rw [hEq])) }
  have hT_next : HasOpenCapCores T₀ T_next := fun C hC => by
    rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
    obtain ⟨V, hV_open, hV_ne, hV_sub⟩ := raw.caps_core j
    refine ⟨hs '' V, hs.isOpenMap _ hV_open, hV_ne.image hs, ?_⟩
    rintro _ ⟨y, hyV, rfl⟩
    have hy := hV_sub hyV
    refine ⟨⟨⟨y, hy.1, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨z, hzB, hzy⟩
      exact hy.2 (hs.injective hzy ▸ hzB)
    · exact raw.charts_sub_int j
        ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j)
          (hhs_maps j ⟨y, hy.1, rfl⟩))
  let H_next : M ≃ₜ M := G.trans hs
  have hH_next_body : T_next.body = H_next '' S.body s_next := by
    change hs '' (G '' S.body s_next) = _
    rw [← Set.image_comp]; rfl
  have hH_next_open : T_next.openInt = H_next '' S.openInt s_next := by
    change hs '' (G '' S.openInt s_next) = _
    rw [← Set.image_comp]; rfl
  have hH_next_caps : T_next.caps = Finset.univ.image
      (fun j : Fin m => H_next '' A_raw j) := by
    change Finset.univ.image (fun j => hs '' (G '' A_raw j)) = _
    congr 1; funext j; rw [← Set.image_comp]; rfl
  have hH_next_fix_compl : ∀ x ∉ T₀.intSet, H_next x = x := fun x hx => by
    change hs (prev.H (φ x)) = x
    rw [hφ_fix_compl_int x hx, prev.hH_fix_compl_int x hx, hhs_outW x (fun h => hx h.1)]
  have hH_agree_prev : ∀ x ∈ S.body s_k, H_next x = prev.H x := fun x hx => by
    change hs (G x) = prev.H x
    rw [hG_eq_prevBody x hx]
    exact hhs_fix_prevBody (prev.H x) (prev.hH_body.symm ▸ ⟨x, hx, rfl⟩)
  have hH_next_fix_bdy : ∀ x ∈ Set.range b.map, H_next x = x := fun x hx =>
    (hH_agree_prev x (S.bdy_subset s_k hx)).trans (prev.hH_fix_bdy x hx)
  let nextState : RecSqueezedState S (k + 1) :=
    { T := T_next
      hT := hT_next
      H := H_next
      hH_body := hH_next_body
      hH_open := hH_next_open
      hH_caps := hH_next_caps
      hH_fix_compl_int := hH_next_fix_compl
      hH_fix_bdy := hH_next_fix_bdy }
  refine
    { raw := raw
      next := nextState
      hs := hs
      hs_eq := rfl
      next_stageHeight := rfl
      next_body_eq := rfl
      next_open_eq := rfl
      next_caps_eq := rfl
      H_agree_prev := hH_agree_prev
      cap_nested := fun q hq => ?_
      next_H_pres_prevCap := fun p hp x hx => ?_ }
  · let j : Fin m := S.idxOfPath (k + 1) q hq
    have hj_path : S.pathOfIdx (k + 1) j = q := S.pathOfIdx_idxOfPath (k + 1) q hq
    have hcap_eq : S.cap s_next q hq = A_raw j := by
      dsimp only [A_raw]; congr 1; exact hj_path.symm
    have hpar_eq : p_par j = q.drop (S.depthSeq (k + 1) - S.depthSeq k) := by
      dsimp only [p_par]; rw [hj_path]
    rw [hcap_eq]
    have h1 : H_next '' A_raw j = hs '' raw.caps j := by
      change (hs ∘ G) '' A_raw j = hs '' (G '' A_raw j)
      exact Set.image_comp hs G (A_raw j)
    rw [h1]
    have hsub := ((hhs_maps j).trans
      ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j))).trans
      ((hchM_subW j).trans (hW_sub_prevCap j))
    have hpar_cap_eq : prev.H '' S.cap s_k (p_par j) (hp_par j) =
        prev.H '' S.cap s_k (q.drop (S.depthSeq (k + 1) - S.depthSeq k))
          (collarTube_subset_openCollarTube_of_lt spec (S.depthSeq_strictMono (Nat.lt_succ_self k)) hq).1 := by
      congr 2
    exact hpar_cap_eq ▸ hsub
  · change hs (prev.H (φ x)) ∈ prev.H '' S.cap s_k p hp
    exact hhs_pres_prevCap (prev.H '' S.cap s_k p hp) (hprevCap_mem p hp)
      (prev.H (φ x)) ⟨φ x, hφ_pres_prevCap p hp hx, rfl⟩

/-- Pure `Nat.rec` squeezed stage sequence `k ↦ RecSqueezedState S k`. -/
private def recSqueezedState
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    (k : ℕ) → RecSqueezedState S k
  | 0 => mkRecSqueezedStateZero S
  | k + 1 => (mkRecSqueezedTransition S k (recSqueezedState S k)).next

open Classical in
/-- On-path/off-path dispatcher returning `RawCapReplacementData T₀ T` for ANY `FiniteCappedTower`. -/
private def rawCapStepOfSingleNhd
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    ∀ {k : ℕ} (T : FiniteCappedTower M (Set.range b.map) T₀.carrier k),
      HasOpenCapCores T₀ T → RawCapReplacementData T₀ T
  | 0, T, hT => offPathSmoothCapReplacement T₀ T hT
  | k + 1, T, hT =>
    if h : T = (recSqueezedState S k).T then
      h ▸ (mkRecSqueezedTransition S k (recSqueezedState S k)).raw
    else
      offPathSmoothCapReplacement T₀ T hT

/-- **Literal `SmoothCapReplacementStep T₀` constructed from `SingleNhdTowerSqueezingStep4D`**:
Uses `S.initStage` at stage 0, the exact `Nat.rec` smooth squeezing transition on-path, and
`offPathSmoothCapReplacement` unconditionally off-path! -/
def smoothCapReplacementStep_of_singleNhdStep
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    SmoothCapReplacementStep T₀ where
  initBody := fun _ _ => S.body (S.stageSeq 0)
  initBody_compact := fun _ _ => S.body_compact (S.stageSeq 0)
  initBody_subset := fun _ _ => S.body_subset (S.stageSeq 0)
  initBody_bdy := fun _ _ => S.bdy_subset (S.stageSeq 0)
  initOpenInt := fun _ _ => S.openInt (S.stageSeq 0)
  initOpenInt_open := fun _ _ => S.openInt_open (S.stageSeq 0)
  initOpenInt_subset := fun _ _ => S.openInt_subset (S.stageSeq 0)
  initCapCount := fun _ _ => S.pathCount 0
  initCharts := fun _ _ j => S.capChart (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCharts_scale := fun _ _ j => S.capChart_scale (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCharts_sub_int := fun _ _ j => S.capChart_sub_int (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCharts_disj_bdy := fun _ _ j => S.initChart_disj_bdy (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCharts_disj := fun _ _ i j hij =>
    S.capChart_disj (S.stageSeq 0) (S.pathOfIdx_mem 0 i) (S.pathOfIdx_mem 0 j)
      (fun h => hij (S.pathOfIdx_inj 0 h))
  initCaps := fun _ _ j => S.cap (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCaps_compact := fun _ _ j => S.cap_compact (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCaps_sub_ball := fun _ _ j => S.cap_sub_ball (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCaps_core := fun _ _ j => S.cap_openCore (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  nextBody := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).body
  nextBody_compact := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).body_compact
  nextBody_mono := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).body_mono
  nextBody_subset := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).body_subset
  nextOpenInt := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).openInt
  nextOpenInt_open := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).openInt_open
  nextOpenInt_mono := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).openInt_mono
  nextOpenInt_subset := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).openInt_subset
  nextCapHit := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).capHit
  nextCapCount := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).capCount
  nextCharts := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).charts
  nextCharts_scale := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).charts_scale
  nextCharts_sub_int := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).charts_sub_int
  nextCharts_disj := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).charts_disj
  nextCharts_nested := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).charts_nested
  nextCaps := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).caps
  nextCaps_compact := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).caps_compact
  nextCaps_sub_ball := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).caps_sub_ball
  nextCaps_core := fun T hT _ _ => (rawCapStepOfSingleNhd S T hT).caps_core

/-- Exact stage-by-stage coincidence between `squeezedTowerSeq` of `smoothCapReplacementStep_of_singleNhdStep S`
and our `Nat.rec` state `recSqueezedState S k`! -/
private lemma squeezedTowerSeq_eq_recSqueezedState
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    ∀ k : ℕ,
      squeezedTowerSeq (towerBuildingPermit_of_squeezed_step T₀
        (smoothCapReplacementStep_of_singleNhdStep S)) k =
      (recSqueezedState S k).T := by
  let step := smoothCapReplacementStep_of_singleNhdStep S
  let permit := towerBuildingPermit_of_squeezed_step T₀ step
  intro k
  induction k with
  | zero =>
    apply finiteCappedTower_ext
    · rfl
    · rfl
    · rfl
    · rfl
  | succ m ih =>
    let T_m := squeezedTowerSeq permit m
    let hT_m : HasOpenCapCores T₀ T_m := squeezedTowerSeq_valid permit m
    let tr := mkRecSqueezedTransition S m (recSqueezedState S m)
    have hstep_eq : ∀ (T : FiniteCappedTower M (Set.range b.map) T₀.carrier (m + 1))
        (hT : HasOpenCapCores T₀ T) (hEq : T = (recSqueezedState S m).T),
        permit.buildNext T hT (skyscraperStageHeight (m + 1)) (skyscraperStageHeight_ge_four (m + 1))
          (1 / (2 : ℝ) ^ (m + 1)) (by positivity) = tr.next.T := by
      intro T hT hEq
      subst hEq
      let Tm := (recSqueezedState S m).T
      have hraw : rawCapStepOfSingleNhd S Tm hT = tr.raw := by
        dsimp only [rawCapStepOfSingleNhd, Tm, tr]
        exact dite_eq_left rfl
      have hhs_eq : nextSqueezingHomeo step Tm hT (skyscraperStageHeight (m + 1))
          (skyscraperStageHeight_ge_four (m + 1)) (1 / (2 : ℝ) ^ (m + 1)) (by positivity) = tr.hs := by
        unfold nextSqueezingHomeo
        rw [tr.hs_eq]
        change (exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
          (rawCapStepOfSingleNhd S Tm hT).charts (rawCapStepOfSingleNhd S Tm hT).charts_scale
          (fun j => fun y hy => ⟨(rawCapStepOfSingleNhd S Tm hT).charts_sub_int j hy, Set.notMem_empty y⟩)
          (rawCapStepOfSingleNhd S Tm hT).charts_disj (rawCapStepOfSingleNhd S Tm hT).caps
          (rawCapStepOfSingleNhd S Tm hT).caps_compact (rawCapStepOfSingleNhd S Tm hT).caps_sub_ball
          (show (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 1) by positivity)).choose = _
        have hgeneral : ∀ (R₁ R₂ : RawCapReplacementData T₀ Tm), R₁ = R₂ →
            (exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
              R₁.charts R₁.charts_scale
              (fun j => fun y hy => ⟨R₁.charts_sub_int j hy, Set.notMem_empty y⟩)
              R₁.charts_disj R₁.caps R₁.caps_compact R₁.caps_sub_ball
              (show (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 1) by positivity)).choose =
            (exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
              R₂.charts R₂.charts_scale
              (fun j => fun y hy => ⟨R₂.charts_sub_int j hy, Set.notMem_empty y⟩)
              R₂.charts_disj R₂.caps R₂.caps_compact R₂.caps_sub_ball
              (show (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 1) by positivity)).choose := by
          intro R₁ R₂ hR; subst hR; rfl
        exact hgeneral _ _ hraw
      apply finiteCappedTower_ext
      · exact tr.next_stageHeight.symm
      · rw [towerBuildingPermit_buildNext_body_eq, tr.next_body_eq, hhs_eq]
        change tr.hs '' (rawCapStepOfSingleNhd S Tm hT).body = tr.hs '' tr.raw.body
        rw [hraw]
      · rw [towerBuildingPermit_buildNext_openInt_eq, tr.next_open_eq, hhs_eq]
        change tr.hs '' (rawCapStepOfSingleNhd S Tm hT).openInt = tr.hs '' tr.raw.openInt
        rw [hraw]
      · rw [tr.next_caps_eq]
        change Finset.univ.image (fun j => nextSqueezingHomeo step Tm hT
          (skyscraperStageHeight (m + 1)) (skyscraperStageHeight_ge_four (m + 1))
          (1 / (2 : ℝ) ^ (m + 1)) (by positivity) ''
          (rawCapStepOfSingleNhd S Tm hT).caps j) = Finset.univ.image (fun j => tr.hs '' tr.raw.caps j)
        rw [hhs_eq]
        have hgeneral : ∀ (R₁ R₂ : RawCapReplacementData T₀ Tm), R₁ = R₂ →
            Finset.univ.image (fun j => tr.hs '' R₁.caps j) =
            Finset.univ.image (fun j => tr.hs '' R₂.caps j) := by
          intro R₁ R₂ hR; subst hR; rfl
        exact hgeneral _ _ hraw
    exact hstep_eq T_m hT_m ih

/-- **Master `Nat.rec` Theorem (a) — Literal `KirbyTowerExhaustionData` from `SingleNhdTowerSqueezingStep4D`**:
From ANY `S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched`, unconditionally
constructs a literal **`KirbyTowerExhaustionData b N T₀ hT₀_sub hDisjK`** inside `N` (BKKPR
Ch. 13.2 + Ch. 18 → Ch. 26/28) with exact `< 1 / 2^k` squeezed caps at every stage `k : ℕ`! -/
def kirbyTowerExhaustionData_of_singleNhdStep
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    KirbyTowerExhaustionData b N T₀ hT₀_sub hDisjK := by
  let step := smoothCapReplacementStep_of_singleNhdStep S
  let permit := towerBuildingPermit_of_squeezed_step T₀ step
  have hT_eq : ∀ k, squeezedTowerSeq permit k = (recSqueezedState S k).T :=
    squeezedTowerSeq_eq_recSqueezedState S
  have hbody_eq : ∀ k, (squeezedTowerSeq permit k).body = (recSqueezedState S k).H '' S.body (S.stageSeq k) :=
    fun k => by rw [hT_eq k, (recSqueezedState S k).hH_body]
  have hopen_eq : ∀ k, (squeezedTowerSeq permit k).openInt = (recSqueezedState S k).H '' S.openInt (S.stageSeq k) :=
    fun k => by rw [hT_eq k, (recSqueezedState S k).hH_open]
  let eStage : ∀ k : ℕ,
      ((squeezedTowerSeq permit k).body : Set M) ≃ₜ
        (kirbyTowerCompactBody spec (S.depthSeq k) : Set StandardHandleH) := fun k =>
    (Homeomorph.setCongr (hbody_eq k)).trans
      (((recSqueezedState S k).H.image (S.body (S.stageSeq k))).symm.trans
        (S.stageHomeo (S.stageSeq k)))
  have hH_agree : ∀ k (x : S.body (S.stageSeq k)),
      (recSqueezedState S (k + 1)).H x.1 = (recSqueezedState S k).H x.1 := fun k x =>
    (mkRecSqueezedTransition S k (recSqueezedState S k)).H_agree_prev x.1 x.2
  have hcompat : ∀ (k : ℕ) (x : (squeezedTowerSeq permit k).body),
      (eStage (k + 1) ⟨x.1, squeezedTowerSeq_body_mono permit (Nat.le_succ k) x.2⟩).1 =
        (eStage k x).1 := fun k x => by
    let z : S.body (S.stageSeq k) :=
      ((recSqueezedState S k).H.image (S.body (S.stageSeq k))).symm ⟨x.1, hbody_eq k ▸ x.2⟩
    have hz_eq : (recSqueezedState S k).H z.1 = x.1 :=
      congrArg Subtype.val (((recSqueezedState S k).H.image _).apply_symm_apply ⟨x.1, hbody_eq k ▸ x.2⟩)
    have hz_next : ((recSqueezedState S (k + 1)).H.image (S.body (S.stageSeq (k + 1)))).symm
        ⟨x.1, hbody_eq (k + 1) ▸ squeezedTowerSeq_body_mono permit (Nat.le_succ k) x.2⟩ =
        ⟨z.1, S.nextBody_mono (S.stageSeq k) z.2⟩ := by
      apply ((recSqueezedState S (k + 1)).H.image _).injective
      rw [((recSqueezedState S (k + 1)).H.image _).apply_symm_apply]
      apply Subtype.ext
      change x.1 = (recSqueezedState S (k + 1)).H z.1
      rw [hH_agree k z, hz_eq]
    have hsc1 : (Homeomorph.setCongr (hbody_eq (k + 1)))
        ⟨x.1, squeezedTowerSeq_body_mono permit (Nat.le_succ k) x.2⟩ =
        ⟨x.1, hbody_eq (k + 1) ▸ squeezedTowerSeq_body_mono permit (Nat.le_succ k) x.2⟩ :=
      Subtype.ext rfl
    have hsc0 : (Homeomorph.setCongr (hbody_eq k)) x = ⟨x.1, hbody_eq k ▸ x.2⟩ :=
      Subtype.ext rfl
    simp only [eStage, Homeomorph.trans_apply, hsc1, hsc0, hz_next]
    exact S.nextHomeo_compat (S.stageSeq k) z
  have hatt : ∀ p : attachingRegion,
      (eStage 0 ⟨b.map p, (squeezedTowerSeq permit 0).bdy_subset ⟨p, rfl⟩⟩).1 = p.1 := fun p => by
    have hz0 : ((recSqueezedState S 0).H.image (S.body (S.stageSeq 0))).symm
        ⟨b.map p, hbody_eq 0 ▸ (squeezedTowerSeq permit 0).bdy_subset ⟨p, rfl⟩⟩ =
        ⟨b.map p, S.bdy_subset (S.stageSeq 0) ⟨p, rfl⟩⟩ := by
      apply ((recSqueezedState S 0).H.image _).injective
      rw [((recSqueezedState S 0).H.image _).apply_symm_apply]
      apply Subtype.ext
      exact ((recSqueezedState S 0).hH_fix_bdy (b.map p) ⟨p, rfl⟩).symm
    have hsc : (Homeomorph.setCongr (hbody_eq 0))
        ⟨b.map p, (squeezedTowerSeq permit 0).bdy_subset ⟨p, rfl⟩⟩ =
        ⟨b.map p, hbody_eq 0 ▸ (squeezedTowerSeq permit 0).bdy_subset ⟨p, rfl⟩⟩ :=
      Subtype.ext rfl
    simp only [eStage, Homeomorph.trans_apply, hsc, hz0]
    exact S.initHomeo_attaching p
  have hopenInt : ∀ (k : ℕ) (x : (squeezedTowerSeq permit k).body),
      x.1 ∈ (squeezedTowerSeq permit k).openInt ↔
        (eStage k x).1 ∈ kirbyTowerBody spec (S.depthSeq k) ∩ handleInterior := fun k x => by
    let z : S.body (S.stageSeq k) :=
      ((recSqueezedState S k).H.image (S.body (S.stageSeq k))).symm ⟨x.1, hbody_eq k ▸ x.2⟩
    have hz_eq : (recSqueezedState S k).H z.1 = x.1 :=
      congrArg Subtype.val (((recSqueezedState S k).H.image _).apply_symm_apply ⟨x.1, hbody_eq k ▸ x.2⟩)
    have hsc : (Homeomorph.setCongr (hbody_eq k)) x = ⟨x.1, hbody_eq k ▸ x.2⟩ :=
      Subtype.ext rfl
    simp only [eStage, Homeomorph.trans_apply, hsc]
    have hiff : x.1 ∈ (squeezedTowerSeq permit k).openInt ↔ z.1 ∈ S.openInt (S.stageSeq k) := by
      rw [hopen_eq k]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have : y = z.1 := (recSqueezedState S k).H.injective (hyx.trans hz_eq.symm)
        exact this ▸ hy
      · intro hz; exact ⟨z.1, hz, hz_eq⟩
    exact hiff.trans (S.stageHomeo_openInt (S.stageSeq k) z)
  let capOf : ∀ (k : ℕ) (p : List ℕ), p ∈ spec.paths (S.depthSeq k) → Set M :=
    fun k p hp => (recSqueezedState S k).H '' S.cap (S.stageSeq k) p hp
  have hcap_mem : ∀ (k : ℕ) (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)),
      capOf k p hp ∈ (squeezedTowerSeq permit k).caps := fun k p hp => by
    rw [hT_eq k, (recSqueezedState S k).hH_caps]
    refine Finset.mem_image.mpr ⟨S.idxOfPath k p hp, Finset.mem_univ _, ?_⟩
    dsimp only [capOf]
    congr 2
    exact S.pathOfIdx_idxOfPath k p hp
  have hcap_inj : ∀ (k : ℕ) {p₁ p₂ : List ℕ}
      (hp₁ : p₁ ∈ spec.paths (S.depthSeq k)) (hp₂ : p₂ ∈ spec.paths (S.depthSeq k)),
      p₁ ≠ p₂ → capOf k p₁ hp₁ ≠ capOf k p₂ hp₂ := fun k p₁ p₂ hp₁ hp₂ hne hEq => by
    obtain ⟨U, _, ⟨u, hu⟩, hU_sub⟩ := S.cap_openCore (S.stageSeq k) p₁ hp₁
    have hdisj : Disjoint (capOf k p₁ hp₁) (capOf k p₂ hp₂) :=
      Set.disjoint_image_of_injective (recSqueezedState S k).H.injective
        (S.cap_disjoint (S.stageSeq k) hp₁ hp₂ hne)
    have hmem : (recSqueezedState S k).H u ∈ capOf k p₁ hp₁ := ⟨u, (hU_sub hu).1, rfl⟩
    exact Set.disjoint_left.mp hdisj hmem (hEq ▸ hmem)
  have hcap_nested : ∀ (k : ℕ) (q : List ℕ) (hq : q ∈ spec.paths (S.depthSeq (k + 1))),
      capOf (k + 1) q hq ⊆
        capOf k (q.drop (S.depthSeq (k + 1) - S.depthSeq k))
          (collarTube_subset_openCollarTube_of_lt spec (S.depthSeq_strictMono (Nat.lt_succ_self k)) hq).1 :=
    fun k q hq => (mkRecSqueezedTransition S k (recSqueezedState S k)).cap_nested q hq
  have hstep_mem : ∀ (k : ℕ) (x : (squeezedTowerSeq permit (k + 1)).body)
      (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)),
      (eStage (k + 1) x).1 ∈ collarTube (spec.emb p) (towerCarveDepth_pos (S.depthSeq k)) le_rfl →
      x.1 ∈ capOf k p hp := fun k x p hp hmem => by
    have hsc : (Homeomorph.setCongr (hbody_eq (k + 1))) x = ⟨x.1, hbody_eq (k + 1) ▸ x.2⟩ :=
      Subtype.ext rfl
    simp only [eStage, Homeomorph.trans_apply, hsc] at hmem
    let z : S.body (S.stageSeq (k + 1)) :=
      ((recSqueezedState S (k + 1)).H.image (S.body (S.stageSeq (k + 1)))).symm
        ⟨x.1, hbody_eq (k + 1) ▸ x.2⟩
    have hz_eq : (recSqueezedState S (k + 1)).H z.1 = x.1 :=
      congrArg Subtype.val
        (((recSqueezedState S (k + 1)).H.image _).apply_symm_apply ⟨x.1, hbody_eq (k + 1) ▸ x.2⟩)
    have hz_cap : z.1 ∈ S.cap (S.stageSeq k) p hp :=
      S.nextHomeo_mem_prevCap (S.stageSeq k) z p hp hmem
    rw [← hz_eq]
    exact (mkRecSqueezedTransition S k (recSqueezedState S k)).next_H_pres_prevCap p hp hz_cap
  exact
    { step := step
      spec := spec
      hsched := hsched
      stageDepth := S.depthSeq
      stageDepth_pos := S.depthSeq_pos
      stageDepth_strictMono := S.depthSeq_strictMono
      stageHomeo := eStage
      stageHomeo_compat := hcompat
      stageHomeo_attaching := hatt
      stageHomeo_openInt := hopenInt
      capOfPath := capOf
      capOfPath_mem := hcap_mem
      capOfPath_inj := hcap_inj
      stageHomeo_mem_cap := stageHomeo_mem_cap_of_oneStep spec S.depthSeq S.depthSeq_strictMono
        (fun k => (squeezedTowerSeq permit k).body)
        (fun k => squeezedTowerSeq_body_mono permit (Nat.le_succ k))
        eStage hcompat capOf hcap_nested hstep_mem }

/-- **Master Theorem (b) — BKKPR Theorem 27.1 Standardness via `isStandard_of_kirbyExhaustion`**:
Directly invokes `BKKPR13_28UnconditionalSkyscraper4D.isStandard_of_kirbyExhaustion` on
`kirbyTowerExhaustionData_of_singleNhdStep S`! -/
theorem isStandard_of_singleNhdStep
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    (squeezedSkyscraperOfStep b T₀ hDisjK (kirbyTowerExhaustionData_of_singleNhdStep S).step).IsStandard :=
  isStandard_of_kirbyExhaustion (kirbyTowerExhaustionData_of_singleNhdStep S)

/-- Exact open-interior image of `FlatFramedDiskEmbedding.ofStandardSkyscraper`. -/
lemma image_handleInterior_ofStandardSkyscraper
    {M : Type*} [TopologicalSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    (S : EmbeddedSkyscraper b) (hStd : S.IsStandard) :
    (FlatFramedDiskEmbedding.ofStandardSkyscraper S hStd).map '' handleInterior =
      S.embed '' S.interiorSet := by
  classical
  let e : S.carrier ≃ₜ StandardHandle := hStd.choose
  have he_int : e '' S.interiorSet = handleInterior := hStd.choose_spec.2
  change (S.embed ∘ e.symm) '' handleInterior = S.embed '' S.interiorSet
  rw [Set.image_comp, ← he_int]
  have hinv : e.symm '' (e '' S.interiorSet) = S.interiorSet := by
    ext x
    simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
      fun hx => ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  rw [hinv]

/-- **Extracted Flat Framed Disc Embedding inside `N` from `SingleNhdTowerSqueezingStep4D`**:
Directly invokes `isStandard_of_singleNhdStep` (`isStandard_of_kirbyExhaustion`) and
`FlatFramedDiskEmbedding.ofStandardSkyscraper`! -/
def flatFramedDiskEmbedding_of_singleNhdStep
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    FlatFramedDiskEmbedding b :=
  FlatFramedDiskEmbedding.ofStandardSkyscraper
    (squeezedSkyscraperOfStep b T₀ hDisjK (kirbyTowerExhaustionData_of_singleNhdStep S).step)
    (isStandard_of_singleNhdStep S)

lemma range_flatFramedDiskEmbedding_of_singleNhdStep_subset_carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Set.range (flatFramedDiskEmbedding_of_singleNhdStep S).map ⊆ T₀.carrier := by
  unfold flatFramedDiskEmbedding_of_singleNhdStep
  rw [FlatFramedDiskEmbedding.range_ofStandardSkyscraper]
  exact (squeezedSkyscraperOfPermit_spec b T₀ hDisjK
    (towerBuildingPermit_of_squeezed_step T₀ (kirbyTowerExhaustionData_of_singleNhdStep S).step)).2.1

lemma range_flatFramedDiskEmbedding_of_singleNhdStep_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Set.range (flatFramedDiskEmbedding_of_singleNhdStep S).map ⊆ N :=
  (range_flatFramedDiskEmbedding_of_singleNhdStep_subset_carrier S).trans hT₀_sub

/-- **Open Interior Preservation under Stage-0 Cap Squeezing (`subset_handleInterior_of_singleNhdStep`)**:
Any subset `U_base ⊆ S.openInt S.initStage` disjoint from all stage-0 cap charts
`(S.capChart S.initStage p hp).imgBall` is fixed pointwise by the stage-0 squeezing homeomorphism
`hs₀` and hence lies strictly inside `(flatFramedDiskEmbedding_of_singleNhdStep S).map '' handleInterior`! -/
theorem subset_handleInterior_of_singleNhdStep
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {U_base : Set M}
    (hU_sub : U_base ⊆ S.openInt S.initStage)
    (hU_disj : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depth S.initStage)),
      Disjoint U_base (S.capChart S.initStage p hp).imgBall) :
    U_base ⊆ (flatFramedDiskEmbedding_of_singleNhdStep S).map '' handleInterior := by
  let E := kirbyTowerExhaustionData_of_singleNhdStep S
  let permit := towerBuildingPermit_of_squeezed_step T₀ E.step
  unfold flatFramedDiskEmbedding_of_singleNhdStep
  rw [image_handleInterior_ofStandardSkyscraper]
  rw [squeezedSkyscraperOfStep_eq_permit]
  rw [(squeezedSkyscraperOfPermit_spec b T₀ hDisjK permit).2.2.1]
  refine Subset.trans ?_ (subset_iUnion (fun j => (squeezedTowerSeq permit j).openInt) 0)
  rw [show (squeezedTowerSeq permit 0).openInt =
      initSqueezingHomeo E.step (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0)
        (1 / (2 : ℝ) ^ 0) (by positivity) '' E.step.initOpenInt
          (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0) from rfl]
  intro x hxU
  have hspec := (exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    (E.step.initCharts (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (E.step.initCharts_scale (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (fun j => fun y hy => ⟨E.step.initCharts_sub_int _ _ j hy, Set.notMem_empty y⟩)
    (E.step.initCharts_disj (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (E.step.initCaps (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (E.step.initCaps_compact (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (E.step.initCaps_sub_ball (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (show (0 : ℝ) < 1 / (2 : ℝ) ^ 0 by positivity)).choose_spec
  have hfix : initSqueezingHomeo E.step (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0)
      (1 / (2 : ℝ) ^ 0) (by positivity) x = x := by
    apply hspec.1 x
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hxj⟩
    exact Set.disjoint_left.mp (hU_disj (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)) hxU
      ((E.step.initCharts _ _ j).scaledEmbed_ball_one_subset_imgBall
        (E.step.initCharts_scale _ _ j) hxj)
  exact ⟨x, hU_sub hxU, hfix⟩

/-- Quantitative `< 1 / 2^k` cap diameter decay and non-emptiness at EVERY stage `k : ℕ` for the
`KirbyTowerExhaustionData` constructed by `kirbyTowerExhaustionData_of_singleNhdStep S`! -/
theorem squeezedCaps_diam_lt_of_singleNhdStep
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    let E := kirbyTowerExhaustionData_of_singleNhdStep S
    let permit := towerBuildingPermit_of_squeezed_step T₀ E.step
    ((squeezedTowerSeq permit k).caps).Nonempty ∧
    ∀ C ∈ (squeezedTowerSeq permit k).caps, C.Nonempty ∧ Metric.diam C < 1 / (2 : ℝ) ^ k := by
  let E := kirbyTowerExhaustionData_of_singleNhdStep S
  let permit := towerBuildingPermit_of_squeezed_step T₀ E.step
  constructor
  · obtain ⟨p, hp⟩ := spec.paths_nonempty (S.depthSeq k)
    exact ⟨E.capOfPath k p hp, E.capOfPath_mem k p hp⟩
  · intro C hC
    refine ⟨?_, (squeezedSkyscraperOfPermit_spec b T₀ hDisjK permit).2.2.2.2.2 k C hC⟩
    obtain ⟨U, _, hUne, hUsub⟩ := squeezedTowerSeq_valid permit k C hC
    obtain ⟨x, hx⟩ := hUne
    exact ⟨x, (hUsub hx).1.1⟩

end RecursiveTowerExhaustion4D

/-! ## Part 4 — `hP1B` Seam Verification, `FlatFramedDiskEmbedding.glueOuterCollar`, & Master
`FlatFramedDiskFamilyOutput` Assembly -/

section Pillar1BOuterCollarAndMasterAssembly

/-- **Seam Verification Lemma 1**: From the `hP1B` hypotheses (`hN₀_disj`, `hN₀_outer`, `hN₀_other`),
every interior point `x ∈ N₀ k \ Set.range (OG.b_W k).map` lies strictly in `(OG.obstacleWExt)ᶜ`
(the exact open complement domain of `OG.one_connected_compl_eta`!). -/
theorem hP1B_sdiff_bdy_subset_compl_obstacleWExt
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
    (k : OG.κ) :
    N₀ k \ Set.range (OG.b_W k).map ⊆ (OG.obstacleWExt)ᶜ := by
  intro x ⟨hxN₀, hxnb⟩ hxObs
  rcases hxObs with hxW | hxCol
  · exact Set.disjoint_left.mp (hN₀_disj k) hxN₀ hxW
  · rcases Set.mem_iUnion.mp hxCol with ⟨l, p, hp_cl, hpx⟩
    by_cases hlk : l = k
    · subst hlk
      have hp_ge : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Decomposition.Euc 2)‖ := hp_cl
      rcases lt_or_eq_of_le hp_ge with hgt | heq
      · exact Set.disjoint_left.mp (hN₀_outer l l) hxN₀ ⟨p, hgt, hpx⟩
      · let u2 : ClosedD2 := ⟨(2 : ℝ) • (p.1.1 : Decomposition.Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), ← heq]
          norm_num⟩
        let q : attachingRegion := ⟨(u2, p.1.2), mem_sphere_zero_iff_norm.mpr (by
          change ‖(2 : ℝ) • (p.1.1 : Decomposition.Euc 2)‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), ← heq]; norm_num)⟩
        have harg : (⟨(⟨(1 / 2 : ℝ) • (q.1.1 : Decomposition.Euc 2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
              mem_sphere_zero_iff_norm.mp q.2]; norm_num⟩, q.1.2), by
            change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (q.1.1 : Decomposition.Euc 2)‖
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp q.2]
            norm_num⟩ : outerCollarAnnulus) = p := by
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext
            change (1 / 2 : ℝ) • ((2 : ℝ) • (p.1.1 : Decomposition.Euc 2)) = (p.1.1 : Decomposition.Euc 2)
            rw [smul_smul]; norm_num
          · rfl
        have hseam := (OG.outerCollar l).seam_eq q
        rw [harg, hpx] at hseam
        exact hxnb ⟨q, hseam.symm⟩
    · exact Set.disjoint_left.mp (hN₀_other k l (Ne.symm hlk)) hxN₀ ⟨p, hpx⟩

/-- **Seam Verification Lemma 2**: Any neighborhood `N_k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ` is
automatically disjoint from `OG.obstacleW` AND from `(OG.outerCollar k₂).collarMap '' outerCollarOuterHalf`
for EVERY `k₂ : OG.κ` (discharging `hOuter_disj` across all indices!). -/
theorem hP1B_disjoint_outerCollarOuterHalf_of_subset
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
    {k : OG.κ} {N_k : Set M} (hsub : N_k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ) :
    Disjoint N_k OG.obstacleW ∧
    ∀ k₂ : OG.κ, Disjoint ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf) N_k := by
  constructor
  · rw [Set.disjoint_left]
    intro x hxN hxW
    rcases hsub hxN with hxN₀ | hxCompl
    · exact Set.disjoint_left.mp (hN₀_disj k) hxN₀ hxW
    · exact hxCompl (Or.inl hxW)
  · intro k₂
    rw [Set.disjoint_left]
    intro x hxOut hxN
    rcases hsub hxN with hxN₀ | hxCompl
    · exact Set.disjoint_left.mp (hN₀_outer k k₂) hxN₀ hxOut
    · rcases hxOut with ⟨p, hp, rfl⟩
      have hp' : (1 / 2 : ℝ) < ‖(p.1.1 : Decomposition.Euc 2)‖ := hp
      exact hxCompl (Or.inr (Set.mem_iUnion.mpr ⟨k₂, p, le_of_lt hp', rfl⟩))

/-- **Seam Verification Lemma 3**: Monotonicity of the full `hP1B` control-radius ladder
`gropeHeightRaisingRadius δ_out ≤ δ_out ≤ η₀ ≤ η_fill ≤ ε₁ ≤ ε_T ≤ ε_int`. -/
lemma hP1B_gropeHeightRaisingRadius_le_epsInt (ε : ControlRadius) (t : HalfLine) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    gropeHeightRaisingRadius δ_out t ≤ ε_int t := by
  dsimp only
  exact (gropeHeightRaisingRadius_le_self _ t).trans
    ((chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        ((chainControlRadius_le_self _ (by omega) t).trans
          ((chainControlRadius_le_self _ (by omega) t).trans
            (chainControlRadius_le_self _ (by omega) t)))))

/-- Exact range inclusion for `FlatFramedDiskEmbedding.glueOuterCollar` sharpened to
`Set.range W_int.map ∪ C.collarMap '' outerCollarOuterHalf` (used to verify pairwise disjointness of
glued full Whitney discs directly from `hOuter_disj` and `OG.outerCollar_pw`!). -/
lemma glueOuterCollar_range_subset_outerHalf
    {M : Type} [MetricSpace M] {K K_int : Set M}
    {b_int : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    (W_int : FlatFramedDiskEmbedding b_int) (C : OuterWhitneyCollar4D b_int b_full)
    (hOuter_disj : Disjoint (C.collarMap '' outerCollarOuterHalf) (Set.range W_int.map))
    (hInner_sub : C.collarMap '' outerCollarInnerOpen ⊆ W_int.map '' handleInterior) :
    Set.range (W_int.glueOuterCollar C hOuter_disj hInner_sub).map ⊆
      Set.range W_int.map ∪ C.collarMap '' outerCollarOuterHalf := by
  rintro _ ⟨p, rfl⟩
  dsimp only [FlatFramedDiskEmbedding.glueOuterCollar]
  by_cases h : ‖(p.1 : Decomposition.Euc 2)‖ ≤ 1 / 2
  · rw [dite_eq_left h]; exact Or.inl ⟨_, rfl⟩
  · rw [dite_eq_right h]
    exact Or.inr ⟨⟨p, by change (1 / 4 : ℝ) ≤ ‖(p.1 : Decomposition.Euc 2)‖; linarith [not_le.mp h]⟩, not_le.mp h, rfl⟩

/-- **Master Theorem (c) — Explicit Outer Collar Gluing (`FlatFramedDiskEmbedding.glueOuterCollar`)
from `SingleNhdTowerSqueezingStep4D` & `hP1B` Hypotheses**:
Verifies BOTH `hOuter_disj` (from `hN₀_outer` / `N_k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ`) AND `hInner_sub`
(from `hInner_GW` + `subset_handleInterior_of_singleNhdStep`), and constructs the glued full flat
framed Whitney embedding `W_full k : FlatFramedDiskEmbedding (OG.b_W_K k)`! -/
def glueOuterCollar_of_singleNhdStep
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (k : OG.κ) (N_k : Set M) (hNk_sub : N_k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ)
    {n : ℕ} (T₀ : OneStoreyCappedTower M (Set.range (OG.b_W k).map) n)
    (hT₀_sub : T₀.carrier ⊆ N_k)
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D (OG.b_W k) N_k T₀ hT₀_sub
      ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer hNk_sub).1.mono_left hT₀_sub)
      spec hsched)
    (hStage1_open : (G_W k).stage1.toThickened.intSet ⊆ S.openInt S.initStage)
    (hStage1_disj_init : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depth S.initStage)),
      Disjoint (G_W k).stage1.toThickened.intSet (S.capChart S.initStage p hp).imgBall) :
    FlatFramedDiskEmbedding (OG.b_W_K k) :=
  let W_int := flatFramedDiskEmbedding_of_singleNhdStep S
  have hOuter_disj :
      Disjoint ((OG.outerCollar k).collarMap '' outerCollarOuterHalf) (Set.range W_int.map) :=
    ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer hNk_sub).2 k).mono_right
      (range_flatFramedDiskEmbedding_of_singleNhdStep_subset S)
  have hInner_sub :
      (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ W_int.map '' handleInterior :=
    (hInner_GW k).trans (subset_handleInterior_of_singleNhdStep S hStage1_open hStage1_disj_init)
  W_int.glueOuterCollar (OG.outerCollar k) hOuter_disj hInner_sub

lemma glueOuterCollar_of_singleNhdStep_range_subset
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (k : OG.κ) (N_k : Set M) (hNk_sub : N_k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ)
    {n : ℕ} (T₀ : OneStoreyCappedTower M (Set.range (OG.b_W k).map) n)
    (hT₀_sub : T₀.carrier ⊆ N_k)
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SingleNhdTowerSqueezingStep4D (OG.b_W k) N_k T₀ hT₀_sub
      ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer hNk_sub).1.mono_left hT₀_sub)
      spec hsched)
    (hStage1_open : (G_W k).stage1.toThickened.intSet ⊆ S.openInt S.initStage)
    (hStage1_disj_init : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depth S.initStage)),
      Disjoint (G_W k).stage1.toThickened.intSet (S.capChart S.initStage p hp).imgBall) :
    Set.range (glueOuterCollar_of_singleNhdStep OG N₀ hN₀_disj hN₀_outer G_W hInner_GW k
        N_k hNk_sub T₀ hT₀_sub S hStage1_open hStage1_disj_init).map ⊆
      N_k ∪ (OG.outerCollar k).collarMap '' outerCollarOuterHalf := by
  dsimp only [glueOuterCollar_of_singleNhdStep]
  exact (glueOuterCollar_range_subset_outerHalf _ _ _ _).trans
    (union_subset_union_left _ (range_flatFramedDiskEmbedding_of_singleNhdStep_subset S))

/-- **Pairwise Disjointness of Glued Full Flat Whitney Discs (`glueOuterCollar_pairwiseDisjoint`)**:
For any pairwise disjoint family of separated neighborhoods `N_sep k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ`
equipped with `SingleNhdTowerSqueezingStep4D`, the glued full embeddings
`glueOuterCollar_of_singleNhdStep` are strictly pairwise disjoint across ALL `k₁ ≠ k₂`! -/
theorem glueOuterCollar_of_singleNhdStep_pairwiseDisjoint
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (N_sep : OG.κ → Set M)
    (hNsep_pw : Pairwise (fun k₁ k₂ => Disjoint (N_sep k₁) (N_sep k₂)))
    (hNsep_sub : ∀ k, N_sep k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ)
    (n_k : OG.κ → ℕ)
    (T₀ : ∀ k : OG.κ, OneStoreyCappedTower M (Set.range (OG.b_W k).map) (n_k k))
    (hT₀_sub : ∀ k, (T₀ k).carrier ⊆ N_sep k)
    (spec : OG.κ → RamifiedBWSpec)
    (hsched : ∀ k, (spec k).sched = bwSchedule skyscraperStageHeight)
    (S : ∀ k : OG.κ, SingleNhdTowerSqueezingStep4D (OG.b_W k) (N_sep k) (T₀ k) (hT₀_sub k)
      ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer (hNsep_sub k)).1.mono_left (hT₀_sub k))
      (spec k) (hsched k))
    (hStage1_open : ∀ k, (G_W k).stage1.toThickened.intSet ⊆ (S k).openInt (S k).initStage)
    (hStage1_disj_init : ∀ k (p : List ℕ) (hp : p ∈ (spec k).paths ((S k).depth (S k).initStage)),
      Disjoint (G_W k).stage1.toThickened.intSet ((S k).capChart (S k).initStage p hp).imgBall) :
    Pairwise (fun k₁ k₂ =>
      Disjoint
        (Set.range (glueOuterCollar_of_singleNhdStep OG N₀ hN₀_disj hN₀_outer G_W hInner_GW k₁
          (N_sep k₁) (hNsep_sub k₁) (T₀ k₁) (hT₀_sub k₁) (S k₁)
          (hStage1_open k₁) (hStage1_disj_init k₁)).map)
        (Set.range (glueOuterCollar_of_singleNhdStep OG N₀ hN₀_disj hN₀_outer G_W hInner_GW k₂
          (N_sep k₂) (hNsep_sub k₂) (T₀ k₂) (hT₀_sub k₂) (S k₂)
          (hStage1_open k₂) (hStage1_disj_init k₂)).map)) := by
  intro k₁ k₂ hne
  have hsub₁ := glueOuterCollar_of_singleNhdStep_range_subset OG N₀ hN₀_disj hN₀_outer G_W hInner_GW
    k₁ (N_sep k₁) (hNsep_sub k₁) (T₀ k₁) (hT₀_sub k₁) (S k₁)
    (hStage1_open k₁) (hStage1_disj_init k₁)
  have hsub₂ := glueOuterCollar_of_singleNhdStep_range_subset OG N₀ hN₀_disj hN₀_outer G_W hInner_GW
    k₂ (N_sep k₂) (hNsep_sub k₂) (T₀ k₂) (hT₀_sub k₂) (S k₂)
    (hStage1_open k₂) (hStage1_disj_init k₂)
  refine (Disjoint.union_left
    (Disjoint.union_right (hNsep_pw hne)
      ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer (hNsep_sub k₁)).2 k₂).symm)
    (Disjoint.union_right
      ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer (hNsep_sub k₂)).2 k₁)
      ((OG.outerCollar_pw hne).mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)))).mono
    hsub₁ hsub₂

/-- **Separated Single-Neighborhood Tower-Squeezing Package for Pillar 1B (`Pillar1BSeparatedSqueezingPackage4D`)**:
Captures the exact output of Ch. 17 height raising + Prop. 17.8(2) 1-storey tower construction +
Ch. 18 Lemma 18.7 stage-0 component separation on `(OG, N₀, G_W, S_W)`:
- Pairwise disjoint separated neighborhoods `N_sep k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ` of control diameter
  `< ε_int`,
- Per-component 1-storey capped towers `T₀ k` inside `N_sep k`,
- Per-component `SingleNhdTowerSqueezingStep4D` preserving `(G_W k).stage1.toThickened.intSet`
  disjoint from stage-0 cap charts! -/
structure Pillar1BSeparatedSqueezingPackage4D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (ε_int : ControlRadius)
    (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)) where
  N_sep : OG.κ → Set M
  N_sep_pw : Pairwise (fun k₁ k₂ => Disjoint (N_sep k₁) (N_sep k₂))
  N_sep_sub : ∀ k, N_sep k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ
  N_sep_small : ∀ k, HasControlDiameter r ε_int (N_sep k)
  towerHeight : OG.κ → ℕ
  T₀ : ∀ k : OG.κ, OneStoreyCappedTower M (Set.range (OG.b_W k).map) (towerHeight k)
  T₀_sub : ∀ k, (T₀ k).carrier ⊆ N_sep k
  spec : OG.κ → RamifiedBWSpec
  hsched : ∀ k, (spec k).sched = bwSchedule skyscraperStageHeight
  step : ∀ k : OG.κ, SingleNhdTowerSqueezingStep4D (OG.b_W k) (N_sep k) (T₀ k) (T₀_sub k)
    ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer (N_sep_sub k)).1.mono_left (T₀_sub k))
    (spec k) (hsched k)
  stage1_open_subset : ∀ k, (G_W k).stage1.toThickened.intSet ⊆ (step k).openInt (step k).initStage
  stage1_disj_initCharts : ∀ k (p : List ℕ) (hp : p ∈ (spec k).paths ((step k).depth (step k).initStage)),
    Disjoint (G_W k).stage1.toThickened.intSet ((step k).capChart (step k).initStage p hp).imgBall

/-- **Master Theorem (d) — Exact `hP1B` Conclusion (`Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)`)
from `Pillar1BSeparatedSqueezingPackage4D`**:
Matches lines 1394–1429 of `TwoScaleProp16Interface4D.lean` verbatim! Executes:
1. `Nat.rec` → literal `KirbyTowerExhaustionData` (`kirbyTowerExhaustionData_of_singleNhdStep`),
2. BKKPR Thm. 27.1 standardness via `isStandard_of_kirbyExhaustion` (`isStandard_of_singleNhdStep`),
3. Verification of `hWint_pw`, `hWint_small`, `hWint_outer`, and `hWint_inner` from `hP1B`'s 12 hypotheses,
4. `flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs` →
   `Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)`! -/
theorem flatFramedDiskFamilyOutput_of_hP1B_and_singleNhdSqueezingSteps
    (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M)
      (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (_S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt)
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hSW_sub : ∀ k, Set.range (_S_W k).framing ⊆ interior (N₀ k))
      (_hSW_transv : ∀ k, IsTransverseFramedSphereToStage1 (G_W k) (_S_W k))
      (_hSW_offdiag : ∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (Set.range (_S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
      (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
      (_hBody_pw : Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet),
      Nonempty (Pillar1BSeparatedSqueezingPackage4D OG ε_int N₀ hN₀_disj hN₀_outer G_W) →
      Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε) := by
  intro ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG N₀ hN₀_disj _hN₀_small G_W
    _S_W _hGW_sub _hGW_int _hSW_sub _hSW_transv _hSW_offdiag hN₀_outer _hN₀_other _hBody_pw
    _hCapBody_cross hInner_GW ⟨pkg⟩
  let W_int : ∀ k : OG.κ, FlatFramedDiskEmbedding (OG.b_W k) :=
    fun k => flatFramedDiskEmbedding_of_singleNhdStep (pkg.step k)
  have hWint_sub : ∀ k, Set.range (W_int k).map ⊆ pkg.N_sep k :=
    fun k => range_flatFramedDiskEmbedding_of_singleNhdStep_subset (pkg.step k)
  have hWint_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (Set.range (W_int k₁).map) (Set.range (W_int k₂).map)) :=
    fun k₁ k₂ hne => (pkg.N_sep_pw hne).mono (hWint_sub k₁) (hWint_sub k₂)
  have hWint_small : ∀ k, HasControlDiameter r ε_int (Set.range (W_int k).map) :=
    fun k x hx y hy => pkg.N_sep_small k x (hWint_sub k hx) y (hWint_sub k hy)
  have hWint_outer : ∀ k₁ k₂,
      Disjoint ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf) (Set.range (W_int k₁).map) :=
    fun k₁ k₂ =>
      ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer
        (pkg.N_sep_sub k₁)).2 k₂).mono_right (hWint_sub k₁)
  have hWint_inner : ∀ k,
      (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ (W_int k).map '' handleInterior :=
    fun k => (hInner_GW k).trans
      (subset_handleInterior_of_singleNhdStep (pkg.step k)
        (pkg.stage1_open_subset k) (pkg.stage1_disj_initCharts k))
  exact flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs ε P OG W_int
    hWint_pw hWint_small hWint_outer hWint_inner

/-- **Compile-Time Seam Alignment Theorem (`twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_singleNhdSqueezingSteps`)**:
Plugs `flatFramedDiskFamilyOutput_of_hP1B_and_singleNhdSqueezingSteps` directly into
`TwoScaleProp16Interface4D.twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18`, certifying
at compile time that the Ch. 18 → Ch. 28 exhaustion bridge matches `hP1B` (lines 1394–1429) with
zero type mismatch! -/
theorem twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_singleNhdSqueezingSteps
    (hP1A :
      ∀ (η_fill : ControlRadius),
        let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∃ (δ_geom : ControlRadius),
          ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
            [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
            (r : M → HalfLine) (K : Set M) (ι : Type)
            (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι),
            ∃ (OG : TwoScaleProp16_1Output P δ_out η_fill)
              (N₀ : OG.κ → Set M)
              (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
              (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt),
              (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
              (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
              (∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k)) ∧
              (∀ k, IsTransverseFramedSphereToStage1 (G_W k) (S_W k)) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ →
                Disjoint (Set.range (S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) ∧
              Pairwise (fun k₁ k₂ =>
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ →
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
                (G_W k).stage1.toThickened.intSet))
    (hCh17_18 :
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt)
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hSW_sub : ∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k))
          (_hSW_transv : ∀ k, IsTransverseFramedSphereToStage1 (G_W k) (S_W k))
          (_hSW_offdiag : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (Set.range (S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet),
          Nonempty (Pillar1BSeparatedSqueezingPackage4D OG ε_int N₀ hN₀_disj hN₀_outer G_W)) :
    TwoScaleGenuineSmoothCInfDETStatement := by
  refine twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18 hP1A ?_
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG N₀ hN₀_disj hN₀_small
    G_W S_W hGW_sub hGW_int hSW_sub hSW_transv hSW_offdiag hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW
  exact flatFramedDiskFamilyOutput_of_hP1B_and_singleNhdSqueezingSteps ε P OG N₀ hN₀_disj hN₀_small
    G_W S_W hGW_sub hGW_int hSW_sub hSW_transv hSW_offdiag hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW
    (hCh17_18 ε P OG N₀ hN₀_disj hN₀_small G_W S_W hGW_sub hGW_int hSW_sub hSW_transv
      hSW_offdiag hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW)

end Pillar1BOuterCollarAndMasterAssembly

end Poincare4DModern.Core
