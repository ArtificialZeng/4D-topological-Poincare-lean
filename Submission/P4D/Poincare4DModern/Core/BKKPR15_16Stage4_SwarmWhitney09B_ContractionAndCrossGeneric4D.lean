import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B1_CrossGeneric4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B2_ContractionAndHomotopy4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 09B — Contraction Unique Hit, `W ∩ G'` Sliding, Simultaneous `CrossGeneric_v4`, and Parallel-Sheet Homotopy Pairings

Master umbrella & integration module for Frontier #2 v4 (`P1AWhitneyCompletionHyp_v4_canon`),
combining both compiled engines and exposing direct plug-ins for `SwarmW09Stage3Package` and
`SwarmW09TubedCapsPackage` (from `BKKPR15_16Stage4_SwarmWhitney09A_CapPairingAndClearance4D`):

- **Engine 1 (`BKKPR15_16Stage4_SwarmWhitney09B1_CrossGeneric4D`)**:
  - `collarShearDisc` / `SmoothCap4D.collarShear`: collar-preserving `C^∞` normal-bundle shears
    fixing `{R ≤ ‖p.1‖}` pointwise verbatim.
  - `swarmW09B_exists_crossGeneric_v4_discFamily` / `swarmW09B_exists_crossGeneric_v4_whitneyFamily`:
    locally finite simultaneous `CrossGeneric_v4` (mutual transversality, self-transversality,
    finite double points, zero triple points, `BadCentral`, outer-band agreement, control bounds,
    cleanliness, and finite obstacle avoidance).
  - `swarmW09B_exists_tripleFree_transverse_capFamily_central`: companion central-supported
    (`‖u‖ < 1/2`) cap general position preserving Method (a) `capB_matches_model_collar` verbatim.

- **Engine 2 (`BKKPR15_16Stage4_SwarmWhitney09B2_ContractionAndHomotopy4D`)**:
  - **Part 2A (`W ∩ G'` dual-disc sliding & literal `contraction_unique_hit`)**:
    `exists_slideBump4D_diffeo`, `exists_euc4_sliceSlide_moving_finite_points`,
    `swarmW09B_lift_euc4_diffeo_to_manifold`, `swarmW09B_compose_lf_diffeos`,
    `swarmW09B_slide_whitney_into_dual_disc`, `swarmW09B_slid_compact_disjoint_punctured_pushoff`,
    `swarmW09B_slide_whitney_into_all_dual_discs`, `swarmW09B_postcompose_disc`, and
    `swarmW09B_contraction_unique_hit_of_slid_meridian`.
  - **Part 2B (parallel-sheet / contraction-neck segment homotopies)**:
    `SwarmW09BSegHomotopy`, `SwarmW09BParallelHomotopyData`,
    `swarmW09B_parallelSheet_segHomotopy_disc`,
    `swarmW09B_parallelSheet_segHomotopy_puncturedSphere`,
    `swarmW09B_contractionNeck_segHomotopy`, `swarmW09B_chart_segHomotopy`,
    `swarmW09B_distinctPairFill_of_disjoint_split_data`, and
    `swarmW09B_selfPairFill_of_disjoint_split_data`.

- **End-to-End Integration Theorems in this Module**:
  1. `Stage3CleanDualOutput.withWhitney` & `swarmW09B_upgrade_stage3_whitney_crossGeneric_v4`:
     upgrades any `Stage3CleanDualOutput` to a new `Stage3CleanDualOutput` with definitionally
     identical `F'`, `G'`, `κ`, `b_W`, `outerCollar`, exact outer-band framing preservation,
     `BadCentral`, and full `CrossGeneric_v4`.
  2. `swarmW09B_slide_stage3_whitney_into_dual_discs_preserving_crossGeneric`: slides all `W_l ∩ G'_i`
     into the removed dual discs `D_rem i` by ONE global `SmoothDiffeo4D M` `Φ` fixing `Obs`
     pointwise, preserving every `G'_i` core and small parallel pushoff setwise, preserving full
     `CrossGeneric_v4`, and achieving **uniform** disjointness across ALL `l : S.κ` simultaneously
     from `((S.G' i).parallelPushoff v) '' {u | δ_rem i ≤ dist u (u₀ i)}`!
  3. `swarmW09B_upgrade_tubedCaps_central_generalPosition`: upgrades any locally finite cap pair
     `(capA, capB)` on `S3 : SwarmW09Stage3Package η_fill P` strictly inside `{‖u‖ < 1/2}` to full
     `cap_transverse` + finite double points + zero triple points while preserving Method (a)
     `capB_matches_model_collar`, all Whitney/collar/core clearances, control diameter, local
     finiteness, and `cap_inter_central` verbatim.
  4. `swarmW09B_contraction_unique_hit_of_stage3Package`: directly discharges the literal
     `SwarmW09TubedCapsPackage.contraction_unique_hit` field from `S3 : SwarmW09Stage3Package` and
     any `SwarmLiftedContraction` built from a Whitney-disjoint `meridianB_tubed`.
  5. `swarmW09B_distinct_split_pairing_of_data` & `swarmW09B_self_split_pairing_of_data`: directly
     discharge the literal `SwarmW09TubedCapsPackage.distinct_split_pairing` and
     `self_split_pairing` Part B segment-homotopy obligations from `SwarmW09BParallelHomotopyData`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Stage 3 Whitney `CrossGeneric_v4` Upgrade & Simultaneous `W ∩ G'` Dual-Disc Sliding -/

section Stage3WhitneyIntegration

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Replace ONLY the Whitney disc family `S.whitney` in `S : Stage3CleanDualOutput P δ_3` while
keeping `F'`, `G'`, `κ`, `whitneyPair`, `b_W`, `b_W_K`, `outerCollar`, `movingDisc`, and
`movingPatch` **definitionally identical**. -/
def Stage3CleanDualOutput.withWhitney
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3)
    (W' : ∀ k : S.κ, CInfFramedDisc (S.b_W k))
    (hsmall : ∀ k, HasControlDiameter r δ_3 (Set.range (W' k).framing))
    (hlf : LocallyFinite (fun k => Set.range (W' k).framing))
    (hbij : ∀ k (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((W' k).extMap (handleToEuc4 p)) ∘ (W' k).extMap) (handleToEuc4 p)))
    (hdp_open : ∀ k (x y : ClosedD2), x ≠ y → (W' k).core x = (W' k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2)
    (hfin : ∀ k,
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (W' k).core p.1 = (W' k).core p.2}.Finite) :
    Stage3CleanDualOutput P δ_3 where
  F' := S.F'
  G' := S.G'
  F'_bij := S.F'_bij
  F'_dp_open := S.F'_dp_open
  F'_small := S.F'_small
  G'_small := S.G'_small
  FG'_lf := S.FG'_lf
  F'_int_disj_bdy := S.F'_int_disj_bdy
  F'_disj_bdy_ne := S.F'_disj_bdy_ne
  G'_bij := S.G'_bij
  G'_disj_bdy := S.G'_disj_bdy
  geom_dual_diag := S.geom_dual_diag
  geom_dual_diag_unique := S.geom_dual_diag_unique
  geom_dual_off_diag := S.geom_dual_off_diag
  geom_dual_transverse := S.geom_dual_transverse
  FF_ne_balanced := S.FF_ne_balanced
  FF_self_balanced := S.FF_self_balanced
  no_triple := S.no_triple
  κ := S.κ
  whitneyPair := S.whitneyPair
  whitneyPair_covers := S.whitneyPair_covers
  b_W := S.b_W
  b_W_pw := S.b_W_pw
  whitney := W'
  whitney_small := hsmall
  whitney_lf := hlf
  whitney_bij_fderiv := hbij
  whitney_dp_open := hdp_open
  whitney_finite_dp := hfin
  b_W_K := S.b_W_K
  outerCollar := S.outerCollar
  whitneyPair_in_collar := S.whitneyPair_in_collar
  outerCollar_small := S.outerCollar_small
  outerCollar_lf := S.outerCollar_lf
  outerCollar_pw := S.outerCollar_pw
  outerCollar_avoid_bdy := S.outerCollar_avoid_bdy
  movingDisc := S.movingDisc
  movingPatch := S.movingPatch
  movingPatch_open := S.movingPatch_open
  moving_inj := S.moving_inj

/-- Bundled `CrossGeneric_v4` upgrade of a `Stage3CleanDualOutput P δ_3`, preserving outer-band
framing agreement, `central_core_clear`, `foreign_core_clear`, `band_regular_injective`,
`band_own_clear`, `band_foreign_clear`, `BadCentral`, and `Z_pts` avoidance. -/
structure SwarmW09BStage3CrossGenericUpgrade
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3)
    (bandStart : S.κ → ℝ) (Z_pts : S.κ → Set M) (ε : S.κ → ℝ) where
  W' : ∀ k : S.κ, CInfFramedDisc (S.b_W k)
  range_sub : ∀ k, Set.range (W' k).framing ⊆ Set.range (S.whitney k).framing
  collar_eq : ∀ k (p : StandardHandle), bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    (W' k).framing p = (S.whitney k).framing p
  core_dist : ∀ k (x : ClosedD2), dist ((W' k).core x) ((S.whitney k).core x) < ε k
  whitney_small : ∀ k, HasControlDiameter r δ_3 (Set.range (W' k).framing)
  whitney_lf : LocallyFinite (fun k => Set.range (W' k).framing)
  whitney_bij_fderiv : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W' k).extMap (handleToEuc4 p)) ∘ (W' k).extMap) (handleToEuc4 p))
  central_core_clear : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W' k).core x ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf
  foreign_core_clear : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' k).core) (Set.range (S.outerCollar l).collarMap)
  band_regular_injective : ∀ k (p q : StandardHandle),
    ((p.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(p.1 : Euc 2)‖) →
    ((q.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(q.1 : Euc 2)‖) →
    ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) →
    (W' k).framing p = (W' k).framing q → p = q
  band_own_clear : ∀ k (p : StandardHandle),
    bandStart k ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
    (W' k).framing p ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf
  band_foreign_clear : ∀ k l, k ≠ l → ∀ p : StandardHandle,
    bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    (W' k).framing p ∉ Set.range (S.outerCollar l).collarMap
  bad_central : ∀ k l (x y : ClosedD2), (k, x) ≠ (l, y) → (W' k).core x = (W' l).core y →
    ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2
  disj_Z : ∀ k, Disjoint (Set.range (W' k).core) (Z_pts k)
  whitney_transverse : ∀ (k l : S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (discCoreMap4D (W' k)) (discCoreMap4D (W' l)) x.1 y.1
  whitney_finite_dp_all : ∀ k l,
    {p : ClosedD2 × ClosedD2 | (k, p.1) ≠ (l, p.2) ∧ (W' k).core p.1 = (W' l).core p.2}.Finite
  whitney_no_triple : ∀ (k l m : S.κ) (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (W' k).core x = (W' l).core y → (W' k).core x ≠ (W' m).core z

/-- Extract the upgraded `Stage3CleanDualOutput P δ_3` with definitionally identical `F'`, `G'`,
`κ`, `b_W`, and `outerCollar`. -/
def SwarmW09BStage3CrossGenericUpgrade.toStage3CleanDualOutput
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {S : Stage3CleanDualOutput P δ_3}
    {bandStart : S.κ → ℝ} {Z_pts : S.κ → Set M} {ε : S.κ → ℝ}
    (U : SwarmW09BStage3CrossGenericUpgrade S bandStart Z_pts ε) :
    Stage3CleanDualOutput P δ_3 :=
  S.withWhitney U.W' U.whitney_small U.whitney_lf U.whitney_bij_fderiv
    (fun k x y hne hEq => by
      have hc := U.bad_central k k x y (fun h => hne (congrArg Prod.snd h)) hEq
      exact ⟨by rw [OpenD2, mem_ball_zero_iff]; linarith [hc.1],
             by rw [OpenD2, mem_ball_zero_iff]; linarith [hc.2]⟩)
    (fun k => (U.whitney_finite_dp_all k k).subset fun p hp =>
      ⟨fun h => hp.1 (congrArg Prod.snd h), hp.2⟩)

/-- **Integration Theorem 1A — Existence of a `CrossGeneric_v4` Stage 3 Upgrade**:
Direct wrapper around `swarmW09B_exists_crossGeneric_v4_whitneyFamily` delivering a nonempty
`SwarmW09BStage3CrossGenericUpgrade` (and hence an upgraded `Stage3CleanDualOutput P δ_3` ready
for `SwarmW09Stage3Package`)! -/
theorem swarmW09B_upgrade_stage3_whitney_crossGeneric_v4
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3)
    (bandStart : S.κ → ℝ)
    (hband_pos : ∀ k, 0 < bandStart k)
    (hband_lt_half : ∀ k, bandStart k < 1 / 2)
    (hcentral_core_clear : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
      (S.whitney k).core x ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf)
    (hforeign_core_clear : ∀ k l, k ≠ l →
      Disjoint (Set.range (S.whitney k).core) (Set.range (S.outerCollar l).collarMap))
    (hband_regular_inj : ∀ k (p q : StandardHandle),
      ((p.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(p.1 : Euc 2)‖) →
      ((q.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(q.1 : Euc 2)‖) →
      ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) →
      (S.whitney k).framing p = (S.whitney k).framing q → p = q)
    (hband_own_clear : ∀ k (p : StandardHandle),
      bandStart k ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
      (S.whitney k).framing p ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf)
    (hband_foreign_clear : ∀ k l, k ≠ l → ∀ p : StandardHandle,
      bandStart k ≤ ‖(p.1 : Euc 2)‖ →
      (S.whitney k).framing p ∉ Set.range (S.outerCollar l).collarMap)
    (hW_bdy_ne : ∀ k l, k ≠ l →
      Disjoint (Set.range (S.whitney k).framing) (Set.range (S.b_W l).map))
    (hW_outer_clear : ∀ k l, k ≠ l →
      Disjoint ((S.whitney k).core '' {x : ClosedD2 | bandStart k ≤ ‖(x : Euc 2)‖})
        (Set.range (S.whitney l).framing))
    (hW_self_band : ∀ k (x y : ClosedD2), x ≠ y → (S.whitney k).core x = (S.whitney k).core y →
      ‖x.1‖ < bandStart k ∧ ‖y.1‖ < bandStart k)
    (Z_pts : S.κ → Set M) (hZ_fin : ∀ k, (Z_pts k).Finite)
    (hZ_central : ∀ k (x : ClosedD2), (S.whitney k).core x ∈ Z_pts k → ‖x.1‖ < bandStart k)
    (ε : S.κ → ℝ) (hε_pos : ∀ k, 0 < ε k) :
    Nonempty (SwarmW09BStage3CrossGenericUpgrade S bandStart Z_pts ε) := by
  obtain ⟨W', hsub, hcol, hdist, hsmall, hlf, hbij, hcent_clr, hfor_clr, hreg,
    hown_clr, hfor_band, hbad, hZ, htr, hfin, hno3⟩ :=
    swarmW09B_exists_crossGeneric_v4_whitneyFamily S bandStart hband_pos hband_lt_half
      hcentral_core_clear hforeign_core_clear hband_regular_inj hband_own_clear hband_foreign_clear
      hW_bdy_ne hW_outer_clear hW_self_band Z_pts hZ_fin hZ_central ε hε_pos
  exact ⟨{
    W' := W'
    range_sub := hsub
    collar_eq := hcol
    core_dist := hdist
    whitney_small := hsmall
    whitney_lf := hlf
    whitney_bij_fderiv := hbij
    central_core_clear := hcent_clr
    foreign_core_clear := hfor_clr
    band_regular_injective := hreg
    band_own_clear := hown_clr
    band_foreign_clear := hfor_band
    bad_central := hbad
    disj_Z := hZ
    whitney_transverse := htr
    whitney_finite_dp_all := hfin
    whitney_no_triple := hno3 }⟩

/-- **Integration Theorem 1B — Simultaneous `W ∩ G'` Dual-Disc Sliding Preserving Full `CrossGeneric_v4`**:
Given ANY `S : Stage3CleanDualOutput P δ_3` whose Whitney discs satisfy `CrossGeneric_v4` and
`BadCentral`, a closed obstacle `Obs` containing `stage3WhitneyObstacle P S.F'` and every Whitney
boundary `S.b_W k` (as well as any outer collars / protected bands to be fixed pointwise), and for
each dual sphere `S.G' i` a dual point `u₀ i` with removed disc `D_rem i = {u | dist u (u₀ i) < δ_rem i}`
and finite `W ∩ G'_i` hit set `Hit_S2 i` disjoint from `Bad_S2 i`:

Constructs ONE global `SmoothDiffeo4D M` `Φ` and the slid Whitney disc family
`W_slid k := swarmW09B_postcompose_disc (S.whitney k) Φ ...` such that:
1. `Φ` fixes `Obs` pointwise (hence every `S.F'`, `S.b_W`, and every protected outer collar/band is
   100% untouched!) and is supported in pairwise-disjoint compact sets `Supp i ⊆ Set.range (S.G' i).framing`,
2. `Φ` preserves EVERY `S.G' i` core AND every small parallel pushoff `(S.G' i).parallelPushoff v`
   (`‖v‖ ≤ ρ_push i`) **setwise** (zero change to algebraic intersection numbers!),
3. `W_slid` preserves **full `CrossGeneric_v4`**: `bij_fderiv`, `LocallyFinite`,
   `whitney_transverse`, `whitney_no_triple`, finite double points, AND `BadCentral`,
4. For EVERY `i : ι`, there exists a **SINGLE UNIFORM** `ρ_clean i ∈ (0, ρ_push i]` such that for
   ALL `‖v‖ ≤ ρ_clean i` AND ALL `l : S.κ` simultaneously,
   `Disjoint (Set.range (W_slid l).core) (((S.G' i).parallelPushoff v) '' {u | δ_rem i ≤ dist u (u₀ i)})`! -/
theorem swarmW09B_slide_stage3_whitney_into_dual_discs_preserving_crossGeneric
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3)
    -- Existing `CrossGeneric_v4` + `BadCentral` on `S.whitney`:
    (hW_tr : ∀ (k l : S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
      IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k)) (discCoreMap4D (S.whitney l)) x.1 y.1)
    (hW_fin : ∀ k l,
      {p : ClosedD2 × ClosedD2 | (k, p.1) ≠ (l, p.2) ∧ (S.whitney k).core p.1 = (S.whitney l).core p.2}.Finite)
    (hW_no3 : ∀ (k l m : S.κ) (x y z : ClosedD2),
      (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
      (S.whitney k).core x = (S.whitney l).core y → (S.whitney k).core x ≠ (S.whitney m).core z)
    (hW_central : ∀ k l (x y : ClosedD2), (k, x) ≠ (l, y) →
      (S.whitney k).core x = (S.whitney l).core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2)
    -- Closed fixed obstacle containing `stage3WhitneyObstacle P S.F'` and all `S.b_W k`:
    {Obs : Set M} (hObs_cl : IsClosed Obs)
    (hObs_W : stage3WhitneyObstacle P S.F' ⊆ Obs)
    (hObs_bW : ∀ k, Set.range (S.b_W k).map ⊆ Obs)
    -- Removed dual discs `D_rem i` around `u₀ i` and finite bad/hit decompositions on `S.G' i`:
    (u₀ : ι → SphereS2) (δ_rem : ι → ℝ) (hδ_pos : ∀ i, 0 < δ_rem i)
    (Bad_S2 Hit_S2 : ι → Set SphereS2)
    (hBad_fin : ∀ i, (Bad_S2 i).Finite) (hHit_fin : ∀ i, (Hit_S2 i).Finite)
    (hu₀_Bad : ∀ i, u₀ i ∈ Bad_S2 i)
    (hBad_self : ∀ i (x y : SphereS2), x ≠ y → (S.G' i).core x = (S.G' i).core y →
      x ∈ Bad_S2 i ∧ y ∈ Bad_S2 i)
    (hBad_other : ∀ i j, i ≠ j → ∀ x y : SphereS2, (S.G' i).core x = (S.G' j).core y →
      x ∈ Bad_S2 i)
    (hBad_obs : ∀ i (x : SphereS2), (S.G' i).core x ∈ Obs → x ∈ Bad_S2 i)
    (hHit_disj : ∀ i, Disjoint (Hit_S2 i) (Bad_S2 i))
    (hG_inj_rem : ∀ i (u : SphereS2), dist u (u₀ i) < δ_rem i →
      ∀ u' : SphereS2, (S.G' i).core u = (S.G' i).core u' → u' = u)
    (hW_hits_G : ∀ i (u : SphereS2), (S.G' i).core u ∈ (⋃ l : S.κ, Set.range (S.whitney l).core) →
      u ∈ Hit_S2 i) :
    ∃ (Supp : ι → Set M) (ρ_push ρ_clean : ι → ℝ) (Φ : SmoothDiffeo4D M)
      (W_slid : ∀ k : S.κ, CInfFramedDisc (S.b_W k)),
      (∀ i, IsCompact (Supp i) ∧ Supp i ⊆ Set.range (S.G' i).framing ∧ Disjoint (Supp i) Obs) ∧
      Pairwise (fun i j => Disjoint (Supp i) (Supp j)) ∧
      LocallyFinite Supp ∧
      (∀ x ∈ Obs, Φ x = x ∧ Φ.toHomeomorph.symm x = x) ∧
      (∀ i, 0 < ρ_clean i ∧ ρ_clean i ≤ ρ_push i ∧ ρ_push i ≤ 1 / 2) ∧
      (∀ i (v : ClosedD2), ‖(v : Euc 2)‖ ≤ ρ_push i →
        Φ '' Set.range ((S.G' i).parallelPushoff v) = Set.range ((S.G' i).parallelPushoff v)) ∧
      (∀ k p, (W_slid k).framing p = Φ ((S.whitney k).framing p)) ∧
      (∀ k p, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((W_slid k).extMap (handleToEuc4 p)) ∘ (W_slid k).extMap) (handleToEuc4 p))) ∧
      LocallyFinite (fun k => Set.range (W_slid k).framing) ∧
      (∀ k l (x y : ClosedD2), (k, x) ≠ (l, y) → (W_slid k).core x = (W_slid l).core y →
        ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2) ∧
      (∀ (k l : S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
        IsManifoldTransverseAt 4 (discCoreMap4D (W_slid k)) (discCoreMap4D (W_slid l)) x.1 y.1) ∧
      (∀ k l,
        {p : ClosedD2 × ClosedD2 | (k, p.1) ≠ (l, p.2) ∧ (W_slid k).core p.1 = (W_slid l).core p.2}.Finite) ∧
      (∀ (k l m : S.κ) (x y z : ClosedD2),
        (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
        (W_slid k).core x = (W_slid l).core y → (W_slid k).core x ≠ (W_slid m).core z) ∧
      (∀ i (v : ClosedD2), ‖(v : Euc 2)‖ ≤ ρ_clean i → ∀ l : S.κ,
        Disjoint (Set.range (W_slid l).core)
          (((S.G' i).parallelPushoff v) '' {u : SphereS2 | δ_rem i ≤ dist u (u₀ i)})) := by
  classical
  have hG_lf : LocallyFinite (fun i => Set.range (S.G' i).framing) :=
    S.FG'_lf.subset fun _ => Set.subset_union_right
  obtain ⟨Supp, ρ_push, Φ, hSupp_spec, hSupp_pw, hSupp_lf, hρ_spec, hΦ_Obs, hΦ_pres, hΦ_hit⟩ :=
    swarmW09B_slide_whitney_into_all_dual_discs S.G' hG_lf S.G'_bij u₀ δ_rem hδ_pos hObs_cl
      Bad_S2 Hit_S2 hBad_fin hHit_fin hu₀_Bad hBad_self hBad_obs hBad_other hHit_disj
  have hΦ_bW : ∀ k (q : attachingRegion), Φ ((S.b_W k).map q) = (S.b_W k).map q := fun k q =>
    (hΦ_Obs _ (hObs_bW k ⟨q, rfl⟩)).1
  have hΦ_obsW : ∀ x ∈ stage3WhitneyObstacle P S.F', Φ x = x := fun x hx =>
    (hΦ_Obs x (hObs_W hx)).1
  let W_slid : ∀ k : S.κ, CInfFramedDisc (S.b_W k) := fun k =>
    swarmW09B_postcompose_disc (S.whitney k) Φ (hΦ_bW k) hΦ_obsW
  -- Local finiteness of `W_slid` (homeomorphism image of a locally finite family):
  have hW_slid_lf : LocallyFinite (fun k => Set.range (W_slid k).framing) := by
    intro x
    obtain ⟨U, hU_nhds, hU_fin⟩ := S.whitney_lf (Φ.toHomeomorph.symm x)
    refine ⟨Φ.toHomeomorph.symm ⁻¹' U, Φ.toHomeomorph.symm.continuous.continuousAt.preimage_mem_nhds hU_nhds,
      hU_fin.subset ?_⟩
    rintro k ⟨y, ⟨p, rfl⟩, hyU⟩
    refine ⟨(S.whitney k).framing p, ⟨p, rfl⟩, ?_⟩
    have hy' : Φ.toHomeomorph.symm (Φ ((S.whitney k).framing p)) ∈ U := hyU
    rwa [Φ.toHomeomorph.symm_apply_apply] at hy'
  -- Closedness of `W_all := ⋃ l, Set.range (S.whitney l).core` and uniform `ρ_clean i`!
  have hD2_cpt : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hS2_cpt : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let W_all : Set M := ⋃ l : S.κ, Set.range (S.whitney l).core
  have hW_all_cl : IsClosed W_all := by
    have hCore_lf : LocallyFinite (fun l : S.κ => Set.range (S.whitney l).core) :=
      S.whitney_lf.subset fun l =>
        Set.range_comp_subset_range (fun x : ClosedD2 => (x, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)))
          (S.whitney l).framing
    exact hCore_lf.isClosed_iUnion fun l => (isCompact_range (S.whitney l).core.continuous).isClosed
  have hΦWall_cl : IsClosed (Φ '' W_all) :=
    Φ.toHomeomorph.isClosedMap W_all hW_all_cl
  have hρ_clean_ex : ∀ i : ι, ∃ ρ_c : ℝ, 0 < ρ_c ∧ ρ_c ≤ ρ_push i ∧
      ∀ v : ClosedD2, ‖(v : Euc 2)‖ ≤ ρ_c →
        Disjoint (Φ '' W_all) (((S.G' i).parallelPushoff v) '' {u : SphereS2 | δ_rem i ≤ dist u (u₀ i)}) := by
    intro i
    have hΦ_core_i : Φ '' Set.range (S.G' i).core = Set.range (S.G' i).core := by
      have h := hΦ_pres i ⟨0, mem_closedBall_self zero_le_one⟩
        (by simp [(hρ_spec i).1.le])
      exact h
    have hdisj0 : ∀ u : SphereS2, δ_rem i ≤ dist u (u₀ i) → (S.G' i).core u ∉ Φ '' W_all := by
      intro u hu ⟨w, hwW, hwEq⟩
      have hwG : w ∈ Set.range (S.G' i).core := by
        have : Φ w ∈ Φ '' Set.range (S.G' i).core := hΦ_core_i.symm ▸ ⟨u, hwEq.symm⟩
        rcases this with ⟨x, hx, hxEq⟩
        exact (Φ.injective hxEq) ▸ hx
      obtain ⟨u₁, hu₁Eq⟩ := hwG
      have hu₁_hit : u₁ ∈ Hit_S2 i := hW_hits_G i u₁ (hu₁Eq.symm ▸ hwW)
      obtain ⟨u', hu'_lt, _, hu'Eq⟩ := hΦ_hit i u₁ hu₁_hit ⟨0, mem_closedBall_self zero_le_one⟩
        (by simp [(hρ_spec i).1.le])
      have hu'Eq' : Φ ((S.G' i).core u₁) = (S.G' i).core u' := hu'Eq
      have hcoreEq : (S.G' i).core u' = (S.G' i).core u := hu'Eq'.symm.trans (by rw [hu₁Eq, hwEq])
      have hu_eq : u = u' := hG_inj_rem i u' hu'_lt u hcoreEq
      linarith [hu_eq ▸ hu'_lt]
    let Punc : Set SphereS2 := {u : SphereS2 | δ_rem i ≤ dist u (u₀ i)}
    have hPunc_cpt : IsCompact Punc :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
    have hopen : IsOpen ((fun p : SphereS2 × Euc 2 => (S.G' i).extMap (p.1.1, p.2)) ⁻¹' (Φ '' W_all)ᶜ) :=
      hΦWall_cl.isOpen_compl.preimage
        ((S.G' i).contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    have hpt : ∀ u : Punc, ∃ U : Set SphereS2, IsOpen U ∧ u.1 ∈ U ∧ ∃ r_u : ℝ, 0 < r_u ∧
        ∀ u' ∈ U, ∀ v : Euc 2, ‖v‖ < r_u → (S.G' i).extMap (u'.1, v) ∉ Φ '' W_all := by
      intro u
      have h0 : (S.G' i).extMap (u.1.1, 0) ∉ Φ '' W_all := by
        rw [show (S.G' i).extMap (u.1.1, 0) = (S.G' i).core u.1 from
          (S.G' i).extMap_eq u.1 ⟨0, mem_closedBall_self zero_le_one⟩]
        exact hdisj0 u.1 u.2
      have h0' : (u.1, (0 : Euc 2)) ∈ (fun p : SphereS2 × Euc 2 => (S.G' i).extMap (p.1.1, p.2)) ⁻¹' (Φ '' W_all)ᶜ := h0
      obtain ⟨r_u, hru, hball⟩ := Metric.isOpen_iff.mp hopen (u.1, (0 : Euc 2)) h0'
      refine ⟨Metric.ball u.1 r_u, Metric.isOpen_ball, Metric.mem_ball_self hru, r_u, hru,
        fun u' hu' v hv => ?_⟩
      have hdu : dist (u', v) (u.1, (0 : Euc 2)) < r_u := by
        rw [Prod.dist_eq, dist_zero_right]
        exact max_lt (Metric.mem_ball.mp hu') hv
      exact hball hdu
    choose U hU_open huU r_u hru_pos hru_spec using hpt
    obtain ⟨t, ht_cov⟩ := hPunc_cpt.elim_finite_subcover (fun u : Punc => U u) (fun u => hU_open u)
      (fun u hu => mem_iUnion.mpr ⟨⟨u, hu⟩, huU ⟨u, hu⟩⟩)
    by_cases hne : t.Nonempty
    · let ρ_c := min ((t.inf' hne r_u) / 2) (ρ_push i)
      refine ⟨ρ_c, lt_min (half_pos ((Finset.lt_inf'_iff hne).mpr fun u _ => hru_pos u)) (hρ_spec i).1,
        min_le_right _ _, fun v hv => ?_⟩
      rw [Set.disjoint_right]
      rintro _ ⟨u, huP, rfl⟩ hmem
      rcases mem_iUnion₂.mp (ht_cov huP) with ⟨b, hbt, hub⟩
      have hv_lt : ‖(v : Euc 2)‖ < r_u b := by
        have h1 : ρ_c ≤ r_u b / 2 :=
          (min_le_left _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le r_u hbt) (by norm_num))
        linarith [hru_pos b]
      have heq : (S.G' i).parallelPushoff v u = (S.G' i).extMap (u.1, v.1) := ((S.G' i).extMap_eq u v).symm
      rw [heq] at hmem
      exact hru_spec b u hub v.1 hv_lt hmem
    · refine ⟨ρ_push i, (hρ_spec i).1, le_rfl, fun v _ => ?_⟩
      rw [Set.disjoint_right]
      rintro _ ⟨u, huP, rfl⟩ _
      rcases mem_iUnion₂.mp (ht_cov huP) with ⟨b, hbt, _⟩
      exact False.elim (hne ⟨b, hbt⟩)
  choose ρ_clean hρc_pos hρc_le hρc_disj using hρ_clean_ex
  refine ⟨Supp, ρ_push, ρ_clean, Φ, W_slid, hSupp_spec, hSupp_pw, hSupp_lf, hΦ_Obs,
    fun i => ⟨hρc_pos i, hρc_le i, (hρ_spec i).2⟩, hΦ_pres,
    fun _ _ => rfl,
    fun k p => swarmW09B_postcompose_disc_bij_fderiv (S.whitney k) Φ (hΦ_bW k) hΦ_obsW (S.whitney_bij_fderiv k) p,
    hW_slid_lf, ?_, ?_, ?_, ?_, ?_⟩
  · intro k l x y hne hEq
    exact hW_central k l x y hne (Φ.injective hEq)
  · intro k l x y hne
    exact swarmW09B_postcompose_disc_transverse (S.whitney k) (S.whitney l) Φ
      (hΦ_bW k) hΦ_obsW (hΦ_bW l) hΦ_obsW x.1 y.1 (hW_tr k l x y hne)
  · intro k l
    exact (hW_fin k l).subset fun p hp => ⟨hp.1, Φ.injective hp.2⟩
  · intro k l m x y z h12 h13 h23 hE1 hE2
    exact hW_no3 k l m x y z h12 h13 h23 (Φ.injective hE1) (Φ.injective hE2)
  · intro i v hv l
    refine (hρc_disj i v hv).mono_left ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(S.whitney l).core x, Set.mem_iUnion.mpr ⟨l, x, rfl⟩, rfl⟩

end Stage3WhitneyIntegration


/-! ## Section 2: Direct `SwarmW09Stage3Package` / `SwarmW09TubedCapsPackage` Plug-Ins -/

section TubedCapsIntegration

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Integration Theorem 2A — Central-Supported Cap General Position on `SwarmW09Stage3Package`**:
Given `S3 : SwarmW09Stage3Package η_fill P` and ANY locally finite pair of meridian-tubed caps
`(capA, capB)` on `S3.pkg.lift k` whose outer collars `{1/2 ≤ ‖u‖}` already satisfy Method (a)
embeddedness and mutual clearance, produces arbitrarily small `C^∞` perturbations `(capA', capB')`
strictly inside `{‖u‖ < 1/2}` that:
1. Preserve `{1/2 ≤ ‖p.1‖}` **pointwise verbatim** (hence Method (a) `capB_matches_model_collar`
   and `cap_inter_central` are preserved automatically!),
2. Preserve `Set.range .framing` inclusion (hence `transverse_small`, `transverse_lf`,
   `capA_whitney_clear`, `capB_whitney_clear`, `capA_collar_clear`, and `capB_collar_clear`!),
3. Preserve `capA_int_disj_core` and `capB_int_disj_core`,
4. Establish literal `SwarmW09TubedCapsPackage.cap_transverse`, finite double points, AND zero
   triple points across the entire locally finite family! -/
theorem swarmW09B_upgrade_tubedCaps_central_generalPosition
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (S3 : SwarmW09Stage3Package η_fill P)
    (capA : ∀ k : S3.S.κ,
      SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm)))
    (capB : ∀ k : S3.S.κ,
      SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm)))
    (hcapA_core : ∀ k,
      Disjoint ((capA k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
        (S3.pkg.lift k).model.toThickened.coreSurface)
    (hcapB_core : ∀ k,
      Disjoint ((capB k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
        (S3.pkg.lift k).model.toThickened.coreSurface)
    (htransverse_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
      ((S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (capA k).disc.framing ∪ Set.range (capB k).disc.framing))
    (htransverse_lf : LocallyFinite fun k =>
      (S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (capA k).disc.framing ∪ Set.range (capB k).disc.framing)
    (hcapA_W : ∀ k, Disjoint (Set.range (capA k).disc.framing) (⋃ l, Set.range (S3.S.whitney l).core))
    (hcapB_W : ∀ k, Disjoint (Set.range (capB k).disc.framing) (⋃ l, Set.range (S3.S.whitney l).core))
    (hcapA_col : ∀ k l, Disjoint (Set.range (capA k).disc.framing) (Set.range (S3.S.outerCollar l).collarMap))
    (hcapB_col : ∀ k l, Disjoint (Set.range (capB k).disc.framing) (Set.range (S3.S.outerCollar l).collarMap))
    (hCap_bdy_ne : ∀ k l (b₁ b₂ : Bool), (k, b₁) ≠ (l, b₂) →
      Disjoint (Set.range (if b₁ then (capB k).disc.framing else (capA k).disc.framing))
        (Set.range (if b₂ then
          ((S3.pkg.lift l).model.toThickened.basisB ((0 : Fin 1).cast (S3.pkg.lift l).genus_one.symm)).map
        else
          ((S3.pkg.lift l).model.toThickened.basisA ((0 : Fin 1).cast (S3.pkg.lift l).genus_one.symm)).map)))
    (hCap_outer_clear : ∀ k l (b₁ b₂ : Bool), (k, b₁) ≠ (l, b₂) →
      Disjoint ((if b₁ then (capB k).disc.core else (capA k).disc.core) '' {x : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖})
        (Set.range (if b₂ then (capB l).disc.framing else (capA l).disc.framing)))
    (hCap_self_central : ∀ k (b : Bool) (x y : ClosedD2), x ≠ y →
      (if b then (capB k).disc.core else (capA k).disc.core) x =
        (if b then (capB k).disc.core else (capA k).disc.core) y →
      ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2)
    (ε : S3.S.κ → ℝ) (hε_pos : ∀ k, 0 < ε k) :
    ∃ (capA' : ∀ k : S3.S.κ,
        SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm)))
      (capB' : ∀ k : S3.S.κ,
        SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))),
      (∀ k, Set.range (capA' k).disc.framing ⊆ Set.range (capA k).disc.framing) ∧
      (∀ k, Set.range (capB' k).disc.framing ⊆ Set.range (capB k).disc.framing) ∧
      (∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        (capA' k).disc.framing p = (capA k).disc.framing p ∧
        (capB' k).disc.framing p = (capB k).disc.framing p) ∧
      (∀ k (x : ClosedD2),
        dist ((capA' k).disc.core x) ((capA k).disc.core x) < ε k ∧
        dist ((capB' k).disc.core x) ((capB k).disc.core x) < ε k) ∧
      (∀ k, Disjoint ((capA' k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
        (S3.pkg.lift k).model.toThickened.coreSurface) ∧
      (∀ k, Disjoint ((capB' k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
        (S3.pkg.lift k).model.toThickened.coreSurface) ∧
      (∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
        ((S3.pkg.lift k).model.toThickened.thickening ∪
          Set.range (capA' k).disc.framing ∪ Set.range (capB' k).disc.framing)) ∧
      (LocallyFinite fun k =>
        (S3.pkg.lift k).model.toThickened.thickening ∪
          Set.range (capA' k).disc.framing ∪ Set.range (capB' k).disc.framing) ∧
      (∀ k, Disjoint (Set.range (capA' k).disc.framing) (⋃ l, Set.range (S3.S.whitney l).core)) ∧
      (∀ k, Disjoint (Set.range (capB' k).disc.framing) (⋃ l, Set.range (S3.S.whitney l).core)) ∧
      (∀ k l, Disjoint (Set.range (capA' k).disc.framing) (Set.range (S3.S.outerCollar l).collarMap)) ∧
      (∀ k l, Disjoint (Set.range (capB' k).disc.framing) (Set.range (S3.S.outerCollar l).collarMap)) ∧
      (∀ k l (b₁ b₂ : Bool) (x y : ClosedD2), (k, b₁, x) ≠ (l, b₂, y) →
        (if b₁ then (capB' k).disc.core else (capA' k).disc.core) x =
          (if b₂ then (capB' l).disc.core else (capA' l).disc.core) y →
        ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2) ∧
      (∀ k l (b₁ b₂ : Bool) (x y : ClosedD2), (k, b₁, x) ≠ (l, b₂, y) →
        IsManifoldTransverseAt 4
          (if b₁ then discCoreMap4D (capB' k).disc else discCoreMap4D (capA' k).disc)
          (if b₂ then discCoreMap4D (capB' l).disc else discCoreMap4D (capA' l).disc) x.1 y.1) ∧
      (∀ k l (b₁ b₂ : Bool),
        {p : ClosedD2 × ClosedD2 | (k, b₁, p.1) ≠ (l, b₂, p.2) ∧
          (if b₁ then (capB' k).disc.core else (capA' k).disc.core) p.1 =
            (if b₂ then (capB' l).disc.core else (capA' l).disc.core) p.2}.Finite) ∧
      (∀ k l m (b₁ b₂ b₃ : Bool) (x y z : ClosedD2),
        (k, b₁, x) ≠ (l, b₂, y) → (k, b₁, x) ≠ (m, b₃, z) → (l, b₂, y) ≠ (m, b₃, z) →
        (if b₁ then (capB' k).disc.core else (capA' k).disc.core) x =
          (if b₂ then (capB' l).disc.core else (capA' l).disc.core) y →
        (if b₁ then (capB' k).disc.core else (capA' k).disc.core) x ≠
          (if b₃ then (capB' m).disc.core else (capA' m).disc.core) z) := by
  have hCap_lf : LocallyFinite fun k => Set.range (capA k).disc.framing ∪ Set.range (capB k).disc.framing :=
    htransverse_lf.subset fun k =>
      Set.union_subset (Set.subset_union_right.trans Set.subset_union_left) Set.subset_union_right
  obtain ⟨capA', capB', hsubA, hsubB, hcol, hdist, hAcore, hBcore, hcent, htr, hfin, hno3⟩ :=
    swarmW09B_exists_tripleFree_transverse_capFamily_central P.orient capA capB
      (fun k => (S3.pkg.lift k).model.toThickened.coreSurface)
      (fun k => (S3.pkg.lift k).model.toThickened.isCompact_coreSurface.isClosed)
      hcapA_core hcapB_core hCap_lf hCap_bdy_ne hCap_outer_clear hCap_self_central ε hε_pos
  have hUsub : ∀ k,
      ((S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (capA' k).disc.framing ∪ Set.range (capB' k).disc.framing) ⊆
      ((S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (capA k).disc.framing ∪ Set.range (capB k).disc.framing) := fun k =>
    Set.union_subset_union (Set.union_subset_union Set.Subset.rfl (hsubA k)) (hsubB k)
  exact ⟨capA', capB', hsubA, hsubB, hcol, hdist, hAcore, hBcore,
    fun k => (htransverse_small k).mono (hUsub k),
    htransverse_lf.subset hUsub,
    fun k => (hcapA_W k).mono_left (hsubA k),
    fun k => (hcapB_W k).mono_left (hsubB k),
    fun k l => (hcapA_col k l).mono_left (hsubA k),
    fun k l => (hcapB_col k l).mono_left (hsubB k),
    hcent, htr, hfin, hno3⟩

/-- **Integration Theorem 2B — Literal `SwarmW09TubedCapsPackage.contraction_unique_hit` Plug-In**:
Directly extracts `S3.private_hit_room k` from `S3 : SwarmW09Stage3Package η_fill P` and certifies
the **EXACT literal `contraction_unique_hit` field** for ANY `SwarmLiftedContraction` whose
tubed meridian `M_B` avoids all Whitney cores (as established by Theorem 1B `W ∩ G'` dual-disc
sliding)! -/
theorem swarmW09B_contraction_unique_hit_of_stage3Package
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (S3 : SwarmW09Stage3Package η_fill P)
    (k : S3.S.κ)
    (M_B : CInfFramedDisc (preparedWeakenBoundary
      ((S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle S3.S)))
    (L : SwarmLiftedContraction (S3.pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S3.S)
      (S3.pkg.lift k) M_B)
    (hMB_disj_W : ∀ (s : Bool) (u : ClosedD2) (l : S3.S.κ) (y : ClosedD2),
      (S3.S.whitney l).core y ≠ M_B.framing (u, swarmContractionOffset s)) :
    ∃ (x : ClosedD2) (u : SphereS2),
      (S3.S.whitney k).core x = L.sphere.core u ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (S3.S.whitney k))
        (fun v : Euc 2 => L.sphere.extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0))
        x.1 0 ∧
      ∀ l y v, (S3.S.whitney l).core y = L.sphere.core v → l = k ∧ y = x ∧ v = u := by
  obtain ⟨x, hx_eq, _, _, hx_uniq⟩ := S3.private_hit_room k
  exact swarmW09B_contraction_unique_hit_of_slid_meridian S3.S S3.pkg k ⟨x, hx_eq, hx_uniq⟩
    M_B L hMB_disj_W

/-- **Integration Theorem 2C (Distinct Caps) — Direct `SwarmW09TubedCapsPackage.distinct_split_pairing` Plug-In**:
Discharges the Part B `bodyObstacle_v4`-avoiding segment homotopy obligation of
`SwarmW09TubedCapsPackage.distinct_split_pairing` directly from `SwarmW09BParallelHomotopyData`! -/
theorem swarmW09B_distinct_split_pairing_of_data
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (S3 : SwarmW09Stage3Package η_fill P)
    (capA : ∀ k : S3.S.κ,
      SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm)))
    (capB : ∀ k : S3.S.κ,
      SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm)))
    (k l : S3.S.κ) (b b' : Bool)
    (let_f := if b then (capB k).disc.core else (capA k).disc.core)
    (let_g := if b' then (capB l).disc.core else (capA l).disc.core)
    (let_fMap := if b then discCoreMap4D (capB k).disc else discCoreMap4D (capA k).disc)
    (let_gMap := if b' then discCoreMap4D (capB l).disc else discCoreMap4D (capA l).disc)
    (A B : Set {p : ClosedD2 × ClosedD2 | let_f p.1 = let_g p.2})
    (hDisj : Disjoint A B) (hCov : A ∪ B = Set.univ)
    (hPartA : ∃ invA : A → A, Function.Involutive invA ∧ (∀ a : A, invA a ≠ a) ∧
      (∀ a : A,
        decide (0 < manifoldTransverseSign4D P.orient let_fMap let_gMap (invA a).1.1.1.1 (invA a).1.1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient let_fMap let_gMap a.1.1.1.1 a.1.1.2.1))) ∧
      (∀ a : A, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop let_f let_g a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2 (invA a).1.2 z) ∧
        Disjoint (Set.range D)
          (stage3WhitneyObstacle P S3.S.F' ∪
            ⋃ m : S3.S.κ, (S3.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∧
        (∀ m : S3.S.κ, Disjoint (S3.pkg.CC.chart m).chart.imgBall (Set.range D)) ∧
        HasControlDiameter r η_fill (Set.range D)))
    (invB : B → B) (hinvB : Function.Involutive invB) (hnofixB : ∀ c : B, invB c ≠ c)
    (hoppB : ∀ c : B,
      decide (0 < manifoldTransverseSign4D P.orient let_fMap let_gMap (invB c).1.1.1.1 (invB c).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient let_fMap let_gMap c.1.1.1.1 c.1.1.2.1)))
    (hDataB : ∀ c : B, Nonempty (SwarmW09BParallelHomotopyData r η_fill S3.pkg.bodyObstacle_v4
      let_f let_g c.1.1.1 (invB c).1.1.1 c.1.1.2 (invB c).1.1.2)) :
    ∃ (A' B' : Set {p : ClosedD2 × ClosedD2 | let_f p.1 = let_g p.2}),
      Disjoint A' B' ∧ A' ∪ B' = Set.univ ∧
      (∃ invA : A' → A', Function.Involutive invA ∧ (∀ a : A', invA a ≠ a) ∧
        (∀ a : A',
          decide (0 < manifoldTransverseSign4D P.orient let_fMap let_gMap (invA a).1.1.1.1 (invA a).1.1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient let_fMap let_gMap a.1.1.1.1 a.1.1.2.1))) ∧
        (∀ a : A', ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop let_f let_g a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2 (invA a).1.2 z) ∧
          Disjoint (Set.range D)
            (stage3WhitneyObstacle P S3.S.F' ∪
              ⋃ m : S3.S.κ, (S3.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∧
          (∀ m : S3.S.κ, Disjoint (S3.pkg.CC.chart m).chart.imgBall (Set.range D)) ∧
          HasControlDiameter r η_fill (Set.range D))) ∧
      (∃ invB' : B' → B', Function.Involutive invB' ∧ (∀ c : B', invB' c ≠ c) ∧
        (∀ c : B',
          decide (0 < manifoldTransverseSign4D P.orient let_fMap let_gMap (invB' c).1.1.1.1 (invB' c).1.1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient let_fMap let_gMap c.1.1.1.1 c.1.1.2.1))) ∧
        (∀ c : B', ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
          (∀ t : Set.Icc (0 : ℝ) 1,
            H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = let_f (closedD2Seg c.1.1.1 (invB' c).1.1.1 t.1 t.2.1 t.2.2)) ∧
          (∀ t : Set.Icc (0 : ℝ) 1,
            H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) = let_g (closedD2Seg c.1.1.2 (invB' c).1.1.2 t.1 t.2.1 t.2.2)) ∧
          (∀ s : Set.Icc (0 : ℝ) 1, H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = let_f c.1.1.1) ∧
          (∀ s : Set.Icc (0 : ℝ) 1, H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = let_f (invB' c).1.1.1) ∧
          Disjoint (Set.range H) S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range H))) :=
  ⟨A, B, hDisj, hCov, hPartA, invB, hinvB, hnofixB, hoppB, fun c => (hDataB c).some.toSegHomotopy⟩

/-- **Integration Theorem 2C (Same Cap) — Direct `SwarmW09TubedCapsPackage.self_split_pairing` Plug-In**:
Discharges the Part B `bodyObstacle_v4`-avoiding segment homotopy obligation of
`SwarmW09TubedCapsPackage.self_split_pairing` directly from `SwarmW09BParallelHomotopyData`! -/
theorem swarmW09B_self_split_pairing_of_data
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (S3 : SwarmW09Stage3Package η_fill P)
    (capA : ∀ k : S3.S.κ,
      SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm)))
    (capB : ∀ k : S3.S.κ,
      SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm)))
    (k : S3.S.κ) (b : Bool)
    (let_f := if b then (capB k).disc.core else (capA k).disc.core)
    (let_fMap := if b then discCoreMap4D (capB k).disc else discCoreMap4D (capA k).disc)
    (A B : Set {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ let_f p.1 = let_f p.2})
    (hDisj : Disjoint A B) (hCov : A ∪ B = Set.univ)
    (hPartA : ∃ invA : A → A, Function.Involutive invA ∧ (∀ a : A, invA a ≠ a) ∧
      (∀ a : A,
        decide (0 < manifoldTransverseSign4D P.orient let_fMap let_fMap (invA a).1.1.1.1 (invA a).1.1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient let_fMap let_fMap a.1.1.1.1 a.1.1.2.1))) ∧
      (∀ a : A, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop let_f let_f a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2.2 (invA a).1.2.2 z) ∧
        Disjoint (Set.range D)
          (stage3WhitneyObstacle P S3.S.F' ∪
            ⋃ m : S3.S.κ, (S3.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∧
        (∀ m : S3.S.κ, Disjoint (S3.pkg.CC.chart m).chart.imgBall (Set.range D)) ∧
        HasControlDiameter r η_fill (Set.range D)))
    (invB : B → B) (hinvB : Function.Involutive invB) (hnofixB : ∀ c : B, invB c ≠ c)
    (hoppB : ∀ c : B,
      decide (0 < manifoldTransverseSign4D P.orient let_fMap let_fMap (invB c).1.1.1.1 (invB c).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient let_fMap let_fMap c.1.1.1.1 c.1.1.2.1)))
    (hDataB : ∀ c : B, Nonempty (SwarmW09BParallelHomotopyData r η_fill S3.pkg.bodyObstacle_v4
      let_f let_f c.1.1.1 (invB c).1.1.1 c.1.1.2 (invB c).1.1.2)) :
    ∃ (A' B' : Set {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ let_f p.1 = let_f p.2}),
      Disjoint A' B' ∧ A' ∪ B' = Set.univ ∧
      (∃ invA : A' → A', Function.Involutive invA ∧ (∀ a : A', invA a ≠ a) ∧
        (∀ a : A',
          decide (0 < manifoldTransverseSign4D P.orient let_fMap let_fMap (invA a).1.1.1.1 (invA a).1.1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient let_fMap let_fMap a.1.1.1.1 a.1.1.2.1))) ∧
        (∀ a : A', ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop let_f let_f a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2.2 (invA a).1.2.2 z) ∧
          Disjoint (Set.range D)
            (stage3WhitneyObstacle P S3.S.F' ∪
              ⋃ m : S3.S.κ, (S3.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∧
          (∀ m : S3.S.κ, Disjoint (S3.pkg.CC.chart m).chart.imgBall (Set.range D)) ∧
          HasControlDiameter r η_fill (Set.range D))) ∧
      (∃ invB' : B' → B', Function.Involutive invB' ∧ (∀ c : B', invB' c ≠ c) ∧
        (∀ c : B',
          decide (0 < manifoldTransverseSign4D P.orient let_fMap let_fMap (invB' c).1.1.1.1 (invB' c).1.1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient let_fMap let_fMap c.1.1.1.1 c.1.1.2.1))) ∧
        (∀ c : B', ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
          (∀ t : Set.Icc (0 : ℝ) 1,
            H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = let_f (closedD2Seg c.1.1.1 (invB' c).1.1.1 t.1 t.2.1 t.2.2)) ∧
          (∀ t : Set.Icc (0 : ℝ) 1,
            H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) = let_f (closedD2Seg c.1.1.2 (invB' c).1.1.2 t.1 t.2.1 t.2.2)) ∧
          (∀ s : Set.Icc (0 : ℝ) 1, H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = let_f c.1.1.1) ∧
          (∀ s : Set.Icc (0 : ℝ) 1, H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = let_f (invB' c).1.1.1) ∧
          Disjoint (Set.range H) S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range H))) :=
  ⟨A, B, hDisj, hCov, hPartA, invB, hinvB, hnofixB, hoppB, fun c => (hDataB c).some.toSegHomotopy⟩

end TubedCapsIntegration

#print axioms Stage3CleanDualOutput.withWhitney
#print axioms SwarmW09BStage3CrossGenericUpgrade.toStage3CleanDualOutput
#print axioms swarmW09B_upgrade_stage3_whitney_crossGeneric_v4
#print axioms swarmW09B_slide_stage3_whitney_into_dual_discs_preserving_crossGeneric
#print axioms swarmW09B_upgrade_tubedCaps_central_generalPosition
#print axioms swarmW09B_contraction_unique_hit_of_stage3Package
#print axioms swarmW09B_distinct_split_pairing_of_data
#print axioms swarmW09B_self_split_pairing_of_data

end Poincare4DModern.Core
