/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_04_PreReparamPatchesToAstraV3BStagePaths4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07A_DisjDiffeoCompose4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_43_WideDirectCaps4D

/-!
# `Sub24Seal_05`: Multi-Push Height-1 Grope Builder with Convex Wall Patches & Enriched `SwM1DonorSepExtra` Root Endpoint
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_05_MultiPushGropeToEnrichedV3B4D`)

Connects `Sub24_07A` (disjoint localized 4D diffeomorphism composition) + `Sub24Seal_03`
(multi-crossing body room, radial compression, convex-patch path connectivity, carrier-only
`V0Round1WitnessV2` with zero `hOpen_bB`) + `Sub24Seal_04` (pre-reparam convex wall patches →
literal `SmoothModelSurfaceStage4D b` + `CdxAstraV3BStagePaths` + `Sub24V3BStageClearAt S (1/2)`)
+ `SwRootWire_04` (`SwRootWireEnrichedV3BControlledSupply` supplying `SwM1DonorSepExtra sep` for free):

## Exports
1. **`sub24Seal05_convex_smul_scaled`**:
   Positive scaling preserves convexity and enclosing closed balls (`c • K_bad ⊆ closedBall (c • w) (c * r)`),
   directly pairing with `Sub24Seal_03.sub24Seal_radialCompress_cap`.
2. **`sub24Seal05_stage_with_topCaps_to_grope1`**:
   Attaches `g` pairs of top caps `(CA j, CB j)` onto any `S : SmoothModelSurfaceStage4D b` carrying
   `CdxAstraV3BStagePaths S wall`, returning a literal height-1 `G : SmoothModelGrope4D b 1` with
   `G.stage = S`, exact `bodyCarrier`, exact `openCapsCarrier`, `doublePoints.Finite`, and
   `CdxUltra25TopCapGood` on all children.
3. **`sub24Seal05_diffeoPush_convexPatches_grope1`**:
   Given initial `C : SmoothCap4D b`, global `Φ : SmoothDiffeo4D M` (e.g. composed from pairwise-disjoint
   localized pushes via `Sub24_07A.sub24_07A_compose_disj_diffeos`), `g ≥ 1` punctures `(u j, δ j)` in
   `ball 0 R_src`, `m` disjoint convex wall patches `K_bad i ⊆ closedBall (w i) (r_bad i) ⊂ closedBall (w i) (R_bad i) ⊂ ball 0 R_src`,
   donor handles `torusMap j` inside `N_room`, and top caps `(CA j, CB j)`, builds ONE literal height-1
   `G : SmoothModelGrope4D b 1` satisfying BOTH `CdxAstraV3BStagePaths G.stage wall` AND
   `Sub24V3BStageClearAt G.stage (1/2) wall`, `HasControlDiameter r η_room G.bodyCarrier`, exact
   `G.bodyCarrier ∩ S_lower = Set.range b.map`, `doublePoints.Finite`, and `CdxUltra25TopCapGood`.
4. **`sub24Seal05_hP1A_v3_of_enriched_parBranch_carrier_and_stagePaths`**:
   1-call reduction straight to untouched frozen `Poincare4DModern.Core.hP1A_v3` via compiled
   `SwRootWire_04.swRootWire_hP1A_v3_of_enriched_v3b_supply`, supplying **`SwM1DonorSepExtra sep`**
   for free and automatically discharging `V0Round1WitnessV2` (ZERO `hOpen_bB`) and every `.localFill`
   branch's `CdxAstraV3BStagePaths`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Positive scalar dilation preserves convexity and enclosing closed balls in `Euc 2`. -/
theorem sub24Seal05_convex_smul_scaled
    {w : Euc 2} {r c : ℝ} (hc : 0 < c) {K_bad : Set (Euc 2)}
    (hConv : Convex ℝ K_bad) (hSub : K_bad ⊆ Metric.closedBall w r) :
    Convex ℝ ((fun z : Euc 2 => c • z) '' K_bad) ∧
    (fun z : Euc 2 => c • z) '' K_bad ⊆ Metric.closedBall (c • w) (c * r) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩
    refine ⟨a • x₀ + b • y₀, hConv hx₀ hy₀ ha hb hab, ?_⟩
    rw [smul_add, smul_comm, smul_comm]
  · rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
    have hzw : ‖z - w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hSub hz
    nlinarith

section Grope1Builders

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

omit [SecondCountableTopology M] in
private lemma sub24Seal05_capCastBoundary_extMap {K_obs : Set M}
    {b₁ b₂ : FramedDiskBoundary M K_obs} (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    (SwarmV5.swarmGuideCapCastBoundary h C).disc.extMap = C.disc.extMap := by
  subst h; rfl

/-- Attaches `g` pairs of top caps `(CA j, CB j)` onto any `S : SmoothModelSurfaceStage4D b`
carrying `CdxAstraV3BStagePaths S wall`, returning a literal height-1 `G : SmoothModelGrope4D b 1`
with `G.stage = S`, exact `bodyCarrier`, exact `openCapsCarrier`, `doublePoints.Finite`, and
`CdxUltra25TopCapGood` on every child. -/
theorem sub24Seal05_stage_with_topCaps_to_grope1
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {g : ℕ} (S : SmoothModelSurfaceStage4D b) (hG : S.toThickened.genus = g)
    (torusMap : Fin g → Euc4 → M)
    (hBasisA_eq : ∀ (j : Fin g) (p : attachingRegion),
      (S.toThickened.basisA (j.cast hG.symm)).map p = torusMap j (torusBasisAMap p))
    (hBasisB_eq : ∀ (j : Fin g) (p : attachingRegion),
      (S.toThickened.basisB (j.cast hG.symm)).map p = torusMap j (torusBasisBMap p))
    (bA bB : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hbA_eq : ∀ j (p : attachingRegion), (bA j).map p = torusMap j (torusBasisAMap p))
    (hbB_eq : ∀ j (p : attachingRegion), (bB j).map p = torusMap j (torusBasisBMap p))
    (CA : ∀ j, SmoothCap4D (bA j)) (CB : ∀ j, SmoothCap4D (bB j))
    (hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCA_fin : ∀ j, (CA j).disc.doublePoints.Finite)
    (hCB_fin : ∀ j, (CB j).disc.doublePoints.Finite)
    (hCA_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CA j))
    (hCB_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CB j)) :
    ∃ G : SmoothModelGrope4D b 1,
      G.stage = S ∧
      G.bodyCarrier = S.toThickened.thickening ∧
      G.openCapsCarrier =
        ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
         (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) ∧
      (∀ i, (G.childA i).disc.doublePoints.Finite) ∧
      (∀ i, (G.childB i).disc.doublePoints.Finite) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G.childB i)) := by
  have hCastA (j : Fin S.toThickened.genus) : bA (j.cast hG) = S.toThickened.basisA j := by
    apply framedDiskBoundary_ext_map; funext p
    have h1 := hbA_eq (j.cast hG) p
    have h2 := hBasisA_eq (j.cast hG) p
    have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
    rw [hcast] at h2; exact h1.trans h2.symm
  have hCastB (j : Fin S.toThickened.genus) : bB (j.cast hG) = S.toThickened.basisB j := by
    apply framedDiskBoundary_ext_map; funext p
    have h1 := hbB_eq (j.cast hG) p
    have h2 := hBasisB_eq (j.cast hG) p
    have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
    rw [hcast] at h2; exact h1.trans h2.symm
  let CA' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisA j) :=
    SwarmV5.swarmGuideCapCastBoundary (hCastA j) (CA (j.cast hG))
  let CB' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisB j) :=
    SwarmV5.swarmGuideCapCastBoundary (hCastB j) (CB (j.cast hG))
  have hCA'_disj (j : Fin S.toThickened.genus) :
      Disjoint ((CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        S.toThickened.thickening := by
    rw [SwarmV5.swarmGuideCapCastBoundary_framing]; exact hCA_disj (j.cast hG)
  have hCB'_disj (j : Fin S.toThickened.genus) :
      Disjoint ((CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        S.toThickened.thickening := by
    rw [SwarmV5.swarmGuideCapCastBoundary_framing]; exact hCB_disj (j.cast hG)
  let G : SmoothModelGrope4D b 1 := smoothModelGropeOne_of_basis_caps S CA' CB' hCA'_disj hCB'_disj
  have hOpenEq : G.openCapsCarrier =
      ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) := by
    change (⋃ j : Fin S.toThickened.genus,
          (CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (⋃ j : Fin S.toThickened.genus,
          (CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) = _
    congr 1
    · ext y; simp only [mem_iUnion, CA', SwarmV5.swarmGuideCapCastBoundary_framing]
      exact ⟨fun ⟨j, hj⟩ => ⟨j.cast hG, hj⟩, fun ⟨j, hj⟩ =>
        ⟨j.cast hG.symm, by rwa [show (j.cast hG.symm).cast hG = j from Fin.ext rfl]⟩⟩
    · ext y; simp only [mem_iUnion, CB', SwarmV5.swarmGuideCapCastBoundary_framing]
      exact ⟨fun ⟨j, hj⟩ => ⟨j.cast hG, hj⟩, fun ⟨j, hj⟩ =>
        ⟨j.cast hG.symm, by rwa [show (j.cast hG.symm).cast hG = j from Fin.ext rfl]⟩⟩
  refine ⟨G, rfl, SwarmV5.swarmGuide_height1_bodyCarrier_eq G, hOpenEq,
    fun i => by simpa only [G, smoothModelGropeOne_of_basis_caps, CA',
      SwarmV5.swarmGuideCapCastBoundary_doublePoints] using hCA_fin (i.cast hG),
    fun i => by simpa only [G, smoothModelGropeOne_of_basis_caps, CB',
      SwarmV5.swarmGuideCapCastBoundary_doublePoints] using hCB_fin (i.cast hG),
    fun i => cdxUltra25_topCapGood_congr (CA (i.cast hG)) (G.childA i)
      (SwarmV5.swarmGuideCapCastBoundary_framing (hCastA i) (CA (i.cast hG)))
      (sub24Seal05_capCastBoundary_extMap (hCastA i) (CA (i.cast hG))) (hCA_good (i.cast hG)),
    fun i => cdxUltra25_topCapGood_congr (CB (i.cast hG)) (G.childB i)
      (SwarmV5.swarmGuideCapCastBoundary_framing (hCastB i) (CB (i.cast hG)))
      (sub24Seal05_capCastBoundary_extMap (hCastB i) (CB (i.cast hG))) (hCB_good (i.cast hG))⟩

/-- **Multi-Push Diffeomorphism + Convex Wall Patches → Height-1 Grope with `CdxAstraV3BStagePaths` &
`Sub24V3BStageClearAt G.stage (1/2)`**:
Pushes `C : SmoothCap4D b` along a global `Φ : SmoothDiffeo4D M` (e.g. from `Sub24_07A.sub24_07A_compose_disj_diffeos`),
reparametrizes `g ≥ 1` punctures `(u j, δ j)` and `m` disjoint convex wall patches `K_bad i` inside `ball 0 R_src`
via `Sub24Seal_04` / `Sub24_07B`, and attaches top caps `(CA j, CB j)` to produce ONE literal
`G : SmoothModelGrope4D b 1` satisfying BOTH `CdxAstraV3BStagePaths G.stage wall` AND
`Sub24V3BStageClearAt G.stage (1/2) wall`, exact `HasControlDiameter`, `G.bodyCarrier ∩ S_lower = Set.range b.map`,
`doublePoints.Finite`, and `CdxUltra25TopCapGood`! -/
theorem sub24Seal05_diffeoPush_convexPatches_grope1
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {S_lower N_room : Set M} {η_room : ControlRadius}
    (hb_sub : Set.range b.map ⊆ S_lower)
    (hRoom_small : HasControlDiameter r η_room N_room)
    (C : SmoothCap4D b) (Φ : SmoothDiffeo4D M)
    (hΦ_K : Disjoint (Φ '' Set.range C.disc.framing) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦ_b : ∀ p : attachingRegion, Φ (b.map p) = b.map p)
    (hΦ_room : Φ '' Set.range C.disc.framing ⊆ N_room)
    {g m : ℕ} (hg : 1 ≤ g)
    {R_src : ℝ} (hRsrc0 : 0 < R_src) (hRsrc1 : R_src < 1)
    (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (hC_inj : Set.InjOn C.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
    (hC_punc_lower : Disjoint
      (Φ '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
      S_lower)
    (w : Fin m → Euc 2) (r_bad R_bad : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_bad i) (hrR : ∀ i, r_bad i < R_bad i)
    (hw_in : ∀ i, ‖w i‖ + R_bad i < R_src)
    (hw_disj : Pairwise fun i₁ i₂ => R_bad i₁ + R_bad i₂ < ‖w i₁ - w i₂‖)
    (hw_avoid_u : ∀ (i : Fin m) (j : Fin g), R_bad i + δ j < ‖w i - u j‖)
    (K_bad : Fin m → Set (Euc 2))
    (hK_conv : ∀ i, Convex ℝ (K_bad i))
    (hK_sub : ∀ i, K_bad i ⊆ Metric.closedBall (w i) (r_bad i))
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (htor_room : ∀ j, torusMap j '' modelPuncturedTorus4D ⊆ N_room)
    (htor_lower : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) S_lower)
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      Φ (C.disc.extMap (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u j + δ j • (p.1.1 : Euc 2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := ((hu_in j).trans hRsrc1).le⟩, p.1.2))) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (Φ '' (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖}))) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      Φ '' (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u j‖ = δ j})))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc 2) - u j‖ = δ j → (p.2 : Euc 2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ Φ (C.disc.extMap (handleToEuc4 p)) ∈ W ∧
        W ⊆ Φ '' (C.disc.extMap '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc 2) - u l‖}))) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          Φ '' (C.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u j‖ = δ j} ∩ {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2}))))
    (bA bB : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hbA_eq : ∀ j (p : attachingRegion), (bA j).map p = torusMap j (torusBasisAMap p))
    (hbB_eq : ∀ j (p : attachingRegion), (bB j).map p = torusMap j (torusBasisBMap p))
    (CA : ∀ j, SmoothCap4D (bA j)) (CB : ∀ j, SmoothCap4D (bB j))
    (hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      ((Φ '' (C.disc.framing '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})) ∪
        ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
    (hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      ((Φ '' (C.disc.framing '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})) ∪
        ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
    (hCA_fin : ∀ j, (CA j).disc.doublePoints.Finite)
    (hCB_fin : ∀ j, (CB j).disc.doublePoints.Finite)
    (hCA_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CA j))
    (hCB_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CB j))
    {wall : Set M}
    (hTor_pre : ∀ j : Fin g, Disjoint (torusMap j '' modelPuncturedTorus4D) wall)
    (hChart_pre : ∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      ∀ v : ClosedD2, Φ (C.disc.extMap (euc2ProdToEuc4 (u', v.1))) ∈ wall ↔ u' ∈ ⋃ i : Fin m, K_bad i) :
    ∃ G : SmoothModelGrope4D b 1,
      CdxAstraV3BStagePaths G.stage wall ∧
      Sub24V3BStageClearAt G.stage (1 / 2) wall ∧
      HasControlDiameter r η_room G.bodyCarrier ∧
      G.bodyCarrier =
        ((Φ '' (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})) ∪
         ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D) ∧
      G.openCapsCarrier =
        ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
         (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) ∧
      G.bodyCarrier ∩ S_lower = Set.range b.map ∧
      (∀ i, (G.childA i).disc.doublePoints.Finite) ∧
      (∀ i, (G.childB i).disc.doublePoints.Finite) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G.childB i)) := by
  let C'_sub := sub24_07A_smoothCap_mapDiffeoRel C Φ hΦ_K hΦ_b
  let C' : SmoothCap4D b := C'_sub.val
  have hC'_fr := C'_sub.property.1
  have hC'_ext := C'_sub.property.2.2.2.2
  have hImg_ext (S : Set Euc4) : C'.disc.extMap '' S = Φ '' (C.disc.extMap '' S) := by
    rw [← Set.image_comp]; exact Set.image_congr fun z _ => hC'_ext z
  have hImg_fr (S : Set StandardHandle) : C'.disc.framing '' S = Φ '' (C.disc.framing '' S) := by
    rw [← Set.image_comp]; exact Set.image_congr fun p _ => hC'_fr p
  have hExt_eq_fr (S : Set StandardHandle) :
      C'.disc.extMap '' (handleToEuc4 '' S) = C'.disc.framing '' S := by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C'.disc.extMap_eq p).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C'.disc.extMap_eq p⟩
  obtain ⟨U_bij, hU_open, hU_sub, hU_bij⟩ := C'.exists_open_bij_nhds
  have hDom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆ U_bij := by
    rintro _ ⟨p, _, rfl⟩; exact hU_sub ⟨p, trivial, rfl⟩
  have hC'_inj : Set.InjOn C'.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [hC'_ext z₁, hC'_ext z₂] at hEq
    exact hC_inj hz₁ hz₂ (Φ.injective hEq)
  have hC'_K : Disjoint
      (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
      (stage3WhitneyObstacle P Qv.Q.S.F') := by
    rw [hExt_eq_fr]; exact C'.disc.disjoint_K.mono_left (Set.image_subset_range _ _)
  have hC'_b : ∀ p : attachingRegion, C'.disc.extMap (handleToEuc4 p.1) = b.map p := fun p =>
    (C'.disc.extMap_eq p.1).trans (C'.disc.agrees_boundary p)
  obtain ⟨S, hPaths, hClearHalf, hG, _, hThick_eq, hBasisA_eq, hBasisB_eq⟩ :=
    sub24Seal04_preReparam_convexPatches_to_stage_and_stagePaths (b := b) hg hRsrc0 hRsrc1
      u δ hδ0 hu_in hu_disj w r_bad R_bad hr0 hrR hw_in hw_disj hw_avoid_u K_bad hK_conv hK_sub
      C'.disc.extMap U_bij hU_open C'.disc.contMDiff_extMap.contMDiffOn hU_bij hDom hC'_inj hC'_K hC'_b
      torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
      seamParam
      (fun j p => (hC'_ext _).trans (hseam_glue j p))
      (fun j => by rw [hImg_ext, hImg_ext]; exact hbase_inter_torus j)
      (fun j p hp1 hp2 => by
        obtain ⟨W, hWo, hWmem, hWsub⟩ := hseam_open j p hp1 hp2
        exact ⟨W, hWo, (hC'_ext _).symm ▸ hWmem, by rw [hImg_ext, hImg_ext]; exact hWsub⟩)
      hTor_pre
      (fun u' hu' hp v => by rw [hC'_ext]; exact hChart_pre u' hu' hp v)
  have hThick_eq' : S.toThickened.thickening =
      ((Φ '' (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})) ∪
       ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D) := by
    rw [hThick_eq, hExt_eq_fr, hImg_fr]
  obtain ⟨G, hG_stage, hG_body, hG_open, hGA_fin, hGB_fin, hGA_good, hGB_good⟩ :=
    sub24Seal05_stage_with_topCaps_to_grope1 (sep := sep) S hG torusMap hBasisA_eq hBasisB_eq
      bA bB hbA_eq hbB_eq CA CB
      (fun j => hThick_eq' ▸ hCA_disj j) (fun j => hThick_eq' ▸ hCB_disj j)
      hCA_fin hCB_fin hCA_good hCB_good
  have hBodyEq : G.bodyCarrier =
      ((Φ '' (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})) ∪
       ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D) := hG_body.trans hThick_eq'
  have hBody_sub_room : G.bodyCarrier ⊆ N_room := by
    rw [hBodyEq]
    exact Set.union_subset
      ((Set.image_mono (Set.image_subset_range _ _)).trans hΦ_room)
      (Set.iUnion_subset htor_room)
  have hSeam : G.bodyCarrier ∩ S_lower = Set.range b.map := by
    refine subset_antisymm ?_ ?_
    · rintro y ⟨hyB, hyS⟩
      rw [hBodyEq] at hyB
      rcases hyB with ⟨_, ⟨p, hp_punc, rfl⟩, rfl⟩ | hyTor
      · by_cases hp : (p.1 : Euc 2) ∈ OpenD2
        · exact (Set.disjoint_left.mp hC_punc_lower ⟨_, ⟨p, ⟨hp, hp_punc⟩, rfl⟩, rfl⟩ hyS).elim
        · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
              (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
          exact ⟨q, (hΦ_b q).symm.trans (congrArg Φ (C.disc.agrees_boundary q).symm)⟩
      · rcases Set.mem_iUnion.mp hyTor with ⟨j, hj⟩
        exact (Set.disjoint_left.mp (htor_lower j) hj hyS).elim
    · exact subset_inter
        (G.stage.toThickened.bdry_subset.trans (SwarmV5.swarmGuide_height1_bodyCarrier_eq G ▸ Subset.rfl))
        hb_sub
  exact ⟨G, hG_stage ▸ hPaths, hG_stage ▸ hClearHalf, hRoom_small.mono hBody_sub_room,
    hBodyEq, hG_open, hSeam, hGA_fin, hGB_fin, hGA_good, hGB_good⟩

end Grope1Builders

/-- **Enriched (`SwM1DonorSepExtra sep`) 1-Call Reduction Straight to Untouched Frozen
`Poincare4DModern.Core.hP1A_v3`**:
Routes carrier-only `R` + `S2_r1` + `.parallelTorus`-only `CdxAstraV3BStagePaths` into compiled
`SwRootWire_04.swRootWire_hP1A_v3_of_enriched_v3b_supply`, giving the upstream builder
`SwM1DonorSepExtra sep` for free and discharging `V0Round1WitnessV2` (ZERO `hOpen_bB`!) and every
`.localFill` branch automatically! -/
theorem sub24Seal05_hP1A_v3_of_enriched_parBranch_carrier_and_stagePaths
    (hSupply :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv),
        SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
        ∀ (outCaps : Sub24OutwardCaps Qv hLift)
          (probe : Sub24ForeignBaseProbe Qv hLift)
          {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
          (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
          (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
          ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
            V0Stage1ClearV3_ClosedLoc ε
              ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
                cdxUltra25B_angularReserveUnion Qv) S1 →
            Sub24ProtStage1HalfwayNeck Qv hLift S1 →
            SwM1DonorSepExtra sep →
            ∃ (R : CdxUltra25CarrierBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill))
              (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
              (∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) ∧
              (∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) ∧
              (∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) ∧
              (∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) ∧
              (∀ k j (h : S1.isParTorus k (j.cast (R.hG_eq k))),
                Extra05EBranchChildrenMatch (R.branchA k j h) (S2_r1.GA k j) ∧
                Extra05EBranchChildrenMatch (R.branchB k j h) (S2_r1.GB k j)) ∧
              (∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
                HasControlDiameter r (extra05E_r1BodyRadius η_fill)
                  (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv) ∧
              (∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
                Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv
                  (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
              (∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
                Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv
                  ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
              (∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
                (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1),
                Extra05EBranchChildrenMatch (cdxUltra25_carrierPush (sep := sep) R x) G_br →
                G_br.openCapsCarrier ⊆ (cdxUltra25_carrierPush (sep := sep) R x).openCapsEnv →
                (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childA i)) ∧
                (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childB i))) ∧
              (∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
                S1.isParTorus l (j.cast (sep.hG_eq l)) →
                CdxAstraV3BStagePaths (S2_r1.GA l j).stage (v6StepDKbB Qv) ∧
                CdxAstraV3BStagePaths (S2_r1.GB l j).stage (v6StepDKbB Qv))) :
    Poincare4DModern.Core.hP1A_v3 := by
  apply swRootWire_hP1A_v3_of_enriched_v3b_supply
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 sep hClear hHalfway hExtra
  obtain ⟨R, S2_r1, hGA_b, hGB_b, hGA_o, hGB_o, hCh, hDiam, hExact, hCresc, hTop, hPar⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalfway hExtra
  have hClearBase : P1AStage4Stage1Clear ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 :=
    (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear).1.1
  exact ⟨S2_r1, sub24Seal04_controlledInvariant_of_stage2_and_carrier (sep := sep)
    probe hClearBase R S2_r1 hGA_b hGB_b hGA_o hGB_o hCh hDiam hExact hCresc hTop hPar⟩

#print axioms sub24Seal05_convex_smul_scaled
#print axioms sub24Seal05_stage_with_topCaps_to_grope1
#print axioms sub24Seal05_diffeoPush_convexPatches_grope1
#print axioms sub24Seal05_hP1A_v3_of_enriched_parBranch_carrier_and_stagePaths

end Poincare4DModern.Core
