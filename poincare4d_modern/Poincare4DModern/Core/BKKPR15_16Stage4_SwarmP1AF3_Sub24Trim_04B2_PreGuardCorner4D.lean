import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04B_BoxAndGuardPrep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01B_PreStage1Round1Spheres4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_50_LocalPunctureOpenRoom4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_26_SelectiveBaseThinning4D

/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 04B2: Pre-Stage-1 Per-Corner Guard Data
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04B2_PreGuardCorner4D`)

Constructs the pre-Stage-1 per-corner Pass-2A guard bundle `Sub24TrimPreGuardData` (radial box
`B_box ⊆ B_out`, thickened convex quarter guard `S_w`, and thinning/radius bounds `(a_req, ρ_req, δ_cap)`),
and its upgrade `.toPass2AGuard` into `Sub24TrimPass2AGuard` for any Stage-1 handoff meeting those bounds.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section PreGuardCorner

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Pre-Stage-1 per-corner Pass-2A guard bundle (`Sub24TrimPreGuardData`), parameterized by plain sets
`(Z_bdry, sphCore, x_hit)` so elaboration is instant and completely independent of `S1`. -/
structure Sub24TrimPreGuardData
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (Z_bdry : Set M) (l : Qv.Q.S.κ) (sphCore : Set M) (x_hit : Euc 2) : Type where
  D_q : EmbeddedDisc2D
  hDq_sub : D_q.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16)
  hDq_car : ∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l →
    x.1 ∈ D_q.openImg ∧ ‖D_q.φ_inv x.1‖ ^ 2 ≤ 25 / 128
  hDq_eq : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
    discCoreMap4D (Qv.Q.S.whitney l) (D_q.φ u) =
      (Qv.Q.cornerChart l).chart.scaledEmbed (cdx24P2QuarterModel u)
  η_box : ℝ
  hη0 : 0 < η_box
  hη16 : cliffR0 + 2 * η_box ≤ 1 / 16
  d_l : ℝ
  hdl0 : 0 < d_l
  hdl32 : d_l ≤ 1 / 32
  r_nar : ℝ
  hrnar0 : 0 < r_nar
  a_req : ℝ
  ha_req : a_req < 1 / 2
  ρ_req : ℝ
  hρ_req : 0 < ρ_req
  δ_cap : Fin (SwarmV5.swarmS1Choice Qv l).g → ℝ
  hδ_cap : ∀ j, 0 < δ_cap j
  hBout_disj_static : Disjoint
    ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24TrimRadBoxOut η_box)
    (sub24BodyNeckObsWithoutCarrier Qv l ∪ Z_bdry)
  hBout_disj_sph : Disjoint
    ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24TrimRadBoxOut η_box)
    sphCore
  hBout_disj_forW : ∀ m : Qv.Q.S.κ, m ≠ l → Disjoint
    ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24TrimRadBoxOut η_box)
    (Set.range (Qv.Q.S.whitney m).core)
  hBout_disj_forCol : ∀ m : Qv.Q.S.κ, m ≠ l → Disjoint
    ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24TrimRadBoxOut η_box)
    (Set.range (Qv.Q.S.outerCollar m).collarMap)
  hSw_sub : Metric.cthickening d_l cdx24P2ConvexQuarterGuard ⊆ Metric.closedBall (0 : Euc 2) (1 / 2)
  hx_not_Sw : x_hit ∉ D_q.φ '' Metric.cthickening d_l cdx24P2ConvexQuarterGuard
  hPunc_part : ∀ j : Fin (SwarmV5.swarmS1Choice Qv l).g,
    Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap j) ⊆
      D_q.φ '' Metric.cthickening d_l cdx24P2ConvexQuarterGuard ∨
    Disjoint (Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap j))
      (D_q.φ '' Metric.cthickening d_l cdx24P2ConvexQuarterGuard)
  hPunc_out_disj : ∀ j : Fin (SwarmV5.swarmS1Choice Qv l).g,
    (SwarmV5.swarmS1Choice Qv l).u j ∉ D_q.φ '' cdx24P2ConvexQuarterGuard →
    Disjoint (Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap j))
      (D_q.φ '' Metric.cthickening d_l cdx24P2ConvexQuarterGuard)
  hNar_box : ∀ a ρ : ℝ, a_req ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_req →
    ∀ u : Euc 2, Metric.infDist u (D_q.φ '' Metric.cthickening d_l cdx24P2ConvexQuarterGuard) ≤ 2 * r_nar →
    ∀ v : Euc 2, ‖v‖ ≤ 3 / 2 →
      (Qv.Q.S.whitney l).extMap (preparedThinMap ρ a (euc2ProdToEuc4 (u, v))) ∈
        (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24TrimRadBox η_box
  hLoc_own : ∀ a ρ : ℝ, a_req ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_req →
    ∀ j : Fin (SwarmV5.swarmS1Choice Qv l).g, ∀ p : StandardHandle,
      ‖(p.1 : Euc 2) - (SwarmV5.swarmS1Choice Qv l).u j‖ ≤ δ_cap j →
      let y := (Qv.Q.S.whitney l).extMap (preparedThinMap ρ a (handleToEuc4 p))
      if (SwarmV5.swarmS1Choice Qv l).u j ∈ D_q.φ '' cdx24P2ConvexQuarterGuard then
        y ∈ (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24TrimRadBox η_box
      else
        y ∉ (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24TrimRadBoxOut η_box
  hOutside_clear : ∀ a ρ : ℝ, a_req ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_req → ρ ≤ 1 →
    ∀ u : Euc 2, ‖u‖ ≤ 1 → u ∉ D_q.φ '' Metric.cthickening d_l cdx24P2ConvexQuarterGuard →
    ∀ v : ClosedD2,
      (Qv.Q.S.whitney l).extMap (preparedThinMap ρ a (euc2ProdToEuc4 (u, v.1))) ∉
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 256)) ∪
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l

/-- Converts pre-Stage-1 guard data `PG` into `Sub24TrimPass2AGuard` for any `S1` meeting the bounds. -/
def Sub24TrimPreGuardData.toPass2AGuard
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {Z_bdry : Set M} {l : Qv.Q.S.κ} {sphCore : Set M} {x_hit : Euc 2}
    (PG : Sub24TrimPreGuardData Qv hLift Z_bdry l sphCore x_hit)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (ha : PG.a_req ≤ S1.B.a l) (hρ : (S1.ρ l).1 ≤ PG.ρ_req)
    (hδ : ∀ j, (S1.δ l).1 j ≤ PG.δ_cap j)
    (hPar_not_car : ∀ j : Fin (S1.C l).g, S1.isParTorus l j →
      (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∉ Qv.swarmClosedTorusCarrier l)
    (hFor_thin : ∀ m : Qv.Q.S.κ, m ≠ l →
      Disjoint (((Qv.Q.S.whitney m).extMap ∘ preparedThinMap (S1.ρ m).1 (S1.B.a m)) '' (handleToEuc4 '' Set.univ))
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24TrimRadBoxOut PG.η_box)) :
    Sub24TrimPass2AGuard Qv hLift S1 (1 / 256) Z_bdry l sphCore x_hit where
  D_body := PG.D_q
  hDsmall := PG.hDq_sub
  S_w := Metric.cthickening PG.d_l cdx24P2ConvexQuarterGuard
  hSw_cpt := cdx24P2_convexQuarterGuard_compact.cthickening
  hSw_ne := ⟨0, Metric.self_subset_cthickening _ ⟨by simp; norm_num, by simp, by simp; norm_num⟩⟩
  hSw_conv := cdx24P2_convexQuarterGuard_convex.cthickening PG.d_l
  hSw_sub := PG.hSw_sub
  hPunc_part := fun j => (PG.hPunc_part j).imp
    (fun h => (Metric.closedBall_subset_closedBall (hδ j)).trans h)
    (fun h => h.mono_left (Metric.closedBall_subset_closedBall (hδ j)))
  hPar_disj := fun j hPar => by
    have hnot : (S1.C l).u j ∉ PG.D_q.φ '' cdx24P2ConvexQuarterGuard := fun hm => by
      have hmem := (cdx24P2_narrowShell_core_contact_iff_convexGuard hLift l PG.D_q
        (fun x hx => (PG.hDq_car x hx).1) PG.hDq_eq (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩)).mpr hm
      rcases Set.mem_iUnion.mp hmem with ⟨m, z, hz, hEq⟩
      by_cases hml : m = l
      · subst hml
        exact hPar_not_car j hPar (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hEq⟩)
      · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hml)
          (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hEq⟩) ⟨SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩, rfl⟩
    exact (PG.hPunc_out_disj j hnot).mono_left (Metric.closedBall_subset_closedBall (hδ j))
  ε_r := PG.η_box
  y_lo := -PG.η_box
  y_hi := 1 / 256 + PG.η_box
  D_dir := Metric.closedBall sub24TrimDirE PG.η_box
  hε0 := PG.hη0
  hε16 := PG.hη16
  hylo := by linarith [PG.hη0]
  hyhi := by linarith [PG.hη0]
  hD_cl := Metric.isClosed_closedBall
  r_nar := PG.r_nar
  ε_box := 1 / 4
  hrnar0 := PG.hrnar0
  hεbox0 := by norm_num
  hNar_in_box := fun u hu v hv =>
    PG.hNar_box (S1.B.a l) (S1.ρ l).1 ha (S1.B.a_room l).2 (S1.ρ l).2.1 hρ u hu v (by linarith)
  hBout_disj_static := PG.hBout_disj_static
  hBout_disj_forRet := fun m hml =>
    (hFor_thin m hml).symm.mono_right (by rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨_, ⟨p, trivial, rfl⟩, rfl⟩)
  hBout_disj_loc := fun m j _ hnotSub => by
    by_cases hml : m = l
    · subst hml
      by_cases hjG : (S1.C m).u j ∈ PG.D_q.φ '' cdx24P2ConvexQuarterGuard
      · exfalso; apply hnotSub; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        have hloc := PG.hLoc_own (S1.B.a m) (S1.ρ m).1 ha (S1.B.a_room m).2 (S1.ρ m).2.1 hρ j p (hp.trans (hδ j))
        simp only [hjG, ↓reduceIte] at hloc; exact Or.inr hloc
      · rw [Set.disjoint_right]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hyB
        have hloc := PG.hLoc_own (S1.B.a m) (S1.ρ m).1 ha (S1.B.a_room m).2 (S1.ρ m).2.1 hρ j p (hp.trans (hδ j))
        simp only [hjG, ↓reduceIte] at hloc; exact hloc hyB
    · exact (hFor_thin m hml).symm.mono_right (by
        rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨_, ⟨p, trivial, rfl⟩, rfl⟩)
  hBout_disj_sph := PG.hBout_disj_sph
  hOutside_Bnar_clear := fun u hu _ hunot v =>
    PG.hOutside_clear (S1.B.a l) (S1.ρ l).1 ha (S1.B.a_room l).2 (S1.ρ l).2.1 hρ
      ((S1.ρ l).2.2.trans (S1.B.base l).ρmax_le) u hu hunot v
  hx_not_Bnar := PG.hx_not_Sw

set_option maxHeartbeats 1600000 in
/-- Unconditional construction of pre-Stage-1 guard data `Sub24TrimPreGuardData` at every corner `l`. -/
theorem sub24Trim_exists_preGuard_one
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (l : Qv.Q.S.κ) :
    Nonempty (Sub24TrimPreGuardData Qv hLift oc.toF3S2.clean.carrierUnion l
      (Set.range (sph₀ l).sphere.core) (sph₀ l).x_hit.1) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨D_q, hDq_sub, _, hDq_car, hDq_eq⟩ := hEx.body_quarter_chart l
  let S₀ : Set (Euc 2) := cdx24P2ConvexQuarterGuard
  let G₀ : Set (Euc 2) := D_q.φ '' S₀
  let K₀_mod : Set Euc4 := sub24CliffordRadBox cliffR0 0 (1 / 256) {sub24TrimDirE}
  let K₀_M : Set M := (Qv.Q.cornerChart l).chart.scaledEmbed '' K₀_mod
  have hContact : ∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ sub24NarrowClosedShellUnion Qv ↔ x.1 ∈ G₀ :=
    cdx24P2_narrowShell_core_contact_iff_convexGuard hLift l D_q (fun x hx => (hDq_car x hx).1) hDq_eq
  have hK0_eq : K₀_M = (Qv.Q.S.whitney l).core '' {x : ClosedD2 | x.1 ∈ G₀} := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      dsimp only [K₀_mod] at hz
      rw [sub24Trim_K0_model_eq_quarterGuard] at hz; rcases hz with ⟨u, hu, rfl⟩
      have hu2 : ‖u‖ < 2 := by nlinarith [hu.1, norm_nonneg u]
      have hφ_in : D_q.φ u ∈ Metric.ball (0 : Euc 2) (7 / 16) :=
        hDq_sub (by rw [← D_q.maps_to]; exact ⟨u, mem_ball_zero_iff.mpr hu2, rfl⟩)
      let x : ClosedD2 := ⟨D_q.φ u, mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hφ_in])⟩
      refine ⟨x, ⟨u, hu, rfl⟩, ?_⟩
      exact (discCoreMap4D_eq_core _ x).symm.trans (hDq_eq u (mem_ball_zero_iff.mpr hu2))
    · rintro ⟨x, ⟨u, hu, hux⟩, rfl⟩
      have hu2 : ‖u‖ < 2 := by nlinarith [hu.1, norm_nonneg u]
      refine ⟨cdx24P2QuarterModel u, by dsimp only [K₀_mod]; rw [sub24Trim_K0_model_eq_quarterGuard]; exact ⟨u, hu, rfl⟩, ?_⟩
      exact (hDq_eq u (mem_ball_zero_iff.mpr hu2)).symm.trans (by rw [hux]; exact discCoreMap4D_eq_core _ x)
  have hK0_sub_car : K₀_M ⊆ Qv.swarmClosedTorusCarrier l := by
    rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
    exact Set.image_mono fun _ hz => hz.1
  have hK0_sub_shell : K₀_M ⊆ (Qv.Q.cornerChart l).chart.scaledEmbed '' s24cModelParTorusShell := by
    rintro _ ⟨z, hz, rfl⟩
    dsimp only [K₀_mod] at hz
    rw [sub24Trim_K0_model_eq_quarterGuard] at hz; rcases hz with ⟨u, hu, rfl⟩
    exact ⟨cdx24P2QuarterModel u, (cdx24P2_quarterGuard_mem_narrowShell hu).1, rfl⟩
  let Cl := SwarmV5.swarmS1Choice Qv l
  let Z_punc : Set M := (Qv.Q.S.whitney l).core ''
    {x : ClosedD2 | ∃ j : Fin Cl.g, x.1 = Cl.u j ∧ x.1 ∉ G₀}
  have hZpunc_cl : IsClosed Z_punc := by
    have hfin : {x : ClosedD2 | ∃ j : Fin Cl.g, x.1 = Cl.u j ∧ x.1 ∉ G₀}.Finite := by
      refine ((Set.finite_range Cl.u).preimage (Subtype.val_injective.injOn)).subset ?_
      rintro x ⟨j, hj, _⟩; exact ⟨j, hj.symm⟩
    exact (hfin.image _).isClosed
  let Z_forW : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, Set.range (Qv.Q.S.whitney m.1).core
  have hZforW_cl : IsClosed Z_forW :=
    ((Qv.Q.S.whitney_lf.comp_injective Subtype.val_injective).subset fun m => by
      rintro _ ⟨x, rfl⟩; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩).isClosed_iUnion fun m =>
      (isCompact_range (Qv.Q.S.whitney m.1).core.continuous).isClosed
  let Z_forCol : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, Set.range (Qv.Q.S.outerCollar m.1).collarMap
  have hZforCol_cl : IsClosed Z_forCol := by
    have : CompactSpace outerCollarAnnulus :=
      isCompact_iff_compactSpace.mp (isClosed_le continuous_const
        (continuous_subtype_val.comp continuous_fst).norm).isCompact
    refine (Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m => ?_
    have hcm : Continuous (Qv.Q.S.outerCollar m.1).collarMap := by
      have hEq : (Qv.Q.S.outerCollar m.1).collarMap = fun p => Qv.Q.collarExt m.1 (handleToEuc4 p.1) :=
        funext fun p => (Qv.Q.collarExt_eq m.1 p).symm
      rw [hEq]; exact (Qv.Q.collarExt_smooth m.1).continuousOn.comp_continuous
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) (Qv.Q.collarDomain_contains m.1)
    exact (isCompact_range hcm).isClosed
  let Z_avoid : Set M :=
    (sub24BodyNeckObsWithoutCarrier Qv l ∪ oc.toF3S2.clean.carrierUnion) ∪
      Set.range (sph₀ l).sphere.core ∪ Z_forW ∪ Z_forCol ∪ Z_punc
  have hZavoid_cl : IsClosed Z_avoid :=
    ((((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hEx.toFull.cornerChart_lf l).union
      oc.toF3S2.carrierUnion_closed).union (isCompact_range (sph₀ l).sphere.core.continuous).isClosed).union
      hZforW_cl).union hZforCol_cl |>.union hZpunc_cl
  have hK0_disj_Z : Disjoint K₀_M Z_avoid := by
    rw [Set.disjoint_left]; rintro y hy (((((hStat | hCar) | hSph) | hFW) | hFC) | hP)
    · rw [hK0_eq] at hy; rcases hy with ⟨x, ⟨u, hu, hux⟩, rfl⟩
      have hu2 : ‖u‖ < 2 := by nlinarith [hu.1, norm_nonneg u]
      have hxlt : ‖(x : Euc 2)‖ < 1 := by
        have h : x.1 ∈ Metric.ball (0 : Euc 2) (7 / 16) :=
          hDq_sub (by rw [← D_q.maps_to]; exact ⟨u, mem_ball_zero_iff.mpr hu2, hux⟩)
        linarith [mem_ball_zero_iff.mp h]
      exact Set.disjoint_left.mp (sub24_bodyNeckObsWithoutCarrier_disj_whitney_open Qv hLift l) ⟨x, hxlt, rfl⟩ hStat
    · rw [hK0_eq] at hy; rcases hy with ⟨x, _, rfl⟩
      rcases Set.mem_iUnion.mp hCar with ⟨m, hA | hB⟩
      · exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_disj_whitney m l) hA ⟨x, rfl⟩
      · exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_disj_whitney m l) hB ⟨x, rfl⟩
    · exact Set.disjoint_left.mp ((sph₀ l).clear_parTorusShell l) hSph (hK0_sub_shell hy)
    · rcases Set.mem_iUnion.mp hFW with ⟨m, hm⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear l m.1 (Ne.symm m.2))
        (hK0_sub_car hy) hm
    · rcases Set.mem_iUnion.mp hFC with ⟨m, hm⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear l m.1) (hK0_sub_car hy) hm
    · rcases hP with ⟨x', ⟨j, _, hx'not⟩, hEq⟩
      have hK0_y := hK0_sub_car hy
      rw [hK0_eq] at hy; rcases hy with ⟨x, hxG, hEq2⟩
      have hne : (l, x) ≠ (l, x') := fun h => hx'not ((congrArg Subtype.val (congrArg Prod.snd h)) ▸ hxG)
      exact sub24Prot_no_real_dp_in_torusCarrier hEx hne (hEq2.trans hEq.symm) l (hEq2 ▸ hK0_y)
  obtain ⟨η_box, hη0, hη16, hBout_disj, hK0_int⟩ :=
    sub24Trim_exists_radBox_avoid_closed (Qv.Q.cornerChart l).chart (Qv.Q.cornerChart l).scale_four
      hZavoid_cl hK0_disj_Z
  let B_box : Set M := (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24TrimRadBox η_box
  let B_out : Set M := (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24TrimRadBoxOut η_box
  have hBout_cl : IsClosed B_out := by
    have hlam3 : (cliffR0 + 2 * η_box) / cliffR0 ≤ 3 := by
      rw [div_le_iff₀ cliffR0_pos]
      have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
      have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith [cliffR0_pos]
      linarith
    have hrm4 : (cliffR0 + 2 * η_box) / cliffR0 * (cliffR0 + η_box) ≤ 1 / 4 := by
      have : cliffR0 + η_box ≤ 1 / 16 := by linarith
      nlinarith [cliffR0_pos]
    exact ((isCompact_sub24CliffordRadBox (by positivity [cliffR0_pos, hη0]) hrm4
      Metric.isClosed_closedBall).image_of_continuousOn
      (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
        fun _ hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (sub24_cliffordRadBox_subset_ball2 (by positivity [cliffR0_pos, hη0]) hrm4 hz)))).isClosed
  -- Shrink `d_l > 0` for `S_w := cthickening d_l S₀`: avoids `x_hit`, avoids `u j ∉ G₀`, maps into `interior B_box`!
  let Z_2d : Set (Euc 2) := {(sph₀ l).x_hit.1} ∪ (Set.range Cl.u \ G₀)
  have hZ2d_fin : Z_2d.Finite := (Set.finite_singleton _).union ((Set.finite_range Cl.u).subset Set.sdiff_subset)
  let W_u : Set (Euc 2) := Metric.ball (0 : Euc 2) 1 ∩ D_q.φ ⁻¹' Z_2dᶜ ∩
    (discCoreMap4D (Qv.Q.S.whitney l) ∘ D_q.φ) ⁻¹' interior B_box
  have hDc_cont : Continuous (discCoreMap4D (Qv.Q.S.whitney l)) :=
    (Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hWu_open : IsOpen W_u := by
    have h1 : IsOpen (Metric.ball (0 : Euc 2) 1 ∩ D_q.φ ⁻¹' Z_2dᶜ) :=
      (D_q.cd_φ.continuousOn.mono (Metric.ball_subset_ball (by norm_num))).isOpen_inter_preimage
        Metric.isOpen_ball hZ2d_fin.isClosed.isOpen_compl
    have h2 : IsOpen (Metric.ball (0 : Euc 2) 1 ∩ (discCoreMap4D (Qv.Q.S.whitney l) ∘ D_q.φ) ⁻¹' interior B_box) :=
      (hDc_cont.comp_continuousOn (D_q.cd_φ.continuousOn.mono (Metric.ball_subset_ball (by norm_num)))).isOpen_inter_preimage
        Metric.isOpen_ball isOpen_interior
    have hEq : W_u = (Metric.ball (0 : Euc 2) 1 ∩ D_q.φ ⁻¹' Z_2dᶜ) ∩
        (Metric.ball (0 : Euc 2) 1 ∩ (discCoreMap4D (Qv.Q.S.whitney l) ∘ D_q.φ) ⁻¹' interior B_box) := by
      ext u; simp [W_u]; tauto
    rw [hEq]; exact h1.inter h2
  have hS0_Wu : S₀ ⊆ W_u := fun u hu => by
    have hu1 : ‖u‖ < 1 := by nlinarith [hu.1, norm_nonneg u]
    refine ⟨⟨mem_ball_zero_iff.mpr hu1, ?_⟩, ?_⟩
    · rintro (hx | ⟨_, hnot⟩)
      · exact (sph₀ l).x_hit_not_mem_narrowShell ((hContact (sph₀ l).x_hit).mpr ⟨u, hu, Set.mem_singleton_iff.mp hx⟩)
      · exact hnot ⟨u, hu, rfl⟩
    · change discCoreMap4D (Qv.Q.S.whitney l) (D_q.φ u) ∈ interior B_box
      rw [hDq_eq u (mem_ball_zero_iff.mpr (by linarith))]
      exact hK0_int ⟨cdx24P2QuarterModel u, by rw [sub24Trim_K0_model_eq_quarterGuard]; exact ⟨u, hu, rfl⟩, rfl⟩
  obtain ⟨d₀, hd₀, hS0_th⟩ := cdx24P2_convexQuarterGuard_compact.exists_thickening_subset_open hWu_open hS0_Wu
  let d_l : ℝ := min (d₀ / 2) (1 / 32)
  have hdl0 : 0 < d_l := lt_min (half_pos hd₀) (by norm_num)
  have hdl32 : d_l ≤ 1 / 32 := min_le_right _ _
  have hSw_Wu : Metric.cthickening d_l S₀ ⊆ W_u :=
    (Metric.cthickening_subset_thickening' hd₀ ((min_le_left _ _).trans_lt (half_lt_self hd₀)) S₀).trans hS0_th
  have hSw_sub : Metric.cthickening d_l S₀ ⊆ Metric.closedBall (0 : Euc 2) (1 / 2) := by
    intro x hx
    rw [cdx24P2_convexQuarterGuard_compact.cthickening_eq_biUnion_closedBall hdl0.le] at hx
    rcases Set.mem_iUnion₂.mp hx with ⟨u, hu, hxu⟩
    have hu' : ‖u‖ ≤ 15 / 32 := by nlinarith [hu.1, norm_nonneg u]
    have htri := norm_add_le (x - u) u; rw [sub_add_cancel] at htri
    rw [mem_closedBall_zero_iff]
    linarith [show ‖x - u‖ ≤ d_l from by simpa [Metric.mem_closedBall, dist_eq_norm] using hxu]
  have hSw_b2 : Metric.cthickening d_l S₀ ⊆ Metric.ball (0 : Euc 2) 2 :=
    fun _ hx => Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 2) (hSw_sub hx)
  let G_w : Set (Euc 2) := D_q.φ '' Metric.cthickening d_l S₀
  let U_l : Set (Euc 2) := D_q.φ '' Metric.thickening d_l S₀
  have hGw_cpt : IsCompact G_w :=
    cdx24P2_convexQuarterGuard_compact.cthickening.image_of_continuousOn (D_q.cd_φ.continuousOn.mono hSw_b2)
  have hGw_sub716 : G_w ⊆ Metric.ball (0 : Euc 2) (7 / 16) := by
    refine (Set.image_mono hSw_b2).trans ?_; rw [D_q.maps_to]; exact hDq_sub
  have hUl_open : IsOpen U_l := by
    have hEq : U_l = D_q.openImg ∩ D_q.φ_inv ⁻¹' Metric.thickening d_l S₀ := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩
        have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := hSw_b2 (Metric.thickening_subset_cthickening _ _ hu)
        exact ⟨by rw [← D_q.maps_to]; exact ⟨u, hu2, rfl⟩, by rw [Set.mem_preimage, D_q.left_inv u hu2]; exact hu⟩
      · rintro ⟨hy, hy'⟩; exact ⟨D_q.φ_inv y, hy', D_q.right_inv y hy⟩
    rw [hEq]; exact D_q.cd_inv.continuousOn.isOpen_inter_preimage D_q.isOpen_img Metric.isOpen_thickening
  have hG0_Ul : G₀ ⊆ U_l := Set.image_mono (Metric.self_subset_thickening hdl0 _)
  have hUl_Gw : U_l ⊆ G_w := Set.image_mono (Metric.thickening_subset_cthickening _ _)
  -- Puncture partition radii `δ_part j`:
  have hδp_ex (j : Fin Cl.g) : ∃ δ > 0,
      if Cl.u j ∈ G₀ then Metric.closedBall (Cl.u j) δ ⊆ U_l
      else Disjoint (Metric.closedBall (Cl.u j) δ) G_w := by
    by_cases hj : Cl.u j ∈ G₀
    · obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.mp hUl_open _ (hG0_Ul hj)
      exact ⟨e / 2, half_pos he, by simp only [hj, ↓reduceIte]; exact (Metric.closedBall_subset_ball (half_lt_self he)).trans hs⟩
    · have hnotGw : Cl.u j ∉ G_w := by
        rintro ⟨u, hu, he⟩; exact (hSw_Wu hu).1.2 (Or.inr ⟨⟨j, he.symm⟩, by rwa [← he] at hj⟩)
      obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.mp hGw_cpt.isClosed.isOpen_compl _ hnotGw
      exact ⟨e / 2, half_pos he, by simp only [hj, ↓reduceIte]; exact Set.disjoint_left.mpr fun y hy hG => hs (Metric.closedBall_subset_ball (half_lt_self he) hy) hG⟩
  choose δ_part hδp0 hδp_spec using hδp_ex
  -- Box room `r_nar, ρ_box` around `G_w × {0}` inside `ball 0 (7/16) × Euc 2` mapping into `interior B_box`:
  let g4 : Euc 2 × Euc 2 → M := (Qv.Q.S.whitney l).extMap ∘ euc2ProdToEuc4
  have hg4_cont : Continuous g4 := (Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous
  let W_box : Set (Euc 2 × Euc 2) := (Metric.ball (0 : Euc 2) (7 / 16) ×ˢ Set.univ) ∩ g4 ⁻¹' interior B_box
  have hWbox_open : IsOpen W_box :=
    (Metric.isOpen_ball.prod isOpen_univ).inter (isOpen_interior.preimage hg4_cont)
  have hGw0_Wbox : (G_w ×ˢ {(0 : Euc 2)}) ⊆ W_box := by
    rintro ⟨y, v⟩ ⟨⟨u, hu, rfl⟩, hv⟩
    simp only [Set.mem_singleton_iff] at hv; subst hv
    exact ⟨⟨hGw_sub716 ⟨u, hu, rfl⟩, trivial⟩, (hSw_Wu hu).2⟩
  obtain ⟨δ_b, hδb0, hδb_sub⟩ := (hGw_cpt.prod isCompact_singleton).exists_thickening_subset_open hWbox_open hGw0_Wbox
  let r_nar : ℝ := δ_b / 4
  let ρ_box : ℝ := δ_b / 4
  -- Open room for own `.localFill` puncture balls via `cdx24P2_exists_localPuncture_open_room`:
  let O_loc (j : Fin Cl.g) : Set M := if Cl.u j ∈ G₀ then interior B_box else B_outᶜ
  have hOloc_open : ∀ j, IsOpen (O_loc j) := fun j => by
    by_cases hj : Cl.u j ∈ G₀ <;> simp [O_loc, hj, isOpen_interior, hBout_cl.isOpen_compl]
  have hOloc_ctr : ∀ j, (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∈ O_loc j := fun j => by
    dsimp only [O_loc]; split_ifs with hj
    · exact hK0_int (by change _ ∈ K₀_M; rw [hK0_eq]; exact ⟨SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩, hj, rfl⟩)
    · exact fun hB => Set.disjoint_left.mp hBout_disj hB (Or.inr ⟨SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩, ⟨j, rfl, hj⟩, rfl⟩)
  obtain ⟨a_loc, ρ_loc, δ_loc, haloc_lt, hρloc0, hδloc_spec, hLoc_av⟩ :=
    cdx24P2_exists_localPuncture_open_room l O_loc hOloc_open hOloc_ctr
  -- Thinning bounds `(a_out, ρ_out)` for `hOutside_clear` on `A_out := Subtype.val ⁻¹' U_lᶜ`:
  let Z_own : Set M := sub24NarrowClosedShellUnionC Qv (1 / 256) ∪
    ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  have hZown_cl : IsClosed Z_own :=
    (sub24_narrowClosedShellUnionC_isClosed Qv (1 / 256) hEx.toFull.cornerChart_lf).union
      (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  have hZown_core : Disjoint ((Qv.Q.S.whitney l).core '' (Subtype.val ⁻¹' U_lᶜ)) Z_own := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ (hNar | hNS)
    · exact hx (hG0_Ul ((hContact x).mp hNar))
    · have hq : (Qv.Q.S.whitney l).core x = Qv.Q.q l := by
        by_contra hne; exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).2 l x hne hNS
      have hq_nar : Qv.Q.q l ∈ sub24NarrowClosedShellUnion Qv := by
        obtain ⟨_, _, hq_eq, _⟩ := Qv.Q.body_transverse l
        refine Set.mem_iUnion.mpr ⟨l, cdx24P2QuarterModel 0,
          cdx24P2_quarterGuard_mem_narrowShell ⟨by simp; norm_num, by simp, by simp; norm_num⟩, ?_⟩
        rw [hq_eq]; congr 1; ext i; fin_cases i <;> simp [cdx24P2QuarterModel, DiffTop.cliffordParam]
      exact hx (hG0_Ul ((hContact x).mp (hq.symm ▸ hq_nar)))
  have hZown_col : Disjoint (Set.range (Qv.Q.S.outerCollar l).collarMap) Z_own := by
    rw [Set.disjoint_right]; rintro y (hNar | hNS) hCol
    · rcases Set.mem_iUnion.mp hNar with ⟨m, z, hz, rfl⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m l)
        (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, rfl⟩) hCol
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hNeck | hSlab⟩
      · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m l)
          (sub24_exactNeck_subset_carrier Qv hLift m hNeck) hCol
      · rcases hSlab with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        have hEq : (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p) =
            ((Qv.Q.transverseSurface m).capB ((0 : Fin 1).cast (Qv.Q.genus_one m).symm)).framing p :=
          (Qv.capB_matches_model_collar m p hp.1).symm
        rw [hEq] at hCol
        exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear m l)
          (Or.inr (Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one m).symm, ⟨p, rfl⟩⟩)) hCol
  obtain ⟨a_out, ρ_out, haout_lt, hρout0, hOut_av⟩ :=
    cdx24P2_exists_band_and_thin_avoids_on_closed Qv l (hUl_open.isClosed_compl.preimage continuous_subtype_val)
      hZown_cl hZown_core hZown_col
  refine ⟨{
    D_q := D_q, hDq_sub := hDq_sub, hDq_car := hDq_car, hDq_eq := hDq_eq
    η_box := η_box, hη0 := hη0, hη16 := hη16, d_l := d_l, hdl0 := hdl0, hdl32 := hdl32
    r_nar := r_nar, hrnar0 := by positivity
    a_req := max (max a_loc a_out) (7 / 16)
    ha_req := max_lt (max_lt haloc_lt haout_lt) (by norm_num)
    ρ_req := min (min ρ_loc ρ_out) ρ_box
    hρ_req := lt_min (lt_min hρloc0 hρout0) (by positivity)
    δ_cap := fun j => min (δ_part j) (δ_loc j)
    hδ_cap := fun j => lt_min (hδp0 j) (hδloc_spec j).1
    hBout_disj_static := hBout_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h))))
    hBout_disj_sph := hBout_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h))))
    hBout_disj_forW := fun m hml => hBout_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, h⟩))))
    hBout_disj_forCol := fun m hml => hBout_disj.mono_right (fun _ h => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, h⟩)))
    hSw_sub := hSw_sub
    hx_not_Sw := by rintro ⟨u, hu, he⟩; exact (hSw_Wu hu).1.2 (Or.inl (Set.mem_singleton_iff.mpr he))
    hPunc_part := fun j => by
      have h := hδp_spec j; by_cases hj : Cl.u j ∈ G₀
      · simp only [hj, ↓reduceIte] at h
        exact Or.inl ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans (h.trans hUl_Gw))
      · simp only [hj, ↓reduceIte] at h
        exact Or.inr (h.mono_left (Metric.closedBall_subset_closedBall (min_le_left _ _)))
    hPunc_out_disj := fun j hj => by
      have h := hδp_spec j; change Cl.u j ∉ G₀ at hj; simp only [hj, ↓reduceIte] at h
      exact h.mono_left (Metric.closedBall_subset_closedBall (min_le_left _ _))
    hNar_box := fun a ρ ha ha1 hρ0 hρle u hu v hv => by
      have hne_Gw : G_w.Nonempty := ⟨D_q.φ 0, ⟨0, Metric.self_subset_cthickening _ ⟨by simp; norm_num, by simp, by simp; norm_num⟩, rfl⟩⟩
      obtain ⟨u₀, hu₀, hdu⟩ := hGw_cpt.exists_infDist_eq_dist hne_Gw u
      have hu_th : (u, ρ • v) ∈ Metric.thickening δ_b (G_w ×ˢ {(0 : Euc 2)}) := by
        refine Metric.mem_thickening_iff.mpr ⟨(u₀, 0), ⟨hu₀, rfl⟩, ?_⟩
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by rw [← hdu]; dsimp only [r_nar] at hu; linarith, ?_⟩
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρ0.le]
        have hρb : ρ ≤ δ_b / 4 := hρle.trans (min_le_right _ _)
        nlinarith [hδb0]
      have hmem := hδb_sub hu_th
      have hu_lt_a : ‖u‖ < a := lt_of_lt_of_le (mem_ball_zero_iff.mp hmem.1.1) ((le_max_right _ _).trans ha)
      rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)]
      exact interior_subset hmem.2
    hLoc_own := fun a ρ ha ha1 hρ0 hρle j p hp => by
      have h := hLoc_av a ρ ((le_max_left _ _).trans ((le_max_left _ _).trans ha)) ha1 hρ0
        (hρle.trans ((min_le_left _ _).trans (min_le_left _ _))) j p (hp.trans (min_le_right _ _))
      dsimp only [O_loc, Cl, G₀, S₀] at h; split_ifs with hj
      · simp only [hj, ↓reduceIte] at h; exact interior_subset h
      · simp only [hj, ↓reduceIte] at h; exact h
    hOutside_clear := fun a ρ ha ha1 hρ0 hρle hρ1 u hu hunot v hmem => by
      have hdisj := hOut_av a ρ ((le_max_right _ _).trans ((le_max_left _ _).trans ha)) ha1 hρ0
        (hρle.trans ((min_le_left _ _).trans (min_le_right _ _))) hρ1
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu⟩, v)
      have hp_notU : p.1 ∈ Subtype.val ⁻¹' U_lᶜ := fun hU => hunot (hUl_Gw hU)
      exact Set.disjoint_left.mp hdisj ⟨handleToEuc4 p, ⟨p, hp_notU, rfl⟩, rfl⟩
        (hmem.imp (fun h => Set.mem_iUnion.mpr ⟨l, h⟩) (fun h => Set.mem_iUnion.mpr ⟨l, h⟩))
  }⟩

end PreGuardCorner

#print axioms Sub24TrimPreGuardData.toPass2AGuard
#print axioms sub24Trim_exists_preGuard_one

end Poincare4DModern.Core
