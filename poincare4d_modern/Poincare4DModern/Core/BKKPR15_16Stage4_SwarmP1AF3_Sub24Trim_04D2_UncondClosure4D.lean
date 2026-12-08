import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_01A_Slot1Audit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_03D_ThreePassToExactSep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04B2_PreGuardCorner4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04D1_ProtectedTwoShellHandoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_61_SelectedRadialClassifier4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_37_PreSphereSelectedThinning4D

/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 04D2: Unconditional `Sub2.4` Witness Closure
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04D2_UncondClosure4D`)

Assembles:
1. Pre-Stage-1 contraction spheres (`Sub24Prot_01B.sub24Prot_exists_preSpheres_all`),
2. Pre-Stage-1 per-corner radial boxes & convex quarter guards (`Sub24Trim_04B2.sub24Trim_exists_preGuard_one`),
3. Localized Pass-1 radial classifier rooms (`Cdx24P2_61.cdx24P2_exists_radialClassifier_rooms`),
4. Protected two-shell V3 ClosedLoc Stage-1 handoff (`Sub24Trim_04D1`),
5. Stage-0 + Step-B raw family (`Sub24_03A2` + `S24C_03B2`),
6. Three-pass exact separation (`Sub24Trim_03D.sub24Trim_threePass_rawFamily_to_exact_sep`) at
   `c_in = 1 / 512`, `c_out = 1 / 256`

to prove **`sub24Trim_exists_stage1_and_sep_uncond : Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred`**
UNCONDITIONALLY (`k = 0`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section UncondSub24Closure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma sub24Trim_stage1ClearV3_closedLoc_mono_eps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε₁ ε₂ : SwarmV5.SwarmV4CapLabel Qv → ℝ} (hle : ∀ i, ε₁ i ≤ ε₂ i)
    {Z : Set M} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (h : V0Stage1ClearV3_ClosedLoc ε₁ Z S1) :
    V0Stage1ClearV3_ClosedLoc ε₂ Z S1 :=
  ⟨⟨⟨fun x => let hx := h.1.1.1 x
      ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1.trans_le (hle _), hx.2.2.2.2.trans_le (hle _)⟩,
     h.1.1.2⟩, h.1.2⟩, h.2⟩

private lemma sub24Trim_bout_isCompact_and_sub_imgBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) {η_box : ℝ}
    (hη0 : 0 < η_box) (hη16 : cliffR0 + 2 * η_box ≤ 1 / 16) :
    IsCompact ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24TrimRadBoxOut η_box) ∧
    (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24TrimRadBoxOut η_box ⊆
      (Qv.Q.cornerChart l).chart.imgBall := by
  have hlam3 : (cliffR0 + 2 * η_box) / cliffR0 ≤ 3 := by
    rw [div_le_iff₀ cliffR0_pos]
    have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
    have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith [cliffR0_pos]
    linarith
  have hrm4 : (cliffR0 + 2 * η_box) / cliffR0 * (cliffR0 + η_box) ≤ 1 / 4 := by
    have : cliffR0 + η_box ≤ 1 / 16 := by linarith
    nlinarith [cliffR0_pos]
  have hsub4 : sub24TrimRadBoxOut η_box ⊆ Metric.closedBall (0 : Euc4) 4 := fun _ hz =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (sub24_cliffordRadBox_subset_ball2 (by positivity [cliffR0_pos, hη0]) hrm4 hz))
  refine ⟨(isCompact_sub24CliffordRadBox (by positivity [cliffR0_pos, hη0]) hrm4 Metric.isClosed_closedBall).image_of_continuousOn
      (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono hsub4),
    (Set.image_mono hsub4).trans ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le)⟩

set_option maxHeartbeats 2400000 in
/-- **UNCONDITIONAL CONSTRUCTED-WITNESS CLOSURE OF FRONTIER #3 `Sub2.4` (`k = 0`)**:
For every Stage-3 prepared output with `Sub24ProtStage3Extra` (already unconditionally supplied from
closed Frontier #2 by `Sub24Prot_01A.sub24Prot_exists_v5_and_extraBodyDisc`), constructs ONE
protected two-shell Stage-1 handoff `S1` satisfying `V0Stage1ClearV3_ClosedLoc` together with
**LITERAL** `Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)` (full all-parameter
`V0ValidCapBV2.hCoreDisjPar`)! -/
theorem sub24Trim_exists_stage1_and_sep_uncond :
    Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx oc probe ε hε hεA
  classical
  have hFull := hEx.toFull
  -- Step 1: Pre-Stage-1 contraction spheres, native slab-fill threshold `ε₀`, and per-corner guards `PG l`.
  obtain ⟨sph₀⟩ := sub24Prot_exists_preSpheres_all Qv hLift hFull oc
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε' : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i => min (ε i) (ε₀ i)
  have hε' : ∀ i, 0 < ε' i ∧ ε' i ≤ 1 / 4 := fun i =>
    ⟨lt_min (hε i).1 (hε₀ i).1, (min_le_left _ _).trans (hε i).2⟩
  have hε'le : ∀ i, ε' i ≤ ε i := fun i => min_le_left _ _
  have hε'le0 : ∀ i, ε' i ≤ ε₀ i := fun i => min_le_right _ _
  have hε'A : ∀ l, ε' ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l =>
    (min_le_left _ _).trans (hεA l)
  let PG (l : Qv.Q.S.κ) : Sub24TrimPreGuardData Qv hLift oc.toF3S2.clean.carrierUnion l
      (Set.range (sph₀ l).sphere.core) (sph₀ l).x_hit.1 :=
    Classical.choice (sub24Trim_exists_preGuard_one Qv hLift hEx oc sph₀ l)
  -- Step 2: Pre-Stage-1 thinning / radius requirements for Pass 1 (`aL, ρL, δL`), spheres (`aB, ρB`), and foreign `B_out` (`aF, ρF`).
  let Z : Set M := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  have hZ_cl : IsClosed Z :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆ Z := Set.subset_union_left.trans Set.subset_union_left
  have hProbe_sub : probe.Z_probe ⊆ Z := Set.subset_union_right.trans Set.subset_union_left
  have hCresc_sub : extra05E_crescentUnion Qv ⊆ Z := Set.subset_union_right
  have hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z := fun k =>
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right (extra05E_crescentUnion_disj_whitney Qv hLift k)
  have hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z := fun k =>
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right (extra05E_crescentUnion_disj_collar Qv hLift k)
  obtain ⟨O_rad, hOrad_open, hOrad_ctr, hOrad_class⟩ := cdx24P2_exists_radialClassifier_rooms hEx
    oc.toF3S2.clean.carrierUnion oc.toF3S2.carrierUnion_closed (fun k => (hZ_whit k).mono_right hCar_sub)
  have hRoom (k : Qv.Q.S.κ) := cdx24P2_exists_localPuncture_open_room k
    (fun j => O_rad ⟨k, j⟩) (fun j => hOrad_open ⟨k, j⟩) (fun j => hOrad_ctr ⟨k, j⟩)
  choose aL ρL δL haL hρL hδL hAvL using hRoom
  have hB (k : Qv.Q.S.κ) := cdx24P2_preSphere_selected_base_bounds hFull sph₀ k
  choose aB ρB haB hρB hBaseSph using hB
  let Z_for (m : Qv.Q.S.κ) : Set M :=
    ⋃ l : {l : Qv.Q.S.κ // l ≠ m}, (Qv.Q.cornerChart l.1).chart.scaledEmbed '' sub24TrimRadBoxOut (PG l.1).η_box
  have hZfor_cl : ∀ m, IsClosed (Z_for m) := fun m =>
    ((hFull.cornerChart_lf.comp_injective Subtype.val_injective).subset fun l =>
      (sub24Trim_bout_isCompact_and_sub_imgBall Qv l.1 (PG l.1).hη0 (PG l.1).hη16).2).isClosed_iUnion fun l =>
        (sub24Trim_bout_isCompact_and_sub_imgBall Qv l.1 (PG l.1).hη0 (PG l.1).hη16).1.isClosed
  have hZfor_whit : ∀ m, Disjoint (Set.range (Qv.Q.S.whitney m).core) (Z_for m) := fun m =>
    disjoint_iUnion_right.mpr fun l => ((PG l.1).hBout_disj_forW m l.2.symm).symm
  have hZfor_col : ∀ m, Disjoint (Set.range (Qv.Q.S.outerCollar m).collarMap) (Z_for m) := fun m =>
    disjoint_iUnion_right.mpr fun l => ((PG l.1).hBout_disj_forCol m l.2.symm).symm
  have hForThin (m : Qv.Q.S.κ) := cdx24P2_exists_band_and_thin_avoids_on_closed Qv m
    (A := Set.univ) isClosed_univ (hZfor_cl m) (by simpa only [Set.image_univ] using hZfor_whit m) (hZfor_col m)
  choose aF ρF haF hρF hAvFor using hForThin
  -- Step 3: Build the protected two-shell V3 ClosedLoc Stage-1 handoff `S1`!
  let a_req (k : Qv.Q.S.κ) : ℝ := max (max (PG k).a_req (aL k)) (max (aB k) (aF k))
  let ρ_req (k : Qv.Q.S.κ) : ℝ := min (min (PG k).ρ_req (ρL k)) (min (ρB k) (ρF k))
  let δ_cap (k : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv k).g) : ℝ := min ((PG k).δ_cap j) (δL k j)
  obtain ⟨S1, hClear', ha_ge, hρ_le, hδ_le, hTorSph, hFirstHalf, hSecondHalf, hOuter256, hParNotCar⟩ :=
    sub24Trim_stage1_twoShell_closedLoc_withBounds η_fill Qv hLift hEx oc sph₀
      δ_cap (fun k j => lt_min ((PG k).hδ_cap j) (hδL k j).1)
      ε' (fun i => (hε' i).1)
      a_req ρ_req
      (fun k => max_lt (max_lt (PG k).ha_req (haL k)) (max_lt (haB k) (haF k)))
      (fun k => lt_min (lt_min (PG k).hρ_req (hρL k)) (lt_min (hρB k) (hρF k)))
      Z hZ_cl hZ_whit hZ_col
  have hρ1 (k : Qv.Q.S.κ) : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
  -- Step 4: Upgrade pre-Stage-1 spheres `sph₀ m` to `S24CRound1SphereOne Qv hLift S1 m ∅` + `hSph_forCar`.
  have hBasesSph (k : Qv.Q.S.κ) := hBaseSph k (S1.B.a k) (S1.ρ k).1
    ((le_max_left _ _).trans ((le_max_right _ _).trans (ha_ge k))) (S1.B.a_room k).2
    (S1.ρ k).2.1 ((hρ_le k).trans ((min_le_right _ _).trans (min_le_left _ _))) (hρ1 k)
  let sph (m : Qv.Q.S.κ) : S24CRound1SphereOne Qv hLift S1 m ∅ :=
    (sph₀ m).toRound1SphereOne S1 (fun k j => hTorSph k j m)
      (fun k hmk => Set.disjoint_right.mpr (by
        rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hm; exact (hBasesSph k).2 p m hmk hm))
      (fun k j _ => Set.disjoint_right.mpr (by
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hm
        exact (hBasesSph k).1 p ⟨j, hp.trans ((S1.δ k).2 j).2⟩ (Set.mem_iUnion.mpr ⟨m, hm⟩)))
  have hSph_forCar : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (Set.range (sph l).sphere.core) (Qv.swarmClosedTorusCarrier m) := fun l m hml => by
    have hCar_sub_img : Qv.swarmClosedTorusCarrier m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
      rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift m]
      refine (Set.image_mono fun z hz => ?_).trans
        ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le)
      have hsub := sub24_cliffordRadBox_subset_ball2 cliffR0_pos.le (by linarith [cliffR0_lt_16])
        (show z ∈ sub24CliffordRadBox cliffR0 (-2) 2 Set.univ from ⟨hz, by
          obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds cliffR0_pos.le hz
          linarith [(abs_le.mp h1).1, (abs_le.mp h2).2, cliffR0_lt_16], by
          obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds cliffR0_pos.le hz
          linarith [(abs_le.mp h1).2, (abs_le.mp h2).1, cliffR0_lt_16], trivial⟩)
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hsub)
    refine (Disjoint.union_left
      ((hFull.cornerChart_imgBall_pairwise_disjoint hml.symm).mono_right hCar_sub_img)
      (Disjoint.union_right (oc.toF3S2.clean.capB_disj_foreign_body l m hml.symm)
        (oc.toF3S2.clean.capB_disj_punc l m))).mono_left (sph₀ l).core_sub_star
  -- Step 5: Assemble `hClass`, `G_all`, `hLo_clear`, `hHi_in_out`.
  have hRooms : ∀ k j, ¬ S1.isParTorus k j → s24cPunctureClosedBall S1 k j ⊆ O_rad ⟨k, j⟩ := by
    rintro k j _ _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact hAvL k (S1.B.a k) (S1.ρ k).1
      ((le_max_right _ _).trans ((le_max_left _ _).trans (ha_ge k))) (S1.B.a_room k).2
      (S1.ρ k).2.1 ((hρ_le k).trans ((min_le_left _ _).trans (min_le_right _ _))) j p
      (hp.trans ((hδ_le k j).trans (min_le_right _ _)))
  have hClass := hOrad_class S1 hRooms
  let G_all (l : Qv.Q.S.κ) : Sub24TrimPass2AGuard Qv hLift S1 (1 / 256) oc.toF3S2.clean.carrierUnion l
      (Set.range (sph l).sphere.core) (sph l).x_hit.1 :=
    (PG l).toPass2AGuard S1
      ((le_max_left _ _).trans ((le_max_left _ _).trans (ha_ge l)))
      ((hρ_le l).trans ((min_le_left _ _).trans (min_le_left _ _)))
      (fun j => (hδ_le l j).trans (min_le_left _ _))
      (fun j hPar => hParNotCar l j hPar)
      (fun m hml => (hAvFor m (S1.B.a m) (S1.ρ m).1
        ((le_max_right _ _).trans ((le_max_right _ _).trans (ha_ge m))) (S1.B.a_room m).2
        (S1.ρ m).2.1 ((hρ_le m).trans ((min_le_right _ _).trans (min_le_right _ _))) (hρ1 m)).mono_right
        (fun _ hy => Set.mem_iUnion.mpr ⟨⟨l, hml.symm⟩, hy⟩))
  have hLo_clear : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ sub24NarrowClosedShellUnionC Qv (1 / 512) := by
    intro l j hPar θ φ v hθφ hle
    have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    obtain ⟨k1, k2, _, hdom⟩ := torusThickInv_leftInverse_open
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv1).trans_lt (by norm_num))
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv1).trans_lt (by norm_num))
    have hθ0 : |θ.1 0 - 1| ≤ ‖θ.1 - torusBaseE0‖ := by
      simpa [torusBaseE0] using Real.norm_eq_abs ((θ.1 - torusBaseE0) 0) ▸ PiLp.norm_apply_le (θ.1 - torusBaseE0) 0
    have hφ0 : |φ.1 0 - 1| ≤ ‖φ.1 - torusBaseE0‖ := by
      simpa [torusBaseE0] using Real.norm_eq_abs ((φ.1 - torusBaseE0) 0) ▸ PiLp.norm_apply_le (φ.1 - torusBaseE0) 0
    have hθn : ‖θ.1 - torusBaseE0‖ ≤ 9 / 32 := by
      nlinarith [hle, sq_nonneg ‖φ.1 - torusBaseE0‖, norm_nonneg (θ.1 - torusBaseE0)]
    have hφn : ‖φ.1 - torusBaseE0‖ ≤ 9 / 32 := by
      nlinarith [hle, sq_nonneg ‖θ.1 - torusBaseE0‖, norm_nonneg (φ.1 - torusBaseE0)]
    have hcd : torusThickMap θ.1 φ.1 v.1 ∈ torusChordOpenDom :=
      ⟨hdom, by rw [k1]; linarith [(abs_le.mp (hθ0.trans hθn)).1],
        by rw [k2]; linarith [(abs_le.mp (hφ0.trans hφn)).1]⟩
    have hsq := torusChordInv_fst_norm_sq hcd; rw [k1, k2] at hsq
    have hq932 : ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ ≤ 9 / 32 := by
      nlinarith [hsq, hle, norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1]
    exact hFirstHalf l j hPar _ ⟨((θ, φ), v), ⟨hθφ, trivial⟩, rfl⟩ hcd hq932
  have hHi_in_out : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      (S1.t l).torusMap j '' sub24TrimHiNeckModel ⊆ sub24NarrowClosedShellUnionC Qv (1 / 256) := by
    rintro l j hPar _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv⟩, rfl⟩, rfl⟩
    have hz_m : torusThickMap θ.1 φ.1 v ∈ modelPuncturedTorus4D :=
      sub24TrimHiNeckModel_subset_modelPuncturedTorus4D ⟨((θ, φ), v), ⟨hQ, hv⟩, rfl⟩
    by_cases h516 : torusThickMap θ.1 φ.1 v ∈ torusChordOpenDom ∧
        ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v))).1‖ < 5 / 16
    · have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      obtain ⟨k1, k2, _, _⟩ := torusThickInv_leftInverse_open
        (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv1).trans_lt (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv1).trans_lt (by norm_num))
      have hsq := torusChordInv_fst_norm_sq h516.1; rw [k1, k2] at hsq
      have hQ' : (9 / 32 : ℝ) ^ 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hQ
      have hq932 : 9 / 32 ≤ ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v))).1‖ := by
        nlinarith [hsq, hQ', norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v))).1]
      exact hSecondHalf l j hPar _ hz_m h516.1 hq932 h516.2
    · exact hOuter256 l j hPar _ hz_m h516
  -- Step 6: Stage-0 clean family `C0` + Step-B raw collars `B` + Three-Pass exact separation!
  have hClearCar := extra05E_stage1Clear_mono_Z hCar_sub hClear'.1.1
  let F := extra05E_combinedCapFamily hε' S1 (fun x => ⟨(hClearCar.1 x).2.2.2.1, (hClearCar.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx, label := F.label, sgn := F.sgn, offset := F.offset, width := F.width
    offset_le := F.offset_le, width_pos := F.width_pos, width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε'le0 (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε' hε'A S1
    hClearCar pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClearCar C0
  exact ⟨S1, sub24Trim_stage1ClearV3_closedLoc_mono_eps hε'le hClear',
    sub24Trim_threePass_rawFamily_to_exact_sep Qv hLift hFull oc probe hCar_sub hProbe_sub hCresc_sub
      S1 hClear' sph hSph_forCar (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 512)
      (by norm_num : (1 / 512 : ℝ) ≤ 1 / 256) hClass G_all hLo_clear hHi_in_out
      hZsl_cl hZsl_disj C0 B⟩

end UncondSub24Closure

#print axioms sub24Trim_exists_stage1_and_sep_uncond

end Poincare4DModern.Core
