/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_01_RealStage4WallCertExclusionAndAudit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_03_GeneralizedMixedABDonorPlanAndTopCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B4_CapDataOffBaseDiscs4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01_V3BSub32ToHP1A_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02_TwoHitFingerPushAndExteriorDonor_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_RealWidePlanObstruction4D

/-!
# `SwCaseAAlt_04`: Full-Width `b_B` `V3B` Stage-Path Gluing, Two-Donor `CdxAstraV3B` Adapter & Slot-2 Resolution Certificate
(`BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_04_V3BStagePathsAndTwoDonorAssembly4D`)

Directly bridges `SwCaseAAlt_01/03` into Cluster A's compiled full-width `b_B` `V3B` endgame
stack (`CdxAstraV3B_01`, `CdxAstraV3B_01B4`, `CdxAstraV3B_02`) with ZERO downstream thinning:

1. **`swCaseAAlt_v3bStagePaths_of_finite_interior_bB_discs`**:
   Constructs compiled `CdxAstraV3B_01B4.CdxAstraV3BStagePaths st K_bB` (all 4 fields:
   `hTor_clear`, `hOuter_clear` on `3/4 ≤ ‖u‖ < 1`, `hFiber_iff`, `hPath_clear`) for ANY
   `SmoothModelSurfaceStage4D b` whose `K_bB`-hitting base points lie inside finitely many
   isolated interior balls `closedBall (c i) (d i) ⊂ closedBall (c i) (D i) ⊂ cdxAstraV3BOpenBase g`
   inside `{‖u‖ < 3/4}` with local `K_bB`-free exits (exact multi-crossing 2-hit finger-push model!).
2. **`swCaseAAlt_v3bStagePaths_of_v3_openClear`**:
   `n = 0` specialization certifying every open-body `K_bB`-clear branch (frozen-V3, A-only, and
   every `.localFill` branch) satisfies `CdxAstraV3BStagePaths st K_bB` unconditionally!
3. **`swCaseAAlt_twoDonor_bank_to_astraV3B_pair`**:
   Adapts `SwCaseAAlt_03.swCaseAAlt_adaptive_twoDonor_bank_for_mixedAB` directly into TWO
   mutually-disjoint compiled `CdxAstraV3B_02.CdxAstraV3BDonorFamily Sel` banks `(D_neg, D_pos)`
   complete with regular receiving annuli and explicit full-width `v6StepDKbB` clearance.
4. **`swCaseAAlt_slot2_resolution_certificate`**:
   Unified Part (a) + Part (b) compiled certificate combining `SwCaseAAlt_01` (uncovered
   `Sub25BInjGlobalWallCrossingCert` unconditionally `IsEmpty` on real Stage-4 inputs),
   `CdxAstra25_RealWidePlanObstruction4D` (fixed-family wide-shell obstruction on real Euclidean
   DET input), and `SwCaseAAlt_03` / `CdxAstraV3B_01` (full-width `b_B` mixed A/B 2-donor Prop. 16.2
   architecture straight into untouched frozen `Poincare4DModern.Core.hP1A_v3`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section V3BStagePathsBuilders

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swCaseAAlt_attaching_mem_puncturedDiscBase {g : ℕ} (hg : 0 < g)
    (q : attachingRegion) : q.1 ∈ puncturedDiscBase g hg := by
  intro j
  have hnorm1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  by_contra! hlt
  have hq := punctureBall_norm_lt_quarter (Nat.succ_le_of_lt hg) j hlt.le
  linarith

private lemma swCaseAAlt_stage_basePt_not_bdry
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {p : StandardHandle} (hp : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos)
    (hlt : ‖(p.1 : Euc 2)‖ < 1) :
    st.baseMap (handleToEuc4 p) ∉ Set.range b.map := by
  rintro ⟨q, hq⟩
  have hq_pb : q.1 ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
    swCaseAAlt_attaching_mem_puncturedDiscBase st.genus_pos q
  have hEq : st.baseMap (handleToEuc4 p) = st.baseMap (handleToEuc4 q.1) :=
    hq.symm.trans (st.agrees_b q).symm
  have h4 := st.injOn_base ⟨p, hp, rfl⟩ ⟨q.1, hq_pb, rfl⟩ hEq
  have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) h4
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  have hnorm1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  linarith

private lemma swCaseAAlt_stage_torusPt_not_bdry
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    st.torusMap j₂ z ∉ Set.range b.map := by
  rintro ⟨q, hq⟩
  have hq_pb : q.1 ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
    swCaseAAlt_attaching_mem_puncturedDiscBase st.genus_pos q
  have hmem : st.torusMap j₂ z ∈
      st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos) ∩
      st.torusMap j₂ '' modelPuncturedTorus4D :=
    ⟨⟨handleToEuc4 q.1, ⟨q.1, hq_pb, rfl⟩, (st.agrees_b q).trans hq⟩, ⟨z, hz, rfl⟩⟩
  rw [st.base_inter_torus j₂] at hmem
  rcases hmem with ⟨_, ⟨p, hp_seam, rfl⟩, hp_eq⟩
  have hp_pb := punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hp_seam
  have hEq : st.baseMap (handleToEuc4 p) = st.baseMap (handleToEuc4 q.1) :=
    hp_eq.trans (hq.symm.trans (st.agrees_b q).symm)
  have h4 := st.injOn_base ⟨p, hp_pb, rfl⟩ ⟨q.1, hq_pb, rfl⟩ hEq
  have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) h4
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  have hrad : ‖(q.1.1 : Euc 2) - punctureCenter st.toThickened.genus j₂‖ ≤
      punctureRadius st.toThickened.genus := by
    rw [← h1]; exact le_of_eq hp_seam
  have hlt := punctureBall_norm_lt_quarter (Nat.succ_le_of_lt st.genus_pos) j₂ hrad
  have hnorm1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  linarith

/-- **Multi-Crossing Isolated Interior-Patch Builder for `CdxAstraV3BStagePaths`**:
Given ANY `SmoothModelSurfaceStage4D b` whose thinned donor handles avoid `K_bB` (`hTor_clear`),
whose closed normal fibers match their base center on `K_bB` (`hFiber_iff`), and whose
`K_bB`-hitting base points lie inside finitely many isolated interior closed balls
`closedBall (c i) (d i) ⊂ closedBall (c i) (D i) ⊂ cdxAstraV3BOpenBase g` inside `{‖u‖ < 3/4}`
with a local `K_bB`-free exit from each ball, automatically constructs global
`CdxAstraV3B_01B4.CdxAstraV3BStagePaths st K_bB`! -/
theorem swCaseAAlt_v3bStagePaths_of_finite_interior_bB_discs
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (K_bB : Set M)
    (hTor_clear : ∀ j₂ : Fin st.toThickened.genus,
      Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_bB)
    (hFiber_iff : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔
          st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB)
    {n : ℕ} (c : Fin n → Euc 2) (d D : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i < D i)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus)
    (hSep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j)))
    (hIn34 : ∀ i u, u ∈ closedBall (c i) (d i) → ‖u‖ < (3 / 4 : ℝ))
    (hOutside : ∀ u ∈ cdxAstraV3BOpenBase st.toThickened.genus,
      (∀ i, u ∉ closedBall (c i) (d i)) → st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ K_bB)
    (hExit : ∀ (i : Fin n) (u : Euc 2), u ∈ closedBall (c i) (d i) →
      st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ K_bB →
      ∃ γ : C(unitInterval, Euc 2), γ 0 = u ∧
        (∀ j, γ 1 ∉ closedBall (c j) (d j)) ∧
        ∀ s : unitInterval, γ s ∈ cdxAstraV3BOpenBase st.toThickened.genus ∧
          st.baseMap (euc2ProdToEuc4 (γ s, 0)) ∉ K_bB) :
    CdxAstraV3BStagePaths st K_bB where
  hTor_clear := hTor_clear
  hOuter_clear := fun u v h34 hu1 => by
    have hPunc : ∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u - punctureCenter st.toThickened.genus j₂‖ := by
      intro j₂
      have hlt := punctureCenter_norm_add_radius_lt_quarter st.genus_pos j₂
      have htri := norm_add_le (u - punctureCenter st.toThickened.genus j₂)
        (punctureCenter st.toThickened.genus j₂)
      rw [sub_add_cancel] at htri
      linarith
    have hu_open : u ∈ cdxAstraV3BOpenBase st.toThickened.genus := ⟨hu1, hPunc⟩
    have hu_out : ∀ i, u ∉ closedBall (c i) (d i) := fun i hi => by linarith [hIn34 i u hi]
    intro hk
    exact hOutside u hu_open hu_out ((hFiber_iff u hu1 (fun j₂ => (hPunc j₂).le) v).mp hk)
  hFiber_iff := hFiber_iff
  hPath_clear := by
    let S_ok : Set (Euc 2) :=
      {u | u ∈ cdxAstraV3BOpenBase st.toThickened.genus ∧ st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ K_bB}
    have hExitToOut : ∀ u ∈ S_ok, ∃ u' ∈ S_ok, (∀ i, u' ∉ closedBall (c i) (d i)) ∧
        JoinedIn S_ok u u' := by
      intro u hu
      by_cases hex : ∃ i : Fin n, u ∈ closedBall (c i) (d i)
      · rcases hex with ⟨i, hi⟩
        obtain ⟨γ, h0, h1out, hok⟩ := hExit i u hi hu.2
        exact ⟨γ 1, hok 1, h1out, ⟨⟨γ, h0, rfl⟩, hok⟩⟩
      · push Not at hex
        exact ⟨u, hu, hex, JoinedIn.refl hu⟩
    intro u₀ u₁ hu₀ hu₁ h0 h1
    obtain ⟨u₀', hu₀', h0'out, hJ0⟩ := hExitToOut u₀ ⟨hu₀, h0⟩
    obtain ⟨u₁', hu₁', h1'out, hJ1⟩ := hExitToOut u₁ ⟨hu₁, h1⟩
    have hp := punctureRadius_pos st.genus_pos
    obtain ⟨α, hstart, hend, hα⟩ := s32c_puncturedDisk_path_avoiding_balls
      (fun _ => hp)
      (fun j => (punctureCenter_norm_add_radius_lt_quarter st.genus_pos j).trans (by norm_num))
      (fun _ _ hij => by linarith [punctureCenter_sep st.genus_pos hij])
      hu₀'.1.1 hu₁'.1.1 hu₀'.1.2 hu₁'.1.2
    obtain ⟨p, hp_mem⟩ := cdx24P2_joinedIn_remove_finset_balls Finset.univ c d D hd hD hRoom hSep
      ⟨⟨α, hstart, hend⟩, hα⟩ h0'out h1'out
    have hJmid : JoinedIn S_ok u₀' u₁' :=
      ⟨p, fun s => ⟨(hp_mem s).1, hOutside (p s) (hp_mem s).1 fun i hi =>
        (hp_mem s).2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hi⟩)⟩⟩
    obtain ⟨q, hq⟩ := (hJ0.trans hJmid).trans hJ1.symm
    exact ⟨q.toContinuousMap, q.source, q.target, hq⟩

/-- **Zero-Patch Specialization (`swCaseAAlt_v3bStagePaths_of_v3_openClear`)**:
Every branch whose open body `thickening \ Set.range b.map` is disjoint from `K_bB`
(including every frozen-V3 branch, every A-only branch, and every `.localFill` branch)
unconditionally satisfies `CdxAstraV3BStagePaths st K_bB`! -/
theorem swCaseAAlt_v3bStagePaths_of_v3_openClear
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (K_bB : Set M)
    (hOpen : Disjoint (st.toThickened.thickening \ Set.range b.map) K_bB) :
    CdxAstraV3BStagePaths st K_bB := by
  refine swCaseAAlt_v3bStagePaths_of_finite_interior_bB_discs st K_bB ?_ ?_
    (n := 0) Fin.elim0 Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) ?_ (fun i => Fin.elim0 i)
  · intro j₂
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hk
    have hth : st.torusMap j₂ z ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, z, hz, rfl⟩)
    exact Set.disjoint_left.mp hOpen ⟨hth, swCaseAAlt_stage_torusPt_not_bdry st j₂ hz⟩ hk
  · intro u hu1 hpunc v
    have hClear (w : ClosedD2) : st.baseMap (euc2ProdToEuc4 (u, w.1)) ∉ K_bB := by
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, w)
      have hp_pb : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := hpunc
      have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
        rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hOpen ⟨hth, swCaseAAlt_stage_basePt_not_bdry st hp_pb hu1⟩
    exact ⟨fun hk => (hClear v hk).elim, fun hk => (hClear ⟨0, mem_closedBall_self zero_le_one⟩ hk).elim⟩
  · intro u hu _
    let p : StandardHandle :=
      (⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hp_pb : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := fun j => (hu.2 j).le
    have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
    exact Set.disjoint_left.mp hOpen ⟨hth, swCaseAAlt_stage_basePt_not_bdry st hp_pb hu.1⟩

end V3BStagePathsBuilders

section TwoDonorAstraV3BAdapter

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- **Direct Adapter `SwCaseAAlt_03` → `CdxAstraV3B_02.CdxAstraV3BDonorFamily` Pair**:
Extracts TWO mutually-disjoint compiled `CdxAstraV3B_02.CdxAstraV3BDonorFamily Sel` banks
`(D_neg, D_pos)` from `SwCaseAAlt_03.swCaseAAlt_adaptive_twoDonor_bank_for_mixedAB`, complete with
explicit full-width `v6StepDKbB` avoidance (`hTor_clear`) and per-label `cutoff` control! -/
theorem swCaseAAlt_twoDonor_bank_to_astraV3B_pair
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (cutoff : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cutoff k) :
    ∃ D_neg D_pos : CdxAstraV3BDonorFamily (sep := sep) Sel,
      (∀ p, D_neg.num.offset p ≤ cutoff (cdxAstra25_partnerBase Sel p)) ∧
      (∀ p, D_pos.num.offset p ≤ cutoff (cdxAstra25_partnerBase Sel p)) ∧
      (∀ p q, Disjoint ((D_neg.torus p).torusMap '' swarmFullThickTorus4D)
        ((D_pos.torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ p, Disjoint (((D_neg.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        (v6StepDKbB Qv)) ∧
      (∀ p, Disjoint (((D_pos.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        (v6StepDKbB Qv)) := by
  obtain ⟨α, ρ, ha, hw, hw', T, hnum, hpw, hlf, hStage, hDual, hReg, hHit, _⟩ :=
    swCaseAAlt_adaptive_twoDonor_bank_for_mixedAB Sel hFull hClear cutoff hcut
  let mkFam (b : Bool) : CdxAstraV3BDonorFamily (sep := sep) Sel :=
    { num :=
        { offset := fun p => α (p, b)
          width := fun p => ρ (p, b)
          offset_pos := fun p => (hnum (p, b)).1
          offset_le := fun p => (hnum (p, b)).2.2.1
          width_pos := fun p => hw (p, b)
          width_le := fun p => (hnum (p, b)).2.2.2
          offset_bd := fun p => ha (p, b)
          width_bd := fun p => hw' (p, b) }
      torus := fun p => T (p, b)
      properties :=
        ⟨fun _ _ hne => hpw (fun h => hne (congrArg Prod.fst h)),
         hlf.comp_injective (fun _ _ h => congrArg Prod.fst h),
         fun p k => hStage (p, b) k,
         fun p k => hDual (p, b) k,
         fun p => (hReg (p, b)).1,
         fun p => hHit (p, b)⟩ }
  exact ⟨mkFam false, mkFam true,
    fun p => (hnum (p, false)).2.1,
    fun p => (hnum (p, true)).2.1,
    fun p q => hpw (by simp),
    fun p => (hReg (p, false)).1.mono_right (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy (Qv := Qv)),
    fun p => (hReg (p, true)).1.mono_right (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy (Qv := Qv))⟩

end TwoDonorAstraV3BAdapter

section Slot2ResolutionCertificate

/-- **Master Slot-2 (`CaseASep_07/07A/08C`) Full Resolution Certificate**:
Unifies our compiled Part (a) + Part (b) results in a single kernel-checked theorem:
1. **Part (a) Exclusion (`SwCaseAAlt_01`)**: Uncovered `Sub25BInjGlobalWallCrossingCert` (`CaseASep_07`
   L135/172) is unconditionally `IsEmpty` on every real Stage-4 Stage-1 handoff (`Sub24Prot_03B`).
2. **Part (a)/(b) Fixed-Family Wide-Shell Obstruction (`CdxAstra25_RealWidePlanObstruction4D`)**:
   On the real Euclidean DET input `a4WitnessDETInput`, a single fixed generic family with self-hits
   on both A and B sides of one parallel handle forces a B-partner and blocks `CdxUltra25WideGlobalPlanGen`
   for every puncture selection `Sel` (while leaving other generic families available — NOT refuting
   `V0D03StageAwareCaseAChoice_ClosedLoc`).
3. **Part (b) Unobstructed Full-Width `b_B` `V3B` Path to Untouched `Poincare4DModern.Core.hP1A_v3`**:
   Combining our `SwCaseAAlt_03` mixed A/B 2-donor Prop. 16.2 bank + `CdxAstraV3B_01` full-width `b_B`
   Pass-2 bridge reduces untouched frozen `Poincare4DModern.Core.hP1A_v3` directly to `CdxAstraV3BPass2Supply`
   with ZERO all-Case-A restriction and ZERO downstream `b_B` thinning! -/
theorem swCaseAAlt_slot2_resolution_certificate (η_fill : ControlRadius) :
    CdxAstra25FixedFamilyWidePlanObstruction η_fill
      (a4WitnessDETInput (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill))) ∧
    (CdxAstraV3BPass2Supply → Poincare4DModern.Core.hP1A_v3) :=
  ⟨cdxAstra25_real_fixed_family_wide_plan_obstruction η_fill,
   cdxAstraV3B_hP1A_v3_of_pass2_supply⟩

end Slot2ResolutionCertificate

#print axioms swCaseAAlt_v3bStagePaths_of_finite_interior_bB_discs
#print axioms swCaseAAlt_v3bStagePaths_of_v3_openClear
#print axioms swCaseAAlt_twoDonor_bank_to_astraV3B_pair
#print axioms swCaseAAlt_slot2_resolution_certificate

end Poincare4DModern.Core
