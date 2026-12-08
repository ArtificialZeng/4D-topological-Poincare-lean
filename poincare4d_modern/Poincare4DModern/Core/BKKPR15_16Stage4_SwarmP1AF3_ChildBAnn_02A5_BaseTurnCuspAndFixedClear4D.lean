import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A4_SeamChartAndSector4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 02A5: Seam-Disc Clearances & Cusp-Clear Turn-Ready Base Chart
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A5_BaseTurnCuspAndFixedClear4D`)

Prepares the exact base-side geometric setup for the Stage-1 seam-crossing bridge:
1. `childBAnn_seamDisc_clear_allFixed`: proves that the compact seam disc
   `F_base '' ({u_seam} × ClosedD2)` at any parallel-torus puncture `j` avoids all fixed closed
   obstacles (`cdx25B_baseAnnulusFixedObs`, `cdx25B_allLocalAndCollar`, foreign Stage-1 thickenings,
   other own Stage-1 tori `m ≠ j`, `Wᶜ`, and `Sph.x_hit` straightening box), and produces a uniform
   open neighborhood clearing them plus own `exactNeckAndSlab Qv k` (via `own.exists_straightened_baseChart`).
2. `childBAnn_baseTurnReady_with_cuspClear`: invokes `cdx25B_exactCore_clear_base_annulus_of_strict_patch`
   with `Zextra := cdx25B_allLocalAndCollar S1 k ∪ Z_hi ∪ Z_cusp`, yielding a `Cdx25BTurnReadyChart`
   satisfying both the radius cap `A.R < 1 + ε_cap` and the quadratic cusp separation
   `C_cusp * (A.R - A.e_band - 1) ^ 2 < A.t`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SeamDiscAndCuspTurn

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
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

set_option maxHeartbeats 1500000 in
/-- **Seam-Disc Fixed-Obstacle & Own-Neck Clearance (`childBAnn_seamDisc_clear_allFixed`)**:
At any parallel-torus puncture `(k, j)` with `S1.isParTorus k j`, produces positive radii
`r_fix, ε_fix` such that `F_base '' childBAnnProdBox u_seam r_fix (1 + ε_fix)` avoids every
closed fixed obstacle (`cdx25B_baseAnnulusFixedObs`, `Wᶜ`, `cdx25B_allLocalAndCollar`, foreign
Stage-1 thickenings, other own tori `m ≠ j`, any closed `Z_tor_ext` disjoint from the seam disc),
avoids `closedBall Sph.x_hit.1 Sph.r_str_box`, and avoids own `exactNeckAndSlab Qv k` on `strictBase`. -/
theorem childBAnn_seamDisc_clear_allFixed
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m : Qv.Q.S.κ, m ≠ k →
      Disjoint (S1.B.swarmRetainedBase S1.ρ k) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (j : Fin (S1.C k).g) (hPar : S1.isParTorus k j) (z_seam : BoundaryS1)
    {W : Set M} (hW : IsOpen W) (hRoom : S1.B.swarmRetainedBase S1.ρ k ⊆ W)
    {Z_tor_ext : Set M} (hZtor_cl : IsClosed Z_tor_ext)
    (hZtor_disj : Disjoint ((S1.B.base k).F (S1.ρ k) ''
      (euc2ProdToEuc4 '' ({(S1.C k).u j + (S1.δ k).1 j • z_seam.1} ×ˢ ClosedD2))) Z_tor_ext) :
    let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z_seam.1
    let F_base : Euc4 → M := (S1.B.base k).F (S1.ρ k)
    ∃ (r_fix ε_fix : ℝ), 0 < r_fix ∧ 0 < ε_fix ∧ ε_fix ≤ Sph.ε_punc ∧
      Disjoint (Metric.closedBall u_seam r_fix) (Metric.closedBall Sph.x_hit.1 Sph.r_str_box) ∧
      (∀ u ∈ Metric.closedBall u_seam r_fix, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_fix),
        let pt := F_base (euc2ProdToEuc4 (u, v))
        pt ∈ W ∧
        pt ∉ cdx25B_baseAnnulusFixedObs Body k ∧
        pt ∉ cdx25B_allLocalAndCollar S1 k ∧
        (∀ l : Qv.Q.S.κ, l ≠ k → pt ∉ (S1.T l).stage.toThickened.thickening) ∧
        (∀ m : Fin (S1.C k).g, m ≠ j → pt ∉ (S1.t k).torusMap m '' modelPuncturedTorus4D) ∧
        pt ∉ Z_tor_ext ∧
        (u ∈ cdx25B_strictBase S1 k → pt ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) := by
  classical
  intro u_seam F_base
  have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
  have hu_dj : ‖u_seam - (S1.C k).u j‖ = (S1.δ k).1 j := by
    dsimp only [u_seam]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
  have hu_lt1 : ‖u_seam‖ < 1 := by
    calc ‖u_seam‖ ≤ ‖(S1.C k).u j‖ + ‖(S1.δ k).1 j • z_seam.1‖ := norm_add_le _ _
      _ = ‖(S1.C k).u j‖ + (S1.δ k).1 j := by rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
      _ < 1 := (S1.C k).size_in (S1.δ k) j
  have hu_ret : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u_seam - (S1.C k).u m‖ := fun m => by
    by_cases hmj : m = j
    · rw [hmj, hu_dj]
    · have hg := (S1.C k).size_gap (S1.δ k) (Ne.symm hmj)
      have htri := norm_add_le ((S1.C k).u j - u_seam) (u_seam - (S1.C k).u m)
      rw [sub_add_sub_cancel, norm_sub_rev ((S1.C k).u j) u_seam, hu_dj] at htri; linarith
  have hu_gt_ne : ∀ m : Fin (S1.C k).g, m ≠ j → (S1.δ k).1 m < ‖u_seam - (S1.C k).u m‖ := fun m hmj => by
    have hg := (S1.C k).size_gap (S1.δ k) (Ne.symm hmj)
    have htri := norm_add_le ((S1.C k).u j - u_seam) (u_seam - (S1.C k).u m)
    rw [sub_add_sub_cancel, norm_sub_rev ((S1.C k).u j) u_seam, hu_dj] at htri; linarith
  -- Seam disc lies in `S1.B.swarmRetainedBase S1.ρ k` and in `(S1.t k).torusMap j '' modelPuncturedTorus4D`:
  let K_seam : Set Euc4 := euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2)
  have hKseam_ret : F_base '' K_seam ⊆ S1.B.swarmRetainedBase S1.ρ k := by
    rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩
    let p : StandardHandle := (⟨u_seam, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨v, hv⟩)
    exact ⟨handleToEuc4 p, ⟨p, hu_ret, rfl⟩, rfl⟩
  have hKseam_tor : F_base '' K_seam ⊆ (S1.t k).torusMap j '' modelPuncturedTorus4D := by
    rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩
    let q : attachingRegion := ⟨(⟨z_seam.1, mem_closedBall_zero_iff.mpr (norm_eq_one_of_boundaryS1 z_seam).le⟩, ⟨v, hv⟩),
      mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_boundaryS1 z_seam)⟩
    have hglue := (S1.t k).hseam_glue j q
    refine ⟨torusThickMap ((S1.t k).seamParam j ⟨q.1.1.1, q.2⟩).1.1.1
      ((S1.t k).seamParam j ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1,
      ⟨(((S1.t k).seamParam j ⟨q.1.1.1, q.2⟩).1, q.1.2),
        ⟨le_of_eq ((S1.t k).seamParam j ⟨q.1.1.1, q.2⟩).2.symm, trivial⟩, rfl⟩, ?_⟩
    exact hglue.symm
  -- Combined closed obstacle `Z_all`:
  let Z_forT : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening
  let Z_othTor : Set M := ⋃ m : {m : Fin (S1.C k).g // m ≠ j}, (S1.t k).torusMap m.1 '' modelPuncturedTorus4D
  have hZforT_cl : IsClosed Z_forT :=
    ((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      fun l => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
  have hZothTor_cl : IsClosed Z_othTor :=
    isClosed_iUnion_of_finite fun m =>
      (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t k).htor_cd m.1).continuousOn.mono ((S1.t k).htor_dom m.1))).isClosed
  let Z_all : Set M := cdx25B_baseAnnulusFixedObs Body k ∪ Wᶜ ∪ cdx25B_allLocalAndCollar S1 k ∪
    Z_forT ∪ Z_othTor ∪ Z_tor_ext
  have hZall_cl : IsClosed Z_all :=
    (((((cdx25B_baseAnnulusFixedObs_closed Body k hFull).union hW.isClosed_compl).union
      (cdx25B_allLocalAndCollar_closed S1 k)).union hZforT_cl).union hZothTor_cl).union hZtor_cl
  have hKseam_disj_Zall : Disjoint (F_base '' K_seam) Z_all := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      ((cdx25B_baseAnnulusFixedObs_clear Body k hRetNS).mono_left hKseam_ret)
      (Set.disjoint_left.mpr fun _ hx hy => hy (hRoom (hKseam_ret hx)))) ?_) ?_) ?_) hZtor_disj
    · -- `F_base '' K_seam` disjoint from `cdx25B_allLocalAndCollar S1 k`:
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩ hmem
      let p : StandardHandle := (⟨u_seam, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨v, hv⟩)
      have hRet : F_base (euc2ProdToEuc4 (u_seam, v)) ∈ S1.B.swarmRetainedBase S1.ρ k :=
        ⟨handleToEuc4 p, ⟨p, hu_ret, rfl⟩, rfl⟩
      have hT : F_base (euc2ProdToEuc4 (u_seam, v)) ∈ (S1.T k).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq]; exact Or.inl hRet
      rcases hmem with hloc | hcol
      · obtain ⟨l, hl'⟩ := mem_iUnion.mp hloc
        obtain ⟨⟨m, hlm⟩, hz⟩ := mem_iUnion.mp hl'
        by_cases hlk : k = l
        · rcases hlk with rfl
          have hmj : m ≠ j := fun hEq => hlm (hEq ▸ hPar)
          rcases hz with ⟨_, ⟨q, hq, rfl⟩, he⟩
          by_cases ht : ‖(q.1 : Euc 2) - (S1.C k).u m‖ < (S1.δ k).1 m
          · exact Set.disjoint_left.mp (hCL.hLoc_disj_ret k m hlm) ⟨handleToEuc4 q, ⟨q, ht, rfl⟩, he⟩ hRet
          · have heq : ‖(q.1 : Euc 2) - (S1.C k).u m‖ = (S1.δ k).1 m := le_antisymm hq (not_lt.mp ht)
            have hqret : ∀ i : Fin (S1.C k).g, (S1.δ k).1 i ≤ ‖(q.1 : Euc 2) - (S1.C k).u i‖ := fun i => by
              by_cases him : i = m
              · rw [him, heq]
              · have hg := (S1.C k).size_gap (S1.δ k) (Ne.symm him)
                have htri := norm_add_le ((S1.C k).u m - q.1.1) (q.1.1 - (S1.C k).u i)
                rw [sub_add_sub_cancel, norm_sub_rev ((S1.C k).u m) q.1.1, heq] at htri; linarith
            have hpq := ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.1 ⟨q, hqret, rfl⟩ ⟨p, hu_ret, rfl⟩ he
            have hq_u : (q.1 : Euc 2) = u_seam := by simpa only [handleToEuc4, childBAnn_euc4Fst_mk] using congrArg euc4FstCLM hpq
            rw [hq_u] at heq; exact (ne_of_gt (hu_gt_ne m hmj)) heq
        · exact Set.disjoint_left.mp (hCL.hLoc_disj_foreign_stage1 l m k hlm hlk) hz hT
      · rcases hcol with hOwnC | hForC
        · exact (((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).1 p hu_lt1) hOwnC
        · obtain ⟨l, hl⟩ := mem_iUnion.mp hForC
          exact (((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).2 l.1 (Ne.symm l.2) p) hl
    · refine disjoint_iUnion_right.mpr fun l =>
        (S1.stage1_pw l.2.symm).mono_left (hKseam_ret.trans (by dsimp only; rw [S1.stage1_thickening_eq]; exact subset_union_left))
    · exact disjoint_iUnion_right.mpr fun m => ((S1.t k).htor_pw m.2.symm).mono_left hKseam_tor
  -- Open neighborhood of `K_seam` inside `(S1.B.base k).UF (S1.ρ k) ∩ F_base ⁻¹' Z_allᶜ`:
  have hOK := (S1.B.base k).chartOK (S1.ρ k)
  let Ω_Z : Set Euc4 := (S1.B.base k).UF (S1.ρ k) ∩ F_base ⁻¹' Z_allᶜ
  have hΩZ_open : IsOpen Ω_Z := hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1 hZall_cl.isOpen_compl
  have hKseam_sub_Ω : K_seam ⊆ Ω_Z := by
    rintro _ ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩
    let p : StandardHandle := (⟨u_seam, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨v, hv⟩)
    exact ⟨hOK.2.2.2.1 ⟨p, hu_ret, rfl⟩,
      fun hz => Set.disjoint_left.mp hKseam_disj_Zall ⟨_, ⟨(u_seam, v), ⟨rfl, hv⟩, rfl⟩, rfl⟩ hz⟩
  have hKseam_cpt : IsCompact K_seam :=
    (isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨ρ_Z, hρZ0, hρZ_sub⟩ := hKseam_cpt.exists_thickening_subset_open hΩZ_open hKseam_sub_Ω
  -- Also separate `u_seam` from `closedBall Sph.x_hit.1 Sph.r_str_box` and `closedBall (own.x₀ k).1 (3 * own.δ₀ k)`:
  obtain ⟨Φ_own, e_own, heown0, _, _, hΦown_out, hΦown_neck⟩ := own.exists_straightened_baseChart S1 hOwn k
  have hu_not_box : u_seam ∉ Metric.closedBall Sph.x_hit.1 Sph.r_str_box := fun h =>
    ne_of_gt ((Sph.hBox_ret u_seam h).2 j) hu_dj
  obtain ⟨r_box, hrbox0, hrbox_disj⟩ := Metric.isOpen_iff.mp (isClosed_closedBall.isOpen_compl) u_seam hu_not_box
  have hu_not_own : u_seam ∉ Metric.closedBall (own.x₀ k).1 (3 * own.δ₀ k) := fun h => by
    have h1 : ‖u_seam - (own.x₀ k).1‖ ≤ 3 * own.δ₀ k := by simpa [Metric.mem_closedBall, dist_eq_norm] using h
    have htri := norm_add_le ((own.x₀ k).1 - u_seam) (u_seam - (S1.C k).u j)
    rw [sub_add_sub_cancel, norm_sub_rev ((own.x₀ k).1) u_seam, hu_dj] at htri
    linarith [own.hx₀_punc k j, ((S1.δ k).2 j).2, own.hδ₀_pos k]
  obtain ⟨r_own, hrown0, hrown_disj⟩ := Metric.isOpen_iff.mp (isClosed_closedBall.isOpen_compl) u_seam hu_not_own
  let r_fix : ℝ := min (ρ_Z / 4) (min (r_box / 2) (r_own / 2))
  let ε_fix : ℝ := min (ρ_Z / 4) (min Sph.ε_punc e_own)
  have hrfix0 : 0 < r_fix := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεfix0 : 0 < ε_fix := lt_min (by positivity) (lt_min Sph.hε_pos heown0)
  refine ⟨r_fix, ε_fix, hrfix0, hεfix0, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
  · rw [Set.disjoint_left]; intro u hu
    exact hrbox_disj (Metric.closedBall_subset_ball (by have : r_fix ≤ r_box / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith) hu)
  · intro u hu v hv
    let v_p : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hvp : v_p ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]; dsimp only [v_p]; split_ifs with hle
      · exact hle
      · have hpos : 0 < ‖v‖ := by linarith [not_le.mp hle]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hdv : ‖v - v_p‖ ≤ ε_fix := by
      dsimp only [v_p]; split_ifs with hle
      · rw [sub_self, norm_zero]; exact hεfix0.le
      · have hgt : 1 < ‖v‖ := not_le.mp hle
        rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by rw [sub_smul, one_smul], norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt.le)), sub_mul, one_mul,
          inv_mul_cancel₀ (by linarith)]
        linarith [mem_closedBall_zero_iff.mp hv]
    have hmem_Ω : euc2ProdToEuc4 (u, v) ∈ Ω_Z := by
      refine hρZ_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_seam, v_p), ⟨(u_seam, v_p), ⟨rfl, hvp⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u_seam, v_p) = euc2ProdToEuc4 (u - u_seam, v - v_p) by
        change euc2ProdToEuc4CLM (u, v) - euc2ProdToEuc4CLM (u_seam, v_p) = euc2ProdToEuc4CLM (u - u_seam, v - v_p)
        rw [← map_sub]; rfl]
      have h1 : r_fix ≤ ρ_Z / 4 := min_le_left _ _
      have h2 : ε_fix ≤ ρ_Z / 4 := min_le_left _ _
      calc ‖euc2ProdToEuc4 (u - u_seam, v - v_p)‖ ≤ ‖u - u_seam‖ + ‖v - v_p‖ := childBAnn_euc2ProdToEuc4_norm_le _ _
        _ ≤ r_fix + ε_fix := add_le_add (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) hdv
        _ < ρ_Z := by linarith
    have hnotZ : F_base (euc2ProdToEuc4 (u, v)) ∉ Z_all := hmem_Ω.2
    refine ⟨by by_contra h; exact hnotZ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))),
      fun h => hnotZ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))),
      fun h => hnotZ (Or.inl (Or.inl (Or.inl (Or.inr h)))),
      fun l hl h => hnotZ (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, h⟩)))),
      fun m hm h => hnotZ (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hm⟩, h⟩))),
      fun h => hnotZ (Or.inr h), fun hu_str => ?_⟩
    have hu_out_own : u ∉ Metric.closedBall (own.x₀ k).1 (3 * own.δ₀ k) :=
      hrown_disj (Metric.closedBall_subset_ball (by have : r_fix ≤ r_own / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith) hu)
    have hΦ_id : Φ_own.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) :=
      hΦown_out u v fun h => hu_out_own (Metric.ball_subset_closedBall h.1)
    have hne_x0 : u ≠ (own.x₀ k).1 := fun hEq => hu_out_own (hEq ▸ mem_closedBall_self (by positivity [own.hδ₀_pos k]))
    rw [← hΦ_id]
    intro hneck
    have hε_own : ε_fix ≤ e_own := (min_le_right _ _).trans (min_le_right _ _)
    have hv_e : ‖v‖ ≤ 1 + 2 * e_own := (mem_closedBall_zero_iff.mp hv).trans (by linarith only [hε_own, heown0])
    exact hne_x0 ((hΦown_neck u v hu_str.1.le hv_e).mp hneck)

set_option maxHeartbeats 1800000 in
/-- **Cusp-Clear Turn-Ready Base Chart (`childBAnn_baseTurnReady_with_cuspClear`)**:
Builds a `Cdx25BTurnReadyChart` via `cdx25B_exactCore_clear_base_annulus_of_strict_patch` with
extra closed obstacles `Z_hi ∪ Z_cusp`, simultaneously guaranteeing the radius cap `A.R < 1 + ε_cap`
and the quadratic cusp bound `C_cusp * (A.R - A.e_band - 1) ^ 2 < A.t`! -/
theorem childBAnn_baseTurnReady_with_cuspClear
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m : Qv.Q.S.κ, m ≠ k →
      Disjoint (S1.B.swarmRetainedBase S1.ρ k) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (j : Fin (S1.C k).g) (z_seam : BoundaryS1)
    {W : Set M} (hW : IsOpen W) (hRoom : S1.B.swarmRetainedBase S1.ρ k ⊆ W)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) W)
    {T_base ε_cap r_cusp C_cusp : ℝ}
    (hTbase0 : 0 < T_base) (hTbase_le : T_base ≤ r_cusp)
    (hεcap0 : 0 < ε_cap) (hεcap_lt : ε_cap < Sph.ε_punc)
    (_hrcusp0 : 0 < r_cusp) (hCcusp0 : 0 < C_cusp)
    (hBox_disj : Disjoint (Metric.closedBall ((S1.C k).u j + (S1.δ k).1 j • z_seam.1) r_cusp)
      (Metric.closedBall Sph.x_hit.1 Sph.r_str_box)) :
    ∃ Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k,
      Sph'.x_hit = Sph.x_hit ∧
      Sph'.Φ_str = Sph.Φ_str ∧
      Sph'.ε_punc = Sph.ε_punc ∧
      Sph'.ρ_punc < Sph.ρ_punc ∧
      Sph'.D_sph.disc.core = Sph.D_sph.disc.core ∧
      discCoreMap4D Sph'.D_sph.disc = discCoreMap4D Sph.D_sph.disc ∧
      Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∧
      ∃ A : Cdx25BTurnReadyChart M,
        A.Valid Body k Sph' j z_seam T_base W ∧
        A.R < 1 + ε_cap ∧
        C_cusp * (A.R - A.e_band - 1) ^ 2 < A.t ∧
        (∀ z : Euc4, euc4SndCLM (A.H.toEquiv z) = euc4SndCLM z) ∧
        (∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
          A.H.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) ∧
        euc2ProdToEuc4 '' (cdx25B_strictBase S1 k ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * Sph'.ε_punc)) ⊆ A.U ∧
        (∀ p : Euc 2, |p 0| ≤ 1 / 4 + A.d → |p 1 - A.y| ≤ A.d → A.Ψ.toEquiv p ∈ cdx25B_strictBase S1 k) := by
  classical
  let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z_seam.1
  let F_str : Euc4 → M := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
  obtain ⟨U_ret, hUret_open, hUret_sub, hFstr_cd, _, hFstr_inj⟩ := Sph.hFstr_open_dom
  let A_ret : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖}
  have hAret_cl : IsClosed A_ret := by
    rw [show A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩ ⋂ m : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} by ext u; simp [A_ret]]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun m => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hAret_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAret_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  -- Compact radius cap `Z_hi` and quadratic cusp `Z_cusp`:
  let K_hi : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ {v : Euc 2 | 1 + ε_cap ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * Sph.ε_punc})
  let K_cusp_2 : Set (Euc 2 × Euc 2) :=
    (A_ret ∩ Metric.closedBall u_seam r_cusp) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * Sph.ε_punc) ∩
      {p : Euc 2 × Euc 2 | 1 ≤ ‖p.2‖ ∧ ‖p.1 - u_seam‖ ≤ C_cusp * (‖p.2‖ - 1) ^ 2}
  let K_cusp : Set Euc4 := euc2ProdToEuc4 '' K_cusp_2
  have hKhi_sub : K_hi ⊆ U_ret := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩; exact hUret_sub ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  have hKcusp_sub : K_cusp ⊆ U_ret := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨⟨hu, _⟩, hv⟩, _⟩, rfl⟩; exact hUret_sub ⟨(u, v), ⟨hu, hv⟩, rfl⟩
  have hZhi_cl : IsClosed (F_str '' K_hi) := by
    have hV_cpt : IsCompact {v : Euc 2 | 1 + ε_cap ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * Sph.ε_punc} :=
      (isCompact_closedBall (0 : Euc 2) (1 + 2 * Sph.ε_punc)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun _ hv => mem_closedBall_zero_iff.mpr hv.2
    exact ((hAret_cpt.prod hV_cpt).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hFstr_cd.continuousOn.mono hKhi_sub) |>.isClosed
  have hZcusp_cl : IsClosed (F_str '' K_cusp) := by
    have hC_cpt : IsCompact K_cusp_2 :=
      ((hAret_cpt.inter_right isClosed_closedBall).prod (isCompact_closedBall (0 : Euc 2) (1 + 2 * Sph.ε_punc))).of_isClosed_subset
        (((hAret_cl.inter isClosed_closedBall).prod isClosed_closedBall).inter
          ((isClosed_le continuous_const continuous_snd.norm).inter
            (isClosed_le (continuous_fst.sub continuous_const).norm
              (continuous_const.mul ((continuous_snd.norm.sub continuous_const).pow 2)))))
        inter_subset_left
    exact ((hC_cpt.image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hFstr_cd.continuousOn.mono hKcusp_sub)).isClosed
  let Zextra : Set M := cdx25B_allLocalAndCollar S1 k ∪ (F_str '' K_hi ∪ F_str '' K_cusp)
  have hZextra_cl : IsClosed Zextra := (cdx25B_allLocalAndCollar_closed S1 k).union (hZhi_cl.union hZcusp_cl)
  have hZextra_clear : ∀ u v : Euc 2, u ∈ cdx25B_strictBase S1 k → ‖v‖ ≤ 1 → F_str (euc2ProdToEuc4 (u, v)) ∉ Zextra := fun u v hu hv => by
    have huv_U : euc2ProdToEuc4 (u, v) ∈ U_ret :=
      hUret_sub ⟨(u, v), ⟨⟨hu.1.le, fun m => (hu.2 m).le⟩, mem_closedBall_zero_iff.mpr (by linarith [Sph.hε_pos])⟩, rfl⟩
    rintro (hloc | (⟨_, ⟨⟨u', v'⟩, ⟨hu', hv1, hv2⟩, rfl⟩, hEq⟩ | ⟨_, ⟨⟨u', v'⟩, ⟨⟨⟨hu', _⟩, hv'⟩, hv1, hcusp⟩, rfl⟩, hEq⟩))
    · exact cdx25B_straightened_strict_clear_localAndCollar hCL Sph.toS31CSub25PuncturedDualSphere u v hu hv hloc
    · have heq := hFstr_inj (hUret_sub ⟨(u', v'), ⟨hu', mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩) huv_U hEq
      have hv_eq : v' = v := by simpa only [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM heq
      rw [hv_eq] at hv1; linarith
    · have heq := hFstr_inj (hUret_sub ⟨(u', v'), ⟨hu', hv'⟩, rfl⟩) huv_U hEq
      have hu_eq : u' = u := by simpa only [childBAnn_euc4Fst_mk] using congrArg euc4FstCLM heq
      have hv_eq : v' = v := by simpa only [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM heq
      rw [hu_eq, hv_eq] at hv1 hcusp
      have hv_one : ‖v‖ = 1 := le_antisymm hv hv1
      rw [hv_one, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hcusp
      have hu_s : u = u_seam := sub_eq_zero.mp (norm_le_zero_iff.mp hcusp)
      have hdj : ‖u_seam - (S1.C k).u j‖ = (S1.δ k).1 j := by
        dsimp only [u_seam]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C k).size_pos (S1.δ k) j).le,
          norm_eq_one_of_boundaryS1 z_seam, mul_one]
      have hlt := hu.2 j; rw [hu_s, hdj] at hlt; exact lt_irrefl _ hlt
  obtain ⟨H, t, R, U, F, ht0, htT, hR1, _, _, _, _, _, _, hHsnd, hHfix,
    ⟨δB, hδB, hGermB⟩, hGermA, hIn, _, _, _, _, hDisjExtra, _,
    ⟨Ψ, y, d, _, hd, _, hΨa, hΨb, _, ⟨e_band, he_band, hRlo, hRhi_b, hBand⟩⟩⟩ :=
    cdx25B_exactCore_clear_base_annulus_of_strict_patch Body k Sph hFull own hOwn hRetNS j z_seam hTbase0
      hZextra_cl hZextra_clear hW hRoom hSmall
  -- Build `Sph'` and `A : Cdx25BTurnReadyChart M` directly with `A.t = t, A.R = R, A.e_band = e_band`:
  obtain ⟨Sph', hx, hΦ, hε, hρ, hcore, hmap, _, hOpen⟩ :=
    cdx25B_sphere_puncture_in_germ Sph (lt_min hδB Sph.hρ_pos)
  have hArrEq (u v : Euc 2) (hu : u ∈ Metric.closedBall Sph'.x_hit.1 Sph'.ρ_punc) :
      H.toEquiv (euc2ProdToEuc4 (u, v)) = Sph'.Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) := by
    rw [hΦ]; apply hGermB; rw [← hx]; exact Metric.closedBall_subset_ball (hρ.trans_le (min_le_left _ _)) hu
  obtain ⟨V, hV, hVdom, hVcd, hVbij, hVinj⟩ :=
    cdx25B_relative_chart_regular Sph'.toS31CSub25PuncturedDualSphere H hHsnd hHfix
  have hBandDom : cdx25B_turnBand Ψ y d R e_band ⊆ V := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨p, ⟨hp, hq⟩, rfl⟩, hv⟩, rfl⟩
    refine hVdom ⟨(Ψ.toEquiv p, v), ⟨(hBand p hp hq v hv.1 hv.2).1, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
    rw [hε]; linarith [Sph.hε_pos, hv.2]
  have hArrDom : cdx25B_turnArrival Sph' ⊆ V := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hVdom ⟨(u, v), ⟨Sph'.hBox_ret u (Metric.closedBall_subset_closedBall (by linarith [Sph'.hρ_lt_box, Sph'.hρ_pos]) hu),
      mem_closedBall_zero_iff.mpr (by linarith [Sph'.hε_pos, hv.2])⟩, rfl⟩
  have hArrImg : ((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) '' cdx25B_turnArrival Sph' ⊆
      ((S1.B.base k).F (S1.ρ k) ∘ Sph'.Φ_str.toEquiv) '' cdx25B_turnArrival Sph' := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, congrArg ((S1.B.base k).F (S1.ρ k)) (hArrEq u v hu).symm⟩
  let A : Cdx25BTurnReadyChart M :=
    { H := H, Frel := (S1.B.base k).F (S1.ρ k) ∘ H.toEquiv, Ψ := Ψ, t := t, y := y, d := d, R := R, e_band := e_band, U := V }
  have hA : A.Valid Body k Sph' j z_seam T_base W := by
    refine ⟨rfl, ht0, htT, hd, he_band, hRlo, hε.symm ▸ hRhi_b, hΨa, hx.symm ▸ hΨb,
      hGermA, hArrEq, hV, union_subset hBandDom hArrDom, hVcd, hVbij, hVinj, ?_, ?_, ?_,
      Sph'.hArr_disj_obs.mono_left hArrImg⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨p, ⟨hp, hq⟩, rfl⟩, hv⟩, rfl⟩, rfl⟩ hb
      exact (hBand p hp hq v hv.1 hv.2).2.1 (by rcases hb with (((h1 | h2) | h3) | h4)
                                                · exact Or.inl (Or.inl (Or.inl h1))
                                                · exact Or.inl (Or.inl (Or.inr (Or.inl h2)))
                                                · exact Or.inl (Or.inr h3)
                                                · exact Or.inr h4)
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨p, ⟨hp, hq⟩, rfl⟩, hv⟩, rfl⟩, rfl⟩ hb
      exact (hBand p hp hq v hv.1 hv.2).2.2 (hOpen hb)
    · apply Sph'.hOpen_disj_innerShell.symm.mono_left
      exact hArrImg.trans (Set.image_mono (Set.image_mono (Set.prod_mono
        (fun u hu => ⟨(Sph'.hBox_ret _ (Metric.closedBall_subset_closedBall (by linarith [Sph'.hρ_lt_box, Sph'.hρ_pos]) hu)).1.le,
          fun m => ((Sph'.hBox_ret _ (Metric.closedBall_subset_closedBall (by linarith [Sph'.hρ_lt_box, Sph'.hρ_pos]) hu)).2 m).le⟩)
        Subset.rfl)))
  -- Evaluate `hDisjExtra` at `a_seam := u_seam + t • z_seam.1` and `v := R • e0` (`F (e0, 0)`):
  have ha_eq : (S1.C k).u j + ((S1.δ k).1 j + t) • z_seam.1 = u_seam + t • z_seam.1 := by
    dsimp only [u_seam]; rw [add_smul]; abel
  let a_seam := (S1.C k).u j + ((S1.δ k).1 j + t) • z_seam.1
  have ha_dist : ‖a_seam - u_seam‖ = t := by
    rw [show a_seam - u_seam = t • z_seam.1 by dsimp only [a_seam]; rw [ha_eq, add_sub_cancel_left],
      norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
  have ha_ball : a_seam ∈ Metric.closedBall u_seam r_cusp := by
    rw [Metric.mem_closedBall, dist_eq_norm, ha_dist]; linarith
  have ha_not_box : a_seam ∉ Metric.ball Sph.x_hit.1 Sph.r_str_box := fun h =>
    Set.disjoint_left.mp hBox_disj ha_ball (Metric.ball_subset_closedBall h)
  let e0_b : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]⟩
  have hRe0_norm : ‖R • e0_b.1‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 e0_b, mul_one]
  have ha_strict : a_seam ∈ cdx25B_strictBase S1 k := by
    have hp := hBand (WithLp.toLp 2 ![-(1 / 4 : ℝ), y]) (by simp; linarith) (by simp; linarith)
      (R • e0_b.1) (by rw [hRe0_norm]; linarith) (by rw [hRe0_norm]; linarith)
    rw [hΨa] at hp; exact hp.1
  have hpt_not_extra : F_str (euc2ProdToEuc4 (a_seam, R • e0_b.1)) ∉ Zextra := by
    have h1 : F (euc2ProdToEuc4 (e0_b.1, 0)) = F_str (euc2ProdToEuc4 (a_seam, R • e0_b.1)) := by
      rw [hIn e0_b]; dsimp only [F_str, Function.comp_apply, a_seam]; rw [Sph.hΦ_fix_out _ _ ha_not_box]
    rw [← h1]
    refine Set.disjoint_left.mp hDisjExtra ⟨euc2ProdToEuc4 (e0_b.1, 0), ?_, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 e0_b]
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 e0_b]; norm_num
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num
  have hR_lt_cap : R < 1 + ε_cap := by
    by_contra hge
    exact hpt_not_extra (Or.inr (Or.inl ⟨euc2ProdToEuc4 (a_seam, R • e0_b.1),
      ⟨(a_seam, R • e0_b.1), ⟨⟨ha_strict.1.le, fun m => (ha_strict.2 m).le⟩,
        by rw [hRe0_norm]; exact le_of_not_gt hge, by rw [hRe0_norm]; linarith [Sph.hε_pos]⟩, rfl⟩, rfl⟩))
  have ht_gt_cusp : C_cusp * (R - 1) ^ 2 < t := by
    by_contra hle
    exact hpt_not_extra (Or.inr (Or.inr ⟨euc2ProdToEuc4 (a_seam, R • e0_b.1),
      ⟨(a_seam, R • e0_b.1), ⟨⟨⟨⟨ha_strict.1.le, fun m => (ha_strict.2 m).le⟩, ha_ball⟩,
        mem_closedBall_zero_iff.mpr (by rw [hRe0_norm]; linarith [Sph.hε_pos])⟩,
        by rw [hRe0_norm]; linarith, by rw [ha_dist, hRe0_norm]; exact le_of_not_gt hle⟩, rfl⟩, rfl⟩))
  have hsq_lt : (R - e_band - 1) ^ 2 ≤ (R - 1) ^ 2 := by nlinarith only [he_band, hRlo]
  have hcusp_band : C_cusp * (R - e_band - 1) ^ 2 < t := by nlinarith only [ht_gt_cusp, hsq_lt, hCcusp0]
  exact ⟨Sph', hx, hΦ, hε, hρ.trans_le (min_le_right _ _), hcore, hmap, hOpen, A, hA, hR_lt_cap,
    hcusp_band, hHsnd, hHfix, hVdom,
    fun p hp0 hp1 => (hBand p hp0 hp1 (R • e0_b.1) (by rw [hRe0_norm]; linarith) (by rw [hRe0_norm]; linarith)).1⟩

end SeamDiscAndCuspTurn

#print axioms childBAnn_seamDisc_clear_allFixed
#print axioms childBAnn_baseTurnReady_with_cuspClear

end Poincare4DModern.Core
