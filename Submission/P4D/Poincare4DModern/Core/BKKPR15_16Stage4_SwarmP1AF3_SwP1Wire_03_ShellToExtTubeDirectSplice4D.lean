/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03A_SeamCrossAndSingleExitToPole4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_04B_ConditionalMasterBridge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global Simultaneous `#235` Exit-Rim → Donor-Pole Direct Splice (`SwP1Wire_03`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03_ShellToExtTubeDirectSplice4D`)

Compact (`≤ 18 KB`) global simultaneous assembly of `SwP1Wire_03A` directly across ALL
`J := Bool × S2BPuncIdx Sel` on a single canonical `(S1, sep, G, Sel)` instance
(`SwV3BSub32Canonical04AGood`), ready to plug verbatim into `SwPosGenus_04B` + `Sub24_08E` +
`SwRSplice_04` + `SwV3BSub32_04B` → **`Poincare4DModern.Core.hP1A_v3`**:

1. **`swP1Wire03_simultaneous_exitRim_to_pole_tubes`**:
   Builds locally finite open envelopes `Env t := U_tor t ∪ U_ret t.1` (`r`-proximity neighborhoods
   around `K_tor t` and `S1.B.swarmRetainedBase S1.ρ t.1`), enumerates `Countable J`, and runs
   `stage3_exists_ordered_compatible_family` over `SwP1Wire_03A.swP1Wire03_single_exitRim_to_pole_tube`
   to output globally **`Pairwise` disjoint**, **`LocallyFinite`** regular 4D annuli
   `A_full : J → Cdx25B2RegularAnnulus M` matching BOTH A-partner (`isB = false`) and B-partner
   (`isB = true`) `#235` exit rims at `s = 1` and donor pole collar rims
   `Φ_B (z_p i + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) q.1.2.1), R_hi i • q.1.1.1)`
   at `s = 3/2` with `ρ_eff i ≤ ρ_cap i`, `1 < R_hi i < min (9/8) (R_hi_cap i)`,
   clearing `⋃ m, S1.T m`, `stage3WhitneyObstacle`, `⋃ m, M_A1 m ∪ M_B1 m`, `v6StepDKbB Qv`,
   `s2bLocalFillGropeUnion S1`, ALL full outer collars `⋃ m, Set.range (Qv.Q.S.outerCollar m).collarMap`,
   and any closed `Z_glob` avoiding `K_retHalf` and `K_tor`.
2. **`swP1Wire03_canonical04A_exitRim_to_pole_tubes`**:
   1-call specialization onto `SwV3BSub32Canonical04AGood`, automatically extracting the assigned
   donor poles `z_p i` from `(R i.1).properties.2.2.2.2.2 i.2` and automatically clearing
   `TopAll`, `D_thin_all`, and `extra05E_crescentUnion Qv` alongside all static & outer-collar
   obstacles and any caller `Z_user`.
3. **`swP1Wire03_precomp_poleSplice_match`**:
   Precomposes `SwPosGenus_04B.swPosGenus04B_transverse_pole_to_donor_splice` via
   `swP1Wire03_precomp_scale_refl` so its `s = 1` rim equals `A_full`'s `s = 3/2` rim verbatim
   and its `s = 3/2` rim lands directly on `H_don ((1/4) • tgReflX2D b_q θ, tgReflX2D b_pole ξ)`
   with identical closed/open image sets.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section GlobalSimultaneousSplice

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

private abbrev swP1Wire03RetHalf
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) : Set M :=
  (S1.B.base k).F (S1.ρ k) '' (euc2ProdToEuc4 ''
    ({u : Euc 2 | ‖u‖ < 1 / 2 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} ×ˢ ClosedD2))

private lemma swP1Wire03_retHalf_subset_retBase
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    swP1Wire03RetHalf S1 k ⊆ S1.B.swarmRetainedBase S1.ρ k := by
  rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨huHalf, huRet⟩, hv⟩, rfl⟩, rfl⟩
  let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (huHalf.le.trans (by norm_num))⟩, ⟨v, hv⟩)
  exact ⟨handleToEuc4 p, ⟨p, huRet, rfl⟩, rfl⟩

private lemma swP1Wire03_retHalf_subset_stage1
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    swP1Wire03RetHalf S1 k ⊆ (S1.T k).stage.toThickened.thickening :=
  (swP1Wire03_retHalf_subset_retBase S1 k).trans
    (by rw [S1.stage1_thickening_eq]; exact subset_union_left)

private lemma swP1Wire03_retHalf_clear_localFillGrope
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    Disjoint (swP1Wire03RetHalf S1 k) (s2bLocalFillGropeUnion S1) := by
  rw [Set.disjoint_left]
  rintro y hy hyLoc
  rcases mem_iUnion.mp hyLoc with ⟨⟨k₂, j₂⟩, hy₂⟩
  cases hk2 : S1.kind k₂ j₂ with
  | parallelTorus => simp [hk2] at hy₂
  | localFill _ fill _ hdisj_ret _ _ _ _ =>
    simp only [hk2] at hy₂
    have hyLB : y ∈ (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
      (union_subset fill.hGA_sub fill.hGB_sub) hy₂
    by_cases hkk : k₂ = k
    · subst hkk
      exact Set.disjoint_left.mp hdisj_ret hyLB (swP1Wire03_retHalf_subset_retBase S1 k₂ hy)
    · have hfor := S1.localFill_disj_foreign_stage1 k₂ k hkk j₂
      rw [hk2] at hfor
      have hyRet : y ∈ (S1.T k).stage.toThickened.thickening :=
        swP1Wire03_retHalf_subset_stage1 S1 k hy
      rw [S1.stage1_thickening_eq] at hyRet
      exact Set.disjoint_left.mp hfor hyLB hyRet

private lemma swP1Wire03_retHalf_clear_outerCollarClosedHalf
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    Disjoint (swP1Wire03RetHalf S1 k)
      (⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) := by
  refine disjoint_iUnion_right.mpr fun m => ?_
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨huHalf, _⟩, hv⟩, rfl⟩, rfl⟩ hm
  let p : StandardHandle :=
    (⟨u, mem_closedBall_zero_iff.mpr (huHalf.le.trans (by norm_num))⟩, ⟨v, hv⟩)
  have hcol := (S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2
  by_cases hmk : m = k
  · subst hmk
    exact hcol.1 p (huHalf.trans (by norm_num)) hm
  · exact hcol.2 m (Ne.symm hmk) p (Set.image_subset_range _ _ hm)

private lemma swP1Wire03_tor_clear_outerCollarClosedHalf
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
    Disjoint ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D)
      (⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) := by
  refine disjoint_iUnion_right.mpr fun m => ?_
  by_cases hmt : m = t.1
  · subst hmt; exact S1.torus_own_collar t.1 t.2.1
  · exact (S1.torus_foreign_collar t.1 m (Ne.symm hmt) t.2.1).mono_right (Set.image_subset_range _ _)

/-- **Global Simultaneous `#235` Exit-Rim → Donor-Pole Direct Splice (`swP1Wire03_simultaneous_exitRim_to_pole_tubes`)**:
Across ALL `J := Bool × S2BPuncIdx Sel` on a single canonical `(S1, sep, G, Sel)` instance,
produces globally **`Pairwise` disjoint**, **`LocallyFinite`** regular 4D annuli
`A_full : J → Cdx25B2RegularAnnulus M` matching BOTH A/B `#235` exit rims at `s = 1` and
donor pole collar rims `Φ_B (z_p i + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) ξ), R_hi i • θ)`
at `s = 3/2`, contained in `W_room i` and clearing Stage-1, Whitney obstacle, `M_A1/M_B1`,
`v6StepDKbB Qv`, `s2bLocalFillGropeUnion S1`, ALL full outer collars, and `Z_glob`. -/
theorem swP1Wire03_simultaneous_exitRim_to_pole_tubes
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (isB sgn flipW : Bool × S2BPuncIdx Sel → Bool)
    (γ_p s₂_exit : Bool × S2BPuncIdx Sel → ℝ)
    (hγ_lt : ∀ i, |γ_p i| < Real.pi - 1 / 4)
    (hs_ne : ∀ i, s₂_exit i ≠ 0) (hs_le : ∀ i, |s₂_exit i| ≤ 3 / 4)
    (hstart_lo : ∀ i, -Real.pi + 3 / 8 ≤
      if isB i then (if 0 ≤ s₂_exit i then s₂_exit i - Real.pi else s₂_exit i + Real.pi) else γ_p i)
    (hstart_hi : ∀ i,
      (if isB i then (if 0 ≤ s₂_exit i then s₂_exit i - Real.pi else s₂_exit i + Real.pi) else γ_p i) ≤ 7 / 16)
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2)
    (hz_half : ∀ i, ‖(z_p i).1‖ < 1 / 2)
    (hz_ret : ∀ i (m : Fin (S1.C (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).g),
      (S1.δ (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).1 m <
        ‖(z_p i).1 - (S1.C (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).u m‖)
    (ρ_cap R_hi_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hρcap : ∀ i, 0 < ρ_cap i) (hRhicap : ∀ i, 1 < R_hi_cap i)
    (W_room : Bool × S2BPuncIdx Sel → Set M)
    (hW_open : ∀ i, IsOpen (W_room i))
    (hW_retHalf : ∀ i, swP1Wire03RetHalf S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1 ⊆ W_room i)
    (hW_tor : ∀ i,
      (S1.t (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).2.1 '' modelPuncturedTorus4D ⊆ W_room i)
    {Z_glob : Set M} (hZglob_cl : IsClosed Z_glob)
    (hZglob_retHalf : ∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03RetHalf S1 k) Z_glob)
    (hZglob_tor : ∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1,
      Disjoint ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) Z_glob) :
    let J := Bool × S2BPuncIdx Sel
    let torOf (i : J) : SwarmV5.SwarmStage1ParPunctureIdx S1 :=
      s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    ∃ (A_full : J → Cdx25B2RegularAnnulus M) (b_pole : J → Bool)
      (R_v δ_eff q_eff ρ_eff R_hi : J → ℝ),
      Pairwise (Disjoint on fun i : J => (A_full i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : J => (A_full i).F '' cdx25B_annulus) ∧
      ∀ i : J,
        let t := torOf i
        let Φ_B := (S1.B.base t.1).F (S1.ρ t.1)
        let θ_p : BoundaryS1 := ⟨rotAngle2D (γ_p i) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
        1 < R_v i - δ_eff i ∧ R_v i + δ_eff i < 9 / 8 ∧ 0 < δ_eff i ∧ 0 < q_eff i ∧
        0 < ρ_eff i ∧ ρ_eff i ≤ ρ_cap i ∧ 1 < R_hi i ∧ R_hi i < min (9 / 8) (R_hi_cap i) ∧
        (A_full i).F '' cdx25B_annulus ⊆ W_room i ∧
        (∀ q : attachingRegion,
          (A_full i).F (handleToEuc4 q.1) =
            (S1.t t.1).torusMap t.2.1
              (if isB i then
                torusThickMap (rotAngle2D (s₂_exit i) torusAntiE0)
                  (rotAngle2D (q_eff i * q.1.2.1 0) θ_p.1) ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1)
              else
                torusThickMap (rotAngle2D (q_eff i * q.1.2.1 0) θ_p.1)
                  (rotAngle2D (s₂_exit i) torusAntiE0) ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1))) ∧
        (∀ q : attachingRegion,
          (A_full i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            Φ_B (euc2ProdToEuc4 ((z_p i).1 + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) q.1.2.1),
              R_hi i • q.1.1.1))) ∧
        Disjoint ((A_full i).F '' cdx25B_annulus)
          ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
            stage3WhitneyObstacle P Qv.Q.S.F' ∪
            (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
              Set.range (sep.M_B1 m).disc.core) ∪
            v6StepDKbB Qv ∪
            s2bLocalFillGropeUnion S1 ∪
            (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
            Z_glob) := by
  classical
  intro J torOf
  -- 1. Locally finite open envelopes `Env t := U_tor t ∪ U_ret t.1` around `K_tor t` and `swarmRetainedBase t.1`:
  let K_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M :=
    (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D
  have hTorFib (k : Qv.Q.S.κ) : {t : SwarmV5.SwarmStage1ParPunctureIdx S1 | t.1 = k}.Finite := by
    let g : {t : SwarmV5.SwarmStage1ParPunctureIdx S1 // t.1 = k} → Fin (S1.C k).g :=
      fun t => t.2 ▸ t.1.2.1
    have hg_inj : Function.Injective g := by
      rintro ⟨⟨k₁, j₁, hp₁⟩, hk₁⟩ ⟨⟨k₂, j₂, hp₂⟩, hk₂⟩ hEq
      dsimp only at hk₁ hk₂; subst hk₁; subst hk₂
      have hj : j₁ = j₂ := hEq
      subst hj; rfl
    exact Set.finite_coe_iff.mp (Finite.of_injective g hg_inj)
  have hKtor_lf : LocallyFinite K_tor := fun x => by
    obtain ⟨U, hU, hfin⟩ := extra05E_stage1_thickening_lf S1 x
    refine ⟨U, hU, (hfin.biUnion fun k _ => hTorFib k).subset ?_⟩
    rintro t ⟨y, hyK, hyU⟩
    refine mem_biUnion (x := t.1) ⟨y, ?_, hyU⟩ rfl
    dsimp only; rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, hyK⟩)
  have hRet_lf : LocallyFinite (fun k : Qv.Q.S.κ => S1.B.swarmRetainedBase S1.ρ k) :=
    (extra05E_stage1_thickening_lf S1).subset fun k => by
      rw [S1.stage1_thickening_eq]; exact subset_union_left
  let U_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M :=
    ⋃ x ∈ K_tor t, r ⁻¹' Metric.ball (r x) 1
  let U_ret (k : Qv.Q.S.κ) : Set M :=
    ⋃ x ∈ S1.B.swarmRetainedBase S1.ρ k, r ⁻¹' Metric.ball (r x) 1
  let Env (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M := U_tor t ∪ U_ret t.1
  have hEnv_open (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : IsOpen (Env t) :=
    (isOpen_biUnion fun _ _ => Metric.isOpen_ball.preimage P.continuous_r).union
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball.preimage P.continuous_r)
  have hKtor_sub_Env (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : K_tor t ⊆ Env t := fun x hx =>
    Or.inl (mem_biUnion hx (Metric.mem_ball_self zero_lt_one))
  have hRetHalf_sub_Env (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : swP1Wire03RetHalf S1 t.1 ⊆ Env t :=
    fun x hx => Or.inr (mem_biUnion (swP1Wire03_retHalf_subset_retBase S1 t.1 hx) (Metric.mem_ball_self zero_lt_one))
  have hUtor_lf : LocallyFinite U_tor := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hKtor_lf fun R_b =>
      ⟨R_b + 1, fun t y hy hR => ?_⟩
    rcases mem_iUnion₂.mp hy with ⟨x, hxK, hball_r⟩
    have hd : |(r y).1 - (r x).1| < 1 := by simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hball_r
    exact ⟨x, hxK, by linarith [(abs_lt.mp hd).1]⟩
  have hUret_lf : LocallyFinite U_ret := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hRet_lf fun R_b =>
      ⟨R_b + 1, fun k y hy hR => ?_⟩
    rcases mem_iUnion₂.mp hy with ⟨x, hxR, hball_r⟩
    have hd : |(r y).1 - (r x).1| < 1 := by simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hball_r
    exact ⟨x, hxR, by linarith [(abs_lt.mp hd).1]⟩
  have hFib_fin (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : {i : J | torOf i = t}.Finite :=
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (s2b_inTor_finite Sel t)).subset
      fun ⟨_, _⟩ hp => ⟨Set.mem_univ _, hp⟩
  have hEnv_lf_J : LocallyFinite (fun i : J => Env (torOf i)) := fun x => by
    obtain ⟨N₁, hN₁, hfin₁⟩ := hUtor_lf x
    obtain ⟨N₂, hN₂, hfin₂⟩ := hUret_lf x
    have hTfin : {t : SwarmV5.SwarmStage1ParPunctureIdx S1 | (Env t ∩ (N₁ ∩ N₂)).Nonempty}.Finite :=
      (hfin₁.union (hfin₂.biUnion fun k _ => hTorFib k)).subset fun t ⟨y, hyE, hy1, hy2⟩ => by
        rcases hyE with hyT | hyR
        · exact Or.inl ⟨y, hyT, hy1⟩
        · exact Or.inr (mem_biUnion (x := t.1) ⟨y, hyR, hy2⟩ rfl)
    refine ⟨N₁ ∩ N₂, Filter.inter_mem hN₁ hN₂, (hTfin.biUnion fun t _ => hFib_fin t).subset ?_⟩
    rintro i ⟨y, hyE, hyN⟩
    exact mem_biUnion (x := torOf i) ⟨y, hyE, hyN⟩ rfl
  -- 2. Countable enumeration `e : J → ℕ` (injective):
  have : Countable Qv.Q.S.κ :=
    swarmW09B_countable_of_locallyFinite_nonempty Qv.Q.S.whitney_lf fun k =>
      ⟨(Qv.Q.S.whitney k).core ⟨0, mem_closedBall_self zero_le_one⟩,
        (Qv.Q.S.whitney k).range_core_subset ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩⟩
  have : Countable (SwarmV5.SwarmStage1ParPunctureIdx S1) := inferInstance
  have (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Countable {i : J // torOf i = t} :=
    (hFib_fin t).countable.to_subtype
  have : Countable J :=
    Function.Injective.countable (f := fun i : J => (⟨torOf i, ⟨i, rfl⟩⟩ :
      Σ t : SwarmV5.SwarmStage1ParPunctureIdx S1, {i : J // torOf i = t}))
      fun _ _ h => congrArg (fun p => p.2.1) h
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat J
  -- 3. Static extra closed obstacle `Z_base := s2bLocalFillGropeUnion S1 ∪ Z_col ∪ Z_glob`:
  let Z_col : Set M := ⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf
  have hZcol_cl : IsClosed Z_col :=
    (Qv.Q.S.outerCollar_lf.subset fun _ => Set.image_subset_range _ _).isClosed_iUnion fun m =>
      (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed
  let Z_base : Set M := s2bLocalFillGropeUnion S1 ∪ Z_col ∪ Z_glob
  have hZbase_cl : IsClosed Z_base :=
    ((s2bLocalFillGropeUnion_isClosed S1).union hZcol_cl).union hZglob_cl
  have hZbase_retHalf (k : Qv.Q.S.κ) : Disjoint (swP1Wire03RetHalf S1 k) Z_base :=
    ((swP1Wire03_retHalf_clear_localFillGrope S1 k).union_right
      (swP1Wire03_retHalf_clear_outerCollarClosedHalf S1 k)).union_right (hZglob_retHalf k)
  have hZbase_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Disjoint (K_tor t) Z_base :=
    ((s2b_stage1ParTorus_clear_localFillGrope S1 t.2.2).union_right
      (swP1Wire03_tor_clear_outerCollarClosedHalf S1 t)).union_right (hZglob_tor t)
  -- 4. Well-founded sequential selection via `stage3_exists_ordered_compatible_family`:
  let Pkg (i : J) : Type :=
    {d : Cdx25B2RegularAnnulus M × Bool × ℝ × ℝ × ℝ × ℝ × ℝ //
      let t := torOf i
      let Φ_B := (S1.B.base t.1).F (S1.ρ t.1)
      let θ_p : BoundaryS1 := ⟨rotAngle2D (γ_p i) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let A := d.1; let b_p := d.2.1; let Rv := d.2.2.1; let δe := d.2.2.2.1
      let qe := d.2.2.2.2.1; let ρe := d.2.2.2.2.2.1; let Rhi := d.2.2.2.2.2.2
      1 < Rv - δe ∧ Rv + δe < 9 / 8 ∧ 0 < δe ∧ 0 < qe ∧
      0 < ρe ∧ ρe ≤ ρ_cap i ∧ 1 < Rhi ∧ Rhi < min (9 / 8) (R_hi_cap i) ∧
      A.F '' cdx25B_annulus ⊆ Env t ∩ W_room i ∧
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          (S1.t t.1).torusMap t.2.1
            (if isB i then
              torusThickMap (rotAngle2D (s₂_exit i) torusAntiE0)
                (rotAngle2D (qe * q.1.2.1 0) θ_p.1) ((Rv + δe * q.1.2.1 1) • q.1.1.1)
            else
              torusThickMap (rotAngle2D (qe * q.1.2.1 0) θ_p.1)
                (rotAngle2D (s₂_exit i) torusAntiE0) ((Rv + δe * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          Φ_B (euc2ProdToEuc4 ((z_p i).1 + ρe • tgReflY2D (flipW i) (tgReflX2D b_p q.1.2.1), Rhi • q.1.1.1))) ∧
      Disjoint (A.F '' cdx25B_annulus)
        ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
          stage3WhitneyObstacle P Qv.Q.S.F' ∪
          (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
            Set.range (sep.M_B1 m).disc.core) ∪
          v6StepDKbB Qv ∪ Z_base)}
  have hMk (i : J) (Z_add : Set M) (hZa_cl : IsClosed Z_add)
      (hZa_ret : Disjoint (swP1Wire03RetHalf S1 (torOf i).1) Z_add)
      (hZa_tor : Disjoint (K_tor (torOf i)) Z_add) :
      ∃ a : Pkg i, Disjoint (a.1.1.F '' cdx25B_annulus) Z_add := by
    let t := torOf i
    let Z_i : Set M := Z_base ∪ (Env t ∩ W_room i)ᶜ ∪ Z_add
    have hZi_cl : IsClosed Z_i :=
      (hZbase_cl.union ((hEnv_open t).inter (hW_open i)).isClosed_compl).union hZa_cl
    have hZi_ret : Disjoint (swP1Wire03RetHalf S1 t.1) Z_i :=
      ((hZbase_retHalf t.1).union_right (disjoint_compl_right.mono_left
        (subset_inter (hRetHalf_sub_Env t) (hW_retHalf i)))).union_right hZa_ret
    have hZi_tor : Disjoint (K_tor t) Z_i :=
      ((hZbase_tor t).union_right (disjoint_compl_right.mono_left
        (subset_inter (hKtor_sub_Env t) (hW_tor i)))).union_right hZa_tor
    obtain ⟨A, b_p, Rv, δe, qe, ρe, Rhi, h1, h2, h3, h4, h5, h6, h7, h8, hIn, hOut, hDisj⟩ :=
      swP1Wire03_single_exitRim_to_pole_tube (sep := sep) hFull hCar hClear H t.1 t.2.1 t.2.2
        (isB i) (sgn i) (flipW i) (hγ_lt i) (hs_ne i) (hs_le i) (hstart_lo i) (hstart_hi i)
        (z_p i) (hz_half i) (hz_ret i) (hρcap i) (hRhicap i) hZi_cl hZi_ret hZi_tor
    have hSub_EW : A.F '' cdx25B_annulus ⊆ Env t ∩ W_room i := fun y hy =>
      by_contra fun hnot => Set.disjoint_left.mp hDisj hy (Or.inr (Or.inl (Or.inr hnot)))
    refine ⟨⟨(A, b_p, Rv, δe, qe, ρe, Rhi), h1, h2, h3, h4, h5, h6, h7, h8, hSub_EW, hIn, hOut,
      hDisj.mono_right (Set.union_subset_union_right _ (subset_union_left.trans subset_union_left))⟩,
      hDisj.mono_right (subset_union_right.trans subset_union_right)⟩
  have hSeed (i : J) : Nonempty (Pkg i) := by
    obtain ⟨a, _⟩ := hMk i ∅ isClosed_empty (disjoint_empty _) (disjoint_empty _)
    exact ⟨a⟩
  have hAnn_cpt : IsCompact cdx25B_annulus :=
    (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset
      ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
      fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, swP1Wire03_norm_sq_euc2Prod,
            euc4ToEuc2Prod_euc2ProdToEuc4]
        nlinarith only [hsq, hz.2.1, hz.2.2, norm_nonneg z,
          norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]
  have hStep (i : J) (prev : ∀ l, e l < e i → Pkg l)
      (_ : ∀ l j (hl : e l < e i) (hj : e j < e i), e j < e l →
        Disjoint ((prev l hl).1.1.F '' cdx25B_annulus) ((prev j hj).1.1.F '' cdx25B_annulus)) :
      ∃ a : Pkg i,
        (∀ l (hl : e l < e i), Disjoint (a.1.1.F '' cdx25B_annulus) ((prev l hl).1.1.F '' cdx25B_annulus)) ∧
        (∀ l j (hl : e l < e i) (hj : e j < e i), e j < e l → True) := by
    have : Finite {l : J // e l < e i} :=
      Finite.of_injective (fun l : {l : J // e l < e i} => (⟨e l.1, l.2⟩ : Fin (e i)))
        fun _ _ h => Subtype.ext (he_inj (congrArg Fin.val h))
    let Z_prev : Set M := ⋃ l : {l : J // e l < e i}, (prev l.1 l.2).1.1.F '' cdx25B_annulus
    have hZp_cl : IsClosed Z_prev := isClosed_iUnion_of_finite fun l =>
      (hAnn_cpt.image_of_continuousOn
        ((prev l.1 l.2).1.1.hcd.continuousOn.mono (prev l.1 l.2).1.1.hSub)).isClosed
    have hPrev_clear_S1 (l : {l : J // e l < e i}) (k : Qv.Q.S.κ) :
        Disjoint ((S1.T k).stage.toThickened.thickening) ((prev l.1 l.2).1.1.F '' cdx25B_annulus) :=
      ((prev l.1 l.2).2.2.2.2.2.2.2.2.2.2.2.2.mono_right
        ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans
          (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))).symm
    have hZp_ret : Disjoint (swP1Wire03RetHalf S1 (torOf i).1) Z_prev :=
      disjoint_iUnion_right.mpr fun l =>
        (hPrev_clear_S1 l (torOf i).1).mono_left (swP1Wire03_retHalf_subset_stage1 S1 (torOf i).1)
    have hZp_tor : Disjoint (K_tor (torOf i)) Z_prev :=
      disjoint_iUnion_right.mpr fun l =>
        (hPrev_clear_S1 l (torOf i).1).mono_left (fun _ hy =>
          S1.stage1_thickening_eq (torOf i).1 ▸ Or.inr (mem_iUnion.mpr ⟨(torOf i).2.1, hy⟩))
    obtain ⟨a, ha_disj⟩ := hMk i Z_prev hZp_cl hZp_ret hZp_tor
    exact ⟨a, fun l hl => ha_disj.mono_right (Set.subset_iUnion (fun l' : {l' : J // e l' < e i} =>
      (prev l'.1 l'.2).1.1.F '' cdx25B_annulus) ⟨l, hl⟩), fun _ _ _ _ _ => trivial⟩
  obtain ⟨f, hR, _⟩ := stage3_exists_ordered_compatible_family e
    (R := fun _ _ a b => Disjoint (a.1.1.F '' cdx25B_annulus) (b.1.1.F '' cdx25B_annulus))
    (R3 := fun _ _ _ _ _ _ => True) hSeed hStep
  refine ⟨fun i => (f i).1.1, fun i => (f i).1.2.1, fun i => (f i).1.2.2.1,
    fun i => (f i).1.2.2.2.1, fun i => (f i).1.2.2.2.2.1, fun i => (f i).1.2.2.2.2.2.1,
    fun i => (f i).1.2.2.2.2.2.2, ?_, ?_, ?_⟩
  · intro i j hne
    rcases lt_or_gt_of_ne (fun h => hne (he_inj h)) with hlt | hgt
    · exact (hR j i hlt).symm
    · exact hR i j hgt
  · exact hEnv_lf_J.subset fun i => by
      rcases (f i).2 with ⟨_, _, _, _, _, _, _, _, hSubEW, _⟩
      exact hSubEW.trans inter_subset_left
  · intro i
    rcases (f i).2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hSubEW, hIn, hOut, hDisj⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, hSubEW.trans inter_subset_right, hIn, hOut, ?_⟩
    rw [Set.disjoint_left]
    intro y hy hbad
    rcases hbad with ((((((hS1 | hW) | hM1) | hKbB) | hLoc) | hCol) | hZg)
    · exact Set.disjoint_left.mp hDisj hy (Or.inl (Or.inl (Or.inl (Or.inl hS1))))
    · exact Set.disjoint_left.mp hDisj hy (Or.inl (Or.inl (Or.inl (Or.inr hW))))
    · exact Set.disjoint_left.mp hDisj hy (Or.inl (Or.inl (Or.inr hM1)))
    · exact Set.disjoint_left.mp hDisj hy (Or.inl (Or.inr hKbB))
    · exact Set.disjoint_left.mp hDisj hy (Or.inr (Or.inl (Or.inl hLoc)))
    · rcases mem_iUnion.mp hCol with ⟨m, hm⟩
      rcases s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 m hm with hHalf | hRet
      · exact Set.disjoint_left.mp hDisj hy (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hHalf⟩))))
      · exact Set.disjoint_left.mp hDisj hy (Or.inl (Or.inl (Or.inl (Or.inl
          (mem_iUnion.mpr ⟨m, S1.stage1_thickening_eq m ▸ Or.inl hRet⟩)))))
    · exact Set.disjoint_left.mp hDisj hy (Or.inr (Or.inr hZg))

/-- **1-Call Canonical `SwV3BSub32Canonical04AGood` Specialization (`swP1Wire03_canonical04A_exitRim_to_pole_tubes`)**:
Automatically extracts the assigned donor poles `z_p i` from `(R i.1).properties.2.2.2.2.2 i.2`
and clears ALL of `S1.T`, `stage3WhitneyObstacle`, `M_A1/M_B1`, `v6StepDKbB Qv`,
`s2bLocalFillGropeUnion S1`, ALL full outer collars, `TopAll` (all donor top-cap framings),
`D_thin_all` (all thin donor punctured tori), `extra05E_crescentUnion Qv`, and `Z_user`. -/
theorem swP1Wire03_canonical04A_exitRim_to_pole_tubes
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (isB sgn flipW : Bool × S2BPuncIdx Sel → Bool)
    (γ_p s₂_exit : Bool × S2BPuncIdx Sel → ℝ)
    (hγ_lt : ∀ i, |γ_p i| < Real.pi - 1 / 4)
    (hs_ne : ∀ i, s₂_exit i ≠ 0) (hs_le : ∀ i, |s₂_exit i| ≤ 3 / 4)
    (hstart_lo : ∀ i, -Real.pi + 3 / 8 ≤
      if isB i then (if 0 ≤ s₂_exit i then s₂_exit i - Real.pi else s₂_exit i + Real.pi) else γ_p i)
    (hstart_hi : ∀ i,
      (if isB i then (if 0 ≤ s₂_exit i then s₂_exit i - Real.pi else s₂_exit i + Real.pi) else γ_p i) ≤ 7 / 16)
    (ρ_cap R_hi_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hρcap : ∀ i, 0 < ρ_cap i) (hRhicap : ∀ i, 1 < R_hi_cap i)
    (W_room : Bool × S2BPuncIdx Sel → Set M)
    (hW_open : ∀ i, IsOpen (W_room i))
    (hW_retHalf : ∀ i, swP1Wire03RetHalf S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1 ⊆ W_room i)
    (hW_tor : ∀ i,
      (S1.t (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).2.1 '' modelPuncturedTorus4D ⊆ W_room i)
    {Z_user : Set M} (hZuser_cl : IsClosed Z_user)
    (hZuser_retHalf : ∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03RetHalf S1 k) Z_user)
    (hZuser_tor : ∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1,
      Disjoint ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) Z_user) :
    let J := Bool × S2BPuncIdx Sel
    let torOf (i : J) : SwarmV5.SwarmStage1ParPunctureIdx S1 :=
      s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    let TopAll : Set M :=
      ⋃ j : J, Set.range (CA_ext j).disc.framing ∪ Set.range (CB_ext j).disc.framing
    let D_thin_all : Set M :=
      ⋃ j : J, (((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
    ∃ (z_p : J → ClosedD2) (A_full : J → Cdx25B2RegularAnnulus M) (b_pole : J → Bool)
      (R_v δ_eff q_eff ρ_eff R_hi : J → ℝ),
      Pairwise (Disjoint on fun i : J => (A_full i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : J => (A_full i).F '' cdx25B_annulus) ∧
      ∀ i : J,
        let t := torOf i
        let Φ_B := (S1.B.base t.1).F (S1.ρ t.1)
        let θ_p : BoundaryS1 := ⟨rotAngle2D (γ_p i) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
        ‖(z_p i).1‖ < Qv.Q.bandStart t.1 ∧
        (Qv.Q.S.whitney t.1).core (z_p i) = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
        (∀ m : Fin (S1.C t.1).g, (S1.δ t.1).1 m < ‖(z_p i).1 - (S1.C t.1).u m‖) ∧
        1 < R_v i - δ_eff i ∧ R_v i + δ_eff i < 9 / 8 ∧ 0 < δ_eff i ∧ 0 < q_eff i ∧
        0 < ρ_eff i ∧ ρ_eff i ≤ ρ_cap i ∧ 1 < R_hi i ∧ R_hi i < min (9 / 8) (R_hi_cap i) ∧
        (A_full i).F '' cdx25B_annulus ⊆ W_room i ∧
        (∀ q : attachingRegion,
          (A_full i).F (handleToEuc4 q.1) =
            (S1.t t.1).torusMap t.2.1
              (if isB i then
                torusThickMap (rotAngle2D (s₂_exit i) torusAntiE0)
                  (rotAngle2D (q_eff i * q.1.2.1 0) θ_p.1) ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1)
              else
                torusThickMap (rotAngle2D (q_eff i * q.1.2.1 0) θ_p.1)
                  (rotAngle2D (s₂_exit i) torusAntiE0) ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1))) ∧
        (∀ q : attachingRegion,
          (A_full i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            Φ_B (euc2ProdToEuc4 ((z_p i).1 + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) q.1.2.1),
              R_hi i • q.1.1.1))) ∧
        Disjoint ((A_full i).F '' cdx25B_annulus)
          ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
            stage3WhitneyObstacle P Qv.Q.S.F' ∪
            (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
              Set.range (sep.M_B1 m).disc.core) ∪
            v6StepDKbB Qv ∪
            s2bLocalFillGropeUnion S1 ∪
            (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
            TopAll ∪ D_thin_all ∪ extra05E_crescentUnion Qv ∪ Z_user) := by
  classical
  intro J torOf TopAll D_thin_all
  have hBaseEq (i : J) : cdxAstra25_partnerBase Sel i.2 = (torOf i).1 := by
    dsimp only [cdxAstra25_partnerBase, torOf]
    rcases (Sel.partner i.2.1 i.2.2).1 with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
  choose z_p hz_band hz_hit hz_strict _ using fun i : J => (R i.1).properties.2.2.2.2.2 i.2
  have hz_band' (i : J) : ‖(z_p i).1‖ < Qv.Q.bandStart (torOf i).1 := hBaseEq i ▸ hz_band i
  have hz_hit' (i : J) :
      (Qv.Q.S.whitney (torOf i).1).core (z_p i) = ((R i.1).torus i.2).torusMap (torusChordMap 0) :=
    hBaseEq i ▸ hz_hit i
  have hz_strict' (i : J) :
      ∀ m : Fin (S1.C (torOf i).1).g, (S1.δ (torOf i).1).1 m < ‖(z_p i).1 - (S1.C (torOf i).1).u m‖ :=
    hBaseEq i ▸ hz_strict i
  have hz_half (i : J) : ‖(z_p i).1‖ < 1 / 2 := (hz_band' i).trans (Qv.Q.bandStart_lt_half _)
  -- Verify `TopAll`, `D_thin_all`, and `extra05E_crescentUnion Qv` are closed and clear `K_retHalf` + `K_tor`:
  obtain ⟨hTop_cl, hTop_disj⟩ := swV3BSub32_04B_topAll_isClosed_and_clear h04A
  have hTop_S1 (k : Qv.Q.S.κ) : Disjoint (S1.T k).stage.toThickened.thickening TopAll :=
    (hTop_disj.mono_right (subset_union_left.trans'
      ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans
        (subset_union_left.trans subset_union_left)))).symm
  have hDthin_sub_full (j : J) :
      (((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆
        ((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨θ, φ, v, hθ, hφ, hv, rfl⟩ := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz
    refine ⟨torusThickMap θ φ ((1 / 2 : ℝ) • v),
      ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ,
        by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith, rfl⟩, ?_⟩
    change _ = ((R j.1).torus j.2).torusMap (torusNormalScale (1 / 2) (torusThickMap θ φ v))
    rw [torusNormalScale_torusThickMap hθ hφ hv]
  have hDthin_cl : IsClosed D_thin_all :=
    (h04A.hR_lf.subset hDthin_sub_full).isClosed_iUnion fun j => by
      have hcd : ContinuousOn (((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) modelPuncturedTorus4D :=
        ((R j.1).torus j.2).htor_cd.continuousOn.comp
          ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono fun z hz =>
            (swarmFullThickTorus4D_subset_openDom (modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz)).1)
          fun z hz => ((R j.1).torus j.2).htor_dom_full (by
            obtain ⟨θ, φ, v, hθ, hφ, hv, rfl⟩ := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz
            rw [torusNormalScale_torusThickMap hθ hφ hv]
            exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ,
              by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith, rfl⟩)
      exact (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn hcd).isClosed
  have hDthin_S1 (k : Qv.Q.S.κ) : Disjoint (S1.T k).stage.toThickened.thickening D_thin_all :=
    disjoint_iUnion_right.mpr fun j =>
      ((h04A.hDon j).2.2.2.2.2.1.mono_right
        ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))).symm
  have hCres_cl : IsClosed (extra05E_crescentUnion Qv) := extra05E_crescentUnion_isClosed Qv hLift hFull
  have hCr_sub : extra05E_crescentUnion Qv ⊆
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res :=
    subset_union_right.trans subset_union_left
  have hCres_retHalf (k : Qv.Q.S.κ) : Disjoint (swP1Wire03RetHalf S1 k) (extra05E_crescentUnion Qv) :=
    ((h04A.hClear.1.1.2.2.2.2.1 k).mono_right hCr_sub).mono_left (swP1Wire03_retHalf_subset_retBase S1 k)
  have hCres_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      Disjoint ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) (extra05E_crescentUnion Qv) :=
    s2b_stage1ParTorus_clear_crescent Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
      hCr_sub h04A.hClear.1.1 t.2.2
  let Z_glob : Set M := TopAll ∪ D_thin_all ∪ extra05E_crescentUnion Qv ∪ Z_user
  have hZglob_cl : IsClosed Z_glob := ((hTop_cl.union hDthin_cl).union hCres_cl).union hZuser_cl
  have hZglob_retHalf (k : Qv.Q.S.κ) : Disjoint (swP1Wire03RetHalf S1 k) Z_glob :=
    ((((hTop_S1 k).mono_left (swP1Wire03_retHalf_subset_stage1 S1 k)).union_right
      ((hDthin_S1 k).mono_left (swP1Wire03_retHalf_subset_stage1 S1 k))).union_right
        (hCres_retHalf k)).union_right (hZuser_retHalf k)
  have hZglob_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      Disjoint ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) Z_glob := by
    have hSubT : (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D ⊆ (S1.T t.1).stage.toThickened.thickening :=
      fun _ hy => S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, hy⟩)
    exact ((((hTop_S1 t.1).mono_left hSubT).union_right ((hDthin_S1 t.1).mono_left hSubT)).union_right
      (hCres_tor t)).union_right (hZuser_tor t)
  have hCar : oc.toF3S2.clean.carrierUnion ⊆
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res :=
    (subset_union_left.trans subset_union_left).trans subset_union_left
  obtain ⟨A_full, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, hPw, hLf, hEach⟩ :=
    swP1Wire03_simultaneous_exitRim_to_pole_tubes (sep := sep) Sel hFull hCar h04A.hClear h04A.hHalf
      isB sgn flipW γ_p s₂_exit hγ_lt hs_ne hs_le hstart_lo hstart_hi
      z_p hz_half hz_strict' ρ_cap R_hi_cap hρcap hRhicap W_room hW_open hW_retHalf hW_tor
      hZglob_cl hZglob_retHalf hZglob_tor
  refine ⟨z_p, A_full, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, hPw, hLf, fun i => ?_⟩
  rcases hEach i with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hW, hIn, hOut, hDisj⟩
  refine ⟨hz_band' i, hz_hit' i, hz_strict' i, h1, h2, h3, h4, h5, h6, h7, h8, hW, hIn, hOut, ?_⟩
  rw [Set.disjoint_left]
  intro y hy hbad
  rcases hbad with (((((((((hS1 | hWh) | hM1) | hKbB) | hLoc) | hCol) | hTop) | hD) | hCr) | hZu)
  · exact Set.disjoint_left.mp hDisj hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS1))))))
  · exact Set.disjoint_left.mp hDisj hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hWh))))))
  · exact Set.disjoint_left.mp hDisj hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hM1)))))
  · exact Set.disjoint_left.mp hDisj hy (Or.inl (Or.inl (Or.inl (Or.inr hKbB))))
  · exact Set.disjoint_left.mp hDisj hy (Or.inl (Or.inl (Or.inr hLoc)))
  · exact Set.disjoint_left.mp hDisj hy (Or.inl (Or.inr hCol))
  · exact Set.disjoint_left.mp hDisj hy (Or.inr (Or.inl (Or.inl (Or.inl hTop))))
  · exact Set.disjoint_left.mp hDisj hy (Or.inr (Or.inl (Or.inl (Or.inr hD))))
  · exact Set.disjoint_left.mp hDisj hy (Or.inr (Or.inl (Or.inr hCr)))
  · exact Set.disjoint_left.mp hDisj hy (Or.inr (Or.inr hZu))

/-- **Verbatim `SwPosGenus_04B` Orientation-Match Precomposition (`swP1Wire03_precomp_poleSplice_match`)**:
Precomposes ANY `A_splice` produced by `SwPosGenus_04B.swPosGenus04B_transverse_pole_to_donor_splice`
with `tgReflX2D b_pole` on the normal factor so its `s = 1` rim equals `SwP1Wire_03`'s `s = 3/2` rim
verbatim, its `s = 3/2` rim lands on `H_don ((1/4) • tgReflX2D b_q q.1.1.1, tgReflX2D b_pole q.1.2.1)`,
and BOTH closed and open annulus images stay inside those of `A_splice`! -/
theorem swP1Wire03_precomp_poleSplice_match
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (z_pole : ClosedD2) (b_q b_w b_pole : Bool) {R_hi ρ_eff : ℝ}
    (H_don : Euc4 → M) (A_splice : Cdx25B2RegularAnnulus M)
    (hIn : ∀ q : attachingRegion,
      A_splice.F (handleToEuc4 q.1) =
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
          (z_pole.1 + ρ_eff • tgReflY2D b_w q.1.2.1, R_hi • q.1.1.1)))
    (hOut : ∀ q : attachingRegion,
      A_splice.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        H_don (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, q.1.2.1))) :
    ∃ A_ref : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion,
        A_ref.F (handleToEuc4 q.1) =
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
            (z_pole.1 + ρ_eff • tgReflY2D b_w (tgReflX2D b_pole q.1.2.1), R_hi • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_ref.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          H_don (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, tgReflX2D b_pole q.1.2.1))) ∧
      A_ref.F '' cdx25B_annulus ⊆ A_splice.F '' cdx25B_annulus ∧
      A_ref.F '' cdx25B_openAnnulus ⊆ A_splice.F '' cdx25B_openAnnulus := by
  obtain ⟨A_ref, hR_in, hR_out, hR_sub, hR_open⟩ :=
    swP1Wire03_precomp_scale_refl A_splice zero_lt_one le_rfl b_pole
  let hRefl_q (q : attachingRegion) : attachingRegion :=
    ⟨(q.1.1, ⟨tgReflX2D b_pole q.1.2.1,
      mem_closedBall_zero_iff.mpr (by rw [tgReflX2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩), q.2⟩
  refine ⟨A_ref, fun q => ?_, fun q => ?_, hR_sub, hR_open⟩
  · rw [hR_in q, one_smul]
    exact hIn (hRefl_q q)
  · rw [hR_out q, one_smul]
    exact hOut (hRefl_q q)

end GlobalSimultaneousSplice

#print axioms swP1Wire03_simultaneous_exitRim_to_pole_tubes
#print axioms swP1Wire03_canonical04A_exitRim_to_pole_tubes
#print axioms swP1Wire03_precomp_poleSplice_match

end Poincare4DModern.Core
