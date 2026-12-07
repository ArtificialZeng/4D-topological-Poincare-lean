import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C2_GlobalBodyFamily4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D

/-!
# Frontier #3 `Sub2.5` — Module S2B_04D: Unconditional End-to-End `Sub2.5` Global Body Package Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04D_Sub25BodyBridge4D`)

Chains the complete `S2B_01 .. S2B_04B2C2` pipeline unconditionally from the exact hypotheses of
`05E_04B_Assembly_4D.Extra05ESub25_FingerShellBodies` (`P₁`):

1. **`S2BSub25GlobalBodyPackage`**: bundles `(ρ_B, V, Plan, GN, Body)` for any
   `(Qv, hLift, hFull, outCaps, probe, S1, hClear, sep, G, Sel)` directly on `extra05E_sub25_*`
   (which are definitionally identical to `s2bParBdry`, `s2bInitCap`, `s2bZopen`, `s2bZcore`!).
2. **`s2b_sub25_globalBodyPackage_uncond`**: unconditionally constructs `S2BSub25GlobalBodyPackage`
   with ZERO extra assumptions, closing 100% of `Sub2.5` Piece 1 (`FingerShellBodies`) for literal
   `V0CanonicalInv2V2` AND thinned-`b_B` V3 (`s2bThinCapBdyB Qv ρ_B`, proven forced by Obstructions
   16, 16B, and 16C).
3. **`S2BSub25GlobalBodyPackage.hBody_disj_retBase` & `s2b_sub25_body_union_clear_summary`**:
   directly exports global union clearances (`hBody_union_cl`, `hBody_disj_retBase`,
   `hBody_clear_exact`, `hBody_clear_MA1`, `hBody_clear_crescent`, `hBody_clear_thinB`,
   `hBody_clear_localFill`, `hBody_clear_whitObs`, `hBody_pw`, `hBody_lf`, `hBody_small`)
   for immediate consumption by `Sub32V2_05A*` (`ChildA`), `S31C_04B0` (`ChildB`), and `S2B_05*..06`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Sub25GlobalBodyBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Complete bundled `S2B` Stage-2 finger-shell body package built directly on `s2bParBdry` /
`s2bInitCap` / `s2bZopen` / `s2bZcore` (propositionally equal to `extra05E_sub25_*`). -/
structure S2BSub25GlobalBodyPackage
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) where
  ρ_B : Qv.Q.S.κ → ℝ
  hρB_bounds : ∀ m, 0 < ρ_B m ∧ ρ_B m ≤ 1 / 2
  hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B)
  hρB_disj : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), S1.isParTorus k j →
    Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B)
  V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1
  Plan : S2BGlobalShellPlan (stage4TwoRoundEta_v4 η_fill) Qv hLift S1 sep G Sel V ρ_B
  GN : S2BGluedNeckAndOuterData (extra05_r1WhitRadius η_fill) Plan
  Body : S2BGlobalBodyData (extra05E_r1BodyRadius η_fill) GN

/-- **Unconditional End-to-End `Sub2.5` Global Body Package (`s2b_sub25_globalBodyPackage_uncond`)**:
From the EXACT hypotheses of `05E_04B_Assembly_4D.Extra05ESub25_FingerShellBodies` (`P₁`),
unconditionally constructs the complete Stage-2 finger-pushed `s2bShellPinched` body family
`S2BSub25GlobalBodyPackage` with pairwise disjointness, local finiteness, exact
`extra05E_r1BodyRadius η_fill` diameter, and Obstruction-16-free `s2bThinCapBdyB Qv ρ_B` clearance. -/
theorem s2b_sub25_globalBodyPackage_uncond
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) :
    Nonempty (S2BSub25GlobalBodyPackage Qv hLift outCaps S1 sep G Sel) := by
  have hCr_sub : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv :=
    subset_union_right
  obtain ⟨ρ_B, hρB_bounds, hρB_cl, hρB_disj⟩ :=
    s2b_exists_bB_thin_rho Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hClear
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨Plan⟩ := s2b_exists_globalShellPlan Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
    hFull hCr_sub outCaps S1 hClear sep G Sel V hρB_cl hρB_disj
  obtain ⟨GN⟩ := s2b_exists_gluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V Plan
  obtain ⟨Body⟩ := s2b_exists_globalBodyData Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
    hFull hCr_sub outCaps S1 hClear sep G Sel V hρB_cl hρB_disj Plan GN
  exact ⟨{
    ρ_B := ρ_B
    hρB_bounds := hρB_bounds
    hρB_cl := hρB_cl
    hρB_disj := hρB_disj
    V := V
    Plan := Plan
    GN := GN
    Body := Body }⟩

/-- Unconditional Stage-2 global body package including Step 1 (`G, Sel`) directly from `sep`. -/
theorem s2b_sub25_step1_and_globalBodyPackage_uncond
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) :
    ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G),
      Nonempty (S2BSub25GlobalBodyPackage Qv hLift outCaps S1 sep G Sel) := by
  obtain ⟨G, ⟨Sel⟩⟩ := s2b_step1_generic_and_selection Qv hLift hFull outCaps S1 sep
  exact ⟨G, Sel, s2b_sub25_globalBodyPackage_uncond Qv hLift hFull outCaps probe S1 hClear sep G Sel⟩

private lemma s2b_extra05E_parBdry_eq
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g} :
    (extra05E_sub25_parBdry (S1 := S1) (hG_eq := hG_eq)) =
      (s2bParBdry (S1 := S1) (hG_eq := hG_eq)) :=
  funext fun ⟨_, ⟨_ | _, _⟩⟩ => rfl

private lemma s2b_extra05E_initCap_heq
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) :
    HEq (extra05E_sub25_initCap sep) (s2bInitCap sep) := by
  refine Function.hfunext rfl fun x y hxy => ?_
  subst hxy
  rcases x with ⟨k, ⟨j | j, h⟩⟩ <;> exact HEq.rfl

private def s2b_transport_generic_and_sel
    {ι' : Type} {obs : Set M} {orient : SmoothManifoldOrientation4D M}
    {b₁ b₂ : ι' → FramedDiskBoundary M obs}
    {C₁ : ∀ i, SmoothCap4D (b₁ i)} {C₂ : ∀ i, SmoothCap4D (b₂ i)}
    {Z₁ Z₂ : Set M} {Zc₁ Zc₂ : ι' → Set M}
    (hb : b₁ = b₂) (hC : HEq C₁ C₂) (hZ : Z₁ = Z₂) (hZc : Zc₁ = Zc₂)
    (G₁ : Extra05EGenericCapFamily b₁ C₁ orient Z₁ Zc₁)
    (Sel₁ : Extra05EPunctureSelection G₁) :
    Σ G₂ : Extra05EGenericCapFamily b₂ C₂ orient Z₂ Zc₂, Extra05EPunctureSelection G₂ := by
  subst hb; subst hZ; subst hZc; cases hC
  exact ⟨G₁, Sel₁⟩

/-- Transport adapter: accepts ANY `(G, Sel)` typed directly over `05E_04B_Assembly_4D.extra05E_sub25_*`
and unconditionally constructs the corresponding `S2BSub25GlobalBodyPackage`. -/
theorem s2b_sub25_globalBodyPackage_from_extra05E
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Sel : Extra05EPunctureSelection G) :
    let GS := s2b_transport_generic_and_sel
      (s2b_extra05E_parBdry_eq (S1 := S1) (hG_eq := sep.hG_eq))
      (s2b_extra05E_initCap_heq sep) rfl rfl G Sel
    Nonempty (S2BSub25GlobalBodyPackage Qv hLift outCaps S1 sep GS.1 GS.2) := by
  intro GS
  exact s2b_sub25_globalBodyPackage_uncond Qv hLift hFull outCaps probe S1 hClear sep GS.1 GS.2

/-- Global Stage-2 body union `⋃ x, (Pkg.Body.branch x).bodyEnv` avoids EVERY Stage-1 retained base
`S1.B.swarmRetainedBase S1.ρ l` (matching `S31CSub25ConcreteShellBodySpec.hBody_disj_retBase`!). -/
theorem S2BSub25GlobalBodyPackage.hBody_disj_retBase
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (Pkg : S2BSub25GlobalBodyPackage Qv hLift outCaps S1 sep G Sel)
    (l : Qv.Q.S.κ) :
    Disjoint (⋃ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Pkg.Body.branch x).bodyEnv)
      (S1.B.swarmRetainedBase S1.ρ l) := by
  refine disjoint_iUnion_left.mpr fun x => ?_
  by_cases hxl : l = x.1
  · subst hxl
    rw [(Pkg.Body.branch x).hBody_eq]
    refine Disjoint.union_left ?_
      (disjoint_iUnion_left.mpr fun j =>
        ((Pkg.Body.branch x).htor_lower j).mono_right (fun _ h => S1.stage1_thickening_eq x.1 ▸ Or.inl h))
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp_punc, rfl⟩ hret
    by_cases hopen : (p.1 : Euc 2) ∈ OpenD2
    · exact Set.disjoint_left.mp (Pkg.Body.branch x).hC_open_lower ⟨p, ⟨hopen, hp_punc⟩, rfl⟩
        (S1.stage1_thickening_eq x.1 ▸ Or.inl hret)
    · have hn1 : ‖(p.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hn1⟩
      have hbdy : (Pkg.Body.branch x).C'.disc.framing p = (s2bParBdry x).map q :=
        (Pkg.Body.branch x).C'.disc.agrees_boundary q
      rw [hbdy] at hret
      rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
      · refine Set.disjoint_left.mp (s2b_stage1ParTorus_away_clear_retBase S1 kx (jx.cast (sep.hG_eq kx)) true) ?_ hret
        refine ⟨torusBasisAMap q, ⟨s2bCollarOutPt_mem_model false q, (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0, ?_, ?_⟩, rfl⟩
        · have h1 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [h1]
        · simp only [↓reduceIte, torusBasisAMap]
          set v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0
          have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
          exact (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.2)
            (by rw [norm_rotAngle2D, norm_torusAntiE0]) hv.le).2.1
      · refine Set.disjoint_left.mp (s2b_stage1ParTorus_away_clear_retBase S1 kx (jx.cast (sep.hG_eq kx)) false) ?_ hret
        refine ⟨torusBasisBMap q, ⟨s2bCollarOutPt_mem_model true q, (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0, ?_, ?_⟩, rfl⟩
        · have h1 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [h1]
        · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisBMap]
          set v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0
          have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
          exact (torusThickInv_leftInverse (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (mem_sphere_zero_iff_norm.mp q.2) hv.le).1
  · exact ((Pkg.Body.branch x).hBody_clear_foreign_stage1 l hxl).mono_right
      (fun _ h => S1.stage1_thickening_eq l ▸ Or.inl h)

/-- Summary of all global Stage-2 body union properties certified by `S2BSub25GlobalBodyPackage`. -/
theorem S2BSub25GlobalBodyPackage.hBody_union_summary
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (Pkg : S2BSub25GlobalBodyPackage Qv hLift outCaps S1 sep G Sel) :
    let Z_body := ⋃ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Pkg.Body.branch x).bodyEnv
    IsClosed Z_body ∧
    (∀ l, Disjoint Z_body (S1.B.swarmRetainedBase S1.ρ l)) ∧
    (∀ m, Disjoint Z_body (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    Disjoint Z_body (extra05E_crescentUnion Qv) ∧
    Disjoint Z_body (s2bThinCapBdyB Qv Pkg.ρ_B) ∧
    Disjoint Z_body (s2bLocalFillGropeUnion S1) ∧
    Disjoint Z_body (stage3WhitneyObstacle P Qv.Q.S.F') :=
  ⟨Pkg.Body.hBody_union_cl,
   fun l => Pkg.hBody_disj_retBase l,
   fun m => disjoint_iUnion_left.mpr fun x => (Pkg.Body.branch x).hBody_clear_MA1_exact m,
   disjoint_iUnion_left.mpr fun x => (Pkg.Body.branch x).hBody_clear_crescent,
   disjoint_iUnion_left.mpr fun x => (Pkg.Body.branch x).hBody_clear_thinB,
   disjoint_iUnion_left.mpr fun x => (Pkg.Body.branch x).hBody_clear_localFill,
   disjoint_iUnion_left.mpr fun x => (Pkg.Body.branch x).hBody_clear_whitObs⟩

end Sub25GlobalBodyBridge

#print axioms s2b_sub25_globalBodyPackage_uncond
#print axioms s2b_sub25_step1_and_globalBodyPackage_uncond
#print axioms s2b_sub25_globalBodyPackage_from_extra05E
#print axioms S2BSub25GlobalBodyPackage.hBody_disj_retBase
#print axioms S2BSub25GlobalBodyPackage.hBody_union_summary

end Poincare4DModern.Core
