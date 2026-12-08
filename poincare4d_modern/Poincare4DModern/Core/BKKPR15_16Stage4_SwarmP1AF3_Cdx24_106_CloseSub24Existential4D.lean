import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_105B_ThreePassAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_01A_Slot1Audit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_03A2_Stage0ParCapFamily4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_03B2_Round1StepBFamily4D

/-!
# Frontier #3 `Sub2.4` Closure — Module 106: Unconditional Existential `Sub2.4` Closure (`k = 0`)
(`BKKPR15_16Stage4_SwarmP1AF3_Cdx24_106_CloseSub24Existential4D`)

Closes `Sub2.4` unconditionally (`k = 1 → 0`) into untouched frozen `Poincare4DModern.Core.hP1A_v3`
with ZERO `sorry`, ZERO new Frontier versions, and ZERO frozen-file modifications:
- `cdx24_existential_sub24_uncond : Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred`
- `cdx24_hP1A_v3_of_sub25_uncond : V0Sub2_5_Stage2GropeResolution_V3 → Poincare4DModern.Core.hP1A_v3`
- `cdx24_hP1A_v3_of_v15_slots23_uncond : V0D03StageAwareCaseAChoice_ClosedLoc → V0D04JointCaseAR2BV3AndChildB → Poincare4DModern.Core.hP1A_v3`

Chains `sub24_slabClear_nativeFill_r1SlabQuarter` → `Cdx24_105B.cdx24_exists_monotone_threePass_data` →
`sub24_stage0_clean_family_exists` → `s24c_stageB_collar_and_raw_fill` →
`Sub24_06C3.sub24_pass01_rawFamily_preserve_bodyAndBoxes` →
`Sub24_06C2.sub24_pass2A_rawFamily_narrowShell` →
`Sub24Trim_02D.sub24Trim_pass2B_rawFamily_to_exact_sep`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Sub24Closure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma cdx24_stage1ClearV3_closedLoc_mono_eps
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε' ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hle : ∀ i, ε' i ≤ ε i)
    (h : V0Stage1ClearV3_ClosedLoc ε' Z_extra S1) :
    V0Stage1ClearV3_ClosedLoc ε Z_extra S1 :=
  ⟨⟨⟨fun x =>
      let hx := h.1.1.1 x
      ⟨hx.1, hx.2.1, hx.2.2.1,
        lt_of_lt_of_le hx.2.2.2.1 (hle _),
        lt_of_lt_of_le hx.2.2.2.2 (hle _)⟩,
      h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1, h.1.1.2.2.2.2.1, h.1.1.2.2.2.2.2⟩,
    h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩,
   h.2⟩

/-- **Unconditional Existential `Sub2.4` Closure (`cdx24_existential_sub24_uncond`)**:
Inhabits `Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred` with zero sorrys and
strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem cdx24_existential_sub24_uncond :
    Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx oc probe ε hε hεA
  have hFull := hEx.toFull
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε_eff : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i => min (ε i) (ε₀ i)
  have hε_eff_pos : ∀ i, 0 < ε_eff i := fun i => lt_min (hε i).1 (hε₀ i).1
  have hε_eff_le : ∀ i, ε_eff i ≤ ε i := fun i => min_le_left _ _
  have hε_eff_le0 : ∀ i, ε_eff i ≤ ε₀ i := fun i => min_le_right _ _
  have hε_eff : ∀ i, 0 < ε_eff i ∧ ε_eff i ≤ 1 / 4 := fun i =>
    ⟨hε_eff_pos i, (hε_eff_le i).trans (hε i).2⟩
  have hε_eff_A : ∀ l, ε_eff ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l =>
    (hε_eff_le _).trans (hεA l)
  obtain ⟨S1, hClearCL', sph, boxSpec, G_all, G_base, hClass, hBbox_eq,
      hForBbox_disj_ret, hForBbox_disj_sph, hLo_clear, hHi_in_out⟩ :=
    cdx24_exists_monotone_threePass_data η_fill Qv hLift hEx oc probe ε_eff hε_eff_pos
  let Z_extra : Set M := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆ Z_extra :=
    Set.subset_union_left.trans Set.subset_union_left
  have hProbe_sub : probe.Z_probe ⊆ Z_extra :=
    Set.subset_union_right.trans Set.subset_union_left
  have hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra := Set.subset_union_right
  have hClearCar := extra05E_stage1Clear_mono_Z hCar_sub hClearCL'.1.1
  -- Stage 0 + Step B: clean parallel subcap family and raw fillings inside `< (1 / 4) * R`
  let F := extra05E_combinedCapFamily hε_eff S1 (fun x => ⟨(hClearCar.1 x).2.2.2.1, (hClearCar.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx, label := F.label, sgn := F.sgn, offset := F.offset, width := F.width
    offset_le := F.offset_le, width_pos := F.width_pos, width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_eff_le0 (F.label a))
    finite_fiber := F.finite_fiber }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε_eff hε_eff_A S1
    hClearCar pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClearCar C0
  -- Pass 0 + Pass 1 (`< (1 / 4) * R → < (3 / 10) * R`): clear boxes & `.localFill` balls
  obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, hf₁_s⟩ :=
    sub24_pass01_rawFamily_preserve_bodyAndBoxes Qv hLift hFull oc S1 hClearCL'.2 boxSpec hClass C0 B
  have hf₁_d_2A : ∀ i, Disjoint (f₁ i '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪
        s24cLocalFillUnion S1 ∪ ⋃ m : Qv.Q.S.κ, (G_all m).B_box) := fun i => by
    have hBaseSub : s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ⊆
        extra05_bodyAndNeckSlabObs Qv :=
      s24cBaseObs_subset_bodyAndNeckSlab Qv hLift (sub24_narrowClosedShellUnionC_sub_shell Qv (1 / 256))
    have hBoxEq : (⋃ m : Qv.Q.S.κ, (G_all m).B_box) = ⋃ m : Qv.Q.S.κ, (boxSpec m).B_box := by
      congr 1; funext m; exact hBbox_eq m
    rw [hBoxEq]
    exact (hf₁_d i).mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ hBaseSub))
  -- Pass 2A (`< (3 / 10) * R → < (7 / 20) * R`): clear all retained bases
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩ :=
    sub24_pass2A_rawFamily_narrowShell Qv hLift hFull oc probe hCar_sub hProbe_sub hCresc_sub
      S1 hClearCL'.1.1 hClearCL'.2 (1 / 256) sph G_all hForBbox_disj_ret hForBbox_disj_sph
      C0 B f₁ hf₁_c hf₁_b hf₁_d_2A hf₁_s
  -- Pass 2B (`< (7 / 20) * R → < (2 / 5) * R`): clear all `.parallelTorus` necks → exact `Extra05Round1SeparatedCapsV2`!
  have hSep : Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) :=
    sub24Trim_pass2B_rawFamily_to_exact_sep Qv hLift hFull oc S1 hCar_sub hCresc_sub hClearCL' sph
      (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 512) (by norm_num : (1 / 512 : ℝ) ≤ 1 / 256)
      hLo_clear hHi_in_out G_base hZsl_cl hZsl_disj C0 B f₂ hf₂_c hf₂_b hf₂_d hf₂_s
  exact ⟨S1, cdx24_stage1ClearV3_closedLoc_mono_eps hε_eff_le hClearCL', hSep⟩

/-- **Direct Elimination of `Sub2.4` (`k = 0`) into Untouched Frozen `hP1A_v3`** using
`V0Sub2_5_Stage2GropeResolution_V3` ONLY! -/
theorem cdx24_hP1A_v3_of_sub25_uncond
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Trim_hP1A_v3_of_existential_sub24_and_sub25
    sub24Prot_exists_v5_and_extraBodyDisc
    (fun _ _ _ _ _ _ _ _ hEx => hEx.toFull)
    cdx24_existential_sub24_uncond h25

/-- **Direct Elimination of `Sub2.4` (`k = 0`) into Untouched Frozen `hP1A_v3`** using
`Frontier_Swarm_V15`'s `Sub2.5` witness-chain slots ONLY! -/
theorem cdx24_hP1A_v3_of_v15_slots23_uncond
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Trim_hP1A_v3_of_existential_sub24_and_v15_sub25
    sub24Prot_exists_v5_and_extraBodyDisc
    (fun _ _ _ _ _ _ _ _ hEx => hEx.toFull)
    cdx24_existential_sub24_uncond hCaseA hJoint

end Sub24Closure

#print axioms cdx24_existential_sub24_uncond
#print axioms cdx24_hP1A_v3_of_sub25_uncond
#print axioms cdx24_hP1A_v3_of_v15_slots23_uncond

end Poincare4DModern.Core
