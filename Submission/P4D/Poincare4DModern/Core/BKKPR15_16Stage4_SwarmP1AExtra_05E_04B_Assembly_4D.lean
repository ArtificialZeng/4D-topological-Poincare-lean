import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_03_GeneralPositionAndOuterClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B0_ScaleBudget4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` — Assembly Theorem (`V2` & `V3`)
(`BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D`)

End-to-end assembly theorem for `P1AExtraSub2_5_Stage2GropeResolution_V3` (yielding literal
`V0Round1WitnessV3` / `V0CanonicalInv2V3` from `V0_03B`) and `P1AExtraSub2_5_Stage2GropeResolution_V2`
(yielding literal `V0Round1WitnessV2` / `V0CanonicalInv2V2` from `05E_01` / `V0_01B`), consuming
ALL already-compiled `Sub2.5` infrastructure directly in its proof body:

1. **Unconditional Step 1 (`05E_03`)**:
   Constructs `G : Extra05EGenericCapFamily` and `Sel : Extra05EPunctureSelection G` unconditionally
   from `sep : Extra05Round1SeparatedCapsV2`, `hClear`, `hFull`, `outCaps`, `probe`, proving all 7
   obstacle closedness, local-finiteness, pairwise-boundary-disjointness, and core-clearance inputs.
2. **Modular `k = 3` Remaining Geometric Pieces**:
   - `P₁ = Extra05ESub25_FingerShellBodies`: builds the post-puncture Stage-2 body geometry
     (`Extra05ESub25BodyData`, mixing `.embedded` thinned caps and `.punctured` finger-pushed
     `S2B_04A1..04A5` pinched shell-torus bodies) with star-union envelopes, post-puncture
     `M_A1`/`exactDualCore`/`crescent` clearances, and V3 `b_B` open-body clearance;
   - `P₂ = Extra05ESub25_ChildACapFactory`: builds the L-tapered longitude top caps `CA` on every
     shell torus entering `sep.M_B1`/`sep.M_A1` with inner transverse `SwarmFilledPairing`s;
   - `P₃ = Extra05ESub25_ChildBCapFactory`: builds the meridian-tubed top caps `CB` sliding along
     `S1.T k_y` into localized `S_dual` with inner transverse `SwarmFilledPairing`s.
3. **Unconditional Diameter Budgeting (`05E_04B0`)**:
   Executes `extra05E_sub25_bodyCarrier_small`, `extra05E_sub25_childA_small`,
   `extra05E_sub25_childB_small`, and `extra05E_sub25_fullBranch_small` to certify `R.parSmall`,
   `W.hBody_small`, and `W.hTop_small` across ALL `.localFill`, `.embedded`, and `.punctured` branches.
4. **Unconditional Child-Preserving Stage-2 Assembly & Single Closed `Z_fill_r2` (`05E_02`)**:
   Executes `extra05E_stage2_of_pushedDown_branches_with_children`,
   `extra05E_filledPairing_of_eq_framing_extMap`, and `extra05E_closed_Zfill_of_pairings` to produce
   literal `(S2_r1, V0Round1WitnessV3)` and `(S2_r1, V0Round1WitnessV2)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Generic Local-Finiteness Helpers -/

section GenericLFHelpers

/-- Local finiteness of a controlled family `S : κ → Set M` whose members each meet a locally-finite
anchor family `F : κ → Set M`. -/
lemma extra05E_lf_of_control_and_meet
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {κ : Type*} {η : ControlRadius}
    (hr_cont : Continuous r) (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    {F S : κ → Set M} (hF_lf : LocallyFinite F)
    (hmeet : ∀ k : κ, (S k ∩ F k).Nonempty)
    (hsmall : ∀ k : κ, HasControlDiameter r η (S k)) :
    LocallyFinite S := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine locallyFinite_of_proper_r_proximity hr_cont hr_prop hF_lf ?_
  intro R
  obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic η R
  refine ⟨R + C, fun k x hx hxr => ?_⟩
  obtain ⟨y, hyS, hyF⟩ := hmeet k
  have hd' : |(r x).1 - (r y).1| ≤ C := by
    simpa [Subtype.dist_eq, Real.dist_eq] using (hsmall k x hx y hyS).le.trans (hC _ hxr)
  exact ⟨y, hyF, by linarith [(abs_le.mp hd').1]⟩

/-- Local finiteness of a fibered family `S : α → Set M` over a locally-finite base `B : κ → Set M`
whose fibers `π ⁻¹' {k}` are finite, and where each `S a` is bounded by `η` and meets `B (π a)`. -/
lemma extra05E_lf_of_finite_fiber_and_control
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {α κ : Type*} {η : ControlRadius}
    (hr_cont : Continuous r) (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    (π : α → κ) (hfin : ∀ k : κ, (π ⁻¹' {k}).Finite)
    {B : κ → Set M} (hB_lf : LocallyFinite B)
    {S : α → Set M}
    (hmeet : ∀ a : α, (S a ∩ B (π a)).Nonempty)
    (hsmall : ∀ a : α, HasControlDiameter r η (S a)) :
    LocallyFinite S := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let U (k : κ) : Set M := ⋃ a ∈ (π ⁻¹' {k}), S a
  have hU_lf : LocallyFinite U := by
    refine locallyFinite_of_proper_r_proximity hr_cont hr_prop hB_lf ?_
    intro R
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic η R
    refine ⟨R + C, fun k x hx hxr => ?_⟩
    rcases mem_iUnion₂.mp hx with ⟨a, ha_fib, hxa⟩
    have hπa : π a = k := ha_fib
    obtain ⟨y, hyS, hyB⟩ := hmeet a
    rw [hπa] at hyB
    have hd' : |(r x).1 - (r y).1| ≤ C := by
      simpa [Subtype.dist_eq, Real.dist_eq] using (hsmall a x hxa y hyS).le.trans (hC _ hxr)
    exact ⟨y, hyB, by linarith [(abs_le.mp hd').1]⟩
  intro x
  obtain ⟨V, hVx, hVfin⟩ := hU_lf x
  refine ⟨V, hVx, (hVfin.biUnion fun k _ => hfin k).subset ?_⟩
  rintro a ⟨y, hya, hyV⟩
  exact mem_biUnion ⟨y, mem_iUnion₂.mpr ⟨a, rfl, hya⟩, hyV⟩ rfl

end GenericLFHelpers

/-! ## Section 2: V3 `Sub2.5` Statement & Unconditional Step 1 (`05E_03`) -/

section Sub25V3StatementAndStep1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **V3 Sublemma `Sub2.5_V3` (`P1AExtraSub2_5_Stage2GropeResolution_V3`)**:
Identical to `P1AExtraSub2_5_Stage2GropeResolution_V2` except producing literal
`V0Round1WitnessV3` (adding `hGA_openBody_clear_bB` and `hGB_openBody_clear_bB` from `V0_03B`). -/
def P1AExtraSub2_5_Stage2GropeResolution_V3 : Prop :=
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
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        P1AStage4Stage1Clear ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1 →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)

/-- Monotonicity: `Sub2.5_V3` immediately implies `Sub2.5_V2`. -/
theorem extra05E_sub25_v2_of_v3
    (h25_v3 : P1AExtraSub2_5_Stage2GropeResolution_V3) :
    P1AExtraSub2_5_Stage2GropeResolution_V2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep
  obtain ⟨S2_r1, ⟨W3⟩⟩ := h25_v3 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep
  exact ⟨S2_r1, ⟨W3.toV2⟩⟩

/-- End-to-end V3 `Sub2` master reduction (`ExtraFull`, literal `V0CanonicalInv2V3`):
wires `Sub2.4_V2 + Sub2.5_V3 → P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`. -/
theorem swarmP1AExtra_05E_sub2_extraFull_v3_of_sub24_sub25v3
    (h24 : P1AExtraSub2_4_Round1CapSeparation_V2)
    (h25 : P1AExtraSub2_5_Stage2GropeResolution_V3) :
    P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨Z_sub24, hZ24_cl, hZ24_whit, hZ24_col, h24_build⟩ :=
    h24 η_fill Qv hLift hFull oc probe
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j =>
        exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
          (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hε_capA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l =>
    min_le_right _ _
  let Z_core : Set M :=
    oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let Z_extra : Set M := Z_core ∪ Z_sub24
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZextra_cl : IsClosed Z_extra := hZcore_cl.union hZ24_cl
  have hZextra_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right (hZ24_whit k)
  have hZextra_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right (hZ24_col k)
  refine ⟨ε, Z_extra, fun i => (hε_bounds i).1, hZextra_cl, hZextra_whit, hZextra_col,
    fun S1 hClearExtra => ?_⟩
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClearExtra.1 x).2.2.2.1, (hClearExtra.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx
    label := F.label
    sgn := F.sgn
    offset := F.offset
    width := F.width
    offset_le := F.offset_le
    width_pos := F.width_pos
    width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair, Z_slab, hZslab_cl, hZslab_disj, hFill⟩ := hSlabFill F₀
  obtain ⟨sep⟩ := h24_build hε_bounds hε_capA S1 hClearExtra pair Z_slab hZslab_cl hZslab_disj hFill
  exact h25 η_fill Qv hLift hFull oc probe hε_bounds hε_capA S1
    (extra05E_stage1Clear_mono_Z subset_union_left hClearExtra) sep

/-- Direct V3 `V0Sub2_Round1BranchHandoffExt` reduction (`ExtraFull`, `V0CanonicalInv2V3`). -/
theorem swarmP1AExtra_05E_sub2Ext_extraFull_v3_of_sub24_sub25v3
    (h24 : P1AExtraSub2_4_Round1CapSeparation_V2)
    (h25 : P1AExtraSub2_5_Stage2GropeResolution_V3) :
    V0Sub2_Round1BranchHandoffExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  v0_sub2Ext_of_sub2 (swarmP1AExtra_05E_sub2_extraFull_v3_of_sub24_sub25v3 h24 h25)

/-- Stage-1 thickenings `(S1.T l).stage.toThickened.thickening` are locally finite. -/
lemma extra05E_stage1_thickening_lf
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    LocallyFinite fun l : Qv.Q.S.κ => (S1.T l).stage.toThickened.thickening := by
  let a₀ : attachingRegion :=
    ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  exact extra05E_lf_of_control_and_meet P.continuous_r P.proper_r Qv.Q.S.whitney_lf
    (fun l => ⟨(Qv.Q.S.b_W l).map a₀, (S1.T l).stage.toThickened.bdry_subset ⟨a₀, rfl⟩,
      ⟨a₀.1, (Qv.Q.S.whitney l).agrees_boundary a₀⟩⟩)
    S1.stage1_small_capSep

/-- `sep.M_A1` framings are locally finite. -/
lemma extra05E_sep_MA1_lf
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) :
    LocallyFinite fun m : Qv.Q.S.κ => Set.range (sep.M_A1 m).disc.framing := by
  let a₀ : attachingRegion :=
    ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  exact extra05E_lf_of_control_and_meet P.continuous_r P.proper_r Qv.Q.transverse_lf
    (fun m => ⟨(preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map a₀,
      ⟨a₀.1, (sep.M_A1 m).disc.agrees_boundary a₀⟩,
      ((Qv.Q.transverseSurface m).body.basisA_subset _ ⟨a₀, rfl⟩ |>
        fun h => Or.inl (Or.inl h))⟩)
    sep.hMA1_small

/-- `sep.M_B1` framings are locally finite. -/
lemma extra05E_sep_MB1_lf
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) :
    LocallyFinite fun m : Qv.Q.S.κ => Set.range (sep.M_B1 m).disc.framing := by
  let a₀ : attachingRegion :=
    ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  exact extra05E_lf_of_control_and_meet P.continuous_r P.proper_r Qv.Q.transverse_lf
    (fun m => ⟨(preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map a₀,
      ⟨a₀.1, (sep.M_B1 m).disc.agrees_boundary a₀⟩,
      ((Qv.Q.transverseSurface m).body.basisB_subset _ ⟨a₀, rfl⟩ |>
        fun h => Or.inl (Or.inl h))⟩)
    sep.validMB1.hSmall

/-- Exact union identity for `M_A1 ∪ exactDualCore(M_B1)` showing it is closed! -/
lemma extra05E_isClosed_iUnion_MA1_exactDualCore
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) :
    IsClosed (⋃ m : Qv.Q.S.κ,
      Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hEq :
      (⋃ m : Qv.Q.S.κ,
        Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) =
      (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core) ∪
      (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) ∪
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    ext y; simp only [mem_union, mem_iUnion]
    constructor
    · rintro ⟨m, hA | hE⟩
      · exact Or.inl (Or.inl ⟨m, hA⟩)
      · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m)
          (sep.validMB1.hCollar m)] at hE
        rcases hE with hNS | ⟨u, _, rfl⟩
        · exact Or.inr ⟨m, hNS⟩
        · exact Or.inl (Or.inr ⟨m, u, rfl⟩)
    · rintro ((⟨m, hA⟩ | ⟨m, u, rfl⟩) | ⟨m, hNS⟩)
      · exact ⟨m, Or.inl hA⟩
      · exact ⟨m, Or.inr (Or.inr ⟨u, rfl⟩)⟩
      · refine ⟨m, Or.inr ?_⟩
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m)
          (sep.validMB1.hCollar m)]
        exact Or.inl hNS
  rw [hEq]
  have hMA_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core) :=
    ((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
      fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed
  have hMB_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) :=
    ((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
      fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed
  exact (hMA_cl.union hMB_cl).union
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1

/-- Canonical `Sub2.5` attaching boundary for a Stage-1 `.parallelTorus` branch index `x`. -/
def extra05E_sub25_parBdry
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
    FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') :=
  match x.2.1 with
  | .inl j => (S1.T x.1).stage.toThickened.basisA j
  | .inr j => (S1.T x.1).stage.toThickened.basisB j

/-- Canonical `Sub2.5` initial parallel cap `C₀ x` from `sep.C_parA` / `sep.C_parB`. -/
def extra05E_sub25_initCap
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    SmoothCap4D (extra05E_sub25_parBdry x) :=
  match x with
  | ⟨k, ⟨.inl j, h⟩⟩ => sep.C_parA k j h
  | ⟨k, ⟨.inr j, h⟩⟩ => sep.C_parB k j h

/-- Canonical `Sub2.5` open-disk obstacle `Z_open` for `05E_03.extra05E_exists_generic_capFamily`. -/
def extra05E_sub25_Zopen
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
    v0Stage4Obs Qv ∪ extra05E_crescentUnion Qv

/-- Canonical `Sub2.5` per-branch core obstacle `Z_core x` for `05E_03.extra05E_exists_generic_capFamily`. -/
def extra05E_sub25_Zcore
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Set M :=
  SwarmV5Close.v5cStage1ExtObstacle S1 x.1 ∪
    (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
      SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))

/-- **Unconditional Step 1 (`extra05E_sub25_step1_generic_and_selection`)**:
Runs `05E_03.extra05E_exists_generic_capFamily` and `05E_03.extra05E_select_punctures_of_generic`
unconditionally on `(sep.C_parA, sep.C_parB)` against `(Z_open, Z_core)`. -/
theorem extra05E_sub25_step1_generic_and_selection
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) :
    ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (extra05E_sub25_initCap sep) P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep),
      Nonempty (Extra05EPunctureSelection G) := by
  have hStage1_lf := extra05E_stage1_thickening_lf S1
  have hZopen_cl : IsClosed (extra05E_sub25_Zopen Qv S1) :=
    ((hStage1_lf.isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZcore_cl : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      IsClosed (extra05E_sub25_Zcore sep x) := fun x =>
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union
      (extra05E_isClosed_iUnion_MA1_exactDualCore sep)
  have hBdy_sub_Zopen : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Set.range (extra05E_sub25_parBdry x).map ⊆ extra05E_sub25_Zopen Qv S1 := by
    rintro ⟨k, ⟨j | j, h⟩⟩
    · exact ((S1.T k).stage.toThickened.basisA_subset j).trans
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))
    · exact ((S1.T k).stage.toThickened.basisB_subset j).trans
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))
  have hBdy_pw : Pairwise fun x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      Disjoint (Set.range (extra05E_sub25_parBdry x).map)
        (Set.range (extra05E_sub25_parBdry y).map) := by
    rintro ⟨k₁, ⟨i₁, h₁⟩⟩ ⟨k₂, ⟨i₂, h₂⟩⟩ hne
    by_cases hk : k₁ = k₂
    · subst hk
      have hi : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      have hdisj := (S1.T k₁).stage.toThickened.basis_pairwiseDisjoint hi
      cases i₁ <;> cases i₂ <;> exact hdisj
    · have hS1_pw := S1.stage1_pw hk
      have hSub1 : Set.range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) ⟨k₁, ⟨i₁, h₁⟩⟩).map ⊆
          (S1.T k₁).stage.toThickened.thickening := by
        cases i₁ with
        | inl j₁ => exact (S1.T k₁).stage.toThickened.basisA_subset j₁
        | inr j₁ => exact (S1.T k₁).stage.toThickened.basisB_subset j₁
      have hSub2 : Set.range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) ⟨k₂, ⟨i₂, h₂⟩⟩).map ⊆
          (S1.T k₂).stage.toThickened.thickening := by
        cases i₂ with
        | inl j₂ => exact (S1.T k₂).stage.toThickened.basisA_subset j₂
        | inr j₂ => exact (S1.T k₂).stage.toThickened.basisB_subset j₂
      exact hS1_pw.mono hSub1 hSub2
  have hInit_lf : LocallyFinite fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      Set.range (extra05E_sub25_initCap sep x).disc.framing := by
    let a₀ : attachingRegion :=
      ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    refine extra05E_lf_of_finite_fiber_and_control (η := η_sep) P.continuous_r P.proper_r
      (fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => x.1) (fun k => ?_)
      hStage1_lf (fun x => ?_) (fun x => ?_)
    · let f : {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
          S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))} →
          SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := fun p => ⟨k, p⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨k', p⟩ hk'
      change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩
    · rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact ⟨((S1.T k).stage.toThickened.basisA j).map a₀,
          ⟨a₀.1, (sep.C_parA k j h).disc.agrees_boundary a₀⟩,
          (S1.T k).stage.toThickened.basisA_subset j ⟨a₀, rfl⟩⟩
      · exact ⟨((S1.T k).stage.toThickened.basisB j).map a₀,
          ⟨a₀.1, (sep.C_parB k j h).disc.agrees_boundary a₀⟩,
          (S1.T k).stage.toThickened.basisB_subset j ⟨a₀, rfl⟩⟩
    · rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact (sep.hCpar_small k j h).1
      · exact (sep.hCpar_small k j h).2
  have hInit_open : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
      (u : Euc 2) ∈ OpenD2 →
      (extra05E_sub25_initCap sep x).disc.core u ∉ extra05E_sub25_Zopen Qv S1 := by
    rintro ⟨k, ⟨j | j, h⟩⟩ u hu hmem
    · rcases hmem with (hT | hObs) | hCresc
      · rcases mem_iUnion.mp hT with ⟨l, hl⟩
        by_cases hlk : l = k
        · rw [hlk] at hl
          exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).1 ⟨u, hu, rfl⟩ hl
        · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).1 ⟨u, rfl⟩
            (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))
      · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).1 ⟨u, hu, rfl⟩ hObs
      · rcases mem_iUnion.mp hCresc with ⟨m, hm⟩
        exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).1 ⟨u, hu, rfl⟩ hm
    · rcases hmem with (hT | hObs) | hCresc
      · rcases mem_iUnion.mp hT with ⟨l, hl⟩
        by_cases hlk : l = k
        · rw [hlk] at hl
          exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).2 ⟨u, hu, rfl⟩ hl
        · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).2 ⟨u, rfl⟩
            (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))
      · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).2 ⟨u, hu, rfl⟩ hObs
      · rcases mem_iUnion.mp hCresc with ⟨m, hm⟩
        exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).2 ⟨u, hu, rfl⟩ hm
  have hInit_core : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint (Set.range (extra05E_sub25_initCap sep x).disc.core) (extra05E_sub25_Zcore sep x) := by
    rintro ⟨k, ⟨j | j, h⟩⟩
    · exact Disjoint.union_right (sep.hCpar_clear_ext k j h).1
        (disjoint_iUnion_right.mpr fun m => (sep.hCpar_disj_M1 m k j h).1)
    · exact Disjoint.union_right (sep.hCpar_clear_ext k j h).2
        (disjoint_iUnion_right.mpr fun m => (sep.hCpar_disj_M1 m k j h).2)
  obtain ⟨G⟩ := extra05E_exists_generic_capFamily
    (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)
    hZopen_cl hZcore_cl hBdy_sub_Zopen hBdy_pw hInit_lf hInit_open hInit_core
  exact ⟨G, extra05E_select_punctures_of_generic G⟩

end Sub25V3StatementAndStep1

/-! ## Section 3: Crisp `k = 3` Modular Piece Interfaces (`P₁`, `P₂`, `P₃`) -/

section Sub25PieceInterfaces

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Embedded thinned-cap Stage-2 body data for a `.parallelTorus` branch `x` (used when `Sel.P x = ∅`). -/
structure Extra05ESub25EmbeddedBody
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) where
  C : SmoothCap4D (extra05E_sub25_parBdry x)
  hInj : Function.Injective C.disc.framing
  hSub_G : Set.range C.disc.framing ⊆ Set.range (G.C x).disc.framing
  hOpen_lower : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
    (S1.T x.1).stage.toThickened.thickening
  hOpen_obs : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
    (v0Stage4Obs Qv)
  hRange_clear_exact : ∀ m, Disjoint (Set.range C.disc.framing)
    (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hRange_clear_MA1 : ∀ m, Disjoint (Set.range C.disc.framing)
    (Set.range (sep.M_A1 m).disc.core)
  hRange_clear_crescent : ∀ m, Disjoint (Set.range C.disc.framing)
    ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hRange_clear_ext : Disjoint (Set.range C.disc.framing)
    (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)

/-- Finger-pushed `S2B_04A1..04A5` pinched shell-torus Stage-2 body data for a `.parallelTorus` branch `x`. -/
structure Extra05ESub25PuncturedBody
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) where
  C : SmoothCap4D (extra05E_sub25_parBdry x)
  hSub_G : Set.range C.disc.framing ⊆ Set.range (G.C x).disc.framing
  g : ℕ
  hg : 1 ≤ g
  u : Fin g → Euc 2
  δ : Fin g → ℝ
  hδ0 : ∀ j, 0 < δ j
  hu_in : ∀ j, ‖u j‖ + δ j < 1
  hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖
  hC_inj : Set.InjOn C.disc.extMap
    (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})
  torusMap : Fin g → Euc4 → M
  torusOpenDom : Fin g → Set Euc4
  htor_open : ∀ j, IsOpen (torusOpenDom j)
  htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j)
  htor_bij : ∀ j, ∀ z ∈ torusOpenDom j,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j z) ∘ torusMap j) z)
  htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j
  htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D
  htor_pw : Pairwise fun j₁ j₂ : Fin g =>
    Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D)
  htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D)
    (stage3WhitneyObstacle P Qv.Q.S.F')
  seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry)
  hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
    C.disc.extMap (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc 2), by
      rw [mem_closedBall_zero_iff]
      calc ‖u j + δ j • (p.1.1 : Euc 2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
        _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
            mem_sphere_zero_iff_norm.mp p.2, mul_one]
        _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
    torusMap j (torusThickMap
      (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
      (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1)
  hbase_inter_torus : ∀ j : Fin g,
    (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})) ∩
      (torusMap j '' modelPuncturedTorus4D) =
    C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u j‖ = δ j})
  hseam_open : ∀ (j : Fin g) (p : StandardHandle),
    ‖(p.1 : Euc 2) - u j‖ = δ j → (p.2 : Euc 2) ∈ OpenD2 →
    ∃ W : Set M, IsOpen W ∧ C.disc.extMap (handleToEuc4 p) ∈ W ∧
      W ⊆ C.disc.extMap '' (handleToEuc4 '' (handleInterior ∩
            {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc 2) - u l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          C.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u j‖ = δ j} ∩
            {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2}))
  bA : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')
  bB : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')
  hbA_eq : ∀ j (p : attachingRegion), (bA j).map p = torusMap j (torusBasisAMap p)
  hbB_eq : ∀ j (p : attachingRegion), (bB j).map p = torusMap j (torusBasisBMap p)
  hC_punc_lower : Disjoint
    (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})
    (S1.T x.1).stage.toThickened.thickening
  htor_lower : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D)
    (S1.T x.1).stage.toThickened.thickening
  -- Partner branch metadata for `P₂` (`childA`) and `P₃` (`childB`)
  target : Fin g → SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  -- Star-union diameter envelope feeding `05E_04B0.extra05E_sub25_bodyCarrier_small`
  T_arm : Fin g → Set M
  S_shell : Fin g → Set M
  hT_sub : ∀ j, T_arm j ⊆ Set.range (G.C (target j)).disc.framing
  hS_small : ∀ j, HasControlDiameter r η (S_shell j)
  hCT : ∀ j, (Set.range (G.C x).disc.framing ∩ T_arm j).Nonempty
  hTS : ∀ j, (T_arm j ∩ S_shell j).Nonempty
  htor_sub_armShell : ∀ j, torusMap j '' modelPuncturedTorus4D ⊆ T_arm j ∪ S_shell j
  -- Post-puncture clearances (including V3 `b_B` open-body clearance!)
  hBody_clear_exact : ∀ m, Disjoint
    (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
      ⋃ j, torusMap j '' modelPuncturedTorus4D)
    (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hBody_clear_MA1 : ∀ m, Disjoint
    (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
      ⋃ j, torusMap j '' modelPuncturedTorus4D)
    (Set.range (sep.M_A1 m).disc.core)
  hBody_clear_crescent : ∀ m, Disjoint
    (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
      ⋃ j, torusMap j '' modelPuncturedTorus4D)
    ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hBody_clear_ext : Disjoint
    (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
      ⋃ j, torusMap j '' modelPuncturedTorus4D)
    (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)
  hOpenBody_clear_bB : ∀ m, Disjoint
    (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
      ⋃ j, torusMap j '' modelPuncturedTorus4D)
    (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)

/-- Pre-top-cap Stage-2 body branch for `.parallelTorus` branch `x`: either embedded or punctured. -/
inductive Extra05ESub25BodyBranch
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) where
  | embedded (E : Extra05ESub25EmbeddedBody G x)
  | punctured (Q : Extra05ESub25PuncturedBody G x)

/-- Body carrier envelope of `Extra05ESub25BodyBranch`. -/
def Extra05ESub25BodyBranch.bodyEnv
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Extra05ESub25BodyBranch G x) : Set M :=
  match B with
  | .embedded E => Set.range E.C.disc.framing
  | .punctured Q =>
      Q.C.disc.framing '' {p : StandardHandle | ∀ j, Q.δ j ≤ ‖(p.1 : Euc 2) - Q.u j‖} ∪
      ⋃ j, Q.torusMap j '' modelPuncturedTorus4D

/-- Number of shell-torus punctures (`0` for `.embedded`, `Q.g ≥ 1` for `.punctured`). -/
def Extra05ESub25BodyBranch.genus
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Extra05ESub25BodyBranch G x) : ℕ :=
  match B with
  | .embedded _ => 0
  | .punctured Q => Q.g

/-- Shell-torus `A`-basis boundary `bA j` (vacuous for `.embedded`). -/
def Extra05ESub25BodyBranch.bA
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Extra05ESub25BodyBranch G x) (j : Fin B.genus) :
    FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') :=
  match B, j with
  | .embedded _, j => Fin.elim0 j
  | .punctured Q, j => Q.bA j

/-- Shell-torus `B`-basis boundary `bB j` (vacuous for `.embedded`). -/
def Extra05ESub25BodyBranch.bB
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Extra05ESub25BodyBranch G x) (j : Fin B.genus) :
    FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') :=
  match B, j with
  | .embedded _, j => Fin.elim0 j
  | .punctured Q, j => Q.bB j

/-- Partner branch `target j` of puncture `j` (vacuous for `.embedded`). -/
def Extra05ESub25BodyBranch.target
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Extra05ESub25BodyBranch G x) (j : Fin B.genus) :
    SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq :=
  match B, j with
  | .embedded _, j => Fin.elim0 j
  | .punctured Q, j => Q.target j

/-- Global Stage-2 body package produced by `P₁`. -/
structure Extra05ESub25BodyData
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) where
  branch : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Extra05ESub25BodyBranch G x
  bodies_pw : Pairwise fun x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
    Disjoint (branch x).bodyEnv (branch y).bodyEnv

/-- **Piece 1 (`Extra05ESub25_FingerShellBodies`)**:
Constructs the global Stage-2 finger-pushed `S2B_04A1..04A5` pinched shell-torus body package
`Extra05ESub25BodyData` from `G` and `Sel`. -/
def Extra05ESub25_FingerShellBodies : Prop :=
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
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        P1AStage4Stage1Clear ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (extra05E_sub25_initCap sep) P.orient
            (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)),
          Extra05EPunctureSelection G →
          Nonempty (Extra05ESub25BodyData G)

/-- Longitude top-cap (`childA`) package on `Body`, feeding `05E_04B0.extra05E_sub25_childA_small`
and `05E_02.extra05E_closed_Zfill_of_pairings`. -/
structure Extra05ESub25ChildAData
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) where
  CA : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus),
    SmoothCap4D ((Body.branch x).bA j)
  hFin : ∀ x j, (CA x j).disc.doublePoints.Finite
  hOpen_disj_stage1 : ∀ x j l,
    Disjoint ((CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (S1.T l).stage.toThickened.thickening
  hOpen_disj_body : ∀ x j y,
    Disjoint ((CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Body.branch y).bodyEnv
  hOpen_disj_ext : ∀ x j,
    Disjoint ((CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)
  hInner_clear_capBdy : ∀ x j m,
    Disjoint ((CA x j).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hClear_neckSlab : ∀ x j m,
    Disjoint (Set.range (CA x j).disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  /-- Contained in the target `sep.M_A1 l_y` (Case B) / `sep.M_B1 l_y` (Case A) framing
  so `05E_04B0.extra05E_sub25_childA_small` proves `hTop_small`! -/
  hSub_Mcap : ∀ x j,
    let y := (Body.branch x).target j
    let l_y := S1.parTorusLabel y.1 ((Sum.elim id id y.2.1).cast (sep.hG_eq y.1)) y.2.2
    Set.range (CA x j).disc.framing ⊆
      if y.2.1.isRight then Set.range (sep.M_A1 l_y).disc.framing
      else Set.range (sep.M_B1 l_y).disc.framing
  hHit_inner : ∀ x j m (u v : ClosedD2),
    (CA x j).disc.core u = (sep.M_B1 m).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hHit_transv : ∀ x j m (u v : ClosedD2),
    (CA x j).disc.core u = (sep.M_B1 m).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (CA x j).disc) (discCoreMap4D (sep.M_B1 m).disc)
        u.1 v.1
  hPair : ∀ x j m,
    Nonempty (SwarmV5.SwarmFilledPairing r η_cap (v0Stage4Obs Qv)
      (CA x j).disc.core (sep.M_B1 m).disc.core
      {p : ClosedD2 × ClosedD2 | (CA x j).disc.core p.1 = (sep.M_B1 m).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D (CA x j).disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))

/-- **Piece 2 (`Extra05ESub25_ChildACapFactory`)**:
Constructs L-tapered longitude top caps `CA` on every shell torus entering `sep.M_B1`/`sep.M_A1`
with inner transverse `SwarmFilledPairing`s at `extra05_r1CapRadius η_fill`. -/
def Extra05ESub25_ChildACapFactory : Prop :=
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
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        P1AStage4Stage1Clear ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (extra05E_sub25_initCap sep) P.orient
            (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)),
          Extra05EPunctureSelection G →
          ∀ (Body : Extra05ESub25BodyData G),
            Nonempty (Extra05ESub25ChildAData Body)

/-- Meridian top-cap (`childB`) package on `Body`, feeding `05E_04B0.extra05E_sub25_childB_small`
and `05E_02.extra05E_closed_Zfill_of_pairings`. -/
structure Extra05ESub25ChildBData
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) where
  CB : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus),
    SmoothCap4D ((Body.branch x).bB j)
  hFin : ∀ x j, (CB x j).disc.doublePoints.Finite
  hOpen_disj_stage1 : ∀ x j l,
    Disjoint ((CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (S1.T l).stage.toThickened.thickening
  hOpen_disj_body : ∀ x j y,
    Disjoint ((CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Body.branch y).bodyEnv
  hOpen_disj_ext : ∀ x j,
    Disjoint ((CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)
  hInner_clear_capBdy : ∀ x j m,
    Disjoint ((CB x j).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hClear_neckSlab : ∀ x j m,
    Disjoint (Set.range (CB x j).disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  /-- Meridian-tube + localized `S_dual` envelope feeding `05E_04B0.extra05E_sub25_childB_small`! -/
  m_dual : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    Fin (Body.branch x).genus → Qv.Q.S.κ
  merTube : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    Fin (Body.branch x).genus → Set M
  S_dual : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    Fin (Body.branch x).genus → Set M
  C_ball : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    Fin (Body.branch x).genus → Set M
  hMer_small : ∀ x j, HasControlDiameter r η (merTube x j)
  hCball_small : ∀ x j, HasControlDiameter r η (C_ball x j)
  hCM : ∀ x j, (C_ball x j ∩ Set.range (sep.M_B1 (m_dual x j)).disc.framing).Nonempty
  hSdual_sub : ∀ x j, S_dual x j ⊆ C_ball x j ∪ Set.range (sep.M_B1 (m_dual x j)).disc.framing
  hMerS : ∀ x j, (merTube x j ∩ S_dual x j).Nonempty
  hSub_merS : ∀ x j, Set.range (CB x j).disc.framing ⊆ merTube x j ∪ S_dual x j
  hHit_inner : ∀ x j m (u v : ClosedD2),
    (CB x j).disc.core u = (sep.M_B1 m).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hHit_transv : ∀ x j m (u v : ClosedD2),
    (CB x j).disc.core u = (sep.M_B1 m).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (CB x j).disc) (discCoreMap4D (sep.M_B1 m).disc)
        u.1 v.1
  hPair : ∀ x j m,
    Nonempty (SwarmV5.SwarmFilledPairing r η_cap (v0Stage4Obs Qv)
      (CB x j).disc.core (sep.M_B1 m).disc.core
      {p : ClosedD2 × ClosedD2 | (CB x j).disc.core p.1 = (sep.M_B1 m).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D (CB x j).disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))

/-- **Piece 3 (`Extra05ESub25_ChildBCapFactory`)**:
Constructs meridian-tubed top caps `CB` on every shell torus sliding along `S1.T k_y` into
localized `S_dual` (`V0_02B`) with inner transverse `SwarmFilledPairing`s at
`extra05_r1CapRadius η_fill`. -/
def Extra05ESub25_ChildBCapFactory : Prop :=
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
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        P1AStage4Stage1Clear ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (extra05E_sub25_initCap sep) P.orient
            (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)),
          Extra05EPunctureSelection G →
          ∀ (Body : Extra05ESub25BodyData G),
            Nonempty (Extra05ESub25ChildBData Body)

end Sub25PieceInterfaces

/-! ## Section 4: Master `Sub2.5` Assembly Theorems (`V3` & `V2`) -/

section Sub25MasterAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma extra05E_bodyBranch_bA_of_punctured
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    {B : Extra05ESub25BodyBranch G x} {Q : Extra05ESub25PuncturedBody G x}
    (h : B = .punctured Q) (hG : B.genus = Q.g) (j : Fin Q.g) :
    B.bA (j.cast hG.symm) = Q.bA j := by
  subst h; rfl

private lemma extra05E_bodyBranch_bB_of_punctured
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    {B : Extra05ESub25BodyBranch G x} {Q : Extra05ESub25PuncturedBody G x}
    (h : B = .punctured Q) (hG : B.genus = Q.g) (j : Fin Q.g) :
    B.bB (j.cast hG.symm) = Q.bB j := by
  subst h; rfl

private lemma extra05E_bodyBranch_bA_of_punctured'
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    {B : Extra05ESub25BodyBranch G x} {Q : Extra05ESub25PuncturedBody G x}
    (h : B = .punctured Q) (hG : B.genus = Q.g) (j : Fin B.genus) :
    B.bA j = Q.bA (j.cast hG) := by
  subst h; rfl

private lemma extra05E_bodyBranch_bB_of_punctured'
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    {B : Extra05ESub25BodyBranch G x} {Q : Extra05ESub25PuncturedBody G x}
    (h : B = .punctured Q) (hG : B.genus = Q.g) (j : Fin B.genus) :
    B.bB j = Q.bB (j.cast hG) := by
  subst h; rfl

private def extra05E_toPushedBranchDataAux
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G)
    (chA : Extra05ESub25ChildAData Body)
    (chB : Extra05ESub25ChildBData Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (B : Extra05ESub25BodyBranch G x) (hBx : Body.branch x = B) :
    SwarmV5.SwarmOblig2BPushedCapBranchData (extra05E_sub25_parBdry x)
      (S1.T x.1).stage.toThickened.thickening :=
  match B, hBx with
  | .embedded E, _ => .embedded E.C E.hInj E.hOpen_lower
  | .punctured Q, hBx =>
    let hEqBase :
        Q.C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin Q.g, Q.δ l ≤ ‖(p.1 : Euc 2) - Q.u l‖}) =
          Q.C.disc.framing '' {p : StandardHandle | ∀ l : Fin Q.g, Q.δ l ≤ ‖(p.1 : Euc 2) - Q.u l‖} := by
      ext y; constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (Q.C.disc.extMap_eq p).symm⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, Q.C.disc.extMap_eq p⟩
    let hGen : (Body.branch x).genus = Q.g := by simp [hBx, Extra05ESub25BodyBranch.genus]
    let eFin (j : Fin Q.g) : Fin (Body.branch x).genus := j.cast hGen.symm
    let hbA_eq_cast (j : Fin Q.g) : (Body.branch x).bA (eFin j) = Q.bA j :=
      extra05E_bodyBranch_bA_of_punctured hBx hGen j
    let hbB_eq_cast (j : Fin Q.g) : (Body.branch x).bB (eFin j) = Q.bB j :=
      extra05E_bodyBranch_bB_of_punctured hBx hGen j
    let CA' (j : Fin Q.g) : SmoothCap4D (Q.bA j) :=
      SwarmV5.swarmGuideCapCastBoundary (hbA_eq_cast j) (chA.CA x (eFin j))
    let CB' (j : Fin Q.g) : SmoothCap4D (Q.bB j) :=
      SwarmV5.swarmGuideCapCastBoundary (hbB_eq_cast j) (chB.CB x (eFin j))
    let hBodyEnvEq : (Body.branch x).bodyEnv =
        Q.C.disc.framing '' {p : StandardHandle | ∀ l : Fin Q.g, Q.δ l ≤ ‖(p.1 : Euc 2) - Q.u l‖} ∪
          ⋃ l : Fin Q.g, Q.torusMap l '' modelPuncturedTorus4D := by
      simp [hBx, Extra05ESub25BodyBranch.bodyEnv]
    .punctured Q.C Q.g Q.hg Q.u Q.δ Q.hδ0 Q.hu_in Q.hu_disj Q.hC_inj Q.torusMap Q.torusOpenDom
      Q.htor_open Q.htor_cd Q.htor_bij Q.htor_dom Q.htor_inj Q.htor_pw Q.htor_K Q.seamParam
      Q.hseam_glue Q.hbase_inter_torus Q.hseam_open Q.bA Q.bB Q.hbA_eq Q.hbB_eq CA' CB'
      (fun j => by
        rw [hEqBase, ← hBodyEnvEq, SwarmV5.swarmGuideCapCastBoundary_framing]
        exact chA.hOpen_disj_body x (eFin j) x)
      (fun j => by
        rw [hEqBase, ← hBodyEnvEq, SwarmV5.swarmGuideCapCastBoundary_framing]
        exact chB.hOpen_disj_body x (eFin j) x)
      (fun j => by
        rw [SwarmV5.swarmGuideCapCastBoundary_doublePoints]
        exact chA.hFin x (eFin j))
      (fun j => by
        rw [SwarmV5.swarmGuideCapCastBoundary_doublePoints]
        exact chB.hFin x (eFin j))
      Q.hC_punc_lower Q.htor_lower

/-- Combines a pre-top-cap `Extra05ESub25BodyBranch` with `(CA, CB)` into a literal
`SwarmV5.SwarmOblig2BPushedCapBranchData`! -/
def extra05E_toPushedBranchData
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G)
    (chA : Extra05ESub25ChildAData Body)
    (chB : Extra05ESub25ChildBData Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    SwarmV5.SwarmOblig2BPushedCapBranchData (extra05E_sub25_parBdry x)
      (S1.T x.1).stage.toThickened.thickening :=
  extra05E_toPushedBranchDataAux Body chA chB x (Body.branch x) rfl

private lemma extra05E_toPushedBranchData_eq_aux
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G)
    (chA : Extra05ESub25ChildAData Body)
    (chB : Extra05ESub25ChildBData Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {B : Extra05ESub25BodyBranch G x} (hBx : Body.branch x = B) :
    extra05E_toPushedBranchData Body chA chB x =
      extra05E_toPushedBranchDataAux Body chA chB x B hBx := by
  subst hBx; rfl

private lemma extra05E_toPushedBranchData_bodyEnv
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G)
    (chA : Extra05ESub25ChildAData Body)
    (chB : Extra05ESub25ChildBData Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    (extra05E_toPushedBranchData Body chA chB x).bodyEnv = (Body.branch x).bodyEnv := by
  cases hBx : Body.branch x with
  | embedded E =>
    rw [extra05E_toPushedBranchData_eq_aux Body chA chB x hBx]
    rfl
  | punctured Q =>
    rw [extra05E_toPushedBranchData_eq_aux Body chA chB x hBx]
    rfl

private lemma extra05E_toPushedBranchData_openCapsEnv_embedded
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G)
    (chA : Extra05ESub25ChildAData Body)
    (chB : Extra05ESub25ChildBData Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {E : Extra05ESub25EmbeddedBody G x} (hBx : Body.branch x = .embedded E) :
    (extra05E_toPushedBranchData Body chA chB x).openCapsEnv = E.C.disc.framing '' handleInterior := by
  rw [extra05E_toPushedBranchData_eq_aux Body chA chB x hBx]; rfl

private lemma extra05E_toPushedBranchData_openCapsEnv_punctured
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G)
    (chA : Extra05ESub25ChildAData Body)
    (chB : Extra05ESub25ChildBData Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {Q : Extra05ESub25PuncturedBody G x} (hBx : Body.branch x = .punctured Q) :
    (extra05E_toPushedBranchData Body chA chB x).openCapsEnv =
      (⋃ j : Fin (Body.branch x).genus,
        (chA.CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
      (⋃ j : Fin (Body.branch x).genus,
        (chB.CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) := by
  rw [extra05E_toPushedBranchData_eq_aux Body chA chB x hBx]
  dsimp only [extra05E_toPushedBranchDataAux, SwarmV5.SwarmOblig2BPushedCapBranchData.openCapsEnv]
  have hGen : (Body.branch x).genus = Q.g := by simp [hBx, Extra05ESub25BodyBranch.genus]
  congr 1
  · ext y; simp only [mem_iUnion, SwarmV5.swarmGuideCapCastBoundary_framing]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j.cast hGen.symm, hj⟩
    · rintro ⟨j, hj⟩
      refine ⟨j.cast hGen, ?_⟩
      have hc : (j.cast hGen).cast hGen.symm = j := Fin.ext rfl
      rwa [hc]
  · ext y; simp only [mem_iUnion, SwarmV5.swarmGuideCapCastBoundary_framing]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j.cast hGen.symm, hj⟩
    · rintro ⟨j, hj⟩
      refine ⟨j.cast hGen, ?_⟩
      have hc : (j.cast hGen).cast hGen.symm = j := Fin.ext rfl
      rwa [hc]

omit [SecondCountableTopology M] in
private lemma extra05E_capCastBoundary_extMap' {K_obs : Set M}
    {b₁ b₂ : FramedDiskBoundary M K_obs} (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    (SwarmV5.swarmGuideCapCastBoundary h C).disc.extMap = C.disc.extMap := by
  subst h; rfl

set_option maxHeartbeats 1200000 in
/-- **Master `Sub2.5` V3 Assembly Theorem (`extra05E_sub25_v3_of_pieces`)**:
Wires ALL already-compiled modules (`05E_03`, `05E_04B0`, `05E_02`, `05E_01`, `V0_03B`,
`S2B_04A1..04A5`) with the `k = 3` named remaining geometric pieces
(`Extra05ESub25_FingerShellBodies`, `Extra05ESub25_ChildACapFactory`,
`Extra05ESub25_ChildBCapFactory`) into literal `P1AExtraSub2_5_Stage2GropeResolution_V3`! -/
theorem extra05E_sub25_v3_of_pieces
    (hP1 : Extra05ESub25_FingerShellBodies)
    (hP2 : Extra05ESub25_ChildACapFactory)
    (hP3 : Extra05ESub25_ChildBCapFactory) :
    P1AExtraSub2_5_Stage2GropeResolution_V3 := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep
  -- **Step 1 (Unconditional — `05E_03`)**: generic cap family `G` & canonical puncture selection `Sel`
  obtain ⟨G, ⟨Sel⟩⟩ := extra05E_sub25_step1_generic_and_selection Qv hLift hFull outCaps S1 sep
  -- **Pieces `P₁`, `P₂`, `P₃`**: Stage-2 bodies + longitude caps `CA` + meridian caps `CB`
  obtain ⟨Body⟩ := hP1 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
  obtain ⟨chA⟩ := hP2 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body
  obtain ⟨chB⟩ := hP3 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body
  -- **Step 2 (Unconditional — `05E_04B0`)**: diameter budgets for every body, `CA`, `CB`, and full branch
  have hG_small : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (G.C x).disc.framing) := by
    intro x
    have h0 : HasControlDiameter r (extra05_r1WhitRadius η_fill)
        (Set.range (extra05E_sub25_initCap sep x).disc.framing) := by
      rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact (sep.hCpar_small k j h).1
      · exact (sep.hCpar_small k j h).2
    exact h0.mono (G.sub x)
  have hBody_diam : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Body.branch x).bodyEnv := by
    intro x
    cases hBx : Body.branch x with
    | embedded E =>
      have hW : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range E.C.disc.framing) :=
        (hG_small x).mono E.hSub_G
      have hle : ∀ t, extra05_r1WhitRadius η_fill t ≤ extra05E_r1BodyRadius η_fill t := fun t => by
        rw [extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t]
        have hch : chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t ≤
            extra05E_r1BodyRadius η_fill t :=
          chainControlRadius_le_self _ (by omega) t
        have hpos := (chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)).pos t
        linarith
      simpa [Extra05ESub25BodyBranch.bodyEnv] using hasControlDiameter_mono_radius hle hW
    | punctured Q =>
      have hSub : (Q.C.disc.framing '' {p : StandardHandle | ∀ j, Q.δ j ≤ ‖(p.1 : Euc 2) - Q.u j‖} ∪
          ⋃ j, Q.torusMap j '' modelPuncturedTorus4D) ⊆
          Set.range (G.C x).disc.framing ∪ ⋃ j : Fin Q.g, (Q.T_arm j ∪ Q.S_shell j) :=
        union_subset_union ((Set.image_subset_range _ _).trans Q.hSub_G) (iUnion_mono Q.htor_sub_armShell)
      simpa [Extra05ESub25BodyBranch.bodyEnv] using
        extra05E_sub25_bodyCarrier_small η_fill (hG_small x)
          (fun j => (hG_small (Q.target j)).mono (Q.hT_sub j)) Q.hS_small Q.hCT Q.hTS hSub
  have hCA_diam : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (j : Fin (Body.branch x).genus),
      HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range (chA.CA x j).disc.framing) := by
    intro x j
    let y := (Body.branch x).target j
    let l_y := S1.parTorusLabel y.1 ((Sum.elim id id y.2.1).cast (sep.hG_eq y.1)) y.2.2
    have hM_small : HasControlDiameter r (extra05_r1WhitRadius η_fill)
        (if y.2.1.isRight then Set.range (sep.M_A1 l_y).disc.framing
         else Set.range (sep.M_B1 l_y).disc.framing) := by
      split_ifs
      · exact sep.hMA1_small l_y
      · exact sep.validMB1.hSmall l_y
    exact extra05E_sub25_childA_small η_fill hM_small (chA.hSub_Mcap x j)
  have hCB_diam : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (j : Fin (Body.branch x).genus),
      HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range (chB.CB x j).disc.framing) :=
    fun x j =>
      extra05E_sub25_childB_small η_fill (chB.hMer_small x j) (chB.hCball_small x j)
        (sep.validMB1.hSmall (chB.m_dual x j)) (chB.hCM x j) (chB.hSdual_sub x j)
        (chB.hMerS x j) (chB.hSub_merS x j)
  -- Helper: `bodyEnv ∪ openCapsEnv` meets `extra05E_sub25_fullBranch_small`
  let B_push (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
    extra05E_toPushedBranchData Body chA chB x
  have hPush_small : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
        ((B_push x).bodyEnv ∪ (B_push x).openCapsEnv) := by
    intro x
    have hB_eq : (B_push x).bodyEnv = (Body.branch x).bodyEnv :=
      extra05E_toPushedBranchData_bodyEnv Body chA chB x
    cases hBx : Body.branch x with
    | embedded E =>
      have hOpen_eq : (B_push x).openCapsEnv = E.C.disc.framing '' handleInterior :=
        extra05E_toPushedBranchData_openCapsEnv_embedded Body chA chB x hBx
      have hSub : (B_push x).bodyEnv ∪ (B_push x).openCapsEnv ⊆ (Body.branch x).bodyEnv := by
        rw [hB_eq, hOpen_eq, hBx]
        exact union_subset Subset.rfl (Set.image_subset_range _ _)
      have hFull0 := (extra05E_sub25_fullBranch_small η_fill (ι_c := Empty) (hBody_diam x)
        (C_top := Empty.elim) (fun i => i.elim) (fun i => i.elim)).2
      exact hFull0.mono (hSub.trans subset_union_left)
    | punctured Q =>
      have hOpen_eq := extra05E_toPushedBranchData_openCapsEnv_punctured Body chA chB x hBx
      let C_top : Fin (Body.branch x).genus ⊕ Fin (Body.branch x).genus → Set M :=
        Sum.elim (fun j => Set.range (chA.CA x j).disc.framing)
                 (fun j => Set.range (chB.CB x j).disc.framing)
      have hC_diam : ∀ s, HasControlDiameter r (extra05_r1CapRadius η_fill) (C_top s) := by
        rintro (j | j)
        · exact hCA_diam x j
        · exact hCB_diam x j
      have hBC : ∀ s, ((Body.branch x).bodyEnv ∩ C_top s).Nonempty := by
        let a₀ : attachingRegion := extra05E_baseAttPt
        have hGen : (Body.branch x).genus = Q.g := by simp [hBx, Extra05ESub25BodyBranch.genus]
        have hBenv_eq : (Body.branch x).bodyEnv =
            Q.C.disc.framing '' {p : StandardHandle | ∀ l : Fin Q.g, Q.δ l ≤ ‖(p.1 : Euc 2) - Q.u l‖} ∪
              ⋃ l : Fin Q.g, Q.torusMap l '' modelPuncturedTorus4D := by
          simp [hBx, Extra05ESub25BodyBranch.bodyEnv]
        have hbA_sub (j : Fin (Body.branch x).genus) :
            ((Body.branch x).bA j).map a₀ ∈ (Body.branch x).bodyEnv := by
          have hj_eq : ((Body.branch x).bA j).map a₀ = Q.torusMap (j.cast hGen) (torusBasisAMap a₀) := by
            rw [extra05E_bodyBranch_bA_of_punctured' hBx hGen j, Q.hbA_eq]
          rw [hj_eq, hBenv_eq]; exact Or.inr (mem_iUnion.mpr ⟨j.cast hGen, torusBasisAMap a₀,
            extra05E_torusBasisAMap_baseAtt_mem, rfl⟩)
        have hbB_sub (j : Fin (Body.branch x).genus) :
            ((Body.branch x).bB j).map a₀ ∈ (Body.branch x).bodyEnv := by
          have hj_eq : ((Body.branch x).bB j).map a₀ = Q.torusMap (j.cast hGen) (torusBasisBMap a₀) := by
            rw [extra05E_bodyBranch_bB_of_punctured' hBx hGen j, Q.hbB_eq]
          rw [hj_eq, hBenv_eq]
          refine Or.inr (mem_iUnion.mpr ⟨j.cast hGen, torusBasisBMap a₀, ?_, rfl⟩)
          refine ⟨((⟨torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_torusAntiE0]⟩,
            ⟨basePointS1.1, basePointS1.2⟩),
            ⟨torusAntiE0, by rw [mem_closedBall_zero_iff, norm_torusAntiE0]⟩), ⟨?_, trivial⟩, ?_⟩
          · change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖basePointS1.1 - torusBaseE0‖ ^ 2
            have hdiff : torusAntiE0 - torusBaseE0 = (-2 : ℝ) • torusBaseE0 := by
              ext i; fin_cases i <;> (simp [torusAntiE0, torusBaseE0]; try ring)
            have hnorm : ‖torusAntiE0 - torusBaseE0‖ = 2 := by
              rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                norm_torusBaseE0, mul_one]
            rw [hnorm]; nlinarith [sq_nonneg ‖basePointS1.1 - torusBaseE0‖]
          · unfold torusBasisBMap a₀ extra05E_baseAttPt; simp [rotAngle2D]
        rintro (j | j)
        · exact ⟨((Body.branch x).bA j).map a₀, hbA_sub j, ⟨a₀.1, (chA.CA x j).disc.agrees_boundary a₀⟩⟩
        · exact ⟨((Body.branch x).bB j).map a₀, hbB_sub j, ⟨a₀.1, (chB.CB x j).disc.agrees_boundary a₀⟩⟩
      have hSub : (B_push x).bodyEnv ∪ (B_push x).openCapsEnv ⊆
          (Body.branch x).bodyEnv ∪ ⋃ s, C_top s := by
        rw [hB_eq, hOpen_eq]
        refine union_subset_union Subset.rfl (union_subset ?_ ?_)
        · exact iUnion_subset fun j =>
            (Set.image_subset_range _ _).trans (Set.subset_iUnion C_top (.inl j))
        · exact iUnion_subset fun j =>
            (Set.image_subset_range _ _).trans (Set.subset_iUnion C_top (.inr j))
      exact (extra05E_sub25_fullBranch_small η_fill (hBody_diam x) hC_diam hBC).2.mono hSub
  -- Helper: `bodyEnv` and `openCapsEnv` clear `v5cStage1ExtObstacle S1 x.1`
  have hBody_clear_ext : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint (Body.branch x).bodyEnv (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := by
    intro x
    cases hBx : Body.branch x with
    | embedded E => simpa [Extra05ESub25BodyBranch.bodyEnv] using E.hRange_clear_ext
    | punctured Q => simpa [Extra05ESub25BodyBranch.bodyEnv] using Q.hBody_clear_ext
  have hOpen_clear_ext : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint (B_push x).openCapsEnv (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := by
    intro x
    cases hBx : Body.branch x with
    | embedded E =>
      rw [extra05E_toPushedBranchData_openCapsEnv_embedded Body chA chB x hBx]
      exact E.hRange_clear_ext.mono_left (Set.image_subset_range _ _)
    | punctured Q =>
      rw [extra05E_toPushedBranchData_openCapsEnv_punctured Body chA chB x hBx]
      exact Disjoint.union_left
        (disjoint_iUnion_left.mpr fun j => chA.hOpen_disj_ext x j)
        (disjoint_iUnion_left.mpr fun j => chB.hOpen_disj_ext x j)
  -- **Step 3 (Unconditional — `05E_02`)**: package `SwarmOblig2BBranchResolution` & assemble `S2_r1`
  let R : SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill) := {
    hG_eq := sep.hG_eq
    branchA := fun k j h => B_push ⟨k, ⟨.inl j, h⟩⟩
    branchB := fun k j h => B_push ⟨k, ⟨.inr j, h⟩⟩
    parBodies_pw := fun x y hxy => by
      have hdisj : Disjoint (B_push x).bodyEnv (B_push y).bodyEnv := by
        dsimp only [B_push]
        rw [extra05E_toPushedBranchData_bodyEnv Body chA chB x,
          extra05E_toPushedBranchData_bodyEnv Body chA chB y]
        exact Body.bodies_pw hxy
      rcases x with ⟨k₁, ⟨j₁ | j₁, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨j₂ | j₂, h₂⟩⟩ <;> exact hdisj
    parBody_disj_foreign_stage1 := fun k l hkl j h => by
      have hOne (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hx : x.1 = k) :
          Disjoint (B_push x).bodyEnv (S1.T l).stage.toThickened.thickening := by
        rw [extra05E_toPushedBranchData_bodyEnv Body chA chB x]
        refine (hBody_clear_ext x).mono_right ?_
        rw [hx]
        exact (Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
          (S1.T m.1).stage.toThickened.thickening) ⟨l, hkl.symm⟩).trans
          (subset_union_left.trans subset_union_left)
      exact ⟨hOne ⟨k, ⟨.inl j, h⟩⟩ rfl, hOne ⟨k, ⟨.inr j, h⟩⟩ rfl⟩
    par_disj_localFill := fun k₁ j₁ h₁ k₂ j₂ => by
      cases hk₂ : S1.kind k₂ j₂ with
      | parallelTorus => trivial
      | localFill =>
        have hLB_sub (k : Qv.Q.S.κ) :
            (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
            SwarmV5Close.v5cStage1ExtObstacle S1 k := by
          intro y hy
          have hy' : y ∈ (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂}) :=
            Set.image_mono (Set.image_mono (by exact fun p hp => hp.1.le)) hy
          exact Or.inl (Or.inr (mem_iUnion.mpr ⟨k₂, mem_iUnion.mpr ⟨j₂, by simpa [hk₂] using hy'⟩⟩))
        have hOne (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
            Disjoint ((B_push x).bodyEnv ∪ (B_push x).openCapsEnv)
              ((S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2})) :=
          (Disjoint.union_left
            (by rw [extra05E_toPushedBranchData_bodyEnv Body chA chB x]; exact hBody_clear_ext x)
            (hOpen_clear_ext x)).mono_right (hLB_sub x.1)
        exact ⟨hOne ⟨k₁, ⟨.inl j₁, h₁⟩⟩, hOne ⟨k₁, ⟨.inr j₁, h₁⟩⟩⟩
    parOpenCaps_disj_stage1 := fun k l j h => by
      have hOne (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hx : x.1 = k) :
          Disjoint (B_push x).openCapsEnv (S1.T l).stage.toThickened.thickening := by
        cases hBx : Body.branch x with
        | embedded E =>
          rw [extra05E_toPushedBranchData_openCapsEnv_embedded Body chA chB x hBx]
          by_cases hlk : l = k
          · rw [hlk, ← hx]
            exact E.hOpen_lower.mono_left (Set.image_mono (by exact fun p hp => hp.1))
          · have hSub : (S1.T l).stage.toThickened.thickening ⊆
                SwarmV5Close.v5cStage1ExtObstacle S1 x.1 := by
              rw [hx]
              exact (Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
                (S1.T m.1).stage.toThickened.thickening) ⟨l, hlk⟩).trans
                (subset_union_left.trans subset_union_left)
            exact (E.hRange_clear_ext.mono_left (Set.image_subset_range _ _)).mono_right hSub
        | punctured Q =>
          rw [extra05E_toPushedBranchData_openCapsEnv_punctured Body chA chB x hBx]
          exact Disjoint.union_left
            (disjoint_iUnion_left.mpr fun i => chA.hOpen_disj_stage1 x i l)
            (disjoint_iUnion_left.mpr fun i => chB.hOpen_disj_stage1 x i l)
      exact ⟨hOne ⟨k, ⟨.inl j, h⟩⟩ rfl, hOne ⟨k, ⟨.inr j, h⟩⟩ rfl⟩
    parOpenCaps_disj_otherParBodies := fun x y hxy => by
      have hCore : Disjoint (B_push x).openCapsEnv (B_push y).bodyEnv := by
        dsimp only [B_push]
        rw [extra05E_toPushedBranchData_bodyEnv Body chA chB y]
        cases hBx : Body.branch x with
        | embedded E =>
          rw [extra05E_toPushedBranchData_openCapsEnv_embedded Body chA chB x hBx]
          have hSub : E.C.disc.framing '' handleInterior ⊆ (Body.branch x).bodyEnv := by
            rw [hBx]; exact Set.image_subset_range _ _
          exact (Body.bodies_pw hxy).mono_left hSub
        | punctured Q =>
          rw [extra05E_toPushedBranchData_openCapsEnv_punctured Body chA chB x hBx]
          exact Disjoint.union_left
            (disjoint_iUnion_left.mpr fun j => chA.hOpen_disj_body x j y)
            (disjoint_iUnion_left.mpr fun j => chB.hOpen_disj_body x j y)
      rcases x with ⟨k₁, ⟨j₁ | j₁, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨j₂ | j₂, h₂⟩⟩ <;> exact hCore
    parOwnCollar := fun k j h => by
      have hOne (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hx : x.1 = k) :
          Disjoint ((B_push x).bodyEnv ∪ (B_push x).openCapsEnv)
            ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) :=
        (Disjoint.union_left
          (by rw [extra05E_toPushedBranchData_bodyEnv Body chA chB x]; exact hBody_clear_ext x)
          (hOpen_clear_ext x)).mono_right (by rw [hx]; exact subset_union_left.trans subset_union_right)
      exact ⟨hOne ⟨k, ⟨.inl j, h⟩⟩ rfl, hOne ⟨k, ⟨.inr j, h⟩⟩ rfl⟩
    parForeignCollar := fun k l hkl j h => by
      have hOne (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hx : x.1 = k) :
          Disjoint ((B_push x).bodyEnv ∪ (B_push x).openCapsEnv)
            (Set.range (Qv.Q.S.outerCollar l).collarMap) := by
        have hSub : Set.range (Qv.Q.S.outerCollar l).collarMap ⊆
            SwarmV5Close.v5cStage1ExtObstacle S1 x.1 := by
          rw [hx]
          exact (Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
            Set.range (Qv.Q.S.outerCollar m.1).collarMap) ⟨l, hkl.symm⟩).trans
            (subset_union_right.trans subset_union_right)
        exact (Disjoint.union_left
          (by rw [extra05E_toPushedBranchData_bodyEnv Body chA chB x]; exact hBody_clear_ext x)
          (hOpen_clear_ext x)).mono_right hSub
      exact ⟨hOne ⟨k, ⟨.inl j, h⟩⟩ rfl, hOne ⟨k, ⟨.inr j, h⟩⟩ rfl⟩
    parSmall := fun k j h => ⟨hPush_small ⟨k, ⟨.inl j, h⟩⟩, hPush_small ⟨k, ⟨.inr j, h⟩⟩⟩
  }
  have hLoopLe : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      SwarmV5.swarmGuidePieceRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t).trans <|
      (show (1 / 1000 : ℝ) * extra05_r1WhitRadius η_fill t ≤ extra05_r1WhitRadius η_fill t by
        linarith [(extra05_r1WhitRadius η_fill).pos t]).trans <|
      (show extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t by
        rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
        linarith [(extra05_r1CapRadius η_fill).pos t]).trans <|
      (extra05E_r1Cap_le_topCapRadius η_fill t).trans <|
      (extra05_topCap_le_branchSub η_fill t).trans
        (SwarmV5.swarmTwoRoundBranchSubRadius_le (SwarmV5.swarmGuidePieceRadius η_fill) t)
  obtain ⟨S2_r1, hGA_body, hGB_body, hGA_open, hGB_open, hChildren⟩ :=
    extra05E_stage2_of_pushedDown_branches_with_children S1 hLoopLe R
  -- Helper: `.localFill` ball clearances (diameter, `exactDualCore`, `crescent`, `b_A ∪ b_B`)
  have hLocBall_diam (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) :
      HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2})) := by
    cases hk : S1.kind l (j.cast (sep.hG_eq l)) with
    | parallelTorus => exact False.elim (hnp (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill _ _ _ _ _ _ _ hsm => exact hsm
  have hLoop_le_body : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05E_r1BodyRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_chain3_body η_fill t).trans <|
      (show (1 / 1000 : ℝ) * chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t ≤
        chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t by
        linarith [(chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)).pos t]).trans
        (chainControlRadius_le_self _ (by omega) t)
  have hLoop_le_r1Cap : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05_r1CapRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t).trans <|
      (show (1 / 1000 : ℝ) * extra05_r1WhitRadius η_fill t ≤ extra05_r1WhitRadius η_fill t by
        linarith [(extra05_r1WhitRadius η_fill).pos t]).trans <| by
        rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
        linarith [(extra05_r1CapRadius η_fill).pos t]
  have hLocBall_clear_Zextra (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) :
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2}))
        (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) := by
    have hkj := hClear.2.2.2.1 l (j.cast (sep.hG_eq l))
    cases hk : S1.kind l (j.cast (sep.hG_eq l)) with
    | parallelTorus => exact False.elim (hnp (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill =>
      rw [hk] at hkj
      exact hkj.1.mono (Set.image_mono (Set.image_mono (by exact fun p hp => hp.1.le)))
        (subset_union_left.trans subset_union_left)
  have hLocBall_clear_exact (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) (m : Qv.Q.S.κ) :
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2}))
        (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    (sep.hM1_clear_localFill_closed m l (j.cast (sep.hG_eq l)) hnp).mono
      (Set.image_mono (Set.image_mono (by exact fun p hp => hp.1.le))) subset_union_right
  have hCapBdy_sub_outCaps (m : Qv.Q.S.κ) :
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        outCaps.toF3S2.clean.carrierUnion := by
    have hA : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ⊆
        Set.range (outCaps.toF3S2.clean.capA m).disc.framing := by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, (outCaps.toF3S2.clean.capA m).disc.agrees_boundary p⟩
    have hB : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        Set.range (outCaps.toF3S2.clean.capB m).disc.framing := by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, (outCaps.toF3S2.clean.capB m).disc.agrees_boundary p⟩
    exact (union_subset_union hA hB).trans
      (Set.subset_iUnion (fun k =>
        Set.range (outCaps.toF3S2.clean.capA k).disc.framing ∪
        Set.range (outCaps.toF3S2.clean.capB k).disc.framing) m)
  -- Helper: top-cap classification linking EVERY `t : Extra05TopCapIdx S2_r1` back to either:
  -- (a) a `.localFill` ball, (b) an `.embedded` branch, or (c) an explicit `(chA.CA x j₀)` / `(chB.CB x j₀)`!
  have hTop_all (t : Extra05TopCapIdx S2_r1) :
      HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range (extra05_topCap S2_r1 t).disc.framing) ∧
      (∀ m, Disjoint ((extra05_topCap S2_r1 t).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
      (∀ m, Disjoint (Set.range (extra05_topCap S2_r1 t).disc.core)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
      (∀ m (u v : ClosedD2), (extra05_topCap S2_r1 t).disc.core u = (sep.M_B1 m).disc.core v →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
      (∀ m (u v : ClosedD2), (extra05_topCap S2_r1 t).disc.core u = (sep.M_B1 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D (extra05_topCap S2_r1 t).disc)
          (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
      (∀ m, Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
        (extra05_topCap S2_r1 t).disc.core (sep.M_B1 m).disc.core
        {p : ClosedD2 × ClosedD2 | (extra05_topCap S2_r1 t).disc.core p.1 = (sep.M_B1 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (extra05_topCap S2_r1 t).disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
    have hDisj_trivial {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
        (C' : SmoothCap4D b') (m : Qv.Q.S.κ)
        (hD : Disjoint (Set.range C'.disc.core) (Set.range (sep.M_B1 m).disc.core)) :
        (∀ u v : ClosedD2, C'.disc.core u = (sep.M_B1 m).disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
        (∀ u v : ClosedD2, C'.disc.core u = (sep.M_B1 m).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          C'.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | C'.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D C'.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)) := by
      have hNe : ∀ u v : ClosedD2, C'.disc.core u ≠ (sep.M_B1 m).disc.core v := fun u v hEq =>
        Set.disjoint_left.mp hD ⟨u, rfl⟩ ⟨v, hEq.symm⟩
      exact ⟨fun u v h => (hNe u v h).elim, fun u v h => (hNe u v h).elim,
        ⟨(extra05E_capPairInZ_of_disjoint P.orient (extra05_r1CapRadius η_fill)
          (v0Stage4Obs Qv) ∅ C' (sep.M_B1 m) hD).choose⟩⟩
    have hExact_sub_MB (m : Qv.Q.S.κ) :
        Set.range (sep.M_B1 m).disc.core ⊆ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) :=
      subset_union_right
    have hExact_sub_NS (m : Qv.Q.S.κ) :
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆
          SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := by
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
      exact subset_union_left
    have hPar_oneBranch
        (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
        (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1)
        (hCh : Extra05EBranchChildrenMatch (B_push x) G_br)
        (hOpen_br : G_br.openCapsCarrier ⊆ (B_push x).openCapsEnv)
        (capIsB : Bool) (i : Fin G_br.stage.toThickened.genus) :
        let C_top : SmoothCap4D (if capIsB then G_br.stage.toThickened.basisB i
                                 else G_br.stage.toThickened.basisA i) :=
          match capIsB with | false => G_br.childA i | true => G_br.childB i
        HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C_top.disc.framing) ∧
        (∀ m, Disjoint (C_top.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
          (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
           Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
        (∀ m, Disjoint (Set.range C_top.disc.core)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
        (∀ m (u v : ClosedD2), C_top.disc.core u = (sep.M_B1 m).disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
        (∀ m (u v : ClosedD2), C_top.disc.core u = (sep.M_B1 m).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D C_top.disc)
            (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
        (∀ m, Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          C_top.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | C_top.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D C_top.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
      cases hBx : Body.branch x with
      | embedded E =>
        have hOpen_eq : (B_push x).openCapsEnv = E.C.disc.framing '' handleInterior :=
          extra05E_toPushedBranchData_openCapsEnv_embedded Body chA chB x hBx
        have hBP : B_push x = .embedded E.C E.hInj E.hOpen_lower :=
          extra05E_toPushedBranchData_eq_aux Body chA chB x hBx
        rw [hBP] at hCh
        have hCar_sub : G_br.carrier ⊆ Set.range E.C.disc.framing := hCh
        cases capIsB
        · dsimp only
          have hFram_sub : Set.range (G_br.childA i).disc.framing ⊆ Set.range E.C.disc.framing :=
            ((extra05_height1_childFraming_sub G_br).1 i).trans
              ((union_subset subset_union_left (SwarmV5.swarmGuide_height1_openCaps_subset_carrier G_br)).trans hCar_sub)
          have hInner_sub_open :
              (G_br.childA i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2} ⊆
                E.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
            have h1 : (G_br.childA i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2} ⊆
                G_br.openCapsCarrier := by
              rintro _ ⟨u, hu, rfl⟩
              exact Or.inl (mem_iUnion.mpr ⟨i, (u, ⟨0, mem_closedBall_self zero_le_one⟩),
                mem_ball_zero_iff.mpr (hu.trans (by norm_num)), rfl⟩)
            exact h1.trans (hOpen_br.trans (hOpen_eq ▸ Set.image_mono (by exact fun p hp => hp.1)))
          have hCore_sub : Set.range (G_br.childA i).disc.core ⊆ Set.range E.C.disc.framing :=
            (G_br.childA i).disc.range_core_subset.trans hFram_sub
          refine ⟨extra05E_sub25_childA_small η_fill (hG_small x) (hFram_sub.trans E.hSub_G),
            fun m => E.hOpen_obs.mono hInner_sub_open
              ((Set.subset_iUnion (fun k =>
                Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
                Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) m).trans
                (subset_union_right.trans subset_union_left)),
            fun m => (E.hRange_clear_exact m).mono hCore_sub (hExact_sub_NS m),
            fun m => (hDisj_trivial _ m ((E.hRange_clear_exact m).mono hCore_sub (hExact_sub_MB m))).1,
            fun m => (hDisj_trivial _ m ((E.hRange_clear_exact m).mono hCore_sub (hExact_sub_MB m))).2.1,
            fun m => (hDisj_trivial _ m ((E.hRange_clear_exact m).mono hCore_sub (hExact_sub_MB m))).2.2⟩
        · dsimp only
          have hFram_sub : Set.range (G_br.childB i).disc.framing ⊆ Set.range E.C.disc.framing :=
            ((extra05_height1_childFraming_sub G_br).2 i).trans
              ((union_subset subset_union_left (SwarmV5.swarmGuide_height1_openCaps_subset_carrier G_br)).trans hCar_sub)
          have hInner_sub_open :
              (G_br.childB i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2} ⊆
                E.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
            have h1 : (G_br.childB i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2} ⊆
                G_br.openCapsCarrier := by
              rintro _ ⟨u, hu, rfl⟩
              exact Or.inr (mem_iUnion.mpr ⟨i, (u, ⟨0, mem_closedBall_self zero_le_one⟩),
                mem_ball_zero_iff.mpr (hu.trans (by norm_num)), rfl⟩)
            exact h1.trans (hOpen_br.trans (hOpen_eq ▸ Set.image_mono (by exact fun p hp => hp.1)))
          have hCore_sub : Set.range (G_br.childB i).disc.core ⊆ Set.range E.C.disc.framing :=
            (G_br.childB i).disc.range_core_subset.trans hFram_sub
          refine ⟨extra05E_sub25_childA_small η_fill (hG_small x) (hFram_sub.trans E.hSub_G),
            fun m => E.hOpen_obs.mono hInner_sub_open
              ((Set.subset_iUnion (fun k =>
                Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
                Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) m).trans
                (subset_union_right.trans subset_union_left)),
            fun m => (E.hRange_clear_exact m).mono hCore_sub (hExact_sub_NS m),
            fun m => (hDisj_trivial _ m ((E.hRange_clear_exact m).mono hCore_sub (hExact_sub_MB m))).1,
            fun m => (hDisj_trivial _ m ((E.hRange_clear_exact m).mono hCore_sub (hExact_sub_MB m))).2.1,
            fun m => (hDisj_trivial _ m ((E.hRange_clear_exact m).mono hCore_sub (hExact_sub_MB m))).2.2⟩
      | punctured Q =>
        have hGen : (Body.branch x).genus = Q.g := by simp [hBx, Extra05ESub25BodyBranch.genus]
        have hBP : B_push x = extra05E_toPushedBranchDataAux Body chA chB x (.punctured Q) hBx :=
          extra05E_toPushedBranchData_eq_aux Body chA chB x hBx
        rw [hBP] at hCh
        dsimp only [extra05E_toPushedBranchDataAux, Extra05EBranchChildrenMatch] at hCh
        rcases hCh with ⟨hG_br, hCA_eq, hCB_eq⟩
        let j₀ : Fin (Body.branch x).genus := (i.cast hG_br).cast hGen.symm
        cases capIsB
        · dsimp only
          obtain ⟨h1, h2⟩ := hCA_eq i
          rw [SwarmV5.swarmGuideCapCastBoundary_framing] at h1
          rw [extra05E_capCastBoundary_extMap'] at h2
          have hCore : (G_br.childA i).disc.core = (chA.CA x j₀).disc.core := by
            ext u; change (G_br.childA i).disc.framing (u, _) = (chA.CA x j₀).disc.framing (u, _)
            exact congrFun (congrArg DFunLike.coe h1) _
          have hCoreMap : discCoreMap4D (G_br.childA i).disc = discCoreMap4D (chA.CA x j₀).disc := by
            funext z; unfold discCoreMap4D; rw [h2]
          refine ⟨by rw [h1]; exact hCA_diam x j₀,
            fun m => by rw [hCore]; exact chA.hInner_clear_capBdy x j₀ m,
            fun m => by rw [hCore]; exact chA.hClear_neckSlab x j₀ m,
            fun m u v hEq => by rw [hCore] at hEq; exact chA.hHit_inner x j₀ m u v hEq,
            fun m u v hEq => by
              rw [hCore] at hEq; rw [hCoreMap]; exact chA.hHit_transv x j₀ m u v hEq,
            fun m => ⟨extra05E_filledPairing_of_eq_framing_extMap P.orient
              (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
              (chA.CA x j₀) (G_br.childA i) (sep.M_B1 m)
              h1 h2 (Classical.choice (chA.hPair x j₀ m))⟩⟩
        · dsimp only
          obtain ⟨h1, h2⟩ := hCB_eq i
          rw [SwarmV5.swarmGuideCapCastBoundary_framing] at h1
          rw [extra05E_capCastBoundary_extMap'] at h2
          have hCore : (G_br.childB i).disc.core = (chB.CB x j₀).disc.core := by
            ext u; change (G_br.childB i).disc.framing (u, _) = (chB.CB x j₀).disc.framing (u, _)
            exact congrFun (congrArg DFunLike.coe h1) _
          have hCoreMap : discCoreMap4D (G_br.childB i).disc = discCoreMap4D (chB.CB x j₀).disc := by
            funext z; unfold discCoreMap4D; rw [h2]
          refine ⟨by rw [h1]; exact hCB_diam x j₀,
            fun m => by rw [hCore]; exact chB.hInner_clear_capBdy x j₀ m,
            fun m => by rw [hCore]; exact chB.hClear_neckSlab x j₀ m,
            fun m u v hEq => by rw [hCore] at hEq; exact chB.hHit_inner x j₀ m u v hEq,
            fun m u v hEq => by
              rw [hCore] at hEq; rw [hCoreMap]; exact chB.hHit_transv x j₀ m u v hEq,
            fun m => ⟨extra05E_filledPairing_of_eq_framing_extMap P.orient
              (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
              (chB.CB x j₀) (G_br.childB i) (sep.M_B1 m)
              h1 h2 (Classical.choice (chB.hPair x j₀ m))⟩⟩
    rcases t with ⟨l, j, branchIsB, capIsB, i⟩
    by_cases hpar : S1.isParTorus l (j.cast (sep.hG_eq l))
    · -- `.parallelTorus` branch
      cases branchIsB
      · have hOpen_br : (S2_r1.GA l j).openCapsCarrier ⊆ (B_push ⟨l, ⟨.inl j, hpar⟩⟩).openCapsEnv := by
          have h := hGA_open l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv at h
          dsimp only [R] at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
        have hRes := hPar_oneBranch ⟨l, ⟨.inl j, hpar⟩⟩ (S2_r1.GA l j) (hChildren l j hpar).1 hOpen_br capIsB i
        cases capIsB <;> exact hRes
      · have hOpen_br : (S2_r1.GB l j).openCapsCarrier ⊆ (B_push ⟨l, ⟨.inr j, hpar⟩⟩).openCapsEnv := by
          have h := hGB_open l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv at h
          dsimp only [R] at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
        have hRes := hPar_oneBranch ⟨l, ⟨.inr j, hpar⟩⟩ (S2_r1.GB l j) (hChildren l j hpar).2 hOpen_br capIsB i
        cases capIsB <;> exact hRes
    · -- `.localFill` branch — 100% discharged unconditionally!
      let LB : Set M := (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
        (p.2 : Euc 2) ∈ OpenD2})
      have hFram_sub : Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.framing ⊆ LB := by
        have hBA : (S2_r1.GA l j).bodyCarrier ⊆ LB := by
          have h := hGA_body l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at h
          simpa [R, hpar, LB] using h
        have hBB : (S2_r1.GB l j).bodyCarrier ⊆ LB := by
          have h := hGB_body l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at h
          simpa [R, hpar, LB] using h
        have hOA : (S2_r1.GA l j).openCapsCarrier ⊆ LB := by
          have h := hGA_open l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv at h
          simpa [R, hpar, LB] using h
        have hOB : (S2_r1.GB l j).openCapsCarrier ⊆ LB := by
          have h := hGB_open l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv at h
          simpa [R, hpar, LB] using h
        cases branchIsB <;> cases capIsB
        · exact ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i).trans (union_subset hBA hOA)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i).trans (union_subset hBA hOA)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i).trans (union_subset hBB hOB)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i).trans (union_subset hBB hOB)
      have hCore_sub : Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.core ⊆ LB :=
        ((extra05_topCap S2_r1 _).disc.range_core_subset).trans hFram_sub
      refine ⟨(hasControlDiameter_mono_radius hLoop_le_r1Cap (hLocBall_diam l j hpar)).mono hFram_sub,
        fun m => (hLocBall_clear_Zextra l j hpar).mono
          ((Set.image_subset_range _ _).trans hCore_sub)
          ((hCapBdy_sub_outCaps m).trans (subset_union_left.trans subset_union_left)),
        fun m => (hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_NS m),
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).1,
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).2.1,
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).2.2⟩
  -- **Step 4 (Unconditional — `05E_02`)**: single closed `Z_fill_r2` via `extra05E_closed_Zfill_of_pairings`
  have hTop_lf : LocallyFinite fun t : Extra05TopCapIdx S2_r1 =>
      Set.range (extra05_topCap S2_r1 t).disc.core := by
    let a₀ : attachingRegion := extra05E_baseAttPt
    let brCar (t : Extra05TopCapIdx S2_r1) : Set M :=
      match t with
      | ⟨l, j, false, _, _⟩ => (S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GA l j).openCapsCarrier
      | ⟨l, j, true, _, _⟩ => (S2_r1.GB l j).bodyCarrier ∪ (S2_r1.GB l j).openCapsCarrier
    have hBr_lf : LocallyFinite brCar := by
      refine extra05E_lf_of_finite_fiber_and_control (η := SwarmV5.swarmGuidePieceRadius η_fill) P.continuous_r P.proper_r
        (fun t : Extra05TopCapIdx S2_r1 => t.1) (fun l => ?_)
        (extra05E_stage1_thickening_lf S1) (fun t => ?_) (fun t => ?_)
      · let Fib := Σ (j : Fin (S1.T l).stage.toThickened.genus) (branchIsB : Bool) (_capIsB : Bool),
          Fin (if branchIsB then (S2_r1.GB l j).stage.toThickened.genus
               else (S2_r1.GA l j).stage.toThickened.genus)
        let f : Fib → Extra05TopCapIdx S2_r1 := fun q => ⟨l, q⟩
        have : Finite Fib := inferInstance
        refine (Set.finite_range f).subset ?_
        rintro ⟨l', q⟩ hl'
        change l' = l at hl'; subst hl'; exact ⟨q, rfl⟩
      · rcases t with ⟨l, j, false | true, capIsB, i⟩
        · exact ⟨((S1.T l).stage.toThickened.basisA j).map a₀,
            Or.inl (((S2_r1.GA l j).stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩),
            (S1.T l).stage.toThickened.basisA_subset j ⟨a₀, rfl⟩⟩
        · exact ⟨((S1.T l).stage.toThickened.basisB j).map a₀,
            Or.inl (((S2_r1.GB l j).stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩),
            (S1.T l).stage.toThickened.basisB_subset j ⟨a₀, rfl⟩⟩
      · rcases t with ⟨l, j, false | true, capIsB, i⟩
        · exact S2_r1.branchSmall l (.inl j)
        · exact S2_r1.branchSmall l (.inr j)
    refine hBr_lf.subset fun t => ?_
    rcases t with ⟨l, j, false | true, false | true, i⟩
    · exact ((S2_r1.GA l j).childA i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i)
    · exact ((S2_r1.GA l j).childB i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i)
    · exact ((S2_r1.GB l j).childA i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i)
    · exact ((S2_r1.GB l j).childB i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i)
  have hMB_core_lf : LocallyFinite fun m : Qv.Q.S.κ => Set.range (sep.M_B1 m).disc.core :=
    (extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset
  obtain ⟨Z_fill_r2, hZfill_cl, hZfill_disj, hTop_pair⟩ :=
    extra05E_closed_Zfill_of_pairings (extra05_topCap S2_r1) sep.M_B1 P.orient
      P.continuous_r P.proper_r (extra05_r1CapRadius η_fill)
      hTop_lf hMB_core_lf (fun t m => (hTop_all t).2.2.2.2.2 m)
  -- **Step 5 (Unconditional — `05E_01` + `05E_04B0` + `V0_03B`)**: package literal `V0Round1WitnessV3`!
  have hWhit_le_r1Cap : ∀ t, extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t := fun t => by
    rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
    linarith [(extra05_r1CapRadius η_fill).pos t]
  have hRetBase_outCaps : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) outCaps.toF3S2.clean.carrierUnion :=
    fun l => (hClear.2.2.2.2.1 l).mono_right (subset_union_left.trans subset_union_left)
  have hRetBase_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClear.2.2.2.2.1 l).mono_right (subset_union_right.trans subset_union_left)
  -- Helper: body-level properties (`exactDualCore`, `crescent`, `hBody_small`, V3 `openBody_clear_bB`)
  have hBody_props (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) :
      (∀ k, Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) ∧
            Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
      (∀ m, Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
      (HasControlDiameter r (extra05E_r1BodyRadius η_fill) (S2_r1.GA l j).bodyCarrier ∧
       HasControlDiameter r (extra05E_r1BodyRadius η_fill) (S2_r1.GB l j).bodyCarrier) ∧
      (∀ m, Disjoint ((S2_r1.GA l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j).map)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
      (∀ m, Disjoint ((S2_r1.GB l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j).map)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) := by
    by_cases hpar : S1.isParTorus l (j.cast (sep.hG_eq l))
    · let xA : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨l, ⟨.inl j, hpar⟩⟩
      let xB : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨l, ⟨.inr j, hpar⟩⟩
      have hSubA : (S2_r1.GA l j).bodyCarrier ⊆ (Body.branch xA).bodyEnv := by
        have h := hGA_body l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at h
        dsimp only [R] at h; split_ifs at h with hp
        · exact h.trans (le_of_eq (extra05E_toPushedBranchData_bodyEnv Body chA chB xA))
        · exact (hp hpar).elim
      have hSubB : (S2_r1.GB l j).bodyCarrier ⊆ (Body.branch xB).bodyEnv := by
        have h := hGB_body l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at h
        dsimp only [R] at h; split_ifs at h with hp
        · exact h.trans (le_of_eq (extra05E_toPushedBranchData_bodyEnv Body chA chB xB))
        · exact (hp hpar).elim
      have hExact (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (k : Qv.Q.S.κ) :
          Disjoint (Body.branch x).bodyEnv (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) := by
        cases hBx : Body.branch x with
        | embedded E => simpa [Extra05ESub25BodyBranch.bodyEnv] using E.hRange_clear_exact k
        | punctured Q => simpa [Extra05ESub25BodyBranch.bodyEnv] using Q.hBody_clear_exact k
      have hCresc (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ) :
          Disjoint (Body.branch x).bodyEnv
            ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) := by
        cases hBx : Body.branch x with
        | embedded E => simpa [Extra05ESub25BodyBranch.bodyEnv] using E.hRange_clear_crescent m
        | punctured Q => simpa [Extra05ESub25BodyBranch.bodyEnv] using Q.hBody_clear_crescent m
      have hOpen_bB (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ) :
          Disjoint ((Body.branch x).bodyEnv \ Set.range (extra05E_sub25_parBdry x).map)
            (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
        cases hBx : Body.branch x with
        | embedded E =>
          have hSub : (Extra05ESub25BodyBranch.embedded E).bodyEnv \ Set.range (extra05E_sub25_parBdry x).map ⊆
              E.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
            rintro y ⟨⟨p, rfl⟩, hyNotBdy⟩
            refine ⟨p, ?_, rfl⟩
            by_contra hp
            have h1 : ‖(p.1 : Euc 2)‖ = 1 :=
              le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
                (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
            exact hyNotBdy ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (E.C.disc.agrees_boundary _).symm⟩
          have hbB_sub : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
              v0Stage4Obs Qv :=
            subset_union_right.trans <|
              (Set.subset_iUnion (fun k =>
                Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
                Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) m).trans
                (subset_union_right.trans subset_union_left)
          exact E.hOpen_obs.mono hSub hbB_sub
        | punctured Q =>
          have hSub : (Extra05ESub25BodyBranch.punctured Q).bodyEnv \ Set.range (extra05E_sub25_parBdry x).map ⊆
              Q.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
                ∀ j' : Fin Q.g, Q.δ j' ≤ ‖(p.1 : Euc 2) - Q.u j'‖} ∪
              ⋃ j' : Fin Q.g, Q.torusMap j' '' modelPuncturedTorus4D := by
            rintro y ⟨hyEnv, hyNotBdy⟩
            rcases hyEnv with ⟨p, hp, rfl⟩ | hTor
            · refine Or.inl ⟨p, ⟨?_, hp⟩, rfl⟩
              by_contra hnot
              have h1 : ‖(p.1 : Euc 2)‖ = 1 :=
                le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
                  (le_of_not_gt fun h => hnot (mem_ball_zero_iff.mpr h))
              exact hyNotBdy ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (Q.C.disc.agrees_boundary _).symm⟩
            · exact Or.inr hTor
          exact (Q.hOpenBody_clear_bB m).mono_left hSub
      refine ⟨fun k => ⟨(hExact xA k).mono_left hSubA, (hExact xB k).mono_left hSubB⟩,
        fun m => Disjoint.union_left ((hCresc xA m).mono_left hSubA) ((hCresc xB m).mono_left hSubB),
        ⟨(hBody_diam xA).mono hSubA, (hBody_diam xB).mono hSubB⟩,
        fun m => (hOpen_bB xA m).mono_left (sdiff_subset_sdiff_left hSubA),
        fun m => (hOpen_bB xB m).mono_left (sdiff_subset_sdiff_left hSubB)⟩
    · -- `.localFill` branch — 100% discharged unconditionally!
      let LB : Set M := (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
        (p.2 : Euc 2) ∈ OpenD2})
      have hSubA : (S2_r1.GA l j).bodyCarrier ⊆ LB := by
        have h := hGA_body l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at h
        simpa [R, hpar, LB] using h
      have hSubB : (S2_r1.GB l j).bodyCarrier ⊆ LB := by
        have h := hGB_body l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at h
        simpa [R, hpar, LB] using h
      have hLB_diam : HasControlDiameter r (extra05E_r1BodyRadius η_fill) LB :=
        hasControlDiameter_mono_radius hLoop_le_body (hLocBall_diam l j hpar)
      refine ⟨fun k => ⟨(hLocBall_clear_exact l j hpar k).mono_left hSubA,
          (hLocBall_clear_exact l j hpar k).mono_left hSubB⟩,
        fun m => (hLocBall_clear_Zextra l j hpar).mono (union_subset hSubA hSubB)
          ((Set.subset_iUnion (fun k => (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelArchedCrescent) m).trans
            subset_union_right),
        ⟨hLB_diam.mono hSubA, hLB_diam.mono hSubB⟩,
        fun m => (hLocBall_clear_Zextra l j hpar).mono (sdiff_subset.trans hSubA)
          ((subset_union_right.trans (hCapBdy_sub_outCaps m)).trans (subset_union_left.trans subset_union_left)),
        fun m => (hLocBall_clear_Zextra l j hpar).mono (sdiff_subset.trans hSubB)
          ((subset_union_right.trans (hCapBdy_sub_outCaps m)).trans (subset_union_left.trans subset_union_left))⟩
  refine ⟨S2_r1, ⟨{
    toV2 := {
      M_B := sep.M_B1
      validMB := extra05E_validCapBV2_mono hWhit_le_r1Cap sep.validMB1
      hTor_clear_exact := fun k l j => (sep.hM1_clear_stage1Tor k l j).mono_right subset_union_right
      hRetBase_clear_MB := fun k l => (sep.hM1_clear_retBase k l).mono_right subset_union_right
      hRetBase_clear_foreignNeckSlab := fun m l hml =>
        extra05E_retBase_clear_foreignNeckSlab_of_probe probe hRetBase_probe m l hml
      hRetBase_clear_capBdy := fun m l =>
        extra05E_retBase_clear_capBdy_of_outCaps outCaps.toF3S2 hRetBase_outCaps m l
      hS2Body_clear_exact := fun k l j => (hBody_props l j).1 k
      hS2Body_clear_crescent := fun m l j => (hBody_props l j).2.1 m
      hMB_inner_clear_crescent := sep.hMB1_inner_clear_crescent
      hMB_inner_clear_capBdy := sep.hMB1_inner_clear_capBdy
      hTop_inner_clear_capBdy := fun t m => (hTop_all t).2.1 m
      hMB_finDP := sep.hMB1_finDP
      hMB_dp_inner := sep.hMB1_dp_inner
      hMB_finCross := sep.hMB1_finCross
      hMB_cross_inner := sep.hMB1_cross_inner
      hBody_small := fun l j => (hBody_props l j).2.2.1
      hTop_small := fun t => (hTop_all t).1
      hTop_clear_neckSlab := fun k t => (hTop_all t).2.2.1 k
      hTop_hit_inner := fun k t => (hTop_all t).2.2.2.1 k
      hTop_hit_transv := fun k t => (hTop_all t).2.2.2.2.1 k
      Z_fill_r2 := Z_fill_r2
      hZfill_closed := hZfill_cl
      hZfill_disj := hZfill_disj
      hTop_pair := fun k t => hTop_pair t k }
    hGA_openBody_clear_bB := fun l j m => (hBody_props l j).2.2.2.1 m
    hGB_openBody_clear_bB := fun l j m => (hBody_props l j).2.2.2.2 m }⟩⟩

/-- **Master `Sub2.5` V2 Assembly Theorem (`extra05E_sub25_of_pieces`)**:
Exact V2 specialization (`P1AExtraSub2_5_Stage2GropeResolution_V2`) matching `05E_01` and
`Frontier_Swarm_V9`, derived directly via `extra05E_sub25_v2_of_v3`. -/
theorem extra05E_sub25_of_pieces
    (hP1 : Extra05ESub25_FingerShellBodies)
    (hP2 : Extra05ESub25_ChildACapFactory)
    (hP3 : Extra05ESub25_ChildBCapFactory) :
    P1AExtraSub2_5_Stage2GropeResolution_V2 :=
  extra05E_sub25_v2_of_v3 (extra05E_sub25_v3_of_pieces hP1 hP2 hP3)

end Sub25MasterAssembly

#print axioms Poincare4DModern.Core.extra05E_sub25_step1_generic_and_selection
#print axioms Poincare4DModern.Core.extra05E_sub25_v3_of_pieces
#print axioms Poincare4DModern.Core.extra05E_sub25_of_pieces
#print axioms Poincare4DModern.Core.swarmP1AExtra_05E_sub2_extraFull_v3_of_sub24_sub25v3
#print axioms Poincare4DModern.Core.swarmP1AExtra_05E_sub2Ext_extraFull_v3_of_sub24_sub25v3

end Poincare4DModern.Core
