import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1D_PushedCapAdapter4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_03_GeneralPositionAndOuterClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B0_ScaleBudget4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_BoostFramingThinning4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` — S2B Module 04B2A: Generic Caps, Stage-1 Clearances & Torus Voronoi
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2A_GenericCapsAndVoronoi4D`)

Self-contained global Step-1 / Voronoi foundation for the `S2B` Stage-2 grope resolution pipeline
(importing ONLY compiled `.olean` modules):

1. **Section 1 (Local-Finiteness & Unconditional Step 1)**:
   - `s2b_lf_of_control_and_meet`, `s2b_lf_of_finite_fiber_and_control`,
   - `s2b_stage1_thickening_lf`, `s2b_sep_MA1_lf`, `s2b_sep_MB1_lf`,
   - `s2b_isClosed_iUnion_MA1_exactDualCore`,
   - `s2b_step1_generic_and_selection`: unconditionally runs `05E_03.extra05E_exists_generic_capFamily`
     and `05E_03.extra05E_select_punctures_of_generic` on `sep.C_parA / sep.C_parB`,
   - `s2bLocalFillGropeUnion` & `s2bLocalFillGropeUnion_isClosed`: closed union of all compact
     `.localFill` grope carriers (`fill.GA.carrier ∪ fill.GB.carrier`).
2. **Section 2 (Stage-1 `.parallelTorus` Obstacle Clearances)**:
   - `s2b_stage1ParTorus_clear_crescent`: every `.parallelTorus` Stage-1 torus avoids
     `extra05E_crescentUnion Qv`,
   - `s2b_exists_bB_thin_rho`: produces `ρ_B : Qv.Q.S.κ → ℝ` (`0 < ρ_B m ≤ 1 / 2`) whose closed
     thinned attaching collar `s2bThinCapBdyB Qv ρ_B` (containing ALL of `∂(M_B1 m).core`) is
     disjoint from every `.parallelTorus` Stage-1 torus,
   - `s2b_stage1ParTorus_away_clear_retBase` & `s2b_stage1ParTorus_clear_localFillGrope`.
3. **Section 3 (Open Control-Diameter Neighborhoods & Stage-1 Torus Voronoi / Collar Transitions)**:
   - `s2b_exists_open_nhd_controlDiam`: any compact set with `HasControlDiameter r R` admits an open
     neighborhood with the same `HasControlDiameter r R`,
   - `S2BParTorusVoronoiData`, `s2b_exists_parTorusVoronoiData`, and `s2b_exists_parBranch_collarTransition`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Local-Finiteness, Unconditional Step 1 & Compact LocalFill Union -/

section GenericLFAndStep1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma s2b_lf_of_control_and_meet
    {κ : Type*} {η : ControlRadius}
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

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma s2b_lf_of_finite_fiber_and_control
    {α κ : Type*} {η : ControlRadius}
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

lemma s2b_stage1_thickening_lf
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    LocallyFinite fun l : Qv.Q.S.κ => (S1.T l).stage.toThickened.thickening :=
  s2b_lf_of_control_and_meet P.continuous_r P.proper_r Qv.Q.S.whitney_lf
    (fun l => ⟨(Qv.Q.S.b_W l).map extra05E_baseAttPt,
      (S1.T l).stage.toThickened.bdry_subset ⟨extra05E_baseAttPt, rfl⟩,
      ⟨extra05E_baseAttPt.1, (Qv.Q.S.whitney l).agrees_boundary extra05E_baseAttPt⟩⟩)
    S1.stage1_small_capSep

lemma s2b_sep_MA1_lf
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) :
    LocallyFinite fun m : Qv.Q.S.κ => Set.range (sep.M_A1 m).disc.framing :=
  s2b_lf_of_control_and_meet P.continuous_r P.proper_r Qv.Q.transverse_lf
    (fun m => ⟨(preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map extra05E_baseAttPt,
      ⟨extra05E_baseAttPt.1, (sep.M_A1 m).disc.agrees_boundary extra05E_baseAttPt⟩,
      Or.inl (Or.inl ((Qv.Q.transverseSurface m).body.basisA_subset _ ⟨extra05E_baseAttPt, rfl⟩))⟩)
    sep.hMA1_small

lemma s2b_sep_MB1_lf
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) :
    LocallyFinite fun m : Qv.Q.S.κ => Set.range (sep.M_B1 m).disc.framing :=
  s2b_lf_of_control_and_meet P.continuous_r P.proper_r Qv.Q.transverse_lf
    (fun m => ⟨(preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map extra05E_baseAttPt,
      ⟨extra05E_baseAttPt.1, (sep.M_B1 m).disc.agrees_boundary extra05E_baseAttPt⟩,
      Or.inl (Or.inl ((Qv.Q.transverseSurface m).body.basisB_subset _ ⟨extra05E_baseAttPt, rfl⟩))⟩)
    sep.validMB1.hSmall

lemma s2b_isClosed_iUnion_MA1_exactDualCore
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
    ((s2b_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
      fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed
  have hMB_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) :=
    ((s2b_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
      fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed
  exact (hMA_cl.union hMB_cl).union
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1

/-- Canonical attaching boundary for a Stage-1 `.parallelTorus` branch index `x`. -/
def s2bParBdry
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
    FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') :=
  match x.2.1 with
  | .inl j => (S1.T x.1).stage.toThickened.basisA j
  | .inr j => (S1.T x.1).stage.toThickened.basisB j

/-- Canonical initial parallel cap `C₀ x` from `sep.C_parA` / `sep.C_parB`. -/
def s2bInitCap
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    SmoothCap4D (s2bParBdry x) :=
  match x with
  | ⟨k, ⟨.inl j, h⟩⟩ => sep.C_parA k j h
  | ⟨k, ⟨.inr j, h⟩⟩ => sep.C_parB k j h

/-- Open-disk obstacle `Z_open` for `extra05E_exists_generic_capFamily`. -/
def s2bZopen
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
    v0Stage4Obs Qv ∪ extra05E_crescentUnion Qv

/-- Per-branch core obstacle `Z_core x` for `extra05E_exists_generic_capFamily`. -/
def s2bZcore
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

/-- **Unconditional Step 1 (`s2b_step1_generic_and_selection`)**:
Constructs generic transverse caps `G` and canonical puncture selection `Sel` on `sep.C_parA/B`. -/
theorem s2b_step1_generic_and_selection
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) :
    ∃ G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep),
      Nonempty (Extra05EPunctureSelection G) := by
  have hStage1_lf := s2b_stage1_thickening_lf S1
  have hZopen_cl : IsClosed (s2bZopen Qv S1) :=
    ((hStage1_lf.isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZcore_cl : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      IsClosed (s2bZcore sep x) := fun x =>
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union
      (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  have hBdy_sub_Zopen : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Set.range (s2bParBdry x).map ⊆ s2bZopen Qv S1 := by
    rintro ⟨k, ⟨j | j, h⟩⟩
    · exact ((S1.T k).stage.toThickened.basisA_subset j).trans
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))
    · exact ((S1.T k).stage.toThickened.basisB_subset j).trans
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))
  have hBdy_pw : Pairwise fun x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      Disjoint (Set.range (s2bParBdry x).map) (Set.range (s2bParBdry y).map) := by
    rintro ⟨k₁, ⟨i₁, h₁⟩⟩ ⟨k₂, ⟨i₂, h₂⟩⟩ hne
    by_cases hk : k₁ = k₂
    · subst hk
      have hi : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      have hdisj := (S1.T k₁).stage.toThickened.basis_pairwiseDisjoint hi
      cases i₁ <;> cases i₂ <;> exact hdisj
    · have hS1_pw := S1.stage1_pw hk
      have hSub1 : Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) ⟨k₁, ⟨i₁, h₁⟩⟩).map ⊆
          (S1.T k₁).stage.toThickened.thickening := by
        cases i₁ with
        | inl j₁ => exact (S1.T k₁).stage.toThickened.basisA_subset j₁
        | inr j₁ => exact (S1.T k₁).stage.toThickened.basisB_subset j₁
      have hSub2 : Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) ⟨k₂, ⟨i₂, h₂⟩⟩).map ⊆
          (S1.T k₂).stage.toThickened.thickening := by
        cases i₂ with
        | inl j₂ => exact (S1.T k₂).stage.toThickened.basisA_subset j₂
        | inr j₂ => exact (S1.T k₂).stage.toThickened.basisB_subset j₂
      exact hS1_pw.mono hSub1 hSub2
  have hInit_lf : LocallyFinite fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      Set.range (s2bInitCap sep x).disc.framing := by
    refine s2b_lf_of_finite_fiber_and_control (η := extra05_r1WhitRadius η_fill)
      P.continuous_r P.proper_r
      (fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => x.1) (fun k => ?_)
      hStage1_lf (fun x => ?_) (fun x => ?_)
    · let f : {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
          S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))} →
          SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := fun p => ⟨k, p⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨k', p⟩ hk'
      change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩
    · rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact ⟨((S1.T k).stage.toThickened.basisA j).map extra05E_baseAttPt,
          ⟨extra05E_baseAttPt.1, (sep.C_parA k j h).disc.agrees_boundary extra05E_baseAttPt⟩,
          (S1.T k).stage.toThickened.basisA_subset j ⟨extra05E_baseAttPt, rfl⟩⟩
      · exact ⟨((S1.T k).stage.toThickened.basisB j).map extra05E_baseAttPt,
          ⟨extra05E_baseAttPt.1, (sep.C_parB k j h).disc.agrees_boundary extra05E_baseAttPt⟩,
          (S1.T k).stage.toThickened.basisB_subset j ⟨extra05E_baseAttPt, rfl⟩⟩
    · rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact (sep.hCpar_small k j h).1
      · exact (sep.hCpar_small k j h).2
  have hInit_open : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
      (u : Euc 2) ∈ OpenD2 → (s2bInitCap sep x).disc.core u ∉ s2bZopen Qv S1 := by
    rintro ⟨k, ⟨j | j, h⟩⟩ u hu hmem
    · rcases hmem with (hT | hObs) | hCresc
      · rcases mem_iUnion.mp hT with ⟨l, hl⟩
        by_cases hlk : l = k
        · subst hlk
          exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 l j h).1 ⟨u, hu, rfl⟩ hl
        · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).1 ⟨u, rfl⟩
            (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))
      · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).1 ⟨u, hu, rfl⟩ hObs
      · rcases mem_iUnion.mp hCresc with ⟨m, hm⟩
        exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).1 ⟨u, hu, rfl⟩ hm
    · rcases hmem with (hT | hObs) | hCresc
      · rcases mem_iUnion.mp hT with ⟨l, hl⟩
        by_cases hlk : l = k
        · subst hlk
          exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 l j h).2 ⟨u, hu, rfl⟩ hl
        · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).2 ⟨u, rfl⟩
            (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))
      · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).2 ⟨u, hu, rfl⟩ hObs
      · rcases mem_iUnion.mp hCresc with ⟨m, hm⟩
        exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).2 ⟨u, hu, rfl⟩ hm
  have hInit_core : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint (Set.range (s2bInitCap sep x).disc.core) (s2bZcore sep x) := by
    rintro ⟨k, ⟨j | j, h⟩⟩
    · exact Disjoint.union_right (sep.hCpar_clear_ext k j h).1
        (disjoint_iUnion_right.mpr fun m => (sep.hCpar_disj_M1 m k j h).1)
    · exact Disjoint.union_right (sep.hCpar_clear_ext k j h).2
        (disjoint_iUnion_right.mpr fun m => (sep.hCpar_disj_M1 m k j h).2)
  obtain ⟨G⟩ := extra05E_exists_generic_capFamily
    (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient
    (s2bZopen Qv S1) (s2bZcore sep)
    hZopen_cl hZcore_cl hBdy_sub_Zopen hBdy_pw hInit_lf hInit_open hInit_core
  exact ⟨G, extra05E_select_punctures_of_generic G⟩

omit [SecondCountableTopology M] in
private lemma s2b_isCompact_grope1_carrier {K_obs : Set M} {b' : FramedDiskBoundary M K_obs}
    (G : SmoothModelGrope4D b' 1) : IsCompact G.carrier := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have hbody_eq : G.bodyCarrier = G.stage.toThickened.thickening :=
    subset_antisymm
      (union_subset (union_subset Subset.rfl (iUnion_subset G.stage.toThickened.basisA_subset))
        (iUnion_subset G.stage.toThickened.basisB_subset))
      (subset_union_left.trans subset_union_left)
  change IsCompact (G.bodyCarrier ∪
    ((⋃ l, Set.range (G.childA l).disc.framing) ∪ (⋃ l, Set.range (G.childB l).disc.framing)))
  rw [hbody_eq]
  exact G.stage.toThickened.isCompact_thickening.union
    ((isCompact_iUnion fun l => isCompact_range (G.childA l).disc.framing.continuous).union
      (isCompact_iUnion fun l => isCompact_range (G.childB l).disc.framing.continuous))

/-- Closed union of all compact `.localFill` grope carriers (`fill.GA.carrier ∪ fill.GB.carrier`). -/
def s2bLocalFillGropeUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  ⋃ x : Σ k : Qv.Q.S.κ, Fin (S1.C k).g,
    match S1.kind x.1 x.2 with
    | .localFill _ fill .. => fill.GA.carrier ∪ fill.GB.carrier
    | .parallelTorus .. => ∅

lemma s2bLocalFillGropeUnion_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (s2bLocalFillGropeUnion S1) := by
  have hStage1_lf := s2b_stage1_thickening_lf S1
  let Piece (x : Σ k : Qv.Q.S.κ, Fin (S1.C k).g) : Set M :=
    match S1.kind x.1 x.2 with
    | .localFill _ fill .. => fill.GA.carrier ∪ fill.GB.carrier
    | .parallelTorus .. => ∅
  have hPiece_cl : ∀ x, IsClosed (Piece x) := fun ⟨k, j⟩ => by
    dsimp only [Piece]
    cases hk : S1.kind k j with
    | localFill _ fill =>
      exact ((s2b_isCompact_grope1_carrier fill.GA).union (s2b_isCompact_grope1_carrier fill.GB)).isClosed
    | parallelTorus => exact isClosed_empty
  have hPiece_lf : LocallyFinite Piece := by
    let LocIdx := {x : Σ k : Qv.Q.S.κ, Fin (S1.C k).g // ¬ S1.isParTorus x.1 x.2}
    have hLoc_lf : LocallyFinite (fun y : LocIdx => Piece y.1) := by
      refine s2b_lf_of_finite_fiber_and_control (η := stage4LoopFillRadius_A3 η)
        P.continuous_r P.proper_r (fun y : LocIdx => y.1.1) (fun k => ?_) hStage1_lf (fun y => ?_) (fun y => ?_)
      · let f : {j : Fin (S1.C k).g // ¬ S1.isParTorus k j} → LocIdx := fun p => ⟨⟨k, p.1⟩, p.2⟩
        refine (Set.finite_range f).subset ?_
        rintro ⟨⟨k', j'⟩, h'⟩ hk'; change k' = k at hk'; subst hk'; exact ⟨⟨j', h'⟩, rfl⟩
      · rcases y with ⟨⟨k, j⟩, hnot⟩
        dsimp only [Piece]
        cases hk : S1.kind k j with
        | parallelTorus => exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
        | localFill _ fill htor_eq _ _ _ _ _ =>
          refine ⟨fill.bA.map extra05E_baseAttPt,
            Or.inl (Or.inl (Or.inl (Or.inl (fill.GA.stage.toThickened.bdry_subset ⟨extra05E_baseAttPt, rfl⟩)))), ?_⟩
          rw [S1.stage1_thickening_eq k]
          refine Or.inr (mem_iUnion.mpr ⟨j, torusBasisAMap extra05E_baseAttPt,
            extra05E_torusBasisAMap_baseAtt_mem, ?_⟩)
          rw [htor_eq, ← fill.hbA_map extra05E_baseAttPt]
      · rcases y with ⟨⟨k, j⟩, hnot⟩
        dsimp only [Piece]
        cases hk : S1.kind k j with
        | parallelTorus => exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
        | localFill _ fill _ _ _ _ _ hsm =>
          exact hsm.mono (union_subset fill.hGA_sub fill.hGB_sub)
    intro z
    obtain ⟨U, hUz, hUfin⟩ := hLoc_lf z
    refine ⟨U, hUz, (hUfin.image Subtype.val).subset ?_⟩
    rintro x ⟨y, hyP, hyU⟩
    by_cases hpar : S1.isParTorus x.1 x.2
    · cases hk : S1.kind x.1 x.2 with
      | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
      | parallelTorus => simp [Piece, hk] at hyP
    · exact ⟨⟨x, hpar⟩, ⟨y, hyP, hyU⟩, rfl⟩
  exact hPiece_lf.isClosed_iUnion hPiece_cl

end GenericLFAndStep1

/-! ## Section 2: Stage-1 `.parallelTorus` Clearances (`crescent`, `bB_thin`, `retBase`, `localFillGrope`) -/

section Stage1ParTorusClearances

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every `.parallelTorus` Stage-1 torus avoids `extra05E_crescentUnion Qv`. -/
lemma s2b_stage1ParTorus_clear_crescent
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} (hpar : S1.isParTorus k j) :
    Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (extra05E_crescentUnion Qv) := by
  have hEx := hClear.2.2.2.1 k j
  have hKd := hClear.2.2.1 k j
  cases hk : S1.kind k j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
    rw [hk] at hEx hKd
    obtain ⟨K_n, _, hsub, hKn_disj⟩ := hEx
    obtain ⟨hα0, hα200, hρ8, _, _⟩ := hKd
    rw [Set.disjoint_left]
    rintro y hyTor hCr
    rcases hsub hyTor with hyKn | ⟨w, hw, rfl⟩
    · exact Set.disjoint_left.mp hKn_disj hyKn (Or.inl (Or.inl (hCr_sub hCr)))
    · rcases mem_iUnion.mp hCr with ⟨m, z_c, hzc, hEq⟩
      rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap_eq w] at hEq
      have hw_norm := swarmParTorusMap_norm_bounds sgn hα0 hα200 hρ0 hρ8 hw
      have hw4 : swarmParTorusMap sgn α ρ w ∈ Metric.closedBall (0 : Euc4) 4 := by
        rcases hw with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
        have hv0 : |v 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv).trans_lt (by norm_num)
        have hv1 : |v 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv).trans_lt (by norm_num)
        exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0_cliffRhoSq_swarmParTorusMap sgn hα hρ0 hρ hθ hφ hv0 hv1).2)
      have hzc4 : z_c ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0ModelArchedCrescent_bounds hzc).2.2.2.2.2.1)
      by_cases hml : m = l
      · subst hml
        have hzEq := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
          hzc4 hw4 hEq
        linarith only [hw_norm.2.2.2.1, hzEq ▸ (v0ModelArchedCrescent_bounds hzc).2.1]
      · exact Set.disjoint_left.mp (hCorner_pw hml)
          ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨z_c, hzc4, rfl⟩)
          (hEq ▸ (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le ⟨_, hw4, rfl⟩)

/-- Thinned 3D attaching collar of `b_B m` at normal radius `ρ_B m` (strictly containing `∂(M_B1 m).core`). -/
def s2bThinCapBdyB
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (ρ_B : Qv.Q.S.κ → ℝ) : Set M :=
  ⋃ m : Qv.Q.S.κ,
    (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ''
      {p : attachingRegion | ‖(p.1.2 : Euc 2)‖ ≤ ρ_B m}

/-- Produces `ρ_B : Qv.Q.S.κ → ℝ` (`0 < ρ_B m ≤ 1 / 2`) whose closed thinned attaching collar
`s2bThinCapBdyB Qv ρ_B` is **100% disjoint** from EVERY `.parallelTorus` Stage-1 torus! -/
theorem s2b_exists_bB_thin_rho
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1) :
    ∃ ρ_B : Qv.Q.S.κ → ℝ,
      (∀ m, 0 < ρ_B m ∧ ρ_B m ≤ 1 / 2) ∧
      IsClosed (s2bThinCapBdyB Qv ρ_B) ∧
      ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), S1.isParTorus k j →
        Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B) := by
  have hStage1_lf := s2b_stage1_thickening_lf S1
  have hTarget_fin (m : Qv.Q.S.κ) :
      {x : SwarmV5.SwarmStage1ParPunctureIdx S1 | S1.parTorusLabel x.1 x.2.1 x.2.2 = m}.Finite := by
    let K_m : Set M := (Qv.Q.cornerChart m).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
    have hKm_cpt : IsCompact K_m :=
      (isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
        ((Qv.Q.cornerChart m).chart.scaledEmbed_contMDiffOn (Qv.Q.cornerChart m).scale_four.le).continuousOn
    have hKfin : {k : Qv.Q.S.κ | ((S1.T k).stage.toThickened.thickening ∩ K_m).Nonempty}.Finite :=
      extra05E_lf_finite_inter_compact hStage1_lf hKm_cpt
    refine (hKfin.biUnion fun k _ => Set.finite_range
      (fun j : {j : Fin (S1.C k).g // S1.isParTorus k j} =>
        (⟨k, j⟩ : SwarmV5.SwarmStage1ParPunctureIdx S1))).subset ?_
    rintro ⟨k, j, hpar⟩ hm
    change S1.parTorusLabel k j hpar = m at hm
    refine mem_biUnion ?_ ⟨⟨j, hpar⟩, rfl⟩
    cases hk : S1.kind k j with
    | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
    | parallelTorus l sgn α ρ hα hρ0 hρ hbasisA _ =>
      obtain ⟨hl, _, _, _⟩ := S1.parTorus_eq_of_kind k j hk hpar
      have hlm : l = m := hl.symm.trans hm; subst hlm
      have hpt_T : (S1.t k).torusMap j (torusBasisAMap extra05E_baseAttPt) ∈ (S1.T k).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq k]
        exact Or.inr (mem_iUnion.mpr ⟨j, torusBasisAMap extra05E_baseAttPt, extra05E_torusBasisAMap_baseAtt_mem, rfl⟩)
      have hpt_Km : (S1.t k).torusMap j (torusBasisAMap extra05E_baseAttPt) ∈ K_m := by
        have h4 : (S1.t k).torusMap j (torusBasisAMap extra05E_baseAttPt) =
            (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusBasisAMap extra05E_baseAttPt)) := by
          rw [hbasisA extra05E_baseAttPt,
            ← (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).basisA_eq extra05E_baseAttPt,
            (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap_eq]
        rw [h4]
        refine ⟨swarmParTorusMap sgn α ρ (torusBasisAMap extra05E_baseAttPt), ?_, rfl⟩
        rcases (modelPuncturedTorus4D_subset_swarmFullThickTorus4D extra05E_torusBasisAMap_baseAtt_mem) with
          ⟨θ, φ, v, hθ, hφ, hv, hEq⟩
        rw [hEq]
        have hv0 : |v 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv).trans_lt (by norm_num)
        have hv1 : |v 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv).trans_lt (by norm_num)
        exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0_cliffRhoSq_swarmParTorusMap sgn hα hρ0 hρ hθ hφ hv0 hv1).2)
      exact ⟨_, hpt_T, hpt_Km⟩
  let ρ_B : Qv.Q.S.κ → ℝ := fun m =>
    let s := (hTarget_fin m).toFinset
    if hne : s.Nonempty then
      min (1 / 2) (s.inf' hne fun x => S1.parTorusAlpha x.1 x.2.1 x.2.2)
    else 1 / 2
  have hρ_bounds : ∀ m, 0 < ρ_B m ∧ ρ_B m ≤ 1 / 2 := fun m => by
    dsimp only [ρ_B]
    split_ifs with hne
    · refine ⟨lt_min (by norm_num) ?_, min_le_left _ _⟩
      rw [Finset.lt_inf'_iff]; intro x _; exact (hClear.1 x).1
    · norm_num
  have hρ_le_α : ∀ (x : SwarmV5.SwarmStage1ParPunctureIdx S1),
      ρ_B (S1.parTorusLabel x.1 x.2.1 x.2.2) ≤ S1.parTorusAlpha x.1 x.2.1 x.2.2 := fun x => by
    set m := S1.parTorusLabel x.1 x.2.1 x.2.2
    dsimp only [ρ_B]
    have hx_mem : x ∈ (hTarget_fin m).toFinset := (hTarget_fin m).mem_toFinset.mpr rfl
    have hne : (hTarget_fin m).toFinset.Nonempty := ⟨x, hx_mem⟩
    rw [dite_eq_left hne]
    exact (min_le_right _ _).trans (Finset.inf'_le _ hx_mem)
  have hThin_cl : IsClosed (s2bThinCapBdyB Qv ρ_B) := by
    have hLF : LocallyFinite fun m : Qv.Q.S.κ =>
        (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ''
          {p : attachingRegion | ‖(p.1.2 : Euc 2)‖ ≤ ρ_B m} :=
      Qv.Q.transverse_lf.subset fun m _ ⟨p, _, hp⟩ =>
        Or.inl (Or.inl ((Qv.Q.transverseSurface m).body.basisB_subset _ ⟨p, hp⟩))
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have : CompactSpace StandardHandle := inferInstance
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp
        (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
    refine hLF.isClosed_iUnion fun m => ?_
    have hsub_cl : IsClosed {p : attachingRegion | ‖(p.1.2 : Euc 2)‖ ≤ ρ_B m} :=
      isClosed_le ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm) continuous_const
    have hmap_cont : Continuous (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
      have hEq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map =
          fun p : attachingRegion => (Qv.capSmooth m (extra05_capBIdx Qv m)).disc.framing p.1 :=
        funext fun p => ((Qv.capSmooth m (extra05_capBIdx Qv m)).disc.agrees_boundary p).symm
      rw [hEq]
      exact (Qv.capSmooth m (extra05_capBIdx Qv m)).disc.framing.continuous.comp continuous_subtype_val
    exact (hsub_cl.isCompact.image hmap_cont).isClosed
  refine ⟨ρ_B, hρ_bounds, hThin_cl, fun k j hpar => ?_⟩
  have hEx := hClear.2.2.2.1 k j
  have hKd := hClear.2.2.1 k j
  cases hk : S1.kind k j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
    rw [hk] at hEx hKd
    obtain ⟨K_n, _, hsub, hKn_disj⟩ := hEx
    obtain ⟨hα0, hα200, hρ8, _, _⟩ := hKd
    obtain ⟨hl_eq, _, hα_eq, _⟩ := S1.parTorus_eq_of_kind k j hk hpar
    have hρl_le : ρ_B l ≤ α := by
      have h1 := hρ_le_α ⟨k, j, hpar⟩
      rwa [hl_eq, hα_eq] at h1
    rw [Set.disjoint_left]
    rintro y hyTor hB
    rcases mem_iUnion.mp hB with ⟨m, p, hp_norm, hp_eq⟩
    rcases hsub hyTor with hyKn | ⟨w, hw, hw_eq⟩
    · exact Set.disjoint_left.mp hKn_disj hyKn
        (Or.inr (mem_iUnion₂.mpr ⟨m, extra05_capBIdx Qv m, p.1,
          ((Qv.capSmooth m (extra05_capBIdx Qv m)).disc.agrees_boundary p).trans hp_eq⟩))
    · rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap_eq w] at hw_eq
      have hp_mod : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map p =
          (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
        rw [hLift.basisB_map_eq m p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
      rw [hp_mod] at hp_eq
      have hw4 : swarmParTorusMap sgn α ρ w ∈ Metric.closedBall (0 : Euc4) 4 := by
        rcases hw with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
        have hv0 : |v 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv).trans_lt (by norm_num)
        have hv1 : |v 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv).trans_lt (by norm_num)
        exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0_cliffRhoSq_swarmParTorusMap sgn hα hρ0 hρ hθ hφ hv0 hv1).2)
      have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
      by_cases hml : m = l
      · subst hml
        have hzEq := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
          hp4 hw4 (hp_eq.trans hw_eq.symm)
        have hw_lb := (swarmParTorusMap_norm_bounds sgn hα0 hα200 hρ0 hρ8 hw).1
        have hsin_lb : (3 / 8 : ℝ) * α ≤ Real.sin (α - 2 * ρ) := by
          have hpos : 0 < α - 2 * ρ := by linarith only [hα0, hρ8]
          have hhi : α - 2 * ρ ≤ 1 / 2 := by linarith only [hα200, hρ0]
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hpos
            Real.continuous_sin.continuousOn (fun x _ => Real.hasDerivAt_sin x)
          rw [Real.sin_zero, sub_zero, sub_zero] at hslope
          have hcos_ξ : (1 / 2 : ℝ) ≤ Real.cos ξ := by
            nlinarith only [Real.one_sub_sq_div_two_le_cos (x := ξ), hξ.1, hξ.2, hhi]
          have hmul := congrArg (· * (α - 2 * ρ)) hslope
          rw [div_mul_cancel₀ _ hpos.ne'] at hmul
          nlinarith only [hmul, hcos_ξ, hpos, hρ8]
        have hp_diff : ‖euc4FstCLM (swarmModelMeridianB.framing p.1)‖ -
            ‖euc4SndCLM (swarmModelMeridianB.framing p.1)‖ ≤ α / 256 := by
          set t : ℝ := (p.1.2 : Euc 2) 1 / 8
          have ht_le : |t| ≤ α / 8 := by
            have h1 : |(p.1.2 : Euc 2) 1| ≤ ρ_B m :=
              (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (1 : Fin 2)).trans hp_norm
            dsimp only [t]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [h1, hρl_le]
          have hfst := (v0_meridianB_attaching_bounds p).2.2
          have hsnd : ‖euc4SndCLM (swarmModelMeridianB.framing p.1)‖ = 1 - (Real.cos t - Real.sin t) / 64 := by
            have hr2_pos : 0 < 1 - (Real.cos t - Real.sin t) / 64 := by
              linarith [(abs_le.mp (Real.abs_cos_le_one t)).2, (abs_le.mp (Real.abs_sin_le_one t)).1]
            change ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 p.1))‖ = _
            unfold swarmMeridianBExt
            have h2 : euc4SndCLM (euc2ProdToEuc4
                ((1 - (Real.cos ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8) +
                    Real.sin ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8)) / 64) •
                  rotAngle2D (swarmShiftAngle ((euc4SndCLM (handleToEuc4 p.1)) 0 / 8)) torusBaseE0,
                 (1 - (Real.cos ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8) -
                    Real.sin ((euc4SndCLM (handleToEuc4 p.1)) 1 / 8)) / 64) •
                  swarmDiskShift2D (-euc4FstCLM (handleToEuc4 p.1)))) =
                (1 - (Real.cos t - Real.sin t) / 64) • swarmDiskShift2D (-(p.1.1 : Euc 2)) := by
              simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, t]
            rw [h2, norm_smul, Real.norm_of_nonneg hr2_pos.le, norm_swarmDiskShift2D, norm_neg,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          rw [hfst, hsnd]
          have hsin_le : |Real.sin t| ≤ α / 8 := Real.abs_sin_le_abs.trans ht_le
          linarith [(abs_le.mp hsin_le).1]
        rw [hzEq] at hp_diff
        linarith only [hw_lb, hsin_lb, hp_diff, hα0]
      · exact Set.disjoint_left.mp (hCorner_pw hml)
          ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hp4, rfl⟩)
          ((hp_eq.trans hw_eq.symm) ▸
            (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le ⟨_, hw4, rfl⟩)

/-- Every `.parallelTorus` Stage-1 torus away-compactum avoids the own retained base `S1.B.swarmRetainedBase S1.ρ k`. -/
lemma s2b_stage1ParTorus_away_clear_retBase
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (isB : Bool) :
    Disjoint ((S1.t k).torusMap j '' s2bTorusAwayCompact isB) (S1.B.swarmRetainedBase S1.ρ k) := by
  rw [Set.disjoint_left]
  rintro y ⟨z, ⟨hz_mod, t, ht, hang⟩, rfl⟩ hyRet
  have hmem : (S1.t k).torusMap j z ∈
      ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ∀ l, (S1.δ k).1 l ≤ ‖(p.1 : Euc 2) - (S1.C k).u l‖})) ∩
      ((S1.t k).torusMap j '' modelPuncturedTorus4D) :=
    ⟨hyRet, ⟨z, hz_mod, rfl⟩⟩
  rw [(S1.t k).hbase_inter_torus j] at hmem
  rcases hmem with ⟨_, ⟨p, hp_eq, rfl⟩, hFeq⟩
  let θ_p : Euc 2 := ((S1.δ k).1 j)⁻¹ • ((p.1 : Euc 2) - (S1.C k).u j)
  have hδpos : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
  have hθp_n : ‖θ_p‖ = 1 := by
    dsimp only [θ_p]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδpos.le), hp_eq, inv_mul_cancel₀ hδpos.ne']
  let ar : attachingRegion := ⟨(⟨θ_p, mem_closedBall_zero_iff.mpr hθp_n.le⟩, p.2), mem_sphere_zero_iff_norm.mpr hθp_n⟩
  have hp_repr : (S1.C k).u j + (S1.δ k).1 j • (ar.1.1 : Euc 2) = p.1.1 := by
    change (S1.C k).u j + (S1.δ k).1 j • (((S1.δ k).1 j)⁻¹ • ((p.1 : Euc 2) - (S1.C k).u j)) = p.1.1
    rw [smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul, add_sub_cancel]
  have hgl : (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) =
      (S1.t k).torusMap j (torusThickMap
        ((S1.t k).seamParam j ⟨ar.1.1.1, ar.2⟩).1.1.1
        ((S1.t k).seamParam j ⟨ar.1.1.1, ar.2⟩).1.2.1 p.2.1) := by
    have h1 := (S1.t k).hseam_glue j ar
    have harg : handleToEuc4 (⟨(S1.C k).u j + (S1.δ k).1 j • (ar.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]; rw [hp_repr]; exact mem_closedBall_zero_iff.mp p.1.2⟩, ar.1.2) =
        handleToEuc4 p := by
      congr 1; exact Prod.ext (Subtype.ext hp_repr) rfl
    rw [← harg]; exact h1
  set q := (S1.t k).seamParam j ⟨ar.1.1.1, ar.2⟩
  let z' : Euc4 := torusThickMap q.1.1.1 q.1.2.1 p.2.1
  have hz'_mod : z' ∈ modelPuncturedTorus4D :=
    ⟨((q.1.1, q.1.2), p.2), ⟨le_of_eq q.2.symm, trivial⟩, rfl⟩
  have hz_eq : z = z' := (S1.t k).htor_inj j hz_mod hz'_mod (hFeq.symm.trans hgl)
  have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.1.1.2)
    (mem_sphere_zero_iff_norm.mp q.1.2.2) (mem_closedBall_zero_iff.mp p.2.2)
  rw [hz_eq] at hang
  have hanti_lb : (1 : ℝ) ≤ ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_le.mp ht).1, Real.two_le_pi], by linarith [(abs_le.mp ht).2, Real.two_le_pi]⟩
    nlinarith [Real.cos_sq_add_sin_sq t]
  have hq2 : ‖(q.1.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.1.2 : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16 := q.2
  cases isB
  · simp only [Bool.false_eq_true, ↓reduceIte] at hang
    have h1 : (q.1.1 : Euc 2) = rotAngle2D t torusAntiE0 := hinv.1.symm.trans hang
    rw [h1] at hq2; nlinarith [sq_nonneg ‖(q.1.2 : Euc 2) - torusBaseE0‖]
  · simp only [↓reduceIte] at hang
    have h2 : (q.1.2 : Euc 2) = rotAngle2D t torusAntiE0 := hinv.2.1.symm.trans hang
    rw [h2] at hq2; nlinarith [sq_nonneg ‖(q.1.1 : Euc 2) - torusBaseE0‖]

/-- Every `.parallelTorus` Stage-1 torus avoids the closed compact `.localFill` grope union `s2bLocalFillGropeUnion S1`. -/
lemma s2b_stage1ParTorus_clear_localFillGrope
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} (hpar : S1.isParTorus k j) :
    Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bLocalFillGropeUnion S1) := by
  rw [Set.disjoint_left]
  rintro y hyTor hyLoc
  rcases mem_iUnion.mp hyLoc with ⟨⟨k₂, j₂⟩, hy₂⟩
  cases hk2 : S1.kind k₂ j₂ with
  | parallelTorus => simp [hk2] at hy₂
  | localFill _ fill _ _ hoth _ _ _ =>
    simp only [hk2] at hy₂
    have hyLB : y ∈ (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
      (union_subset fill.hGA_sub fill.hGB_sub) hy₂
    by_cases hkk : k₂ = k
    · subst hkk
      have hjne : j ≠ j₂ := by
        rintro rfl; simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk2] at hpar
      exact Set.disjoint_left.mp (hoth j hjne) hyLB hyTor
    · have hfor := S1.localFill_disj_foreign_stage1 k₂ k hkk j₂
      rw [hk2] at hfor
      exact Set.disjoint_left.mp hfor hyLB (Or.inr (mem_iUnion.mpr ⟨j, hyTor⟩))

end Stage1ParTorusClearances

/-! ## Section 3: Open Control-Diameter Thickening & Stage-1 Torus Voronoi / Collar Transitions -/

section Stage1VoronoiAndCollars

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Any compact set `K_c ⊆ M` satisfying `HasControlDiameter r R K_c` admits an open neighborhood
`W ⊇ K_c` still satisfying `HasControlDiameter r R W`. -/
lemma s2b_exists_open_nhd_controlDiam
    (hr : Continuous r) {R : ControlRadius} {K_c : Set M}
    (hK_cpt : IsCompact K_c) (hK_small : HasControlDiameter r R K_c) :
    ∃ W : Set M, IsOpen W ∧ K_c ⊆ W ∧ HasControlDiameter r R W := by
  let U : Set (M × M) := {p : M × M | dist (r p.1) (r p.2) < R (r p.1)}
  have hU_open : IsOpen U :=
    isOpen_lt ((hr.comp continuous_fst).dist (hr.comp continuous_snd))
      (R.continuous_toFun.comp (hr.comp continuous_fst))
  have hsub : K_c ×ˢ K_c ⊆ U := fun p hp => hK_small p.1 hp.1 p.2 hp.2
  obtain ⟨δ, hδ0, hδ_sub⟩ := (hK_cpt.prod hK_cpt).exists_thickening_subset_open hU_open hsub
  refine ⟨Metric.thickening δ K_c, Metric.isOpen_thickening, Metric.self_subset_thickening hδ0 K_c,
    fun x hx y hy => ?_⟩
  obtain ⟨x₀, hx₀, hxd⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨y₀, hy₀, hyd⟩ := Metric.mem_thickening_iff.mp hy
  have hdist : dist (x, y) (x₀, y₀) < δ := by rw [Prod.dist_eq]; exact max_lt hxd hyd
  exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨(x₀, y₀), ⟨hx₀, hy₀⟩, hdist⟩)

/-- Canonical `.parallelTorus` Stage-1 torus index of a branch `x : SwarmOblig2BParBranchIdx`. -/
def s2bParBranchTorusIdx
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) : SwarmV5.SwarmStage1ParPunctureIdx S1 :=
  ⟨x.1, (Sum.elim id id x.2.1).cast (hG_eq x.1), x.2.2⟩

/-- Packaged Voronoi open neighborhoods `U_tor t` and injective chart neighborhoods `V_inj t`
for every Stage-1 `.parallelTorus` torus. -/
structure S2BParTorusVoronoiData
    {η : ControlRadius} (η_tor : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) where
  U_tor : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M
  hUtor_open : ∀ t, IsOpen (U_tor t)
  hUtor_sub : ∀ t, (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D ⊆ U_tor t
  hUtor_pw : Pairwise (Disjoint on U_tor)
  hUtor_small : ∀ t, HasControlDiameter r η_tor (U_tor t)
  V_inj : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set Euc4
  hVinj_open : ∀ t, IsOpen (V_inj t)
  hMod_Vinj : ∀ t, modelPuncturedTorus4D ⊆ V_inj t
  hVinj_dom : ∀ t, V_inj t ⊆ (S1.t t.1).torusOpenDom t.2.1
  hVinj_inj : ∀ t, Set.InjOn ((S1.t t.1).torusMap t.2.1) (V_inj t)
  hVinj_Utor : ∀ t, (S1.t t.1).torusMap t.2.1 '' V_inj t ⊆ U_tor t

/-- Unconditionally builds `S2BParTorusVoronoiData` for `S1`. -/
theorem s2b_exists_parTorusVoronoiData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    Nonempty (S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1) := by
  classical
  let K_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M :=
    (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D
  have hKtor_cpt (t) : IsCompact (K_tor t) :=
    s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono ((S1.t t.1).htor_dom t.2.1))
  have hKtor_ne (t) : (K_tor t).Nonempty :=
    ⟨(S1.t t.1).torusMap t.2.1 (torusBasisAMap extra05E_baseAttPt),
      torusBasisAMap extra05E_baseAttPt, extra05E_torusBasisAMap_baseAtt_mem, rfl⟩
  have hKtor_pw : Pairwise (Disjoint on K_tor) := by
    rintro ⟨k₁, j₁, h₁⟩ ⟨k₂, j₂, h₂⟩ hne
    by_cases hk : k₁ = k₂
    · subst hk
      have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      exact (S1.t k₁).htor_pw hj
    · exact (S1.torus_pw_cross hk).mono
        (subset_iUnion (fun j => (S1.t k₁).torusMap j '' modelPuncturedTorus4D) j₁)
        (subset_iUnion (fun j => (S1.t k₂).torusMap j '' modelPuncturedTorus4D) j₂)
  have hKtor_lf : LocallyFinite K_tor :=
    s2b_lf_of_finite_fiber_and_control (η := stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
      P.continuous_r P.proper_r
      (fun t : SwarmV5.SwarmStage1ParPunctureIdx S1 => t.1)
      (fun k => by
        let f : {j : Fin (S1.C k).g // S1.isParTorus k j} → SwarmV5.SwarmStage1ParPunctureIdx S1 :=
          fun p => ⟨k, p⟩
        refine (Set.finite_range f).subset ?_
        rintro ⟨k', p⟩ hk'; change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩)
      (s2b_stage1_thickening_lf S1)
      (fun t => by
        obtain ⟨y, hy⟩ := hKtor_ne t
        exact ⟨y, hy, S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, hy⟩)⟩)
      (fun t => S1.torus_small t.1 t.2.1)
  obtain ⟨U_vor, hUvor_open, hUvor_sub, hUvor_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost K_tor hKtor_lf
      (fun t => (hKtor_cpt t).isClosed) hKtor_ne hKtor_pw
  have hW_ex (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      ∃ W : Set M, IsOpen W ∧ K_tor t ⊆ W ∧ HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) W :=
    s2b_exists_open_nhd_controlDiam P.continuous_r (hKtor_cpt t)
      (hasControlDiameter_mono_radius (extra05E_loopFill_twoRoundEta_le η_fill) (S1.torus_small t.1 t.2.1))
  choose W_sm hWsm_open hWsm_sub hWsm_small using hW_ex
  let U_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M := U_vor t ∩ W_sm t
  have hUtor_open (t) : IsOpen (U_tor t) := (hUvor_open t).inter (hWsm_open t)
  have hUtor_sub (t) : K_tor t ⊆ U_tor t := subset_inter (hUvor_sub t) (hWsm_sub t)
  have hUtor_pw : Pairwise (Disjoint on U_tor) := fun _ _ hne =>
    (hUvor_pw hne).mono inter_subset_left inter_subset_left
  have hUtor_small (t) : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (U_tor t) :=
    (hWsm_small t).mono inter_subset_right
  have hV_ex (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      ∃ V : Set Euc4, IsOpen V ∧ modelPuncturedTorus4D ⊆ V ∧ V ⊆ (S1.t t.1).torusOpenDom t.2.1 ∧
        Set.InjOn ((S1.t t.1).torusMap t.2.1) V ∧ (S1.t t.1).torusMap t.2.1 '' V ⊆ U_tor t := by
    obtain ⟨r₀, hr0, hr0_dom, hr0_inj⟩ := r2b_injOn_open_nhds_of_compact
      ((S1.t t.1).htor_open t.2.1) s2b_isCompact_modelPuncturedTorus4D
      ((S1.t t.1).htor_dom t.2.1) ((S1.t t.1).htor_cd t.2.1)
      ((S1.t t.1).htor_bij t.2.1) ((S1.t t.1).htor_inj t.2.1)
    let V := Metric.thickening r₀ modelPuncturedTorus4D ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' U_tor t
    refine ⟨V, (((S1.t t.1).htor_cd t.2.1).continuousOn.mono hr0_dom).isOpen_inter_preimage
      Metric.isOpen_thickening (hUtor_open t),
      fun z hz => ⟨Metric.self_subset_thickening hr0 _ hz, hUtor_sub t ⟨z, hz, rfl⟩⟩,
      inter_subset_left.trans hr0_dom, hr0_inj.mono inter_subset_left,
      fun _ ⟨_, hz, hEq⟩ => hEq ▸ hz.2⟩
  choose V_inj hV_open hMod_V hV_dom hV_inj hV_Utor using hV_ex
  exact ⟨⟨U_tor, hUtor_open, hUtor_sub, hUtor_pw, hUtor_small,
    V_inj, hV_open, hMod_V, hV_dom, hV_inj, hV_Utor⟩⟩

/-- Builds `S2BCollarTransition` for any `.parallelTorus` branch `x` of a generic cap family `G`. -/
theorem s2b_exists_parBranch_collarTransition
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    Nonempty (S2BCollarTransition ((S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1)
      (V.V_inj (s2bParBranchTorusIdx x)) (G.C x) x.2.1.isRight) := by
  set t := s2bParBranchTorusIdx x
  refine s2b_exists_collar_transition ((S1.t x.1).htor_cd t.2.1) ((S1.t x.1).htor_bij t.2.1)
    (V.hVinj_open t) (V.hMod_Vinj t) (V.hVinj_dom t) (V.hVinj_inj t) (G.C x) x.2.1.isRight ?_ ?_
  · intro p
    rw [(G.C x).disc.agrees_boundary p]
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · simp only [s2bParBdry, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [s2bParBdry, Sum.isRight_inr, ↓reduceIte]; rfl
  · rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hmem
    exact G.open_disj x u hu (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1,
      S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, hmem⟩)⟩)))

end Stage1VoronoiAndCollars

#print axioms s2b_step1_generic_and_selection
#print axioms s2bLocalFillGropeUnion_isClosed
#print axioms s2b_stage1ParTorus_clear_crescent
#print axioms s2b_exists_bB_thin_rho
#print axioms s2b_stage1ParTorus_away_clear_retBase
#print axioms s2b_stage1ParTorus_clear_localFillGrope
#print axioms s2b_exists_parTorusVoronoiData
#print axioms s2b_exists_parBranch_collarTransition

end Poincare4DModern.Core
