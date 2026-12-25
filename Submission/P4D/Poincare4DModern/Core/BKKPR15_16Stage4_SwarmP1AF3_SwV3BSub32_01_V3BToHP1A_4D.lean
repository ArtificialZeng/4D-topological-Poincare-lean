import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_01A_V3BStagePushdownEngines4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01_V3BSub32ToHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G3_StrictCapsOffWall4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_03_Pass2AGAClose4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` `Sub3.2` Endgame Adapter (`SwV3BSub32_01`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_01_V3BToHP1A_4D`)

Closes the **100% unobstructed full-width `b_B` Path Alpha `V3B` → `BdyV2Round2TubedWhitneyFamily`
→ untouched frozen `Poincare4DModern.Core.hP1A_v3`** adapter with **ZERO** `V0_03B` (`openBody ∩ b_B = ∅`)
hypothesis and **ZERO** `S'.hDisj_MB` assumption:

1. **`swV3BSub32_nearGA_caps_v3b` & `swV3BSub32_nearGB_corridor_v3b`**:
   Self-contained `(9/20) * R`-shell `V3B` Stage-2 `GA` (`b_B`-free) and `GB` (vertical-corridor) cap
   bundles from bare `V0Round1WitnessV2` + the 4-field `CdxAstraV3BStagePaths` invariant
   (`hTor_clear`, `hOuter_clear` on `3/4 ≤ ‖u‖ < 1`, `hFiber_iff`, `hPath_clear`).
2. **`swV3BSub32_pass2A_GA_family_v3b`**:
   Clears ALL near Stage-2 `GA` branches sequentially via `swV3BSub32_surfaceStage_pushdown_one_v3b`
   (`SwV3BSub32_01A`), preserving `v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪ Stage1 ∪ far`.
3. **`swV3BSub32_pass2B_GB_onePass_v3b`**:
   Clears ALL near Stage-2 `GB` branches in ONE simultaneous vertical-corridor pass via
   `swV3BSub32_onePass_GB_family_engine_v3b` (`SwV3BSub32_01A`), delivering literal `hf_vert_corridor`.
4. **`swV3BSub32_pass2_of_stagePaths` & `swV3BSub32_finWhitney_of_v3b`**:
   Unconditionally closes `CdxAstraV3BPass2 W` and `Nonempty (BdyV2Round2TubedWhitneyFamily ...)`!
5. **`SwV3BSub32Supply` & `swV3BSub32_hP1A_v3_of_v3b_supply`**:
   Direct Path Alpha master adapter straight into **untouched frozen `Poincare4DModern.Core.hP1A_v3`**
   (using unconditionally sealed Slot 1 `SwRootWire_02` + `Sub3.1` + `Sub3.2(V3B)` + `Sub3.3/3.4` + `Sub4..6`)!
6. **`swV3BSub32_stagePaths_of_v3` & `swV3BSub32_stagePaths_of_outerHalf`**:
   Kernel sanity check (strict generalization of frozen `V3`) and direct 1-call adapter from `1/2 ≤ ‖u‖`
   + `IsPathConnected` (matching `SwRootWireV3BBranchOk` and `Sub24_07B`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with ZERO `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Sub32Asm CdxAstraV3B
open scoped Manifold ContDiff Classical

/-! ## Section 1: Radius Helper & `V3B` Near-`GA`/`GB` Cap Bundles -/

section NearStage2V3BCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Monotone radius upgrade of bare `V0Round1WitnessV2` from `extra05_r1CapRadius η_fill`
(`r2Whit / 12`) to `chainControlRadius (extra05_r2WhitRadius η_fill) 2 _` (`r2Whit / 8`), matching
`V0SecondSphereFamily`. -/
def swV3BSub32_witnessV2_to_sphereRadius
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) :
    V0Round1WitnessV2Gen (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
      (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) Qv hLift S1 S2_r1 :=
  have hle : ∀ t : HalfLine,
      extra05_r1CapRadius η_fill t ≤ chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t := fun t => by
    have h1 : extra05_r1CapRadius η_fill t = extra05_r2WhitRadius η_fill t / 12 := by
      unfold extra05_r1CapRadius
      rw [chainControlRadius_eq_div_of_one_lipschitz _ (s32c_r2Whit_one_lipschitz η_fill)]
      norm_num
    rw [h1, s32c_chain2_r2Whit_eq_div]
    linarith [(extra05_r2WhitRadius η_fill).pos t]
  W.widen hle

lemma swV3BSub32_witnessV2_to_sphereRadius_M_B
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) :
    (swV3BSub32_witnessV2_to_sphereRadius W).M_B = W.M_B := by
  unfold swV3BSub32_witnessV2_to_sphereRadius
  exact V0Round1WitnessV2Gen.widen_M_B _ W

/-- Self-contained `(9/20) * R`-shell `V3B` Stage-2 `GA` `b_B`-free cap bundle from bare
`V0Round1WitnessV2` + `CdxAstraV3BStagePaths`. -/
theorem swV3BSub32_nearGA_caps_v3b
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B)
    (hSph_capBdy : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (p₀ : M) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (hNear : ((S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ∩
      {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty)
    (hV3B : CdxAstraV3BStagePaths (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv)) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GA l j').stage
    let U_sh : Set M := {y : M | dist (r p₀) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}
    let K_bad : Set M := v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ v6StepDKbB Qv →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ ∀ y ∈ Set.range D, y ∈ U_sh) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ ∀ y ∈ Set.range D, y ∈ U_sh) := by
  let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
  let U_sh : Set M := {y : M | dist (r p₀) (r y) < (9 / 20 : ℝ) * R}
  have hUsh_open : IsOpen U_sh := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  let hlf := s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1
  have hS1_lf : LocallyFinite fun m : Qv.Q.S.κ => (S1.T m).stage.toThickened.thickening :=
    hlf.subset fun m => subset_union_left.trans subset_union_left
  have hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier :=
    hlf.subset fun m => by
      rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨j'', hA | hB⟩
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j'', hA⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j'', hB⟩)
  let K_forS1 : Set M := ⋃ (m : Qv.Q.S.κ) (_ : m ≠ l), (S1.T m).stage.toThickened.thickening
  have hKforS1_cl : IsClosed K_forS1 :=
    (hS1_lf.subset fun m => Set.iUnion_subset fun _ => Subset.rfl).isClosed_iUnion fun m =>
      isClosed_iUnion_of_finite fun _ => (S1.T m).stage.toThickened.isCompact_thickening.isClosed
  let K_ext : Set M := v0Stage4Obs_noCapBdy Qv ∪ K_forS1
  have hKext_cl : IsClosed K_ext := (v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hKforS1_cl
  rcases hNear with ⟨y₁, hy₁A, hy₁Sh⟩
  have h920 := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
    Qv hLift S1 S2_r1 W S'.toV0SecondSphereFamilyGen l j' false (by simpa using hy₁A) hy₁Sh
  have hRaw := ga_strict_caps Qv hLift hCorner_pw ownProbe S1 hS1_own
    hKind hExt S2_r1 (swV3BSub32_witnessV2_to_sphereRadius W) S'.toV0SecondSphereFamilyGen hSph_capBdy hS2_lf
    l j hKext_cl hUsh_open
    ((sub32Asm_sphere_avoid_obs_and_forS1 Qv hLift S1 S2_r1 S' l).1.union_right
      (Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hml =>
        (sub32Asm_sphere_avoid_obs_and_forS1 Qv hLift S1 S2_r1 S' l).2 m hml))
    (fun y hy => (h920.2.2 y hy).trans (by dsimp only [R]; linarith))
    (fun u hu hret v hmem => hmem.elim
      (sub32Asm_stage1_base_avoid_obs_noOwn Qv hLift S1 S2_r1 W l hu hret v)
      fun hfor => by
        rcases Set.mem_iUnion.mp hfor with ⟨m, hm⟩
        rcases Set.mem_iUnion.mp hm with ⟨hml, hym⟩
        have hy_S1 : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ (S1.T l).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq l]; left
          exact ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
            ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m' => (hret m').le, rfl⟩, rfl⟩
        exact (Set.disjoint_left.mp (S1.stage1_pw (Ne.symm hml)) hy_S1 hym).elim)
    ((sub32Asm_stage1_torus_avoid_obs Qv hLift S1 hTorNS l j).union_right
      (Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hml =>
        (S1.stage1_pw (Ne.symm hml)).mono_left fun y hy => by
          dsimp only; rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)))
    (fun y hy => (h920.2.1 y hy).trans (by dsimp only [R]; linarith))
    ((sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W l j' false).1.union_right
      (Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hml =>
        S2_r1.branchBodyDisjointForeignStage1 l m (Ne.symm hml) (Sum.inl j')))
    (fun y hy => (h920.1 y (by simpa using hy)).trans (by dsimp only [R]; linarith))
    hV3B
  have hKsub : v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
      (⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ⊆
      K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪
      (⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) := by
    rintro y (((hobs | hbB) | hS1) | hS2)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hobs)))
    · exact Or.inl (Or.inl (Or.inr hbB))
    · rcases Set.mem_iUnion.mp hS1 with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml; exact Or.inl (Or.inr hm)
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hml, hm⟩⟩))))
    · exact Or.inr hS2
  refine ⟨fun u₀ hu₀ hret hnobB => ?_, fun j₂ θ₀ φ₀ hQ => ?_⟩
  · obtain ⟨rm, hrm0, hC⟩ := hRaw.1 u₀ hnobB hu₀ hret
    exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
      obtain ⟨D, h0, hav, hsh⟩ := hC r₀ hr0 hrle
      exact ⟨D, h0, hav.mono_right hKsub, fun y hy => hsh hy⟩⟩
  · obtain ⟨rm, hrm0, hC⟩ := hRaw.2.2 j₂ θ₀ φ₀ hQ
    exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
      obtain ⟨D, h0, hav, hsh⟩ := hC r₀ hr0 hrle
      exact ⟨D, h0, hav.mono_right hKsub, fun y hy => hsh hy⟩⟩

/-- Self-contained `(9/20) * R`-shell `V3B` Stage-2 `GB` vertical-corridor cap bundle from bare
`V0Round1WitnessV2` + `CdxAstraV3BStagePaths`. -/
theorem swV3BSub32_nearGB_corridor_v3b
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B)
    (hSph_capBdy : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (p₀ : M) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (hNear : ((S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ∩
      {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty)
    (hV3B : CdxAstraV3BStagePaths (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv)) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GB l j').stage
    let U_sh : Set M := {y : M | dist (r p₀) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}
    let K_bad : Set M := v0Stage4Obs_noCapBdy Qv ∪
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    let HasCorData (bd : ℝ → BoundaryS1 → M) : Prop :=
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = bd r₀ z) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
          (∀ y ∈ Set.range H_all ∪ Set.range D_outer, y ∈ U_sh) ∧
          Disjoint (Set.range H_all) (v6StepDKMB Qv W.M_B) ∧
          Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval,
            H_all (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv)
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ v6StepDKbB Qv →
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      HasCorData fun r₀ z => st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) := by
  let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
  let U_sh : Set M := {y : M | dist (r p₀) (r y) < (9 / 20 : ℝ) * R}
  have hUsh_open : IsOpen U_sh := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  let hlf := s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1
  have hS1_lf : LocallyFinite fun m : Qv.Q.S.κ => (S1.T m).stage.toThickened.thickening :=
    hlf.subset fun m => subset_union_left.trans subset_union_left
  have hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier :=
    hlf.subset fun m => by
      rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨j'', hA | hB⟩
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j'', hA⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j'', hB⟩)
  let K_forS1 : Set M := ⋃ (m : Qv.Q.S.κ) (_ : m ≠ l), (S1.T m).stage.toThickened.thickening
  have hKforS1_cl : IsClosed K_forS1 :=
    (hS1_lf.subset fun m => Set.iUnion_subset fun _ => Subset.rfl).isClosed_iUnion fun m =>
      isClosed_iUnion_of_finite fun _ => (S1.T m).stage.toThickened.isCompact_thickening.isClosed
  let K_ext : Set M := v0Stage4Obs_noCapBdy Qv ∪ K_forS1
  have hKext_cl : IsClosed K_ext := (v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hKforS1_cl
  rcases hNear with ⟨y₁, hy₁B, hy₁Sh⟩
  have h920 := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
    Qv hLift S1 S2_r1 W S'.toV0SecondSphereFamilyGen l j' true (by simpa using hy₁B) hy₁Sh
  have hRaw := gb_strict_corridors Qv hLift hCorner_pw ownProbe S1 hS1_own
    hKind hExt S2_r1 (swV3BSub32_witnessV2_to_sphereRadius W) S'.toV0SecondSphereFamilyGen hSph_capBdy hS2_lf
    l j hKext_cl hUsh_open
    ((sub32Asm_sphere_avoid_obs_and_forS1 Qv hLift S1 S2_r1 S' l).1.union_right
      (Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hml =>
        (sub32Asm_sphere_avoid_obs_and_forS1 Qv hLift S1 S2_r1 S' l).2 m hml))
    (fun y hy => (h920.2.2 y hy).trans (by dsimp only [R]; linarith))
    (fun u hu hret v hmem => hmem.elim
      (sub32Asm_stage1_base_avoid_obs_noOwn Qv hLift S1 S2_r1 W l hu hret v)
      fun hfor => by
        rcases Set.mem_iUnion.mp hfor with ⟨m, hm⟩
        rcases Set.mem_iUnion.mp hm with ⟨hml, hym⟩
        have hy_S1 : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ (S1.T l).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq l]; left
          exact ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
            ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m' => (hret m').le, rfl⟩, rfl⟩
        exact (Set.disjoint_left.mp (S1.stage1_pw (Ne.symm hml)) hy_S1 hym).elim)
    ((sub32Asm_stage1_torus_avoid_obs Qv hLift S1 hTorNS l j).union_right
      (Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hml =>
        (S1.stage1_pw (Ne.symm hml)).mono_left fun y hy => by
          dsimp only; rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)))
    (fun y hy => (h920.2.1 y hy).trans (by dsimp only [R]; linarith))
    ((sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W l j' true).1.union_right
      (Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hml =>
        S2_r1.branchBodyDisjointForeignStage1 l m (Ne.symm hml) (Sum.inr j')))
    (fun y hy => (h920.1 y (by simpa using hy)).trans (by dsimp only [R]; linarith))
    hV3B
  rw [swV3BSub32_witnessV2_to_sphereRadius_M_B] at hRaw
  have hKsub : v0Stage4Obs_noCapBdy Qv ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
      (⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ⊆
      K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
      (⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) := by
    rintro y ((hobs | hS1) | hS2)
    · exact Or.inl (Or.inl (Or.inl hobs))
    · rcases Set.mem_iUnion.mp hS1 with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml; exact Or.inl (Or.inr hm)
      · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hml, hm⟩⟩)))
    · exact Or.inr hS2
  refine ⟨fun u₀ hu₀ hret hnobB => ?_, fun j₂ θ₀ φ₀ hQ => ?_⟩
  · obtain ⟨rm, hrm0, hC⟩ := hRaw.1 u₀ hnobB hu₀ hret
    exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
      obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hC r₀ hr0 hrle
      exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hKsub, fun y hy => hsh hy, hMB, hbB, harc⟩⟩
  · obtain ⟨rm, hrm0, hC⟩ := hRaw.2.2 j₂ θ₀ φ₀ hQ
    exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
      obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hC r₀ hr0 hrle
      exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hKsub, fun y hy => hsh hy, hMB, hbB, harc⟩⟩

end NearStage2V3BCaps

/-! ## Section 2: Unconditional `V3B` Pass 2A (`GA`) + Pass 2B (`GB`) Closure -/

section V3BPass2Close

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Pass 2A (`GA`) Unconditional `V3B` Family Push-Down (`swV3BSub32_pass2A_GA_family_v3b`)**:
Clears ALL Stage-2 `GA` branches sequentially from Pass-1 `f₁` using
`swV3BSub32_surfaceStage_pushdown_one_v3b` (`SwV3BSub32_01A`) + `swV3BSub32_nearGA_caps_v3b`. -/
theorem swV3BSub32_pass2A_GA_family_v3b
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (hGA_v3b : ∀ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
      CdxAstraV3BStagePaths (S2_r1.GA l j').stage (v6StepDKbB Qv))
    (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B)
    (hCapClear : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (p₀ : M)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj_v0 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (v0Stage4Obs Qv))
    (hΦ_disj_s1 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (s32cStage1Obstacle Qv hLift S1 S2_r1))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    {f₁ : Euc 2 → M}
    (hf₁_cont : ContinuousOn f₁ parabLens2D)
    (hf₁_bdry : ∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₁_disj : Disjoint (f₁ '' parabLens2D)
      (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        ⋃ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
          let body := if isB then (S2_r1.GB l j').bodyCarrier else (S2_r1.GA l j').bodyCarrier
          if (body ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty
          then ∅ else body))
    (hf₁_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f₁ p)) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) :
    let R := extra05_r2WhitRadius η_fill (r p₀)
    let K_GB_far : Set M :=
      ⋃ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
        if ((S2_r1.GB l j').bodyCarrier ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
        then ∅ else (S2_r1.GB l j').bodyCarrier
    ∃ f₂ : Euc 2 → M,
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₂ '' parabLens2D)
        (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
          (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          (⋃ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus), (S2_r1.GA l j').bodyCarrier) ∪
          K_GB_far) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f₂ p)) < (9 / 20 : ℝ) * R) := by
  classical
  let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  let hlf := s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1
  have hS1_lf : LocallyFinite fun m : Qv.Q.S.κ => (S1.T m).stage.toThickened.thickening :=
    hlf.subset fun m => subset_union_left.trans subset_union_left
  let K_S2_far : Set M :=
    ⋃ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
      let body := if isB then (S2_r1.GB l j').bodyCarrier else (S2_r1.GA l j').bodyCarrier
      if (body ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty then ∅ else body
  have hKS2_far_cl : IsClosed K_S2_far := by
    refine (hlf.subset fun l => ?_).isClosed_iUnion fun l =>
      isClosed_iUnion_of_finite fun j' => isClosed_iUnion_of_finite fun isB => ?_
    · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨j', hj'⟩; rcases Set.mem_iUnion.mp hj' with ⟨isB, hb⟩
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb
        split_ifs at hb; · exact hb.elim
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j', hb⟩))
      · simp only [↓reduceIte] at hb
        split_ifs at hb; · exact hb.elim
        exact Or.inr (Set.mem_iUnion.mpr ⟨j', hb⟩)
    · cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs; · exact isClosed_empty
        exact (bdyV2_height1_bodyCarrier_isCompact _).isClosed
      · simp only [↓reduceIte]
        split_ifs; · exact isClosed_empty
        exact (bdyV2_height1_bodyCarrier_isCompact _).isClosed
  have hS1_all_cl : IsClosed (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) :=
    hS1_lf.isClosed_iUnion fun m => (S1.T m).stage.toThickened.isCompact_thickening.isClosed
  -- Enumerate finitely many near `GA` branches:
  let GA_near_set : Set (Σ l : Qv.Q.S.κ, Fin (S1.C l).g) :=
    {x | ((S2_r1.GA x.1 (x.2.cast (S1.stage1_basis_props x.1).1.symm)).bodyCarrier ∩
      {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty}
  have hGA_fin : GA_near_set.Finite := sub32Asm_finite_near_stage2_branches Qv hLift S1 S2_r1 p₀ false
  let GA_fin : Finset (Σ l : Qv.Q.S.κ, Fin (S1.C l).g) := hGA_fin.toFinset
  let eGA : Fin GA_fin.card ≃ GA_fin := GA_fin.equivFin.symm
  let idx : Fin GA_fin.card → Σ l : Qv.Q.S.κ, Fin (S1.C l).g := fun a => (eGA a).1
  have hIdx_inj : Function.Injective idx := fun a b h => eGA.injective (Subtype.ext h)
  let j'GA : ∀ a : Fin GA_fin.card, Fin (S1.T (idx a).1).stage.toThickened.genus :=
    fun a => (idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm
  have hIdx_near : ∀ a : Fin GA_fin.card,
      ((S2_r1.GA (idx a).1 (j'GA a)).bodyCarrier ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty :=
    fun a => hGA_fin.mem_toFinset.mp (eGA a).2
  have hΦ_disj_bB : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (v6StepDKbB Qv) :=
    hΦ_disj_v0.mono_right fun y hy => by
      rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩))
  have hKS2_far_sub_s1 : K_S2_far ⊆ s32cStage1Obstacle Qv hLift S1 S2_r1 := by
    rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
    rcases Set.mem_iUnion.mp hj'' with ⟨isB, hb⟩
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb
      split_ifs at hb; · exact hb.elim
      exact Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inl (Set.mem_iUnion.mpr ⟨j'', hb⟩)⟩)
    · simp only [↓reduceIte] at hb
      split_ifs at hb; · exact hb.elim
      exact Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr (Set.mem_iUnion.mpr ⟨j'', hb⟩)⟩)
  -- Induct over `k ≤ GA_fin.card`, clearing one near `GA` stage per step:
  have hLoop : ∀ k : ℕ, k ≤ GA_fin.card →
      ∃ fk : Euc 2 → M,
        ContinuousOn fk parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, fk p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (fk '' parabLens2D)
          ((v0Stage4Obs_noCapBdy Qv ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
            K_S2_far ∪ ⋃ (a : Fin GA_fin.card) (_ : a.1 < k), (S2_r1.GA (idx a).1 (j'GA a)).bodyCarrier) ∪
            v6StepDKbB Qv) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (fk p)) < (9 / 20 : ℝ) * R) := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨f₁, hf₁_cont, hf₁_bdry, hf₁_disj.mono_right ?_, hf₁_shell⟩
      rintro y ((((hobs | hS1) | hfar) | hprev) | hbB)
      · exact Or.inl (Or.inl (Or.inl hobs))
      · exact Or.inl (Or.inr hS1)
      · exact Or.inr hfar
      · rcases Set.mem_iUnion.mp hprev with ⟨_, hlt⟩; rcases Set.mem_iUnion.mp hlt with ⟨h0, _⟩; omega
      · exact Or.inl (Or.inl (Or.inr hbB))
    | succ k ih =>
      intro hk_le
      obtain ⟨fk, hfk_c, hfk_b, hfk_av, hfk_sh⟩ := ih (Nat.le_of_succ_le hk_le)
      let a : Fin GA_fin.card := ⟨k, hk_le⟩
      let st := (S2_r1.GA (idx a).1 (j'GA a)).stage
      have hSt_eq : st.toThickened.thickening = (S2_r1.GA (idx a).1 (j'GA a)).bodyCarrier :=
        (bdyV2_height1_bodyCarrier_eq _).symm
      let K_keep_nobB : Set M := v0Stage4Obs_noCapBdy Qv ∪
        (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        K_S2_far ∪ ⋃ (c : Fin GA_fin.card) (_ : c.1 < k), (S2_r1.GA (idx c).1 (j'GA c)).bodyCarrier
      have hKkeep_cl : IsClosed K_keep_nobB :=
        (((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hS1_all_cl).union hKS2_far_cl).union <|
          isClosed_iUnion_of_finite fun c => isClosed_iUnion_of_finite fun _ =>
            (bdyV2_height1_bodyCarrier_isCompact _).isClosed
      have hKkeep_sub_s1 : K_keep_nobB ⊆ s32cStage1Obstacle Qv hLift S1 S2_r1 := by
        rintro y (((hobs | hS1) | hfar) | hprev)
        · exact Or.inl (Or.inl hobs)
        · exact Or.inl (Or.inr hS1)
        · exact hKS2_far_sub_s1 hfar
        · rcases Set.mem_iUnion.mp hprev with ⟨c, hc⟩; rcases Set.mem_iUnion.mp hc with ⟨_, hyc⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨(idx c).1, Or.inl (Set.mem_iUnion.mpr ⟨j'GA c, hyc⟩)⟩)
      have hSt_sub_s1 : st.toThickened.thickening ⊆ s32cStage1Obstacle Qv hLift S1 S2_r1 := by
        rw [hSt_eq]; intro y hy
        exact Or.inr (Set.mem_iUnion.mpr ⟨(idx a).1, Or.inl (Set.mem_iUnion.mpr ⟨j'GA a, hy⟩)⟩)
      have hCaps := swV3BSub32_nearGA_caps_v3b Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS
        hKind hExt S2_r1 W S' hCapClear p₀ (idx a).1 (idx a).2 (hIdx_near a) (hGA_v3b (idx a).1 (j'GA a))
      have hKbad_sub : K_keep_nobB ∪ v6StepDKbB Qv ∪ st.toThickened.thickening ⊆
          v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
            (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
            ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
              (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier := by
        rintro y (((((hobs | hS1) | hfar) | hprev) | hbB) | hst)
        · exact Or.inl (Or.inl (Or.inl hobs))
        · exact Or.inl (Or.inr hS1)
        · rcases Set.mem_iUnion.mp hfar with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          rcases Set.mem_iUnion.mp hj'' with ⟨isB, hb⟩
          cases isB
          · simp only [Bool.false_eq_true, ↓reduceIte] at hb
            split_ifs at hb; · exact hb.elim
            exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j'', Or.inl hb⟩⟩)
          · simp only [↓reduceIte] at hb
            split_ifs at hb; · exact hb.elim
            exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j'', Or.inr hb⟩⟩)
        · rcases Set.mem_iUnion.mp hprev with ⟨c, hc⟩; rcases Set.mem_iUnion.mp hc with ⟨_, hyc⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨(idx c).1, Set.mem_iUnion.mpr ⟨j'GA c, Or.inl hyc⟩⟩)
        · exact Or.inl (Or.inl (Or.inr hbB))
        · rw [hSt_eq] at hst
          exact Or.inr (Set.mem_iUnion.mpr ⟨(idx a).1, Set.mem_iUnion.mpr ⟨j'GA a, Or.inl hst⟩⟩)
      have hOpen_nobB : Disjoint (st.toThickened.thickening \
          Set.range ((S1.T (idx a).1).stage.toThickened.basisA (j'GA a)).map) K_keep_nobB := by
        rw [hSt_eq, Set.disjoint_left]
        rintro y ⟨hyG, hynB⟩ (((hobs | hS1) | hfar) | hprev)
        · exact Set.disjoint_left.mp
            (sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W (idx a).1 (j'GA a) false).1 hyG hobs
        · rcases Set.mem_iUnion.mp hS1 with ⟨m, hm⟩
          by_cases hml : m = (idx a).1
          · subst hml; exact hynB (S2_r1.seamA _ (j'GA a) ▸ ⟨hyG, hm⟩)
          · exact Set.disjoint_left.mp
              (S2_r1.branchBodyDisjointForeignStage1 (idx a).1 m (Ne.symm hml) (Sum.inl (j'GA a))) hyG hm
        · rcases Set.mem_iUnion.mp hfar with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          rcases Set.mem_iUnion.mp hj'' with ⟨isB, hb⟩
          cases isB
          · simp only [Bool.false_eq_true, ↓reduceIte] at hb
            split_ifs at hb with hN; · exact hb.elim
            have hne_s : (⟨(idx a).1, Sum.inl (j'GA a)⟩ :
                Σ l, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) ≠
                ⟨m, Sum.inl j''⟩ := by
              intro h; injection h with h1 h2; subst h1
              have hj_eq : j'GA a = j'' := Sum.inl.inj (eq_of_heq h2)
              rw [← hj_eq] at hN; exact hN (hIdx_near a)
            exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne_s) hyG hb
          · simp only [↓reduceIte] at hb
            split_ifs at hb; · exact hb.elim
            have hne_s : (⟨(idx a).1, Sum.inl (j'GA a)⟩ :
                Σ l, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) ≠
                ⟨m, Sum.inr j''⟩ := by
              intro h; injection h with h1 h2; subst h1; exact Sum.inl_ne_inr (eq_of_heq h2)
            exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne_s) hyG hb
        · rcases Set.mem_iUnion.mp hprev with ⟨c, hc⟩; rcases Set.mem_iUnion.mp hc with ⟨hlt, hyc⟩
          have hne_ca : c ≠ a := fun h => Nat.lt_irrefl k (by subst h; exact hlt)
          have hne_s : (⟨(idx a).1, Sum.inl (j'GA a)⟩ :
              Σ l, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) ≠
              ⟨(idx c).1, Sum.inl (j'GA c)⟩ := by
            suffices ∀ x₁ x₂ : Σ l : Qv.Q.S.κ, Fin (S1.C l).g,
                (⟨x₁.1, Sum.inl (x₁.2.cast (S1.stage1_basis_props x₁.1).1.symm)⟩ :
                  Σ l, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) =
                ⟨x₂.1, Sum.inl (x₂.2.cast (S1.stage1_basis_props x₂.1).1.symm)⟩ → x₁ = x₂ from
              fun h => hne_ca (hIdx_inj (this _ _ h).symm)
            rintro ⟨l₁, j₁⟩ ⟨l₂, j₂⟩ hEq
            injection hEq with hl hj; subst hl
            exact congrArg (Sigma.mk l₁) (Fin.ext (congrArg Fin.val (Sum.inl.inj (eq_of_heq hj))))
          exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne_s) hyG hyc
      obtain ⟨fk1, hfk1_c, hfk1_b, hfk1_av, hfk1_sh⟩ :=
        swV3BSub32_surfaceStage_pushdown_one_v3b P.continuous_r
          (η_r2W := extra05_r2WhitRadius η_fill) (c := (9 / 20 : ℝ)) (L := (1 / 12 : ℝ))
          (by norm_num) (by norm_num) s32c_shell_param_ok (s32c_r2Whit_lipschitz η_fill)
          hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_shell st hKkeep_cl (bdyV2_v6StepDKbB_isClosed Qv)
          (fun y hy => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
            ⟨(idx a).1, (S2_r1.seamA (idx a).1 (j'GA a) ▸ hy).2⟩))))
          hOpen_nobB (hGA_v3b (idx a).1 (j'GA a)).hTor_clear
          (δ_out := 1 / 4) (by norm_num) (by norm_num)
          (fun u v h1 h2 => (hGA_v3b (idx a).1 (j'GA a)).hOuter_clear u v (by linarith) h2)
          (hGA_v3b (idx a).1 (j'GA a)).hFiber_iff
          (fun y hy => by
            rw [hSt_eq] at hy
            rcases hIdx_near a with ⟨y₁, hy₁A, hy₁Sh⟩
            have h920 := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
              Qv hLift S1 S2_r1 W S'.toV0SecondSphereFamilyGen (idx a).1 (j'GA a) false
              (by simpa using hy₁A) hy₁Sh
            exact (h920.1 y (by simpa using hy)).trans (by linarith))
          ((hΦ_disj_s1.mono_right hKkeep_sub_s1).union_right hΦ_disj_bB)
          (hΦ_disj_s1.mono_right hSt_sub_s1)
          hfk_c hfk_b hfk_av hfk_sh
          (fun u₀ hu₀ hret hnobB => by
            obtain ⟨rm, hrm0, hC⟩ := hCaps.1 u₀ hu₀ hret hnobB
            exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
              obtain ⟨D, h0, hav, hsh⟩ := hC r₀ hr0 hrle
              exact ⟨D, h0, hav.mono_right hKbad_sub, hsh⟩⟩)
          (fun j₂ θ₀ φ₀ hQ => by
            obtain ⟨rm, hrm0, hC⟩ := hCaps.2 j₂ θ₀ φ₀ hQ
            exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
              obtain ⟨D, h0, hav, hsh⟩ := hC r₀ hr0 hrle
              exact ⟨D, h0, hav.mono_right hKbad_sub, hsh⟩⟩)
      refine ⟨fk1, hfk1_c, hfk1_b, hfk1_av.mono_right ?_, hfk1_sh⟩
      rintro y ((((hobs | hS1) | hfar) | hprev) | hbB)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hobs))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hS1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hfar)))
      · rcases Set.mem_iUnion.mp hprev with ⟨c, hc⟩; rcases Set.mem_iUnion.mp hc with ⟨hlt, hyc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hlt', hyc⟩⟩)))
        · have hca : c = a := Fin.ext heq
          subst hca; right; rwa [hSt_eq]
      · exact Or.inl (Or.inr hbB)
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_av, hf₂_sh⟩ := hLoop GA_fin.card le_rfl
  refine ⟨f₂, hf₂_c, hf₂_b, hf₂_av.mono_right ?_, hf₂_sh⟩
  rintro y ((((hobs | hbB) | hS1) | hGA) | hGBfar)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hobs)))
  · exact Or.inr hbB
  · exact Or.inl (Or.inl (Or.inl (Or.inr hS1)))
  · rcases Set.mem_iUnion.mp hGA with ⟨l, hl⟩; rcases Set.mem_iUnion.mp hl with ⟨j', hyGA⟩
    by_cases hnear : ((S2_r1.GA l j').bodyCarrier ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
    · let j : Fin (S1.C l).g := j'.cast (S1.stage1_basis_props l).1
      have hj_eq : j.cast (S1.stage1_basis_props l).1.symm = j' := Fin.ext rfl
      have hmem_set : (⟨l, j⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ∈ GA_near_set := by
        show ((S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ∩ _).Nonempty
        rw [hj_eq]; exact hnear
      let a : Fin GA_fin.card := eGA.symm ⟨⟨l, j⟩, hGA_fin.mem_toFinset.mpr hmem_set⟩
      have ha_eq : idx a = ⟨l, j⟩ := by dsimp only [idx, a]; simp
      left; right; refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a.2, ?_⟩⟩
      have hEq_GA : (S2_r1.GA (idx a).1 (j'GA a)).bodyCarrier = (S2_r1.GA l j').bodyCarrier := by
        have hF : ∀ x : Σ m : Qv.Q.S.κ, Fin (S1.C m).g, x = ⟨l, j⟩ →
            (S2_r1.GA x.1 (x.2.cast (S1.stage1_basis_props x.1).1.symm)).bodyCarrier = (S2_r1.GA l j').bodyCarrier := by
          intro x hx; subst hx; rw [hj_eq]
        exact hF (idx a) ha_eq
      rw [hEq_GA]; exact hyGA
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨false, by
        simpa [hnear] using hyGA⟩⟩⟩)))
  · rcases Set.mem_iUnion.mp hGBfar with ⟨l, hl⟩; rcases Set.mem_iUnion.mp hl with ⟨j', hyGB⟩
    exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨true, hyGB⟩⟩⟩)))

set_option maxHeartbeats 1200000 in
/-- **Pass 2B (`GB`) Unconditional `V3B` One-Pass Close (`swV3BSub32_pass2B_GB_onePass_v3b`)**:
Clears ALL near Stage-2 `GB` branches simultaneously via `swV3BSub32_onePass_GB_family_engine_v3b`
(`SwV3BSub32_01A`) + `swV3BSub32_nearGB_corridor_v3b`, delivering literal `hf_vert_corridor`. -/
theorem swV3BSub32_pass2B_GB_onePass_v3b
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (hGB_v3b : ∀ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
      CdxAstraV3BStagePaths (S2_r1.GB l j').stage (v6StepDKbB Qv))
    (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B)
    (hCapClear : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (p₀ : M) (capBIdx : Qv.Q.S.κ)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj_v0 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (v0Stage4Obs Qv))
    (hΦ_disj_s1 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (s32cStage1Obstacle Qv hLift S1 S2_r1))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    {φ_F : Euc 2 ≃ₜ Euc 2} {δ_strip : ℝ} (hδs0 : 0 < δ_strip) (hδs_lt : δ_strip < ρ_c / 4)
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
        discCoreMap4D (W.M_B capBIdx).disc (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ k : Qv.Q.S.κ, ∀ v : ClosedD2,
      ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
        (W.M_B k).disc.core v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
          k = capBIdx ∧ v.1 = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ k : Qv.Q.S.κ, ∀ v : ClosedD2, ∀ s : ℝ, |s| < 1 →
      (W.M_B k).disc.core v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])))
    {f₂ : Euc 2 → M}
    (hf₂_cont : ContinuousOn f₂ parabLens2D)
    (hf₂_bdry : ∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₂_disj : Disjoint (f₂ '' parabLens2D)
      (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus), (S2_r1.GA l j').bodyCarrier) ∪
        ⋃ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
          if ((S2_r1.GB l j').bodyCarrier ∩
            {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty
          then ∅ else (S2_r1.GB l j').bodyCarrier))
    (hf₂_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f₂ p)) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) :
    ∃ f_core : Euc 2 → M,
      ContinuousOn f_core parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∧
      Disjoint (f_core '' parabLens2D) (s32cStage1Obstacle Qv hLift S1 S2_r1) ∧
      (∀ p ∈ parabLens2D, f_core p ∈ v6StepDKMB Qv W.M_B →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ v6StepDKbB Qv) := by
  classical
  let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hr_proper : IsProperMap r :=
    isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  let hlf := s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1
  have hS1_lf : LocallyFinite fun m : Qv.Q.S.κ => (S1.T m).stage.toThickened.thickening :=
    hlf.subset fun m => subset_union_left.trans subset_union_left
  have hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier :=
    hlf.subset fun m => by
      rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨j'', hA | hB⟩
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j'', hA⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j'', hB⟩)
  -- 1. Finite family of `W.M_B` caps meeting the closed `(9/20) * R`-shell (+ `capBIdx`):
  have hMB_lf : LocallyFinite (fun k : Qv.Q.S.κ => Set.range (W.M_B k).disc.framing) := by
    let p_att : attachingRegion :=
      ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf fun R_b => ?_
    obtain ⟨L_b, _, hLb⟩ := exists_bound_controlRadius_on_Iic (extra05_r1CapRadius η_fill) R_b
    refine ⟨R_b + L_b, fun k x hx hxr => ?_⟩
    let y : M := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p_att
    have hy_MB : y ∈ Set.range (W.M_B k).disc.framing :=
      ⟨p_att.1, (W.M_B k).disc.agrees_boundary p_att⟩
    have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
      Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p_att, rfl⟩))
    have hd : |(r x).1 - (r y).1| ≤ L_b := by
      simpa [Subtype.dist_eq, Real.dist_eq] using
        (W.validMB.hSmall k x hx y hy_MB).le.trans (hLb _ hxr)
    exact ⟨y, hy_car, by linarith [(abs_le.mp hd).1]⟩
  let S_MB_set : Set Qv.Q.S.κ := insert capBIdx
    {k : Qv.Q.S.κ | (Set.range (W.M_B k).disc.core ∩
      {y : M | dist (r p₀) (r y) ≤ (9 / 20 : ℝ) * R}).Nonempty}
  have hSMB_fin : S_MB_set.Finite :=
    ((hMB_lf.subset fun k => (W.M_B k).disc.range_core_subset).finite_nonempty_inter_compact
      (v6attack_isCompact_closedShell hr_proper (extra05_r2WhitRadius η_fill) (9 / 20 : ℝ) p₀)).insert capBIdx
  let eMB := hSMB_fin.toFinset.equivFin
  let N_B : ℕ := hSMB_fin.toFinset.card
  let idxMB : Fin N_B → Qv.Q.S.κ := fun k => (eMB.symm k).1
  have hidxMB_inj : Function.Injective idxMB := fun a b h => eMB.symm.injective (Subtype.ext h)
  let k_self : Fin N_B := eMB ⟨capBIdx, hSMB_fin.mem_toFinset.mpr (Set.mem_insert _ _)⟩
  have hkself_eq : idxMB k_self = capBIdx := congrArg Subtype.val (eMB.symm_apply_apply _)
  let B_surf : Fin N_B → Euc 2 → M := fun k => discCoreMap4D (W.M_B (idxMB k)).disc
  have hB_cd : ∀ k : Fin N_B, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_surf k) := fun k =>
    (W.M_B (idxMB k)).disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hKMB_cov : ∀ y ∈ v6StepDKMB Qv W.M_B, dist (r p₀) (r y) < (9 / 20 : ℝ) * R →
      ∃ k : Fin N_B, ∃ u ∈ Metric.closedBall (0 : Euc 2) 1, B_surf k u = y := by
    intro y hy hysh
    rcases Set.mem_iUnion.mp hy with ⟨m, v, rfl⟩
    have hm_in : m ∈ hSMB_fin.toFinset :=
      hSMB_fin.mem_toFinset.mpr (Or.inr ⟨(W.M_B m).disc.core v, ⟨v, rfl⟩, hysh.le⟩)
    let k : Fin N_B := eMB ⟨m, hm_in⟩
    have hk_eq : idxMB k = m := congrArg Subtype.val (eMB.symm_apply_apply _)
    refine ⟨k, v.1, v.2, ?_⟩
    dsimp only [B_surf]; rw [hk_eq, discCoreMap4D_eq_core]
  -- 2. Finite pairwise-disjoint family of near Stage-2 `GB` branches:
  have hGB_fin := sub32Asm_finite_near_stage2_branches Qv hLift S1 S2_r1 p₀ true
  let eGB := hGB_fin.toFinset.equivFin
  let N_GB : ℕ := hGB_fin.toFinset.card
  let idxGB : Fin N_GB → Σ l : Qv.Q.S.κ, Fin (S1.C l).g := fun a => (eGB.symm a).1
  have hidxGB_inj : Function.Injective idxGB := fun a b h => eGB.symm.injective (Subtype.ext h)
  let j'GB : ∀ a : Fin N_GB, Fin (S1.T (idxGB a).1).stage.toThickened.genus :=
    fun a => (idxGB a).2.cast (S1.stage1_basis_props (idxGB a).1).1.symm
  have hGB_near : ∀ a : Fin N_GB,
      ((S2_r1.GB (idxGB a).1 (j'GB a)).bodyCarrier ∩
        {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty := fun a => by
    have hm := hGB_fin.mem_toFinset.mp (eGB.symm a).2
    simpa [idxGB, j'GB, R] using hm
  let stGB : ∀ a : Fin N_GB,
      SmoothModelSurfaceStage4D ((S1.T (idxGB a).1).stage.toThickened.basisB (j'GB a)) :=
    fun a => (S2_r1.GB (idxGB a).1 (j'GB a)).stage
  have hSt_eq : ∀ a : Fin N_GB, (stGB a).toThickened.thickening = (S2_r1.GB (idxGB a).1 (j'GB a)).bodyCarrier :=
    fun a => (bdyV2_height1_bodyCarrier_eq (S2_r1.GB (idxGB a).1 (j'GB a))).symm
  have hSt_pw : Pairwise fun a c_a : Fin N_GB =>
      Disjoint (stGB a).toThickened.thickening (stGB c_a).toThickened.thickening := by
    intro a c_a hne
    rw [hSt_eq a, hSt_eq c_a]
    have hne_sig : (⟨(idxGB a).1, Sum.inr (j'GB a)⟩ :
        Σ l : Qv.Q.S.κ, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) ≠
        ⟨(idxGB c_a).1, Sum.inr (j'GB c_a)⟩ := by
      suffices ∀ x₁ x₂ : Σ l : Qv.Q.S.κ, Fin (S1.C l).g,
          (⟨x₁.1, Sum.inr (x₁.2.cast (S1.stage1_basis_props x₁.1).1.symm)⟩ :
            Σ l : Qv.Q.S.κ, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) =
          ⟨x₂.1, Sum.inr (x₂.2.cast (S1.stage1_basis_props x₂.1).1.symm)⟩ → x₁ = x₂ from
        fun heq => hne (hidxGB_inj (this _ _ heq))
      rintro ⟨l₁, j₁⟩ ⟨l₂, j₂⟩ heq
      injection heq with hl hj; subst hl
      exact congrArg (Sigma.mk l₁) (Fin.ext (congrArg Fin.val (Sum.inr.inj (eq_of_heq hj))))
    exact S2_r1.branchBodiesDisjoint_global hne_sig
  let K_GB_far : Set M := ⋃ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
    if ((S2_r1.GB l j').bodyCarrier ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
    then ∅ else (S2_r1.GB l j').bodyCarrier
  let K_pre_nobB : Set M := v0Stage4Obs_noCapBdy Qv ∪
    (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
    (⋃ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus), (S2_r1.GA l j').bodyCarrier) ∪
    K_GB_far
  have hKpre_cl : IsClosed K_pre_nobB := by
    have hS1_cl : IsClosed (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) :=
      hS1_lf.isClosed_iUnion fun l => (S1.T l).stage.toThickened.isCompact_thickening.isClosed
    have hGA_cl : IsClosed (⋃ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
        (S2_r1.GA l j').bodyCarrier) :=
      (hS2_lf.subset fun l =>
        Set.iUnion_subset fun j' => Set.subset_iUnion_of_subset j' subset_union_left).isClosed_iUnion fun l =>
        isClosed_iUnion_of_finite fun j' => (bdyV2_height1_bodyCarrier_isCompact (S2_r1.GA l j')).isClosed
    have hGBf_cl : IsClosed K_GB_far :=
      (hS2_lf.subset fun l =>
        Set.iUnion_subset fun j' => by
          split_ifs; · exact Set.empty_subset _
          exact Set.subset_iUnion_of_subset j' subset_union_right).isClosed_iUnion fun l =>
        isClosed_iUnion_of_finite fun j' => by
          split_ifs; · exact isClosed_empty
          exact (bdyV2_height1_bodyCarrier_isCompact (S2_r1.GB l j')).isClosed
    exact (((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hS1_cl).union hGA_cl).union hGBf_cl
  have hKbad_sub : K_pre_nobB ∪ (⋃ b : Fin N_GB, (stGB b).toThickened.thickening) ⊆
      v0Stage4Obs_noCapBdy Qv ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
          (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier := by
    rintro y ((((hobs | hs1) | hga) | hgbf) | hnear)
    · exact Or.inl (Or.inl hobs)
    · exact Or.inl (Or.inr hs1)
    · rcases Set.mem_iUnion.mp hga with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j'', Or.inl hj''⟩⟩)
    · rcases Set.mem_iUnion.mp hgbf with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      split_ifs at hj''; · exact hj''.elim
      exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j'', Or.inr hj''⟩⟩)
    · rcases Set.mem_iUnion.mp hnear with ⟨b, hb⟩; rw [hSt_eq b] at hb
      exact Or.inr (Set.mem_iUnion.mpr ⟨(idxGB b).1, Set.mem_iUnion.mpr ⟨j'GB b, Or.inr hb⟩⟩)
  have hΦ_disj_bB : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (v6StepDKbB Qv) :=
    hΦ_disj_v0.mono_right fun y hy => by
      rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩))
  -- 3. Execute `swV3BSub32_onePass_GB_family_engine_v3b` (`SwV3BSub32_01A`)!
  obtain ⟨f_core, hf_cont, hf_bdry, hf_disj, hf_shell, hf_vert⟩ :=
    swV3BSub32_onePass_GB_family_engine_v3b P.continuous_r
      (η_r2W := extra05_r2WhitRadius η_fill) (c := (9 / 20 : ℝ)) (L := (1 / 12 : ℝ))
      (by norm_num) (by norm_num) s32c_shell_param_ok (s32c_r2Whit_lipschitz η_fill)
      (p₀ := p₀) hKpre_cl (bdyV2_v6StepDKbB_isClosed Qv)
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
      ((hΦ_disj_s1.mono_right fun y hy => by
        rcases hy with (((hobs | hs1) | hga) | hgbf)
        · exact Or.inl (Or.inl hobs)
        · exact Or.inl (Or.inr hs1)
        · rcases Set.mem_iUnion.mp hga with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inl (Set.mem_iUnion.mpr ⟨j'', hj''⟩)⟩)
        · rcases Set.mem_iUnion.mp hgbf with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          split_ifs at hj''; · exact hj''.elim
          exact Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr (Set.mem_iUnion.mpr ⟨j'', hj''⟩)⟩)).union_right hΦ_disj_bB)
      hΦ_shell
      (φ_F := φ_F) hδs0 hδs_lt (B_surf := B_surf) k_self hB_cd hKMB_cov
      (fun s t hs ht => by rw [hΦ_sheetF s t hs ht]; dsimp only [B_surf]; rw [hkself_eq])
      (fun k v hv s t hs ht hEq => by
        have hEq' : (W.M_B (idxMB k)).disc.core ⟨v, hv⟩ =
            Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) := by
          rw [← discCoreMap4D_eq_core]; exact hEq
        obtain ⟨hk, hv_eq⟩ := hF_strip_clean (idxMB k) ⟨v, hv⟩ s t hs ht hEq'
        exact ⟨hidxMB_inj (hk.trans hkself_eq.symm), hv_eq⟩)
      (fun k v hv s hs hEq => hG_arc_off_B (idxMB k) ⟨v, hv⟩ s hs (by
        rw [← discCoreMap4D_eq_core]; exact hEq))
      stGB hSt_pw
      (fun a y hy => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
        ⟨(idxGB a).1, (S2_r1.seamB (idxGB a).1 (j'GB a) ▸ hy).2⟩))))
      (fun a => by
        rw [hSt_eq a, Set.disjoint_left]
        rintro y ⟨hyG, hynB⟩ (((hobs | hs1) | hga) | hgbf)
        · exact Set.disjoint_left.mp
            (sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W (idxGB a).1 (j'GB a) true).1 hyG hobs
        · rcases Set.mem_iUnion.mp hs1 with ⟨m, hm⟩
          by_cases hml : m = (idxGB a).1
          · subst hml; exact hynB (S2_r1.seamB _ (j'GB a) ▸ ⟨hyG, hm⟩)
          · exact Set.disjoint_left.mp
              (S2_r1.branchBodyDisjointForeignStage1 (idxGB a).1 m (Ne.symm hml) (Sum.inr (j'GB a))) hyG hm
        · rcases Set.mem_iUnion.mp hga with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          have hne_s : (⟨(idxGB a).1, Sum.inr (j'GB a)⟩ :
              Σ l, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) ≠
              ⟨m, Sum.inl j''⟩ := by
            intro h; injection h with h1 h2; subst h1; exact Sum.inr_ne_inl (eq_of_heq h2)
          exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne_s) hyG hj''
        · rcases Set.mem_iUnion.mp hgbf with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          split_ifs at hj'' with hN; · exact hj''.elim
          have hne_s : (⟨(idxGB a).1, Sum.inr (j'GB a)⟩ :
              Σ l, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) ≠
              ⟨m, Sum.inr j''⟩ := by
            intro h; injection h with h1 h2; subst h1
            have hj_eq : j'GB a = j'' := Sum.inr.inj (eq_of_heq h2)
            rw [← hj_eq] at hN; exact hN (hGB_near a)
          exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne_s) hyG hj'')
      (fun a => (hGB_v3b (idxGB a).1 (j'GB a)).hTor_clear)
      (fun _ => 1 / 4) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun a u v h1 h2 => (hGB_v3b (idxGB a).1 (j'GB a)).hOuter_clear u v (by linarith) h2)
      (fun a => (hGB_v3b (idxGB a).1 (j'GB a)).hFiber_iff)
      (fun a => by
        rw [hSt_eq a]
        exact (sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W
          (idxGB a).1 (j'GB a) true).2.mono_left Set.sdiff_subset)
      (fun a y hy => by
        rw [hSt_eq a] at hy
        rcases hGB_near a with ⟨y₁, hy₁B, hy₁Sh⟩
        have h920 := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
          Qv hLift S1 S2_r1 W S'.toV0SecondSphereFamilyGen (idxGB a).1 (j'GB a) true
          (by simpa using hy₁B) hy₁Sh
        exact (h920.1 y (by simpa using hy)).trans (by linarith))
      (fun a => by
        rw [hSt_eq a]
        exact hΦ_disj_s1.mono_right fun y hy =>
          Or.inr (Set.mem_iUnion.mpr ⟨(idxGB a).1, Or.inr (Set.mem_iUnion.mpr ⟨j'GB a, hy⟩)⟩))
      hf₂_cont hf₂_bdry
      (hf₂_disj.mono_right fun y hy => by
        rcases hy with ((((hobs | hs1) | hga) | hgbf) | hbB)
        · exact Or.inl (Or.inl (Or.inl (Or.inl hobs)))
        · exact Or.inl (Or.inl (Or.inr hs1))
        · exact Or.inl (Or.inr hga)
        · exact Or.inr hgbf
        · exact Or.inl (Or.inl (Or.inl (Or.inr hbB))))
      hf₂_shell
      (bdyV2_v6StepDKMB_isClosed Qv W.M_B W.validMB.hSmall)
      (fun a u₀ hu₀ hret hnobB => by
        obtain ⟨rm, hrm0, hC⟩ := (swV3BSub32_nearGB_corridor_v3b Qv hLift hCorner_pw ownProbe S1 hS1_own
          hTorNS hKind hExt S2_r1 W S' hCapClear p₀ (idxGB a).1 (idxGB a).2 (hGB_near a)
          (hGB_v3b (idxGB a).1 (j'GB a))).1 u₀ hu₀ hret hnobB
        exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
          obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hC r₀ hr0 hrle
          exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hKbad_sub, hsh, hMB, hbB, harc⟩⟩)
      (fun a j₂ θ₀ φ₀ hQ => by
        obtain ⟨rm, hrm0, hC⟩ := (swV3BSub32_nearGB_corridor_v3b Qv hLift hCorner_pw ownProbe S1 hS1_own
          hTorNS hKind hExt S2_r1 W S' hCapClear p₀ (idxGB a).1 (idxGB a).2 (hGB_near a)
          (hGB_v3b (idxGB a).1 (j'GB a))).2 j₂ θ₀ φ₀ hQ
        exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
          obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hC r₀ hr0 hrle
          exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hKbad_sub, hsh, hMB, hbB, harc⟩⟩)
  -- 4. Package final `s32cStage1Obstacle` clearance & literal vertical corridor:
  refine ⟨f_core, hf_cont, hf_bdry, hf_shell, hf_disj.mono_right ?_, hf_vert⟩
  rintro y ((hobs | hs1) | hs2)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hobs)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hs1)))
  · rcases Set.mem_iUnion.mp hs2 with ⟨l, hga | hgb⟩
    · rcases Set.mem_iUnion.mp hga with ⟨j', hj'⟩
      exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', hj'⟩⟩)))
    · rcases Set.mem_iUnion.mp hgb with ⟨j', hj'⟩
      by_cases hN : ((S2_r1.GB l j').bodyCarrier ∩
          {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
      · right
        let j0 : Fin (S1.C l).g := j'.cast (S1.stage1_basis_props l).1
        have hj'_eq : j' = j0.cast (S1.stage1_basis_props l).1.symm := by ext; rfl
        have hm_mem : (⟨l, j0⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ∈ hGB_fin.toFinset := by
          rw [Set.Finite.mem_toFinset]
          show ((S2_r1.GB l (j0.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ∩
            {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty
          rw [← hj'_eq]; exact hN
        let a : Fin N_GB := eGB ⟨⟨l, j0⟩, hm_mem⟩
        refine Set.mem_iUnion.mpr ⟨a, ?_⟩
        rw [hSt_eq a]
        have ha_eq : idxGB a = ⟨l, j0⟩ := congrArg Subtype.val (eGB.symm_apply_apply _)
        have hB_eq : (S2_r1.GB (idxGB a).1 (j'GB a)).bodyCarrier = (S2_r1.GB l j').bodyCarrier := by
          have hF : ∀ x : Σ m : Qv.Q.S.κ, Fin (S1.C m).g, x = ⟨l, j0⟩ →
              (S2_r1.GB x.1 (x.2.cast (S1.stage1_basis_props x.1).1.symm)).bodyCarrier = (S2_r1.GB l j').bodyCarrier := by
            intro x hx; subst hx; rw [← hj'_eq]
          exact hF (idxGB a) ha_eq
        rw [hB_eq]; exact hj'
      · left; right
        refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', ?_⟩⟩
        rw [ite_eq_right hN]; exact hj'

end V3BPass2Close

/-! ## Section 3: Unconditional `V3B` → `BdyV2Round2TubedWhitneyFamily` → `Poincare4DModern.Core.hP1A_v3` -/

section V3BEndgameMaster

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **UNCONDITIONAL `V3B` Pass-2 Closure (`swV3BSub32_pass2_of_stagePaths`)**:
Discharges `CdxAstraV3BPass2 W` unconditionally from bare `V0Round1WitnessV2` + the 4-field
`CdxAstraV3BStagePaths` invariant on every Stage-2 `GA` and `GB` branch! -/
theorem swV3BSub32_pass2_of_stagePaths
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (hGA_v3b : ∀ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
      CdxAstraV3BStagePaths (S2_r1.GA l j').stage (v6StepDKbB Qv))
    (hGB_v3b : ∀ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
      CdxAstraV3BStagePaths (S2_r1.GB l j').stage (v6StepDKbB Qv)) :
    CdxAstraV3BPass2 W := by
  obtain ⟨S', hCapClear⟩ := swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull
    η_fill Qv hLift hFull S1 hTorNS S2_r1 W
  have hCorner_pw := hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
  intro C0 B i p₀ R _ f₁ hf₁_c hf₁_b hf₁_d hf₁_s
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  have hΦ_sh : ∀ y ∈ B.Φ_col i '' Metric.thickening (B.ρ_c i) parabLensBdry4D,
      dist (r p₀) (r y) < (9 / 20 : ℝ) * R :=
    fun y hy => (B.hCol_shell i y hy).trans (by change _ * R < _ * R; linarith)
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩ :=
    swV3BSub32_pass2A_GA_family_v3b Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
      S2_r1 W hGA_v3b S' hCapClear p₀ (B.hρc0 i) (B.hρc1 i) (B.hΦ_sm i) (B.hΦ_inj i) (B.hΦ_bij i)
      (B.hCol_disj_v0Obs i) (B.hCol_disj_stage1Obs i) hΦ_sh
      hf₁_c hf₁_b hf₁_d (fun q hq => (hf₁_s q hq).trans (by change _ * R < _ * R; linarith))
  exact swV3BSub32_pass2B_GB_onePass_v3b Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W hGB_v3b S' hCapClear p₀ (B.capBIdx i) (B.hρc0 i) (B.hρc1 i) (B.hΦ_sm i) (B.hΦ_inj i) (B.hΦ_bij i)
    (B.hCol_disj_v0Obs i) (B.hCol_disj_stage1Obs i) hΦ_sh
    (φ_F := B.φ_F i) (B.hδs0 i) (B.hδs_lt i) (B.hΦ_sheetF i) (B.hF_strip_clean i) (B.hG_arc_off_B i)
    hf₂_c hf₂_b hf₂_d hf₂_s

/-- **UNCONDITIONAL `V3B` `Sub3.2` Closure (`swV3BSub32_finWhitney_of_v3b`)**:
Delivers untouched `BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1` directly from bare
`V0Round1WitnessV2` + `CdxAstraV3BStagePaths` (ZERO `V0_03B`!). -/
theorem swV3BSub32_finWhitney_of_v3b
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (hGA_v3b : ∀ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
      CdxAstraV3BStagePaths (S2_r1.GA l j').stage (v6StepDKbB Qv))
    (hGB_v3b : ∀ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
      CdxAstraV3BStagePaths (S2_r1.GB l j').stage (v6StepDKbB Qv)) :
    Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1) :=
  cdxAstraV3B_finWhitney_of_pass2 hFull ownProbe hS1_own hTorNS hKind hExt W
    (swV3BSub32_pass2_of_stagePaths hFull ownProbe hS1_own hTorNS hKind hExt W hGA_v3b hGB_v3b)

/-- **Path Alpha Unified `V3B` Producer Contract (`SwV3BSub32Supply`)**:
Takes the unconditionally sealed Slot 1 (`SwRootWire_02`) monotone angular-reserve Stage-1 handoff
and supplies `S2_r1`, bare `V0Round1WitnessV2`, and the 4-field `CdxAstraV3BStagePaths` invariant on
every Stage-2 `GA` and `GB` branch (`3/4 ≤ ‖u‖ < 1` outer collar, torus clear, fiber-constant,
path-connected clear base). -/
def SwV3BSub32Supply : Prop := CdxAstraV3BSupplyFor
  (fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2_r1 =>
    ∃ _W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1,
      (∀ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
        CdxAstraV3BStagePaths (S2_r1.GA l j').stage (v6StepDKbB Qv)) ∧
      (∀ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
        CdxAstraV3BStagePaths (S2_r1.GB l j').stage (v6StepDKbB Qv)))

/-- **PATH ALPHA MASTER UNCONDITIONAL ADAPTER (`swV3BSub32_hP1A_v3_of_v3b_supply`)**:
Converts ANY `SwV3BSub32Supply` (bare `V0Round1WitnessV2` + 4-field `V3B` full-width `b_B`
invariant) directly into **untouched frozen `Poincare4DModern.Core.hP1A_v3`**! -/
theorem swV3BSub32_hP1A_v3_of_v3b_supply
    (hSupply : SwV3BSub32Supply) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine cdxAstraV3B_hP1A_v3_of_pass2_supply ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hHalfway hSep
  obtain ⟨S2_r1, W, hGA_v3b, hGB_v3b⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalfway hSep
  obtain ⟨ownProbe, hS1_own⟩ := hClear.1.2.2.2
  exact ⟨S2_r1, W, swV3BSub32_pass2_of_stagePaths hFull ownProbe hS1_own
    hClear.1.1.2.1 hClear.1.1.2.2.1 hClear.1.2.1 W hGA_v3b hGB_v3b⟩

end V3BEndgameMaster

section V3BStagePathHelpers

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Convenience constructor from `1/2 ≤ ‖u‖` outer collar + `IsPathConnected` (matching
`SwRootWireV3BBranchOk`, `Sub24_07B`, `Sub24Seal_03`). -/
theorem swV3BSub32_stagePaths_of_outerHalf
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {K_bB : Set M}
    (hTor : ∀ j₂ : Fin st.toThickened.genus,
      Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_bB)
    (hOuterHalf : ∀ (u : Euc 2), (1 / 2 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB)
    (hFiber : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔ st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB)
    (hPathConn : IsPathConnected {u : Euc 2 | u ∈ cdxAstraV3BOpenBase st.toThickened.genus ∧
      st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ K_bB}) :
    CdxAstraV3BStagePaths st K_bB where
  hTor_clear := hTor
  hOuter_clear := fun u v h34 h1 => hOuterHalf u (by linarith) h1 (fun j₂ => by
    by_contra hlt; push Not at hlt
    linarith [punctureBall_norm_lt_quarter st.genus_pos j₂ hlt.le]) v
  hFiber_iff := hFiber
  hPath_clear := fun u₀ u₁ hu₀ hu₁ h0 h1 => by
    obtain ⟨γ, hγ⟩ := hPathConn.joinedIn u₀ ⟨hu₀, h0⟩ u₁ ⟨hu₁, h1⟩
    exact ⟨γ.toContinuousMap, γ.source, γ.target, hγ⟩

set_option maxHeartbeats 400000 in
/-- Strict generalization check: any frozen `openBody ∩ K_bB = ∅` branch satisfies
`CdxAstraV3BStagePaths st K_bB`. -/
theorem swV3BSub32_stagePaths_of_openClear
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {K_bB : Set M}
    (hOpen : Disjoint (st.toThickened.thickening \ Set.range b.map) K_bB) :
    CdxAstraV3BStagePaths st K_bB := by
  have hBaseClear : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB := fun u hu hret v => by
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v)
    have hp_pb : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := hret
    have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
    change st.baseMap (handleToEuc4 p) ∉ K_bB
    exact Set.disjoint_left.mp hOpen ⟨hth, bdyV2_stage_basePt_not_bdry' st hp_pb hu⟩
  refine
    { hTor_clear := fun j₂ => Set.disjoint_left.mpr <| by
        rintro _ ⟨z, hz, rfl⟩ hkb
        exact Set.disjoint_left.mp hOpen
          ⟨by rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, z, hz, rfl⟩),
           bdyV2_stage_torusPt_not_bdry' st j₂ hz⟩ hkb
      hOuter_clear := fun u v h34 h1 => hBaseClear u h1 (fun j₂ => by
        by_contra hlt; push Not at hlt
        linarith [punctureBall_norm_lt_quarter st.genus_pos j₂ hlt.le]) v
      hFiber_iff := fun u hu hret v =>
        ⟨fun h => (hBaseClear u hu hret v h).elim,
         fun h => (hBaseClear u hu hret ⟨0, mem_closedBall_self zero_le_one⟩ h).elim⟩
      hPath_clear := fun u₀ u₁ hu₀ hu₁ _ _ => by
        have hp := punctureRadius_pos st.genus_pos
        obtain ⟨α, h0, h1, hα⟩ := s32c_puncturedDisk_path_avoiding_balls
          (fun _ => hp)
          (fun j => (punctureCenter_norm_add_radius_lt_quarter st.genus_pos j).trans (by norm_num))
          (fun _ _ hij => by linarith [punctureCenter_sep st.genus_pos hij, hp])
          hu₀.1 hu₁.1 hu₀.2 hu₁.2
        exact ⟨α, h0, h1, fun s => ⟨hα s, hBaseClear (α s) (hα s).1
          (fun j₂ => ((hα s).2 j₂).le) ⟨0, mem_closedBall_self zero_le_one⟩⟩⟩ }

end V3BStagePathHelpers

#print axioms swV3BSub32_nearGA_caps_v3b
#print axioms swV3BSub32_nearGB_corridor_v3b
#print axioms swV3BSub32_pass2A_GA_family_v3b
#print axioms swV3BSub32_pass2B_GB_onePass_v3b
#print axioms swV3BSub32_pass2_of_stagePaths
#print axioms swV3BSub32_finWhitney_of_v3b
#print axioms swV3BSub32_hP1A_v3_of_v3b_supply
#print axioms swV3BSub32_stagePaths_of_outerHalf
#print axioms swV3BSub32_stagePaths_of_openClear

end Poincare4DModern.Core
