import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G2_MixedBranchPass2_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G3_StrictCapsOffWall4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G4_ConstantCapCorridor4D

set_option maxSynthPendingDepth 3


set_option maxHeartbeats 2000000

noncomputable section

noncomputable section
namespace Poincare4DModern.Core.CdxAstraV3B
open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop Sub32Asm
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}

private def sphereRadius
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

lemma sphereRadius_M_B
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) :
    (sphereRadius W).M_B = W.M_B := by
  unfold sphereRadius
  exact V0Round1WitnessV2Gen.widen_M_B _ W

private theorem nearGA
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
    (F : CdxAstraV3BStagePaths (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv)) :
    BranchCorridors (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).stage
      (s32cStage1Obstacle Qv hLift S1 S2_r1) (v6StepDKbB Qv) (v6StepDKMB Qv W.M_B)
      {y | dist (r p₀) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)} := by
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
    Qv hLift S1 S2_r1 W S'.toV0SecondSphereFamilyGen l j' false (by simpa using hy₁B) hy₁Sh
  have hRaw := ga_strict_caps Qv hLift hCorner_pw ownProbe S1 hS1_own
    hKind hExt S2_r1 (sphereRadius W) S'.toV0SecondSphereFamilyGen hSph_capBdy hS2_lf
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
    (fun y hy => (h920.1 y (by simpa using hy)).trans (by dsimp only [R]; linarith)) F
  let K_bad : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪
      (⋃ m : Qv.Q.S.κ, ⋃ j₂ : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j₂).bodyCarrier ∪ (S2_r1.GB m j₂).bodyCarrier)
  have hKsub : s32cStage1Obstacle Qv hLift S1 S2_r1 ⊆ K_bad := by
    rintro y ((hobs | hS1) | hS2)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hobs)))
    · rcases Set.mem_iUnion.mp hS1 with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml; exact Or.inl (Or.inr hm)
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hml, hm⟩⟩))))
    · rcases Set.mem_iUnion.mp hS2 with ⟨m, ha | hb⟩
      · obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp ha
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨m, j₂, Or.inl hj₂⟩)
      · obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp hb
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨m, j₂, Or.inr hj₂⟩)
  have hWallSub : v6StepDKbB Qv ⊆ K_bad := fun _ hy => Or.inl (Or.inl (Or.inr hy))
  let st := (S2_r1.GA l j').stage
  have hMb : Disjoint st.toThickened.thickening (v6StepDKMB Qv W.M_B) :=
    (bdyV2_height1_bodyCarrier_eq (S2_r1.GA l j')) ▸
      (sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W l j' false).2
  have hClosed := bdyV2_v6StepDKMB_isClosed Qv W.M_B W.validMB.hSmall
  constructor
  · intro u hu hret hw
    apply constant_cap_corridor _ (base_rim_avoids_closed st hClosed hMb u hu hret)
    obtain ⟨σ, hσ, hcap⟩ := hRaw.1 u hw hu hret
    refine ⟨σ, hσ, fun ε hε hle => ?_⟩
    obtain ⟨D, hD, ha, hs⟩ := hcap ε hε hle
    exact ⟨D, hD, ha.mono_right hKsub, hs, ha.mono_right hWallSub⟩
  · intro j₂ θ φ hθφ
    apply constant_cap_corridor _ (torus_rim_avoids_closed st hClosed hMb j₂ θ φ hθφ)
    obtain ⟨σ, hσ, hcap⟩ := hRaw.2.2 j₂ θ φ hθφ
    refine ⟨σ, hσ, fun ε hε hle => ?_⟩
    obtain ⟨D, hD, ha, hs⟩ := hcap ε hε hle
    exact ⟨D, hD, ha.mono_right hKsub, hs, ha.mono_right hWallSub⟩

private theorem nearGB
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
    (F : CdxAstraV3BStagePaths (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv)) :
    BranchCorridors (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).stage
      (s32cStage1Obstacle Qv hLift S1 S2_r1) (v6StepDKbB Qv) (v6StepDKMB Qv W.M_B)
      {y | dist (r p₀) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)} := by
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
    hKind hExt S2_r1 (sphereRadius W) S'.toV0SecondSphereFamilyGen hSph_capBdy hS2_lf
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
    (fun y hy => (h920.1 y (by simpa using hy)).trans (by dsimp only [R]; linarith)) F
  rw [sphereRadius_M_B] at hRaw
  let K_bad : Set M := K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
      (⋃ m : Qv.Q.S.κ, ⋃ j₂ : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j₂).bodyCarrier ∪ (S2_r1.GB m j₂).bodyCarrier)
  have hKsub : s32cStage1Obstacle Qv hLift S1 S2_r1 ⊆ K_bad := by
    rintro y ((hobs | hS1) | hS2)
    · exact Or.inl (Or.inl (Or.inl hobs))
    · rcases Set.mem_iUnion.mp hS1 with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml; exact Or.inl (Or.inr hm)
      · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hml, hm⟩⟩)))
    · rcases Set.mem_iUnion.mp hS2 with ⟨m, ha | hb⟩
      · obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp ha
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨m, j₂, Or.inl hj₂⟩)
      · obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp hb
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨m, j₂, Or.inr hj₂⟩)
  constructor
  · intro u hu hret hw
    obtain ⟨σ, hσ, hcap⟩ := hRaw.1 u hw hu hret
    refine ⟨σ, hσ, fun ε hε hle => ?_⟩
    obtain ⟨H, D, θ, δ, hδ, h0, h1, ha, hs, hc, hwD, harc⟩ := hcap ε hε hle
    exact ⟨H, D, θ, δ, hδ, h0, h1, ha.mono_right hKsub, hs, hc, hwD, harc⟩
  · intro j₂ θ φ hθφ
    obtain ⟨σ, hσ, hcap⟩ := hRaw.2.2 j₂ θ φ hθφ
    refine ⟨σ, hσ, fun ε hε hle => ?_⟩
    obtain ⟨H, D, θ₀, δ, hδ, h0, h1, ha, hs, hc, hwD, harc⟩ := hcap ε hε hle
    exact ⟨H, D, θ₀, δ, hδ, h0, h1, ha.mono_right hKsub, hs, hc, hwD, harc⟩

/-- A round-one V2 family with clear base slides, uniform normal-fibre membership,
clear outer collars, and clear torus charts supplies the mixed round-two pass. -/
theorem pass2_of_stagePaths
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
    (F : ∀ x : Label S1, CdxAstraV3BStagePaths (grope S2_r1 x).stage (v6StepDKbB Qv)) :
    CdxAstraV3BPass2 W := by
  apply pass2_of_branch_geometry S2_r1 W S'.toV0SecondSphereFamilyGen
    (fun x => ⟨(F x).hTor_clear, (F x).hFiber_iff⟩)
  rintro p ⟨l, j | j⟩ hNear
  · exact nearGA Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W S'
      hSph_capBdy p l (j.cast (S1.stage1_basis_props l).1) hNear (F ⟨l, .inl j⟩)
  · exact nearGB Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W S'
      hSph_capBdy p l (j.cast (S1.stage1_basis_props l).1) hNear (F ⟨l, .inr j⟩)

#print axioms pass2_of_stagePaths
end Poincare4DModern.Core.CdxAstraV3B
