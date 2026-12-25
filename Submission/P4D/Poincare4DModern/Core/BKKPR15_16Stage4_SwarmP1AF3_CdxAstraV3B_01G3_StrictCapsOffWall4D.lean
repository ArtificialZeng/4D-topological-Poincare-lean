import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B4_CapDataOffBaseDiscs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06A_Stage2StrOrthoAndRadialLift4D

set_option maxSynthPendingDepth 3


set_option maxHeartbeats 2000000

noncomputable section

noncomputable section
namespace Poincare4DModern.Core.CdxAstraV3B
open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace unitInterval Classical

open private bdyV2_str_orthoPath_disj_s2 from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06A_Stage2StrOrthoAndRadialLift4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}

theorem ga_strict_caps
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_ext →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hGA_avoid : Disjoint (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGA_shell : (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell)
    (F : CdxAstraV3BStagePaths (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv)) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GA l j').stage
    let K_bad : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    (∀ u₀ : Euc 2, st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ v6StepDKbB Qv → ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      let u_s := punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u_s, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) := by
  have hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening :=
    fun y hy => by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  refine cdxAstraV3B_GA_all_caps_nobB_of_clear_paths Qv hLift hCorner_pw S1 hKind hExt S2_r1
    hS2_lf l j hK_cl hU_open hTor_avoid (hTor_sub.trans hS1_shell) hGA_avoid hGA_shell F ?_
  refine bdyV2_stage1_str_ortho_cap_nobB_A Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt
    S2_r1 W S' hS'_cap l j
    (hK_cl.union (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).1) hU_open
    (hSph_avoid.union_right (Set.disjoint_iUnion_right.mpr fun m =>
      Set.disjoint_iUnion_right.mpr fun j'' => S'.hDisj_s2Body l m j''))
    hSph_shell
    (fun u hu hret v hm => hm.elim (hBase_avoid_noOwn u hu hret v) fun hs2 =>
      (Set.disjoint_left.mp (bdyV2_retainedBase_disj_stage2_bodies Qv hLift S1 S2_r1 l)
        ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
          ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩ hs2).elim)
    hS1_shell
    (fun s v hm => hm.elim
      (Set.disjoint_left.mp hTor_avoid
        ⟨_, ⟨(r2bOrthoPathA s, v), ⟨r2bOrthoPathA_props.2.2.1 s, trivial⟩, rfl⟩, rfl⟩)
      (bdyV2_str_orthoPath_disj_s2 Qv hLift S1 S2_r1 l j false s v))

#print axioms ga_strict_caps

theorem gb_strict_corridors
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_ext →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hGB_avoid : Disjoint (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGB_shell : (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell)
    (F : CdxAstraV3BStagePaths (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv)) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GB l j').stage
    let K_bad : Set M := K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    let HasCorData (bd : ℝ → BoundaryS1 → M) : Prop :=
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = bd r₀ z) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) (v6StepDKMB Qv W.M_B) ∧
          Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval,
            H_all (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv)
    (∀ u₀ : Euc 2, st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ v6StepDKbB Qv → ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4
        (punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1,
         (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      HasCorData fun r₀ z => st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) := by
  have hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening :=
    fun y hy => by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  refine cdxAstraV3B_GB_all_corridor_data_of_clear_paths Qv hLift hCorner_pw S1 hKind hExt S2_r1 W
    hS2_lf l j hK_cl hU_open hTor_avoid (hTor_sub.trans hS1_shell) hGB_avoid hGB_shell F ?_
  refine bdyV2_stage1_str_ortho_cap_nobB_B Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt
    S2_r1 W S' hS'_cap l j
    (hK_cl.union (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).1) hU_open
    (hSph_avoid.union_right (Set.disjoint_iUnion_right.mpr fun m =>
      Set.disjoint_iUnion_right.mpr fun j'' => S'.hDisj_s2Body l m j''))
    hSph_shell
    (fun u hu hret v hm => hm.elim (hBase_avoid_noOwn u hu hret v) fun hs2 =>
      (Set.disjoint_left.mp (bdyV2_retainedBase_disj_stage2_bodies Qv hLift S1 S2_r1 l)
        ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
          ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩ hs2).elim)
    hS1_shell
    (fun s v hm => hm.elim
      (Set.disjoint_left.mp hTor_avoid
        ⟨_, ⟨(r2bOrthoPathB s, v), ⟨r2bOrthoPathB_props.2.2.1 s, trivial⟩, rfl⟩, rfl⟩)
      (bdyV2_str_orthoPath_disj_s2 Qv hLift S1 S2_r1 l j true s v))

#print axioms gb_strict_corridors

end Poincare4DModern.Core.CdxAstraV3B
