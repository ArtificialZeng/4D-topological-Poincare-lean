import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G1_MixedNearBranches4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01F_BaseWallOnePass4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01_V3BSub32ToHP1A_4D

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
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))

/-- The geometric cap at an individual base or torus meridian. -/
structure BranchCorridors {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (K_bad K_bB K_MB U : Set M) : Prop where
  base : ∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ K_bB →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            K_bad ∧
          (Set.range H_all ∪ Set.range D_outer ⊆ U) ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB)
  torus : ∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1),
      (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ_c δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            K_bad ∧
          (Set.range H_all ∪ Set.range D_outer ⊆ U) ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ_c| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB)


/-- The projected wall conditions for a single branch, at the radius of the model
normal disk. -/
structure BranchWall {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (wall : Set M) : Prop where
  torus : ∀ j, Disjoint (st.torusMap j '' modelPuncturedTorus4D) wall
  fiber : ∀ u : Euc 2, ‖u‖ < 1 →
    (∀ j, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j‖) →
    ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ wall ↔
      st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ wall

theorem pass2_of_branch_geometry (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2)
    (S' : V0SecondSphereFamily η_fill Qv hLift S1 S2)
    (hWall : ∀ x : Label S1, BranchWall (grope S2 x).stage (v6StepDKbB Qv))
    (hCor : ∀ p₀ : M, ∀ x : Label S1, Near S2 p₀ x →
      BranchCorridors (grope S2 x).stage (s32cStage1Obstacle Qv hLift S1 S2) (v6StepDKbB Qv)
        (v6StepDKMB Qv W.M_B) {y | dist (r p₀) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}) :
    CdxAstraV3BPass2 W := by
  classical
  intro C0 B i p₀ R Kfar f hf_c hf_b hf_a hf_s
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hr_proper : IsProperMap r :=
    isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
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
  let S_MB_set : Set Qv.Q.S.κ := insert (B.capBIdx i)
    {k : Qv.Q.S.κ | (Set.range (W.M_B k).disc.core ∩
      {y : M | dist (r p₀) (r y) ≤ (9 / 20 : ℝ) * R}).Nonempty}
  have hSMB_fin : S_MB_set.Finite :=
    ((hMB_lf.subset fun k => (W.M_B k).disc.range_core_subset).finite_nonempty_inter_compact
      (v6attack_isCompact_closedShell hr_proper (extra05_r2WhitRadius η_fill) (9 / 20 : ℝ) p₀)).insert (B.capBIdx i)
  let eMB := hSMB_fin.toFinset.equivFin
  let N_B : ℕ := hSMB_fin.toFinset.card
  let idxMB : Fin N_B → Qv.Q.S.κ := fun k => (eMB.symm k).1
  have hidxMB_inj : Function.Injective idxMB := fun a b h => eMB.symm.injective (Subtype.ext h)
  let k_self : Fin N_B := eMB ⟨(B.capBIdx i), hSMB_fin.mem_toFinset.mpr (Set.mem_insert _ _)⟩
  have hkself_eq : idxMB k_self = (B.capBIdx i) := congrArg Subtype.val (eMB.symm_apply_apply _)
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
  obtain ⟨F⟩ := nearFamily_exists S2 W p₀
  let st := fun a : Fin F.n => (grope S2 (F.idx a)).stage
  have htotal : keep S2 p₀ ∪ (⋃ a, (st a).toThickened.thickening) =
      s32cStage1Obstacle Qv hLift S1 S2 := F.cover
  have hKeepSub : keep S2 p₀ ⊆ s32cStage1Obstacle Qv hLift S1 S2 :=
    htotal ▸ Set.subset_union_left
  have hStSub : ∀ a, (st a).toThickened.thickening ⊆ s32cStage1Obstacle Qv hLift S1 S2 :=
    fun a y hy => htotal ▸ Or.inr (Set.mem_iUnion.mpr ⟨a, hy⟩)
  have hMb : ∀ x : Label S1, Disjoint (grope S2 x).stage.toThickened.thickening (v6StepDKMB Qv W.M_B) := by
    rintro ⟨l, j | j⟩
    · exact (bdyV2_height1_bodyCarrier_eq (S2.GA l j)) ▸
        (sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2 W l j false).2
    · exact (bdyV2_height1_bodyCarrier_eq (S2.GB l j)) ▸
        (sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2 W l j true).2
  have hShell : ∀ x : Label S1, Near S2 p₀ x → ∀ y ∈ (grope S2 x).stage.toThickened.thickening,
      dist (r p₀) (r y) < (9 / 20 : ℝ) * R := by
    rintro ⟨l, j | j⟩ ⟨y₁, h₁, hs₁⟩ y hy
    · have hh := (s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell Qv hLift S1 S2 W S'
          l j false (p₀ := p₀) (y₁ := y₁) h₁ hs₁).1 y
          ((bdyV2_height1_bodyCarrier_eq (S2.GA l j)).symm ▸ hy)
      exact hh.trans (by change (24 / 100 : ℝ) * R < _; linarith)
    · have hh := (s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell Qv hLift S1 S2 W S'
          l j true (p₀ := p₀) (y₁ := y₁) h₁ hs₁).1 y
          ((bdyV2_height1_bodyCarrier_eq (S2.GB l j)).symm ▸ hy)
      exact hh.trans (by change (24 / 100 : ℝ) * R < _; linarith)
  have hΦb : Disjoint (B.Φ_col i '' Metric.thickening (B.ρ_c i) parabLensBdry4D) (v6StepDKbB Qv) :=
    (B.hCol_disj_v0Obs i).mono_right fun y hy => by
      rcases Set.mem_iUnion.mp hy with ⟨k, hk⟩
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inr hk⟩))
  obtain ⟨g, hc, hb, ha, hs, hv⟩ :=
    cdxAstraV3B_onePass_baseWalls P.continuous_r
      (η_r2W := extra05_r2WhitRadius η_fill) (c := (9 / 20 : ℝ)) (L := (1 / 12 : ℝ))
      (by norm_num) (by norm_num) s32c_shell_param_ok (s32c_r2Whit_lipschitz η_fill)
      (p₀ := p₀) F.keep_closed (bdyV2_v6StepDKbB_isClosed Qv)
      (B.hρc0 i) (B.hρc1 i) (B.hΦ_sm i) (B.hΦ_inj i) (B.hΦ_bij i)
      (((B.hCol_disj_stage1Obs i).mono_right hKeepSub).union_right hΦb)
      (fun y hy => (B.hCol_shell i y hy).trans (by change _ * R < _ * R; linarith))
      (φ_F := B.φ_F i) (B.hδs0 i) (B.hδs_lt i) (B_surf := B_surf) k_self hB_cd hKMB_cov
      (fun s t hs ht => by rw [B.hΦ_sheetF i s t hs ht]; dsimp only [B_surf]; rw [hkself_eq])
      (fun k v hv s t hs ht hEq => by
        have hEq' : (W.M_B (idxMB k)).disc.core ⟨v, hv⟩ =
            B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) := by
          rw [← discCoreMap4D_eq_core]; exact hEq
        obtain ⟨hk, hv'⟩ := B.hF_strip_clean i (idxMB k) ⟨v, hv⟩ s t hs ht hEq'
        exact ⟨hidxMB_inj (hk.trans hkself_eq.symm), hv'⟩)
      (fun k v hv s hs hEq => B.hG_arc_off_B i (idxMB k) ⟨v, hv⟩ s hs
        (by rw [← discCoreMap4D_eq_core]; exact hEq))
      st F.pairwise F.boundary_sub F.open_disj
      (fun a => (hWall (F.idx a)).torus) (fun a => (hWall (F.idx a)).fiber)
      (fun a => (hMb (F.idx a)).mono_left Set.sdiff_subset)
      (fun a => hShell _ (F.near a))
      (fun a => (B.hCol_disj_stage1Obs i).mono_right (hStSub a))
      hf_c hf_b (hf_a.mono_right (by
        rintro y (((hobs | hS1) | hfar) | hwall)
        · exact Or.inl (Or.inl (Or.inl hobs))
        · exact Or.inl (Or.inr hS1)
        · exact Or.inr hfar
        · exact Or.inl (Or.inl (Or.inr hwall))))
      (fun q hq => (hf_s q hq).trans (by change _ * R < _ * R; linarith))
      (bdyV2_v6StepDKMB_isClosed Qv W.M_B W.validMB.hSmall)
      (fun a u hu hret hw => by
        obtain ⟨σ, hσ, hCap⟩ := (hCor p₀ _ (F.near a)).base u hu hret hw
        refine ⟨σ, hσ, fun ε hε hle => ?_⟩
        obtain ⟨H, D, θ₀, δ, hδ, h0, h1, ha, hs, hc, hd, harc⟩ := hCap ε hε hle
        exact ⟨H, D, θ₀, δ, hδ, h0, h1, by rwa [htotal], fun _ hy => hs hy, hc, hd, harc⟩)
      (fun a j θ φ hθφ => by
        obtain ⟨σ, hσ, hCap⟩ := (hCor p₀ _ (F.near a)).torus j θ φ hθφ
        refine ⟨σ, hσ, fun ε hε hle => ?_⟩
        obtain ⟨H, D, θ₀, δ, hδ, h0, h1, ha, hs, hc, hd, harc⟩ := hCap ε hε hle
        exact ⟨H, D, θ₀, δ, hδ, h0, h1, by rwa [htotal], fun _ hy => hs hy, hc, hd, harc⟩)
  exact ⟨g, hc, hb, hs, htotal ▸ ha, hv⟩

#print axioms pass2_of_branch_geometry

end Poincare4DModern.Core.CdxAstraV3B
