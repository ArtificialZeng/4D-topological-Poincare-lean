import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00D2B1_PushedSphereClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_02_FullCleanExtra4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00D2B: Localized Raw Dual Sphere
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00D2B_LocalizedRawSphere4D`)

Free-radii core (`s31s_build_locRawSphere_gen`, zero `isDefEq` blowup!) plus thin wrapper
`s31s_build_locRawSphere` assembling `S31SLocRawSphere` from `S31S_00A1..00D2B1`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

section S31SLocalizedRawSphere

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Free-radii localized Round-1 dual sphere bundle feeding `S31S_01_PuncturedDualSphere4D`. -/
structure S31SLocRawSphere
    {η η_cap η_pre2 η_sep η_sixth : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M)
    (k : Qv.Q.S.κ) where
  Th : S31SSheetPairingThresh η_sixth Qv hLift S1 sep k
  S_fin : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')
  hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 (S_fin.framing (y, v)) ∘ sphereLocalFramedMap4D S_fin y)
      (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))
  hFinDP : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ S_fin.core p.1 = S_fin.core p.2}.Finite
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  hr₀_lt : r₀ < 1 / 4
  hr₀_le : r₀ ≤ Th.r_hit
  o_s : Bool → ClosedD2
  ho_pos : ∀ s, 0 < ‖(o_s s : Euc 2)‖
  ho_lt : ∀ s, ‖(o_s s : Euc 2)‖ < Th.ε_sheet
  hDP_in_sheets : ∀ p₁ p₂ : SphereS2, p₁ ≠ p₂ → S_fin.core p₁ = S_fin.core p₂ →
    (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₁ = swarmContractionCapParam s u) ∧
    (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₂ = swarmContractionCapParam s u)
  hSheet_core_eq : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
    S_fin.core (swarmContractionCapParam s u) =
      (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (u.1, (o_s s).1))
  hSheet_hits_only : ∀ (m : Qv.Q.S.κ) (q : SphereS2) (v : ClosedD2),
    S_fin.core q = (sep.M_B1 m).disc.core v →
      ∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ q = swarmContractionCapParam s u
  hFraming_sub : Set.range S_fin.framing ⊆
    (Qv.Q.cornerChart k).chart.imgBall ∪ Set.range (sep.M_B1 k).disc.framing
  hFraming_disj_body : Disjoint (Set.range S_fin.framing) Z_body
  hFraming_disj_foreignStage1 : ∀ l : Qv.Q.S.κ, l ≠ k →
    Disjoint (Set.range S_fin.framing) (S1.T l).stage.toThickened.thickening
  hFraming_disj_ownTori : ∀ j : Fin (S1.C k).g,
    Disjoint (Set.range S_fin.framing) ((S1.t k).torusMap j '' modelPuncturedTorus4D)
  hFraming_disj_localFill : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint (Set.range S_fin.framing)
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))
  hFraming_disj_collar : ∀ l : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hCore_clear_capBdy : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.core)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hCore_clear_neckSlab : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  x_hit : ClosedD2
  hx_inner : ‖(x_hit : Euc 2)‖ < 1 / 2
  hx_ret : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖(x_hit : Euc 2) - (S1.C k).u j‖
  Φ_str : SmoothEucDiffeo 4
  hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z
  r_str_box : ℝ
  hr_str_pos : 0 < r_str_box
  hΦ_fix_out : ∀ u v : Euc 2, u ∉ Metric.ball x_hit.1 r_str_box →
    Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)
  hBox_ret : ∀ u : Euc 2, u ∈ Metric.closedBall x_hit.1 r_str_box →
    ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u - (S1.C k).u j‖
  ε_punc : ℝ
  hε_pos : 0 < ε_punc
  hε_lt : ε_punc < 1 / 4
  U_ret : Set Euc4
  hUret_open : IsOpen U_ret
  hUret_sub : euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
    Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) ⊆ U_ret
  hFstr_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret
  hFstr_bij : ∀ z ∈ U_ret, Function.Bijective (fderiv ℝ (chartAt Euc4 (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) z) ∘
    ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv)) z)
  hFstr_inj : Set.InjOn ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret
  hFstr_ret_img : ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) ''
    (euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
      Metric.closedBall (0 : Euc 2) 1)) = S1.B.swarmRetainedBase S1.ρ k
  γ_punc : Euc 2 → Euc 3
  hγ_cd : ContDiffOn ℝ ∞ γ_punc (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc))
  hγ_sphere : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → ‖γ_punc v‖ = 1
  hγ_0 : γ_punc 0 = swarmContractionHitPole.1
  hγ_neck : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → |(γ_punc v) 2| < 1 / 2
  hγ_inj : Set.InjOn γ_punc (Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc))
  hγ_imm : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → Function.Injective (fderiv ℝ γ_punc v)
  hγ_core_eq : ∀ (v : Euc 2) (hv : ‖v‖ ≤ 1 + 2 * ε_punc),
    S_fin.core ⟨γ_punc v, mem_sphere_zero_iff_norm.mpr (hγ_sphere v (by linarith [hε_pos]))⟩ =
      ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v))
  hγ_in_imgOpenBall : ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_punc →
    ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v)) ∈
      (Qv.Q.cornerChart k).chart.imgOpenBall
  hRet_graph_iff : ∀ (q : SphereS2) (u v : Euc 2),
    ‖u‖ ≤ 1 → (∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖) →
    ‖v‖ ≤ 1 + 2 * ε_punc →
    S_fin.core q = ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (u, v)) →
      u = x_hit.1 ∧ q.1 = γ_punc v

set_option maxHeartbeats 1200000 in
/-- Free-radii core builder for `S31SLocRawSphere` (fast elaboration, zero `isDefEq` blowup). -/
theorem s31s_build_locRawSphere_gen
    {η η_cap η_pre2 η_sep η_sixth η_sph : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M) (hZbody_cl : IsClosed Z_body)
    (hBody_clear_exact : ∀ m : Qv.Q.S.κ, Disjoint Z_body (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (k : Qv.Q.S.κ)
    (Th : S31SSheetPairingThresh η_sixth Qv hLift S1 sep k)
    (hSep_small : ∀ t : HalfLine, η_sep t ≤ chainControlRadius η_sph 3 (by omega) t)
    (hChart_small : ∀ t : HalfLine, stage4PieceRadius_A3 η t ≤ chainControlRadius η_sph 3 (by omega) t) :
    Nonempty (S31SLocRawSphere (η_sixth := η_sixth) Qv hLift S1 sep Z_body k) := by
  classical
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hNS_eq : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k = C.scaledEmbed '' v0ModelNeckAndSlab := by
    ext x; constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨z, hz, rfl⟩); exact ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩; exact ⟨_, Or.inr hz, rfl⟩
    · rintro ⟨z, (⟨q, hq, rfl⟩ | hz), rfl⟩; exact Or.inl ⟨q, hq, rfl⟩; exact Or.inr ⟨z, hz, rfl⟩
  obtain ⟨Obs⟩ := s31s_build_obstaclePack Qv hLift hCorner_pw ownProbe S1 hS1_own hRetNS sep
    Z_body hZbody_cl hBody_clear_exact k
  obtain ⟨M_B', r_inj, r₀, ρ_th, hρ0, hρ1, hr₀0, hr₀_cap8, hr₀_inj, _, hρ_lt_Th,
      hThin_collar, hThin_sub, hMBk_inj_outer, hThin_const, hThin_snd,
      hThin_extS, hThin_ns_in, hThin_mid_MB, hThin_in_ne_mid, hThin_mid_inj⟩ :=
    s31s_exists_capB_constInner_thin C hR4 (sep.M_B1 k) (sep.validMB1.hCollar k)
      Th.hr_pos Th.hε_pos Obs.hZextS_cl Obs.hZns_cl Obs.hZMBfor_cl
      Obs.hOuterSlab_sub_Zns Obs.hSlab_disj_ZextS Obs.hOuterSlab_disj_ZMBfor
      Obs.hMBk_core_disj_ZextS Obs.hInner_disj_Zns
  have hr₀_le_Th : r₀ ≤ Th.r_hit := hr₀_cap8.trans (min_le_left _ _)
  have hr₀_lt14 : r₀ < 1 / 4 := lt_of_le_of_lt (hr₀_cap8.trans (min_le_right _ _)) (by norm_num)
  let o_s (s : Bool) : ClosedD2 := s31sConstOffset ρ_th hρ0 hρ1 s
  obtain ⟨D_m, hDm_neck, hDm_cap, hDm_core_eq⟩ :=
    SwarmV5.exists_swarmRound2_exact_contraction_of_capB (η_sph := η_sph) Qv hLift k M_B' hThin_collar
      (fun s l => (hThin_extS s).mono_right fun _ hy => Obs.hZextS_eq ▸ Or.inl (Or.inl (Obs.hCol_sub l hy)))
      (fun s l => (hThin_extS s).mono_right fun _ hy => by
        rw [Obs.hZextS_eq]; by_cases hlk : l = k
        · subst l; exact Or.inl (Or.inr hy)
        · exact Or.inl (Or.inl (Obs.hWfor_sub l hlk hy)))
      (hasControlDiameter_mono_radius hSep_small
        (fun x hx y hy => sep.validMB1.hSmall k x (hThin_sub hx) y (hThin_sub hy))) hChart_small
  let O_in : Set SphereS2 :=
    ⋃ s : Bool, (swarmContractionCapParam s) '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2 - r₀}
  obtain ⟨hDm_dp_sheets, hDm_finDP, hKout_disj_MBall⟩ :=
    s31s_dm_dp_and_outer_clear Qv hLift S1 sep k Th Obs hρ0 hρ1 hr₀0 hr₀_lt14 hr₀_inj hρ_lt_Th
      hThin_collar hMBk_inj_outer hThin_const hThin_snd hThin_ns_in hThin_mid_MB hThin_in_ne_mid hThin_mid_inj
      hDm_neck hDm_cap
  let A_in : Set M := ⋃ s : Bool, (fun u : ClosedD2 => M_B'.disc.framing (u, swarmContractionOffset s)) ''
    {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀}
  have hAin_cpt : IsCompact A_in := isCompact_iUnion fun s =>
    (isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
      (M_B'.disc.framing.continuous.comp (continuous_id.prodMk continuous_const))
  have hAin_disj_Zns : Disjoint A_in Obs.Z_ns :=
    disjoint_iUnion_left.mpr fun s => Set.disjoint_left.mpr fun _ ⟨u, hu, hEq⟩ hns => hThin_ns_in s u hu (by rwa [← hEq] at hns)
  let A_fix : Set Euc4 := Metric.closedBall (0 : Euc4) 3 ∩ C.scaledEmbed ⁻¹' A_in
  have hAfix_cl : IsClosed A_fix :=
    ((C.scaledEmbed_continuousOn hR4.le).mono (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4))).preimage_isClosed_of_isClosed
      Metric.isClosed_closedBall hAin_cpt.isClosed
  have hAfix_disj : Disjoint v0ModelNeckAndSlab A_fix := by
    rw [Set.disjoint_left]; intro z hz ⟨_, hA⟩
    exact Set.disjoint_left.mp hAin_disj_Zns hA (Obs.hZns_eq ▸ Or.inl (Or.inl (hNS_eq ▸ ⟨z, hz, rfl⟩)))
  obtain ⟨χ_NS, U_NS, U_fix, δ_loc, hχ_cd, hχ_bd, _, hNS_sub_U, hχ_one, _, hAfix_sub_Ufix,
      _, _, hδloc0, hδloc64, hδloc_mk⟩ :=
    s31s_exists_localScale1_cutoff_and_thresh (M := M) A_fix hAfix_cl hAfix_disj
  have hSref_capBdy : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ = 1 →
      D_m.sphere.core (swarmContractionCapParam s u) =
        C.scaledEmbed (swarmModelMeridianB.framing (u, swarmContractionOffset s)) := fun s u hu => by
    rw [hDm_cap s u, hThin_collar (u, swarmContractionOffset s) (by linarith)]
  obtain ⟨K_fib0, δ_str, hKfib0_cpt, hKfib0_disj_OS, hδstr0, _, hStr_mk⟩ :=
    s31s_exists_straightened_shifted_neck Qv hLift ownProbe S1 hS1_own k hχ_cd hχ_bd
      (fun z hz => hχ_one z (hNS_sub_U hz)) D_m.sphere hDm_neck hSref_capBdy
      (fun q => D_m.regular q ⟨0, mem_closedBall_self zero_le_one⟩)
  let Z_bdy_avoid : Set M := Obs.Z_ext_sheets ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪ A_in ∪
    Obs.Z_MB_for ∪ Obs.K_MBk_half ∪ K_fib0
  have hZbdy_cl : IsClosed Z_bdy_avoid :=
    ((((Obs.hZextS_cl.union Qv.Q.S.isClosed_obstacleW).union hAin_cpt.isClosed).union Obs.hZMBfor_cl).union
      Obs.hKMBk_cpt.isClosed).union hKfib0_cpt.isClosed
  have hHalfSlab_eq : (sep.M_B1 k).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} = C.scaledEmbed '' v0ModelOuterSlab := by
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, (sep.validMB1.hCollar k p hp.1).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, sep.validMB1.hCollar k p hp.1⟩
  have hBdySlab_sub_outer : C.scaledEmbed '' v0ModelBdySlab ⊆
      (sep.M_B1 k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
    rw [hHalfSlab_eq]; exact Set.image_mono v0ModelBdySlab_subset_outerSlab
  have hBdySlab_disj_avoid : Disjoint (C.scaledEmbed '' v0ModelBdySlab) Z_bdy_avoid :=
    Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (Obs.hSlab_disj_ZextS.mono_left hBdySlab_sub_outer)
      ((sep.M_B1 k).disc.disjoint_K.mono_left (hBdySlab_sub_outer.trans (Set.image_subset_range _ _))))
      (hAin_disj_Zns.symm.mono (Set.Subset.trans (Set.image_mono v0ModelBdySlab_subset_outerSlab) Obs.hOuterSlab_sub_Zns) Subset.rfl))
      (Obs.hOuterSlab_disj_ZMBfor.mono_left hBdySlab_sub_outer))
      Obs.hBdySlab_disj_KMBk)
      (hKfib0_disj_OS.symm.mono_left (Set.image_mono v0ModelBdySlab_subset_outerSlab))
  obtain ⟨η_0, hη0_pos, hη0_le, hη0_clear⟩ :=
    v0_exists_bdySlab_closedThick_avoids_closed C hR4 hZbdy_cl hBdySlab_disj_avoid
  let K_bdy_cl : Set M := C.scaledEmbed '' v0BdyClosedThick η_0
  have hKbdy_cl : IsClosed K_bdy_cl :=
    ((v0BdyClosedThick_isCompact hη0_le).image_of_continuousOn
      ((C.scaledEmbed_continuousOn hR4.le).mono
        ((v0BdyClosedThick_subset_closedBall2 hη0_le).trans
          (Metric.closedBall_subset_closedBall (by norm_num))))).isClosed
  have hDm_core_mem : ∀ x ∈ Set.range D_m.sphere.core,
      (∃ u ∈ swarmContractionNeck, C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) = x) ∨
      (∃ (s : Bool) (u : ClosedD2), M_B'.disc.framing (u, swarmContractionOffset s) = x) := by
    intro x hx; rw [hDm_core_eq] at hx
    rcases hx with (⟨u, hu, hEq⟩ | ⟨u, hEq⟩) | ⟨u, hEq⟩
    · exact Or.inl ⟨u, hu, hEq⟩
    · exact Or.inr ⟨true, u, hEq⟩
    · exact Or.inr ⟨false, u, hEq⟩
  have hDm_disj_Zext : Disjoint (Set.range D_m.sphere.core) Obs.Z_ext := by
    rw [Set.disjoint_left]; intro x hx hz
    rcases hDm_core_mem x hx with ⟨u, hu, rfl⟩ | ⟨s, u, rfl⟩
    · exact Set.disjoint_left.mp Obs.hNS_disj_Zext (Or.inl ⟨u, hu, rfl⟩) hz
    · exact Set.disjoint_left.mp (hThin_extS s) ⟨u, rfl⟩ (Obs.hZextS_eq ▸ Or.inl (Or.inl hz))
  obtain ⟨δ_ext, hδext0, _, hδext_ok⟩ :=
    s31sLocalChartPush_compact_avoids_closed C hR4 hχ_cd hχ_bd (isCompact_range D_m.sphere.core.continuous) Obs.hZext_cl hDm_disj_Zext
  obtain ⟨δ_obs, hδobs0, _, hδobs_ok⟩ :=
    s31sLocalChartPush_compact_avoids_closed C hR4 hχ_cd hχ_bd (isCompact_range D_m.sphere.framing.continuous) Qv.Q.S.isClosed_obstacleW D_m.sphere.disjoint_K
  let Z_MB_all : Set M := Obs.Z_MB_for ∪ Set.range (sep.M_B1 k).disc.core
  have hZMBall_cl : IsClosed Z_MB_all := Obs.hZMBfor_cl.union (isCompact_range (sep.M_B1 k).disc.core.continuous).isClosed
  obtain ⟨δ_MB, hδMB0, _, hδMB_ok⟩ :=
    s31sLocalChartPush_compact_avoids_closed C hR4 hχ_cd hχ_bd
      ((s31s_isOpen_innerCaps hr₀0 hr₀_lt14).isClosed_compl.isCompact.image D_m.sphere.core.continuous) hZMBall_cl hKout_disj_MBall
  let K_sheets : Set M := ⋃ s : Bool, Set.range fun u : ClosedD2 => M_B'.disc.framing (u, swarmContractionOffset s)
  have hKsh_cpt : IsCompact K_sheets := isCompact_iUnion fun s =>
    isCompact_range (M_B'.disc.framing.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨δ_shRet, hδshRet0, _, hδshRet_ok⟩ :=
    s31sLocalChartPush_compact_avoids_closed C hR4 hχ_cd hχ_bd hKsh_cpt (s31s_isCompact_retBase S1 k).isClosed
      (disjoint_iUnion_left.mpr fun s => (hThin_extS s).mono_right (Obs.hZextS_eq ▸ Set.subset_union_right))
  let U_pole : Set SphereS2 := {y : SphereS2 | |y.1 2| < 1 / 2 ∧
    cliffRhoSq (swarmBlendNeckShifted (1 / 16) (y.1, 0)) < (cliffR0 / 2) ^ 2}
  have hUpole_open : IsOpen U_pole :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const).inter
      (isOpen_lt (continuous_cliffRhoSq.comp ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
        (continuous_subtype_val.prodMk continuous_const))) continuous_const)
  have hpole_U : swarmContractionHitPole ∈ U_pole := by
    refine ⟨by simp [swarmContractionHitPole], ?_⟩
    rw [swarmBlendNeckShifted_hitPole (1 / 16)]
    have hn1 : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
      have hsq : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4FstCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
      nlinarith [norm_nonneg (euc4FstCLM (DiffTop.cliffordParam 1 (0, 0)))]
    have hn2 : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
      have hsq : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4SndCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
      nlinarith [norm_nonneg (euc4SndCLM (DiffTop.cliffordParam 1 (0, 0)))]
    unfold cliffRhoSq; rw [hn1, hn2]; nlinarith [cliffR0_pos]
  obtain ⟨δ_uniq, hδuniq0, _, hδuniq_ok⟩ :=
    s31sLocalChartPush_compact_avoids_closed C hR4 hχ_cd hχ_bd
      (hUpole_open.isClosed_compl.isCompact.image D_m.sphere.core.continuous)
      (isCompact_range (Qv.Q.S.whitney k).core.continuous).isClosed
      (Set.disjoint_left.mpr fun _ ⟨y, hyU, hEq⟩ ⟨x, hx⟩ => hyU ((D_m.unique_whitney_hit k x y (hx.trans hEq.symm)).2.2 ▸ hpole_U))
  let δ_min : ℝ := min (min (min δ_loc δ_str) (min δ_ext δ_obs))
    (min (min δ_MB δ_shRet) (min δ_uniq (min (cliffR0 / 8) (min (1 / 4096) (η_0 / 64)))))
  have hδmin0 : 0 < δ_min :=
    lt_min (lt_min (lt_min hδloc0 hδstr0) (lt_min hδext0 hδobs0))
      (lt_min (lt_min hδMB0 hδshRet0) (lt_min hδuniq0 (lt_min (by linarith [cliffR0_pos]) (lt_min (by norm_num) (by positivity)))))
  let δ : ℝ := δ_min / 2
  have hδ0 : 0 < δ := half_pos hδmin0
  have hδle : δ ≤ δ_min := (half_lt_self hδmin0).le
  have hδ_loc : δ ≤ δ_loc := hδle.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ_str : δ ≤ δ_str := hδle.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ_ext : δ ≤ δ_ext := hδle.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_obs : δ ≤ δ_obs := hδle.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ_MB : δ ≤ δ_MB := hδle.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ_shRet : δ ≤ δ_shRet := hδle.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ_uniq : δ ≤ δ_uniq := hδle.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_cliff : δ ≤ cliffR0 / 8 :=
    hδle.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_ang : δ ≤ min (1 / 4096) (η_0 / 64) :=
    hδle.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ1 : δ < 1 := by linarith [hδ_loc, hδloc64]
  obtain ⟨Ψ_δ, hΨδ_eq, hΨδ_UNS, hΨδ_Ufix, hΨδ_out, _⟩ := hδloc_mk C hR4 δ hδ0.le hδ_loc
  have hΨδ_fix_Ain : ∀ x ∈ A_in, Ψ_δ x = x := fun x hx => by
    by_cases h3 : x ∈ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3
    · rcases h3 with ⟨z, hz3, rfl⟩
      exact hΨδ_Ufix z (hAfix_sub_Ufix ⟨hz3, hx⟩) (Metric.closedBall_subset_closedBall (by norm_num) hz3)
    · exact hΨδ_out x h3
  obtain ⟨φ_ang, hφ_norms, hφ_thick, hφ_ball2, hφ_ns, hφ_capBdy⟩ := v0_exists_tinyBdySlide_diffeo hη0_pos hδ0 hδ_ang
  obtain ⟨Ψ_ang, hΨa_chart, hΨa_fix⟩ := v0_lift_tinyBdySlide_diffeo C hR4 φ_ang hφ_thick hφ_ball2
  have hΨa_fix_notKbdy : ∀ x, x ∉ K_bdy_cl → Ψ_ang x = x := fun x hx =>
    hΨa_fix x fun hth => hx (Set.image_mono (v0ModelBdySlab_thickening_subset_closedThick η_0) hth)
  have hΨa_fix_avoid : ∀ x ∈ Z_bdy_avoid, Ψ_ang x = x := fun x hx =>
    hΨa_fix_notKbdy x fun hk => Set.disjoint_left.mp hη0_clear hk hx
  obtain ⟨S_mid, hSmid_fr, _, hSmid_reg⟩ :=
    exists_regular_sphere_mapDiffeo_M D_m.sphere Ψ_δ (by
      have hEq : Ψ_δ '' Set.range D_m.sphere.framing = s31sLocalChartPush C χ_NS δ '' Set.range D_m.sphere.framing := by ext y; simp [hΨδ_eq]
      rw [hEq]; exact hδobs_ok δ hδ0.le hδ_obs) D_m.regular
  have hSmid_core (q : SphereS2) : S_mid.core q = Ψ_δ (D_m.sphere.core q) := by
    change S_mid.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _; rw [hSmid_fr]; rfl
  obtain ⟨S_raw, hSraw_fr, _, hSraw_reg⟩ :=
    exists_regular_sphere_mapDiffeo_M S_mid Ψ_ang (v0_diffeo_disj_of_fix Ψ_ang S_mid.disjoint_K fun x hx =>
      hΨa_fix_avoid x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))) hSmid_reg
  have hSraw_core (q : SphereS2) : S_raw.core q = Ψ_ang (Ψ_δ (D_m.sphere.core q)) := by
    change S_raw.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _; rw [hSraw_fr, ← hSmid_core]; rfl
  let U_star : Set M := (C.scaledEmbed '' Metric.ball (0 : Euc4) 3) ∪
    ((sep.M_B1 k).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ < 1 ∧ ‖(p.2 : Euc 2)‖ < 1})
  have hUstar_open : IsOpen U_star :=
    (v0Chart_isOpen_scaledEmbed_ball C (by norm_num) (by nlinarith [C.scale_pos])).union
      (s31s_isOpen_cap_interior_framing (sep.M_B1 k))
  have hUstar_sub : U_star ⊆ C.imgBall ∪ Set.range (sep.M_B1 k).disc.framing := by
    rintro x (⟨z, hz3, rfl⟩ | ⟨p, _, rfl⟩)
    · exact Or.inl (C.scaledEmbed_subset_imgBall hR4.le ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) hz3), rfl⟩)
    · exact Or.inr ⟨p, rfl⟩
  have hPush_b2 : ∀ z ∈ Metric.ball (0 : Euc4) 2, Ψ_ang (Ψ_δ (C.scaledEmbed z)) ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 2 := fun z hz2 => by
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2)
    have hsc_b2 : s31sLocalScale1 χ_NS δ z ∈ Metric.ball (0 : Euc4) 2 := by
      rw [mem_ball_zero_iff]; exact (s31sLocalScale1_norm_le hχ_bd hδ0.le hδ1.le z).trans_lt (mem_ball_zero_iff.mp hz2)
    rw [hΨδ_eq, s31sLocalChartPush_scaledEmbed C hR4 χ_NS δ hz4,
      hΨa_chart _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hsc_b2))]
    refine ⟨φ_ang.toEquiv (s31sLocalScale1 χ_NS δ z), ?_, rfl⟩; rw [mem_ball_zero_iff]
    have h1 := v0_euc4_norm_sq_split (φ_ang.toEquiv (s31sLocalScale1 χ_NS δ z))
    have h2 := v0_euc4_norm_sq_split (s31sLocalScale1 χ_NS δ z)
    rw [(hφ_norms _).1, (hφ_norms _).2] at h1
    have hnorm : ‖φ_ang.toEquiv (s31sLocalScale1 χ_NS δ z)‖ = ‖s31sLocalScale1 χ_NS δ z‖ := by
      nlinarith [norm_nonneg (φ_ang.toEquiv (s31sLocalScale1 χ_NS δ z)), norm_nonneg (s31sLocalScale1 χ_NS δ z)]
    rw [hnorm]; exact mem_ball_zero_iff.mp hsc_b2
  have hSraw_disj_Zext : Disjoint (Set.range S_raw.core) Obs.Z_ext := by
    have hSmid_disj : Disjoint (Set.range S_mid.core) Obs.Z_ext := by
      rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hz; rw [hSmid_core q, hΨδ_eq] at hz
      exact Set.disjoint_left.mp (hδext_ok δ hδ0.le hδ_ext) ⟨D_m.sphere.core q, ⟨q, rfl⟩, rfl⟩ hz
    have hEq : Set.range S_raw.core = Ψ_ang '' Set.range S_mid.core := by
      ext y; constructor
      · rintro ⟨q, rfl⟩; exact ⟨S_mid.core q, ⟨q, rfl⟩, (congrArg Ψ_ang (hSmid_core q)).trans (hSraw_core q).symm⟩
      · rintro ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨q, (hSraw_core q).trans (congrArg Ψ_ang (hSmid_core q).symm)⟩
    rw [hEq]
    exact v0_diffeo_disj_of_fix Ψ_ang hSmid_disj fun x hx =>
      hΨa_fix_avoid x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Obs.hZextS_eq ▸ Or.inl (Or.inl hx)))))))
  have hSraw_core_sub_Ustar : Set.range S_raw.core ⊆ U_star := by
    rintro _ ⟨q, rfl⟩; rw [hSraw_core q]
    rcases hDm_core_mem (D_m.sphere.core q) ⟨q, rfl⟩ with ⟨u, hu, hEq⟩ | ⟨s, u, hEq⟩
    · rw [← hEq]; exact Or.inl (Set.image_mono (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)) (hPush_b2 _ (v0ModelExactNeck_fst_snd hu).2.2.2.2.2))
    · rw [← hEq]
      by_cases hu_half : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
      · rw [hThin_collar (u, swarmContractionOffset s) hu_half]
        exact Or.inl (Set.image_mono (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)) (hPush_b2 _ (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩)))
      · push Not at hu_half
        by_cases hu_mid : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖
        · obtain ⟨⟨z0, hz0_b2, hz0_eq⟩, _⟩ := hThin_snd s u hu_mid hu_half
          rw [← hz0_eq]; exact Or.inl (Set.image_mono (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)) (hPush_b2 z0 hz0_b2))
        · push Not at hu_mid
          have ha_mem : M_B'.disc.framing (u, swarmContractionOffset s) ∈ A_in := Set.mem_iUnion.mpr ⟨s, u, hu_mid.le, rfl⟩
          rw [hΨδ_fix_Ain _ ha_mem, hΨa_fix_avoid _ (Or.inl (Or.inl (Or.inl (Or.inr ha_mem)))), hThin_const s u hu_mid.le]
          refine Or.inr ⟨(u, o_s s), ⟨by linarith, ?_⟩, rfl⟩; rw [s31sConstOffset_norm]; linarith [hρ1]
  obtain ⟨S_fin, hSfin_core_eq, _, hSfin_reg, hSfin_fr_sub⟩ :=
    s31s_exists_sphere_normalShrink_in_open S_raw hSraw_reg (hUstar_open.sdiff (Qv.Q.S.isClosed_obstacleW.union Obs.hZext_cl))
      (fun x hx => ⟨hSraw_core_sub_Ustar hx, by
        rintro (hK | hZ)
        · exact Set.disjoint_left.mp (S_raw.disjoint_K.mono_left S_raw.range_core_subset) hx hK
        · exact Set.disjoint_left.mp hSraw_disj_Zext hx hZ⟩)
  have hSfin_core (q : SphereS2) : S_fin.core q = Ψ_ang (Ψ_δ (D_m.sphere.core q)) := (hSfin_core_eq q).trans (hSraw_core q)
  have hSfin_disj_Zext : Disjoint (Set.range S_fin.framing) Obs.Z_ext :=
    Set.disjoint_left.mpr fun _ hx hz => (hSfin_fr_sub hx).2 (Or.inr hz)
  have hPush_NS_eq : ∀ z ∈ v0ModelNeckAndSlab, Ψ_ang (Ψ_δ (C.scaledEmbed z)) = C.scaledEmbed (φ_ang.toEquiv (v0Scale1 δ z)) := fun z hz => by
    have hz2 := v0ModelNeckAndSlab_subset_ball2 hz
    rw [hΨδ_UNS z (hNS_sub_U hz) (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2)),
      hΨa_chart _ (mem_closedBall_zero_iff.mpr (((v0Scale1_norm_le hδ0.le hδ1.le z).trans (mem_ball_zero_iff.mp hz2).le).trans (by norm_num)))]
  have hSfin_clear_Zns_core := s31s_pushed_sphere_clear_Zns Qv hLift hCorner_pw k Obs hδ0 hδ1 hχ_bd hΨδ_eq hΨa_chart hφ_norms
    hφ_ns hφ_capBdy hPush_NS_eq (fun s u hu => by
      have ha : M_B'.disc.framing (u, swarmContractionOffset s) ∈ A_in := Set.mem_iUnion.mpr ⟨s, u, hu, rfl⟩
      rw [hΨδ_fix_Ain _ ha, hΨa_fix_avoid _ (Or.inl (Or.inl (Or.inl (Or.inr ha))))])
    hThin_collar hThin_snd hThin_ns_in hSfin_core hDm_core_mem
  have hSheet_hits_only := s31s_pushed_sphere_hits_only Qv hLift sep k Obs hδ0 hδ1 hχ_bd hΨδ_eq hΨa_chart hφ_norms
    hPush_NS_eq (fun x hx => hΨa_fix_avoid x (Or.inl (Or.inl (Or.inr hx))))
    (fun x hx => hΨa_fix_avoid x (Or.inl (Or.inr hx))) hThin_collar hThin_snd hDm_neck hDm_cap hSfin_core (hδMB_ok δ hδ0.le hδ_MB)
  have hSfin_dp_iff (p₁ p₂ : SphereS2) : S_fin.core p₁ = S_fin.core p₂ ↔ D_m.sphere.core p₁ = D_m.sphere.core p₂ := by
    rw [hSfin_core, hSfin_core]; exact ⟨fun h => Ψ_δ.toHomeomorph.injective (Ψ_ang.toHomeomorph.injective h), fun h => by rw [h]⟩
  -- Straightened shifted-neck chart + shrink `ε_punc` so base slab clears `(Ψ_δ '' K_sheets) ∪ K_bdy_cl`.
  let A_ret : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖}
  obtain ⟨x_hit, Φ_str, r_str_box, ε_punc0, U_ret, W_v, q_v,
      hx_inner, hx_ret, hΦ_snd, hr_str_pos, hΦ_fix_out, hBox_ret, hε0_pos, hε0_lt,
      hUret_open, hUret_sub0, hFstr_cd, hFstr_bij, hFstr_inj, hFstr_ret_img,
      _, hWv_sub0, hqv_lt, hqv_cd, hqv_imm, hqv_inj, hqv_eq, hStr_graph_iff⟩ := hStr_mk δ hδ0 hδ_str
  let F_str : Euc4 → M := (S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv
  let Z_slab_avoid : Set M := (Ψ_δ '' K_sheets) ∪ K_bdy_cl
  have hZslab_cl : IsClosed Z_slab_avoid := (hKsh_cpt.image Ψ_δ.toHomeomorph.continuous).isClosed.union hKbdy_cl
  have hRet_disj_Zslab : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z_slab_avoid :=
    Disjoint.union_right (by
      have hEq : Ψ_δ '' K_sheets = s31sLocalChartPush C χ_NS δ '' K_sheets := by ext y; simp [hΨδ_eq]
      rw [hEq]; exact (hδshRet_ok δ hδ0.le hδ_shRet).symm)
      (hη0_clear.mono_right fun _ hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Obs.hZextS_eq ▸ Or.inr hx)))))).symm
  have hA_cpt : IsCompact A_ret := (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset (by
    have hEq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩ ⋂ j : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} := by ext u; simp [A_ret]
    rw [hEq]; exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)) (fun _ hu => mem_closedBall_zero_iff.mpr hu.1)
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_sub_open : K_ret ⊆ U_ret ∩ F_str ⁻¹' Z_slab_avoidᶜ := fun z hz =>
    ⟨hUret_sub0 (by rcases hz with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨(u, v), ⟨hu, Metric.closedBall_subset_closedBall (by linarith) hv⟩, rfl⟩),
     fun hZ => Set.disjoint_left.mp hRet_disj_Zslab (hFstr_ret_img ▸ ⟨z, hz, rfl⟩) hZ⟩
  obtain ⟨r_slab, hrslab0, hrslab_sub⟩ := ((hA_cpt.prod (isCompact_closedBall _ _)).image continuous_euc2ProdToEuc4).exists_thickening_subset_open
    (hFstr_cd.continuousOn.isOpen_inter_preimage hUret_open hZslab_cl.isOpen_compl) hKret_sub_open
  let ε_punc : ℝ := min (ε_punc0 / 2) (r_slab / 4)
  have hε_pos : 0 < ε_punc := lt_min (half_pos hε0_pos) (by positivity)
  have hε_le_half : ε_punc ≤ ε_punc0 / 2 := min_le_left _ _
  have hε_le_rslab : ε_punc ≤ r_slab / 4 := min_le_right _ _
  have hSlab_disj_Zslab : ∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_punc → F_str (euc2ProdToEuc4 (u, v)) ∉ Z_slab_avoid := fun u huA v hv => by
    by_cases hv1 : ‖v‖ ≤ 1
    · exact (hKret_sub_open ⟨(u, v), ⟨huA, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩).2
    · push Not at hv1
      let v' : Euc 2 := ‖v‖⁻¹ • v
      have hv'_n : ‖v'‖ = 1 := by dsimp only [v']; rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (by linarith)]
      refine (hrslab_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, v'), ⟨(u, v'), ⟨huA, mem_closedBall_zero_iff.mpr hv'_n.le⟩, rfl⟩, ?_⟩)).2
      rw [dist_eq_norm]
      have hfst (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by ext i; fin_cases i <;> rfl
      have hsnd (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by ext i; fin_cases i <;> rfl
      have hsq : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v')‖ ^ 2 = ‖v - v'‖ ^ 2 := by
        rw [v0_euc4_norm_sq_split, map_sub, map_sub, hfst, hfst, sub_self, norm_zero, zero_pow two_ne_zero, zero_add, hsnd, hsnd]
      have hvv' : ‖v - v'‖ = ‖v‖ - 1 := by
        have heq : v - v' = (1 - ‖v‖⁻¹) • v := by dsimp only [v']; module
        rw [heq, norm_smul, Real.norm_of_nonneg (by have : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1.le; linarith), sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      have hdist_eq : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v')‖ = ‖v‖ - 1 := by
        nlinarith [hsq, hvv', norm_nonneg (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v')), hv1]
      linarith
  have hBall_sub_Wv : Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc) ⊆ W_v :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hWv_sub0
  have hxh_A : x_hit.1 ∈ A_ret := ⟨by linarith, fun j => (hx_ret j).le⟩
  have hγ_0 : (q_v 0).1 = swarmContractionHitPole.1 := by
    have h0_le : ‖(0 : Euc 2)‖ ≤ 1 + 2 * ε_punc0 := by rw [norm_zero]; linarith
    have hF0_W : F_str (euc2ProdToEuc4 (x_hit.1, 0)) ∈ Set.range (Qv.Q.S.whitney k).core := by
      let u_z := euc4FstCLM (Φ_str.toEquiv (euc2ProdToEuc4 (x_hit.1, 0)))
      have hs0 : euc4SndCLM (Φ_str.toEquiv (euc2ProdToEuc4 (x_hit.1, 0))) = 0 := by rw [hΦ_snd]; ext i; fin_cases i <;> rfl
      have hΦ_eq : Φ_str.toEquiv (euc2ProdToEuc4 (x_hit.1, 0)) = euc2ProdToEuc4 (u_z, 0) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ_str.toEquiv (euc2ProdToEuc4 (x_hit.1, 0)))]; exact congrArg euc2ProdToEuc4 (Prod.ext rfl hs0)
      have huz_lt1 : ‖u_z‖ < 1 := by
        by_cases hb : u_z ∈ Metric.ball x_hit.1 r_str_box
        · exact (hBox_ret u_z (Metric.ball_subset_closedBall hb)).1
        · have h1 : x_hit.1 = u_z := by
            have := congrArg euc4FstCLM (Φ_str.toEquiv.injective (hΦ_eq.trans (hΦ_fix_out u_z 0 hb).symm))
            have hfst (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by ext i; fin_cases i <;> rfl
            rwa [hfst, hfst] at this
          rw [← h1]; linarith
      refine ⟨⟨u_z, mem_closedBall_zero_iff.mpr huz_lt1.le⟩, ?_⟩
      change (Qv.Q.S.whitney k).core _ = (S1.B.base k).F (S1.ρ k) (Φ_str.toEquiv (euc2ProdToEuc4 (x_hit.1, 0)))
      rw [hΦ_eq]; change _ = (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k) (euc2ProdToEuc4 (u_z, 0)))
      rw [preparedThinMap_product_eq_v3, smul_zero]
      exact ((Qv.Q.S.whitney k).extMap_eq (⟨u_z, mem_closedBall_zero_iff.mpr huz_lt1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hmid_W : s31sLocalChartPush C χ_NS δ (D_m.sphere.core (q_v 0)) ∈ Set.range (Qv.Q.S.whitney k).core := by
      rw [← (hqv_eq 0 h0_le).2.1]; exact hF0_W
    have hq0_U : q_v 0 ∈ U_pole := by
      by_contra hnot; exact Set.disjoint_left.mp (hδuniq_ok δ hδ0.le hδ_uniq) ⟨D_m.sphere.core (q_v 0), ⟨q_v 0, hnot, rfl⟩, rfl⟩ hmid_W
    have hz_ns : swarmBlendNeckShifted (1 / 16) ((q_v 0).1, 0) ∈ v0ModelNeckAndSlab := Or.inl ⟨q_v 0, hq0_U.1.le, rfl⟩
    have hEq : s31sLocalChartPush C χ_NS δ (D_m.sphere.core (q_v 0)) = C.scaledEmbed (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) ((q_v 0).1, 0))) := by
      rw [hDm_neck (q_v 0) hq0_U.1.le, ← hΨδ_eq,
        hΨδ_UNS _ (hNS_sub_U hz_ns) (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelNeckAndSlab_subset_ball2 hz_ns)))]
    exact congrArg Subtype.val (s31s_neck_whitney_hit_pole Qv hLift k hδ0 hδ1 hδ_cliff hq0_U.1 hq0_U.2 (hEq ▸ hmid_W))
  exact ⟨{
    Th := Th, S_fin := S_fin, hReg := hSfin_reg
    hFinDP := by
      have hEq : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ S_fin.core p.1 = S_fin.core p.2} =
          {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ D_m.sphere.core p.1 = D_m.sphere.core p.2} := by
        ext ⟨p₁, p₂⟩; simp only [mem_ofPred_eq, hSfin_dp_iff]
      rw [hEq]; exact hDm_finDP
    r₀ := r₀, hr₀_pos := hr₀0, hr₀_lt := hr₀_lt14, hr₀_le := hr₀_le_Th
    o_s := o_s, ho_pos := fun s => by rw [s31sConstOffset_norm]; exact half_pos hρ0
    ho_lt := fun s => by rw [s31sConstOffset_norm]; exact hρ_lt_Th
    hDP_in_sheets := fun p₁ p₂ hne hEq => hDm_dp_sheets p₁ p₂ hne ((hSfin_dp_iff p₁ p₂).mp hEq)
    hSheet_core_eq := fun s u hu => by
      rw [hSfin_core, hDm_cap s u]
      have ha : M_B'.disc.framing (u, swarmContractionOffset s) ∈ A_in := Set.mem_iUnion.mpr ⟨s, u, hu, rfl⟩
      rw [hΨδ_fix_Ain _ ha, hΨa_fix_avoid _ (Or.inl (Or.inl (Or.inl (Or.inr ha)))), hThin_const s u hu]
      exact ((sep.M_B1 k).disc.extMap_eq (u, o_s s)).symm
    hSheet_hits_only := hSheet_hits_only
    hFraming_sub := fun x hx => hUstar_sub (hSfin_fr_sub hx).1
    hFraming_disj_body := hSfin_disj_Zext.mono_right Obs.hBody_sub
    hFraming_disj_foreignStage1 := fun l hlk => by
      rw [S1.stage1_thickening_eq l]
      exact Disjoint.union_right (hSfin_disj_Zext.mono_right (Obs.hRetfor_sub l hlk))
        (disjoint_iUnion_right.mpr fun j => hSfin_disj_Zext.mono_right (Obs.hTor_sub l j))
    hFraming_disj_ownTori := fun j => hSfin_disj_Zext.mono_right (Obs.hTor_sub k j)
    hFraming_disj_localFill := fun l j hnot =>
      hSfin_disj_Zext.mono_right (Set.Subset.trans (fun x hx => Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion₂.mpr ⟨j, hnot, hx⟩⟩) Obs.hLocFill_sub)
    hFraming_disj_collar := fun l => hSfin_disj_Zext.mono_right (Obs.hCol_sub l)
    hCore_clear_capBdy := fun m => hSfin_clear_Zns_core.mono_right fun x hx => Or.inr (Set.mem_iUnion.mpr ⟨m, hx⟩)
    hCore_clear_neckSlab := fun m => by
      by_cases hmk : m = k
      · subst m; exact hSfin_clear_Zns_core.mono_right Set.subset_union_left
      · exact (hSfin_disj_Zext.mono_left S_fin.range_core_subset).mono_right (Obs.hNSfor_sub m hmk)
    x_hit := x_hit, hx_inner := hx_inner, hx_ret := hx_ret
    Φ_str := Φ_str, hΦ_snd := hΦ_snd, r_str_box := r_str_box, hr_str_pos := hr_str_pos
    hΦ_fix_out := hΦ_fix_out, hBox_ret := hBox_ret
    ε_punc := ε_punc, hε_pos := hε_pos, hε_lt := by linarith
    U_ret := U_ret, hUret_open := hUret_open
    hUret_sub := fun z hz => hUret_sub0 (by rcases hz with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨(u, v), ⟨hu, Metric.closedBall_subset_closedBall (by linarith) hv⟩, rfl⟩)
    hFstr_cd := hFstr_cd, hFstr_bij := hFstr_bij, hFstr_inj := hFstr_inj, hFstr_ret_img := hFstr_ret_img
    γ_punc := fun v => (q_v v).1
    hγ_cd := hqv_cd.mono hBall_sub_Wv
    hγ_sphere := fun v _ => mem_sphere_zero_iff_norm.mp (q_v v).2
    hγ_0 := hγ_0
    hγ_neck := fun v hv => hqv_lt v (hBall_sub_Wv (mem_ball_zero_iff.mpr hv))
    hγ_inj := fun v₁ hv₁ v₂ hv₂ hEq =>
      hqv_inj (hWv_sub0 (Metric.closedBall_subset_closedBall (by linarith) hv₁))
        (hWv_sub0 (Metric.closedBall_subset_closedBall (by linarith) hv₂)) (Subtype.ext hEq)
    hγ_imm := fun v hv => hqv_imm v (hBall_sub_Wv (mem_ball_zero_iff.mpr hv))
    hγ_core_eq := fun v hv => by
      have hsub : (⟨(q_v v).1, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp (q_v v).2)⟩ : SphereS2) = q_v v := Subtype.ext rfl
      rw [hsub, hSfin_core, hΨδ_eq, ← (hqv_eq v (by linarith)).2.1]
      exact hΨa_fix_notKbdy _ (fun hk => hSlab_disj_Zslab x_hit.1 hxh_A v hv (Or.inr hk))
    hγ_in_imgOpenBall := fun v hv => (hqv_eq v (by linarith)).2.2.1
    hRet_graph_iff := fun q u v hu1 hup hv hEq => by
      have hnotZ := hSlab_disj_Zslab u ⟨hu1, hup⟩ v hv
      have hmid_eq : Ψ_δ (D_m.sphere.core q) = F_str (euc2ProdToEuc4 (u, v)) :=
        Ψ_ang.toHomeomorph.injective ((hSfin_core q).symm.trans (hEq.trans (hΨa_fix_notKbdy _ (fun h => hnotZ (Or.inr h))).symm))
      have hq_neck : |q.1 2| < 1 / 2 := by
        rcases s31s_sphere_cases q with hlt | ⟨s, u_c, rfl⟩
        · exact hlt
        · exfalso; exact hnotZ (Or.inl ⟨D_m.sphere.core (swarmContractionCapParam s u_c),
            by rw [hDm_cap s u_c]; exact Set.mem_iUnion.mpr ⟨s, u_c, rfl⟩, hmid_eq⟩)
      have hu_eq : u = x_hit.1 := (hStr_graph_iff u ⟨hu1, hup⟩ v (by linarith)).mp
        ⟨D_m.sphere.core q, hDm_neck q hq_neck.le ▸ Or.inl ⟨q, hq_neck.le, rfl⟩, (hΨδ_eq _).symm.trans hmid_eq⟩
      subst hu_eq
      have hdm_eq : D_m.sphere.core q = D_m.sphere.core (q_v v) :=
        Ψ_δ.toHomeomorph.injective (by
          dsimp only [F_str] at hmid_eq
          rw [hmid_eq, (hqv_eq v (by linarith)).2.1, ← hΨδ_eq])
      have hvW : v ∈ W_v := hWv_sub0 (mem_closedBall_zero_iff.mpr (by linarith))
      have hq_eq : q = q_v v := by
        rw [hDm_neck q hq_neck.le, hDm_neck (q_v v) (hqv_lt v hvW).le] at hdm_eq
        have hz4 (y : SphereS2) (hy : |y.1 2| ≤ 1 / 2) :
            swarmBlendNeckShifted (1 / 16) (y.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelExactNeck_fst_snd hy).2.2.2.2.2)
        exact s31s_swarmBlendNeckShifted_injOn_neck hq_neck.le (hqv_lt v hvW).le
          (C.scaledEmbed_injOn hR4.le (hz4 q hq_neck.le) (hz4 (q_v v) (hqv_lt v hvW).le) hdm_eq)
      exact ⟨rfl, congrArg Subtype.val hq_eq⟩ }⟩

/-- **Unconditional Localized Raw Dual Sphere Builder (`s31s_build_locRawSphere`)**. -/
theorem s31s_build_locRawSphere
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (Z_body : Set M) (hZbody_cl : IsClosed Z_body)
    (hBody_clear_exact : ∀ m : Qv.Q.S.κ, Disjoint Z_body (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (k : Qv.Q.S.κ) :
    Nonempty (S31SLocRawSphere (η_sixth := s31sSixthCapRadius η_fill) Qv hLift S1 sep Z_body k) := by
  obtain ⟨Th⟩ := s31s_exists_sheet_pairing_thresh η_fill Qv hLift outCaps S1 sep k
  have hChart_small : ∀ t : HalfLine,
      stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
        chainControlRadius (extra05_r2WhitRadius η_fill) 3 (by omega) t := fun t =>
    (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
      ((extra05_twoRoundEta_le_chain3_r1PreSlab η_fill t).trans
        ((chainControlRadius_le_self _ (by omega) t).trans
          ((extra05_r1PreSlab_le_r1SlabClear η_fill t).trans
            ((extra05_r1SlabClear_le_r1Whit η_fill t).trans
              (extra05_r1Whit_le_r1Cap η_fill t)))))
  exact s31s_build_locRawSphere_gen Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint ownProbe S1
    hS1_own hRetNS sep Z_body hZbody_cl hBody_clear_exact k Th (extra05_r1Whit_le_r1Cap η_fill) hChart_small

end S31SLocalizedRawSphere

#print axioms s31s_build_locRawSphere_gen
#print axioms s31s_build_locRawSphere

end Poincare4DModern.Core
