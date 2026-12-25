import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00C3_StraightenShiftedNeck4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00A1_SheetThresh4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_02B_CapBdyClearSecondSpheres4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_02A_PolarPushOut4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00D1: Closed Obstacle Pack
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00D1_ObstaclePack4D`)

Assembles all closed Stage-1 / Stage-2 / collar / Whitney / `.localFill` / foreign-neckSlab /
foreign-`M_B1` / own-`M_B1` obstacles and proves compactness, closedness, and exact disjointness
for the localized dual-sphere builder (`S31S_00D2`):
1. `s31s_baseF_continuous`, `s31s_baseF_handle_mem_whitney`, `s31s_isCompact_retBase`;
2. `s31s_own_retBase_disj_outerSlab`: own Stage-1 retained base avoids `v0ModelOuterSlab`;
3. `s31sLocalFillClosedBalls`, `s31sLocalFillClosedBalls_isClosed`,
   `s31s_localFillGropeUnion_subset_closedBalls`;
4. `S31SObstaclePack` and `s31s_build_obstaclePack`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

section S31SObstaclePack

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- `(S1.B.base l).F (S1.ρ l)` is continuous on all of `Euc4`. -/
lemma s31s_baseF_continuous
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    Continuous ((S1.B.base l).F (S1.ρ l)) := by
  have ha0 : 0 < S1.B.a l := lt_trans (Qv.Q.bandStart_pos l) (S1.B.a_room l).1
  have ha1 : S1.B.a l < 1 / 2 := (S1.B.a_room l).2
  have hthin : Continuous (preparedThinMap (S1.ρ l).1 (S1.B.a l)) :=
    (contDiff_affDisc4DInv 0 2).continuous.comp
      ((contDiff_thinNormalMap4D (by linarith only [ha0]) (by linarith only [ha1])).continuous.comp
        (contDiff_affDisc4D 0 2).continuous)
  exact (Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp hthin

/-- Every handle point under `(S1.B.base l).F (S1.ρ l)` lies in `Set.range (Qv.Q.S.whitney l).framing`. -/
lemma s31s_baseF_handle_mem_whitney
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) (p : StandardHandle) :
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ Set.range (Qv.Q.S.whitney l).framing := by
  have hρ0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
  have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
  have hsc := thinNormalScale_bounds hρ1 (r₀ := 2 * S1.B.a l) (r := 2 * ‖(p.1 : Euc 2)‖)
  let w' : ClosedD2 := ⟨thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖(p.1 : Euc 2)‖) • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ0.le.trans hsc.1)]
    have hp2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    nlinarith only [hρ0, hsc.1, hsc.2, hp2, norm_nonneg (p.2 : Euc 2)]⟩
  refine ⟨(p.1, w'), ?_⟩
  change (Qv.Q.S.whitney l).framing (p.1, w') =
    (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (p.1.1, p.2.1)))
  rw [preparedThinMap_product_eq_v3]
  exact ((Qv.Q.S.whitney l).extMap_eq (p.1, w')).symm

/-- Each Stage-1 retained base `S1.B.swarmRetainedBase S1.ρ l` is compact. -/
lemma s31s_isCompact_retBase
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    IsCompact (S1.B.swarmRetainedBase S1.ρ l) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hcl : IsClosed {p : StandardHandle | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
    have hEq : {p : StandardHandle | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} =
        ⋂ j : Fin (S1.C l).g, {p : StandardHandle | (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
      ext p; simp
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
  have hcont_h : Continuous (handleToEuc4 : StandardHandle → Euc4) :=
    continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  exact (hcl.isCompact.image hcont_h).image (s31s_baseF_continuous S1 l)

/-- Own Stage-1 retained base `S1.B.swarmRetainedBase S1.ρ k` is disjoint from `C.scaledEmbed '' v0ModelOuterSlab`. -/
theorem s31s_own_retBase_disj_outerSlab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (k : Qv.Q.S.κ) :
    Disjoint (S1.B.swarmRetainedBase S1.ρ k) ((Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelOuterSlab) := by
  let C := (Qv.Q.cornerChart k).chart
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖}
  obtain ⟨Φ₀, ε_max, hεm0, _, _, _, hΦ0_iff, hBall0_in, _, _, _, _,
    hU0_open, hF0_cd, hF0_bij, hKret_sub, hF0_injK, hF0_img⟩ :=
    r2b_stage1_str_baseChart Qv hLift ownProbe S1 hS1_own k
  let F₀ : Euc4 → M := (S1.B.base k).F (S1.ρ k) ∘ Φ₀.toEquiv
  have hA_cl : IsClosed A_ret := by
    have hEq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} := by ext u; simp [A_ret]
    rw [hEq]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hA_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hA_cl fun u hu => mem_closedBall_zero_iff.mpr hu.1
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_cpt : IsCompact K_ret := (hA_cpt.prod (isCompact_closedBall _ _)).image continuous_euc2ProdToEuc4
  obtain ⟨r_inj_F, hrinjF0, hTh_sub, hTh_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hU0_open hKret_cpt hKret_sub hF0_cd hF0_bij hF0_injK
  let ε_1 : ℝ := min ε_max (min (r_inj_F / 4) (1 / 8))
  have hε1_pos : 0 < ε_1 := lt_min hεm0 (lt_min (by positivity) (by norm_num))
  have hDom_F0 : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_1)) ⊆
      Metric.thickening r_inj_F K_ret := by
    rintro _ ⟨⟨u, v⟩, ⟨huA, hv⟩, rfl⟩
    rw [Metric.mem_thickening_iff]
    by_cases hv1 : ‖v‖ ≤ 1
    · exact ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨huA, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩, by simp [hrinjF0]⟩
    · push Not at hv1
      let v' : Euc 2 := ‖v‖⁻¹ • v
      have hv'_n : ‖v'‖ = 1 := by
        dsimp only [v']; rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (by linarith only [hv1])]
      refine ⟨euc2ProdToEuc4 (u, v'), ⟨(u, v'), ⟨huA, mem_closedBall_zero_iff.mpr hv'_n.le⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v')‖ ^ 2 = ‖v - v'‖ ^ 2 := by
        have hfst (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by ext i; fin_cases i <;> rfl
        have hsnd (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by ext i; fin_cases i <;> rfl
        rw [v0_euc4_norm_sq_split]
        have hf : euc4FstCLM (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v')) = 0 := by
          rw [map_sub, hfst, hfst, sub_self]
        have hs : euc4SndCLM (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v')) = v - v' := by
          rw [map_sub, hsnd, hsnd]
        rw [hf, hs, norm_zero, zero_pow two_ne_zero, zero_add]
      have hvv' : ‖v - v'‖ = ‖v‖ - 1 := by
        have heq : v - v' = (1 - ‖v‖⁻¹) • v := by dsimp only [v']; module
        have hpos : 0 ≤ 1 - ‖v‖⁻¹ := by have : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1.le; linarith only [this]
        rw [heq, norm_smul, Real.norm_of_nonneg hpos, sub_mul, one_mul, inv_mul_cancel₀ (by linarith only [hv1])]
      have hdist_eq : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v')‖ = ‖v‖ - 1 := by
        nlinarith only [hsq, hvv', norm_nonneg (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v')), hv1]
      have hle_r : ε_1 ≤ r_inj_F / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [hdist_eq, mem_closedBall_zero_iff.mp hv, hle_r, hrinjF0]
  have hNS_eq : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k = C.scaledEmbed '' v0ModelNeckAndSlab := by
    ext x; constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨z, hz, rfl⟩); exact ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩; exact ⟨_, Or.inr hz, rfl⟩
    · rintro ⟨z, (⟨q, hq, rfl⟩ | hz), rfl⟩; exact Or.inl ⟨q, hq, rfl⟩; exact Or.inr ⟨z, hz, rfl⟩
  have hδ₀_pos : 0 < ownProbe.δ₀ k := ownProbe.hδ₀_pos k
  have hBall_A : Metric.closedBall (ownProbe.x₀ k).1 (2 * ownProbe.δ₀ k) ⊆ A_ret := fun u hu => by
    have h1 := hBall0_in u (Metric.closedBall_subset_ball (by linarith only [hδ₀_pos]) hu)
    exact ⟨h1.1.le, fun j => by linarith only [h1.2 j, hδ₀_pos]⟩
  have hGraph0 : ∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_1 →
      (F₀ (euc2ProdToEuc4 (u, v)) ∈ C.scaledEmbed '' v0ModelNeckAndSlab ↔ u = (ownProbe.x₀ k).1) :=
    fun u hu v hv => hNS_eq ▸ hΦ0_iff u v hu.1 (by linarith only [hv, min_le_left ε_max (min (r_inj_F / 4) (1 / 8))])
  rw [← hF0_img, Set.disjoint_left]
  rintro _ ⟨_, ⟨⟨u, v⟩, ⟨huA, hv⟩, rfl⟩, rfl⟩ hSlab
  have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  have hNS_mem : F₀ (euc2ProdToEuc4 (u, v)) ∈ C.scaledEmbed '' v0ModelNeckAndSlab :=
    Set.image_mono Set.subset_union_right hSlab
  have hu_eq : u = (ownProbe.x₀ k).1 := (hGraph0 u huA v (by linarith only [hv1, hε1_pos])).mp hNS_mem
  subst hu_eq
  exact s31s_straight_fiber_avoids_outerSlab C (Qv.capSmooth k (extra05_capBIdx Qv k))
    (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp])
    (hF0_cd.mono hTh_sub) (fun z hz => hF0_bij z (hTh_sub hz)) hTh_inj
    (by positivity) hBall_A hDom_F0 hGraph0 (by linarith only [hv1, hε1_pos]) hSlab

/-- Closed union of all Stage-1 `.localFill` closed puncture balls. -/
def s31sLocalFillClosedBalls
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  ⋃ l : Qv.Q.S.κ, ⋃ (j : Fin (S1.C l).g) (_ : ¬ S1.isParTorus l j),
    (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j})

lemma s31sLocalFillClosedBalls_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (s31sLocalFillClosedBalls S1) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hcont_h : Continuous (handleToEuc4 : StandardHandle → Euc4) :=
    continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hSub : ∀ l : Qv.Q.S.κ,
      (⋃ (j : Fin (S1.C l).g) (_ : ¬ S1.isParTorus l j),
        (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j})) ⊆
        Set.range (Qv.Q.S.whitney l).framing := by
    intro l; refine Set.iUnion₂_subset fun j _ => ?_
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact s31s_baseF_handle_mem_whitney S1 l p
  refine (Qv.Q.S.whitney_lf.subset hSub).isClosed_iUnion fun l =>
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => ?_
  have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j} :=
    isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
  exact ((hcl.isCompact.image hcont_h).image (s31s_baseF_continuous S1 l)).isClosed

lemma s31s_localFillGropeUnion_subset_closedBalls
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    s2bLocalFillGropeUnion S1 ⊆ s31sLocalFillClosedBalls S1 := by
  rintro x hx
  rcases Set.mem_iUnion.mp hx with ⟨⟨l, j⟩, hxj⟩
  cases hk : S1.kind l j with
  | parallelTorus => simp [hk] at hxj
  | localFill _ fill _ _ _ _ _ _ =>
    simp only [hk] at hxj
    have hnot : ¬ S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
    refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion₂.mpr ⟨j, hnot, ?_⟩⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := (Set.union_subset fill.hGA_sub fill.hGB_sub) hxj
    exact ⟨handleToEuc4 p, ⟨p, hp.1.le, rfl⟩, rfl⟩

/-- Bundled closed obstacle pack for index `k`, ready for `S31S_00D2`. -/
structure S31SObstaclePack
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M)
    (k : Qv.Q.S.κ) where
  Z_ext : Set M
  hZext_cl : IsClosed Z_ext
  hNS_disj_Zext : Disjoint (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) Z_ext
  hMBk_core_disj_Zext : Disjoint (Set.range (sep.M_B1 k).disc.core) Z_ext
  hBody_sub : Z_body ⊆ Z_ext
  hCol_sub : ∀ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap ⊆ Z_ext
  hWfor_sub : ∀ l : Qv.Q.S.κ, l ≠ k → Set.range (Qv.Q.S.whitney l).core ⊆ Z_ext
  hTor_sub : ∀ l j, (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ Z_ext
  hRetfor_sub : ∀ l : Qv.Q.S.κ, l ≠ k → S1.B.swarmRetainedBase S1.ρ l ⊆ Z_ext
  hLocFill_sub : s31sLocalFillClosedBalls S1 ⊆ Z_ext
  hNSfor_sub : ∀ m : Qv.Q.S.κ, m ≠ k → SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ Z_ext
  Z_ext_sheets : Set M
  hZextS_eq : Z_ext_sheets = Z_ext ∪ Set.range (Qv.Q.S.whitney k).core ∪ S1.B.swarmRetainedBase S1.ρ k
  hZextS_cl : IsClosed Z_ext_sheets
  hSlab_disj_ZextS : Disjoint ((sep.M_B1 k).disc.framing ''
    {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z_ext_sheets
  hMBk_core_disj_ZextS : Disjoint (Set.range (sep.M_B1 k).disc.core) Z_ext_sheets
  Z_ns : Set M
  hZns_eq : Z_ns = SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∪ v0AllCapBdy Qv ∪ v0Stage4Obs Qv
  hZns_cl : IsClosed Z_ns
  hOuterSlab_sub_Zns : (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelOuterSlab ⊆ Z_ns
  hInner_disj_Zns : Disjoint ((sep.M_B1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) Z_ns
  Z_MB_for : Set M
  hZMBfor_eq : Z_MB_for = ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Set.range (sep.M_B1 m.1).disc.core
  hZMBfor_cl : IsClosed Z_MB_for
  hNS_disj_ZMBfor : Disjoint (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) Z_MB_for
  hOuterSlab_disj_ZMBfor : Disjoint ((sep.M_B1 k).disc.framing ''
    {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z_MB_for
  K_MBk_half : Set M
  hKMBk_eq : K_MBk_half = (sep.M_B1 k).disc.core '' {v : ClosedD2 | ‖(v : Euc 2)‖ ≤ 1 / 2}
  hKMBk_cpt : IsCompact K_MBk_half
  hBdySlab_disj_KMBk : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelBdySlab) K_MBk_half

set_option maxHeartbeats 1200000 in
/-- Unconditional builder for `S31SObstaclePack`. -/
theorem s31s_build_obstaclePack
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M)
    (hZbody_cl : IsClosed Z_body)
    (hBody_clear_exact : ∀ m : Qv.Q.S.κ,
      Disjoint Z_body (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (k : Qv.Q.S.κ) :
    Nonempty (S31SObstaclePack Qv hLift S1 sep Z_body k) := by
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hNS_eq_img (m : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m =
        (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelNeckAndSlab := by
    ext x; constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨z, ⟨p, hp, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨z, (⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hNS_cpt (m : Qv.Q.S.κ) : IsCompact (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    rw [hNS_eq_img m]
    exact s31s_v0ModelNeckAndSlab_isCompact.image_of_continuousOn
      (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono
        fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0ModelNeckAndSlab_subset_ball2 hz)))
  have hNS_sub_img (m : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
    rw [hNS_eq_img m]
    rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 hz)), rfl⟩
  have hHalfSlab_eq : (sep.M_B1 k).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} =
      C.scaledEmbed '' v0ModelOuterSlab := by
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, (sep.validMB1.hCollar k p hp.1).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, sep.validMB1.hCollar k p hp.1⟩
  have hNeck_sub_car (u : SphereS2) (hu : u ∈ swarmContractionNeck) :
      C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ∈ Qv.swarmClosedTorusCarrier k := by
    have h1 := v0ModelExactNeck_fst_snd hu
    have hrho : cliffRhoSq (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≤ cliffR0 ^ 2 := by
      have hr1b := swarmR1_bounds (u.1 2)
      unfold cliffRhoSq cliffR0; rw [h1.2.1, h1.2.2.1]
      have hA : (1 - swarmR1 (u.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith only [hr1b.1, hr1b.2]
      have hB : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
        nlinarith only [h1.2.2.2.1, h1.2.2.2.2.1]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith only [hA, hB, hsq2]
    rcases cliffRhoSq_le_mem_stage_union_puncture hrho with hD | ⟨p, hp⟩
    · left; rw [hLift.body_thickening_eq k]; exact ⟨_, hD, rfl⟩
    · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq k p, hp]
  let Z_col : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap
  let Z_w_for : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.whitney l.1).core
  let Z_tor : Set M := ⋃ l : Qv.Q.S.κ, ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D
  let Z_ret_for : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, S1.B.swarmRetainedBase S1.ρ l.1
  let Z_loc : Set M := s31sLocalFillClosedBalls S1
  let Z_ns_for : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1
  let Z_ext : Set M := ((Z_col ∪ Z_w_for) ∪ (Z_tor ∪ Z_ret_for)) ∪ ((Z_loc ∪ Z_ns_for) ∪ Z_body)
  have hZwfor_cl : IsClosed Z_w_for :=
    ((Qv.Q.S.whitney_lf.comp_injective Subtype.val_injective).subset fun l =>
      (Qv.Q.S.whitney l.1).range_core_subset).isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.whitney l.1).core.continuous).isClosed
  have hZtor_cl : IsClosed Z_tor := by
    have hlf : LocallyFinite fun l : Qv.Q.S.κ =>
        ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D :=
      (extra05E_stage1_thickening_lf S1).subset fun l => by
        rw [S1.stage1_thickening_eq l]; exact Set.subset_union_right
    exact hlf.isClosed_iUnion fun l => isClosed_iUnion_of_finite fun j =>
      (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hZretfor_cl : IsClosed Z_ret_for := by
    have hlf : LocallyFinite fun l : {l : Qv.Q.S.κ // l ≠ k} => S1.B.swarmRetainedBase S1.ρ l.1 :=
      ((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).subset fun l => by
        dsimp only [Function.comp_apply]
        rw [S1.stage1_thickening_eq l.1]; exact Set.subset_union_left
    exact hlf.isClosed_iUnion fun l => (s31s_isCompact_retBase S1 l.1).isClosed
  have hZnsfor_cl : IsClosed Z_ns_for :=
    ((Qv.swarm_corner_balls_lf.comp_injective Subtype.val_injective).subset fun m =>
      hNS_sub_img m.1).isClosed_iUnion fun m => (hNS_cpt m.1).isClosed
  have hZext_cl : IsClosed Z_ext :=
    (((SwarmV5.swarm_twoRound_isClosed_allOuterCollars Qv).union hZwfor_cl).union
      (hZtor_cl.union hZretfor_cl)).union
      (((s31sLocalFillClosedBalls_isClosed S1).union hZnsfor_cl).union hZbody_cl)
  have hNS_sub_exact := extra05_neckSlab_sub_exactDualCore Qv k (sep.M_B1 k) (sep.validMB1.hCollar k)
  have hNS_disj_Zext : Disjoint (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) Z_ext := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_))
      (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
    · refine disjoint_iUnion_right.mpr fun l => Set.disjoint_left.mpr fun x hx hCol => ?_
      rcases hx with ⟨u, hu, rfl⟩ | hSlab
      · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear k l) (hNeck_sub_car u hu) hCol
      · have hSlab' : x ∈ (sep.M_B1 k).disc.framing ''
            {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
          rw [hHalfSlab_eq]; exact hSlab
        exact Set.disjoint_left.mp
          (SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv k (sep.M_B1 k) (sep.validMB1.hCollar k))
          (Set.image_mono (s := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
            (t := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (fun _ hp => hp.1) hSlab') (Or.inl (Set.mem_iUnion.mpr ⟨l, hCol⟩))
    · refine disjoint_iUnion_right.mpr fun ⟨l, hlk⟩ => Set.disjoint_left.mpr fun x hx hW => ?_
      rcases hx with ⟨u, hu, rfl⟩ | hSlab
      · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear k l hlk.symm)
          (hNeck_sub_car u hu) hW
      · have hSlab' : x ∈ (sep.M_B1 k).disc.framing ''
            {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
          rw [hHalfSlab_eq]; exact hSlab
        exact Set.disjoint_left.mp
          (SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv k (sep.M_B1 k) (sep.validMB1.hCollar k))
          (Set.image_mono (s := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
            (t := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (fun _ hp => hp.1) hSlab') (Or.inr (Set.mem_iUnion.mpr ⟨l, hW⟩))
    · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
        ((sep.hM1_clear_stage1Tor k l j).mono_right (hNS_sub_exact.trans Set.subset_union_right)).symm
    · exact disjoint_iUnion_right.mpr fun ⟨l, hlk⟩ => (hRetNS k l hlk.symm).symm
    · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
        disjoint_iUnion_right.mpr fun hnot =>
          ((sep.hM1_clear_localFill_closed k l j hnot).mono_right (hNS_sub_exact.trans Set.subset_union_right)).symm
    · exact disjoint_iUnion_right.mpr fun ⟨m, hmk⟩ => (hCorner_pw hmk.symm).mono (hNS_sub_img k) (hNS_sub_img m)
    · exact ((hBody_clear_exact k).mono_right hNS_sub_exact).symm
  have hMBk_core_disj_Zext : Disjoint (Set.range (sep.M_B1 k).disc.core) Z_ext := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_))
      (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
    · exact disjoint_iUnion_right.mpr (sep.validMB1.hOuterCollarCore k)
    · exact disjoint_iUnion_right.mpr fun l => sep.validMB1.hWhitneyCore k l.1
    · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
        ((sep.hM1_clear_stage1Tor k l j).mono_right (Set.subset_union_right.trans Set.subset_union_right)).symm
    · exact disjoint_iUnion_right.mpr fun l =>
        ((sep.hM1_clear_retBase k l.1).mono_right Set.subset_union_right).symm
    · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
        disjoint_iUnion_right.mpr fun hnot =>
          ((sep.hM1_clear_localFill_closed k l j hnot).mono_right
            (Set.subset_union_right.trans Set.subset_union_right)).symm
    · refine disjoint_iUnion_right.mpr fun ⟨m, hmk⟩ => Set.disjoint_left.mpr fun x ⟨u, hu⟩ hm => ?_
      by_cases hu_half : ‖(u : Euc 2)‖ < 1 / 2
      · exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab k m) ⟨u, hu_half, hu⟩ hm
      · have hslab : x ∈ C.scaledEmbed '' v0ModelOuterSlab := by
          rw [← hHalfSlab_eq]
          exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨not_lt.mp hu_half, rfl⟩, hu⟩
        exact Set.disjoint_left.mp (hCorner_pw hmk.symm)
          (hNS_sub_img k (by rw [hNS_eq_img k]; exact Set.image_mono Set.subset_union_right hslab))
          (hNS_sub_img m hm)
    · exact ((hBody_clear_exact k).mono_right Set.subset_union_right).symm
  let Z_ext_sheets : Set M := Z_ext ∪ Set.range (Qv.Q.S.whitney k).core ∪ S1.B.swarmRetainedBase S1.ρ k
  have hZextS_cl : IsClosed Z_ext_sheets :=
    (hZext_cl.union (isCompact_range (Qv.Q.S.whitney k).core.continuous).isClosed).union
      (s31s_isCompact_retBase S1 k).isClosed
  have hSlab_disj_ZextS : Disjoint ((sep.M_B1 k).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z_ext_sheets := by
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · rw [hHalfSlab_eq]
      exact hNS_disj_Zext.mono_left (by rw [hNS_eq_img k]; exact Set.image_mono Set.subset_union_right)
    · exact ((SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv k (sep.M_B1 k) (sep.validMB1.hCollar k)).mono_left
        (Set.image_mono (by exact fun _ hp => hp.1))).mono_right fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨k, hy⟩)
    · rw [hHalfSlab_eq]
      exact (s31s_own_retBase_disj_outerSlab Qv hLift ownProbe S1 hS1_own k).symm
  have hMBk_core_disj_ZextS : Disjoint (Set.range (sep.M_B1 k).disc.core) Z_ext_sheets :=
    (hMBk_core_disj_Zext.union_right (sep.validMB1.hWhitneyCore k k)).union_right
      ((sep.hM1_clear_retBase k k).mono_right Set.subset_union_right).symm
  let Z_ns : Set M := SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∪ v0AllCapBdy Qv ∪ v0Stage4Obs Qv
  have hZns_cl : IsClosed Z_ns :=
    ((hNS_cpt k).isClosed.union (v0AllCapBdy_isClosed Qv)).union (v0Stage4Obs_isClosed Qv hLift)
  have hOuterSlab_sub_Zns : C.scaledEmbed '' v0ModelOuterSlab ⊆ Z_ns := fun _ hx =>
    Or.inl (Or.inl (by rw [hNS_eq_img k]; exact Set.image_mono Set.subset_union_right hx))
  have hInner_disj_Zns : Disjoint ((sep.M_B1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) Z_ns := by
    refine Disjoint.union_right (Disjoint.union_right (sep.validMB1.hInner_clear_neckSlab k k)
      (disjoint_iUnion_right.mpr (sep.hMB1_inner_clear_capBdy k))) ?_
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ (((hW | hCol) | hBdy) | hNS)
    · exact Set.disjoint_left.mp (sep.M_B1 k).disc.disjoint_K ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hW
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep.validMB1.hOuterCollarCore k m) ⟨u, rfl⟩ (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hBdy with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep.hMB1_inner_clear_capBdy k m) ⟨u, hu, rfl⟩ hm
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab k m) ⟨u, hu, rfl⟩ hm
  let Z_MB_for : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Set.range (sep.M_B1 m.1).disc.core
  have hZMBfor_cl : IsClosed Z_MB_for :=
    (((extra05E_sep_MB1_lf sep).comp_injective Subtype.val_injective).subset fun m =>
      (sep.M_B1 m.1).disc.range_core_subset).isClosed_iUnion fun m =>
      (isCompact_range (sep.M_B1 m.1).disc.core.continuous).isClosed
  have hNS_disj_ZMBfor : Disjoint (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) Z_MB_for := by
    refine disjoint_iUnion_right.mpr fun ⟨m, hmk⟩ => Set.disjoint_left.mpr fun x hx ⟨v, hv⟩ => ?_
    by_cases hv_lt : ‖(v : Euc 2)‖ < 1 / 2
    · exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab m k) ⟨v, hv_lt, hv⟩ hx
    · have hv_img : x ∈ (Qv.Q.cornerChart m).chart.imgBall := by
        rw [← hv]
        let p_v : StandardHandle := (v, ⟨0, mem_closedBall_self zero_le_one⟩)
        change (sep.M_B1 m).disc.framing p_v ∈ (Qv.Q.cornerChart m).chart.imgBall
        rw [sep.validMB1.hCollar m p_v (not_lt.mp hv_lt)]
        exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨swarmModelMeridianB.framing p_v, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p_v, rfl⟩)), rfl⟩
      exact Set.disjoint_left.mp (hCorner_pw hmk.symm) (hNS_sub_img k hx) hv_img
  have hOuterSlab_disj_ZMBfor : Disjoint ((sep.M_B1 k).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z_MB_for := by
    rw [hHalfSlab_eq]
    exact hNS_disj_ZMBfor.mono_left (by rw [hNS_eq_img k]; exact Set.image_mono Set.subset_union_right)
  let K_MBk_half : Set M := (sep.M_B1 k).disc.core '' {v : ClosedD2 | ‖(v : Euc 2)‖ ≤ 1 / 2}
  have hKMBk_cpt : IsCompact K_MBk_half :=
    (isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image (sep.M_B1 k).disc.core.continuous
  have hBdySlab_disj_KMBk : Disjoint (C.scaledEmbed '' v0ModelBdySlab) K_MBk_half := by
    rw [Set.disjoint_left]
    rintro x ⟨z, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩ ⟨v, hv, hvEq⟩
    by_cases hv_lt : ‖(v : Euc 2)‖ < 1 / 2
    · exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab k k) ⟨v, hv_lt, hvEq⟩
        (by rw [hNS_eq_img k]; exact ⟨_, v0ModelBdySlab_subset_neckAndSlab ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩)
    · have hv_half : ‖(v : Euc 2)‖ = 1 / 2 := le_antisymm hv (not_lt.mp hv_lt)
      have hv_eq_mod : (sep.M_B1 k).disc.core v =
          C.scaledEmbed (swarmModelMeridianB.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
        sep.validMB1.hCollar k (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv_half.ge
      rw [hv_eq_mod] at hvEq
      have hz4 : swarmModelMeridianB.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
      have hv4 : swarmModelMeridianB.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩))
      have hEq4 := C.scaledEmbed_injOn hR4.le hv4 hz4 hvEq
      have hsn := congrArg (fun w : Euc4 => ‖euc4SndCLM w‖) hEq4
      rw [v0ModelMeridianB_w1Zero_snd_norm (v, ⟨0, mem_closedBall_self zero_le_one⟩) rfl,
        v0ModelMeridianB_w1Zero_snd_norm p hp2, hv_half, hp1] at hsn
      linarith only [hsn]
  exact ⟨{
    Z_ext := Z_ext, hZext_cl := hZext_cl, hNS_disj_Zext := hNS_disj_Zext,
    hMBk_core_disj_Zext := hMBk_core_disj_Zext,
    hBody_sub := fun _ h => Or.inr (Or.inr h),
    hCol_sub := fun l _ h => Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, h⟩))),
    hWfor_sub := fun l hlk _ h => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlk⟩, h⟩))),
    hTor_sub := fun l j _ h => Or.inl (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, h⟩⟩))),
    hRetfor_sub := fun l hlk _ h => Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlk⟩, h⟩))),
    hLocFill_sub := fun _ h => Or.inr (Or.inl (Or.inl h)),
    hNSfor_sub := fun m hmk _ h => Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, h⟩))),
    Z_ext_sheets := Z_ext_sheets, hZextS_eq := rfl, hZextS_cl := hZextS_cl,
    hSlab_disj_ZextS := hSlab_disj_ZextS, hMBk_core_disj_ZextS := hMBk_core_disj_ZextS,
    Z_ns := Z_ns, hZns_eq := rfl, hZns_cl := hZns_cl,
    hOuterSlab_sub_Zns := hOuterSlab_sub_Zns, hInner_disj_Zns := hInner_disj_Zns,
    Z_MB_for := Z_MB_for, hZMBfor_eq := rfl, hZMBfor_cl := hZMBfor_cl,
    hNS_disj_ZMBfor := hNS_disj_ZMBfor, hOuterSlab_disj_ZMBfor := hOuterSlab_disj_ZMBfor,
    K_MBk_half := K_MBk_half, hKMBk_eq := rfl, hKMBk_cpt := hKMBk_cpt,
    hBdySlab_disj_KMBk := hBdySlab_disj_KMBk }⟩

end S31SObstaclePack

#print axioms s31s_own_retBase_disj_outerSlab
#print axioms s31sLocalFillClosedBalls_isClosed
#print axioms s31s_build_obstaclePack

end Poincare4DModern.Core
