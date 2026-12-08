import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00D2B_LocalizedRawSphere4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_01A3_NormalMatchedFamily4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00A2_TwoBallPairing4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1_MerTubeV2InterfaceAndSeam4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 01: Punctured Dual Sphere Builder
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_01_PuncturedDualSphere4D`)

Assembles the full localized punctured dual sphere cap `D_sph : SmoothCap4D b_punc` and all V2
collar-injectivity, arrival-cylinder, obstacle-clearance, finite-double-point, and convex-ball
`SwarmFilledPairing` certificates (`S31CSub25PuncturedDualSphereV2`):
1. `s31s_locally_injective_handle_of_bij`: local injectivity on `StandardHandle` from `C^∞` + bijective `fderiv`.
2. `S31SPuncturedSpherePreV2` & `s31s_build_puncturedSpherePreV2_gen`: free-radii core construction
   (zero `isDefEq` blowup!) assembling `b_punc`, `D_sph`, all V1/V2 clearances, and `S31STwoBallSheetData`.
3. `s31s_build_puncturedDualSphereV2`: thin wrapper instantiating `s31s_build_locRawSphere`,
   `s31s_build_puncturedSpherePreV2_gen`, and `s31s_twoBall_pairing_transport` at `η_fill`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section S31SPuncturedDualSphere

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma s31s_handleToEuc4_continuous : Continuous (handleToEuc4 : StandardHandle → Euc4) :=
  continuous_euc2ProdToEuc4.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))

private lemma s31s_handleToEuc4_injective : Function.Injective (handleToEuc4 : StandardHandle → Euc4) := by
  intro p₁ p₂ hEq
  have hprod : (p₁.1.1, p₁.2.1) = (p₂.1.1, p₂.2.1) := by
    have hf : euc4FstCLM (handleToEuc4 p₁) = euc4FstCLM (handleToEuc4 p₂) := congrArg euc4FstCLM hEq
    have hs : euc4SndCLM (handleToEuc4 p₁) = euc4SndCLM (handleToEuc4 p₂) := congrArg euc4SndCLM hEq
    have h1 (p : StandardHandle) : euc4FstCLM (handleToEuc4 p) = p.1.1 := by ext i; fin_cases i <;> rfl
    have h2 (p : StandardHandle) : euc4SndCLM (handleToEuc4 p) = p.2.1 := by ext i; fin_cases i <;> rfl
    rw [h1, h1] at hf; rw [h2, h2] at hs; exact Prod.ext hf hs
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hprod)) (Subtype.ext (congrArg Prod.snd hprod))

omit [SecondCountableTopology M] in
/-- Any global `C^∞` map `G : Euc4 → M` with bijective `fderiv` at every `handleToEuc4 p` induces
a locally injective map `p ↦ G (handleToEuc4 p)` on `StandardHandle`. -/
private lemma s31s_locally_injective_handle_of_bij
    {G : Euc4 → M} (hG_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G)
    (hG_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G (handleToEuc4 p)) ∘ G) (handleToEuc4 p)))
    (p : StandardHandle) :
    ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => G (handleToEuc4 q)) U := by
  let z₀ : Euc4 := handleToEuc4 p
  let e := chartAt Euc4 (G z₀)
  have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (G z₀) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
  have hcd : ContDiffAt ℝ ∞ (e ∘ G) z₀ := contMDiffAt_iff_contDiffAt.mp (he_at.comp z₀ (hG_cd z₀))
  let L_eq : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ G) z₀).toLinearMap (hG_bij p)).toContinuousLinearEquiv
  have hfd : HasFDerivAt (e ∘ G) (L_eq : Euc4 →L[ℝ] Euc4) z₀ := (hcd.differentiableAt (by simp)).hasFDerivAt
  let φ := hcd.toOpenPartialHomeomorph (e ∘ G) hfd (by simp)
  have hmem : z₀ ∈ φ.source := hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  refine ⟨handleToEuc4 ⁻¹' φ.source,
    s31s_handleToEuc4_continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hmem), ?_⟩
  intro q₁ hq₁ q₂ hq₂ hEq
  have heEq : φ (handleToEuc4 q₁) = φ (handleToEuc4 q₂) := congrArg e hEq
  exact s31s_handleToEuc4_injective (φ.injOn hq₁ hq₂ heEq)

/-- Free-radii pre-pairing V2 punctured dual sphere output carrying every V1/V2 field together with
`S31STwoBallSheetData` (separating heavy geometry from `η_fill` pairing transport). -/
structure S31SPuncturedSpherePreV2
    {η η_cap η_pre2 η_sep η_sixth : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M)
    (k : Qv.Q.S.κ)
    (Th : S31SSheetPairingThresh η_sixth Qv hLift S1 sep k) where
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
  ρ_punc : ℝ
  ε_punc : ℝ
  hρ_pos : 0 < ρ_punc
  hρ_lt_box : 2 * ρ_punc < r_str_box
  hε_pos : 0 < ε_punc
  hε_lt : ε_punc < 1 / 4
  hFstr_open_dom : ∃ U_ret : Set Euc4, IsOpen U_ret ∧
    euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) ⊆ U_ret ∧
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret ∧
    (∀ z ∈ U_ret, Function.Bijective (fderiv ℝ (chartAt Euc4 (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) z) ∘
      ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv)) z)) ∧
    Set.InjOn ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret
  b_punc : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')
  hb_punc_eq : ∀ q : attachingRegion,
    b_punc.map q = ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv)
      (euc2ProdToEuc4 (x_hit.1 + ρ_punc • q.1.2.1, (1 + ε_punc) • q.1.1.1))
  D_sph : SmoothCap4D b_punc
  hOpen_disj_innerShell : Disjoint
    (D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
    (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) ''
      (euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
        {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_punc})))
  hFin : D_sph.disc.doublePoints.Finite
  hFraming_sub : Set.range D_sph.disc.framing ⊆
    (Qv.Q.cornerChart k).chart.imgBall ∪ Set.range (sep.M_B1 k).disc.framing
  hFraming_disj_stage1 : ∀ l : Qv.Q.S.κ,
    Disjoint (Set.range D_sph.disc.framing) (S1.T l).stage.toThickened.thickening
  hFraming_disj_body : Disjoint (Set.range D_sph.disc.framing) Z_body
  hFraming_disj_localFill : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint (Set.range D_sph.disc.framing)
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))
  hFraming_disj_collar : ∀ l : Qv.Q.S.κ,
    Disjoint (Set.range D_sph.disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hCore_clear_capBdy : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range D_sph.disc.core)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hCore_clear_neckSlab : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range D_sph.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  hCollar_inj : Set.InjOn D_sph.disc.extMap
    {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  hCore_half_disj : Disjoint
    (D_sph.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
    (D_sph.disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc 2)‖})
  hArr_sub_cball :
    ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) ''
      (euc2ProdToEuc4 '' (Metric.closedBall x_hit.1 ρ_punc ×ˢ
        {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_punc})) ⊆
      (Qv.Q.cornerChart k).chart.imgBall
  hArr_disj_obs : Disjoint
    (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) ''
      (euc2ProdToEuc4 '' (Metric.closedBall x_hit.1 ρ_punc ×ˢ
        {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_punc})))
    (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪
      (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
      (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
      s2bLocalFillGropeUnion S1 ∪
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
  hNeck_avoid_x_hit : ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_punc →
    ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v)) ∉
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k
  TB : S31STwoBallSheetData Qv hLift S1 sep k Th D_sph

set_option maxHeartbeats 1200000 in
/-- Free-radii core assembly of `S31SPuncturedSpherePreV2` from `S31SLocRawSphere`. -/
theorem s31s_build_puncturedSpherePreV2_gen
    {η η_cap η_pre2 η_sep η_sixth : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M) (hZbody_cl : IsClosed Z_body)
    (k : Qv.Q.S.κ)
    (Raw : S31SLocRawSphere (η_sixth := η_sixth) Qv hLift S1 sep Z_body k) :
    Nonempty (S31SPuncturedSpherePreV2 Qv hLift S1 sep Z_body k Raw.Th) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  let F_str : Euc4 → M := (S1.B.base k).F (S1.ρ k) ∘ Raw.Φ_str.toEquiv
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖}
  have hBox_in_A : Metric.closedBall Raw.x_hit.1 Raw.r_str_box ⊆ A_ret := fun u hu => by
    have h1 := Raw.hBox_ret u hu; exact ⟨h1.1.le, fun j => (h1.2 j).le⟩
  have hBox_sub : euc2ProdToEuc4 ''
      (Metric.closedBall Raw.x_hit.1 Raw.r_str_box ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * Raw.ε_punc)) ⊆
      Raw.U_ret := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact Raw.hUret_sub ⟨(u, v), ⟨hBox_in_A hu, hv⟩, rfl⟩
  -- Step 1: Stereographic sphere puncture + tubular pullback + normal-matched family.
  obtain ⟨SP⟩ := s31s_exists_sphere_stereo_puncture Raw.hε_pos Raw.hε_lt Raw.hr₀_pos Raw.hr₀_lt
    Raw.hγ_cd Raw.hγ_sphere Raw.hγ_0 Raw.hγ_neck Raw.hγ_inj Raw.hγ_imm
  obtain ⟨TP⟩ := s31s_exists_tubular_pullback Raw.S_fin Raw.hReg Raw.hUret_open Raw.hFstr_cd
    Raw.hFstr_bij Raw.hFstr_inj Raw.hr_str_pos Raw.hε_pos hBox_sub Raw.hγ_cd Raw.hγ_sphere Raw.hγ_imm Raw.hγ_core_eq
  let q_σ (u : Euc 2) (hu : ‖u‖ < 1 + SP.δ_σ) : SphereS2 :=
    ⟨SP.σ u, mem_sphere_zero_iff_norm.mpr (SP.hσ_sphere u hu)⟩
  have hSfin_ext_core (u : Euc 2) (hu : ‖u‖ < 1 + SP.δ_σ) :
      Raw.S_fin.extMap (SP.σ u, 0) = Raw.S_fin.core (q_σ u hu) :=
    Raw.S_fin.extMap_eq (q_σ u hu) ⟨0, mem_closedBall_self zero_le_one⟩
  have hCore_dp_lt_half (u₁ u₂ : ClosedD2) (hne : u₁ ≠ u₂)
      (hEq : Raw.S_fin.extMap (SP.σ u₁.1, 0) = Raw.S_fin.extMap (SP.σ u₂.1, 0)) :
      ‖(u₁ : Euc 2)‖ < 1 / 2 ∧ ‖(u₂ : Euc 2)‖ < 1 / 2 := by
    have hu₁_lt : ‖u₁.1‖ < 1 + SP.δ_σ := by linarith [mem_closedBall_zero_iff.mp u₁.2, SP.hδσ_pos]
    have hu₂_lt : ‖u₂.1‖ < 1 + SP.δ_σ := by linarith [mem_closedBall_zero_iff.mp u₂.2, SP.hδσ_pos]
    have hq_ne : q_σ u₁.1 hu₁_lt ≠ q_σ u₂.1 hu₂_lt := fun hq => hne (Subtype.ext
      (SP.hσ_inj (Metric.closedBall_subset_closedBall (by linarith [SP.hδσ_pos]) u₁.2)
        (Metric.closedBall_subset_closedBall (by linarith [SP.hδσ_pos]) u₂.2) (congrArg Subtype.val hq)))
    rw [hSfin_ext_core u₁.1 hu₁_lt, hSfin_ext_core u₂.1 hu₂_lt] at hEq
    obtain ⟨⟨s₁, v₁, hv₁, hq₁⟩, ⟨s₂, v₂, hv₂, hq₂⟩⟩ := Raw.hDP_in_sheets _ _ hq_ne hEq
    have hb₁ : u₁.1 ∈ Metric.ball (SP.c_s s₁) (SP.R_s s₁) :=
      (SP.hCap_mem_iff s₁ u₁ v₁ (congrArg Subtype.val hq₁)).mp hv₁
    have hb₂ : u₂.1 ∈ Metric.ball (SP.c_s s₂) (SP.R_s s₂) :=
      (SP.hCap_mem_iff s₂ u₂ v₂ (congrArg Subtype.val hq₂)).mp hv₂
    exact ⟨mem_ball_zero_iff.mp (SP.hBall_half s₁ (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [SP.hδ_pos s₁]) hb₁))),
      mem_ball_zero_iff.mp (SP.hBall_half s₂ (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [SP.hδ_pos s₂]) hb₂)))⟩
  have hCore_half_inj : Set.InjOn (fun u : Euc 2 => Raw.S_fin.extMap (SP.σ u, 0))
      {u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := fun u₁ hu₁ u₂ hu₂ hEq => by
    by_contra hne
    have hlt := hCore_dp_lt_half ⟨u₁, mem_closedBall_zero_iff.mpr hu₁.2⟩
      ⟨u₂, mem_closedBall_zero_iff.mpr hu₂.2⟩ (fun h => hne (congrArg Subtype.val h)) hEq
    linarith [hu₁.1, hlt.1]
  obtain ⟨MF⟩ := s31s_build_normal_matched_family Raw.S_fin Raw.hReg Raw.hε_pos
    Raw.hγ_cd Raw.hγ_sphere Raw.hγ_imm TP SP hCore_half_inj
  -- Step 2: Threshold `ρ₁` keeping `{‖u‖ ≤ r₄} × ClosedD2` disjoint from compact `K_retSlab`.
  have hA_cl : IsClosed A_ret := by
    have hEq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} := by ext u; simp [A_ret]
    rw [hEq]; exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hA_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hA_cl fun u hu => mem_closedBall_zero_iff.mpr hu.1
  let K_retDom : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + Raw.ε_punc))
  have hKretDom_sub : K_retDom ⊆ Raw.U_ret := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact Raw.hUret_sub ⟨(u, v), ⟨hu, Metric.closedBall_subset_closedBall (by linarith [Raw.hε_pos]) hv⟩, rfl⟩
  let K_retSlab : Set M := F_str '' K_retDom
  have hKretSlab_cl : IsClosed K_retSlab :=
    (((hA_cpt.prod (isCompact_closedBall _ _)).image continuous_euc2ProdToEuc4).image_of_continuousOn
      (Raw.hFstr_cd.continuousOn.mono hKretDom_sub)).isClosed
  let K_in : Set Euc4 := handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ MF.r₄}
  have hKin_cpt : IsCompact K_in :=
    (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
      s31s_handleToEuc4_continuous
  have hG0_avoid_retSlab : ∀ z ∈ K_in, MF.G 0 z ∈ K_retSlabᶜ := by
    rintro _ ⟨p, hp, rfl⟩ ⟨_, ⟨⟨u, v⟩, ⟨huA, hv⟩, rfl⟩, hEq⟩
    rw [MF.hG_zero p] at hEq
    have hp1 : ‖(p.1 : Euc 2)‖ < 1 + SP.δ_σ := by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos]
    rw [hSfin_ext_core p.1.1 hp1] at hEq
    have hv_le : ‖v‖ ≤ 1 + Raw.ε_punc := mem_closedBall_zero_iff.mp hv
    have ⟨_, hσ_eq⟩ := Raw.hRet_graph_iff (q_σ p.1.1 hp1) u v huA.1 huA.2 (by linarith [Raw.hε_pos]) hEq.symm
    rcases lt_or_eq_of_le hv_le with hlt | heq
    · have hnot := (SP.hσ_range (SP.σ p.1.1) (SP.hσ_sphere p.1.1 hp1)).mp ⟨p.1.1, p.1.2, rfl⟩
      exact hnot ⟨v, mem_ball_zero_iff.mpr hlt, hσ_eq.symm⟩
    · let u_b : Euc 2 := (1 + Raw.ε_punc)⁻¹ • v
      have hub_n : ‖u_b‖ = 1 := by
        dsimp only [u_b]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [Raw.hε_pos])), heq,
          inv_mul_cancel₀ (by linarith [Raw.hε_pos])]
      have hcol := SP.hσ_collar u_b (by rw [hub_n]; linarith [SP.hδcol_pos]) (by rw [hub_n]; linarith [SP.hδσ_pos])
      rw [hub_n, SP.hγrad_1, inv_one, one_smul] at hcol
      have hub_v : (1 + Raw.ε_punc) • u_b = v := by
        dsimp only [u_b]; rw [smul_smul, mul_inv_cancel₀ (by linarith [Raw.hε_pos]), one_smul]
      rw [hub_v] at hcol
      have hp_eq : p.1.1 = u_b := SP.hσ_inj
        (Metric.closedBall_subset_closedBall (by linarith [SP.hδσ_pos]) p.1.2)
        (mem_closedBall_zero_iff.mpr (by rw [hub_n]; linarith [SP.hδσ_pos])) (hσ_eq.trans hcol.symm)
      have hp_norm : ‖(p.1 : Euc 2)‖ = 1 := by rw [hp_eq, hub_n]
      have hp_le : ‖(p.1 : Euc 2)‖ ≤ MF.r₄ := hp
      linarith [hp_le, MF.hr₄_lt1]
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_le, hρ₁_clear⟩ := s31s_exists_small_param_in_open MF.hρmax_pos hKin_cpt
    (MF.hG_joint_cont.mono (Set.prod_mono_right (Set.image_mono (Set.subset_univ _))))
    hKretSlab_cl.isOpen_compl hG0_avoid_retSlab
  -- Step 3: Threshold `ρ₂` keeping arrival cylinder inside `C.imgOpenBall ∩ Z_arr_noOwnBaseᶜ`.
  let Z_arr_noOwnBase : Set M :=
    stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪
    (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening) ∪
    (⋃ j : Fin (S1.C k).g, (S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
    s2bLocalFillGropeUnion S1 ∪
    ((⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) ∪
     (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
  have hZarr_cl : IsClosed Z_arr_noOwnBase := by
    have hFor_cl : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening) :=
      ((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
        fun l => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
    have hTor_cl : IsClosed (⋃ j : Fin (S1.C k).g, (S1.t k).torusMap j '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun j =>
        (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t k).htor_cd j).continuousOn.mono ((S1.t k).htor_dom j))).isClosed
    have hCol_cl : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
      Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
    have hMB_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) :=
      ((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed
    exact (((((Qv.Q.S.isClosed_obstacleW.union hZbody_cl).union hFor_cl).union hTor_cl).union
      hCol_cl).union (s2bLocalFillGropeUnion_isClosed S1)).union
      (hMB_cl.union (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1)
  let U_arr : Set M := (Qv.Q.cornerChart k).chart.imgOpenBall ∩ Z_arr_noOwnBaseᶜ
  have hUarr_open : IsOpen U_arr := (Qv.Q.cornerChart k).chart.isOpen_imgOpenBall.inter hZarr_cl.isOpen_compl
  let K_arr : Set (Euc 2 × Euc 2) :=
    Metric.closedBall (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) (1 + Raw.ε_punc)
  have hKarr_cpt : IsCompact K_arr := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let f_arr (q : ℝ × (Euc 2 × Euc 2)) : M := F_str (euc2ProdToEuc4 (Raw.x_hit.1 + q.1 • q.2.1, q.2.2))
  have hfarr_cont : ContinuousOn f_arr (Set.Icc 0 MF.ρ_max ×ˢ K_arr) := by
    have hmap : Continuous (fun q : ℝ × (Euc 2 × Euc 2) =>
        euc2ProdToEuc4 (Raw.x_hit.1 + q.1 • q.2.1, q.2.2)) :=
      continuous_euc2ProdToEuc4.comp
        ((continuous_const.add (continuous_fst.smul (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
    refine Raw.hFstr_cd.continuousOn.comp hmap.continuousOn ?_
    rintro ⟨ρ, w, v⟩ ⟨⟨hρ0, hρle⟩, hw, hv⟩
    apply hBox_sub; refine ⟨(Raw.x_hit.1 + ρ • w, v), ⟨?_, ?_⟩, rfl⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0]
      have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
      nlinarith only [hρ0, hρle, hw1, MF.h2ρmax_lt, MF.hρmax_pos, norm_nonneg w]
    · exact Metric.closedBall_subset_closedBall (by linarith [Raw.hε_pos]) hv
  have hfarr_0 : ∀ p ∈ K_arr, f_arr (0, p) ∈ U_arr := by
    rintro ⟨w, v⟩ ⟨_, hv⟩
    have hv_le : ‖v‖ ≤ 1 + Raw.ε_punc := mem_closedBall_zero_iff.mp hv
    have hfv : f_arr (0, (w, v)) = F_str (euc2ProdToEuc4 (Raw.x_hit.1, v)) := by
      dsimp only [f_arr]; rw [zero_smul, add_zero]
    rw [hfv]
    refine ⟨Raw.hγ_in_imgOpenBall v (by linarith [Raw.hε_pos]), ?_⟩
    have hcore : F_str (euc2ProdToEuc4 (Raw.x_hit.1, v)) =
        Raw.S_fin.core ⟨Raw.γ_punc v, mem_sphere_zero_iff_norm.mpr (Raw.hγ_sphere v (by linarith [Raw.hε_pos]))⟩ :=
      (Raw.hγ_core_eq v (by linarith [Raw.hε_pos])).symm
    rw [hcore]
    let qv : SphereS2 := ⟨Raw.γ_punc v, mem_sphere_zero_iff_norm.mpr (Raw.hγ_sphere v (by linarith [Raw.hε_pos]))⟩
    have hmem_fr : Raw.S_fin.core qv ∈ Set.range Raw.S_fin.framing := Raw.S_fin.range_core_subset ⟨qv, rfl⟩
    rintro ((((((hW | hB) | hFor) | hTor) | hCol) | hLF) | (hMB | hNS))
    · exact Set.disjoint_left.mp Raw.S_fin.disjoint_K hmem_fr hW
    · exact Set.disjoint_left.mp Raw.hFraming_disj_body hmem_fr hB
    · rcases Set.mem_iUnion.mp hFor with ⟨⟨l, hl⟩, hxl⟩
      exact Set.disjoint_left.mp (Raw.hFraming_disj_foreignStage1 l hl) hmem_fr hxl
    · rcases Set.mem_iUnion.mp hTor with ⟨j, hxj⟩
      exact Set.disjoint_left.mp (Raw.hFraming_disj_ownTori j) hmem_fr hxj
    · rcases Set.mem_iUnion.mp hCol with ⟨l, hxl⟩
      exact Set.disjoint_left.mp (Raw.hFraming_disj_collar l) hmem_fr hxl
    · have hcl := s31s_localFillGropeUnion_subset_closedBalls S1 hLF
      rcases Set.mem_iUnion.mp hcl with ⟨l, hl⟩
      rcases Set.mem_iUnion₂.mp hl with ⟨j, hj, hxlj⟩
      exact Set.disjoint_left.mp (Raw.hFraming_disj_localFill l j hj) hmem_fr hxlj
    · rcases Set.mem_iUnion.mp hMB with ⟨m, z, hzEq⟩
      obtain ⟨s, u_c, hu_c, hq_eq⟩ := Raw.hSheet_hits_only m qv z hzEq.symm
      have h2_ge : (1 / 2 : ℝ) ≤ |(swarmContractionCapParam s u_c).1 2| := by
        have huc1 : ‖(u_c : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u_c.2
        have h14 : (1 / 4 : ℝ) ≤ 1 - (3 / 4 : ℝ) * ‖(u_c : Euc 2)‖ ^ 2 := by nlinarith only [huc1, norm_nonneg (u_c : Euc 2)]
        have hrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u_c : Euc 2)‖ ^ 2) := by
          rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt h14
        change (1 / 2 : ℝ) ≤ |(if s then Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u_c : Euc 2)‖ ^ 2)
          else -Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u_c : Euc 2)‖ ^ 2))|
        cases s <;> simp only [↓reduceIte, Bool.false_eq_true, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] <;> exact hrt
      have h2_lt : |qv.1 2| < 1 / 2 := Raw.hγ_neck v (by linarith [Raw.hε_pos])
      rw [hq_eq] at h2_lt; linarith
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hxm⟩
      exact Set.disjoint_left.mp (Raw.hCore_clear_neckSlab m) ⟨qv, rfl⟩ hxm
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_le, hρ₂_arr⟩ :=
    s31s_exists_small_param_in_open MF.hρmax_pos hKarr_cpt hfarr_cont hUarr_open hfarr_0
  let ρ_punc : ℝ := min ρ₁ ρ₂
  have hρ_pos : 0 < ρ_punc := lt_min hρ₁_pos hρ₂_pos
  have hρ_le_max : ρ_punc ≤ MF.ρ_max := (min_le_left _ _).trans hρ₁_le
  have hρ_lt_box : 2 * ρ_punc < Raw.r_str_box := by linarith [MF.h2ρmax_lt]
  -- Step 4: Construct `b_punc` and `D_sph : SmoothCap4D b_punc`.
  have hG_bdy (q : attachingRegion) :
      MF.G ρ_punc (handleToEuc4 q.1) =
        F_str (euc2ProdToEuc4 (Raw.x_hit.1 + ρ_punc • q.1.2.1, (1 + Raw.ε_punc) • q.1.1.1)) := by
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hq2 : ‖(q.1.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2.2
    have hcol := MF.hG_collar_out ρ_punc hρ_pos hρ_le_max q.1.1.1 q.1.2.1
      (by rw [hq1]; linarith [MF.hr₄_lt1]) (by rw [hq1]; linarith [SP.hδσ_pos]) hq2
    rw [hq1, SP.hγrad_1, inv_one, one_smul] at hcol
    exact hcol
  have hb_map_in_Uret (q : attachingRegion) :
      euc2ProdToEuc4 (Raw.x_hit.1 + ρ_punc • q.1.2.1, (1 + Raw.ε_punc) • q.1.1.1) ∈ Raw.U_ret := by
    apply hBox_sub; refine ⟨(Raw.x_hit.1 + ρ_punc • q.1.2.1, (1 + Raw.ε_punc) • q.1.1.1), ⟨?_, ?_⟩, rfl⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le]
      have hq2 := mem_closedBall_zero_iff.mp q.1.2.2
      nlinarith only [hq2, hρ_pos, hρ_lt_box, norm_nonneg q.1.2.1]
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [Raw.hε_pos]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith [Raw.hε_pos]
  let b_punc : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') := {
    map := fun q => F_str (euc2ProdToEuc4 (Raw.x_hit.1 + ρ_punc • q.1.2.1, (1 + Raw.ε_punc) • q.1.1.1))
    isEmbedding := by
      have hcont : Continuous (fun q : attachingRegion =>
          F_str (euc2ProdToEuc4 (Raw.x_hit.1 + ρ_punc • q.1.2.1, (1 + Raw.ε_punc) • q.1.1.1))) := by
        have hEq : (fun q : attachingRegion =>
            F_str (euc2ProdToEuc4 (Raw.x_hit.1 + ρ_punc • q.1.2.1, (1 + Raw.ε_punc) • q.1.1.1))) =
            fun q => MF.G ρ_punc (handleToEuc4 q.1) := funext fun q => (hG_bdy q).symm
        rw [hEq]
        exact (MF.hG_cd ρ_punc hρ_pos hρ_le_max).continuous.comp
          (s31s_handleToEuc4_continuous.comp continuous_subtype_val)
      refine (hcont.isClosedEmbedding fun q₁ q₂ hEq => ?_).isEmbedding
      have h4 := Raw.hFstr_inj (hb_map_in_Uret q₁) (hb_map_in_Uret q₂) hEq
      have h1 (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by ext i; fin_cases i <;> rfl
      have h2 (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by ext i; fin_cases i <;> rfl
      have hf := congrArg euc4FstCLM h4; rw [h1, h1] at hf
      have hs := congrArg euc4SndCLM h4; rw [h2, h2] at hs
      have hw : q₁.1.2.1 = q₂.1.2.1 := smul_right_injective (Euc 2) hρ_pos.ne' (add_left_cancel hf)
      have hu : q₁.1.1.1 = q₂.1.1.1 := smul_right_injective (Euc 2) (by linarith [Raw.hε_pos]) hs
      exact Subtype.ext (Prod.ext (Subtype.ext hu) (Subtype.ext hw))
    disjoint_obstacle := by
      rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩
      dsimp only; rw [← hG_bdy q]
      exact Set.disjoint_left.mp Raw.S_fin.disjoint_K (MF.hG_in_Sfin_framing ρ_punc hρ_pos hρ_le_max q.1) }
  have hOpen_avoid_retSlab : Disjoint
      ((fun p : StandardHandle => MF.G ρ_punc (handleToEuc4 p)) '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      K_retSlab := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hmem
    by_cases hle : ‖(p.1 : Euc 2)‖ ≤ MF.r₄
    · exact hρ₁_clear ρ_punc hρ_pos.le (min_le_left _ _) (handleToEuc4 p) ⟨p, hle, rfl⟩ hmem
    · push Not at hle
      have hp1_lt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp_open
      have hp2_le : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      change MF.G ρ_punc (euc2ProdToEuc4 (p.1.1, p.2.1)) ∈ K_retSlab at hmem
      rw [MF.hG_collar_out ρ_punc hρ_pos hρ_le_max p.1.1 p.2.1 hle.le (by linarith [SP.hδσ_pos]) hp2_le] at hmem
      rcases hmem with ⟨_, ⟨⟨u, v⟩, ⟨huA, hv⟩, rfl⟩, hEq⟩
      have hgt : 1 + Raw.ε_punc < SP.γ_rad ‖(p.1 : Euc 2)‖ := by
        rw [← SP.hγrad_1]
        exact SP.hγrad_strictAnti ⟨by linarith [MF.hr₄_lo], by linarith [SP.hδσ_pos]⟩
          ⟨by linarith [SP.hδcol_pos], by linarith [SP.hδσ_pos]⟩ hp1_lt
      have hlt2 : SP.γ_rad ‖(p.1 : Euc 2)‖ < 1 + 2 * Raw.ε_punc := by
        linarith [(SP.hγrad_bounds ‖(p.1 : Euc 2)‖ (by linarith [MF.hr₄_lo]) hp1_lt.le).2, Raw.hε_pos]
      have hvn : ‖SP.γ_rad ‖(p.1 : Euc 2)‖ • (‖(p.1 : Euc 2)‖⁻¹ • p.1.1)‖ = SP.γ_rad ‖(p.1 : Euc 2)‖ := by
        have hp0 : 0 < ‖(p.1 : Euc 2)‖ := by linarith [MF.hr₄_lo, SP.hδcol_lt]
        rw [norm_smul, Real.norm_of_nonneg (by linarith [Raw.hε_pos]), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hp0.le), inv_mul_cancel₀ hp0.ne', mul_one]
      have hz_in : euc2ProdToEuc4 (Raw.x_hit.1 + ρ_punc • p.2.1,
          SP.γ_rad ‖(p.1 : Euc 2)‖ • (‖(p.1 : Euc 2)‖⁻¹ • p.1.1)) ∈ Raw.U_ret := by
        apply hBox_sub; refine ⟨_, ⟨?_, mem_closedBall_zero_iff.mpr (by rw [hvn]; exact hlt2.le)⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le]
        nlinarith only [hp2_le, hρ_pos, hρ_lt_box, norm_nonneg p.2.1]
      have h4 := Raw.hFstr_inj (hKretDom_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩) hz_in hEq
      have hs : v = SP.γ_rad ‖(p.1 : Euc 2)‖ • (‖(p.1 : Euc 2)‖⁻¹ • p.1.1) := by
        have h2 (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by ext i; fin_cases i <;> rfl
        have := congrArg euc4SndCLM h4; rwa [h2, h2] at this
      have hnv : ‖v‖ = SP.γ_rad ‖(p.1 : Euc 2)‖ := by rw [hs, hvn]
      linarith [mem_closedBall_zero_iff.mp hv]
  let D_sph : SmoothCap4D b_punc := {
    disc := {
      framing := ⟨fun p => MF.G ρ_punc (handleToEuc4 p),
        (MF.hG_cd ρ_punc hρ_pos hρ_le_max).continuous.comp s31s_handleToEuc4_continuous⟩
      agrees_boundary := fun q => hG_bdy q
      disjoint_K := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ =>
        hp ▸ Set.disjoint_left.mp Raw.S_fin.disjoint_K (MF.hG_in_Sfin_framing ρ_punc hρ_pos hρ_le_max p)
      locally_injective := s31s_locally_injective_handle_of_bij
        (MF.hG_cd ρ_punc hρ_pos hρ_le_max) (MF.hG_bij ρ_punc hρ_pos hρ_le_max)
      extMap := MF.G ρ_punc
      contMDiff_extMap := MF.hG_cd ρ_punc hρ_pos hρ_le_max
      extMap_eq := fun _ => rfl }
    bij_fderiv := MF.hG_bij ρ_punc hρ_pos hρ_le_max
    open_disj_bdy := hOpen_avoid_retSlab.mono_right (by
      rintro _ ⟨q, rfl⟩
      refine ⟨_, ⟨(Raw.x_hit.1 + ρ_punc • q.1.2.1, (1 + Raw.ε_punc) • q.1.1.1), ⟨hBox_in_A ?_, ?_⟩, rfl⟩, rfl⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le]
        have hq2 := mem_closedBall_zero_iff.mp q.1.2.2
        nlinarith only [hq2, hρ_pos, hρ_lt_box, norm_nonneg q.1.2.1]
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [Raw.hε_pos]),
          mem_sphere_zero_iff_norm.mp q.2, mul_one]) }
  -- Step 5: Core formula, `hFin`, `hFraming_*`, `hCore_*`, V2 fields, and `S31STwoBallSheetData`.
  have hDsph_core (u : ClosedD2) :
      D_sph.disc.core u = Raw.S_fin.extMap (SP.σ u.1, 0) :=
    MF.hG_core ρ_punc hρ_pos hρ_le_max u.1 (by linarith [mem_closedBall_zero_iff.mp u.2, SP.hδσ_pos])
  have hDsph_range_sub : Set.range D_sph.disc.framing ⊆ Set.range Raw.S_fin.framing := by
    rintro _ ⟨p, rfl⟩; exact MF.hG_in_Sfin_framing ρ_punc hρ_pos hρ_le_max p
  have hDsph_core_sub : Set.range D_sph.disc.core ⊆ Set.range Raw.S_fin.core := by
    rintro _ ⟨u, rfl⟩
    have hu_lt : ‖u.1‖ < 1 + SP.δ_σ := by linarith [mem_closedBall_zero_iff.mp u.2, SP.hδσ_pos]
    exact ⟨q_σ u.1 hu_lt, (hDsph_core u).trans (hSfin_ext_core u.1 hu_lt) |>.symm⟩
  have hFraming_disj_ownRet : Disjoint (Set.range D_sph.disc.framing) (S1.B.swarmRetainedBase S1.ρ k) := by
    rw [← Raw.hFstr_ret_img, Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨_, ⟨⟨u, v⟩, ⟨huA, hv1⟩, rfl⟩, hEq⟩
    by_cases hle : ‖(p.1 : Euc 2)‖ ≤ MF.r₄
    · exact hρ₁_clear ρ_punc hρ_pos.le (min_le_left _ _) (handleToEuc4 p) ⟨p, hle, rfl⟩
        ⟨_, ⟨(u, v), ⟨huA, Metric.closedBall_subset_closedBall (by linarith [Raw.hε_pos]) hv1⟩, rfl⟩, hEq⟩
    · push Not at hle
      have hp1_le : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
      have hp2_le : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      have hcol := MF.hG_collar_out ρ_punc hρ_pos hρ_le_max p.1.1 p.2.1 hle.le (by linarith [SP.hδσ_pos]) hp2_le
      change MF.G ρ_punc (handleToEuc4 p) = _ at hcol
      change _ = MF.G ρ_punc (handleToEuc4 p) at hEq
      rw [hcol] at hEq
      have hbd := SP.hγrad_bounds ‖(p.1 : Euc 2)‖ (by linarith [MF.hr₄_lo]) hp1_le
      have hvn : ‖SP.γ_rad ‖(p.1 : Euc 2)‖ • (‖(p.1 : Euc 2)‖⁻¹ • p.1.1)‖ = SP.γ_rad ‖(p.1 : Euc 2)‖ := by
        have hp0 : 0 < ‖(p.1 : Euc 2)‖ := by linarith [MF.hr₄_lo, SP.hδcol_lt]
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hbd.1, Raw.hε_pos]), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hp0.le), inv_mul_cancel₀ hp0.ne', mul_one]
      have hz_in : euc2ProdToEuc4 (Raw.x_hit.1 + ρ_punc • p.2.1,
          SP.γ_rad ‖(p.1 : Euc 2)‖ • (‖(p.1 : Euc 2)‖⁻¹ • p.1.1)) ∈ Raw.U_ret := by
        apply hBox_sub; refine ⟨_, ⟨?_, mem_closedBall_zero_iff.mpr (by rw [hvn]; linarith [hbd.2, Raw.hε_pos])⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le]
        nlinarith only [hp2_le, hρ_pos, hρ_lt_box, norm_nonneg p.2.1]
      have h4 := Raw.hFstr_inj (Raw.hUret_sub ⟨(u, v), ⟨huA, Metric.closedBall_subset_closedBall (by linarith [Raw.hε_pos]) hv1⟩, rfl⟩)
        hz_in hEq
      have h2 (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by ext i; fin_cases i <;> rfl
      have hs : v = SP.γ_rad ‖(p.1 : Euc 2)‖ • (‖(p.1 : Euc 2)‖⁻¹ • p.1.1) := by
        have := congrArg euc4SndCLM h4; rwa [h2, h2] at this
      have hnv : ‖v‖ = SP.γ_rad ‖(p.1 : Euc 2)‖ := by rw [hs, hvn]
      linarith [mem_closedBall_zero_iff.mp hv1, hbd.1, Raw.hε_pos]
  have hFraming_disj_stage1 : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range D_sph.disc.framing) (S1.T l).stage.toThickened.thickening := fun l => by
    by_cases hlk : l = k
    · subst hlk; rw [S1.stage1_thickening_eq l]
      exact hFraming_disj_ownRet.union_right (Set.disjoint_iUnion_right.mpr fun j =>
        (Raw.hFraming_disj_ownTori j).mono_left hDsph_range_sub)
    · exact (Raw.hFraming_disj_foreignStage1 l hlk).mono_left hDsph_range_sub
  have hFin : D_sph.disc.doublePoints.Finite := by
    let ι_dp : ClosedD2 × ClosedD2 → SphereS2 × SphereS2 := fun p =>
      (q_σ p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos]),
       q_σ p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.2.2, SP.hδσ_pos]))
    have hι_inj : Function.Injective ι_dp := fun a b h => Prod.ext
      (Subtype.ext (SP.hσ_inj (Metric.closedBall_subset_closedBall (by linarith [SP.hδσ_pos]) a.1.2)
        (Metric.closedBall_subset_closedBall (by linarith [SP.hδσ_pos]) b.1.2) (congrArg (fun x => x.1.1) h)))
      (Subtype.ext (SP.hσ_inj (Metric.closedBall_subset_closedBall (by linarith [SP.hδσ_pos]) a.2.2)
        (Metric.closedBall_subset_closedBall (by linarith [SP.hδσ_pos]) b.2.2) (congrArg (fun x => x.2.1) h)))
    refine (Raw.hFinDP.preimage hι_inj.injOn).subset fun p hp => ?_
    refine ⟨fun hEq => hp.1 (Subtype.ext (SP.hσ_inj
      (Metric.closedBall_subset_closedBall (by linarith [SP.hδσ_pos]) p.1.2)
      (Metric.closedBall_subset_closedBall (by linarith [SP.hδσ_pos]) p.2.2) (congrArg Subtype.val hEq))), ?_⟩
    have h1 := hp.2
    rw [hDsph_core p.1, hDsph_core p.2,
      hSfin_ext_core p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos]),
      hSfin_ext_core p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.2.2, SP.hδσ_pos])] at h1
    exact h1
  have hArr_mem : ∀ u v : Euc 2, u ∈ Metric.closedBall Raw.x_hit.1 ρ_punc → ‖v‖ ≤ 1 + Raw.ε_punc →
      F_str (euc2ProdToEuc4 (u, v)) ∈ U_arr := fun u v hu hv => by
    let w : Euc 2 := ρ_punc⁻¹ • (u - Raw.x_hit.1)
    have hw1 : ‖w‖ ≤ 1 := by
      dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
      have hd : ‖u - Raw.x_hit.1‖ ≤ ρ_punc := by rwa [Metric.mem_closedBall, dist_eq_norm] at hu
      rw [inv_mul_le_iff₀ hρ_pos]; linarith
    have hu_eq : Raw.x_hit.1 + ρ_punc • w = u := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul, add_sub_cancel]
    have hmem := hρ₂_arr ρ_punc hρ_pos.le (min_le_right _ _) (w, v)
      ⟨mem_closedBall_zero_iff.mpr hw1, mem_closedBall_zero_iff.mpr hv⟩
    dsimp only [f_arr] at hmem; rwa [hu_eq] at hmem
  have hArr_disj_obs : Disjoint
      (F_str '' (euc2ProdToEuc4 '' (Metric.closedBall Raw.x_hit.1 ρ_punc ×ˢ
        {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + Raw.ε_punc})))
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
        s2bLocalFillGropeUnion S1 ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv_lo, hv_hi⟩, rfl⟩, rfl⟩ hobs
    have hnot := (hArr_mem u v hu hv_hi).2
    rcases hobs with (((((hW | hB) | hS1) | hCol) | hLF) | hDC)
    · exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hW))))))
    · exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hB))))))
    · rcases Set.mem_iUnion.mp hS1 with ⟨l, hxl⟩
      by_cases hlk : l = k
      · subst hlk; rw [S1.stage1_thickening_eq l] at hxl
        rcases hxl with hRet | hTor
        · rw [← Raw.hFstr_ret_img] at hRet
          rcases hRet with ⟨_, ⟨⟨u', v'⟩, ⟨hu'A, hv'1⟩, rfl⟩, hEq⟩
          have hu_in : u ∈ Metric.closedBall Raw.x_hit.1 Raw.r_str_box :=
            Metric.closedBall_subset_closedBall (by linarith [hρ_lt_box]) hu
          have h4 := Raw.hFstr_inj (Raw.hUret_sub ⟨(u', v'), ⟨hu'A, Metric.closedBall_subset_closedBall (by linarith [Raw.hε_pos]) hv'1⟩, rfl⟩)
            (hBox_sub ⟨(u, v), ⟨hu_in, mem_closedBall_zero_iff.mpr (by linarith [Raw.hε_pos])⟩, rfl⟩) hEq
          have h2 (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by ext i; fin_cases i <;> rfl
          have hs : v' = v := by have := congrArg euc4SndCLM h4; rwa [h2, h2] at this
          linarith [mem_closedBall_zero_iff.mp hv'1, hs ▸ hv_lo]
        · exact hnot (Or.inl (Or.inl (Or.inl (Or.inr hTor))))
      · exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlk⟩, hxl⟩))))))
    · exact hnot (Or.inl (Or.inl (Or.inr hCol)))
    · exact hnot (Or.inl (Or.inr hLF))
    · rcases Set.mem_iUnion.mp hDC with ⟨m, hxm⟩
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hxm
      rcases hxm with hNS | ⟨u_c, _, hu_eq⟩
      · exact hnot (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, hNS⟩)))
      · exact hnot (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨m, ⟨u_c, hu_eq⟩⟩)))
  -- Step 6: Build `S31STwoBallSheetData`.
  have hBall_eq (s : Bool) (z : Euc 2) (hz : z ∈ Metric.closedBall (SP.c_s s) (SP.R_s s)) :
      MF.G ρ_punc (euc2ProdToEuc4 (z, 0)) = (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (SP.φ_s s z, (Raw.o_s s).1)) := by
    have hz_half : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp (SP.hBall_half s
      (Metric.closedBall_subset_closedBall (by linarith [SP.hδ_pos s]) hz))
    have hz_open : z ∈ Metric.ball (SP.c_s s) (SP.R_s s + SP.δ_s s) :=
      Metric.closedBall_subset_ball (by linarith [SP.hδ_pos s]) hz
    have hφ_le : ‖SP.φ_s s z‖ ≤ 1 / 2 - Raw.r₀ := mem_closedBall_zero_iff.mp (SP.hφ_image s ▸ ⟨z, hz, rfl⟩)
    rw [MF.hG_core ρ_punc hρ_pos hρ_le_max z (by linarith [SP.hδσ_pos]),
      hSfin_ext_core z (by linarith [SP.hδσ_pos])]
    have hq_eq : q_σ z (by linarith [SP.hδσ_pos]) =
        swarmContractionCapParam s ⟨SP.φ_s s z, mem_closedBall_zero_iff.mpr (SP.hφ_le1 s z hz_open)⟩ :=
      Subtype.ext (SP.hCap_eq s z hz_open)
    rw [hq_eq]
    exact Raw.hSheet_core_eq s ⟨SP.φ_s s z, mem_closedBall_zero_iff.mpr (SP.hφ_le1 s z hz_open)⟩ hφ_le
  let TB : S31STwoBallSheetData Qv hLift S1 sep k Raw.Th D_sph := {
    r₀ := Raw.r₀, hr₀_pos := Raw.hr₀_pos, hr₀_le := Raw.hr₀_le
    o_s := Raw.o_s, ho_pos := Raw.ho_pos, ho_lt := Raw.ho_lt
    c_s := SP.c_s, R_s := SP.R_s, hR_pos := SP.hR_pos
    hBall_half := fun s => (Metric.closedBall_subset_closedBall (by linarith [SP.hδ_pos s])).trans (SP.hBall_half s)
    hBalls_disj := SP.hBalls_disj
    φ_s := SP.φ_s, δ_s := SP.δ_s, hδ_pos := SP.hδ_pos
    hφ_cd := fun s => (SP.hφ_cd s).contDiffOn
    hφ_bij := SP.hφ_bij, hφ_inj := SP.hφ_inj
    hφ_image := SP.hφ_image, hφ_image_open := SP.hφ_image_open
    hAgree_ball := fun s z hz => hBall_eq s z hz
    hAgree_germ := fun s z hz => by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx
      exact hBall_eq s x (Metric.ball_subset_closedBall hx)
    hHits_in_balls := fun m z v hEq => by
      have hz_lt : ‖z.1‖ < 1 + SP.δ_σ := by linarith [mem_closedBall_zero_iff.mp z.2, SP.hδσ_pos]
      rw [hDsph_core z, hSfin_ext_core z.1 hz_lt] at hEq
      obtain ⟨s, u_c, hu_c, hq_eq⟩ := Raw.hSheet_hits_only m (q_σ z.1 hz_lt) v hEq
      have hb := (SP.hCap_mem_iff s z u_c (congrArg Subtype.val hq_eq)).mp hu_c
      cases s; exact Or.inr hb; exact Or.inl hb
    hSheet_clear_obs := fun s => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hobs
      have hEq : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (Raw.o_s s) u =
          Raw.S_fin.core (swarmContractionCapParam s u) := by
        rw [Raw.hSheet_core_eq s u hu]
        change (sep.M_B1 k).disc.framing (u, Raw.o_s s) = (sep.M_B1 k).disc.extMap (handleToEuc4 (u, Raw.o_s s))
        exact ((sep.M_B1 k).disc.extMap_eq (u, Raw.o_s s)).symm
      rw [hEq] at hobs
      have hmem_fr : Raw.S_fin.core (swarmContractionCapParam s u) ∈ Set.range Raw.S_fin.framing :=
        Raw.S_fin.range_core_subset ⟨_, rfl⟩
      rcases hobs with (((hW | hCol) | hBdy) | hNS)
      · exact Set.disjoint_left.mp Raw.S_fin.disjoint_K hmem_fr hW
      · rcases Set.mem_iUnion.mp hCol with ⟨m, p, _, hp_eq⟩
        exact Set.disjoint_left.mp (Raw.hFraming_disj_collar m) hmem_fr ⟨p, hp_eq⟩
      · rcases Set.mem_iUnion.mp hBdy with ⟨m, hm⟩
        exact Set.disjoint_left.mp (Raw.hCore_clear_capBdy m) ⟨_, rfl⟩ hm
      · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
        exact Set.disjoint_left.mp (Raw.hCore_clear_neckSlab m) ⟨_, rfl⟩ hm }
  exact ⟨{
    x_hit := Raw.x_hit, hx_inner := Raw.hx_inner, hx_ret := Raw.hx_ret
    Φ_str := Raw.Φ_str, hΦ_snd := Raw.hΦ_snd
    r_str_box := Raw.r_str_box, hr_str_pos := Raw.hr_str_pos
    hΦ_fix_out := Raw.hΦ_fix_out, hBox_ret := Raw.hBox_ret
    ρ_punc := ρ_punc, ε_punc := Raw.ε_punc
    hρ_pos := hρ_pos, hρ_lt_box := hρ_lt_box, hε_pos := Raw.hε_pos, hε_lt := Raw.hε_lt
    hFstr_open_dom := ⟨Raw.U_ret, Raw.hUret_open, Raw.hUret_sub, Raw.hFstr_cd, Raw.hFstr_bij, Raw.hFstr_inj⟩
    b_punc := b_punc, hb_punc_eq := fun _ => rfl, D_sph := D_sph
    hOpen_disj_innerShell := hOpen_avoid_retSlab.mono_right (by
      rintro _ ⟨_, ⟨⟨u, v⟩, ⟨huA, _, hv_hi⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨(u, v), ⟨huA, mem_closedBall_zero_iff.mpr hv_hi⟩, rfl⟩, rfl⟩)
    hFin := hFin
    hFraming_sub := hDsph_range_sub.trans Raw.hFraming_sub
    hFraming_disj_stage1 := hFraming_disj_stage1
    hFraming_disj_body := Raw.hFraming_disj_body.mono_left hDsph_range_sub
    hFraming_disj_localFill := fun l j hj => (Raw.hFraming_disj_localFill l j hj).mono_left hDsph_range_sub
    hFraming_disj_collar := fun l => (Raw.hFraming_disj_collar l).mono_left hDsph_range_sub
    hCore_clear_capBdy := fun m => (Raw.hCore_clear_capBdy m).mono_left hDsph_core_sub
    hCore_clear_neckSlab := fun m => (Raw.hCore_clear_neckSlab m).mono_left hDsph_core_sub
    hCollar_inj := MF.hG_collar_inj ρ_punc hρ_pos hρ_le_max
    hCore_half_disj := by
      rw [Set.disjoint_left]; rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
      have h1 : ‖(u₁ : Euc 2)‖ < 1 / 2 := hu₁
      have h2 : 1 / 2 ≤ ‖(u₂ : Euc 2)‖ := hu₂
      have hne : u₁ ≠ u₂ := fun h => by subst h; linarith [h1, h2]
      rw [hDsph_core u₁, hDsph_core u₂] at hEq
      linarith [(hCore_dp_lt_half u₁ u₂ hne hEq.symm).2, h2]
    hArr_sub_cball := by
      rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, _, hv_hi⟩, rfl⟩, rfl⟩
      exact (Qv.Q.cornerChart k).chart.imgOpenBall_subset_imgBall (hArr_mem u v hu hv_hi).1
    hArr_disj_obs := hArr_disj_obs
    hNeck_avoid_x_hit := fun v hv hmem => by
      have h1 := Raw.hγ_core_eq v (by linarith [Raw.hε_pos])
      exact Set.disjoint_left.mp (Raw.hCore_clear_neckSlab k) ⟨_, h1⟩ hmem
    TB := TB }⟩

/-- **Unconditional Punctured Dual Sphere V2 Builder (`s31s_build_puncturedDualSphereV2`)**:
Assembles `S31CSub25PuncturedDualSphereV2` with `extra05_r1CapRadius η_fill` pairings via
`s31s_build_locRawSphere`, `s31s_build_puncturedSpherePreV2_gen`, and `s31s_twoBall_pairing_transport`. -/
theorem s31s_build_puncturedDualSphereV2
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
    Nonempty (S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k) := by
  obtain ⟨Raw⟩ := s31s_build_locRawSphere η_fill Qv hLift hFull outCaps ownProbe S1 hS1_own hRetNS
    sep Z_body hZbody_cl hBody_clear_exact k
  obtain ⟨Pre⟩ := s31s_build_puncturedSpherePreV2_gen Qv hLift S1 sep Z_body hZbody_cl k Raw
  obtain ⟨hHit_inner, hHit_transv, hPair⟩ :=
    s31s_twoBall_pairing_transport η_fill Qv hLift S1 sep k Raw.Th Pre.D_sph Pre.TB
  exact ⟨{
    x_hit := Pre.x_hit, hx_inner := Pre.hx_inner, hx_ret := Pre.hx_ret
    Φ_str := Pre.Φ_str, hΦ_snd := Pre.hΦ_snd
    r_str_box := Pre.r_str_box, hr_str_pos := Pre.hr_str_pos
    hΦ_fix_out := Pre.hΦ_fix_out, hBox_ret := Pre.hBox_ret
    ρ_punc := Pre.ρ_punc, ε_punc := Pre.ε_punc
    hρ_pos := Pre.hρ_pos, hρ_lt_box := Pre.hρ_lt_box, hε_pos := Pre.hε_pos, hε_lt := Pre.hε_lt
    hFstr_open_dom := Pre.hFstr_open_dom
    b_punc := Pre.b_punc, hb_punc_eq := Pre.hb_punc_eq, D_sph := Pre.D_sph
    hOpen_disj_innerShell := Pre.hOpen_disj_innerShell
    hFin := Pre.hFin
    hFraming_sub := Pre.hFraming_sub
    hFraming_disj_stage1 := Pre.hFraming_disj_stage1
    hFraming_disj_body := Pre.hFraming_disj_body
    hFraming_disj_localFill := Pre.hFraming_disj_localFill
    hFraming_disj_collar := Pre.hFraming_disj_collar
    hCore_clear_capBdy := Pre.hCore_clear_capBdy
    hCore_clear_neckSlab := Pre.hCore_clear_neckSlab
    hHit_inner := hHit_inner, hHit_transv := hHit_transv, hPair := hPair
    hCollar_inj := Pre.hCollar_inj
    hCore_half_disj := Pre.hCore_half_disj
    hArr_sub_cball := Pre.hArr_sub_cball
    hArr_disj_obs := Pre.hArr_disj_obs
    hNeck_avoid_x_hit := Pre.hNeck_avoid_x_hit }⟩

end S31SPuncturedDualSphere

#print axioms s31s_build_puncturedSpherePreV2_gen
#print axioms s31s_build_puncturedDualSphereV2

end Poincare4DModern.Core
