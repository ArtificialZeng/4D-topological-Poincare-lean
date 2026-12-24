import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08A_DonorRadialCollarCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_02_TopCapTransferAndAssembler4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferReservedRim4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `Sub25BInj_08B`: Frozen-V3 Stage-2 Top Caps on Thinned Reserved Prop. 16.2 Parallel Donors

Instantiates `Sub25BInj_08A`'s exact-inner radial-collar cap extension on the actual thinned
BKKPR Ch. 16 Prop. 16.2 (Fig. 16.12) parallel donor copies `F := T.torusMap ∘ torusNormalScale (1/2)`
(whose body `D_thin = F '' modelPuncturedTorus4D` is 100% disjoint from `v0AllCapBdy Qv`, resolving
the full-width `b_B` seam obstruction):

1. **`sub25BInj_sameOffset_inner_thresh` & `sub25BInj_compact_offset_clear_closed`**:
   Reusable compactness thresholds for normal-offset inner double-point localization and closed
   obstacle clearance.
2. **`sub25BInj_donor_topCap_v3_transport_of_parSubCap`**:
   Transports every frozen `V0Round1WitnessV3` top-cap invariant across
   `sub25BInj_donor_extendCapByRadialCollar_exactInner` with **ZERO radius loss**:
   - `hTop_small`: `HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C_ext.disc.framing)`,
   - `hTop_inner_clear_capBdy`: inner core `{‖u‖ < 1/2}` disjoint from `v0AllCapBdy Qv`,
   - `hTop_clear_neckSlab`: full core disjoint from every `swarmRound2ModelExactNeckAndSlab Qv m`,
   - `hTop_hit_inner`, `hTop_hit_transv`, and `SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)`
     against every `sep.M_B1 m` (exact inner identity ⇒ verbatim signs & `whitneySegLoop`!),
   - open framing disjoint from both the thinned donor body `D_thin` and any closed obstacle `Z_ext`
     (such as `⋃ k, (S1.T k).stage.toThickened.thickening` + foreign reserved donors),
   - exact `C_ext.disc.doublePoints.Finite` (while allowing mutual Stage-2 top-cap hits per Prop. 16.2).

See `Sub25BInj_08C_BothSidesReservedDonorCaps4D.lean` for the both-sides (`CA_ext, CB_ext`)
instantiation on `(sep.M_A1 l).swarmParSubCap` and `(sep.M_B1 l).swarmParSubCap` plus the
post-`sep`-compatible shrinking pre-Stage-1 donor reserve.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section DonorTopCapsV3

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

local notation "Kobs" => stage3WhitneyObstacle P Qv.Q.S.F'

omit [SecondCountableTopology M] in
/-- Helper: if all self-double points of `C` lie in `{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`, then all
sufficiently small offsets keep every off-diagonal `C.framing (u, w) = C.framing (v, w)` in
`{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}` (compactness + `disc_framing_uniform_local_inj_v3`). -/
lemma sub25BInj_sameOffset_inner_thresh
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁} (C : SmoothCap4D b₁)
    (hInner : ∀ u v : ClosedD2, u ≠ v → C.disc.core u = C.disc.core v →
      ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (w : ClosedD2), ‖(w : Euc2)‖ < ε → ∀ u v : ClosedD2, u ≠ v →
        C.disc.framing (u, w) = C.disc.framing (v, w) →
          ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2 := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  obtain ⟨δ_inj, ε_inj, hδ_pos, hε_pos, hε_le, hinj⟩ := disc_framing_uniform_local_inj_v3 C.disc
  let K_out : Set (ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc2) - (p.2 : Euc2)‖ ∧
      ((1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ ∨ (1 / 2 : ℝ) ≤ ‖(p.2 : Euc2)‖)}
  have hK_cpt : IsCompact K_out :=
    ((isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm).inter
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).union
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm))).isCompact
  have hdisj : ∀ p ∈ K_out, C.disc.core p.1 ≠ C.disc.core p.2 := fun p hp hEq => by
    have hne : p.1 ≠ p.2 := fun h => by
      have : ‖(p.1 : Euc2) - (p.2 : Euc2)‖ = 0 := by rw [h, sub_self, norm_zero]
      linarith [hp.1]
    obtain ⟨h1, h2⟩ := hInner p.1 p.2 hne hEq
    rcases hp.2 with h | h <;> linarith
  have hFar : ∃ ε_far : ℝ, 0 < ε_far ∧ ε_far ≤ 1 / 4 ∧
      ∀ (w : ClosedD2), ‖(w : Euc2)‖ < ε_far → ∀ p ∈ K_out, C.disc.framing (p.1, w) ≠ C.disc.framing (p.2, w) := by
    by_cases hne : K_out.Nonempty
    · let f : ClosedD2 × ClosedD2 → ℝ := fun p => dist (C.disc.core p.1) (C.disc.core p.2)
      obtain ⟨p₀, hp₀, hmin⟩ := hK_cpt.exists_isMinOn hne
        ((C.disc.core.continuous.comp continuous_fst).dist (C.disc.core.continuous.comp continuous_snd)).continuousOn
      have hd0 : 0 < f p₀ := dist_pos.mpr (hdisj p₀ hp₀)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous C.disc.framing.continuous) (f p₀ / 3) (by positivity)
      refine ⟨min δ (1 / 4), lt_min hδ0 (by norm_num), min_le_right _ _, fun w hw p hp hEq => ?_⟩
      let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      have hclose (q : ClosedD2) : dist (C.disc.framing (q, w)) (C.disc.core q) < f p₀ / 3 := by
        apply hδ; rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        change dist w.1 0 < δ; rw [dist_zero_right]; exact hw.trans_le (min_le_left _ _)
      have h1 := hclose p.1; have h2 := hclose p.2
      rw [hEq, dist_comm] at h1
      have htri := dist_triangle (C.disc.core p.1) (C.disc.framing (p.2, w)) (C.disc.core p.2)
      have hle : f p₀ ≤ dist (C.disc.core p.1) (C.disc.core p.2) := hmin hp
      linarith
    · exact ⟨1 / 4, by norm_num, le_rfl, fun _ _ p hp _ => hne ⟨p, hp⟩⟩
  obtain ⟨ε_far, hεf0, _, hfar⟩ := hFar
  refine ⟨min ε_inj ε_far, lt_min hε_pos hεf0, (min_le_left _ _).trans hε_le, fun w hw u v hne hEq => ?_⟩
  have hge : δ_inj ≤ ‖(u : Euc2) - (v : Euc2)‖ := by
    by_contra hlt
    have hEq' : C.disc.extMap (euc2ProdToEuc4 (u.1, w.1)) = C.disc.extMap (euc2ProdToEuc4 (v.1, w.1)) := by
      change C.disc.extMap (handleToEuc4 (u, w)) = C.disc.extMap (handleToEuc4 (v, w))
      rw [C.disc.extMap_eq (u, w), C.disc.extMap_eq (v, w)]; exact hEq
    exact hinj u v w.1 w.1 (not_le.mp hlt) (hw.trans_le (min_le_left _ _))
      (hw.trans_le (min_le_left _ _)) (Or.inl hne) hEq'
  by_contra hnot
  have hmem : (u, v) ∈ K_out := ⟨hge, by
    by_cases h1 : (1 / 2 : ℝ) ≤ ‖(u : Euc2)‖
    · exact Or.inl h1
    · right; by_contra h2; exact hnot ⟨not_le.mp h1, not_le.mp h2⟩⟩
  exact hfar w (hw.trans_le (min_le_right _ _)) (u, v) hmem hEq

omit [SecondCountableTopology M] in
/-- Helper: compactness threshold for normal-offset framing clearance from any closed set `Z_cl`
disjoint from `C.disc.core '' S_cpt`. -/
lemma sub25BInj_compact_offset_clear_closed
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁} (C : SmoothCap4D b₁)
    {S_cpt : Set ClosedD2} (hS_cpt : IsCompact S_cpt)
    {Z_cl : Set M} (hZ_cl : IsClosed Z_cl)
    (hdisj : Disjoint (C.disc.core '' S_cpt) Z_cl) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u : ClosedD2), u ∈ S_cpt → ∀ (w : ClosedD2), ‖(w : Euc2)‖ < δ →
      C.disc.framing (u, w) ∉ Z_cl := by
  let K0 : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, (0 : Euc2))) '' S_cpt
  have hK0_cpt : IsCompact K0 := hS_cpt.image
    (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const))
  have hK0_sub : K0 ⊆ C.disc.extMap ⁻¹' Z_clᶜ := by
    rintro _ ⟨u, hu, rfl⟩ hz
    change C.disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ Z_cl at hz
    rw [C.disc.extMap_eq] at hz
    exact disjoint_left.mp hdisj ⟨u, hu, rfl⟩ hz
  obtain ⟨δ, hδ0, hδ⟩ := hK0_cpt.exists_thickening_subset_open
    (hZ_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hK0_sub
  refine ⟨δ, hδ0, fun u hu w hw hz => ?_⟩
  rw [← C.disc.extMap_eq (u, w)] at hz
  refine hδ (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u.1, 0), ⟨u, hu, rfl⟩, ?_⟩) hz
  rw [dist_eq_norm]
  have hsub : handleToEuc4 (u, w) - euc2ProdToEuc4 (u.1, (0 : Euc2)) = euc2ProdToEuc4 (0, w.1) := by
    ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, mkEuc4]
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 ((0 : Euc2), w.1)‖ ^ 2 = ‖w.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, mkEuc4, Real.norm_eq_abs]
  have hnm : ‖euc2ProdToEuc4 ((0 : Euc2), w.1)‖ = ‖w.1‖ := by
    nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc2), w.1)), norm_nonneg w.1]
  rwa [hnm]

/-- **Theorem 1 (Frozen-V3 Top-Cap Transport Across Radial Collar Extension)**:
Given ANY lifted Prop. 16.2 parallel donor `T`, thinning width `d ∈ (0, 1)`, side `side : Bool`,
closed external obstacle `Z_ext` (e.g. Stage-1 thickenings + foreign donors) avoided by `T` and
`C_par`'s open framing, and ANY outer-injective full-width cap `C_par` attached to
`T.torusMap ∘ torusBasis{A,B}Map` carrying the full-width V3 top-cap invariants, produces a
literal **`C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary T hd0 hd1 side)`** satisfying ALL 9
frozen `V0Round1WitnessV3` top-cap clauses with **ZERO radius loss**. -/
theorem sub25BInj_donor_topCap_v3_transport_of_parSubCap
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ
      (extra05_abs_le_16_of_le hα0 hα200) hρ0 (extra05_rho_le_32_of_le hα200 hρ8))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (side : Bool)
    {b_orig : FramedDiskBoundary M Kobs}
    (hb_orig : ∀ p : attachingRegion,
      b_orig.map p = T.torusMap (if side then torusBasisBMap p else torusBasisAMap p))
    (C_par : SmoothCap4D b_orig)
    (hC_inj_outer : Set.InjOn C_par.disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hC_open_disj_tor : Disjoint
      (C_par.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (T.torusMap '' modelPuncturedTorus4D))
    (hC_dp_inner : ∀ x y : ClosedD2, x ≠ y → C_par.disc.core x = C_par.disc.core y →
      ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2)
    (hC_fin_dp : C_par.disc.doublePoints.Finite)
    (hPar_small : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range C_par.disc.framing))
    (hPar_inner_capBdy : ∀ m : Qv.Q.S.κ,
      Disjoint (C_par.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map))
    (hPar_clear_neckSlab : ∀ m : Qv.Q.S.κ,
      Disjoint (Set.range C_par.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hPar_hit_inner : ∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
      C_par.disc.core u = (sep.M_B1 m).disc.core v → ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2)
    (hPar_hit_transv : ∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
      C_par.disc.core u = (sep.M_B1 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D C_par.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1)
    (hPar_pair : ∀ m : Qv.Q.S.κ,
      Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
        C_par.disc.core (sep.M_B1 m).disc.core
        {p : ClosedD2 × ClosedD2 | C_par.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D C_par.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)))
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hT_disj_Zext : Disjoint (T.torusMap '' modelPuncturedTorus4D) Z_ext)
    (hC_open_disj_Zext : Disjoint
      (C_par.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_ext) :
    let b_thin := sub25BInj_thinDonorBoundary T hd0 hd1 side
    let D_thin := (T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D
    ∃ C_ext : SmoothCap4D b_thin,
      HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C_ext.disc.framing) ∧
      (∀ m : Qv.Q.S.κ,
        Disjoint (C_ext.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
          (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
           Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
      (∀ m : Qv.Q.S.κ,
        Disjoint (Set.range C_ext.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
      (∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
        C_ext.disc.core u = (sep.M_B1 m).disc.core v → ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2) ∧
      (∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
        C_ext.disc.core u = (sep.M_B1 m).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
      (∀ m : Qv.Q.S.κ,
        Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          C_ext.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | C_ext.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) ∧
      Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) D_thin ∧
      Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_ext ∧
      C_ext.disc.doublePoints.Finite := by
  classical
  intro b_thin D_thin
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  -- Exact-dual clearance of `T`:
  have hT_eq : T.torusMap = (SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα200) hρ0 (extra05_rho_le_32_of_le hα200 hρ8)).torusMap :=
    funext T.torusMap_eq
  have hT_clear_exact (m : Qv.Q.S.κ) :
      Disjoint (T.torusMap '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    have hd := SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift m l
      (sep.M_B1 m) (sep.validMB1.hCollar m) sgn hα0 hα200 hρ0 hρ8
      (sep.validMB1.hCoreDisjPar m l sgn hα0 hα200 hρ0 hρ8).symm
    rw [← hT_eq] at hd
    exact hd.mono_left (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)
  have hT_clear_MB (m : Qv.Q.S.κ) :
      Disjoint (T.torusMap '' modelPuncturedTorus4D) (Set.range (sep.M_B1 m).disc.core) :=
    (hT_clear_exact m).mono_right subset_union_right
  have hT_clear_neckSlab (m : Qv.Q.S.κ) :
      Disjoint (T.torusMap '' modelPuncturedTorus4D) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    (hT_clear_exact m).mono_right (extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m))
  -- Controlled open neighborhood `V_ctrl` of `Set.range C_par.disc.framing ∪ T.torusMap '' modelPuncturedTorus4D`:
  have hT_cpt : IsCompact (T.torusMap '' modelPuncturedTorus4D) := by
    let _ : CompactSpace {q : BoundaryS1 × BoundaryS1 // q ∈ torusPunctured2D} :=
      isCompact_iff_compactSpace.mp v0_isCompact_torusPunctured2D
    let fMod : {q : BoundaryS1 × BoundaryS1 // q ∈ torusPunctured2D} × ClosedD2 → Euc4 :=
      fun p => torusThickMap p.1.1.1.1 p.1.1.2.1 p.2.1
    have hf_mem (p) : fMod p ∈ modelPuncturedTorus4D := ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩, rfl⟩
    have hEq : T.torusMap '' modelPuncturedTorus4D = Set.range (T.torusMap ∘ fMod) := by
      ext y; constructor
      · rintro ⟨_, ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩, rfl⟩; exact ⟨(⟨q, hq⟩, v), rfl⟩
      · rintro ⟨p, rfl⟩; exact ⟨fMod p, hf_mem p, rfl⟩
    rw [hEq]
    exact isCompact_range (T.htor_cd.continuousOn.comp_continuous
      (s32c_torusThickMap_continuous.comp
        (((continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).prodMk
          (continuous_subtype_val.comp continuous_snd)))
      fun p => T.htor_dom (hf_mem p))
  have hT_small : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (T.torusMap '' modelPuncturedTorus4D) :=
    (hasControlDiameter_mono_radius (fun t => stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t)
      T.small).mono (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)
  have hMeetCT : (Set.range C_par.disc.framing ∩ T.torusMap '' modelPuncturedTorus4D).Nonempty := by
    let p0 : attachingRegion := ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    refine ⟨b_orig.map p0, ⟨p0.1, C_par.disc.agrees_boundary p0⟩, ?_⟩
    rw [hb_orig p0]
    cases side
    · exact ⟨_, (torusBasis_mem_and_not_bdry.1 p0).1, rfl⟩
    · exact ⟨_, (torusBasis_mem_and_not_bdry.2 p0).1, rfl⟩
  have hWhit_le_Cap (t : HalfLine) : extra05_r1WhitRadius η_fill t ≤ (1 / 2 : ℝ) * extra05_r1CapRadius η_fill t := by
    rw [extra05E_r1WhitRadius_eq_div, extra05E_r1CapRadius_eq_div]
    linarith [(stage4GropeTargetRadius_A3 η_fill).pos t]
  have hEta_le_Cap (t : HalfLine) : stage4TwoRoundEta_v4 η_fill t ≤ (1 / 1000 : ℝ) * extra05_r1CapRadius η_fill t := by
    have h1 := extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t
    have h2 : extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t :=
      extra05_r1Whit_le_r1Cap η_fill t
    linarith
  have hUnionSmall := extra05E_hasControlDiameter_union_weighted
    (extra05E_r1CapRadius_one_lipschitz η_fill) (by norm_num) (by norm_num)
    hWhit_le_Cap hEta_le_Cap (by norm_num) hPar_small hT_small hMeetCT
  obtain ⟨V_ctrl, hVctrl_open, hVctrl_sub, hVctrl_small⟩ :=
    s2b_exists_open_nhd_controlDiam P.continuous_r
      ((isCompact_range C_par.disc.framing.continuous).union hT_cpt) hUnionSmall
  -- Closed set to exclude from `V_seam`: `Kobs ∪ Z_ext ∪ (⋃ m, exactNeckAndSlab m) ∪ (⋃ m, M_B1 m core)`:
  let Z_ns := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  let Z_MB := ⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core
  have hZns_cl : IsClosed Z_ns := (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  have hZMB_cl : IsClosed Z_MB :=
    ((s2b_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
      fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed
  let Z_forbid := (Kobs ∪ Z_ext) ∪ (Z_ns ∪ Z_MB)
  have hZforbid_cl : IsClosed Z_forbid := (Qv.Q.S.isClosed_obstacleW.union hZext_cl).union (hZns_cl.union hZMB_cl)
  let V_seam := V_ctrl \ Z_forbid
  have hBorig_sub_tor : Set.range b_orig.map ⊆ T.torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨p, rfl⟩; rw [hb_orig p]
    cases side
    · exact ⟨_, (torusBasis_mem_and_not_bdry.1 p).1, rfl⟩
    · exact ⟨_, (torusBasis_mem_and_not_bdry.2 p).1, rfl⟩
  have hSeam_V : Set.range b_orig.map ⊆ V_seam := fun y hy => by
    have hyT := hBorig_sub_tor hy
    refine ⟨hVctrl_sub (Or.inr hyT), ?_⟩
    rintro ((hK | hE) | (hN | hB))
    · exact disjoint_left.mp T.disjoint_obstacle
        (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D hyT) hK
    · exact disjoint_left.mp hT_disj_Zext hyT hE
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hN; exact disjoint_left.mp (hT_clear_neckSlab m) hyT hm
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hB; exact disjoint_left.mp (hT_clear_MB m) hyT hm
  obtain ⟨C_ext, hInner_eq, hInner_germ, hOuter_sub, hOpenDisjDthin, hDP_eq⟩ :=
    sub25BInj_donor_extendCapByRadialCollar_exactInner T hd0 hd1 side hb_orig C_par
      hC_inj_outer hC_open_disj_tor hC_dp_inner V_seam (hVctrl_open.sdiff hZforbid_cl)
      (disjoint_left.mpr fun _ h hK => h.2 (Or.inl (Or.inl hK))) hSeam_V
  have hCollar_sub_tor :
      T.torusMap '' (thinCollarModel4D d side ''
        (thinCollarBand ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 5 / 4})) ⊆
      T.torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨_, thinCollarModel4D_mem_torus hd0 hd1 side hw.1.1 hw.1.2.1 hw.1.2.2, rfl⟩
  have hDthin_sub_tor : D_thin ⊆ T.torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨_, torusNormalScale_mem_torus hd0 hd1.le hw, rfl⟩
  have hFram_Vctrl : Set.range C_ext.disc.framing ⊆ V_ctrl := by
    rintro _ ⟨p, rfl⟩
    by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
    · rw [hInner_eq p h1]; exact hVctrl_sub (Or.inl ⟨p, rfl⟩)
    · push Not at h1
      by_cases h2 : (p.1 : Euc2) ∈ OpenD2
      · rcases hOuter_sub p h1.le h2 with ⟨u, _, _, hEq⟩ | (hT | hV)
        · rw [hEq]; exact hVctrl_sub (Or.inl ⟨(u, p.2), rfl⟩)
        · exact hVctrl_sub (Or.inr (hCollar_sub_tor hT))
        · exact hV.1
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => h2 (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        rw [C_ext.disc.agrees_boundary q]
        exact hVctrl_sub (Or.inr (hDthin_sub_tor (sub25BInj_thinDonorBoundary_range_subset T hd0 hd1 side ⟨q, rfl⟩)))
  have hCore_in_eq (u : ClosedD2) (hu : ‖(u : Euc2)‖ ≤ 1 / 2) : C_ext.disc.core u = C_par.disc.core u :=
    hInner_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu
  have hOuterCore_sub (u : ClosedD2) (hu : 1 / 2 ≤ ‖(u : Euc2)‖) :
      C_ext.disc.core u ∈ (C_par.disc.core '' {v : ClosedD2 | 1 / 2 ≤ ‖(v : Euc2)‖}) ∪
        (T.torusMap '' modelPuncturedTorus4D) ∪ V_seam := by
    by_cases hopen : (u : Euc2) ∈ OpenD2
    · let pu : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rcases hOuter_sub pu hu hopen with ⟨v, hv_ge, _, hEq⟩ | (hT | hV)
      · exact Or.inl (Or.inl ⟨v, hv_ge, hEq.symm⟩)
      · exact Or.inl (Or.inr (hCollar_sub_tor hT))
      · exact Or.inr hV
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
        (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      change C_ext.disc.framing q.1 ∈ _
      rw [C_ext.disc.agrees_boundary q]
      exact Or.inl (Or.inr (hDthin_sub_tor (sub25BInj_thinDonorBoundary_range_subset T hd0 hd1 side ⟨q, rfl⟩)))
  -- Clause 1: `hTop_small`
  have hTop_small : HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C_ext.disc.framing) :=
    hVctrl_small.mono hFram_Vctrl
  -- Clause 2: `hTop_inner_clear_capBdy`
  have hTop_inner_clear_capBdy (m : Qv.Q.S.κ) :
      Disjoint (C_ext.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hm
    rw [hCore_in_eq u hu.le] at hm
    exact disjoint_left.mp (hPar_inner_capBdy m) ⟨u, hu, rfl⟩ hm
  -- Clause 3: `hTop_clear_neckSlab`
  have hTop_clear_neckSlab (m : Qv.Q.S.κ) :
      Disjoint (Set.range C_ext.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
    by_cases hu : ‖(u : Euc2)‖ < 1 / 2
    · rw [hCore_in_eq u hu.le] at hm
      exact disjoint_left.mp (hPar_clear_neckSlab m) ⟨u, rfl⟩ hm
    · rcases hOuterCore_sub u (not_lt.mp hu) with (⟨v, _, hEq⟩ | hT) | hV
      · exact disjoint_left.mp (hPar_clear_neckSlab m) ⟨v, hEq⟩ hm
      · exact disjoint_left.mp (hT_clear_neckSlab m) hT hm
      · exact hV.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨m, hm⟩)))
  -- Clause 4: `hTop_hit_inner`
  have hTop_hit_inner (m : Qv.Q.S.κ) (u v : ClosedD2)
      (hEq : C_ext.disc.core u = (sep.M_B1 m).disc.core v) :
      ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2 := by
    have hu_lt : ‖(u : Euc2)‖ < 1 / 2 := by
      by_contra hu_ge; push Not at hu_ge
      rcases hOuterCore_sub u hu_ge with (⟨u', hu'_ge, hu'Eq⟩ | hT) | hV
      · change 1 / 2 ≤ ‖(u' : Euc2)‖ at hu'_ge
        have h1 := (hPar_hit_inner m u' v (hu'Eq.trans hEq)).1; linarith
      · exact disjoint_left.mp (hT_clear_MB m) hT ⟨v, hEq.symm⟩
      · exact hV.2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨m, v, hEq.symm⟩)))
    rw [hCore_in_eq u hu_lt.le] at hEq
    exact hPar_hit_inner m u v hEq
  -- Clauses 5 & 6: verbatim inner-germ sign & `SwarmFilledPairing` transport!
  have hSign_eq (m : Qv.Q.S.κ) (u v : ClosedD2) (hu : ‖(u : Euc2)‖ < 1 / 2) :
      manifoldTransverseSign4D P.orient (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1 =
      manifoldTransverseSign4D P.orient (discCoreMap4D C_par.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1 :=
    SwarmV5.swarm_sign_congr_germ P.orient (hInner_germ u hu) Filter.EventuallyEq.rfl
  have hTop_hit_transv (m : Qv.Q.S.κ) (u v : ClosedD2)
      (hEq : C_ext.disc.core u = (sep.M_B1 m).disc.core v) :
      IsManifoldTransverseAt 4 (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1 := by
    have hu_lt := (hTop_hit_inner m u v hEq).1
    have hPar_eq : C_par.disc.core u = (sep.M_B1 m).disc.core v := (hCore_in_eq u hu_lt.le).symm.trans hEq
    have hPar_nz : manifoldTransverseSign4D P.orient (discCoreMap4D C_par.disc)
        (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1 ≠ 0 :=
      (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        ((C_par.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
          (hPar_eq.trans ((sep.M_B1 m).disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mpr
        (hPar_hit_transv m u v hPar_eq)
    have hExt_nz : manifoldTransverseSign4D P.orient (discCoreMap4D C_ext.disc)
        (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1 ≠ 0 := by
      rw [hSign_eq m u v hu_lt]; exact hPar_nz
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
      ((C_ext.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (hEq.trans ((sep.M_B1 m).disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mp hExt_nz
  have hTop_pair (m : Qv.Q.S.κ) :
      Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
        C_ext.disc.core (sep.M_B1 m).disc.core
        {p : ClosedD2 × ClosedD2 | C_ext.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)) := by
    obtain ⟨A_par⟩ := hPar_pair m
    let S_par : Set (ClosedD2 × ClosedD2) := {p | C_par.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
    let S_ext : Set (ClosedD2 × ClosedD2) := {p | C_ext.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
    have hSet_eq : S_par = S_ext := by
      ext p; constructor
      · intro hp; show C_ext.disc.core p.1 = (sep.M_B1 m).disc.core p.2
        rw [hCore_in_eq p.1 (hPar_hit_inner m p.1 p.2 hp).1.le]; exact hp
      · intro hp; show C_par.disc.core p.1 = (sep.M_B1 m).disc.core p.2
        rw [← hCore_in_eq p.1 (hTop_hit_inner m p.1 p.2 hp).1.le]; exact hp
    let e : S_par ≃ S_ext :=
      { toFun := fun p => ⟨p.1, hSet_eq ▸ p.2⟩
        invFun := fun p => ⟨p.1, hSet_eq.symm ▸ p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsgn (p : S_par) :
        manifoldTransverseSign4D P.orient (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc)
          (e p).1.1.1 (e p).1.2.1 =
        manifoldTransverseSign4D P.orient (discCoreMap4D C_par.disc) (discCoreMap4D (sep.M_B1 m).disc)
          p.1.1.1 p.1.2.1 :=
      hSign_eq m p.1.1 p.1.2 (hPar_hit_inner m p.1.1 p.1.2 p.2).1
    let B_fin : SwarmV5.SwarmFiniteOppositePairing S_ext
        (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D C_ext.disc)
          (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1) :=
      A_par.toSwarmFiniteOppositePairing.transport e hsgn
    refine ⟨{ toSwarmFiniteOppositePairing := B_fin, hit := fun p => p.2, fill := fun y => ?_ }⟩
    let p := e.symm y
    obtain ⟨F, hF, hFC, hFS⟩ := A_par.fill p
    have hp_hit : C_ext.disc.core p.1.1 = (sep.M_B1 m).disc.core p.1.2 := (e p).2
    have hpinv_hit : C_ext.disc.core (A_par.inv p).1.1 = (sep.M_B1 m).disc.core (A_par.inv p).1.2 :=
      (e (A_par.inv p)).2
    obtain ⟨hx1, hy1⟩ := hTop_hit_inner m p.1.1 p.1.2 hp_hit
    obtain ⟨hx2, hy2⟩ := hTop_hit_inner m (A_par.inv p).1.1 (A_par.inv p).1.2 hpinv_hit
    have hloop := SwarmV5.swarm_whitneySegLoop_eq_of_central
      (fun u hu => (hCore_in_eq u hu).symm) (fun _ _ => rfl)
      hx1.le hx2.le hy1.le hy2.le (A_par.hit p) (A_par.hit (A_par.inv p)) hp_hit hpinv_hit
    refine ⟨F, fun z => ?_, hFC, hFS⟩
    rw [hF z, hloop]; rfl
  -- Clause 8: `hOpenDisjZext`
  have hOpenDisjZext :
      Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_ext := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hZ
    by_cases h1 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
    · rw [hInner_eq p h1] at hZ
      exact disjoint_left.mp hC_open_disj_Zext ⟨p, hp_open, rfl⟩ hZ
    · push Not at h1
      rcases hOuter_sub p h1.le hp_open with ⟨u, _, hu_open, hEq⟩ | (hT | hV)
      · rw [hEq] at hZ
        exact disjoint_left.mp hC_open_disj_Zext ⟨(u, p.2), hu_open, rfl⟩ hZ
      · exact disjoint_left.mp hT_disj_Zext (hCollar_sub_tor hT) hZ
      · exact hV.2 (Or.inl (Or.inr hZ))
  -- Clause 9: `C_ext.disc.doublePoints.Finite`
  have hFinDP : C_ext.disc.doublePoints.Finite := by rw [hDP_eq]; exact hC_fin_dp
  exact ⟨C_ext, hTop_small, hTop_inner_clear_capBdy, hTop_clear_neckSlab, hTop_hit_inner,
    hTop_hit_transv, hTop_pair, hOpenDisjDthin, hOpenDisjZext, hFinDP⟩

end DonorTopCapsV3

#print axioms sub25BInj_sameOffset_inner_thresh
#print axioms sub25BInj_compact_offset_clear_closed
#print axioms sub25BInj_donor_topCap_v3_transport_of_parSubCap

end Poincare4DModern.Core
