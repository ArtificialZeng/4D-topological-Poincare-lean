import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00A1_SheetThresh4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00A2: Convex-Ball Pairing Transport
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00A2_TwoBallPairing4D`)

Given `S31STwoBallSheetData` on a punctured dual sphere cap `D_sph : SmoothCap4D b_punc`
matching two parallel slices of `(sep.M_B1 k).disc` on disjoint closed Euclidean balls
`B_+, B_- ⊆ ball 0 (1/2)`, unconditionally transports:
- `hHit_inner`,
- `hHit_transv`, and
- `extra05_r1CapRadius η_fill`-controlled `SwarmFilledPairing`s against every `(sep.M_B1 m).disc.core`,
via constant Jacobian determinant sign on `closedBall`, `manifoldTransverseSign4D_comp_diffeo_left`,
straight-segment linear homotopy inside convex `closedBall 0 (1/2 - r₀)`, and
`s31s_union_sixth_twelfth_r1Cap`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section S31STwoBallTransport

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Two-ball exact-sheet certificate on a punctured dual sphere cap `D_sph : SmoothCap4D b_punc`. -/
structure S31STwoBallSheetData
    {η η_cap η_pre2 η_sep η_sixth : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ)
    (Th : S31SSheetPairingThresh η_sixth Qv hLift S1 sep k)
    {b_punc : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (D_sph : SmoothCap4D b_punc) where
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  hr₀_le : r₀ ≤ Th.r_hit
  o_s : Bool → ClosedD2
  ho_pos : ∀ s, 0 < ‖(o_s s : Euc 2)‖
  ho_lt : ∀ s, ‖(o_s s : Euc 2)‖ < Th.ε_sheet
  c_s : Bool → Euc 2
  R_s : Bool → ℝ
  hR_pos : ∀ s, 0 < R_s s
  hBall_half : ∀ s, Metric.closedBall (c_s s) (R_s s) ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hBalls_disj : Disjoint (Metric.closedBall (c_s true) (R_s true))
    (Metric.closedBall (c_s false) (R_s false))
  φ_s : Bool → Euc 2 → Euc 2
  δ_s : Bool → ℝ
  hδ_pos : ∀ s, 0 < δ_s s
  hφ_cd : ∀ s, ContDiffOn ℝ ∞ (φ_s s) (Metric.ball (c_s s) (R_s s + δ_s s))
  hφ_bij : ∀ s z, z ∈ Metric.closedBall (c_s s) (R_s s) → Function.Bijective (fderiv ℝ (φ_s s) z)
  hφ_inj : ∀ s, Set.InjOn (φ_s s) (Metric.closedBall (c_s s) (R_s s))
  hφ_image : ∀ s, φ_s s '' Metric.closedBall (c_s s) (R_s s) = Metric.closedBall (0 : Euc 2) (1 / 2 - r₀)
  hφ_image_open : ∀ s, φ_s s '' Metric.ball (c_s s) (R_s s) = Metric.ball (0 : Euc 2) (1 / 2 - r₀)
  hAgree_ball : ∀ s (z : Euc 2) (hz : z ∈ Metric.closedBall (c_s s) (R_s s)),
    D_sph.disc.core ⟨z, Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) (hBall_half s hz))⟩ =
      (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (φ_s s z, (o_s s).1))
  hAgree_germ : ∀ s (z : Euc 2), z ∈ Metric.ball (c_s s) (R_s s) →
    discCoreMap4D D_sph.disc =ᶠ[𝓝 z]
      fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (φ_s s x, (o_s s).1))
  hHits_in_balls : ∀ (m : Qv.Q.S.κ) (z v : ClosedD2),
    D_sph.disc.core z = (sep.M_B1 m).disc.core v →
      z.1 ∈ Metric.ball (c_s true) (R_s true) ∨ z.1 ∈ Metric.ball (c_s false) (R_s false)
  hSheet_clear_obs : ∀ s : Bool,
    Disjoint (SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (o_s s) ''
      {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀}) (v0Stage4Obs Qv)

/-- Constant sign of `det (fderiv ℝ φ z)` across a closed Euclidean ball. -/
private lemma s31s_det_fderiv_const_sign_on_closedBall
    {φ : Euc 2 → Euc 2} {c : Euc 2} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hcd : ContDiffOn ℝ ∞ φ (Metric.ball c (R + δ)))
    (hbij : ∀ z ∈ Metric.closedBall c R, Function.Bijective (fderiv ℝ φ z)) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ Metric.closedBall c R,
      (if 0 < LinearMap.det (fderiv ℝ φ z).toLinearMap then (1 : ℤ) else -1) = σ ∧
      LinearMap.det (fderiv ℝ φ z).toLinearMap ≠ 0 := by
  let g : Euc 2 → ℝ := fun z => LinearMap.det (fderiv ℝ φ z).toLinearMap
  have hsub : Metric.closedBall c R ⊆ Metric.ball c (R + δ) :=
    Metric.closedBall_subset_ball (by linarith)
  have hne : ∀ z ∈ Metric.closedBall c R, g z ≠ 0 := fun z hz => by
    let e : Euc 2 ≃ₗ[ℝ] Euc 2 := LinearEquiv.ofBijective (fderiv ℝ φ z).toLinearMap (hbij z hz)
    have h1 : LinearMap.det (e.symm.toLinearMap.comp e.toLinearMap) = 1 := by
      rw [LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]; exact LinearMap.det_id
    rw [LinearMap.det_comp] at h1
    exact right_ne_zero_of_mul_eq_one h1
  have hg_cont : ContinuousOn g (Metric.closedBall c R) := by
    have hfd : ContinuousOn (fderiv ℝ φ) (Metric.closedBall c R) := by
      have h1 := hcd.continuousOn_fderivWithin Metric.isOpen_ball.uniqueDiffOn (by simp)
      refine (h1.mono hsub).congr fun z hz => ?_
      exact (fderivWithin_of_isOpen Metric.isOpen_ball (hsub hz)).symm
    let b2 : Module.Basis (Fin 2) ℝ (Euc 2) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hEq : g = fun z =>
        ((fderiv ℝ φ z) (b2 0)) 0 * ((fderiv ℝ φ z) (b2 1)) 1 -
        ((fderiv ℝ φ z) (b2 1)) 0 * ((fderiv ℝ φ z) (b2 0)) 1 := by
      funext z
      change LinearMap.det (fderiv ℝ φ z).toLinearMap = _
      rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
      simp [b2, LinearMap.toMatrix_apply]
    rw [hEq]
    have hent (i j : Fin 2) : ContinuousOn (fun z => ((fderiv ℝ φ z) (b2 j)) i) (Metric.closedBall c R) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (ContinuousLinearMap.apply ℝ (Euc 2) (b2 j)).continuous).comp_continuousOn hfd
    exact ((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))
  have hconn : IsPreconnected (g '' Metric.closedBall c R) :=
    (convex_closedBall c R).isPreconnected.image _ hg_cont
  have hc_mem : c ∈ Metric.closedBall c R := Metric.mem_closedBall_self hR.le
  by_cases hpos : 0 < g c
  · refine ⟨1, Or.inl rfl, fun z hz => ?_⟩
    have hz_pos : 0 < g z := by
      by_contra hle; push Not at hle
      have h0 : (0 : ℝ) ∈ g '' Metric.closedBall c R :=
        hconn.Icc_subset ⟨z, hz, rfl⟩ ⟨c, hc_mem, rfl⟩ ⟨hle, hpos.le⟩
      rcases h0 with ⟨w, hw, hw0⟩; exact hne w hw hw0
    have hz_pos' : 0 < LinearMap.det (fderiv ℝ φ z).toLinearMap := hz_pos
    exact ⟨by simp only [hz_pos', ↓reduceIte], hne z hz⟩
  · have hc_neg : g c < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hne c hc_mem)
    refine ⟨-1, Or.inr rfl, fun z hz => ?_⟩
    have hz_neg : g z < 0 := by
      by_contra hge; push Not at hge
      have h0 : (0 : ℝ) ∈ g '' Metric.closedBall c R :=
        hconn.Icc_subset ⟨c, hc_mem, rfl⟩ ⟨z, hz, rfl⟩ ⟨hc_neg.le, hge⟩
      rcases h0 with ⟨w, hw, hw0⟩; exact hne w hw hw0
    have hnot : ¬ (0 < LinearMap.det (fderiv ℝ φ z).toLinearMap) := not_lt.mpr hz_neg.le
    exact ⟨by simp only [hnot, ↓reduceIte], hne z hz⟩

/-- **Convex-Ball Pairing Transport (`s31s_twoBall_pairing_transport`)**:
Unconditionally discharges `hHit_inner`, `hHit_transv`, and `hPair` at `extra05_r1CapRadius η_fill`
from `S31STwoBallSheetData` via straight-segment linear homotopy and `s31s_union_sixth_twelfth_r1Cap`! -/
theorem s31s_twoBall_pairing_transport
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k : Qv.Q.S.κ)
    (Th : S31SSheetPairingThresh (s31sSixthCapRadius η_fill) Qv hLift S1 sep k)
    {b_punc : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (D_sph : SmoothCap4D b_punc)
    (TB : S31STwoBallSheetData Qv hLift S1 sep k Th D_sph) :
    (∀ m (u v : ClosedD2), D_sph.disc.core u = (sep.M_B1 m).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
    (∀ m (u v : ClosedD2), D_sph.disc.core u = (sep.M_B1 m).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
    (∀ m : Qv.Q.S.κ,
      Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
        D_sph.disc.core (sep.M_B1 m).disc.core
        {p : ClosedD2 × ClosedD2 | D_sph.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
  classical
  have hφ_in_D2 (s : Bool) (z : Euc 2) (hz : z ∈ Metric.closedBall (TB.c_s s) (TB.R_s s)) :
      ‖TB.φ_s s z‖ ≤ 1 / 2 - TB.r₀ := by
    have hm : TB.φ_s s z ∈ Metric.closedBall (0 : Euc 2) (1 / 2 - TB.r₀) := by
      rw [← TB.hφ_image s]; exact ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.mp hm
  have hφ_toD2 (s : Bool) (z : Euc 2) (hz : z ∈ Metric.closedBall (TB.c_s s) (TB.R_s s)) :
      TB.φ_s s z ∈ ClosedD2 := by
    rw [ClosedD2, mem_closedBall_zero_iff]; linarith [hφ_in_D2 s z hz, TB.hr₀_pos]
  have hCore_slice (s : Bool) (z : ClosedD2) (hz : z.1 ∈ Metric.closedBall (TB.c_s s) (TB.R_s s)) :
      D_sph.disc.core z = SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s)
        ⟨TB.φ_s s z.1, hφ_toD2 s z.1 hz⟩ := by
    have h1 := TB.hAgree_ball s z.1 hz
    have hzeq : (⟨z.1, Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) (TB.hBall_half s hz))⟩ : ClosedD2) = z :=
      Subtype.ext rfl
    rw [hzeq] at h1
    exact h1.trans ((sep.M_B1 k).disc.extMap_eq (⟨TB.φ_s s z.1, hφ_toD2 s z.1 hz⟩, TB.o_s s))
  choose σ hσ_pm hσ_eq using fun s : Bool =>
    s31s_det_fderiv_const_sign_on_closedBall (TB.hR_pos s) (TB.hδ_pos s) (TB.hφ_cd s) (TB.hφ_bij s)
  have hSign_sheet (m : Qv.Q.S.κ) (s : Bool) (z v : ClosedD2)
      (hz : z.1 ∈ Metric.ball (TB.c_s s) (TB.R_s s)) :
      manifoldTransverseSign4D P.orient (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) z.1 v.1 =
        σ s * manifoldTransverseSign4D P.orient
          (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, (TB.o_s s).1)))
          (discCoreMap4D (sep.M_B1 m).disc) (TB.φ_s s z.1) v.1 := by
    let α : Euc 2 → M := fun x => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, (TB.o_s s).1))
    have hgerm := TB.hAgree_germ s z.1 hz
    have hpt : discCoreMap4D D_sph.disc z.1 = α (TB.φ_s s z.1) := hgerm.self_of_nhds
    have h1 : manifoldTransverseSign4D P.orient (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) z.1 v.1 =
        manifoldTransverseSign4D P.orient (α ∘ TB.φ_s s) (discCoreMap4D (sep.M_B1 m).disc) z.1 v.1 := by
      unfold manifoldTransverseSign4D transverseSign transverseDiffMap
      have hfd : fderiv ℝ (chartAt Euc4 (discCoreMap4D D_sph.disc z.1) ∘ discCoreMap4D D_sph.disc) z.1 =
          fderiv ℝ (chartAt Euc4 (α (TB.φ_s s z.1)) ∘ (α ∘ TB.φ_s s)) z.1 := by
        rw [hpt]; exact (hgerm.fun_comp _).fderiv_eq
      rw [hpt] at hfd ⊢; simp only [Function.comp_apply] at hfd ⊢; rw [hfd]
    have hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α :=
      (sep.M_B1 k).disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (TB.φ_s s z.1)) ∘ α) (TB.φ_s s z.1) := by
      have he : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (α (TB.φ_s s z.1))) (α (TB.φ_s s z.1)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (he.comp _ (hα_sm _))).differentiableAt (by simp)
    have hφ_diff : DifferentiableAt ℝ (TB.φ_s s) z.1 :=
      ((TB.hφ_cd s).contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by linarith [TB.hδ_pos s]) hz))).differentiableAt (by simp)
    have hdet := hσ_eq s z.1 (Metric.ball_subset_closedBall hz)
    rw [h1, manifoldTransverseSign4D_comp_diffeo_left P.orient hα_diff hφ_diff hdet.2, hdet.1]
  have hHit_inner (m : Qv.Q.S.κ) (u v : ClosedD2) (hEq : D_sph.disc.core u = (sep.M_B1 m).disc.core v) :
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 := by
    have h1 (s : Bool) (hs : u.1 ∈ Metric.ball (TB.c_s s) (TB.R_s s)) :
        ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 := by
      have hcl := Metric.ball_subset_closedBall hs
      have hEq' : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) ⟨TB.φ_s s u.1, hφ_toD2 s u.1 hcl⟩ =
          (sep.M_B1 m).disc.core v := (hCore_slice s u hcl).symm.trans hEq
      exact ⟨mem_ball_zero_iff.mp (TB.hBall_half s hcl),
        (Th.hSlice_hit_inner m (TB.o_s s) (TB.ho_pos s) (TB.ho_lt s) _ v hEq').2⟩
    rcases TB.hHits_in_balls m u v hEq with ht | hf
    · exact h1 true ht
    · exact h1 false hf
  have hHit_transv (m : Qv.Q.S.κ) (u v : ClosedD2) (hEq : D_sph.disc.core u = (sep.M_B1 m).disc.core v) :
      IsManifoldTransverseAt 4 (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1 := by
    have h1 (s : Bool) (hs : u.1 ∈ Metric.ball (TB.c_s s) (TB.R_s s)) :
        IsManifoldTransverseAt 4 (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1 := by
      have hcl := Metric.ball_subset_closedBall hs
      have hEq' : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) ⟨TB.φ_s s u.1, hφ_toD2 s u.1 hcl⟩ =
          (sep.M_B1 m).disc.core v := (hCore_slice s u hcl).symm.trans hEq
      have htr := Th.hSlice_hit_transv m (TB.o_s s) (TB.ho_pos s) (TB.ho_lt s) _ v hEq'
      have hEq_ext : (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (TB.φ_s s u.1, (TB.o_s s).1)) =
          discCoreMap4D (sep.M_B1 m).disc v.1 :=
        ((sep.M_B1 k).disc.extMap_eq (⟨TB.φ_s s u.1, hφ_toD2 s u.1 hcl⟩, TB.o_s s)).trans
          (hEq'.trans ((sep.M_B1 m).disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
      have hnz_sl : manifoldTransverseSign4D P.orient
          (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, (TB.o_s s).1)))
          (discCoreMap4D (sep.M_B1 m).disc) (TB.φ_s s u.1) v.1 ≠ 0 :=
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_ext).mpr htr
      have hEq_d : discCoreMap4D D_sph.disc u.1 = discCoreMap4D (sep.M_B1 m).disc v.1 :=
        (discCoreMap4D_eq_core D_sph.disc u).trans (hEq.trans (discCoreMap4D_eq_core (sep.M_B1 m).disc v).symm)
      refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_d).mp ?_
      rw [hSign_sheet m s u v hs]
      exact mul_ne_zero (by rcases hσ_pm s with h | h <;> simp [h]) hnz_sl
    rcases TB.hHits_in_balls m u v hEq with ht | hf
    · exact h1 true ht
    · exact h1 false hf
  refine ⟨hHit_inner, hHit_transv, fun m => ?_⟩
  let S_all : Set (ClosedD2 × ClosedD2) := {p | D_sph.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
  let S_sheet (s : Bool) : Set (ClosedD2 × ClosedD2) :=
    {p | SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) p.1 = (sep.M_B1 m).disc.core p.2}
  let S_ball (s : Bool) : Set (ClosedD2 × ClosedD2) := {p | p ∈ S_all ∧ p.1.1 ∈ Metric.ball (TB.c_s s) (TB.R_s s)}
  have hEx_equiv (s : Bool) : ∃ e : S_ball s ≃ S_sheet s,
      ∀ p : S_ball s, (e p).1.1.1 = TB.φ_s s p.1.1.1 ∧ (e p).1.2 = p.1.2 := by
    let toF : S_ball s → S_sheet s := fun p =>
      ⟨(⟨TB.φ_s s p.1.1.1, hφ_toD2 s p.1.1.1 (Metric.ball_subset_closedBall p.2.2)⟩, p.1.2),
       (hCore_slice s p.1.1 (Metric.ball_subset_closedBall p.2.2)).symm.trans p.2.1⟩
    have htoF_inj : Function.Injective toF := fun a b hab => by
      have h1 : TB.φ_s s a.1.1.1 = TB.φ_s s b.1.1.1 := congrArg (fun q : S_sheet s => q.1.1.1) hab
      have h2 : a.1.2 = b.1.2 := congrArg (fun q : S_sheet s => q.1.2) hab
      exact Subtype.ext (Prod.ext (Subtype.ext (TB.hφ_inj s (Metric.ball_subset_closedBall a.2.2)
        (Metric.ball_subset_closedBall b.2.2) h1)) h2)
    have htoF_surj : Function.Surjective toF := fun q => by
      have hq_lt : ‖(q.1.1 : Euc 2)‖ < 1 / 2 - TB.r₀ := lt_of_lt_of_le
        (Th.hSlice_hit_inner m (TB.o_s s) (TB.ho_pos s) (TB.ho_lt s) q.1.1 q.1.2 q.2).1
        (sub_le_sub_left TB.hr₀_le _)
      have hq_mem : q.1.1.1 ∈ TB.φ_s s '' Metric.ball (TB.c_s s) (TB.R_s s) := by
        rw [TB.hφ_image_open s]; exact mem_ball_zero_iff.mpr hq_lt
      rcases hq_mem with ⟨z, hz_ball, hz_eq⟩
      let zD : ClosedD2 := ⟨z, Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) (TB.hBall_half s (Metric.ball_subset_closedBall hz_ball)))⟩
      have hHit_z : D_sph.disc.core zD = (sep.M_B1 m).disc.core q.1.2 := by
        rw [hCore_slice s zD (Metric.ball_subset_closedBall hz_ball)]
        have hEqD : (⟨TB.φ_s s z, hφ_toD2 s z (Metric.ball_subset_closedBall hz_ball)⟩ : ClosedD2) = q.1.1 :=
          Subtype.ext hz_eq
        rw [hEqD]; exact q.2
      exact ⟨⟨(zD, q.1.2), hHit_z, hz_ball⟩, Subtype.ext (Prod.ext (Subtype.ext hz_eq) rfl)⟩
    exact ⟨Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩, fun _ => ⟨rfl, rfl⟩⟩
  choose e_s he_s using hEx_equiv
  let P_sl (s : Bool) := Classical.choice (Th.hSlice_pair m (TB.o_s s) (TB.ho_pos s) (TB.ho_lt s))
  have hBall_disj_sets : Disjoint (S_ball true) (S_ball false) :=
    Set.disjoint_left.mpr fun p ht hf => Set.disjoint_left.mp TB.hBalls_disj
      (Metric.ball_subset_closedBall ht.2) (Metric.ball_subset_closedBall hf.2)
  have hBall_cover (p : S_all) : p.1 ∈ S_ball true ∨ p.1 ∈ S_ball false := by
    rcases TB.hHits_in_balls m p.1.1 p.1.2 p.2 with ht | hf
    · exact Or.inl ⟨p.2, ht⟩
    · exact Or.inr ⟨p.2, hf⟩
  have hS_all_fin : S_all.Finite := by
    have hfin_b (s : Bool) : (S_ball s).Finite := by
      have : Finite (S_sheet s) := (P_sl s).finite.to_subtype
      have : Finite (S_ball s) := Finite.of_equiv (S_sheet s) (e_s s).symm
      exact Set.toFinite _
    exact ((hfin_b true).union (hfin_b false)).subset fun p hp => hBall_cover ⟨p, hp⟩
  let inv_ball (s : Bool) (p : S_ball s) : S_ball s := (e_s s).symm ((P_sl s).inv (e_s s p))
  let inv_all (p : S_all) : S_all :=
    if ht : p.1 ∈ S_ball true then ⟨(inv_ball true ⟨p.1, ht⟩).1, (inv_ball true ⟨p.1, ht⟩).2.1⟩
    else
      have hf : p.1 ∈ S_ball false := (hBall_cover p).resolve_left ht
      ⟨(inv_ball false ⟨p.1, hf⟩).1, (inv_ball false ⟨p.1, hf⟩).2.1⟩
  have hInv_sheet (s : Bool) (p : S_all) (hs : p.1 ∈ S_ball s) :
      inv_all p = ⟨(inv_ball s ⟨p.1, hs⟩).1, (inv_ball s ⟨p.1, hs⟩).2.1⟩ := by
    cases s
    · have hnt : p.1 ∉ S_ball true := fun ht => Set.disjoint_left.mp hBall_disj_sets ht hs
      simp only [inv_all, hnt, ↓reduceDIte]
    · simp only [inv_all, hs, ↓reduceDIte]
  have hFill_sheet (s : Bool) (p : S_ball s) :
      let q := inv_ball s p
      ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop D_sph.disc.core (sep.M_B1 m).disc.core p.1.1 q.1.1 p.1.2 q.1.2 p.2.1 q.2.1 z) ∧
        Disjoint (Set.range D) (v0Stage4Obs Qv) ∧
        HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range D) := by
    intro q
    let ep := e_s s p; let eq' := (P_sl s).inv ep
    have heq_q : e_s s q = eq' := (e_s s).apply_symm_apply eq'
    obtain ⟨F, hF_bdy, hF_clear, hF_small⟩ := (P_sl s).fill ep
    let tOf (z : BoundaryS1) : ℝ := (1 - (z : Euc 2) 0) / 2
    have ht_bd (z : BoundaryS1) : 0 ≤ tOf z ∧ tOf z ≤ 1 := by
      have h0 := abs_le.mp (show |(z : Euc 2) 0| ≤ 1 by
        simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] using PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2))
      exact ⟨by dsimp only [tOf]; linarith, by dsimp only [tOf]; linarith⟩
    have hseg_in_B (z : BoundaryS1) :
        (closedD2Seg p.1.1 q.1.1 (tOf z) (ht_bd z).1 (ht_bd z).2 : Euc 2) ∈ Metric.closedBall (TB.c_s s) (TB.R_s s) :=
      convex_closedBall (TB.c_s s) (TB.R_s s) (Metric.ball_subset_closedBall p.2.2)
        (Metric.ball_subset_closedBall q.2.2) (by linarith [(ht_bd z).2]) (ht_bd z).1 (by ring)
    let γ1 (z : BoundaryS1) : Euc 2 := TB.φ_s s (closedD2Seg p.1.1 q.1.1 (tOf z) (ht_bd z).1 (ht_bd z).2).1
    let γ2 (z : BoundaryS1) : Euc 2 := (closedD2Seg ep.1.1 eq'.1.1 (tOf z) (ht_bd z).1 (ht_bd z).2).1
    have hγ1_in (z : BoundaryS1) : ‖γ1 z‖ ≤ 1 / 2 - TB.r₀ := hφ_in_D2 s _ (hseg_in_B z)
    have hγ2_in (z : BoundaryS1) : ‖γ2 z‖ ≤ 1 / 2 - TB.r₀ := by
      have h1 : ‖(ep.1.1 : Euc 2)‖ ≤ 1 / 2 - TB.r₀ := by
        rw [(he_s s p).1]; exact hφ_in_D2 s _ (Metric.ball_subset_closedBall p.2.2)
      have h2 : ‖(eq'.1.1 : Euc 2)‖ ≤ 1 / 2 - TB.r₀ := by
        rw [← heq_q, (he_s s q).1]; exact hφ_in_D2 s _ (Metric.ball_subset_closedBall q.2.2)
      exact mem_closedBall_zero_iff.mp (convex_closedBall (0 : Euc 2) (1 / 2 - TB.r₀)
        (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2)
        (by linarith [(ht_bd z).2]) (ht_bd z).1 (by ring))
    have hH_in (τ : unitInterval) (z : BoundaryS1) : ‖(1 - τ.1) • γ1 z + τ.1 • γ2 z‖ ≤ 1 / 2 - TB.r₀ :=
      mem_closedBall_zero_iff.mp (convex_closedBall (0 : Euc 2) (1 / 2 - TB.r₀)
        (mem_closedBall_zero_iff.mpr (hγ1_in z)) (mem_closedBall_zero_iff.mpr (hγ2_in z))
        (by linarith [τ.2.2]) τ.2.1 (by ring))
    let H_top (τ : unitInterval) (z : BoundaryS1) : ClosedD2 :=
      ⟨(1 - τ.1) • γ1 z + τ.1 • γ2 z, mem_closedBall_zero_iff.mpr (by linarith [hH_in τ z, TB.hr₀_pos])⟩
    let H_fun (x : unitInterval × BoundaryS1) : M :=
      if (0 : ℝ) ≤ (x.2 : Euc 2) 1 then
        SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) (H_top x.1 x.2)
      else (sep.M_B1 m).disc.core (closedD2Seg p.1.2 q.1.2 (tOf x.2) (ht_bd x.2).1 (ht_bd x.2).2)
    have hγ_end (z : BoundaryS1) (hz1 : (z : Euc 2) 1 = 0) :
        γ1 z = γ2 z ∧ (H_top 0 z = ep.1.1 ∧ p.1.2 = ep.1.2 ∨ H_top 0 z = eq'.1.1 ∧ q.1.2 = eq'.1.2) ∧
        SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) (H_top 0 z) =
          (sep.M_B1 m).disc.core (closedD2Seg p.1.2 q.1.2 (tOf z) (ht_bd z).1 (ht_bd z).2) := by
      have hsq : ((z : Euc 2) 0) ^ 2 + ((z : Euc 2) 1) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (z : Euc 2)
        rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp z.2] at h; simpa [Real.norm_eq_abs, sq_abs] using h.symm
      rcases sq_eq_one_iff.mp (show ((z : Euc 2) 0) ^ 2 = 1 by nlinarith [hz1]) with hpos | hneg
      · have ht0 : tOf z = 0 := by simp [tOf, hpos]
        have h1 : γ1 z = ep.1.1.1 := by
          simp only [γ1, closedD2Seg, ht0, sub_zero, one_smul, zero_smul, add_zero]
          exact (he_s s p).1.symm
        have h2 : γ2 z = ep.1.1.1 := by simp [γ2, closedD2Seg, ht0]
        refine ⟨h1.trans h2.symm, Or.inl ⟨Subtype.ext (by simp [H_top, h1]), (he_s s p).2.symm⟩, ?_⟩
        have hsegG : closedD2Seg p.1.2 q.1.2 (tOf z) (ht_bd z).1 (ht_bd z).2 = p.1.2 := Subtype.ext (by simp [closedD2Seg, ht0])
        rw [hsegG, show H_top 0 z = ep.1.1 from Subtype.ext (by simp [H_top, h1]), (he_s s p).2.symm]; exact ep.2
      · have ht1 : tOf z = 1 := by simp [tOf, hneg]
        have h1 : γ1 z = eq'.1.1.1 := by
          simp only [γ1, closedD2Seg, ht1, sub_self, zero_smul, one_smul, zero_add]
          rw [← heq_q]; exact (he_s s q).1.symm
        have h2 : γ2 z = eq'.1.1.1 := by simp [γ2, closedD2Seg, ht1]
        refine ⟨h1.trans h2.symm, Or.inr ⟨Subtype.ext (by simp [H_top, h1]), (by rw [← heq_q, (he_s s q).2])⟩, ?_⟩
        have hsegG : closedD2Seg p.1.2 q.1.2 (tOf z) (ht_bd z).1 (ht_bd z).2 = q.1.2 := Subtype.ext (by simp [closedD2Seg, ht1])
        rw [hsegG, show H_top 0 z = eq'.1.1 from Subtype.ext (by simp [H_top, h1]),
          show q.1.2 = eq'.1.2 by rw [← heq_q, (he_s s q).2]]
        exact eq'.2
    have hH_cont : Continuous H_fun := by
      have ht_c : Continuous tOf :=
        (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)).div_const 2
      have hseg_c (a b : ClosedD2) : Continuous (fun z : BoundaryS1 =>
          closedD2Seg a b (tOf z) (ht_bd z).1 (ht_bd z).2) :=
        (((continuous_const.sub ht_c).smul continuous_const).add (ht_c.smul continuous_const)).subtype_mk _
      have hγ1_c : Continuous γ1 := by
        have hφ_c : ContinuousOn (TB.φ_s s) (Metric.closedBall (TB.c_s s) (TB.R_s s)) :=
          (TB.hφ_cd s).continuousOn.mono (Metric.closedBall_subset_ball (by linarith [TB.hδ_pos s]))
        exact hφ_c.comp_continuous (continuous_subtype_val.comp (hseg_c p.1.1 q.1.1)) hseg_in_B
      have hγ2_c : Continuous γ2 := continuous_subtype_val.comp (hseg_c ep.1.1 eq'.1.1)
      have hHtop_c : Continuous (fun x : unitInterval × BoundaryS1 => H_top x.1 x.2) :=
        ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hγ1_c.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul (hγ2_c.comp continuous_snd)))).subtype_mk _
      refine Continuous.if_le ((SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s)).continuous.comp hHtop_c)
        ((sep.M_B1 m).disc.core.continuous.comp ((hseg_c p.1.2 q.1.2).comp continuous_snd))
        continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd))
        fun x hx => ?_
      have h1 := hγ_end x.2 hx.symm
      have htop_eq : H_top x.1 x.2 = H_top 0 x.2 := Subtype.ext (by
        change (1 - x.1.1) • γ1 x.2 + x.1.1 • γ2 x.2 = (1 - 0) • γ1 x.2 + (0 : ℝ) • γ2 x.2
        rw [h1.1]; module)
      rw [htop_eq]; exact h1.2.2
    let H_hom : C(unitInterval × BoundaryS1, M) := ⟨H_fun, hH_cont⟩
    have hH0 (z : BoundaryS1) : H_hom (0, z) =
        whitneySegLoop D_sph.disc.core (sep.M_B1 m).disc.core p.1.1 q.1.1 p.1.2 q.1.2 p.2.1 q.2.1 z := by
      change H_fun (0, z) = _; dsimp only [H_fun, whitneySegLoop, ContinuousMap.coe_mk]
      split_ifs
      · rw [hCore_slice s _ (hseg_in_B z)]; congr 1; apply Subtype.ext
        change (1 - (0 : ℝ)) • γ1 z + (0 : ℝ) • γ2 z = γ1 z; simp
      · rfl
    have hH1 (z : BoundaryS1) : H_hom (1, z) = F (boundaryS1ToD2 z) := by
      rw [hF_bdy z]; change H_fun (1, z) = _; dsimp only [H_fun, whitneySegLoop, ContinuousMap.coe_mk]
      split_ifs
      · congr 1; apply Subtype.ext; change (1 - (1 : ℝ)) • γ1 z + (1 : ℝ) • γ2 z = γ2 z; simp
      · congr 1; apply Subtype.ext
        change (1 - tOf z) • p.1.2.1 + tOf z • q.1.2.1 = (1 - tOf z) • ep.1.2.1 + tOf z • eq'.1.2.1
        rw [(he_s s p).2, show q.1.2 = eq'.1.2 by rw [← heq_q, (he_s s q).2]]
    let γ_tgt := whitneySegLoop D_sph.disc.core (sep.M_B1 m).disc.core p.1.1 q.1.1 p.1.2 q.1.2 p.2.1 q.2.1
    obtain ⟨D_new, hD_bdy, hD_sub⟩ := SwarmV5.swarm_glue_disc_and_boundary_homotopy F γ_tgt H_hom hH0 hH1
    let B_hom : Set M := SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) ''
      {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - TB.r₀}
    have hDnew_sub : Set.range D_new ⊆ Set.range F ∪ B_hom := by
      rintro _ ⟨w, rfl⟩
      rcases hD_sub w with hFmem | ⟨⟨τ, z⟩, hHz⟩
      · exact Or.inl hFmem
      · rw [← hHz]; change H_fun (τ, z) ∈ _; dsimp only [H_fun]
        by_cases hz : (0 : ℝ) ≤ (z : Euc 2) 1
        · simp only [hz, ↓reduceIte]; exact Or.inr ⟨H_top τ z, hH_in τ z, rfl⟩
        · simp only [hz, ↓reduceIte]; left; refine ⟨boundaryS1ToD2 z, ?_⟩
          rw [hF_bdy z]; dsimp only [whitneySegLoop, ContinuousMap.coe_mk]; simp only [hz, ↓reduceIte]
          congr 1; apply Subtype.ext
          change (1 - tOf z) • ep.1.2.1 + tOf z • eq'.1.2.1 = (1 - tOf z) • p.1.2.1 + tOf z • q.1.2.1
          rw [(he_s s p).2, show q.1.2 = eq'.1.2 by rw [← heq_q, (he_s s q).2]]
    have hB_clear : Disjoint B_hom (v0Stage4Obs Qv) := TB.hSheet_clear_obs s
    have hB_small : HasControlDiameter r (extra05_r1WhitRadius η_fill) B_hom :=
      (sep.validMB1.hSmall k).mono (by rintro _ ⟨u, _, rfl⟩; exact ⟨(u, TB.o_s s), rfl⟩)
    have hFB_ne : (Set.range F ∩ B_hom).Nonempty := by
      let z0 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]⟩
      have hz0_1 : (0 : ℝ) ≤ (z0 : Euc 2) 1 := by simp [z0]
      refine ⟨H_hom (1, z0), ⟨boundaryS1ToD2 z0, (hH1 z0).symm⟩, ?_⟩
      change H_fun (1, z0) ∈ B_hom; dsimp only [H_fun]; simp only [hz0_1, ↓reduceIte]
      exact ⟨H_top 1 z0, hH_in 1 z0, rfl⟩
    exact ⟨D_new, hD_bdy, (hF_clear.union_left hB_clear).mono_left hDnew_sub,
      (s31s_union_sixth_twelfth_r1Cap η_fill hF_small hB_small hFB_ne).mono hDnew_sub⟩
  refine ⟨{
    finite := hS_all_fin
    inv := inv_all
    involutive := fun p => by
      rcases hBall_cover p with ht | hf
      · rw [hInv_sheet true p ht, hInv_sheet true _ (inv_ball true ⟨p.1, ht⟩).2]
        apply Subtype.ext; change (inv_ball true (inv_ball true ⟨p.1, ht⟩)).1 = p.1
        dsimp only [inv_ball]; rw [(e_s true).apply_symm_apply, (P_sl true).involutive, (e_s true).symm_apply_apply]
      · rw [hInv_sheet false p hf, hInv_sheet false _ (inv_ball false ⟨p.1, hf⟩).2]
        apply Subtype.ext; change (inv_ball false (inv_ball false ⟨p.1, hf⟩)).1 = p.1
        dsimp only [inv_ball]; rw [(e_s false).apply_symm_apply, (P_sl false).involutive, (e_s false).symm_apply_apply]
    no_fixed := fun p hEq => by
      rcases hBall_cover p with ht | hf
      · rw [hInv_sheet true p ht] at hEq
        have hval : (inv_ball true ⟨p.1, ht⟩).1 = p.1 := congrArg Subtype.val hEq
        have h1 : inv_ball true ⟨p.1, ht⟩ = ⟨p.1, ht⟩ := Subtype.ext hval
        exact (P_sl true).no_fixed (e_s true ⟨p.1, ht⟩) (by
          have := congrArg (e_s true) h1; dsimp only [inv_ball] at this; rwa [(e_s true).apply_symm_apply] at this)
      · rw [hInv_sheet false p hf] at hEq
        have hval : (inv_ball false ⟨p.1, hf⟩).1 = p.1 := congrArg Subtype.val hEq
        have h1 : inv_ball false ⟨p.1, hf⟩ = ⟨p.1, hf⟩ := Subtype.ext hval
        exact (P_sl false).no_fixed (e_s false ⟨p.1, hf⟩) (by
          have := congrArg (e_s false) h1; dsimp only [inv_ball] at this; rwa [(e_s false).apply_symm_apply] at this)
    sign_abs := fun p => by
      have h1 (s : Bool) (hs : p.1 ∈ S_ball s) :
          |manifoldTransverseSign4D P.orient (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1.1 p.1.2.1| = 1 := by
        rw [hSign_sheet m s p.1.1 p.1.2 hs.2, abs_mul]
        have hσa : |σ s| = 1 := by rcases hσ_pm s with h | h <;> simp [h]
        have hpa := (P_sl s).sign_abs (e_s s ⟨p.1, hs⟩)
        rw [hσa, one_mul, ← (he_s s ⟨p.1, hs⟩).1, ← (he_s s ⟨p.1, hs⟩).2]; exact hpa
      rcases hBall_cover p with ht | hf; exact h1 true ht; exact h1 false hf
    opposite := fun p => by
      have h1 (s : Bool) (hs : p.1 ∈ S_ball s) :
          manifoldTransverseSign4D P.orient (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc)
              (inv_all p).1.1.1 (inv_all p).1.2.1 =
            -(manifoldTransverseSign4D P.orient (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc)
              p.1.1.1 p.1.2.1) := by
        let q := inv_ball s ⟨p.1, hs⟩
        rw [hInv_sheet s p hs, hSign_sheet m s q.1.1 q.1.2 q.2.2, hSign_sheet m s p.1.1 p.1.2 hs.2]
        have hpo := (P_sl s).opposite (e_s s ⟨p.1, hs⟩)
        have hq_eq : e_s s q = (P_sl s).inv (e_s s ⟨p.1, hs⟩) := (e_s s).apply_symm_apply _
        rw [← (he_s s q).1, ← (he_s s q).2, hq_eq, ← (he_s s ⟨p.1, hs⟩).1, ← (he_s s ⟨p.1, hs⟩).2, hpo, mul_neg]
      rcases hBall_cover p with ht | hf; exact h1 true ht; exact h1 false hf
    hit := fun p => p.2
    fill := fun p => by
      rcases hBall_cover p with ht | hf
      · rw [hInv_sheet true p ht]; exact hFill_sheet true ⟨p.1, ht⟩
      · rw [hInv_sheet false p hf]; exact hFill_sheet false ⟨p.1, hf⟩ }⟩

end S31STwoBallTransport

#print axioms s31s_twoBall_pairing_transport

end Poincare4DModern.Core
