import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1A2A_Sub25SheetThreshAndGraphPullback4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` — Module S32C_08B: Unconditional Convex-Ball Pairing Engine (`P1b`)
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_08B_ConvexBallPairingEngine4D`)

Unconditionally proves the convex-ball pairing transport engine (`P1b`) for `Sub2.5` `ChildB`
(`k_P1: 3 → 2`, ZERO `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):

1. **Pre-Threshold Wrapper (`s32c_exists_sheet_pairing_thresh`)**:
   Re-exports compiled `S31C_04B1A2A.s31c_exists_sheet_pairing_thresh` delivering
   `S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k` purely from `sep.M_B1`.
2. **Constant Jacobian Determinant Sign on Closed Balls (`s32c_det_fderiv_sign_const_on_ball`)**:
   For any `C^∞` map `φ : Euc 2 → Euc 2` on `ball c (R + δ)` with bijective `fderiv ℝ φ z` on
   `closedBall c R`, proves `LinearMap.det (fderiv ℝ φ z).toLinearMap ≠ 0` and constancy of
   `if 0 < det (fderiv ℝ φ z) then (1 : ℤ) else -1` across `closedBall c R`.
3. **Convex-Ball Segment Homotopy (`s32c_whitneySegLoop_convex_homotopy`)**:
   Explicit `Continuous.if_le` homotopy `H : C(unitInterval × BoundaryS1, M)` from
   `whitneySegLoop D_sph.disc.core g z₁ z₂ v₁ v₂` to `whitneySegLoop (swarmDiscSlice ...) g u₁ u₂ v₁ v₂`
   staying in `Set.range F_sl ∪ (swarmDiscSlice '' {‖u‖ ≤ 1/2 - r₀})`.
4. **Two-Ball Pairing Transport (`s32c_twoBall_pairing_transport_of_coreClear`)**:
   Given any `D_sph : SmoothCap4D b_punc` carrying `S32CSub25TwoBallSheetData` and
   `Disjoint (Set.range D_sph.disc.core) (v0Stage4Obs Qv)`, unconditionally proves `hHit_inner`,
   `hHit_transv`, and `extra05_r1CapRadius η_fill`-controlled `SwarmFilledPairing`s against every
   `(sep.M_B1 m).disc.core` via `s32c_union_sixth_twelfth_r1Cap`.
5. **Geom-to-DualSphere Upgrade & `k_P1 = 2` Reduced Assembly**:
   - `s32c_puncturedDualSphere_of_geom`: upgrades ANY `S32CSub25PuncturedDualSphereGeom` directly
     into literal `S31CSub25PuncturedDualSphere` (deriving `v0Stage4Obs` core clearance automatically);
   - `s32c_sub25_P1_dualSphere_of_P1a_P1c : S32CSub25P1a_LocalizedDualSphere → S32CSub25P1c_StraightenAndPuncture → S31CSub25DualSpherePiece` (`k_P1 = 2`);
   - `s32c_sub25_childB_of_P1a_P1c_P2`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Pre-Threshold Re-Export (`P1b.1`) -/

section PreThresholdWrapper

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Unconditional Pre-Threshold Builder (`s32c_exists_sheet_pairing_thresh`)**:
Closes `P1b.1` unconditionally for every label `k : Qv.Q.S.κ` via compiled `S31C_04B1A2A`. -/
theorem s32c_exists_sheet_pairing_thresh
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) :
    Nonempty (S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k) :=
  s31c_exists_sheet_pairing_thresh η_fill Qv hLift S1 sep k

end PreThresholdWrapper

/-! ## Section 2: Constant Jacobian Determinant Sign & Germ-Based Transversality Transfer -/

section JacobianSignAndTransversality

/-- Any bijective continuous linear endomorphism of `Euc 2` has nonzero determinant. -/
lemma s32c_det_ne_zero_of_bijective {L : Euc 2 →L[ℝ] Euc 2} (hbij : Function.Bijective L) :
    LinearMap.det L.toLinearMap ≠ 0 := by
  let eL : Euc 2 ≃ₗ[ℝ] Euc 2 := LinearEquiv.ofBijective L.toLinearMap hbij
  have hmul : LinearMap.det L.toLinearMap * LinearMap.det eL.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : L.toLinearMap.comp eL.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => eL.apply_symm_apply v
    rw [hcomp, LinearMap.det_id]
  exact left_ne_zero_of_mul_eq_one hmul

/-- Explicit 2×2 determinant formula for `L : Euc 2 →L[ℝ] Euc 2` in the standard basis. -/
lemma s32c_det_euc2_formula (L : Euc 2 →L[ℝ] Euc 2) :
    let b2 : Module.Basis (Fin 2) ℝ (Euc 2) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    LinearMap.det L.toLinearMap =
      (L (b2 0)) 0 * (L (b2 1)) 1 - (L (b2 1)) 0 * (L (b2 0)) 1 := by
  intro b2
  rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
  have hrepr : ∀ (i j : Fin 2),
      LinearMap.toMatrix b2 b2 L.toLinearMap i j = (L (b2 j)) i := fun i j => by
    rw [LinearMap.toMatrix_apply]
    rfl
  simp only [hrepr]

/-- **Constant Determinant Sign on `closedBall` (`s32c_det_fderiv_sign_const_on_ball`)**:
If `φ : Euc 2 → Euc 2` is `C^∞` on `ball c (R + δ)` (`R > 0`, `δ > 0`) with bijective derivative
everywhere on `closedBall c R`, then `det (fderiv ℝ φ z)` never vanishes on `closedBall c R` and
its sign `(if 0 < det (fderiv ℝ φ z) then (1 : ℤ) else -1)` is constant on `closedBall c R`. -/
theorem s32c_det_fderiv_sign_const_on_ball
    {φ : Euc 2 → Euc 2} {c : Euc 2} {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ)
    (hcd : ContDiffOn ℝ ∞ φ (Metric.ball c (R + δ)))
    (hbij : ∀ z ∈ Metric.closedBall c R, Function.Bijective (fderiv ℝ φ z)) :
    (∀ z ∈ Metric.closedBall c R, LinearMap.det (fderiv ℝ φ z).toLinearMap ≠ 0) ∧
    (∀ z ∈ Metric.closedBall c R,
      (if 0 < LinearMap.det (fderiv ℝ φ z).toLinearMap then (1 : ℤ) else -1) =
        (if 0 < LinearMap.det (fderiv ℝ φ c).toLinearMap then (1 : ℤ) else -1)) := by
  have hne : ∀ z ∈ Metric.closedBall c R, LinearMap.det (fderiv ℝ φ z).toLinearMap ≠ 0 :=
    fun z hz => s32c_det_ne_zero_of_bijective (hbij z hz)
  refine ⟨hne, fun z hz => ?_⟩
  let d : Euc 2 → ℝ := fun w => LinearMap.det (fderiv ℝ φ w).toLinearMap
  have hsub : Metric.closedBall c R ⊆ Metric.ball c (R + δ) :=
    Metric.closedBall_subset_ball (by linarith)
  have hfd_cont : ContinuousOn (fderiv ℝ φ) (Metric.ball c (R + δ)) :=
    hcd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have hd_cont : ContinuousOn d (Metric.closedBall c R) := by
    let b2 : Module.Basis (Fin 2) ℝ (Euc 2) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hcoord : ∀ (i j : Fin 2),
        ContinuousOn (fun w : Euc 2 => (fderiv ℝ φ w (b2 j)) i) (Metric.closedBall c R) :=
      fun i j =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          ((ContinuousLinearMap.apply ℝ (Euc 2) (b2 j)).continuous)).comp_continuousOn
          (hfd_cont.mono hsub)
    have hform : ContinuousOn (fun w : Euc 2 =>
        (fderiv ℝ φ w (b2 0)) 0 * (fderiv ℝ φ w (b2 1)) 1 -
        (fderiv ℝ φ w (b2 1)) 0 * (fderiv ℝ φ w (b2 0)) 1) (Metric.closedBall c R) :=
      ((hcoord 0 0).mul (hcoord 1 1)).sub ((hcoord 0 1).mul (hcoord 1 0))
    exact hform.congr fun w _ => s32c_det_euc2_formula (fderiv ℝ φ w)
  let seg : ℝ → Euc 2 := fun t => (1 - t) • c + t • z
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ Metric.closedBall c R := fun t ht =>
    (convex_closedBall c R) (Metric.mem_closedBall_self hR.le) hz (by linarith [ht.2]) ht.1 (by ring)
  have hg_cont : ContinuousOn (fun t => d (seg t)) (Set.Icc (0 : ℝ) 1) :=
    hd_cont.comp hseg_cont.continuousOn hseg_mem
  have hg0 : d (seg 0) = d c := by simp [seg]
  have hg1 : d (seg 1) = d z := by simp [seg]
  have hiff : 0 < d z ↔ 0 < d c := by
    constructor
    · intro hdz
      by_contra hnot
      have hdc_le : d c ≤ 0 := not_lt.mp hnot
      have h0mem : (0 : ℝ) ∈ Set.Icc (d (seg 0)) (d (seg 1)) := by
        rw [hg0, hg1]; exact ⟨hdc_le, hdz.le⟩
      obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont h0mem
      exact hne (seg t) (hseg_mem t ht) hgt
    · intro hdc
      by_contra hnot
      have hdz_le : d z ≤ 0 := not_lt.mp hnot
      have h0mem : (0 : ℝ) ∈ Set.Icc (d (seg 1)) (d (seg 0)) := by
        rw [hg0, hg1]; exact ⟨hdz_le, hdc.le⟩
      obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont h0mem
      exact hne (seg t) (hseg_mem t ht) hgt
  by_cases hc : 0 < d c
  · simp [d, hc, hiff.mpr hc]
  · have hz' : ¬ 0 < d z := fun h => hc (hiff.mp h)
    simp [d, hc, hz']

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Chart differentiability of any constant-offset slice `x ↦ D.extMap (euc2ProdToEuc4 (x, o))`
of a `CInfFramedDisc`. -/
lemma s32c_discOffsetCore_chart_diff
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) (o x : Euc 2) :
    DifferentiableAt ℝ
      (chartAt Euc4 (D.extMap (euc2ProdToEuc4 (x, o))) ∘
        fun u : Euc 2 => D.extMap (euc2ProdToEuc4 (u, o))) x := by
  let α : Euc 2 → M := fun u => D.extMap (euc2ProdToEuc4 (u, o))
  have hcd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α x :=
    D.contMDiff_extMap.contMDiffAt.comp x
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
  have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (α x)) (α x) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
  exact (contMDiffAt_iff_contDiffAt.mp (hch.comp x hcd)).differentiableAt (by simp)

/-- Germ-based sign and transversality transfer under a local diffeomorphism `φ : Euc 2 → Euc 2`
on the left argument of `manifoldTransverseSign4D` and `IsManifoldTransverseAt 4`. -/
lemma s32c_sign_and_transv_comp_left_of_germ
    (orient : SmoothOrientation4D M)
    {f α β : Euc 2 → M} {φ : Euc 2 → Euc 2} {z y : Euc 2}
    (hgerm : f =ᶠ[𝓝 z] α ∘ φ)
    (hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (φ z)) ∘ α) (φ z))
    (hφ_diff : DifferentiableAt ℝ φ z)
    (hφ_bij : Function.Bijective (fderiv ℝ φ z)) :
    manifoldTransverseSign4D orient f β z y =
      (if 0 < LinearMap.det (fderiv ℝ φ z).toLinearMap then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient α β (φ z) y ∧
    (IsManifoldTransverseAt 4 α β (φ z) y → IsManifoldTransverseAt 4 f β z y) := by
  have hdet_ne : LinearMap.det (fderiv ℝ φ z).toLinearMap ≠ 0 :=
    s32c_det_ne_zero_of_bijective hφ_bij
  have hpt : f z = α (φ z) := hgerm.self_of_nhds
  have hsgn_germ : manifoldTransverseSign4D orient f β z y =
      manifoldTransverseSign4D orient (α ∘ φ) β z y :=
    SwarmV5.swarm_sign_congr_germ orient hgerm Filter.EventuallyEq.rfl
  have hsgn : manifoldTransverseSign4D orient f β z y =
      (if 0 < LinearMap.det (fderiv ℝ φ z).toLinearMap then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient α β (φ z) y := by
    rw [hsgn_germ]
    exact manifoldTransverseSign4D_comp_diffeo_left orient hα_diff hφ_diff hdet_ne
  refine ⟨hsgn, fun hTr => ?_⟩
  unfold IsManifoldTransverseAt at hTr ⊢
  rw [hpt]
  have hfd_eq : fderiv ℝ (chartAt Euc4 (α (φ z)) ∘ f) z =
      (fderiv ℝ (chartAt Euc4 (α (φ z)) ∘ α) (φ z)).comp (fderiv ℝ φ z) := by
    have hev : (chartAt Euc4 (α (φ z)) ∘ f) =ᶠ[𝓝 z] (chartAt Euc4 (α (φ z)) ∘ α) ∘ φ :=
      hgerm.fun_comp _
    rw [hev.fderiv_eq, fderiv_comp z hα_diff hφ_diff]
  have hrange : LinearMap.range (fderiv ℝ (chartAt Euc4 (α (φ z)) ∘ f) z).toLinearMap =
      LinearMap.range (fderiv ℝ (chartAt Euc4 (α (φ z)) ∘ α) (φ z)).toLinearMap := by
    rw [hfd_eq]
    change LinearMap.range ((fderiv ℝ _ _).toLinearMap.comp (fderiv ℝ φ z).toLinearMap) = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hφ_bij.2)]
  intro hEq'
  have hTr' := hTr hEq'
  change LinearMap.range (fderiv ℝ _ _).toLinearMap ⊔ LinearMap.range (fderiv ℝ _ _).toLinearMap = ⊤ at hTr' ⊢
  rwa [hrange]

end JacobianSignAndTransversality

/-! ## Section 3: Convex-Ball Segment Homotopy for `whitneySegLoop` -/

section ConvexSegmentHomotopy

/-- **Convex-Ball Straight-Segment Homotopy (`s32c_whitneySegLoop_convex_homotopy`)**:
Given `f_D, f_sl, g : C(ClosedD2, M)` with `f_D = f_sl ∘ φ` on convex `closedBall c R ⊆ ball 0 (1/2)`
mapping into `closedBall 0 (1/2 - r₀)`, constructs an explicit continuous homotopy
`H : C(unitInterval × BoundaryS1, M)` from `whitneySegLoop f_D g z₁ z₂ v₁ v₂` (at `λ = 0`) to
`whitneySegLoop f_sl g u₁ u₂ v₁ v₂` (at `λ = 1`) that is constant on the lower semicircle `z 1 ≤ 0`
and stays in `f_sl '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1/2 - r₀}` on the upper semicircle `z 1 ≥ 0`. -/
theorem s32c_whitneySegLoop_convex_homotopy
    {M : Type} [TopologicalSpace M]
    (f_D f_sl g : C(ClosedD2, M))
    {c : Euc 2} {R r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1 / 2)
    {φ : Euc 2 → Euc 2}
    (hφ_cont : ContinuousOn φ (Metric.closedBall c R))
    (hφ_sub : ∀ z ∈ Metric.closedBall c R, ‖φ z‖ ≤ 1 / 2 - r₀)
    (hAgree : ∀ (z : ClosedD2) (hz : z.1 ∈ Metric.closedBall c R),
      f_D z = f_sl ⟨φ z.1, mem_closedBall_zero_iff.mpr ((hφ_sub z.1 hz).trans (by linarith))⟩)
    {z₁ z₂ u₁ u₂ v₁ v₂ : ClosedD2}
    (hz₁ : z₁.1 ∈ Metric.closedBall c R) (hz₂ : z₂.1 ∈ Metric.closedBall c R)
    (hu₁ : u₁.1 = φ z₁.1) (hu₂ : u₂.1 = φ z₂.1)
    (hD₁ : f_D z₁ = g v₁) (hD₂ : f_D z₂ = g v₂)
    (hsl₁ : f_sl u₁ = g v₁) (hsl₂ : f_sl u₂ = g v₂) :
    ∃ H : C(unitInterval × BoundaryS1, M),
      (∀ z : BoundaryS1, H (0, z) = whitneySegLoop f_D g z₁ z₂ v₁ v₂ hD₁ hD₂ z) ∧
      (∀ z : BoundaryS1, H (1, z) = whitneySegLoop f_sl g u₁ u₂ v₁ v₂ hsl₁ hsl₂ z) ∧
      (∀ p : unitInterval × BoundaryS1,
        H p ∈ Set.range (whitneySegLoop f_sl g u₁ u₂ v₁ v₂ hsl₁ hsl₂) ∨
        H p ∈ f_sl '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀}) := by
  have ht_bounds : ∀ z : BoundaryS1, 0 ≤ (1 - (z : Euc 2) 0) / 2 ∧ (1 - (z : Euc 2) 0) / 2 ≤ 1 := fun z => by
    have h0 : |(z : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] using PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2)
    have h0' := abs_le.mp h0
    exact ⟨by linarith, by linarith⟩
  let tFun : BoundaryS1 → ℝ := fun z => (1 - (z : Euc 2) 0) / 2
  have ht_cont : Continuous tFun :=
    (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)).div_const 2
  let segZ : BoundaryS1 → ClosedD2 := fun z => closedD2Seg z₁ z₂ (tFun z) (ht_bounds z).1 (ht_bounds z).2
  let segU : BoundaryS1 → ClosedD2 := fun z => closedD2Seg u₁ u₂ (tFun z) (ht_bounds z).1 (ht_bounds z).2
  let segV : BoundaryS1 → ClosedD2 := fun z => closedD2Seg v₁ v₂ (tFun z) (ht_bounds z).1 (ht_bounds z).2
  have hsegZ_mem : ∀ z : BoundaryS1, (segZ z).1 ∈ Metric.closedBall c R := fun z => by
    have htz := ht_bounds z
    exact (convex_closedBall c R) hz₁ hz₂ (a := 1 - tFun z) (b := tFun z)
      (by show 0 ≤ 1 - (1 - (z : Euc 2) 0) / 2; linarith [htz.2]) htz.1 (by ring)
  have hsegU_norm : ∀ z : BoundaryS1, ‖(segU z).1‖ ≤ 1 / 2 - r₀ := fun z => by
    have htz := ht_bounds z
    have h1 : ‖(u₁ : Euc 2)‖ ≤ 1 / 2 - r₀ := hu₁ ▸ hφ_sub z₁.1 hz₁
    have h2 : ‖(u₂ : Euc 2)‖ ≤ 1 / 2 - r₀ := hu₂ ▸ hφ_sub z₂.1 hz₂
    have hmem : (segU z).1 ∈ Metric.closedBall (0 : Euc 2) (1 / 2 - r₀) :=
      (convex_closedBall (0 : Euc 2) (1 / 2 - r₀))
        (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2)
        (a := 1 - tFun z) (b := tFun z)
        (by show 0 ≤ 1 - (1 - (z : Euc 2) 0) / 2; linarith [htz.2]) htz.1 (by ring)
    exact mem_closedBall_zero_iff.mp hmem
  let wVec : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (1 - (p.1 : ℝ)) • φ (segZ p.2).1 + (p.1 : ℝ) • (segU p.2).1
  have hw_norm : ∀ p : unitInterval × BoundaryS1, ‖wVec p‖ ≤ 1 / 2 - r₀ := fun p => by
    have h1 : φ (segZ p.2).1 ∈ Metric.closedBall (0 : Euc 2) (1 / 2 - r₀) :=
      mem_closedBall_zero_iff.mpr (hφ_sub _ (hsegZ_mem p.2))
    have h2 : (segU p.2).1 ∈ Metric.closedBall (0 : Euc 2) (1 / 2 - r₀) :=
      mem_closedBall_zero_iff.mpr (hsegU_norm p.2)
    have hmem : wVec p ∈ Metric.closedBall (0 : Euc 2) (1 / 2 - r₀) :=
      (convex_closedBall (0 : Euc 2) (1 / 2 - r₀)) h1 h2
        (a := 1 - (p.1 : ℝ)) (b := (p.1 : ℝ))
        (by linarith [p.1.2.2]) p.1.2.1 (by ring)
    exact mem_closedBall_zero_iff.mp hmem
  let wPt : unitInterval × BoundaryS1 → ClosedD2 := fun p =>
    ⟨wVec p, mem_closedBall_zero_iff.mpr ((hw_norm p).trans (by linarith))⟩
  have hsegZ_cont : Continuous (fun z : BoundaryS1 => (segZ z).1) :=
    ((continuous_const.sub ht_cont).smul continuous_const).add (ht_cont.smul continuous_const)
  have hsegU_cont : Continuous (fun z : BoundaryS1 => (segU z).1) :=
    ((continuous_const.sub ht_cont).smul continuous_const).add (ht_cont.smul continuous_const)
  have hsegV_cont : Continuous segV :=
    Continuous.subtype_mk (((continuous_const.sub ht_cont).smul continuous_const).add
      (ht_cont.smul continuous_const)) _
  have hφsegZ_cont : Continuous (fun z : BoundaryS1 => φ (segZ z).1) :=
    hφ_cont.comp_continuous hsegZ_cont hsegZ_mem
  have hwPt_cont : Continuous wPt := by
    refine Continuous.subtype_mk ?_ _
    have hl_cont : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub hl_cont).smul (hφsegZ_cont.comp continuous_snd)).add
      (hl_cont.smul (hsegU_cont.comp continuous_snd))
  have hH_cont : Continuous (fun p : unitInterval × BoundaryS1 =>
      if (0 : ℝ) ≤ (p.2 : Euc 2) 1 then f_sl (wPt p) else g (segV p.2)) := by
    refine Continuous.if_le (f_sl.continuous.comp hwPt_cont)
      (g.continuous.comp (hsegV_cont.comp continuous_snd))
      continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) ?_
    rintro ⟨lam, z⟩ hz
    have hsq : ((z : Euc 2) 0) ^ 2 + ((z : Euc 2) 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (z : Euc 2)
      rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp z.2] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have h0sq : ((z : Euc 2) 0) ^ 2 = 1 := by nlinarith [hz]
    rcases sq_eq_one_iff.mp h0sq with hpos | hneg
    · have hZ : segZ z = z₁ := Subtype.ext (by simp [segZ, closedD2Seg, tFun, hpos])
      have hU : segU z = u₁ := Subtype.ext (by simp [segU, closedD2Seg, tFun, hpos])
      have hV : segV z = v₁ := Subtype.ext (by simp [segV, closedD2Seg, tFun, hpos])
      have hW : wPt (lam, z) = u₁ := by
        apply Subtype.ext
        change (1 - (lam : ℝ)) • φ (segZ z).1 + (lam : ℝ) • (segU z).1 = u₁.1
        rw [hZ, hU, ← hu₁, ← add_smul]
        simp
      rw [hW, hV, hsl₁]
    · have hZ : segZ z = z₂ := Subtype.ext (by simp [segZ, closedD2Seg, tFun, hneg])
      have hU : segU z = u₂ := Subtype.ext (by simp [segU, closedD2Seg, tFun, hneg])
      have hV : segV z = v₂ := Subtype.ext (by simp [segV, closedD2Seg, tFun, hneg])
      have hW : wPt (lam, z) = u₂ := by
        apply Subtype.ext
        change (1 - (lam : ℝ)) • φ (segZ z).1 + (lam : ℝ) • (segU z).1 = u₂.1
        rw [hZ, hU, ← hu₂, ← add_smul]
        simp
      rw [hW, hV, hsl₂]
  let H : C(unitInterval × BoundaryS1, M) := ⟨_, hH_cont⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then f_sl (wPt (0, z)) else g (segV z)) =
      if (0 : ℝ) ≤ (z : Euc 2) 1 then f_D (segZ z) else g (segV z)
    split_ifs with h
    · have hW0 : wPt (0, z) = ⟨φ (segZ z).1,
          mem_closedBall_zero_iff.mpr ((hφ_sub _ (hsegZ_mem z)).trans (by linarith))⟩ := by
        apply Subtype.ext
        change (1 - (0 : ℝ)) • φ (segZ z).1 + (0 : ℝ) • (segU z).1 = φ (segZ z).1
        simp
      rw [hW0, hAgree (segZ z) (hsegZ_mem z)]
    · rfl
  · intro z
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then f_sl (wPt (1, z)) else g (segV z)) =
      if (0 : ℝ) ≤ (z : Euc 2) 1 then f_sl (segU z) else g (segV z)
    split_ifs with h
    · have hW1 : wPt (1, z) = segU z := by
        apply Subtype.ext
        change (1 - (1 : ℝ)) • φ (segZ z).1 + (1 : ℝ) • (segU z).1 = (segU z).1
        simp
      rw [hW1]
    · rfl
  · rintro ⟨lam, z⟩
    by_cases h : (0 : ℝ) ≤ (z : Euc 2) 1
    · refine Or.inr ⟨wPt (lam, z), hw_norm (lam, z), ?_⟩
      change f_sl (wPt (lam, z)) =
        if (0 : ℝ) ≤ (z : Euc 2) 1 then f_sl (wPt (lam, z)) else g (segV z)
      simp only [h, ↓reduceIte]
    · refine Or.inl ⟨z, ?_⟩
      change (if (0 : ℝ) ≤ (z : Euc 2) 1 then f_sl (segU z) else g (segV z)) =
        if (0 : ℝ) ≤ (z : Euc 2) 1 then f_sl (wPt (lam, z)) else g (segV z)
      simp only [h, ↓reduceIte]

end ConvexSegmentHomotopy

/-! ## Section 4: Two-Ball Pairing Transport Engine & `k_P1 = 2` Reduced Assembly -/

section TwoBallPairingEngine

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Unconditional Two-Ball Pairing Transport (`s32c_twoBall_pairing_transport_of_coreClear`)**:
Given ANY punctured dual-sphere cap `D_sph : SmoothCap4D b_punc` carrying
`TB : S32CSub25TwoBallSheetData` and core obstacle clearance
`hCore_obs : Disjoint (Set.range D_sph.disc.core) (v0Stage4Obs Qv)`, unconditionally delivers
`hHit_inner`, `hHit_transv`, and `extra05_r1CapRadius η_fill`-controlled `SwarmFilledPairing`s
against every `(sep.M_B1 m).disc.core`! -/
theorem s32c_twoBall_pairing_transport_of_coreClear
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k : Qv.Q.S.κ)
    (Th : S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k)
    {b_punc : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (D_sph : SmoothCap4D b_punc)
    (TB : S32CSub25TwoBallSheetData Qv hLift S1 sep k Th D_sph)
    (hCore_obs : Disjoint (Set.range D_sph.disc.core) (v0Stage4Obs Qv)) :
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
  have hr₀_lt_half : TB.r₀ < 1 / 2 := lt_of_le_of_lt TB.hr₀_le (Th.hr_lt.trans (by norm_num))
  -- Helper: on `closedBall (c_s s) (R_s s)`, `φ_s s z` lands in `closedBall 0 (1/2 - r₀) ⊆ ClosedD2`.
  have hφ_norm : ∀ (s : Bool) (z : Euc 2), z ∈ Metric.closedBall (TB.c_s s) (TB.R_s s) →
      ‖TB.φ_s s z‖ ≤ 1 / 2 - TB.r₀ := fun s z hz => by
    have hmem : TB.φ_s s z ∈ Metric.closedBall (0 : Euc 2) (1 / 2 - TB.r₀) := by
      rw [← TB.hφ_image s]; exact ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.mp hmem
  have hφ_norm_open : ∀ (s : Bool) (z : Euc 2), z ∈ Metric.ball (TB.c_s s) (TB.R_s s) →
      ‖TB.φ_s s z‖ < 1 / 2 - TB.r₀ := fun s z hz => by
    have hmem : TB.φ_s s z ∈ Metric.ball (0 : Euc 2) (1 / 2 - TB.r₀) := by
      rw [← TB.hφ_image_open s]; exact ⟨z, hz, rfl⟩
    exact mem_ball_zero_iff.mp hmem
  -- Helper: agreement in `swarmDiscSlice` form.
  have hAgree_sl : ∀ (s : Bool) (z : ClosedD2) (hz : z.1 ∈ Metric.closedBall (TB.c_s s) (TB.R_s s)),
      D_sph.disc.core z = SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s)
        ⟨TB.φ_s s z.1, mem_closedBall_zero_iff.mpr ((hφ_norm s z.1 hz).trans (by linarith [TB.hr₀_pos]))⟩ :=
    fun s z hz => by
      have hz_eq : z = ⟨z.1, Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) (TB.hBall_half s hz))⟩ :=
        Subtype.ext rfl
      conv_lhs => rw [hz_eq]
      rw [TB.hAgree_ball s z.1 hz]
      exact (sep.M_B1 k).disc.extMap_eq (⟨TB.φ_s s z.1, _⟩, TB.o_s s)
  -- Helper: `swarmDiscSlice '' {‖u‖ ≤ 1/2 - r₀} ⊆ Set.range D_sph.disc.core`, hence clears `v0Stage4Obs Qv`!
  have hSheet_obs_clear : ∀ (s : Bool),
      Disjoint (SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) ''
        {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - TB.r₀}) (v0Stage4Obs Qv) := fun s => by
    refine hCore_obs.mono_left ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu_mem : u.1 ∈ TB.φ_s s '' Metric.closedBall (TB.c_s s) (TB.R_s s) := by
      rw [TB.hφ_image s]; exact mem_closedBall_zero_iff.mpr hu
    obtain ⟨z, hz, hφz⟩ := hu_mem
    let zD : ClosedD2 := ⟨z, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) (TB.hBall_half s hz))⟩
    refine ⟨zD, ?_⟩
    rw [hAgree_sl s zD hz]
    congr 1; exact Subtype.ext hφz
  -- Constant determinant sign `σ_s s ∈ {+1, -1}` on `closedBall (c_s s) (R_s s)`.
  have hDet_const : ∀ s : Bool,
      (∀ z ∈ Metric.closedBall (TB.c_s s) (TB.R_s s),
        LinearMap.det (fderiv ℝ (TB.φ_s s) z).toLinearMap ≠ 0) ∧
      (∀ z ∈ Metric.closedBall (TB.c_s s) (TB.R_s s),
        (if 0 < LinearMap.det (fderiv ℝ (TB.φ_s s) z).toLinearMap then (1 : ℤ) else -1) =
          (if 0 < LinearMap.det (fderiv ℝ (TB.φ_s s) (TB.c_s s)).toLinearMap then (1 : ℤ) else -1)) :=
    fun s => s32c_det_fderiv_sign_const_on_ball (TB.hR_pos s) (TB.hδ_pos s) (TB.hφ_cd s) (TB.hφ_bij s)
  let σ : Bool → ℤ := fun s =>
    if 0 < LinearMap.det (fderiv ℝ (TB.φ_s s) (TB.c_s s)).toLinearMap then (1 : ℤ) else -1
  have hσ_abs : ∀ s : Bool, |σ s| = 1 := fun s => by
    dsimp only [σ]; split_ifs <;> norm_num
  -- Pointwise sign and transversality transfer at any `z ∈ ball (c_s s) (R_s s)`.
  have hLoc_sgn_tr : ∀ (m : Qv.Q.S.κ) (s : Bool) (z v : ClosedD2)
      (hz : z.1 ∈ Metric.ball (TB.c_s s) (TB.R_s s)),
      manifoldTransverseSign4D P.orient (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) z.1 v.1 =
        σ s * manifoldTransverseSign4D P.orient
          (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, (TB.o_s s).1)))
          (discCoreMap4D (sep.M_B1 m).disc) (TB.φ_s s z.1) v.1 ∧
      (IsManifoldTransverseAt 4
        (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, (TB.o_s s).1)))
        (discCoreMap4D (sep.M_B1 m).disc) (TB.φ_s s z.1) v.1 →
        IsManifoldTransverseAt 4 (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) z.1 v.1) := by
    intro m s z v hz
    have hz_cl : z.1 ∈ Metric.closedBall (TB.c_s s) (TB.R_s s) := Metric.ball_subset_closedBall hz
    have hz_big : z.1 ∈ Metric.ball (TB.c_s s) (TB.R_s s + TB.δ_s s) :=
      Metric.ball_subset_ball (by linarith [TB.hδ_pos s]) hz
    have hφ_diff : DifferentiableAt ℝ (TB.φ_s s) z.1 :=
      ((TB.hφ_cd s).contDiffAt (Metric.isOpen_ball.mem_nhds hz_big)).differentiableAt (by simp)
    have hres := s32c_sign_and_transv_comp_left_of_germ P.orient
      (α := fun u : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (u, (TB.o_s s).1)))
      (β := discCoreMap4D (sep.M_B1 m).disc)
      (φ := TB.φ_s s) (z := z.1) (y := v.1)
      (TB.hAgree_germ s z.1 hz)
      (s32c_discOffsetCore_chart_diff (sep.M_B1 k).disc (TB.o_s s).1 (TB.φ_s s z.1))
      hφ_diff (TB.hφ_bij s z.1 hz_cl)
    refine ⟨?_, hres.2⟩
    rw [hres.1, (hDet_const s).2 z.1 hz_cl]
  -- 1. `hHit_inner`:
  have hHit_inner : ∀ m (z v : ClosedD2), D_sph.disc.core z = (sep.M_B1 m).disc.core v →
      ‖(z : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 := fun m z v hEq => by
    have hball := TB.hHits_in_balls m z v hEq
    have hHandle : ∀ s : Bool, z.1 ∈ Metric.ball (TB.c_s s) (TB.R_s s) →
        ‖(z : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 := fun s hz => by
      have hz_cl : z.1 ∈ Metric.closedBall (TB.c_s s) (TB.R_s s) := Metric.ball_subset_closedBall hz
      have hz_half : ‖(z : Euc 2)‖ < 1 / 2 := mem_ball_zero_iff.mp (TB.hBall_half s hz_cl)
      have hEq_sl : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s)
          ⟨TB.φ_s s z.1, mem_closedBall_zero_iff.mpr ((hφ_norm s z.1 hz_cl).trans (by linarith [TB.hr₀_pos]))⟩ =
          (sep.M_B1 m).disc.core v := by
        rw [← hAgree_sl s z hz_cl]; exact hEq
      have hv := (Th.hSlice_hit_inner m (TB.o_s s) (TB.ho_pos s) (TB.ho_lt s) _ v hEq_sl).2
      exact ⟨hz_half, hv⟩
    rcases hball with hT | hF
    · exact hHandle true hT
    · exact hHandle false hF
  -- 2. `hHit_transv`:
  have hHit_transv : ∀ m (z v : ClosedD2), D_sph.disc.core z = (sep.M_B1 m).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) z.1 v.1 :=
    fun m z v hEq => by
      have hHandle : ∀ s : Bool, z.1 ∈ Metric.ball (TB.c_s s) (TB.R_s s) →
          IsManifoldTransverseAt 4 (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) z.1 v.1 :=
        fun s hz => by
          have hz_cl : z.1 ∈ Metric.closedBall (TB.c_s s) (TB.R_s s) := Metric.ball_subset_closedBall hz
          have hEq_sl : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s)
              ⟨TB.φ_s s z.1, mem_closedBall_zero_iff.mpr ((hφ_norm s z.1 hz_cl).trans (by linarith [TB.hr₀_pos]))⟩ =
              (sep.M_B1 m).disc.core v := by
            rw [← hAgree_sl s z hz_cl]; exact hEq
          have hTr_sl := Th.hSlice_hit_transv m (TB.o_s s) (TB.ho_pos s) (TB.ho_lt s) _ v hEq_sl
          exact (hLoc_sgn_tr m s z v hz).2 hTr_sl
      rcases TB.hHits_in_balls m z v hEq with hT | hF
      · exact hHandle true hT
      · exact hHandle false hF
  refine ⟨hHit_inner, hHit_transv, fun m => ?_⟩
  -- 3. `hPair` for fixed `m : Qv.Q.S.κ`:
  obtain ⟨P_T⟩ := Th.hSlice_pair m (TB.o_s true) (TB.ho_pos true) (TB.ho_lt true)
  obtain ⟨P_F⟩ := Th.hSlice_pair m (TB.o_s false) (TB.ho_pos false) (TB.ho_lt false)
  let S_tot : Set (ClosedD2 × ClosedD2) :=
    {p : ClosedD2 × ClosedD2 | D_sph.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
  let S_sl : Bool → Set (ClosedD2 × ClosedD2) := fun s =>
    {p : ClosedD2 × ClosedD2 |
      SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) p.1 = (sep.M_B1 m).disc.core p.2}
  let sgn_tot : ClosedD2 × ClosedD2 → ℤ := fun p =>
    manifoldTransverseSign4D P.orient (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1
  let sgn_sl : Bool → ClosedD2 × ClosedD2 → ℤ := fun s p =>
    manifoldTransverseSign4D P.orient
      (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, (TB.o_s s).1)))
      (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1
  -- Sheet-specific preimage map `liftPt s : S_sl s → S_tot` landing in `ball (c_s s) (R_s s)`.
  have hPre_ex : ∀ (s : Bool) (q : S_sl s),
      ∃ z : Euc 2, z ∈ Metric.ball (TB.c_s s) (TB.R_s s) ∧ TB.φ_s s z = q.1.1.1 := fun s q => by
    have hq_norm : ‖(q.1.1 : Euc 2)‖ < 1 / 2 - TB.r₀ :=
      lt_of_lt_of_le (Th.hSlice_hit_inner m (TB.o_s s) (TB.ho_pos s) (TB.ho_lt s) q.1.1 q.1.2 q.2).1
        (by linarith [TB.hr₀_le])
    have hmem : q.1.1.1 ∈ TB.φ_s s '' Metric.ball (TB.c_s s) (TB.R_s s) := by
      rw [TB.hφ_image_open s]; exact mem_ball_zero_iff.mpr hq_norm
    exact hmem
  let liftPt (s : Bool) (q : S_sl s) : S_tot :=
    let z := Classical.choose (hPre_ex s q)
    let hz := (Classical.choose_spec (hPre_ex s q)).1
    let hφz := (Classical.choose_spec (hPre_ex s q)).2
    let zD : ClosedD2 := ⟨z, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (TB.hBall_half s (Metric.ball_subset_closedBall hz)))⟩
    ⟨(zD, q.1.2), by
      change D_sph.disc.core zD = (sep.M_B1 m).disc.core q.1.2
      rw [hAgree_sl s zD (Metric.ball_subset_closedBall hz)]
      have hu_eq : (⟨TB.φ_s s zD.1, mem_closedBall_zero_iff.mpr
          ((hφ_norm s zD.1 (Metric.ball_subset_closedBall hz)).trans (by linarith [TB.hr₀_pos]))⟩ :
          ClosedD2) = q.1.1 := Subtype.ext hφz
      rw [hu_eq]; exact q.2⟩
  have hlift_ball : ∀ (s : Bool) (q : S_sl s),
      (liftPt s q).1.1.1 ∈ Metric.ball (TB.c_s s) (TB.R_s s) := fun s q =>
    (Classical.choose_spec (hPre_ex s q)).1
  have hlift_phi : ∀ (s : Bool) (q : S_sl s),
      TB.φ_s s (liftPt s q).1.1.1 = q.1.1.1 := fun s q =>
    (Classical.choose_spec (hPre_ex s q)).2
  have hlift_snd : ∀ (s : Bool) (q : S_sl s), (liftPt s q).1.2 = q.1.2 := fun _ _ => rfl
  -- Forward decomposition `S_tot → S_sl true ⊕ S_sl false`.
  let toSum : S_tot → S_sl true ⊕ S_sl false := fun p =>
    if hT : p.1.1.1 ∈ Metric.ball (TB.c_s true) (TB.R_s true) then
      Sum.inl ⟨(⟨TB.φ_s true p.1.1.1, mem_closedBall_zero_iff.mpr
          ((hφ_norm true p.1.1.1 (Metric.ball_subset_closedBall hT)).trans (by linarith [TB.hr₀_pos]))⟩,
        p.1.2), by
          change SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s true) _ = (sep.M_B1 m).disc.core p.1.2
          rw [← hAgree_sl true p.1.1 (Metric.ball_subset_closedBall hT)]; exact p.2⟩
    else
      have hF : p.1.1.1 ∈ Metric.ball (TB.c_s false) (TB.R_s false) :=
        (TB.hHits_in_balls m p.1.1 p.1.2 p.2).resolve_left hT
      Sum.inr ⟨(⟨TB.φ_s false p.1.1.1, mem_closedBall_zero_iff.mpr
          ((hφ_norm false p.1.1.1 (Metric.ball_subset_closedBall hF)).trans (by linarith [TB.hr₀_pos]))⟩,
        p.1.2), by
          change SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s false) _ = (sep.M_B1 m).disc.core p.1.2
          rw [← hAgree_sl false p.1.1 (Metric.ball_subset_closedBall hF)]; exact p.2⟩
  let ofSum : S_sl true ⊕ S_sl false → S_tot := Sum.elim (liftPt true) (liftPt false)
  have hnotT_of_F : ∀ z : Euc 2, z ∈ Metric.ball (TB.c_s false) (TB.R_s false) →
      z ∉ Metric.ball (TB.c_s true) (TB.R_s true) := fun z hF hT =>
    Set.disjoint_left.mp TB.hBalls_disj (Metric.ball_subset_closedBall hT) (Metric.ball_subset_closedBall hF)
  let e_tot : S_tot ≃ S_sl true ⊕ S_sl false :=
    { toFun := toSum
      invFun := ofSum
      left_inv := fun p => by
        dsimp only [toSum, ofSum]
        split_ifs with hT
        · dsimp only [Sum.elim_inl]
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext
            exact TB.hφ_inj true (Metric.ball_subset_closedBall (hlift_ball true _))
              (Metric.ball_subset_closedBall hT) (hlift_phi true _)
          · rfl
        · have hF : p.1.1.1 ∈ Metric.ball (TB.c_s false) (TB.R_s false) :=
            (TB.hHits_in_balls m p.1.1 p.1.2 p.2).resolve_left hT
          dsimp only [Sum.elim_inr]
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext
            exact TB.hφ_inj false (Metric.ball_subset_closedBall (hlift_ball false _))
              (Metric.ball_subset_closedBall hF) (hlift_phi false _)
          · rfl
      right_inv := fun x => by
        rcases x with q | q
        · dsimp only [ofSum, Sum.elim_inl, toSum]
          simp only [hlift_ball true q, ↓reduceDIte]
          congr 1; apply Subtype.ext; apply Prod.ext
          · exact Subtype.ext (hlift_phi true q)
          · rfl
        · dsimp only [ofSum, Sum.elim_inr, toSum]
          simp only [hnotT_of_F _ (hlift_ball false q), ↓reduceDIte]
          congr 1; apply Subtype.ext; apply Prod.ext
          · exact Subtype.ext (hlift_phi false q)
          · rfl }
  -- Sheet-preserving involution on `S_tot`:
  let invSum : S_sl true ⊕ S_sl false → S_sl true ⊕ S_sl false := Sum.map P_T.inv P_F.inv
  let invTot : S_tot → S_tot := e_tot.symm ∘ invSum ∘ e_tot
  have hS_fin : S_tot.Finite := by
    let _ : Fintype (S_sl true) := P_T.finite.fintype
    let _ : Fintype (S_sl false) := P_F.finite.fintype
    let _ : Fintype S_tot := Fintype.ofEquiv (S_sl true ⊕ S_sl false) e_tot.symm
    exact Set.toFinite S_tot
  have hinv_invol : Function.Involutive invTot := fun p => by
    simp only [invTot, Function.comp_apply, Equiv.apply_symm_apply]
    have h2 : invSum (invSum (e_tot p)) = e_tot p := by
      rcases e_tot p with q | q
      · exact congrArg Sum.inl (P_T.involutive q)
      · exact congrArg Sum.inr (P_F.involutive q)
    rw [h2, e_tot.symm_apply_apply]
  have hinv_nofix : ∀ p : S_tot, invTot p ≠ p := fun p hp => by
    have h1 : invSum (e_tot p) = e_tot p := by
      have := congrArg e_tot hp
      simpa [invTot] using this
    rcases hx : e_tot p with q | q
    · rw [hx] at h1; exact P_T.no_fixed q (Sum.inl.inj h1)
    · rw [hx] at h1; exact P_F.no_fixed q (Sum.inr.inj h1)
  have hsgn_lift : ∀ (s : Bool) (q : S_sl s), sgn_tot (liftPt s q).1 = σ s * sgn_sl s q.1 :=
    fun s q => by
      dsimp only [sgn_tot, sgn_sl]
      rw [(hLoc_sgn_tr m s (liftPt s q).1.1 (liftPt s q).1.2 (hlift_ball s q)).1,
        hlift_phi s q, hlift_snd s q]
  have hinv_opp : ∀ p : S_tot, sgn_tot (invTot p).1 = -sgn_tot p.1 := fun p => by
    have hp_eq : p = e_tot.symm (e_tot p) := (e_tot.symm_apply_apply p).symm
    rcases hx : e_tot p with q | q
    · have hp' : p = liftPt true q := by rw [hp_eq, hx]; rfl
      have hinv' : invTot p = liftPt true (P_T.inv q) := by
        change ofSum (invSum (e_tot p)) = _; rw [hx]; rfl
      have hopp : sgn_sl true (P_T.inv q).1 = -sgn_sl true q.1 := P_T.opposite q
      rw [hinv', hp', hsgn_lift true (P_T.inv q), hsgn_lift true q, hopp, mul_neg]
    · have hp' : p = liftPt false q := by rw [hp_eq, hx]; rfl
      have hinv' : invTot p = liftPt false (P_F.inv q) := by
        change ofSum (invSum (e_tot p)) = _; rw [hx]; rfl
      have hopp : sgn_sl false (P_F.inv q).1 = -sgn_sl false q.1 := P_F.opposite q
      rw [hinv', hp', hsgn_lift false (P_F.inv q), hsgn_lift false q, hopp, mul_neg]
  have hsgn_abs : ∀ p : S_tot, |sgn_tot p.1| = 1 := fun p => by
    have hp_eq : p = e_tot.symm (e_tot p) := (e_tot.symm_apply_apply p).symm
    rcases hx : e_tot p with q | q
    · have hp' : p = liftPt true q := by rw [hp_eq, hx]; rfl
      have habs : |sgn_sl true q.1| = 1 := P_T.sign_abs q
      rw [hp', hsgn_lift true q, abs_mul, hσ_abs true, habs, one_mul]
    · have hp' : p = liftPt false q := by rw [hp_eq, hx]; rfl
      have habs : |sgn_sl false q.1| = 1 := P_F.sign_abs q
      rw [hp', hsgn_lift false q, abs_mul, hσ_abs false, habs, one_mul]
  -- Helper filling one pair `(p, invTot p)` on sheet `s` with `P_s`.
  have hFill_sheet : ∀ (s : Bool)
      (P_s : SwarmV5.SwarmFilledPairing r (s32cSixthCapRadius η_fill) (v0Stage4Obs Qv)
        (SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s)) (sep.M_B1 m).disc.core
        (S_sl s) (sgn_sl s))
      (q : S_sl s),
      let p₁ := liftPt s q
      let p₂ := liftPt s (P_s.inv q)
      ∃ D' : C(ClosedD2, M),
        (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
          whitneySegLoop D_sph.disc.core (sep.M_B1 m).disc.core
            p₁.1.1 p₂.1.1 p₁.1.2 p₂.1.2 p₁.2 p₂.2 z) ∧
        Disjoint (Set.range D') (v0Stage4Obs Qv) ∧
        HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range D') := by
    intro s P_s q p₁ p₂
    obtain ⟨F_sl, hFsl_bdy, hFsl_obs, hFsl_small⟩ := P_s.fill q
    have hφ_cont : ContinuousOn (TB.φ_s s) (Metric.closedBall (TB.c_s s) (TB.R_s s)) :=
      (TB.hφ_cd s).continuousOn.mono (Metric.closedBall_subset_ball (by linarith [TB.hδ_pos s]))
    obtain ⟨H, hH0, hH1, hH_rng⟩ := s32c_whitneySegLoop_convex_homotopy
      D_sph.disc.core (SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s)) (sep.M_B1 m).disc.core
      TB.hr₀_pos hr₀_lt_half hφ_cont (hφ_norm s)
      (fun z hz => hAgree_sl s z hz)
      (Metric.ball_subset_closedBall (hlift_ball s q))
      (Metric.ball_subset_closedBall (hlift_ball s (P_s.inv q)))
      (hlift_phi s q).symm (hlift_phi s (P_s.inv q)).symm
      p₁.2 p₂.2 (P_s.hit q) (P_s.hit (P_s.inv q))
    let γ_D := whitneySegLoop D_sph.disc.core (sep.M_B1 m).disc.core
      p₁.1.1 p₂.1.1 p₁.1.2 p₂.1.2 p₁.2 p₂.2
    have hH1' : ∀ z : BoundaryS1, H (1, z) = F_sl (boundaryS1ToD2 z) := fun z => by
      rw [hH1 z, hFsl_bdy z]
    obtain ⟨D', hD'_bdy, hD'_sub⟩ := SwarmV5.swarm_glue_disc_and_boundary_homotopy F_sl γ_D H hH0 hH1'
    let A : Set M := Set.range F_sl
    let B : Set M := SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) ''
      {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - TB.r₀}
    have hRange_sub : Set.range D' ⊆ A ∪ B := by
      rintro _ ⟨w, rfl⟩
      rcases hD'_sub w with hA | ⟨p, hp⟩
      · exact Or.inl hA
      · rw [← hp]
        rcases hH_rng p with ⟨z, hz⟩ | hB
        · exact Or.inl ⟨boundaryS1ToD2 z, (hFsl_bdy z).trans hz⟩
        · exact Or.inr hB
    have hB_small : HasControlDiameter r (extra05_r1WhitRadius η_fill) B :=
      (sep.validMB1.hSmall k).mono (by rintro _ ⟨u, _, rfl⟩; exact ⟨(u, TB.o_s s), rfl⟩)
    -- `A ∩ B` is nonempty at `z_east = (1, 0) ∈ S¹`, where `whitneySegLoop` evaluates to `f_sl q.1.1`!
    have hAB_ne : (A ∩ B).Nonempty := by
      let z_east : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp⟩
      have heval : F_sl (boundaryS1ToD2 z_east) =
          SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) q.1.1 := by
        rw [hFsl_bdy z_east]
        have hz1 : (0 : ℝ) ≤ (z_east : Euc 2) 1 := by simp [z_east]
        have hseg0 : closedD2Seg q.1.1 (P_s.inv q).1.1 ((1 - (z_east : Euc 2) 0) / 2)
            (by simp [z_east]) (by simp [z_east]) = q.1.1 := by
          apply Subtype.ext; simp [closedD2Seg, z_east]
        change (if (0 : ℝ) ≤ (z_east : Euc 2) 1 then
            SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) (closedD2Seg q.1.1 (P_s.inv q).1.1 _ _ _)
          else _) = _
        simp only [hz1, ↓reduceIte, hseg0]
      have hq_mem : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2 - TB.r₀ :=
        le_of_lt (lt_of_lt_of_le
          (Th.hSlice_hit_inner m (TB.o_s s) (TB.ho_pos s) (TB.ho_lt s) q.1.1 q.1.2 q.2).1
          (by linarith [TB.hr₀_le]))
      exact ⟨SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) q.1.1,
        ⟨boundaryS1ToD2 z_east, heval⟩, ⟨q.1.1, hq_mem, rfl⟩⟩
    exact ⟨D', hD'_bdy, (hFsl_obs.union_left (hSheet_obs_clear s)).mono_left hRange_sub,
      (s32c_union_sixth_twelfth_r1Cap η_fill hFsl_small hB_small hAB_ne).mono hRange_sub⟩
  -- Assemble the `SwarmFilledPairing` for `m`:
  refine ⟨{
    finite := hS_fin
    inv := invTot
    involutive := hinv_invol
    no_fixed := hinv_nofix
    opposite := hinv_opp
    sign_abs := hsgn_abs
    hit := fun p => p.2
    fill := fun p => by
      have hloop_eq : ∀ (a₁ a₂ b₁ b₂ : S_tot) (z : BoundaryS1), a₁ = b₁ → a₂ = b₂ →
          whitneySegLoop D_sph.disc.core (sep.M_B1 m).disc.core
            a₁.1.1 a₂.1.1 a₁.1.2 a₂.1.2 a₁.2 a₂.2 z =
          whitneySegLoop D_sph.disc.core (sep.M_B1 m).disc.core
            b₁.1.1 b₂.1.1 b₁.1.2 b₂.1.2 b₁.2 b₂.2 z := by
        rintro _ _ _ _ _ rfl rfl; rfl
      have hp_eq : p = e_tot.symm (e_tot p) := (e_tot.symm_apply_apply p).symm
      rcases hx : e_tot p with q | q
      · have hp' : p = liftPt true q := by rw [hp_eq, hx]; rfl
        have hinv' : invTot p = liftPt true (P_T.inv q) := by
          change ofSum (invSum (e_tot p)) = _; rw [hx]; rfl
        obtain ⟨D', hD'b, hD'o, hD's⟩ := hFill_sheet true P_T q
        refine ⟨D', fun z => (hD'b z).trans (hloop_eq _ _ _ _ z hp'.symm hinv'.symm), hD'o, hD's⟩
      · have hp' : p = liftPt false q := by rw [hp_eq, hx]; rfl
        have hinv' : invTot p = liftPt false (P_F.inv q) := by
          change ofSum (invSum (e_tot p)) = _; rw [hx]; rfl
        obtain ⟨D', hD'b, hD'o, hD's⟩ := hFill_sheet false P_F q
        refine ⟨D', fun z => (hD'b z).trans (hloop_eq _ _ _ _ z hp'.symm hinv'.symm), hD'o, hD's⟩
  }⟩

/-- Every `S32CSub25PuncturedDualSphereGeom` automatically satisfies
`Disjoint (Set.range Gm.D_sph.disc.core) (v0Stage4Obs Qv)`! -/
lemma s32c_geom_core_clear_v0Stage4Obs
    {η η_cap η_pre2 η_sep η_sixth : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M)
    (k : Qv.Q.S.κ)
    (Th : S32CSub25SheetPairingThresh η_sixth Qv hLift S1 sep k)
    (Gm : S32CSub25PuncturedDualSphereGeom Qv hLift S1 sep Z_body k Th) :
    Disjoint (Set.range Gm.D_sph.disc.core) (v0Stage4Obs Qv) := by
  have hCore_sub : Set.range Gm.D_sph.disc.core ⊆ Set.range Gm.D_sph.disc.framing := by
    rintro _ ⟨u, rfl⟩
    exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  rw [v0Stage4Obs]
  refine (((Gm.D_sph.disc.disjoint_K.mono_left hCore_sub).union_right ?_).union_right ?_).union_right ?_
  · rw [Set.disjoint_iUnion_right]
    intro m
    exact ((Gm.hFraming_disj_collar m).mono_left hCore_sub).mono_right (Set.image_subset_range _ _)
  · rw [Set.disjoint_iUnion_right]
    exact Gm.hCore_clear_capBdy
  · rw [Set.disjoint_iUnion_right]
    exact Gm.hCore_clear_neckSlab

/-- **Direct Upgrade `S32CSub25PuncturedDualSphereGeom → S31CSub25PuncturedDualSphere`**:
Closes `hHit_inner`, `hHit_transv`, and `hPair` at `extra05_r1CapRadius η_fill` from any
geometric punctured dual sphere `Gm`! -/
def s32c_puncturedDualSphere_of_geom
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (Z_body : Set M)
    (k : Qv.Q.S.κ)
    (Th : S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k)
    (Gm : S32CSub25PuncturedDualSphereGeom Qv hLift S1 sep Z_body k Th) :
    S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k :=
  let hPairRes := s32c_twoBall_pairing_transport_of_coreClear η_fill Qv hLift S1 sep k Th
    Gm.D_sph Gm.twoBall (s32c_geom_core_clear_v0Stage4Obs Qv hLift S1 sep Z_body k Th Gm)
  { x_hit := Gm.x_hit
    hx_inner := Gm.hx_inner
    hx_ret := Gm.hx_ret
    Φ_str := Gm.Φ_str
    hΦ_snd := Gm.hΦ_snd
    r_str_box := Gm.r_str_box
    hr_str_pos := Gm.hr_str_pos
    hΦ_fix_out := Gm.hΦ_fix_out
    hBox_ret := Gm.hBox_ret
    ρ_punc := Gm.ρ_punc
    ε_punc := Gm.ε_punc
    hρ_pos := Gm.hρ_pos
    hρ_lt_box := Gm.hρ_lt_box
    hε_pos := Gm.hε_pos
    hε_lt := Gm.hε_lt
    hFstr_open_dom := Gm.hFstr_open_dom
    b_punc := Gm.b_punc
    hb_punc_eq := Gm.hb_punc_eq
    D_sph := Gm.D_sph
    hOpen_disj_innerShell := Gm.hOpen_disj_innerShell
    hFin := Gm.hFin
    hFraming_sub := Gm.hFraming_sub
    hFraming_disj_stage1 := Gm.hFraming_disj_stage1
    hFraming_disj_body := Gm.hFraming_disj_body
    hFraming_disj_localFill := Gm.hFraming_disj_localFill
    hFraming_disj_collar := Gm.hFraming_disj_collar
    hCore_clear_capBdy := Gm.hCore_clear_capBdy
    hCore_clear_neckSlab := Gm.hCore_clear_neckSlab
    hHit_inner := hPairRes.1
    hHit_transv := hPairRes.2.1
    hPair := hPairRes.2.2 }

/-- **Reduced Top-Down Assembly of `P₁ = S31CSub25DualSpherePiece` (`k_P1: 3 → 2`)**:
Unconditionally eliminates `P1b` (`S32CSub25P1b_ConvexBallPairingEngine`), leaving ONLY `P1a` and `P1c`! -/
theorem s32c_sub25_P1_dualSphere_of_P1a_P1c
    (hP1a : S32CSub25P1a_LocalizedDualSphere)
    (hP1c : S32CSub25P1c_StraightenAndPuncture) :
    S31CSub25DualSpherePiece := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps ownProbe S1 hS1_own sep
    Z_body hZbody_cl hZbody_exact hZbody_retBase k
  obtain ⟨Th⟩ := s32c_exists_sheet_pairing_thresh η_fill Qv hLift outCaps S1 sep k
  obtain ⟨Loc⟩ := hP1a η_fill Qv hLift hFull outCaps ownProbe S1 hS1_own sep
    Z_body hZbody_cl hZbody_exact hZbody_retBase k Th
  obtain ⟨Gm⟩ := hP1c η_fill Qv hLift outCaps S1 sep Z_body hZbody_cl k Th Loc
  exact ⟨s32c_puncturedDualSphere_of_geom η_fill Qv hLift S1 sep Z_body k Th Gm⟩

/-- **Reduced Top-Down `Sub2.5` `ChildB` Assembly (`k_ChildB: 4 → 3`: `P1a`, `P1c`, `P2`)**:
Plugs `s32c_sub25_P1_dualSphere_of_P1a_P1c` directly into compiled
`S31C_04B0.s31c_sub25_childB_of_pieces` to deliver literal `Extra05ESub25ChildBData Body`! -/
theorem s32c_sub25_childB_of_P1a_P1c_P2
    (hP1a : S32CSub25P1a_LocalizedDualSphere)
    (hP1c : S32CSub25P1c_StraightenAndPuncture)
    (hP2 : S31CSub25MeridianTubePiece)
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpec Body) :
    Nonempty (Extra05ESub25ChildBData Body) :=
  s31c_sub25_childB_of_pieces
    (s32c_sub25_P1_dualSphere_of_P1a_P1c hP1a hP1c)
    hP2 Qv hLift hFull outCaps ownProbe S1 hS1_own sep G Body Spec

end TwoBallPairingEngine

#print axioms s32c_exists_sheet_pairing_thresh
#print axioms s32c_det_fderiv_sign_const_on_ball
#print axioms s32c_whitneySegLoop_convex_homotopy
#print axioms s32c_twoBall_pairing_transport_of_coreClear
#print axioms s32c_geom_core_clear_v0Stage4Obs
#print axioms s32c_puncturedDualSphere_of_geom
#print axioms s32c_sub25_P1_dualSphere_of_P1a_P1c
#print axioms s32c_sub25_childB_of_P1a_P1c_P2

end Poincare4DModern.Core
