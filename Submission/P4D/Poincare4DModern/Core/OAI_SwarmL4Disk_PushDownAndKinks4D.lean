import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_OutletEulerTransition4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RerootedThreeLevel4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_DualLatitudeGeneric4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ProperThin4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_FinitePush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAcrossCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SingleCrossingPushDown4D
import Submission.P4D.Poincare4DModern.Core.P1BFAB2_SignSumInvariant4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Level-4 Outlet Disks — Module 2: Body Push-Down, Dual Tubing, `±1` Kink Balancing & Relative Normal Euler Trivialization

Building on Module 1 (`OAI_SwarmL4Disk_SmoothApprox4D`, 0 `sorry`) and the compiled `OAI_SwarmTower_*`
/ `OAI_SwarmSep_*` / `BKKPR17_18*` / `OAIBridge.A8_MultiKinkStage` engines, this module proves:
1. Orientation-preserving diffeomorphism invariance of `manifoldTransverseSign4D` and
   `discSelfInterSignSum` under `SmoothCap4D.mapDiffeoRel`, plus exact collar germ preservation
   when the diffeomorphism fixes a neighborhood of `range b.map`.
2. Genuine local multi-kink insertion (`l4Disk_insert_multiKink`) and arbitrary-sign `±1` kink
   balancing (`l4Disk_balance_selfInter_by_kinks`) on ANY regular, self-transverse, triple-free
   `SmoothCap4D b`, shifting `discSelfInterSignSum` by any prescribed `m : ℤ` inside an arbitrary
   double-point-free interior ball while preserving obstacle/body avoidance, control diameter,
   core collar, and giving the exact `2 * s_D * m` outer normal-framing twist formula.
3. Smooth Gram–Schmidt unwinding of any nullhomotopic (`deg = 0`) rank-2 normal block transition
   (`l4Disk_smooth_isotopy_of_angleLift`) feeding directly into Module 1's
   `l4Disk_collar_blend_of_nullTransition` to produce a literal `SwarmLevel4OutletDisk`, plus
   Stage-3 parent-gauge chart twisting (`l4Disk_parentGauge_twist_stage3_chart`) for arbitrary
   integer twists (no spin hypothesis on `M`).
4. Body push-down & cap-family separation (`l4Disk_pushDown_off_fixedCaps_preserving_collar`,
   `l4Disk_pushDown_separate_within_tower`) and model-side separated outlet rooms
   (`l4Disk_separated_modelRooms_of_outletDisks`).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Orientation-Preserving Diffeomorphism Invariance of `discSelfInterSignSum` -/

section DiffeoInvariance

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Orientation-preserving predicate for a global `SmoothDiffeo4D M` with respect to
`orient : SmoothOrientation4D M`. -/
def IsOrientationPreserving4D (orient : SmoothOrientation4D M) (Φ : SmoothDiffeo4D M) : Prop :=
  ∀ x : M,
    let e₁ := chartAt Euc4 x
    let e₂ := chartAt Euc4 (Φ x)
    orient.chartSign e₂ (Φ x) *
      (if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x)).toLinearMap then (1 : ℤ) else -1) =
    orient.chartSign e₁ x

lemma isOrientationPreserving4D_refl (orient : SmoothOrientation4D M) :
    IsOrientationPreserving4D orient (SmoothDiffeo4D.refl M) := by
  intro x
  let e := chartAt Euc4 x
  have hev : (e ∘ (SmoothDiffeo4D.refl M) ∘ e.symm) =ᶠ[𝓝 (e x)] id :=
    Filter.eventually_of_mem (e.open_target.mem_nhds (e.map_source (mem_chart_source Euc4 x)))
      fun y hy => e.right_inv hy
  have hdet : LinearMap.det (fderiv ℝ (e ∘ (SmoothDiffeo4D.refl M) ∘ e.symm) (e x)).toLinearMap = 1 := by
    rw [hev.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  change orient.chartSign e x *
      (if 0 < LinearMap.det (fderiv ℝ (e ∘ (SmoothDiffeo4D.refl M) ∘ e.symm) (e x)).toLinearMap
       then (1 : ℤ) else -1) = orient.chartSign e x
  rw [hdet]
  simp

/-- Helper: determinant of `transverseDiffMap (L ∘ f) (L ∘ g)` factors out `det L`. -/
private lemma det_transverseDiffMap_comp_clm
    {f g : Euc2 → Euc4} {u v : Euc2}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g v)
    (L : Euc4 →L[ℝ] Euc4) :
    LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (L ∘ f) (L ∘ g) u v).toLinearMap =
      LinearMap.det L.toLinearMap *
        LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) f g u v).toLinearMap := by
  have heq : (transverseDiffMap (show 2 + 2 = 4 by norm_num) (L ∘ f) (L ∘ g) u v).toLinearMap =
      L.toLinearMap.comp (transverseDiffMap (show 2 + 2 = 4 by norm_num) f g u v).toLinearMap := by
    apply LinearMap.ext; intro z
    change fderiv ℝ (L ∘ f) u (projLeft (show 2 + 2 = 4 by norm_num) z) +
        fderiv ℝ (L ∘ g) v (projRight (show 2 + 2 = 4 by norm_num) z) =
      L (fderiv ℝ f u (projLeft (show 2 + 2 = 4 by norm_num) z) +
        fderiv ℝ g v (projRight (show 2 + 2 = 4 by norm_num) z))
    rw [fderiv_comp u L.differentiableAt hf, fderiv_comp v L.differentiableAt hg, L.fderiv, L.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_add]
  rw [heq, LinearMap.det_comp]

/-- An orientation-preserving `SmoothDiffeo4D M` preserves `manifoldTransverseSign4D` and
`IsManifoldTransverseAt 4` at every intersection point `α u = β v`. -/
theorem l4Disk_manifoldTransverseSign_comp_diffeo
    (orient : SmoothOrientation4D M) (Φ : SmoothDiffeo4D M)
    (hΦ_or : IsOrientationPreserving4D orient Φ)
    {α β : Euc2 → M} {u v : Euc2}
    (hα : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ α u)
    (hβ : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ β v)
    (hEq : α u = β v) :
    manifoldTransverseSign4D orient (Φ ∘ α) (Φ ∘ β) u v =
      manifoldTransverseSign4D orient α β u v := by
  let p := α u
  let e₁ := chartAt Euc4 p
  let e₂ := chartAt Euc4 (Φ p)
  have hp₁ : p ∈ e₁.source := mem_chart_source Euc4 p
  have hp₂ : Φ p ∈ e₂.source := mem_chart_source Euc4 (Φ p)
  have hΨ_cd : ContDiffAt ℝ ∞ (e₂ ∘ Φ ∘ e₁.symm) (e₁ p) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ p) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
        (e₁.open_target.mem_nhds (e₁.map_source hp₁))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (e₁.symm (e₁ p)) :=
      Φ.contMDiff_fwd.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (Φ (e₁.symm (e₁ p))) := by
      rw [e₁.left_inv hp₁]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ p)).contMDiffAt (e₂.open_source.mem_nhds hp₂)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ p) (h2.comp (e₁ p) h1))
  have hΨ_inv_cd : ContDiffAt ℝ ∞ (e₁ ∘ Φ.symm ∘ e₂.symm) (e₂ (Φ p)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂.symm (e₂ (Φ p)) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := Φ p)).contMDiffAt
        (e₂.open_target.mem_nhds (e₂.map_source hp₂))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ.symm (e₂.symm (e₂ (Φ p))) :=
      Φ.contMDiff_bwd.contMDiffAt
    have hΦ_l : ∀ z : M, Φ.symm (Φ z) = z := Φ.toHomeomorph.symm_apply_apply
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ (Φ.symm (e₂.symm (e₂ (Φ p)))) := by
      rw [e₂.left_inv hp₂, hΦ_l p]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt (e₁.open_source.mem_nhds hp₁)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₂ (Φ p)) (h2.comp (e₂ (Φ p)) h1))
  let L := fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ p)
  have hdetL_ne : LinearMap.det L.toLinearMap ≠ 0 := by
    have hΦ_l : ∀ z : M, Φ.symm (Φ z) = z := Φ.toHomeomorph.symm_apply_apply
    have hev : ((e₁ ∘ Φ.symm ∘ e₂.symm) ∘ (e₂ ∘ Φ ∘ e₁.symm)) =ᶠ[𝓝 (e₁ p)] id := by
      let O := e₁.target ∩ e₁.symm ⁻¹' (e₁.source ∩ Φ ⁻¹' e₂.source)
      have hO_o : IsOpen O :=
        e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target
          (e₁.open_source.inter (e₂.open_source.preimage Φ.contMDiff_fwd.continuous))
      have hO_mem : e₁ p ∈ O := by
        refine ⟨e₁.map_source hp₁, ?_⟩
        change e₁.symm (e₁ p) ∈ e₁.source ∧ Φ (e₁.symm (e₁ p)) ∈ e₂.source
        rw [e₁.left_inv hp₁]; exact ⟨hp₁, hp₂⟩
      refine Filter.eventually_of_mem (hO_o.mem_nhds hO_mem) fun y hy => ?_
      change e₁ (Φ.symm (e₂.symm (e₂ (Φ (e₁.symm y))))) = y
      rw [e₂.left_inv hy.2.2, hΦ_l, e₁.right_inv hy.1]
    have hcomp := ((show e₂ (Φ (e₁.symm (e₁ p))) = e₂ (Φ p) by rw [e₁.left_inv hp₁]) ▸
      (hΨ_inv_cd.differentiableAt (by simp)).hasFDerivAt).comp (e₁ p)
      (hΨ_cd.differentiableAt (by simp)).hasFDerivAt
    have hid : (fderiv ℝ (e₁ ∘ Φ.symm ∘ e₂.symm) (e₂ (Φ p))).comp L = ContinuousLinearMap.id ℝ Euc4 := by
      have h1 := hcomp.fderiv
      rw [hev.fderiv_eq, fderiv_id] at h1
      simpa [L, e₁.left_inv hp₁] using h1.symm
    have hdet := congrArg (fun T : Euc4 →L[ℝ] Euc4 => LinearMap.det T.toLinearMap) hid
    change LinearMap.det ((fderiv ℝ (e₁ ∘ Φ.symm ∘ e₂.symm) (e₂ (Φ p))).toLinearMap.comp L.toLinearMap) =
      LinearMap.det (LinearMap.id : Euc4 →ₗ[ℝ] Euc4) at hdet
    rw [LinearMap.det_id, LinearMap.det_comp] at hdet
    exact right_ne_zero_of_mul_eq_one hdet
  have hα₁ : ContDiffAt ℝ ∞ (e₁ ∘ α) u :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt (e₁.open_source.mem_nhds hp₁)).comp u hα)
  have hβ₁ : ContDiffAt ℝ ∞ (e₁ ∘ β) v :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
        (e₁.open_source.mem_nhds (hEq ▸ hp₁))).comp v hβ)
  have hev_α : (e₂ ∘ (Φ ∘ α)) =ᶠ[𝓝 u] ((e₂ ∘ Φ ∘ e₁.symm) ∘ (e₁ ∘ α)) :=
    Filter.eventually_of_mem (hα.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds hp₁))
      fun x hx => by change e₂ (Φ (α x)) = e₂ (Φ (e₁.symm (e₁ (α x)))); rw [e₁.left_inv hx]
  have hev_β : (e₂ ∘ (Φ ∘ β)) =ᶠ[𝓝 v] ((e₂ ∘ Φ ∘ e₁.symm) ∘ (e₁ ∘ β)) :=
    Filter.eventually_of_mem (hβ.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds (hEq ▸ hp₁)))
      fun y hy => by change e₂ (Φ (β y)) = e₂ (Φ (e₁.symm (e₁ (β y)))); rw [e₁.left_inv hy]
  have hfd_α : fderiv ℝ (e₂ ∘ (Φ ∘ α)) u = L.comp (fderiv ℝ (e₁ ∘ α) u) := by
    rw [hev_α.fderiv_eq, fderiv_comp u (hΨ_cd.differentiableAt (by simp)) (hα₁.differentiableAt (by simp))]
    rfl
  have hfd_β : fderiv ℝ (e₂ ∘ (Φ ∘ β)) v = L.comp (fderiv ℝ (e₁ ∘ β) v) := by
    rw [hev_β.fderiv_eq]
    have hΨ_v : DifferentiableAt ℝ (e₂ ∘ Φ ∘ e₁.symm) ((e₁ ∘ β) v) := by
      change DifferentiableAt ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ (β v))
      rw [← hEq]; exact hΨ_cd.differentiableAt (by simp)
    rw [fderiv_comp v hΨ_v (hβ₁.differentiableAt (by simp))]
    change (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ (β v))).comp (fderiv ℝ (e₁ ∘ β) v) = _
    rw [← hEq]
  have hT_eq : (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₂ ∘ (Φ ∘ α)) (e₂ ∘ (Φ ∘ β)) u v).toLinearMap =
      L.toLinearMap.comp (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₁ ∘ α) (e₁ ∘ β) u v).toLinearMap := by
    apply LinearMap.ext; intro z
    change fderiv ℝ (e₂ ∘ (Φ ∘ α)) u (projLeft (show 2 + 2 = 4 by norm_num) z) +
        fderiv ℝ (e₂ ∘ (Φ ∘ β)) v (projRight (show 2 + 2 = 4 by norm_num) z) =
      L (fderiv ℝ (e₁ ∘ α) u (projLeft (show 2 + 2 = 4 by norm_num) z) +
        fderiv ℝ (e₁ ∘ β) v (projRight (show 2 + 2 = 4 by norm_num) z))
    rw [hfd_α, hfd_β, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_add]
  have hdet_mul : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₂ ∘ (Φ ∘ α)) (e₂ ∘ (Φ ∘ β)) u v).toLinearMap =
      LinearMap.det L.toLinearMap *
        LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₁ ∘ α) (e₁ ∘ β) u v).toLinearMap := by
    rw [hT_eq, LinearMap.det_comp]
  unfold manifoldTransverseSign4D
  change orient.chartSign e₂ (Φ p) *
      transverseSign (show 2 + 2 = 4 by norm_num) (e₂ ∘ (Φ ∘ α)) (e₂ ∘ (Φ ∘ β)) u v =
    orient.chartSign e₁ p *
      transverseSign (show 2 + 2 = 4 by norm_num) (e₁ ∘ α) (e₁ ∘ β) u v
  unfold transverseSign
  rw [hdet_mul]
  set dL := LinearMap.det L.toLinearMap
  set dT := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₁ ∘ α) (e₁ ∘ β) u v).toLinearMap
  have hor : orient.chartSign e₂ (Φ p) * (if 0 < dL then (1 : ℤ) else -1) = orient.chartSign e₁ p := hΦ_or p
  by_cases hT0 : dT = 0
  · simp [hT0]
  · have hmul_ne : dL * dT ≠ 0 := mul_ne_zero hdetL_ne hT0
    have hT_eq' : (if 0 < dT then (1 : ℤ) else if dT < 0 then -1 else 0) = (if 0 < dT then 1 else -1) := by
      rcases lt_or_gt_of_ne hT0 with h | h <;> simp [h, not_lt.mpr h.le]
    have hM_eq : (if 0 < dL * dT then (1 : ℤ) else if dL * dT < 0 then -1 else 0) = (if 0 < dL * dT then 1 else -1) := by
      rcases lt_or_gt_of_ne hmul_ne with h | h <;> simp [h, not_lt.mpr h.le]
    rw [hM_eq, hT_eq', sign_mul_nonzero_int_A8 hdetL_ne hT0, ← mul_assoc, hor]

/-- `SmoothCap4D.mapDiffeoRel` by an orientation-preserving `SmoothDiffeo4D M` preserves
`dp_open`, `transverse`, `no_triple`, and `discSelfInterSignSum` identically! -/
theorem l4Disk_mapDiffeoRel_preserves_transverse_tripleFree_signSum
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (Φ : SmoothDiffeo4D M)
    (hΦ_or : IsOrientationPreserving4D orient Φ)
    (hK : Disjoint (Φ '' range C.disc.framing) K)
    (hfix : ∀ p : attachingRegion, Φ (b.map p) = b.map p)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    let C' := C.mapDiffeoRel Φ hK hfix
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
    discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc := by
  intro C'
  have hcore_eq : discCoreMap4D C'.disc = Φ ∘ discCoreMap4D C.disc := rfl
  have hcore_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C.disc) :=
    C.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hsign_eq : ∀ u v : Euc2, discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v =
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v := fun u v hEq => by
    rw [hcore_eq]
    exact l4Disk_manifoldTransverseSign_comp_diffeo orient Φ hΦ_or hcore_cd.contMDiffAt hcore_cd.contMDiffAt hEq
  have hdp_set : orderedDPSet4D (discCoreMap4D C'.disc) = orderedDPSet4D (discCoreMap4D C.disc) := by
    ext ⟨u, v⟩
    simp only [orderedDPSet4D, mem_ofPred_eq, hcore_eq, Function.comp_apply, Φ.injective.eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu v hv hne hEq
    exact h_dp_open u hu v hv hne (Φ.injective hEq)
  · intro u hu v hv hne hEq
    have hEq₀ : discCoreMap4D C.disc u = discCoreMap4D C.disc v := Φ.injective hEq
    rw [← manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq, hsign_eq u v hEq₀,
      manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq₀]
    exact h_tr u hu v hv hne hEq₀
  · intro u hu v hv w hw h1 h2
    exact h_no_triple u hu v hv w hw (Φ.injective h1) (Φ.injective h2)
  · have hfinC : (orderedDPSet4D (discCoreMap4D C.disc)).Finite :=
      finite_orderedDPSet4D orient C.disc.contMDiff_extMap
        (fun u hu => C.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) h_tr
    have hfinC' : (orderedDPSet4D (discCoreMap4D C'.disc)).Finite := hdp_set ▸ hfinC
    let e_dp : (orderedDPSet4D (discCoreMap4D C.disc) : Type) ≃
        (orderedDPSet4D (discCoreMap4D C'.disc) : Type) :=
      { toFun := fun p => ⟨p.1, hdp_set.symm ▸ p.2⟩
        invFun := fun p => ⟨p.1, hdp_set ▸ p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (fab2_selfInterSignSum_eq_of_signPreserving_equiv orient hfinC hfinC'
      e_dp (fun p => hsign_eq p.1.1 p.1.2 p.2.2.2.2)).symm

/-- If a diffeomorphism `Φ` equals `id` on an open neighborhood `O` of `range b.map`, then
`C.mapDiffeoRel Φ` retains the EXACT collar germ of `C` on `attachingCircle`! -/
theorem l4Disk_mapDiffeoRel_preserves_collarGerm
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (Φ : SmoothDiffeo4D M) (hK : Disjoint (Φ '' range C.disc.framing) K)
    (hfix : ∀ p : attachingRegion, Φ (b.map p) = b.map p)
    {O : Set M} (hO_open : IsOpen O)
    (hO_bdy : range b.map ⊆ O)
    (hΦ_id : ∀ x ∈ O, Φ x = x) :
    ((C.mapDiffeoRel Φ hK hfix).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
  let U : Set complexTwoSpace := (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) ⁻¹' O
  have hU_open : IsOpen U :=
    hO_open.preimage (C.disc.contMDiff_extMap.continuous.comp complexTwoToEuc4CLE_A8.continuous)
  have hatt_sub : attachingCircle ⊆ U := by
    intro p hp
    rw [attachingCircle_iff] at hp
    change C.disc.extMap (complexTwoToEuc4CLE_A8 p) ∈ O
    let u : Euc2 := complexToEuc2CLE_A8 p.1
    have hu1 : ‖u‖ = 1 := by simp [u, hp.1]
    let q : attachingRegion :=
      ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr hu1⟩
    have hq_eq : complexTwoToEuc4CLE_A8 p = handleToEuc4 q.1 := by
      simp [complexTwoToEuc4CLE_A8_apply, handleToEuc4, q, u, hp.2]
    rw [hq_eq, C.disc.extMap_eq q.1, C.disc.agrees_boundary q]
    exact hO_bdy (mem_range_self q)
  refine Filter.eventually_of_mem (hU_open.mem_nhdsSet.mpr hatt_sub) fun p hp => ?_
  change Φ (C.disc.extMap (complexTwoToEuc4CLE_A8 p)) = C.disc.extMap (complexTwoToEuc4CLE_A8 p)
  exact hΦ_id _ hp

end DiffeoInvariance

/-! ## Section 2 — Genuine Local Multi-Kink Insertion & `±1` Kink Balancing -/

section MultiKinkInsertion

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: `boolSignSum` of a constant sign vector of length `m.natAbs` equals `s * m` when
`s = ±1`. -/
private lemma boolSignSum_const_sign {s m : ℤ} (hs : s = 1 ∨ s = -1) :
    OAIBridge.boolSignSum (fun _ : Fin m.natAbs => decide (0 ≤ s * m)) = s * m := by
  unfold OAIBridge.boolSignSum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases hs with rfl | rfl
  · simp only [one_mul]
    by_cases hm : 0 ≤ m
    · simp only [hm, decide_true, ↓reduceIte, mul_one]
      exact Int.natAbs_of_nonneg hm
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
      have hlt : m < 0 := not_le.mp hm
      have h1 : ((m.natAbs : ℤ)) = -m := by omega
      omega
  · simp only [neg_mul, one_mul]
    by_cases hm : 0 ≤ -m
    · simp only [hm, decide_true, ↓reduceIte, mul_one]
      have h1 : ((m.natAbs : ℤ)) = -m := by omega
      exact h1
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
      have h1 : ((m.natAbs : ℤ)) = m := by omega
      omega

/-- Helper: local continuity of `det (fderiv ℝ (e ∘ F))` gives constant frame orientation sign on a
small ball around `(u₀, 0)` where `e` is a chart at `F (u₀, 0)`. -/
private lemma exists_ball_const_frameOrientSign
    (orient : SmoothOrientation4D M) {F : Euc4 → M}
    (hF : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F)
    {u₀ : Euc2}
    (hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (u₀, 0))) ∘ F) (euc2ProdToEuc4 (u₀, 0)))) :
    ∃ r₀ > 0, ∀ z ∈ Metric.ball (euc2ProdToEuc4 (u₀, 0)) r₀,
      F z ∈ (chartAt Euc4 (F (euc2ProdToEuc4 (u₀, 0)))).source ∧
      orient.chartSign (chartAt Euc4 (F (euc2ProdToEuc4 (u₀, 0)))) (F z) *
        (if 0 < LinearMap.det (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (u₀, 0))) ∘ F) z).toLinearMap
         then (1 : ℤ) else -1) =
        frameOrientSignAt4D orient F u₀ := by
  let z₀ := euc2ProdToEuc4 (u₀, 0)
  let p₀ := F z₀
  let e := chartAt Euc4 p₀
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀ : p₀ ∈ e.source := mem_chart_source Euc4 p₀
  have heF_cd : ContDiffAt ℝ ∞ (e ∘ F) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p₀)).contMDiffAt (e.open_source.mem_nhds hp₀)).comp z₀ hF.contMDiffAt)
  have hdet_cont : ContinuousAt (fun z => LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap) z₀ :=
    continuous_det_euc4_clm_A8.continuousAt.comp (heF_cd.continuousAt_fderiv (by simp))
  have hdet0_ne : LinearMap.det (fderiv ℝ (e ∘ F) z₀).toLinearMap ≠ 0 :=
    (bijective_iff_det_ne_zero_A8 _).mp hbij
  have hsign_ev : ∀ᶠ z in 𝓝 z₀,
      (if 0 < LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap then (1 : ℤ) else -1) =
      (if 0 < LinearMap.det (fderiv ℝ (e ∘ F) z₀).toLinearMap then (1 : ℤ) else -1) := by
    rcases lt_or_gt_of_ne hdet0_ne with hneg | hpos
    · filter_upwards [hdet_cont.eventually (Iio_mem_nhds hneg)] with z hz
      simp [not_lt.mpr hz.le, not_lt.mpr hneg.le]
    · filter_upwards [hdet_cont.eventually (Ioi_mem_nhds hpos)] with z hz
      simp [hz, hpos]
  have hcs_ev : ∀ᶠ z in 𝓝 z₀, F z ∈ e.source ∧ orient.chartSign e (F z) = orient.chartSign e p₀ :=
    hF.continuous.continuousAt.preimage_mem_nhds
      (Filter.inter_mem (e.open_source.mem_nhds hp₀) (orient.chartSign_locallyConstant e he p₀ hp₀))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp (hcs_ev.and hsign_ev)
  refine ⟨r₀, hr₀, fun z hz => ?_⟩
  have h := hball (Metric.mem_ball.mp hz)
  exact ⟨h.1.1, by rw [h.1.2, h.2]; rfl⟩

/-- Helper: chart transfer of bijective `fderiv` to another chart `chartAt Euc4 p₀`. -/
private lemma det_fderiv_chart_ne_zero_of_bij {F : Euc4 → M} {q : Euc4} {p₀ : M}
    (hF : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F q)
    (hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F q) ∘ F) q))
    (hq : F q ∈ (chartAt Euc4 p₀).source) :
    LinearMap.det (fderiv ℝ (chartAt Euc4 p₀ ∘ F) q).toLinearMap ≠ 0 := by
  let e₀ := chartAt Euc4 p₀
  let e_q := chartAt Euc4 (F q)
  have hq_src : F q ∈ e_q.source := mem_chart_source Euc4 (F q)
  have htr_cd : ContDiffAt ℝ ∞ (e₀ ∘ e_q.symm) (e_q (F q)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_q.symm (e_q (F q)) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := F q)).contMDiffAt
        (e_q.open_target.mem_nhds (e_q.map_source hq_src))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ (e_q.symm (e_q (F q))) := by
      rw [e_q.left_inv hq_src]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p₀)).contMDiffAt (e₀.open_source.mem_nhds hq)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (e_q (F q)) h1)
  have htr_inv_cd : ContDiffAt ℝ ∞ (e_q ∘ e₀.symm) (e₀ (F q)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀.symm (e₀ (F q)) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := p₀)).contMDiffAt
        (e₀.open_target.mem_nhds (e₀.map_source hq))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_q (e₀.symm (e₀ (F q))) := by
      rw [e₀.left_inv hq]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F q)).contMDiffAt (e_q.open_source.mem_nhds hq_src)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (e₀ (F q)) h1)
  have hev_tr : ((e₀ ∘ e_q.symm) ∘ (e_q ∘ F)) =ᶠ[𝓝 q] (e₀ ∘ F) :=
    Filter.eventually_of_mem
      (hF.continuousAt.preimage_mem_nhds (e_q.open_source.mem_nhds hq_src))
      fun z hz => by change e₀ (e_q.symm (e_q (F z))) = e₀ (F z); rw [e_q.left_inv hz]
  have heqD_cd : ContDiffAt ℝ ∞ (e_q ∘ F) q :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F q)).contMDiffAt
        (e_q.open_source.mem_nhds hq_src)).comp q hF)
  have hfd_tr : fderiv ℝ (e₀ ∘ F) q =
      (fderiv ℝ (e₀ ∘ e_q.symm) (e_q (F q))).comp (fderiv ℝ (e_q ∘ F) q) := by
    rw [← hev_tr.fderiv_eq, fderiv_comp q (htr_cd.differentiableAt (by simp)) (heqD_cd.differentiableAt (by simp))]
    rfl
  have htr_bij : Function.Bijective (fderiv ℝ (e₀ ∘ e_q.symm) (e_q (F q))) := by
    have hev_id : ((e_q ∘ e₀.symm) ∘ (e₀ ∘ e_q.symm)) =ᶠ[𝓝 (e_q (F q))] id := by
      let O := e_q.target ∩ e_q.symm ⁻¹' (e_q.source ∩ e₀.source)
      have hO_o : IsOpen O :=
        e_q.continuousOn_symm.isOpen_inter_preimage e_q.open_target
          (e_q.open_source.inter e₀.open_source)
      have hO_m : e_q (F q) ∈ O :=
        ⟨e_q.map_source hq_src, by
          change e_q.symm _ ∈ e_q.source ∧ e_q.symm _ ∈ e₀.source
          rw [e_q.left_inv hq_src]; exact ⟨hq_src, hq⟩⟩
      exact Filter.eventually_of_mem (hO_o.mem_nhds hO_m) fun y hy => by
        change e_q (e₀.symm (e₀ (e_q.symm y))) = y
        rw [e₀.left_inv hy.2.2, e_q.right_inv hy.1]
    have hcomp := ((show e₀ (e_q.symm (e_q (F q))) = e₀ (F q) by rw [e_q.left_inv hq_src]) ▸
      (htr_inv_cd.differentiableAt (by simp)).hasFDerivAt).comp (e_q (F q))
      (htr_cd.differentiableAt (by simp)).hasFDerivAt
    have hid : (fderiv ℝ (e_q ∘ e₀.symm) (e₀ (F q))).comp
        (fderiv ℝ (e₀ ∘ e_q.symm) (e_q (F q))) = ContinuousLinearMap.id ℝ Euc4 := by
      have h1 := hcomp.fderiv
      rw [hev_id.fderiv_eq, fderiv_id] at h1
      simpa [e_q.left_inv hq_src] using h1.symm
    have hinj : Injective (fderiv ℝ (e₀ ∘ e_q.symm) (e_q (F q))) := fun a c hac => by
      have ha := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T a) hid
      have hc := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T c) hid
      calc a = _ := by simpa using ha.symm
        _ = _ := by rw [hac]
        _ = c := by simpa using hc
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [hfd_tr]
  exact (bijective_iff_det_ne_zero_A8 _).mp (htr_bij.comp hbij)

/-- Helper: normal-coordinate squashing map on `Euc4` using `normalSquashMap_ST`. -/
private def l4Disk_nsq (ε : ℝ) (q : Euc4) : Euc4 :=
  let uv := euc4ToEuc2Prod q
  euc2ProdToEuc4 (uv.1, complexToEuc2CLE_A8 (normalSquashMap_ST ε (complexToEuc2CLE_A8.symm uv.2)))

private lemma l4Disk_nsq_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (l4Disk_nsq ε) :=
  contDiff_euc2ProdToEuc4.comp
    ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
      (complexToEuc2CLE_A8.contDiff.comp
        ((normalSquashMap_ST_contDiff hε).comp
          (complexToEuc2CLE_A8.symm.contDiff.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))))

private lemma l4Disk_nsq_bijective_fderiv {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (q : Euc4) :
    Function.Bijective (fderiv ℝ (l4Disk_nsq ε) q) := by
  let φ : Euc2 → Euc2 := fun w => complexToEuc2CLE_A8 (normalSquashMap_ST ε (complexToEuc2CLE_A8.symm w))
  have hφ_cd : ContDiff ℝ ∞ φ :=
    complexToEuc2CLE_A8.contDiff.comp
      ((normalSquashMap_ST_contDiff hε).comp complexToEuc2CLE_A8.symm.contDiff)
  have hφ_bij (w : Euc2) : Function.Bijective (fderiv ℝ φ w) := by
    have h2 := (complexToEuc2CLE_A8.hasFDerivAt.comp w
      (((normalSquashMap_ST_contDiff hε).differentiable (by simp) _).hasFDerivAt.comp w
        complexToEuc2CLE_A8.symm.hasFDerivAt)).fderiv
    change Function.Bijective (fderiv ℝ (⇑complexToEuc2CLE_A8 ∘ normalSquashMap_ST ε ∘ ⇑complexToEuc2CLE_A8.symm) w)
    rw [h2]
    exact complexToEuc2CLE_A8.bijective.comp
      ((normalSquashMap_ST_bijective_fderiv hε hε1 _).comp complexToEuc2CLE_A8.symm.bijective)
  have hnsq_eq : l4Disk_nsq ε = (euc2ProdToEuc4CLE_A8 : Euc2 × Euc2 → Euc4) ∘
      (Prod.map id φ) ∘ euc2ProdToEuc4CLE_A8.symm := funext fun _ => rfl
  have hpm_bij : Function.Bijective (fderiv ℝ (Prod.map (id : Euc2 → Euc2) φ) (euc4ToEuc2Prod q)) := by
    have hpm : HasFDerivAt (Prod.map (id : Euc2 → Euc2) φ)
        ((ContinuousLinearMap.id ℝ Euc2).prodMap (fderiv ℝ φ (euc4ToEuc2Prod q).2)) (euc4ToEuc2Prod q) :=
      HasFDerivAt.prodMap (euc4ToEuc2Prod q) (hasFDerivAt_id (euc4ToEuc2Prod q).1)
        (hφ_cd.differentiable (by simp) _).hasFDerivAt
    rw [hpm.fderiv]
    exact Function.Bijective.prodMap Function.bijective_id (hφ_bij _)
  have hchain := (euc2ProdToEuc4CLE_A8.hasFDerivAt.comp q
    (((contDiff_id.prodMap hφ_cd).differentiable (by simp) _).hasFDerivAt.comp q
      euc2ProdToEuc4CLE_A8.symm.hasFDerivAt)).fderiv
  rw [hnsq_eq, hchain]
  exact euc2ProdToEuc4CLE_A8.bijective.comp (hpm_bij.comp euc2ProdToEuc4CLE_A8.symm.bijective)

private lemma l4Disk_nsq_injective {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Injective (l4Disk_nsq ε) := fun q₁ q₂ hEq => by
  have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
  have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
  simp only [l4Disk_nsq, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
  have h2' := complexToEuc2CLE_A8.symm.injective
    (normalSquashMap_ST_injective hε hε1 (complexToEuc2CLE_A8.injective h2))
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod q₁, ← euc2ProdToEuc4_euc4ToEuc2Prod q₂]
  exact congrArg euc2ProdToEuc4 (Prod.ext h1 h2')

private lemma l4Disk_nsq_norm {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (q : Euc4)
    (hw : ‖(euc4ToEuc2Prod q).2‖ ≤ 1) :
    ‖(euc4ToEuc2Prod (l4Disk_nsq ε q)).2‖ < ε := by
  simp only [l4Disk_nsq, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm,
    normalSquashMap_ST_norm hε hε1]
  exact normalSquash_ST_lt_of_le_one hε hε1 (by rwa [complexToEuc2CLE_A8_symm_norm])

private lemma l4Disk_nsq_eq_id {ε : ℝ} (hε : 0 < ε) (q : Euc4)
    (hw : ‖(euc4ToEuc2Prod q).2‖ ≤ ε / 2) :
    l4Disk_nsq ε q = q := by
  simp only [l4Disk_nsq]
  rw [normalSquashMap_ST_eq_id hε (by rwa [complexToEuc2CLE_A8_symm_norm]),
    complexToEuc2CLE_A8.apply_symm_apply]
  exact euc2ProdToEuc4_euc4ToEuc2Prod q

/-- Helper: `ContDiffAt ℝ ∞` for `(circlePow m (radialDirection w)).val` away from `0`. -/
private lemma contDiffAt_circlePow_radialDirection (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => (OAIBridge.circlePow m (OAI.DifferentialTopology.radialDirection w)).val) z := by
  have hev : (fun w : ℂ => (OAIBridge.circlePow m (OAI.DifferentialTopology.radialDirection w)).val) =ᶠ[𝓝 z]
      (fun w : ℂ => (‖w‖⁻¹ • w) ^ m) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [OAIBridge.circlePow_val]
    have hrad : (OAI.DifferentialTopology.radialDirection w).val = ‖w‖⁻¹ • w := by
      have hsc := OAI.DifferentialTopology.scale_radialDirection w
      have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      calc (OAI.DifferentialTopology.radialDirection w).val
          = ‖w‖⁻¹ • (‖w‖ • (OAI.DifferentialTopology.radialDirection w).val) := by rw [inv_smul_smul₀ hn]
        _ = ‖w‖⁻¹ • w := by rw [hsc]
    rw [hrad]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hnorm_cd : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_id.norm ℝ hz
  have hinv_cd : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖⁻¹) z := hnorm_cd.inv (norm_ne_zero_iff.mpr hz)
  have hu_cd : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖⁻¹ • w) z := hinv_cd.smul contDiffAt_id
  have hu_ne : ‖z‖⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hz)) hz
  cases m with
  | ofNat n => exact hu_cd.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (hu_cd.pow (n + 1)).inv (pow_ne_zero _ hu_ne)

/-- Build a `CInfFramedDisc b` whose `extMap` is definitionally equal to a globally smooth `E : Euc4 → M`. -/
private def l4Disk_cinfFramedDisc_of_global_smooth
    {K : Set M} (b : FramedDiskBoundary M K)
    (E : Euc4 → M) (hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E)
    (hE_bdry : ∀ p : attachingRegion, E (handleToEuc4 p.1) = b.map p)
    (hE_disjK : Disjoint (E '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K)
    (hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) (handleToEuc4 p))) :
    CInfFramedDisc b :=
  let d₀ := cinfFramedDisc_of_bijective_normalExp_manifold b (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 2 ^ 2) E hE_sm.contMDiffOn hE_bdry hE_disjK
    (fun p => ⟨chartAt Euc4 (E (handleToEuc4 p)),
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _,
      mem_chart_source Euc4 _, hE_bij p⟩)
  { framing := d₀.framing
    agrees_boundary := d₀.agrees_boundary
    disjoint_K := d₀.disjoint_K
    locally_injective := d₀.locally_injective
    extMap := E
    contMDiff_extMap := hE_sm
    extMap_eq := fun _ => rfl }

set_option maxHeartbeats 1200000 in
/-- **Genuine Local Multi-Kink Insertion (`l4Disk_insert_multiKink`)**:
Given ANY regular, self-transverse, triple-free `D : SmoothCap4D b`, any interior double-point-free
point `u₀ ∈ OpenD2`, any open room `Ω_open ⊇ range D.disc.core` disjoint from `K`, any closed
obstacle `Z_avoid` avoiding `D(u₀, 0)`, and ANY integer `m : ℤ`, splices `|m|` local kinks of sign
`sign(m)` inside an arbitrarily small ball `B(u₀, ρ) ⊂ OpenD2` to produce a genuine `SmoothCap4D b'`
such that:
1. Core is **identically unchanged outside `B(u₀, ρ)`** (preserving the boundary circle and any
   collar `{d ≤ ‖u‖ ≤ R}` disjoint from `B(u₀, ρ)`),
2. New core stays inside `range D.disc.core ∪ (Ω_open \ Z_avoid)` (preserving `Z_avoid`-clearance
   on `OpenD2`),
3. Full framing lies in `Ω_open`,
4. `dp_open`, `transverse`, and `no_triple` all hold,
5. **`discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc + m`**,
6. Near `attachingCircle` (`‖w‖ < ε_w`), `D'.disc.extMap` equals `D.disc.extMap` twisted in the
   normal plane by `circlePow (2 * frameOrientSign4D orient D.disc.extMap * m)` around `z - z₀`! -/
theorem l4Disk_insert_multiKink
    (orient : SmoothOrientation4D M) {K : Set M} (_hK : IsClosed K)
    {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    (hD_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (hD_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v)
    (hD_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w)
    {u₀ : Euc2} (hu₀_open : ‖u₀‖ < 1)
    (hu₀_nodp : ∀ v ∈ ClosedD2, v ≠ u₀ → discCoreMap4D D.disc v ≠ discCoreMap4D D.disc u₀)
    {Ω_open : Set M} (hΩ_open : IsOpen Ω_open) (hΩ_disjK : Disjoint Ω_open K)
    (hΩ_core : range D.disc.core ⊆ Ω_open)
    {Z_avoid : Set M} (hZ_closed : IsClosed Z_avoid)
    (hu₀_avoid : discCoreMap4D D.disc u₀ ∉ Z_avoid)
    {ρ_max : ℝ} (hρ_max_pos : 0 < ρ_max)
    (m : ℤ) :
    ∃ (ρ ε_w : ℝ) (b' : FramedDiskBoundary M K) (D' : SmoothCap4D b'),
      0 < ρ ∧ ρ < ρ_max ∧ ‖u₀‖ + ρ < 1 ∧ 0 < ε_w ∧
      (∀ u ∈ ClosedD2, ρ ≤ ‖u - u₀‖ → discCoreMap4D D'.disc u = discCoreMap4D D.disc u) ∧
      (∀ u ∈ ClosedD2, ‖u - u₀‖ < ρ → discCoreMap4D D'.disc u ∈ Ω_open \ Z_avoid) ∧
      range D'.disc.framing ⊆ Ω_open ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D D'.disc u = discCoreMap4D D'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D D'.disc u = discCoreMap4D D'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D D'.disc u = discCoreMap4D D'.disc v →
        discCoreMap4D D'.disc u = discCoreMap4D D'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc + m ∧
      (∀ z w : ℂ, ‖u₀‖ + ρ ≤ ‖z‖ → ‖w‖ < ε_w →
        D'.disc.extMap (complexTwoToEuc4CLE_A8 (z, w)) =
          D.disc.extMap (complexTwoToEuc4CLE_A8
            (z, (OAIBridge.circlePow (2 * (frameOrientSign4D orient D.disc.extMap * m))
              (OAI.DifferentialTopology.radialDirection (z - complexToEuc2CLE_A8.symm u₀))).val * w))) := by
  classical
  let k : ℕ := m.natAbs
  let s_D : ℤ := frameOrientSign4D orient D.disc.extMap
  have hsD_pm : s_D = 1 ∨ s_D = -1 := frameOrientSign4D_eq_pm_one orient D.disc.extMap
  let σ : Fin k → Bool := fun _ => decide (0 ≤ s_D * m)
  have hboolSum : OAIBridge.boolSignSum σ = s_D * m := boolSignSum_const_sign hsD_pm
  let z₀ : ℂ := complexToEuc2CLE_A8.symm u₀
  have hz₀_norm : ‖z₀‖ = ‖u₀‖ := complexToEuc2CLE_A8_symm_norm u₀
  have hu₀_in : u₀ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hu₀_open.le
  have hbij_u₀ : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (u₀, 0))) ∘ D.disc.extMap)
        (euc2ProdToEuc4 (u₀, 0))) :=
    D.bij_fderiv (⟨u₀, hu₀_in⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  -- Step 1: Pick local injectivity + orientation stability + obstacle/collision clearance radius `ρ`.
  obtain ⟨r_inj, hr_inj_pos, hD_inj_ball⟩ :=
    locally_injective_of_bijective_fderiv_4D D.disc.contMDiff_extMap.contMDiffAt hbij_u₀
  obtain ⟨r_or, hr_or_pos, hD_or_ball⟩ :=
    exists_ball_const_frameOrientSign orient D.disc.contMDiff_extMap hbij_u₀
  have hfor_const : frameOrientSignAt4D orient D.disc.extMap u₀ = s_D :=
    frameOrientSignAt4D_const orient D.disc.contMDiff_extMap
      (fun u hu => D.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hu₀_in
  let r_core : ℝ := min (min r_inj r_or) (min ρ_max (1 - ‖u₀‖))
  have hr_core_pos : 0 < r_core :=
    lt_min (lt_min hr_inj_pos hr_or_pos) (lt_min hρ_max_pos (sub_pos.mpr hu₀_open))
  let C_out : Set Euc2 := ClosedD2 \ Metric.ball u₀ (r_core / 4)
  have hCout_cpt : IsCompact C_out := (isCompact_closedBall (0 : Euc2) 1).diff Metric.isOpen_ball
  have hcore_cont : Continuous (discCoreMap4D D.disc) :=
    D.disc.contMDiff_extMap.continuous.comp
      (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  let K_out : Set M := discCoreMap4D D.disc '' C_out
  have hKout_closed : IsClosed K_out := (hCout_cpt.image hcore_cont).isClosed
  have hu₀_not_Kout : discCoreMap4D D.disc u₀ ∉ K_out := by
    rintro ⟨v, ⟨hvD, hv_out⟩, hv_eq⟩
    have hne : v ≠ u₀ := fun h => hv_out (by rw [h]; exact Metric.mem_ball_self (by positivity))
    exact hu₀_nodp v hvD hne hv_eq
  let O_good : Set M := (Ω_open \ Z_avoid) \ K_out
  have hOgood_open : IsOpen O_good := (hΩ_open.sdiff hZ_closed).sdiff hKout_closed
  have hu₀_Ogood : D.disc.extMap (euc2ProdToEuc4 (u₀, 0)) ∈ O_good :=
    ⟨⟨hΩ_core ⟨⟨u₀, hu₀_in⟩, (discCoreMap4D_eq_core D.disc ⟨u₀, hu₀_in⟩).symm⟩, hu₀_avoid⟩,
      hu₀_not_Kout⟩
  obtain ⟨r_good, hr_good_pos, hgood_sub⟩ :=
    Metric.isOpen_iff.mp (hOgood_open.preimage D.disc.contMDiff_extMap.continuous)
      (euc2ProdToEuc4 (u₀, 0)) hu₀_Ogood
  let ρ : ℝ := min (r_core / 8) (r_good / 4)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_lt_core : ρ < r_core / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρ_lt_max : ρ < ρ_max := by
    have h1 : r_core ≤ ρ_max := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hρ_u₀_lt1 : ‖u₀‖ + ρ < 1 := by
    have h1 : r_core ≤ 1 - ‖u₀‖ := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have h2ρ_lt_inj : 2 * ρ < r_inj := by
    have h1 : r_core ≤ r_inj := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have h2ρ_lt_or : 2 * ρ < r_or := by
    have h1 : r_core ≤ r_or := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h2ρ_lt_good : 2 * ρ < r_good := by
    have h1 : ρ ≤ r_good / 4 := min_le_right _ _
    linarith
  -- Every point `(u, w)` with `‖u - u₀‖ ≤ ρ` and `‖w‖ ≤ ρ` maps into `O_good` and lies in `ball (u₀, 0) (min r_inj r_or)`:
  have hball_dist : ∀ u w : Euc2, ‖u - u₀‖ ≤ ρ → ‖w‖ ≤ ρ →
      dist (euc2ProdToEuc4 (u, w)) (euc2ProdToEuc4 (u₀, 0)) ≤ 2 * ρ := fun u w hu hw => by
    rw [dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le u w u₀ 0
    rw [sub_zero] at h
    linarith
  have hball_Ogood : ∀ u w : Euc2, ‖u - u₀‖ ≤ ρ → ‖w‖ ≤ ρ →
      D.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ O_good := fun u w hu hw =>
    hgood_sub (Metric.mem_ball.mpr ((hball_dist u w hu hw).trans_lt h2ρ_lt_good))
  -- Step 2: Construct the global smooth multi-kink pre-map `K_mod : complexTwoSpace → complexTwoSpace`.
  let K_mod : complexTwoSpace → complexTwoSpace := fun p =>
    if ‖p.1 - z₀‖ < ρ then
      let q := OAIBridge.multiKinkFramed σ (ρ⁻¹ • (p.1 - z₀), ρ⁻¹ • p.2)
      (z₀ + ρ • q.1, ρ • q.2)
    else
      (p.1, (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)
        (OAI.DifferentialTopology.radialDirection (p.1 - z₀))).val * p.2)
  have hKmod_inner : ∀ p : complexTwoSpace, ‖p.1 - z₀‖ < ρ →
      K_mod p = (z₀ + ρ • (OAIBridge.multiKinkFramed σ (ρ⁻¹ • (p.1 - z₀), ρ⁻¹ • p.2)).1,
        ρ • (OAIBridge.multiKinkFramed σ (ρ⁻¹ • (p.1 - z₀), ρ⁻¹ • p.2)).2) := fun p hp => by
    simp [K_mod, hp]
  have hKmod_outer : ∀ p : complexTwoSpace, (7 / 8 : ℝ) * ρ ≤ ‖p.1 - z₀‖ →
      K_mod p = (p.1, (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)
        (OAI.DifferentialTopology.radialDirection (p.1 - z₀))).val * p.2) := by
    intro p hp
    dsimp only [K_mod]
    split_ifs with hlt
    · have h78 : (7 / 8 : ℝ) ≤ ‖ρ⁻¹ • (p.1 - z₀)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), ← div_eq_inv_mul,
          le_div_iff₀ hρ_pos]
        exact hp
      rw [OAIBridge.multiKinkFramed_outer σ h78]
      simp only [rotateNormal, radialDirection_smul (inv_pos.mpr hρ_pos)]
      apply Prod.ext
      · rw [smul_inv_smul₀ hρ_pos.ne', add_sub_cancel]
      · simp only [planeRotation, ContinuousLinearMap.mul_apply', Complex.real_smul, Complex.ofReal_inv]
        have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
        field_simp [hρC]
    · rfl
  have hKmod_cd : ContDiff ℝ ∞ K_mod := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hlt : ‖p.1 - z₀‖ < ρ
    · let O := {q : complexTwoSpace | ‖q.1 - z₀‖ < ρ}
      have hO : IsOpen O := isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const)) continuous_const
      have hev : K_mod =ᶠ[𝓝 p] fun q =>
          let r := OAIBridge.multiKinkFramed σ (ρ⁻¹ • (q.1 - z₀), ρ⁻¹ • q.2)
          (z₀ + ρ • r.1, ρ • r.2) :=
        Filter.eventually_of_mem (hO.mem_nhds hlt) fun q hq => hKmod_inner q hq
      have hcd : ContDiff ℝ ∞ (fun q : complexTwoSpace =>
          let r := OAIBridge.multiKinkFramed σ (ρ⁻¹ • (q.1 - z₀), ρ⁻¹ • q.2)
          (z₀ + ρ • r.1, ρ • r.2)) := by
        have harg : ContDiff ℝ ∞ (fun q : complexTwoSpace => (ρ⁻¹ • (q.1 - z₀), ρ⁻¹ • q.2)) :=
          ((contDiff_const (c := ρ⁻¹)).smul (contDiff_fst.sub contDiff_const)).prodMk
            ((contDiff_const (c := ρ⁻¹)).smul contDiff_snd)
        have hm := (OAIBridge.contDiff_multiKinkFramed σ).comp harg
        exact (contDiff_const.add ((contDiff_const (c := ρ)).smul (contDiff_fst.comp hm))).prodMk
          ((contDiff_const (c := ρ)).smul (contDiff_snd.comp hm))
      exact hcd.contDiffAt.congr_of_eventuallyEq hev
    · have hgt : (7 / 8 : ℝ) * ρ < ‖p.1 - z₀‖ := by linarith [not_lt.mp hlt]
      let O := {q : complexTwoSpace | (7 / 8 : ℝ) * ρ < ‖q.1 - z₀‖}
      have hO : IsOpen O := isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_const))
      have hev : K_mod =ᶠ[𝓝 p] fun q =>
          (q.1, (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)
            (OAI.DifferentialTopology.radialDirection (q.1 - z₀))).val * q.2) :=
        Filter.eventually_of_mem (hO.mem_nhds hgt) fun q hq => hKmod_outer q hq.le
      have hne : p.1 - z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hcp_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace =>
          (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)
            (OAI.DifferentialTopology.radialDirection (q.1 - z₀))).val) p :=
        ContDiffAt.comp (g := fun w : ℂ =>
            (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ) (OAI.DifferentialTopology.radialDirection w)).val)
          (f := fun q : complexTwoSpace => q.1 - z₀) p
          (contDiffAt_circlePow_radialDirection (2 * OAIBridge.boolSignSum σ) hne)
          (contDiffAt_fst.sub contDiffAt_const)
      have hcd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace =>
          (q.1, (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)
            (OAI.DifferentialTopology.radialDirection (q.1 - z₀))).val * q.2)) p :=
        contDiffAt_fst.prodMk (hcp_cd.mul contDiffAt_snd)
      exact hcd.congr_of_eventuallyEq hev
  have hKmod_bij0 : ∀ z : ℂ, Function.Bijective (fderiv ℝ K_mod (z, 0)) := by
    intro z
    by_cases hlt : ‖z - z₀‖ < ρ
    · let O := {q : complexTwoSpace | ‖q.1 - z₀‖ < ρ}
      have hO : IsOpen O := isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const)) continuous_const
      have hev : K_mod =ᶠ[𝓝 (z, (0 : ℂ))] fun q =>
          let r := OAIBridge.multiKinkFramed σ (ρ⁻¹ • (q.1 - z₀), ρ⁻¹ • q.2)
          (z₀ + ρ • r.1, ρ • r.2) :=
        Filter.eventually_of_mem (hO.mem_nhds hlt) fun q hq => hKmod_inner q hq
      rw [hev.fderiv_eq]
      let S_in : complexTwoSpace → complexTwoSpace := fun q => (ρ⁻¹ • (q.1 - z₀), ρ⁻¹ • q.2)
      let S_out : complexTwoSpace → complexTwoSpace := fun r => (z₀ + ρ • r.1, ρ • r.2)
      let L_in : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
        (OAIBridge.realScaleCLE ρ⁻¹ (inv_ne_zero hρ_pos.ne')).prodCongr
          (OAIBridge.realScaleCLE ρ⁻¹ (inv_ne_zero hρ_pos.ne'))
      let L_out : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
        (OAIBridge.realScaleCLE ρ hρ_pos.ne').prodCongr (OAIBridge.realScaleCLE ρ hρ_pos.ne')
      have hSin_fd : HasFDerivAt S_in L_in.toContinuousLinearMap (z, 0) := by
        have h1 : HasFDerivAt (fun q : complexTwoSpace => ρ⁻¹ • (q.1 - z₀))
            ((OAIBridge.realScaleCLE ρ⁻¹ (inv_ne_zero hρ_pos.ne')).toContinuousLinearMap ∘L
              ContinuousLinearMap.fst ℝ ℂ ℂ) (z, 0) :=
          (OAIBridge.realScaleCLE ρ⁻¹ (inv_ne_zero hρ_pos.ne')).hasFDerivAt.comp (z, (0 : ℂ))
            ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.sub_const z₀)
        have h2 : HasFDerivAt (fun q : complexTwoSpace => ρ⁻¹ • q.2)
            ((OAIBridge.realScaleCLE ρ⁻¹ (inv_ne_zero hρ_pos.ne')).toContinuousLinearMap ∘L
              ContinuousLinearMap.snd ℝ ℂ ℂ) (z, 0) :=
          (OAIBridge.realScaleCLE ρ⁻¹ (inv_ne_zero hρ_pos.ne')).hasFDerivAt.comp (z, (0 : ℂ))
            (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
        exact (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => rfl)
      have hSout_fd : HasFDerivAt S_out L_out.toContinuousLinearMap
          (OAIBridge.multiKinkFramed σ (S_in (z, 0))) := by
        have h1 : HasFDerivAt (fun r : complexTwoSpace => z₀ + ρ • r.1)
            ((OAIBridge.realScaleCLE ρ hρ_pos.ne').toContinuousLinearMap ∘L
              ContinuousLinearMap.fst ℝ ℂ ℂ) (OAIBridge.multiKinkFramed σ (S_in (z, 0))) :=
          ((hasFDerivAt_const z₀ _).add
            ((OAIBridge.realScaleCLE ρ hρ_pos.ne').hasFDerivAt.comp _
              (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt)).congr_fderiv
            (ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp)
        have h2 : HasFDerivAt (fun r : complexTwoSpace => ρ • r.2)
            ((OAIBridge.realScaleCLE ρ hρ_pos.ne').toContinuousLinearMap ∘L
              ContinuousLinearMap.snd ℝ ℂ ℂ) (OAIBridge.multiKinkFramed σ (S_in (z, 0))) :=
          (OAIBridge.realScaleCLE ρ hρ_pos.ne').hasFDerivAt.comp _
            (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
        exact (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => rfl)
      have hm_fd := ((OAIBridge.contDiff_multiKinkFramed σ).differentiable (by simp)
        (S_in (z, 0))).hasFDerivAt
      have htot := hSout_fd.comp (z, 0) (hm_fd.comp (z, 0) hSin_fd)
      change Function.Bijective (fderiv ℝ (S_out ∘ OAIBridge.multiKinkFramed σ ∘ S_in) (z, 0))
      rw [htot.fderiv]
      have hSin0 : S_in (z, 0) = (ρ⁻¹ • (z - z₀), 0) := by simp [S_in]
      rw [hSin0]
      exact L_out.bijective.comp ((OAIBridge.multiKinkFramed_fderiv_bijective σ _).comp L_in.bijective)
    · have hgt : (7 / 8 : ℝ) * ρ < ‖z - z₀‖ := by linarith [not_lt.mp hlt]
      let O := {q : complexTwoSpace | (7 / 8 : ℝ) * ρ < ‖q.1 - z₀‖}
      have hO : IsOpen O := isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_const))
      let Λ : ℂ → ℂ := fun u =>
        (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)
          (OAI.DifferentialTopology.radialDirection (u - z₀))).val
      have hev : K_mod =ᶠ[𝓝 (z, (0 : ℂ))] fun q => (q.1, Λ q.1 * q.2) :=
        Filter.eventually_of_mem (hO.mem_nhds hgt) fun q hq => hKmod_outer q hq.le
      rw [hev.fderiv_eq]
      have hne : z - z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hΛ_ne : Λ z ≠ 0 := unitSphere.ne _
      have hΛ_diff : DifferentiableAt ℝ Λ z :=
        ((contDiffAt_circlePow_radialDirection (2 * OAIBridge.boolSignSum σ) hne).comp z
          (contDiffAt_id.sub contDiffAt_const)).differentiableAt (by simp)
      let M_Λ : ℂ ≃L[ℝ] ℂ :=
        { toFun := fun v => Λ z * v
          invFun := fun v => (Λ z)⁻¹ * v
          left_inv := fun v => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hΛ_ne, one_mul]
          right_inv := fun v => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hΛ_ne, one_mul]
          map_add' := fun x y => mul_add _ x y
          map_smul' := fun t x => by simp [Complex.real_smul]; ring
          continuous_toFun := continuous_const.mul continuous_id
          continuous_invFun := continuous_const.mul continuous_id }
      let L : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
        (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr M_Λ
      have hfd : HasFDerivAt (fun q : complexTwoSpace => (q.1, Λ q.1 * q.2))
          L.toContinuousLinearMap (z, 0) := by
        have hΛq : DifferentiableAt ℝ (fun q : complexTwoSpace => Λ q.1) (z, 0) :=
          DifferentiableAt.comp (g := Λ) (f := Prod.fst) (z, (0 : ℂ)) hΛ_diff differentiableAt_fst
        have h2 : HasFDerivAt (fun q : complexTwoSpace => Λ q.1 * q.2)
            (M_Λ.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z, 0) :=
          (hΛq.hasFDerivAt.mul (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt).congr_fderiv
            (ContinuousLinearMap.ext fun p => by simp [M_Λ])
        exact ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.prodMk h2).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨a, b⟩ => rfl)
      rw [hfd.fderiv]
      exact L.bijective
  -- Core properties of `K_mod`:
  have hKmod_core_outer : ∀ z : ℂ, (1 / 2 : ℝ) * ρ ≤ ‖z - z₀‖ → K_mod (z, 0) = (z, 0) := by
    intro z hz
    dsimp only [K_mod]
    split_ifs with hlt
    · have hhalf : (1 / 2 : ℝ) ≤ ‖ρ⁻¹ • (z - z₀)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), ← div_eq_inv_mul,
          le_div_iff₀ hρ_pos]
        exact hz
      rw [smul_zero, OAIBridge.multiKinkFramed_zero, OAIBridge.multiKinkCore_eq_plane_of_half σ hhalf]
      apply Prod.ext
      · rw [smul_inv_smul₀ hρ_pos.ne', add_sub_cancel]
      · simp
    · simp
  have hKmod_core_inner_bounds : ∀ z : ℂ, ‖z - z₀‖ < (1 / 2 : ℝ) * ρ →
      ‖(K_mod (z, 0)).1 - z₀‖ < (1 / 2 : ℝ) * ρ ∧ ‖(K_mod (z, 0)).2‖ < (1 / 2 : ℝ) * ρ := by
    intro z hz
    have hlt : ‖z - z₀‖ < ρ := by linarith
    rw [hKmod_inner (z, 0) hlt, smul_zero, OAIBridge.multiKinkFramed_zero]
    set w := ρ⁻¹ • (z - z₀)
    have hw_lt : ‖w‖ < 1 / 2 := by
      change ‖ρ⁻¹ • (z - z₀)‖ < 1 / 2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), ← div_eq_inv_mul,
        div_lt_iff₀ hρ_pos]
      exact hz
    have h1 : ‖(OAIBridge.multiKinkCore σ w).1‖ < 1 / 2 ∧ ‖(OAIBridge.multiKinkCore σ w).2‖ < 1 / 2 := by
      by_cases hex : ∃ i : Fin k, w ∈ closedBall (OAIBridge.multiKinkCenter k i) (OAIBridge.multiKinkRadius k)
      · obtain ⟨i, hi⟩ := hex
        have hmap := OAIBridge.multiKinkCore_maps_disk σ hi
        have hhalf := OAIBridge.multiKink_disk_subset_half i hmap.1
        rw [mem_ball_zero_iff] at hhalf
        have hr_le : OAIBridge.multiKinkRadius k ≤ 1 / 8 := OAIBridge.multiKinkRadius_le_eighth k
        exact ⟨hhalf, lt_of_lt_of_le hmap.2 (by linarith)⟩
      · push Not at hex
        have hout : ∀ i : Fin k, (3 / 4 : ℝ) * OAIBridge.multiKinkRadius k ≤ ‖w - OAIBridge.multiKinkCenter k i‖ := fun i => by
          have hi := hex i
          rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hi
          linarith [OAIBridge.multiKinkRadius_pos k]
        rw [OAIBridge.multiKinkCore_eq_plane_of_outside σ hout]
        exact ⟨hw_lt, by simp⟩
    constructor
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le]
      nlinarith [h1.1, hρ_pos]
    · rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
      nlinarith [h1.2, hρ_pos]
  -- Step 3: Build `F_raw = D.disc.extMap ∘ complexTwoToEuc4CLE_A8 ∘ K_mod ∘ complexTwoToEuc4CLE_A8.symm`
  -- and check all core properties BEFORE normal squashing!
  let F_raw : Euc4 → M := fun q =>
    D.disc.extMap (complexTwoToEuc4CLE_A8 (K_mod (complexTwoToEuc4CLE_A8.symm q)))
  have hFraw_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_raw :=
    D.disc.contMDiff_extMap.comp
      (complexTwoToEuc4CLE_A8.contDiff.comp (hKmod_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff)).contMDiff
  have hFraw_core_outer : ∀ u : Euc2, (1 / 2 : ℝ) * ρ ≤ ‖u - u₀‖ →
      F_raw (euc2ProdToEuc4 (u, 0)) = discCoreMap4D D.disc u := by
    intro u hu
    change D.disc.extMap (complexTwoToEuc4CLE_A8 (K_mod (complexToEuc2CLE_A8.symm u, 0))) = _
    have hnorm : (1 / 2 : ℝ) * ρ ≤ ‖complexToEuc2CLE_A8.symm u - z₀‖ := by
      rw [← map_sub, complexToEuc2CLE_A8_symm_norm]; exact hu
    rw [hKmod_core_outer _ hnorm]
    simp [discCoreMap4D, complexTwoToEuc4CLE_A8_apply]
  have hFraw_core_inner_Ogood : ∀ u : Euc2, ‖u - u₀‖ < (1 / 2 : ℝ) * ρ →
      F_raw (euc2ProdToEuc4 (u, 0)) ∈ O_good := by
    intro u hu
    change D.disc.extMap (complexTwoToEuc4CLE_A8 (K_mod (complexToEuc2CLE_A8.symm u, 0))) ∈ O_good
    have hnorm : ‖complexToEuc2CLE_A8.symm u - z₀‖ < (1 / 2 : ℝ) * ρ := by
      rw [← map_sub, complexToEuc2CLE_A8_symm_norm]; exact hu
    obtain ⟨h1, h2⟩ := hKmod_core_inner_bounds _ hnorm
    rw [complexTwoToEuc4CLE_A8_apply]
    refine hball_Ogood _ _ ?_ ?_
    · have heq : complexToEuc2CLE_A8 (K_mod (complexToEuc2CLE_A8.symm u, 0)).1 - u₀ =
          complexToEuc2CLE_A8 ((K_mod (complexToEuc2CLE_A8.symm u, 0)).1 - z₀) := by
        rw [map_sub, complexToEuc2CLE_A8.apply_symm_apply]
      rw [heq, complexToEuc2CLE_A8_norm]; linarith
    · rw [complexToEuc2CLE_A8_norm]; linarith
  have hFraw_core_Ω : ∀ u ∈ ClosedD2, F_raw (euc2ProdToEuc4 (u, 0)) ∈ Ω_open := by
    intro u hu
    by_cases hlt : ‖u - u₀‖ < (1 / 2 : ℝ) * ρ
    · exact (hFraw_core_inner_Ogood u hlt).1.1
    · rw [hFraw_core_outer u (le_of_not_gt hlt), discCoreMap4D_eq_core D.disc ⟨u, hu⟩]
      exact hΩ_core (mem_range_self _)
  -- Regularity `fderiv` bijective on `ClosedD2 × {0}`:
  have hFraw_bij0 : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_raw (euc2ProdToEuc4 (u, 0))) ∘ F_raw) (euc2ProdToEuc4 (u, 0))) := by
    intro u hu
    let G4 : Euc4 → Euc4 := fun q => complexTwoToEuc4CLE_A8 (K_mod (complexTwoToEuc4CLE_A8.symm q))
    have hG4_cd : ContDiff ℝ ∞ G4 :=
      complexTwoToEuc4CLE_A8.contDiff.comp (hKmod_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff)
    have hG4_bij : Function.Bijective (fderiv ℝ G4 (euc2ProdToEuc4 (u, 0))) := by
      have hfd := (complexTwoToEuc4CLE_A8.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0))
        (((hKmod_cd.differentiable (by simp) _).hasFDerivAt).comp (euc2ProdToEuc4 (u, 0))
          complexTwoToEuc4CLE_A8.symm.hasFDerivAt)).fderiv
      change Function.Bijective (fderiv ℝ (⇑complexTwoToEuc4CLE_A8 ∘ K_mod ∘ ⇑complexTwoToEuc4CLE_A8.symm) _)
      rw [hfd]
      have h0 : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)) = (complexToEuc2CLE_A8.symm u, 0) := by
        simp
      rw [h0]
      exact complexTwoToEuc4CLE_A8.bijective.comp
        ((hKmod_bij0 _).comp complexTwoToEuc4CLE_A8.symm.bijective)
    have hG4_in : G4 (euc2ProdToEuc4 (u, 0)) ∈ handleToEuc4 '' (Set.univ : Set StandardHandle) := by
      by_cases hlt : ‖u - u₀‖ < (1 / 2 : ℝ) * ρ
      · have hnorm : ‖complexToEuc2CLE_A8.symm u - z₀‖ < (1 / 2 : ℝ) * ρ := by
          rw [← map_sub, complexToEuc2CLE_A8_symm_norm]; exact hlt
        obtain ⟨h1, h2⟩ := hKmod_core_inner_bounds _ hnorm
        set q := K_mod (complexToEuc2CLE_A8.symm u, 0)
        have hq1_le : ‖complexToEuc2CLE_A8 q.1‖ ≤ 1 := by
          rw [complexToEuc2CLE_A8_norm]
          have htri := norm_sub_le q.1 z₀
          have hsub : ‖q.1‖ ≤ ‖q.1 - z₀‖ + ‖z₀‖ := by
            simpa [sub_add_cancel] using norm_add_le (q.1 - z₀) z₀
          linarith
        have hq2_le : ‖complexToEuc2CLE_A8 q.2‖ ≤ 1 := by
          rw [complexToEuc2CLE_A8_norm]; linarith [hρ_u₀_lt1, norm_nonneg u₀]
        refine ⟨(⟨complexToEuc2CLE_A8 q.1, mem_closedBall_zero_iff.mpr hq1_le⟩,
          ⟨complexToEuc2CLE_A8 q.2, mem_closedBall_zero_iff.mpr hq2_le⟩), mem_univ _, ?_⟩
        simp [G4, handleToEuc4, complexTwoToEuc4CLE_A8_apply, q]
      · have hnorm : (1 / 2 : ℝ) * ρ ≤ ‖complexToEuc2CLE_A8.symm u - z₀‖ := by
          rw [← map_sub, complexToEuc2CLE_A8_symm_norm]; exact le_of_not_gt hlt
        refine ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_univ _, ?_⟩
        simp [G4, handleToEuc4, hKmod_core_outer _ hnorm, complexTwoToEuc4CLE_A8_apply]
    rcases hG4_in with ⟨p_std, _, hp_std⟩
    have hD_bij := D.bij_fderiv p_std
    rw [hp_std] at hD_bij
    have hDc_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (D.disc.extMap (G4 (euc2ProdToEuc4 (u, 0)))) ∘ D.disc.extMap)
        (G4 (euc2ProdToEuc4 (u, 0))) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ D.disc.contMDiff_extMap.contMDiffAt)
    have hchain := (hDc_cd.differentiableAt (by simp)).hasFDerivAt.comp (euc2ProdToEuc4 (u, 0))
      (hG4_cd.differentiable (by simp) _).hasFDerivAt
    change Function.Bijective
      (fderiv ℝ ((chartAt Euc4 (D.disc.extMap (G4 (euc2ProdToEuc4 (u, 0)))) ∘ D.disc.extMap) ∘ G4) _)
    rw [hchain.fderiv]
    exact hD_bij.comp hG4_bij
  -- Step 4: No collision between inner ball `ball u₀ ((1/2) ρ)` and outer `ClosedD2 \ ball u₀ ((1/2) ρ)`:
  have hNo_cross : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2,
      ‖u - u₀‖ < (1 / 2 : ℝ) * ρ → (1 / 2 : ℝ) * ρ ≤ ‖v - u₀‖ →
      F_raw (euc2ProdToEuc4 (u, 0)) ≠ F_raw (euc2ProdToEuc4 (v, 0)) := by
    intro u _ v hv hu hv_ge hEq
    rw [hFraw_core_outer v hv_ge] at hEq
    by_cases hv_far : r_core / 4 ≤ ‖v - u₀‖
    · have hv_Kout : discCoreMap4D D.disc v ∈ K_out :=
        ⟨v, ⟨hv, fun hb => not_lt.mpr hv_far (by rwa [Metric.mem_ball, dist_eq_norm] at hb)⟩, rfl⟩
      exact (hFraw_core_inner_Ogood u hu).2 (hEq ▸ hv_Kout)
    · have hv_near : ‖v - u₀‖ < r_core / 4 := lt_of_not_ge hv_far
      have hnorm_u : ‖complexToEuc2CLE_A8.symm u - z₀‖ < (1 / 2 : ℝ) * ρ := by
        rw [← map_sub, complexToEuc2CLE_A8_symm_norm]; exact hu
      obtain ⟨h1, h2⟩ := hKmod_core_inner_bounds _ hnorm_u
      set q := K_mod (complexToEuc2CLE_A8.symm u, 0)
      have hq_in : complexTwoToEuc4CLE_A8 q ∈ Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_inj := by
        rw [Metric.mem_ball, complexTwoToEuc4CLE_A8_apply]
        have hq1 : ‖complexToEuc2CLE_A8 q.1 - u₀‖ ≤ ρ := by
          have heq : complexToEuc2CLE_A8 q.1 - u₀ = complexToEuc2CLE_A8 (q.1 - z₀) := by
            rw [map_sub, complexToEuc2CLE_A8.apply_symm_apply]
          rw [heq, complexToEuc2CLE_A8_norm]; linarith
        have hq2 : ‖complexToEuc2CLE_A8 q.2‖ ≤ ρ := by rw [complexToEuc2CLE_A8_norm]; linarith
        exact (hball_dist _ _ hq1 hq2).trans_lt h2ρ_lt_inj
      have hv_in : euc2ProdToEuc4 (v, 0) ∈ Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_inj := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h := norm_euc2ProdToEuc4_sub_le v 0 u₀ 0
        rw [sub_self, norm_zero, add_zero] at h
        have hrc : r_core ≤ r_inj := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have hpts_eq : complexTwoToEuc4CLE_A8 q = euc2ProdToEuc4 (v, 0) :=
        hD_inj_ball hq_in hv_in hEq
      have hfst_eq : complexToEuc2CLE_A8 q.1 = v := by
        have h := congrArg (fun x => (euc4ToEuc2Prod x).1) hpts_eq
        simpa [complexTwoToEuc4CLE_A8_apply] using h
      have hq1_lt : ‖v - u₀‖ < (1 / 2 : ℝ) * ρ := by
        rw [← hfst_eq]
        have heq : complexToEuc2CLE_A8 q.1 - u₀ = complexToEuc2CLE_A8 (q.1 - z₀) := by
          rw [map_sub, complexToEuc2CLE_A8.apply_symm_apply]
        rw [heq, complexToEuc2CLE_A8_norm]; exact h1
      linarith
  -- Step 5: Exact characterization of inner double points inside `ball u₀ ((1/2) ρ)`:
  let a_new (i : Fin k) : Euc2 := u₀ + ρ • complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i true)
  let b_new (i : Fin k) : Euc2 := u₀ + ρ • complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i false)
  have hnew_in_half : ∀ (i : Fin k) (fl : Bool),
      ‖(u₀ + ρ • complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i fl)) - u₀‖ < (1 / 2 : ℝ) * ρ := by
    intro i fl
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le, complexToEuc2CLE_A8_norm]
    have hmem := OAIBridge.multiKink_disk_subset_half i
      (Metric.ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i fl))
    rw [mem_ball_zero_iff] at hmem
    nlinarith [hρ_pos]
  have ha_in_D2 : ∀ i : Fin k, a_new i ∈ ClosedD2 := fun i => by
    rw [mem_closedBall_zero_iff]
    have h1 := hnew_in_half i true
    have htri : ‖a_new i‖ ≤ ‖a_new i - u₀‖ + ‖u₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (a_new i - u₀) u₀
    linarith
  have hb_in_D2 : ∀ i : Fin k, b_new i ∈ ClosedD2 := fun i => by
    rw [mem_closedBall_zero_iff]
    have h1 := hnew_in_half i false
    have htri : ‖b_new i‖ ≤ ‖b_new i - u₀‖ + ‖u₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (b_new i - u₀) u₀
    linarith
  have hInner_dp_iff : ∀ u v : Euc2,
      ‖u - u₀‖ < (1 / 2 : ℝ) * ρ → ‖v - u₀‖ < (1 / 2 : ℝ) * ρ → u ≠ v →
      (F_raw (euc2ProdToEuc4 (u, 0)) = F_raw (euc2ProdToEuc4 (v, 0)) ↔
        ∃ i : Fin k, (u = a_new i ∧ v = b_new i) ∨ (u = b_new i ∧ v = a_new i)) := by
    intro u v hu hv hne
    have hu_c : ‖complexToEuc2CLE_A8.symm u - z₀‖ < (1 / 2 : ℝ) * ρ := by
      rw [← map_sub, complexToEuc2CLE_A8_symm_norm]; exact hu
    have hv_c : ‖complexToEuc2CLE_A8.symm v - z₀‖ < (1 / 2 : ℝ) * ρ := by
      rw [← map_sub, complexToEuc2CLE_A8_symm_norm]; exact hv
    have hu_in_inj : complexTwoToEuc4CLE_A8 (K_mod (complexToEuc2CLE_A8.symm u, 0)) ∈
        Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_inj := by
      obtain ⟨h1, h2⟩ := hKmod_core_inner_bounds _ hu_c
      rw [Metric.mem_ball, complexTwoToEuc4CLE_A8_apply]
      refine (hball_dist _ _ ?_ ?_).trans_lt h2ρ_lt_inj
      · have heq : complexToEuc2CLE_A8 (K_mod (complexToEuc2CLE_A8.symm u, 0)).1 - u₀ =
            complexToEuc2CLE_A8 ((K_mod (complexToEuc2CLE_A8.symm u, 0)).1 - z₀) := by
          rw [map_sub, complexToEuc2CLE_A8.apply_symm_apply]
        rw [heq, complexToEuc2CLE_A8_norm]; linarith
      · rw [complexToEuc2CLE_A8_norm]; linarith
    have hv_in_inj : complexTwoToEuc4CLE_A8 (K_mod (complexToEuc2CLE_A8.symm v, 0)) ∈
        Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_inj := by
      obtain ⟨h1, h2⟩ := hKmod_core_inner_bounds _ hv_c
      rw [Metric.mem_ball, complexTwoToEuc4CLE_A8_apply]
      refine (hball_dist _ _ ?_ ?_).trans_lt h2ρ_lt_inj
      · have heq : complexToEuc2CLE_A8 (K_mod (complexToEuc2CLE_A8.symm v, 0)).1 - u₀ =
            complexToEuc2CLE_A8 ((K_mod (complexToEuc2CLE_A8.symm v, 0)).1 - z₀) := by
          rw [map_sub, complexToEuc2CLE_A8.apply_symm_apply]
        rw [heq, complexToEuc2CLE_A8_norm]; linarith
      · rw [complexToEuc2CLE_A8_norm]; linarith
    have hiff1 : F_raw (euc2ProdToEuc4 (u, 0)) = F_raw (euc2ProdToEuc4 (v, 0)) ↔
        OAIBridge.multiKinkCore σ (ρ⁻¹ • (complexToEuc2CLE_A8.symm u - z₀)) =
          OAIBridge.multiKinkCore σ (ρ⁻¹ • (complexToEuc2CLE_A8.symm v - z₀)) := by
      constructor
      · intro hEq
        have h1 := complexTwoToEuc4CLE_A8.injective (hD_inj_ball hu_in_inj hv_in_inj hEq)
        rw [hKmod_inner _ (by linarith), hKmod_inner _ (by linarith), smul_zero,
          OAIBridge.multiKinkFramed_zero, OAIBridge.multiKinkFramed_zero] at h1
        have hp1 := smul_right_injective ℂ hρ_pos.ne' (add_left_cancel (congrArg Prod.fst h1))
        have hp2 := smul_right_injective ℂ hρ_pos.ne' (congrArg Prod.snd h1)
        exact Prod.ext hp1 hp2
      · intro hEq
        change D.disc.extMap (complexTwoToEuc4CLE_A8 (K_mod (complexToEuc2CLE_A8.symm u, 0))) =
          D.disc.extMap (complexTwoToEuc4CLE_A8 (K_mod (complexToEuc2CLE_A8.symm v, 0)))
        rw [hKmod_inner _ (by linarith), hKmod_inner _ (by linarith), smul_zero,
          OAIBridge.multiKinkFramed_zero, OAIBridge.multiKinkFramed_zero, hEq]
    have hne_scaled : ρ⁻¹ • (complexToEuc2CLE_A8.symm u - z₀) ≠
        ρ⁻¹ • (complexToEuc2CLE_A8.symm v - z₀) := fun h => by
      have h1 := smul_right_injective ℂ (inv_ne_zero hρ_pos.ne') h
      exact hne (complexToEuc2CLE_A8.symm.injective (sub_left_injective h1))
    rw [hiff1, OAIBridge.multiKinkCore_eq_iff σ hne_scaled]
    have hconv : ∀ (x : Euc2) (w : ℂ),
        ρ⁻¹ • (complexToEuc2CLE_A8.symm x - z₀) = w ↔ x = u₀ + ρ • complexToEuc2CLE_A8 w := by
      intro x w
      constructor
      · intro h
        have h1 : complexToEuc2CLE_A8.symm x = z₀ + ρ • w := by
          have := congrArg (fun c : ℂ => ρ • c) h
          change ρ • (ρ⁻¹ • (complexToEuc2CLE_A8.symm x - z₀)) = ρ • w at this
          rw [smul_inv_smul₀ hρ_pos.ne'] at this
          exact eq_add_of_sub_eq' this
        calc x = complexToEuc2CLE_A8 (complexToEuc2CLE_A8.symm x) := (complexToEuc2CLE_A8.apply_symm_apply x).symm
          _ = complexToEuc2CLE_A8 (z₀ + ρ • w) := congrArg complexToEuc2CLE_A8 h1
          _ = u₀ + ρ • complexToEuc2CLE_A8 w := by
            rw [map_add, map_smul, complexToEuc2CLE_A8.apply_symm_apply]
      · intro h
        rw [h, map_add, map_smul, complexToEuc2CLE_A8.symm_apply_apply]
        change ρ⁻¹ • (z₀ + ρ • w - z₀) = w
        rw [add_sub_cancel_left, inv_smul_smul₀ hρ_pos.ne']
    constructor
    · rintro ⟨i, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
      · exact ⟨i, Or.inl ⟨(hconv u _).mp h1, (hconv v _).mp h2⟩⟩
      · exact ⟨i, Or.inr ⟨(hconv u _).mp h1, (hconv v _).mp h2⟩⟩
    · rintro ⟨i, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
      · exact ⟨i, Or.inl ⟨(hconv u _).mpr h1, (hconv v _).mpr h2⟩⟩
      · exact ⟨i, Or.inr ⟨(hconv u _).mpr h1, (hconv v _).mpr h2⟩⟩
  -- Step 6: Compute the exact `manifoldTransverseSign4D` at each new double point `(a_new i, b_new i)`:
  have hNew_sign : ∀ i : Fin k,
      manifoldTransverseSign4D orient (fun x => F_raw (euc2ProdToEuc4 (x, 0)))
        (fun x => F_raw (euc2ProdToEuc4 (x, 0))) (a_new i) (b_new i) =
      s_D * (if σ i then 1 else -1) := by
    intro i
    let c_raw : Euc2 → M := fun x => F_raw (euc2ProdToEuc4 (x, 0))
    let c_euc : Euc2 → Euc4 := fun x =>
      complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore σ (complexToEuc2CLE_A8.symm x))
    let p_a : Euc2 := complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i true)
    let p_b : Euc2 := complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i false)
    let q_dp : Euc4 := euc2ProdToEuc4 (u₀, 0) + ρ • c_euc p_a
    have hq_dp_eq : complexTwoToEuc4CLE_A8 (K_mod (complexToEuc2CLE_A8.symm (a_new i), 0)) = q_dp := by
      have ha_lt : ‖complexToEuc2CLE_A8.symm (a_new i) - z₀‖ < ρ := by
        rw [← map_sub, complexToEuc2CLE_A8_symm_norm]
        linarith [hnew_in_half i true]
      rw [hKmod_inner _ ha_lt, smul_zero, OAIBridge.multiKinkFramed_zero]
      have harg : ρ⁻¹ • (complexToEuc2CLE_A8.symm (a_new i) - z₀) = OAIBridge.multiKinkDP k i true := by
        dsimp only [a_new, z₀]
        rw [map_add, map_smul, complexToEuc2CLE_A8.symm_apply_apply, add_sub_cancel_left,
          inv_smul_smul₀ hρ_pos.ne']
      rw [harg]
      simp only [q_dp, c_euc, p_a, z₀, complexToEuc2CLE_A8.symm_apply_apply, complexTwoToEuc4CLE_A8_apply,
        map_add, map_smul, complexToEuc2CLE_A8.apply_symm_apply]
      apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, mkEuc4]
    have hq_dp_ball_or : q_dp ∈ Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_or := by
      rw [← hq_dp_eq]
      have ha_c : ‖complexToEuc2CLE_A8.symm (a_new i) - z₀‖ < (1 / 2 : ℝ) * ρ := by
        rw [← map_sub, complexToEuc2CLE_A8_symm_norm]; exact hnew_in_half i true
      obtain ⟨h1, h2⟩ := hKmod_core_inner_bounds _ ha_c
      rw [Metric.mem_ball, complexTwoToEuc4CLE_A8_apply]
      refine (hball_dist _ _ ?_ ?_).trans_lt h2ρ_lt_or
      · have heq : complexToEuc2CLE_A8 (K_mod (complexToEuc2CLE_A8.symm (a_new i), 0)).1 - u₀ =
            complexToEuc2CLE_A8 ((K_mod (complexToEuc2CLE_A8.symm (a_new i), 0)).1 - z₀) := by
          rw [map_sub, complexToEuc2CLE_A8.apply_symm_apply]
        rw [heq, complexToEuc2CLE_A8_norm]; linarith
      · rw [complexToEuc2CLE_A8_norm]; linarith
    have hor_q := hD_or_ball q_dp hq_dp_ball_or
    rw [hfor_const] at hor_q
    let e₀ := chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (u₀, 0)))
    have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hc_raw_eq : c_raw (a_new i) = D.disc.extMap q_dp := by
      dsimp only [c_raw, F_raw]
      rw [complexTwoToEuc4CLE_A8_symm_prod, map_zero, hq_dp_eq]
    have hcd_raw : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ c_raw :=
      hFraw_cd.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have heq_ab : c_raw (a_new i) = c_raw (b_new i) :=
      (hInner_dp_iff (a_new i) (b_new i) (hnew_in_half i true) (hnew_in_half i false)
        (fun h => OAIBridge.multiKinkDP_ne i (complexToEuc2CLE_A8.injective
          (smul_right_injective Euc2 hρ_pos.ne' (add_left_cancel h))))).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    -- Evaluate `manifoldTransverseSign4D` in chart `e₀` (by chart-invariance):
    have hchart_inv : manifoldTransverseSign4D orient c_raw c_raw (a_new i) (b_new i) =
        orient.chartSign e₀ (c_raw (a_new i)) *
          transverseSign (show 2 + 2 = 4 by norm_num) (e₀ ∘ c_raw) (e₀ ∘ c_raw) (a_new i) (b_new i) :=
      manifoldTransverseSign4D_eq_of_chart orient hcd_raw.contMDiffAt hcd_raw.contMDiffAt heq_ab
        he₀ (hc_raw_eq ▸ hor_q.1)
    rw [hchart_inv, hc_raw_eq]
    -- On `ball u₀ ρ`, `c_raw x = D.disc.extMap (euc2ProdToEuc4 (u₀, 0) + ρ • c_euc (ρ⁻¹ • (x - u₀)))`:
    let ψ_loc : Euc2 → Euc4 := fun x => euc2ProdToEuc4 (u₀, 0) + ρ • c_euc (ρ⁻¹ • (x - u₀))
    have hev_loc : ∀ x : Euc2, ‖x - u₀‖ < ρ → c_raw =ᶠ[𝓝 x] (D.disc.extMap ∘ ψ_loc) := by
      intro x hx
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rwa [dist_eq_norm])))
        fun y hy => ?_
      have hy' : ‖complexToEuc2CLE_A8.symm y - z₀‖ < ρ := by
        rw [← map_sub, complexToEuc2CLE_A8_symm_norm]
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      change D.disc.extMap (complexTwoToEuc4CLE_A8 (K_mod (complexToEuc2CLE_A8.symm y, 0))) =
        D.disc.extMap (ψ_loc y)
      congr 1
      rw [hKmod_inner _ hy', smul_zero, OAIBridge.multiKinkFramed_zero]
      have harg : ρ⁻¹ • (complexToEuc2CLE_A8.symm y - z₀) = complexToEuc2CLE_A8.symm (ρ⁻¹ • (y - u₀)) := by
        simp [z₀, map_smul, map_sub]
      rw [harg]
      simp only [ψ_loc, c_euc, z₀, complexTwoToEuc4CLE_A8_apply, map_add, map_smul,
        complexToEuc2CLE_A8.apply_symm_apply]
      apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, mkEuc4]
    have hψ_a : ψ_loc (a_new i) = q_dp := by
      simp [ψ_loc, a_new, q_dp, p_a, inv_smul_smul₀ hρ_pos.ne']
    have hψ_b : ψ_loc (b_new i) = q_dp := by
      have hdp_eq : OAIBridge.multiKinkCore σ (OAIBridge.multiKinkDP k i false) =
          OAIBridge.multiKinkCore σ (OAIBridge.multiKinkDP k i true) :=
        ((OAIBridge.multiKinkCore_eq_iff σ (OAIBridge.multiKinkDP_ne i).symm).mpr
          ⟨i, Or.inr ⟨rfl, rfl⟩⟩)
      simp only [ψ_loc, b_new, add_sub_cancel_left, inv_smul_smul₀ hρ_pos.ne', q_dp, c_euc, p_a,
        complexToEuc2CLE_A8.symm_apply_apply, hdp_eq]
    have hceuc_cd : ContDiff ℝ ∞ c_euc :=
      complexTwoToEuc4CLE_A8.contDiff.comp ((OAIBridge.contDiff_multiKinkCore σ).comp complexToEuc2CLE_A8.symm.contDiff)
    have hψ_fd : ∀ x : Euc2, fderiv ℝ ψ_loc x = fderiv ℝ c_euc (ρ⁻¹ • (x - u₀)) := by
      intro x
      have h1 : HasFDerivAt (fun y : Euc2 => ρ⁻¹ • (y - u₀))
          (ρ⁻¹ • ContinuousLinearMap.id ℝ Euc2) x :=
        ((hasFDerivAt_id x).sub_const u₀).const_smul ρ⁻¹
      have h2 := ((hceuc_cd.differentiable (by simp) _).hasFDerivAt.comp x h1).const_smul ρ
      have h3 := (hasFDerivAt_const (euc2ProdToEuc4 (u₀, 0)) x).add h2
      change fderiv ℝ ((fun _ => euc2ProdToEuc4 (u₀, 0)) + ρ • c_euc ∘ fun y => ρ⁻¹ • (y - u₀)) x = _
      rw [h3.fderiv]
      apply ContinuousLinearMap.ext; intro w
      simp [smul_smul, mul_inv_cancel₀ hρ_pos.ne']
    have he₀D_cd : ContDiffAt ℝ ∞ (e₀ ∘ D.disc.extMap) q_dp :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := _)).contMDiffAt (e₀.open_source.mem_nhds hor_q.1)).comp _
          D.disc.contMDiff_extMap.contMDiffAt)
    have hfd_a : fderiv ℝ (e₀ ∘ c_raw) (a_new i) =
        (fderiv ℝ (e₀ ∘ D.disc.extMap) q_dp).comp (fderiv ℝ c_euc p_a) := by
      have hev := (hev_loc (a_new i) (by linarith [hnew_in_half i true])).fun_comp e₀
      rw [hev.fderiv_eq]
      have hψ_cd : DifferentiableAt ℝ ψ_loc (a_new i) :=
        (contDiff_const.add ((contDiff_const (c := ρ)).smul
          (hceuc_cd.comp ((contDiff_const (c := ρ⁻¹)).smul (contDiff_id.sub contDiff_const))))).differentiable (by simp) _
      have hcomp := (hψ_a.symm ▸ (he₀D_cd.differentiableAt (by simp))).hasFDerivAt.comp (a_new i) hψ_cd.hasFDerivAt
      change fderiv ℝ ((e₀ ∘ D.disc.extMap) ∘ ψ_loc) (a_new i) = _
      rw [hcomp.fderiv, hψ_a, hψ_fd (a_new i)]
      have harg : ρ⁻¹ • (a_new i - u₀) = p_a := by simp [a_new, p_a, inv_smul_smul₀ hρ_pos.ne']
      rw [harg]
    have hfd_b : fderiv ℝ (e₀ ∘ c_raw) (b_new i) =
        (fderiv ℝ (e₀ ∘ D.disc.extMap) q_dp).comp (fderiv ℝ c_euc p_b) := by
      have hev := (hev_loc (b_new i) (by linarith [hnew_in_half i false])).fun_comp e₀
      rw [hev.fderiv_eq]
      have hψ_cd : DifferentiableAt ℝ ψ_loc (b_new i) :=
        (contDiff_const.add ((contDiff_const (c := ρ)).smul
          (hceuc_cd.comp ((contDiff_const (c := ρ⁻¹)).smul (contDiff_id.sub contDiff_const))))).differentiable (by simp) _
      have hcomp := (hψ_b.symm ▸ (he₀D_cd.differentiableAt (by simp))).hasFDerivAt.comp (b_new i) hψ_cd.hasFDerivAt
      change fderiv ℝ ((e₀ ∘ D.disc.extMap) ∘ ψ_loc) (b_new i) = _
      rw [hcomp.fderiv, hψ_b, hψ_fd (b_new i)]
      have harg : ρ⁻¹ • (b_new i - u₀) = p_b := by simp [b_new, p_b, inv_smul_smul₀ hρ_pos.ne']
      rw [harg]
    have hT_fac : (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₀ ∘ c_raw) (e₀ ∘ c_raw) (a_new i) (b_new i)).toLinearMap =
        (fderiv ℝ (e₀ ∘ D.disc.extMap) q_dp).toLinearMap.comp
          (transverseDiffMap (show 2 + 2 = 4 by norm_num) c_euc c_euc p_a p_b).toLinearMap := by
      apply LinearMap.ext; intro z
      change fderiv ℝ (e₀ ∘ c_raw) (a_new i) (projLeft (show 2 + 2 = 4 by norm_num) z) +
          fderiv ℝ (e₀ ∘ c_raw) (b_new i) (projRight (show 2 + 2 = 4 by norm_num) z) =
        fderiv ℝ (e₀ ∘ D.disc.extMap) q_dp
          (fderiv ℝ c_euc p_a (projLeft (show 2 + 2 = 4 by norm_num) z) +
           fderiv ℝ c_euc p_b (projRight (show 2 + 2 = 4 by norm_num) z))
      rw [hfd_a, hfd_b, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_add]
    have hdet_mk : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) c_euc c_euc p_a p_b).toLinearMap =
        if σ i then (1 : ℝ) else -1 :=
      det_transverseDiffMap_multiKinkCore_euc σ i
    have hdet_tot : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₀ ∘ c_raw) (e₀ ∘ c_raw) (a_new i) (b_new i)).toLinearMap =
        LinearMap.det (fderiv ℝ (e₀ ∘ D.disc.extMap) q_dp).toLinearMap * (if σ i then (1 : ℝ) else -1) := by
      rw [hT_fac, LinearMap.det_comp, hdet_mk]
    have hdet_q_ne : LinearMap.det (fderiv ℝ (e₀ ∘ D.disc.extMap) q_dp).toLinearMap ≠ 0 := by
      have hq_norm1 : ‖(euc4ToEuc2Prod q_dp).1‖ ≤ 1 := by
        rw [← hq_dp_eq, complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm]
        have ha_c : ‖complexToEuc2CLE_A8.symm (a_new i) - z₀‖ < (1 / 2 : ℝ) * ρ := by
          rw [← map_sub, complexToEuc2CLE_A8_symm_norm]; exact hnew_in_half i true
        obtain ⟨h1, _⟩ := hKmod_core_inner_bounds _ ha_c
        have hsub : ‖(K_mod (complexToEuc2CLE_A8.symm (a_new i), 0)).1‖ ≤
            ‖(K_mod (complexToEuc2CLE_A8.symm (a_new i), 0)).1 - z₀‖ + ‖z₀‖ := by
          simpa [sub_add_cancel] using norm_add_le ((K_mod (complexToEuc2CLE_A8.symm (a_new i), 0)).1 - z₀) z₀
        linarith
      have hq_norm2 : ‖(euc4ToEuc2Prod q_dp).2‖ ≤ 1 := by
        rw [← hq_dp_eq, complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm]
        have ha_c : ‖complexToEuc2CLE_A8.symm (a_new i) - z₀‖ < (1 / 2 : ℝ) * ρ := by
          rw [← map_sub, complexToEuc2CLE_A8_symm_norm]; exact hnew_in_half i true
        obtain ⟨_, h2⟩ := hKmod_core_inner_bounds _ ha_c
        linarith [hρ_u₀_lt1, norm_nonneg u₀]
      let p_q : StandardHandle :=
        (⟨(euc4ToEuc2Prod q_dp).1, mem_closedBall_zero_iff.mpr hq_norm1⟩,
         ⟨(euc4ToEuc2Prod q_dp).2, mem_closedBall_zero_iff.mpr hq_norm2⟩)
      have hpq_eq : handleToEuc4 p_q = q_dp := euc2ProdToEuc4_euc4ToEuc2Prod q_dp
      have hbij_q : Function.Bijective (fderiv ℝ (chartAt Euc4 (D.disc.extMap q_dp) ∘ D.disc.extMap) q_dp) := by
        rw [← hpq_eq]; exact D.bij_fderiv p_q
      exact det_fderiv_chart_ne_zero_of_bij D.disc.contMDiff_extMap.contMDiffAt hbij_q hor_q.1
    unfold transverseSign
    rw [hdet_tot]
    set dq := LinearMap.det (fderiv ℝ (e₀ ∘ D.disc.extMap) q_dp).toLinearMap
    have hq_sign : orient.chartSign e₀ (D.disc.extMap q_dp) * (if 0 < dq then (1 : ℤ) else -1) = s_D := hor_q.2
    have hσ_ne : (if σ i then (1 : ℝ) else -1) ≠ 0 := by cases σ i <;> norm_num
    have hmul_ne : dq * (if σ i then (1 : ℝ) else -1) ≠ 0 := mul_ne_zero hdet_q_ne hσ_ne
    set x_det := dq * (if σ i then (1 : ℝ) else -1)
    have hM_eq : (if 0 < x_det then (1 : ℤ) else if x_det < 0 then -1 else 0) =
        (if 0 < x_det then 1 else -1) := by
      rcases lt_or_gt_of_ne hmul_ne with h | h
      · simp only [not_lt.mpr h.le, h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
    have hσ_sign : (if 0 < (if σ i then (1 : ℝ) else -1) then (1 : ℤ) else -1) = if σ i then 1 else -1 := by
      cases σ i <;> norm_num
    rw [hM_eq, sign_mul_nonzero_int_A8 hdet_q_ne hσ_ne, hσ_sign, ← mul_assoc, hq_sign]
  -- Step 7: Normal-squash `F_raw` via `normalSquashMap_ST` to obtain a genuine `SmoothCap4D b'`
  -- inside `Ω_open` with exact `open_disj_bdy`, identical core `F_raw (·, 0)`, and exact collar twist!
  let K_disk : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hKdisk_cpt : IsCompact K_disk :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  obtain ⟨U_reg, hUreg_o, hKdisk_reg, _, hUreg_bij⟩ :=
    exists_open_bij_fderiv_of_compact_l4 isOpen_univ (subset_univ K_disk) hFraw_cd.contMDiffOn (by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact hFraw_bij0 u hu)
  let O_reg := U_reg ∩ F_raw ⁻¹' Ω_open
  have hOreg_o : IsOpen O_reg := hUreg_o.inter (hΩ_open.preimage hFraw_cd.continuous)
  have hKdisk_Oreg : K_disk ⊆ O_reg := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨hKdisk_reg ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, hFraw_core_Ω u hu⟩
  obtain ⟨ε_r, hεr_pos, hεr_sub⟩ := hKdisk_cpt.exists_thickening_subset_open hOreg_o hKdisk_Oreg
  -- Separate inner core `closedBall 0 a₄` from boundary `sphere 0 1`, where `a₄ := (1 + (‖u₀‖ + ρ)) / 2 < 1`:
  let a₄ : ℝ := (1 + (‖u₀‖ + ρ)) / 2
  have ha₄_gt : ‖u₀‖ + ρ < a₄ := by dsimp [a₄]; linarith
  have ha₄_lt1 : a₄ < 1 := by dsimp [a₄]; linarith
  have ha₄_pos : 0 < a₄ := by dsimp [a₄]; linarith [norm_nonneg u₀]
  have hFraw_core_cont : Continuous (fun u : Euc2 => F_raw (euc2ProdToEuc4 (u, 0))) :=
    hFraw_cd.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  have hIn_cpt : IsCompact ((fun u : Euc2 => F_raw (euc2ProdToEuc4 (u, 0))) '' Metric.closedBall (0 : Euc2) a₄) :=
    (isCompact_closedBall (0 : Euc2) a₄).image hFraw_core_cont
  have hBdy_cpt : IsCompact ((fun u : Euc2 => F_raw (euc2ProdToEuc4 (u, 0))) '' Metric.sphere (0 : Euc2) 1) :=
    (isCompact_sphere (0 : Euc2) 1).image hFraw_core_cont
  have hIn_disj_Bdy : Disjoint
      ((fun u : Euc2 => F_raw (euc2ProdToEuc4 (u, 0))) '' Metric.closedBall (0 : Euc2) a₄)
      ((fun u : Euc2 => F_raw (euc2ProdToEuc4 (u, 0))) '' Metric.sphere (0 : Euc2) 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hu1 : ‖u‖ < 1 := (mem_closedBall_zero_iff.mp hu).trans_lt ha₄_lt1
    have hv_far : (1 / 2 : ℝ) * ρ ≤ ‖v - u₀‖ := by
      have htri : ‖v‖ - ‖u₀‖ ≤ ‖v - u₀‖ := norm_sub_norm_le v u₀
      linarith
    by_cases hu_in : ‖u - u₀‖ < (1 / 2 : ℝ) * ρ
    · exact hNo_cross u (mem_closedBall_zero_iff.mpr hu1.le) v (Metric.sphere_subset_closedBall hv)
        hu_in hv_far heq.symm
    · change F_raw (euc2ProdToEuc4 (v, 0)) = F_raw (euc2ProdToEuc4 (u, 0)) at heq
      rw [hFraw_core_outer u (le_of_not_gt hu_in), hFraw_core_outer v hv_far] at heq
      have huv : u ≠ v := fun h => by rw [h, hv1] at hu1; exact lt_irrefl _ hu1
      linarith [(hD_dp_open u (mem_closedBall_zero_iff.mpr hu1.le) v (Metric.sphere_subset_closedBall hv)
        huv heq.symm).2]
  obtain ⟨η_s, hηs_pos, hηs_sub⟩ :=
    hIn_cpt.exists_thickening_subset_open hBdy_cpt.isClosed.isOpen_compl
      (subset_compl_iff_disjoint_right.mpr hIn_disj_Bdy)
  let O_in := Metric.thickening (η_s / 2) ((fun u : Euc2 => F_raw (euc2ProdToEuc4 (u, 0))) '' Metric.closedBall (0 : Euc2) a₄)
  let O_bdy := Metric.thickening (η_s / 2) ((fun u : Euc2 => F_raw (euc2ProdToEuc4 (u, 0))) '' Metric.sphere (0 : Euc2) 1)
  have hO_disj : Disjoint O_in O_bdy := by
    rw [Set.disjoint_left]; intro x h1 h2
    obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp h1
    obtain ⟨c, hc, hxc⟩ := Metric.mem_thickening_iff.mp h2
    have hca : dist c a < η_s := calc
      dist c a ≤ dist c x + dist x a := dist_triangle c x a
      _ = dist x c + dist x a := by rw [dist_comm]
      _ < η_s / 2 + η_s / 2 := add_lt_add hxc hxa
      _ = η_s := add_halves η_s
    exact hηs_sub (Metric.mem_thickening_iff.mpr ⟨a, ha, hca⟩) hc
  let K_in4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) a₄ ×ˢ {(0 : Euc2)})
  let K_bdy4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hKin4_cpt : IsCompact K_in4 :=
    ((isCompact_closedBall (0 : Euc2) a₄).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKbdy4_cpt : IsCompact K_bdy4 :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hOin_open : IsOpen O_in := Metric.isOpen_thickening
  have hObdy_open : IsOpen O_bdy := Metric.isOpen_thickening
  obtain ⟨ε_in, hεin_pos, hεin_sub⟩ :=
    hKin4_cpt.exists_thickening_subset_open (hOin_open.preimage hFraw_cd.continuous) (by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact Metric.self_subset_thickening (half_pos hηs_pos) _ ⟨u, hu, rfl⟩)
  obtain ⟨ε_bdy, hεbdy_pos, hεbdy_sub⟩ :=
    hKbdy4_cpt.exists_thickening_subset_open (hObdy_open.preimage hFraw_cd.continuous) (by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact Metric.self_subset_thickening (half_pos hηs_pos) _ ⟨u, hu, rfl⟩)
  -- Pick `ε_tiny ∈ (0, 1]` below `min ε_r (min ε_in ε_bdy)`:
  let ε_tiny : ℝ := min 1 ((min ε_r (min ε_in ε_bdy)) / 2)
  have hεt_pos : 0 < ε_tiny := lt_min zero_lt_one (half_pos (lt_min hεr_pos (lt_min hεin_pos hεbdy_pos)))
  have hεt_le1 : ε_tiny ≤ 1 := min_le_left _ _
  have hεt_lt_all : ε_tiny < min ε_r (min ε_in ε_bdy) :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (lt_min hεr_pos (lt_min hεin_pos hεbdy_pos)))
  have hεt_lt_εr : ε_tiny < ε_r := lt_of_lt_of_le hεt_lt_all (min_le_left _ _)
  have hεt_lt_εin : ε_tiny < ε_in := lt_of_lt_of_le hεt_lt_all ((min_le_right _ _).trans (min_le_left _ _))
  have hεt_lt_εbdy : ε_tiny < ε_bdy := lt_of_lt_of_le hεt_lt_all ((min_le_right _ _).trans (min_le_right _ _))
  let nsq : Euc4 → Euc4 := l4Disk_nsq ε_tiny
  have hnsq_cd : ContDiff ℝ ∞ nsq := l4Disk_nsq_contDiff hεt_pos
  have hnsq_bij (q : Euc4) : Function.Bijective (fderiv ℝ nsq q) := l4Disk_nsq_bijective_fderiv hεt_pos hεt_le1 q
  have hnsq_inj : Injective nsq := l4Disk_nsq_injective hεt_pos hεt_le1
  have hnsq_norm (q : Euc4) (hw : ‖(euc4ToEuc2Prod q).2‖ ≤ 1) :
      ‖(euc4ToEuc2Prod (nsq q)).2‖ < ε_tiny := l4Disk_nsq_norm hεt_pos hεt_le1 q hw
  have hnsq_eq_id (q : Euc4) (hw : ‖(euc4ToEuc2Prod q).2‖ ≤ ε_tiny / 2) : nsq q = q :=
    l4Disk_nsq_eq_id hεt_pos q hw
  let F_g : Euc4 → M := F_raw ∘ nsq
  have hFg_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_g := hFraw_cd.comp hnsq_cd.contMDiff
  have hnsq_Oreg (p : StandardHandle) : nsq (handleToEuc4 p) ∈ O_reg := by
    apply hεr_sub
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
      ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le p.1.1 (euc4ToEuc2Prod (nsq (handleToEuc4 p))).2 p.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at h
    have heq : nsq (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, (euc4ToEuc2Prod (nsq (handleToEuc4 p))).2) := by
      simp [nsq, l4Disk_nsq, handleToEuc4]
    rw [heq]
    exact h.trans_lt ((hnsq_norm (handleToEuc4 p) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).trans hεt_lt_εr)
  have hFg_Ω : F_g '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ Ω_open := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact (hnsq_Oreg p).2
  have hFg_disjK : Disjoint (F_g '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K :=
    hΩ_disjK.mono_left hFg_Ω
  have hFg_bij (p : StandardHandle) : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_g (handleToEuc4 p)) ∘ F_g) (handleToEuc4 p)) := by
    have hreg := hUreg_bij (nsq (handleToEuc4 p)) (hnsq_Oreg p).1
    have hFr_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (F_raw (nsq (handleToEuc4 p))) ∘ F_raw)
        (nsq (handleToEuc4 p)) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hFraw_cd.contMDiffAt)
    have hchain := (hFr_cd.differentiableAt (by simp)).hasFDerivAt.comp (handleToEuc4 p)
      (hnsq_cd.differentiable (by simp) _).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_raw (nsq (handleToEuc4 p))) ∘ F_raw) ∘ nsq) _)
    rw [hchain.fderiv]
    exact hreg.comp (hnsq_bij (handleToEuc4 p))
  -- For `a₄ ≤ ‖p.1‖`, `F_g (handleToEuc4 p)` equals `D.disc.framing (p.1, rotated_squashed p.2)`:
  have hFg_outer_framing (p : StandardHandle) (hp : a₄ ≤ ‖(p.1 : Euc2)‖) :
      let w' : Euc2 := complexToEuc2CLE_A8
        ((OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)
          (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm p.1.1 - z₀))).val *
          normalSquashMap_ST ε_tiny (complexToEuc2CLE_A8.symm p.2.1))
      ∃ hw' : w' ∈ ClosedD2, F_g (handleToEuc4 p) = D.disc.framing (p.1, ⟨w', hw'⟩) := by
    intro w'
    have hdist : (7 / 8 : ℝ) * ρ ≤ ‖complexToEuc2CLE_A8.symm p.1.1 - z₀‖ := by
      rw [← map_sub, complexToEuc2CLE_A8_symm_norm]
      have htri : ‖p.1.1‖ - ‖u₀‖ ≤ ‖p.1.1 - u₀‖ := norm_sub_norm_le p.1.1 u₀
      linarith
    have hw'_norm : ‖w'‖ < ε_tiny := by
      dsimp only [w']
      rw [complexToEuc2CLE_A8_norm, norm_mul, unitSphere.unit, one_mul,
        normalSquashMap_ST_norm hεt_pos hεt_le1]
      exact normalSquash_ST_lt_of_le_one hεt_pos hεt_le1
        (by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_closedBall_zero_iff.mp p.2.2)
    refine ⟨mem_closedBall_zero_iff.mpr (hw'_norm.le.trans hεt_le1), ?_⟩
    rw [← D.disc.extMap_eq]
    change D.disc.extMap (complexTwoToEuc4CLE_A8 (K_mod (complexTwoToEuc4CLE_A8.symm (nsq (handleToEuc4 p))))) = _
    have hsym : complexTwoToEuc4CLE_A8.symm (nsq (handleToEuc4 p)) =
        (complexToEuc2CLE_A8.symm p.1.1, normalSquashMap_ST ε_tiny (complexToEuc2CLE_A8.symm p.2.1)) := by
      simp [nsq, l4Disk_nsq, handleToEuc4]
    rw [hsym, hKmod_outer _ hdist]
    simp [handleToEuc4, complexTwoToEuc4CLE_A8_apply, w']
  have hFg_bdy_inj : Injective (fun p : attachingRegion => F_g (handleToEuc4 p.1)) := by
    intro p q hEq
    dsimp only at hEq
    have hp4 : a₄ ≤ ‖(p.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; exact ha₄_lt1.le
    have hq4 : a₄ ≤ ‖(q.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp q.2]; exact ha₄_lt1.le
    obtain ⟨hwp, hFp⟩ := hFg_outer_framing p.1 hp4
    obtain ⟨hwq, hFq⟩ := hFg_outer_framing q.1 hq4
    rw [hFp, hFq] at hEq
    let pp : attachingRegion := ⟨(p.1.1, ⟨_, hwp⟩), p.2⟩
    let qq : attachingRegion := ⟨(q.1.1, ⟨_, hwq⟩), q.2⟩
    have hbm : b.map pp = b.map qq := by
      rw [← D.disc.agrees_boundary pp, ← D.disc.agrees_boundary qq]; exact hEq
    have hpeq := b.isEmbedding.injective hbm
    have h1 : p.1.1 = q.1.1 := by
      have h := congrArg (fun r : attachingRegion => r.1.1) hpeq
      exact h
    have h2 : complexToEuc2CLE_A8
        ((OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)
          (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm p.1.1.1 - z₀))).val *
          normalSquashMap_ST ε_tiny (complexToEuc2CLE_A8.symm p.1.2.1)) =
        complexToEuc2CLE_A8
        ((OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)
          (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm q.1.1.1 - z₀))).val *
          normalSquashMap_ST ε_tiny (complexToEuc2CLE_A8.symm q.1.2.1)) := by
      have h := congrArg (fun r : attachingRegion => r.1.2.1) hpeq
      exact h
    rw [h1] at h2
    have h3 := complexToEuc2CLE_A8.injective h2
    have h4 := mul_left_cancel₀ (unitSphere.ne _) h3
    have h5 := complexToEuc2CLE_A8.symm.injective (normalSquashMap_ST_injective hεt_pos hεt_le1 h4)
    exact Subtype.ext (Prod.ext h1 (Subtype.ext h5))
  have hAtt_cpt : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let b' : FramedDiskBoundary M K :=
    { map := fun p => F_g (handleToEuc4 p.1)
      isEmbedding := ((hFg_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hFg_bdy_inj).isEmbedding
      disjoint_obstacle := hFg_disjK.mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc' : CInfFramedDisc b' :=
    l4Disk_cinfFramedDisc_of_global_smooth b' F_g hFg_cd (fun _ => rfl) hFg_disjK hFg_bij
  have hOpen_disj : Disjoint (disc'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range b'.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hEq : F_g (handleToEuc4 p) = F_g (handleToEuc4 q.1) := hq.symm
    by_cases hp4 : ‖(p.1 : Euc2)‖ ≤ a₄
    · have hp_in : F_g (handleToEuc4 p) ∈ O_in := by
        apply hεin_sub
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
          ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hp4, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have h := norm_euc2ProdToEuc4_sub_le p.1.1 (euc4ToEuc2Prod (nsq (handleToEuc4 p))).2 p.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero] at h
        have heq : nsq (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, (euc4ToEuc2Prod (nsq (handleToEuc4 p))).2) := by
          simp [nsq, l4Disk_nsq, handleToEuc4]
        rw [heq]
        exact h.trans_lt ((hnsq_norm (handleToEuc4 p) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).trans hεt_lt_εin)
      have hq_bdy : F_g (handleToEuc4 q.1) ∈ O_bdy := by
        apply hεbdy_sub
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (q.1.1.1, 0),
          ⟨(q.1.1.1, 0), ⟨q.2, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have h := norm_euc2ProdToEuc4_sub_le q.1.1.1 (euc4ToEuc2Prod (nsq (handleToEuc4 q.1))).2 q.1.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero] at h
        have heq : nsq (handleToEuc4 q.1) = euc2ProdToEuc4 (q.1.1.1, (euc4ToEuc2Prod (nsq (handleToEuc4 q.1))).2) := by
          simp [nsq, l4Disk_nsq, handleToEuc4]
        rw [heq]
        exact h.trans_lt ((hnsq_norm (handleToEuc4 q.1) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2)).trans hεt_lt_εbdy)
      exact disjoint_left.mp hO_disj hp_in (hEq ▸ hq_bdy)
    · have hp4' : a₄ ≤ ‖(p.1 : Euc2)‖ := le_of_not_ge hp4
      have hq4' : a₄ ≤ ‖(q.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp q.2]; exact ha₄_lt1.le
      obtain ⟨hwp, hFp⟩ := hFg_outer_framing p hp4'
      obtain ⟨hwq, hFq⟩ := hFg_outer_framing q.1 hq4'
      rw [hFp, hFq] at hEq
      let qq : attachingRegion := ⟨(q.1.1, ⟨_, hwq⟩), q.2⟩
      have hmem_int : D.disc.framing (p.1, ⟨_, hwp⟩) ∈ D.disc.framing '' {r : StandardHandle | (r.1 : Euc2) ∈ OpenD2} :=
        ⟨(p.1, ⟨_, hwp⟩), hp, rfl⟩
      have hmem_bdy : D.disc.framing (p.1, ⟨_, hwp⟩) ∈ range b.map :=
        ⟨qq, (D.disc.agrees_boundary qq).symm.trans hEq.symm⟩
      exact disjoint_left.mp D.open_disj_bdy hmem_int hmem_bdy
  let D' : SmoothCap4D b' := ⟨disc', hFg_bij, hOpen_disj⟩
  -- Note `discCoreMap4D D'.disc u = F_raw (euc2ProdToEuc4 (u, 0))` for ALL `u : Euc2`!
  have hD'_core_eq : discCoreMap4D D'.disc = fun u : Euc2 => F_raw (euc2ProdToEuc4 (u, 0)) := by
    funext u
    change F_raw (nsq (euc2ProdToEuc4 (u, 0))) = _
    rw [hnsq_eq_id _ (by simp; linarith [hεt_pos])]
  have hD'_core_at (u : Euc2) : discCoreMap4D D'.disc u = F_raw (euc2ProdToEuc4 (u, 0)) :=
    congrFun hD'_core_eq u
  -- Step 8: Compute `dp_open`, `transverse`, `no_triple`, and `discSelfInterSignSum orient D'.disc`!
  have hD'_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D'.disc u = discCoreMap4D D'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
    intro u hu v hv hne hEq
    rw [hD'_core_at u, hD'_core_at v] at hEq
    by_cases hu_in : ‖u - u₀‖ < (1 / 2 : ℝ) * ρ
    · by_cases hv_in : ‖v - u₀‖ < (1 / 2 : ℝ) * ρ
      · have htri_u : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by simpa [sub_add_cancel] using norm_add_le (u - u₀) u₀
        have htri_v : ‖v‖ ≤ ‖v - u₀‖ + ‖u₀‖ := by simpa [sub_add_cancel] using norm_add_le (v - u₀) u₀
        exact ⟨by linarith, by linarith⟩
      · exact (hNo_cross u hu v hv hu_in (le_of_not_gt hv_in) hEq).elim
    · by_cases hv_in : ‖v - u₀‖ < (1 / 2 : ℝ) * ρ
      · exact (hNo_cross v hv u hu hv_in (le_of_not_gt hu_in) hEq.symm).elim
      · rw [hFraw_core_outer u (le_of_not_gt hu_in), hFraw_core_outer v (le_of_not_gt hv_in)] at hEq
        exact hD_dp_open u hu v hv hne hEq
  have hOld_ev_eq : ∀ u : Euc2, (1 / 2 : ℝ) * ρ ≤ ‖u - u₀‖ → u ∈ ClosedD2 →
      (∃ v ∈ ClosedD2, v ≠ u ∧ discCoreMap4D D.disc u = discCoreMap4D D.disc v) →
      discCoreMap4D D'.disc =ᶠ[𝓝 u] discCoreMap4D D.disc := by
    intro u hu_ge hu ⟨v, hv, hne, hEq⟩
    -- Notice `‖u - u₀‖ > (1/2) ρ` strictly! Wait: what if `‖u - u₀‖ = (1/2) ρ`?
    -- Actually `u` cannot lie in `ball u₀ (r_core / 4)`? Wait: COULD an old DP lie at `(1/2) ρ ≤ ‖u - u₀‖ < r_core / 4`?
    -- CHECK: if `u ∈ ball u₀ (r_core / 4)` AND `v ∈ ClosedD2` with `D(u) = D(v)`:
    -- Wait: `D` is injective on `ball (u₀, 0) r_inj`, so `v ∉ ball u₀ (r_core / 4)`, so `v ∈ C_out`, so `D(u) = D(v) ∈ K_out`!
    -- Meanwhile `u ∈ ball u₀ ρ` maps into `O_good ⊆ K_outᶜ`, CONTRADICTION!!
    -- Therefore EVERY old DP satisfies **`ρ < ‖u - u₀‖`** STRICTLY!!
    have hgt : (1 / 2 : ℝ) * ρ < ‖u - u₀‖ := by
      by_contra hle; push Not at hle
      have hu_Ogood : discCoreMap4D D.disc u ∈ O_good := hball_Ogood u 0 (by linarith) (by simp [hρ_pos.le])
      by_cases hv_far : r_core / 4 ≤ ‖v - u₀‖
      · have hv_Kout : discCoreMap4D D.disc v ∈ K_out :=
          ⟨v, ⟨hv, fun hb => not_lt.mpr hv_far (by rwa [Metric.mem_ball, dist_eq_norm] at hb)⟩, rfl⟩
        exact hu_Ogood.2 (hEq.symm ▸ hv_Kout)
      · have hu_inj : euc2ProdToEuc4 (u, 0) ∈ Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_inj := by
          rw [Metric.mem_ball]; exact (hball_dist u 0 (by linarith) (by simp [hρ_pos.le])).trans_lt h2ρ_lt_inj
        have hv_inj : euc2ProdToEuc4 (v, 0) ∈ Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_inj := by
          rw [Metric.mem_ball, dist_eq_norm]
          have h := norm_euc2ProdToEuc4_sub_le v 0 u₀ 0
          rw [sub_self, norm_zero, add_zero] at h
          have hrc : r_core ≤ r_inj := (min_le_left _ _).trans (min_le_left _ _)
          linarith [not_le.mp hv_far]
        have he := hD_inj_ball hu_inj hv_inj hEq
        have he1 := congrArg (fun z => (euc4ToEuc2Prod z).1) he
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at he1
        exact hne he1.symm
    let O := {w : Euc2 | (1 / 2 : ℝ) * ρ < ‖w - u₀‖}
    have hO : IsOpen O := isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    refine Filter.eventually_of_mem (hO.mem_nhds hgt) fun w hw => ?_
    rw [hD'_core_at w]; exact hFraw_core_outer w hw.le
  have hD'_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D'.disc u = discCoreMap4D D'.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) u v := by
    intro u hu v hv hne hEq
    rw [hD'_core_at u, hD'_core_at v] at hEq
    by_cases hu_in : ‖u - u₀‖ < (1 / 2 : ℝ) * ρ
    · by_cases hv_in : ‖v - u₀‖ < (1 / 2 : ℝ) * ρ
      · obtain ⟨i, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := (hInner_dp_iff u v hu_in hv_in hne).mp hEq
        · rw [← manifoldTransverseSign4D_ne_zero_iff_transverse orient (by rwa [hD'_core_at, hD'_core_at]),
            hD'_core_eq, hNew_sign i]
          rcases hsD_pm with hs | hs <;> cases σ i <;> simp [hs]
        · have hEq' : discCoreMap4D D'.disc (b_new i) = discCoreMap4D D'.disc (a_new i) := by
            rwa [hD'_core_at, hD'_core_at]
          rw [← manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq',
            manifoldTransverseSign4D_swap orient hEq'.symm, hD'_core_eq, hNew_sign i]
          rcases hsD_pm with hs | hs <;> cases σ i <;> simp [hs]
      · exact (hNo_cross u hu v hv hu_in (le_of_not_gt hv_in) hEq).elim
    · by_cases hv_in : ‖v - u₀‖ < (1 / 2 : ℝ) * ρ
      · exact (hNo_cross v hv u hu hv_in (le_of_not_gt hu_in) hEq.symm).elim
      · have hEq0 : discCoreMap4D D.disc u = discCoreMap4D D.disc v := by
          rwa [hFraw_core_outer u (le_of_not_gt hu_in), hFraw_core_outer v (le_of_not_gt hv_in)] at hEq
        have hev_u := hOld_ev_eq u (le_of_not_gt hu_in) hu ⟨v, hv, hne.symm, hEq0⟩
        have hev_v := hOld_ev_eq v (le_of_not_gt hv_in) hv ⟨u, hu, hne, hEq0.symm⟩
        have hEq' : discCoreMap4D D'.disc u = discCoreMap4D D'.disc v := by rwa [hD'_core_at, hD'_core_at]
        intro _
        have h1 : fderiv ℝ (chartAt Euc4 (discCoreMap4D D'.disc u) ∘ discCoreMap4D D'.disc) u =
            fderiv ℝ (chartAt Euc4 (discCoreMap4D D.disc u) ∘ discCoreMap4D D.disc) u := by
          rw [hev_u.self_of_nhds]; exact (hev_u.fun_comp _).fderiv_eq
        have h2 : fderiv ℝ (chartAt Euc4 (discCoreMap4D D'.disc u) ∘ discCoreMap4D D'.disc) v =
            fderiv ℝ (chartAt Euc4 (discCoreMap4D D.disc u) ∘ discCoreMap4D D.disc) v := by
          rw [hev_u.self_of_nhds]; exact (hev_v.fun_comp _).fderiv_eq
        change (LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D D'.disc u) ∘ discCoreMap4D D'.disc) u).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D D'.disc u) ∘ discCoreMap4D D'.disc) v).toLinearMap) = ⊤
        rw [h1, h2]
        exact hD_tr u hu v hv hne hEq0 hEq0
  have hD'_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D D'.disc u = discCoreMap4D D'.disc v →
      discCoreMap4D D'.disc u = discCoreMap4D D'.disc w → u = v ∨ u = w ∨ v = w := by
    intro u hu v hv w hw h1 h2
    by_cases huv : u = v; · exact Or.inl huv
    by_cases huw : u = w; · exact Or.inr (Or.inl huw)
    by_cases hvw : v = w; · exact Or.inr (Or.inr hvw)
    rw [hD'_core_at u, hD'_core_at v] at h1
    rw [hD'_core_at u, hD'_core_at w] at h2
    by_cases hu_in : ‖u - u₀‖ < (1 / 2 : ℝ) * ρ
    · have hv_in : ‖v - u₀‖ < (1 / 2 : ℝ) * ρ := by
        by_contra h; exact hNo_cross u hu v hv hu_in (le_of_not_gt h) h1
      have hw_in : ‖w - u₀‖ < (1 / 2 : ℝ) * ρ := by
        by_contra h; exact hNo_cross u hu w hw hu_in (le_of_not_gt h) h2
      obtain ⟨i, hi⟩ := (hInner_dp_iff u v hu_in hv_in huv).mp h1
      obtain ⟨j, hj⟩ := (hInner_dp_iff u w hu_in hw_in huw).mp h2
      have hij_eq : ∀ fl₁ fl₂ : Bool,
          u₀ + ρ • complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i fl₁) =
          u₀ + ρ • complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k j fl₂) → i = j ∧ fl₁ = fl₂ := by
        intro fl₁ fl₂ h
        have hc : OAIBridge.multiKinkDP k i fl₁ = OAIBridge.multiKinkDP k j fl₂ :=
          complexToEuc2CLE_A8.injective (smul_right_injective Euc2 hρ_pos.ne' (add_left_cancel h))
        have hij : i = j := by
          by_contra hne
          exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hne)
            (Metric.ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i fl₁))
            (hc ▸ Metric.ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball j fl₂))
        subst hij
        have hfl : fl₁ = fl₂ := by
          cases fl₁ <;> cases fl₂
          · rfl
          · exact (OAIBridge.multiKinkDP_ne i hc.symm).elim
          · exact (OAIBridge.multiKinkDP_ne i hc).elim
          · rfl
        exact ⟨rfl, hfl⟩
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj with ⟨hu_eq, rfl⟩ | ⟨hu_eq, rfl⟩
      · obtain ⟨rfl, _⟩ := hij_eq true true hu_eq; exact (hvw rfl).elim
      · obtain ⟨_, htf⟩ := hij_eq true false hu_eq; cases htf
      · obtain ⟨_, hft⟩ := hij_eq false true hu_eq; cases hft
      · obtain ⟨rfl, _⟩ := hij_eq false false hu_eq; exact (hvw rfl).elim
    · have hv_out : (1 / 2 : ℝ) * ρ ≤ ‖v - u₀‖ := by
        by_contra h; exact hNo_cross v hv u hu (lt_of_not_ge h) (le_of_not_gt hu_in) h1.symm
      have hw_out : (1 / 2 : ℝ) * ρ ≤ ‖w - u₀‖ := by
        by_contra h; exact hNo_cross w hw u hu (lt_of_not_ge h) (le_of_not_gt hu_in) h2.symm
      rw [hFraw_core_outer u (le_of_not_gt hu_in), hFraw_core_outer v hv_out] at h1
      rw [hFraw_core_outer u (le_of_not_gt hu_in), hFraw_core_outer w hw_out] at h2
      exact hD_no_triple u hu v hv w hw h1 h2
  -- Compute `discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc + m`!
  have hSignSum : discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc + m := by
    have hfinD : (orderedDPSet4D (discCoreMap4D D.disc)).Finite :=
      finite_orderedDPSet4D orient D.disc.contMDiff_extMap
        (fun u hu => D.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hD_tr
    have hfinD' : (orderedDPSet4D (discCoreMap4D D'.disc)).Finite :=
      finite_orderedDPSet4D orient D'.disc.contMDiff_extMap
        (fun u hu => D'.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hD'_tr
    let S_old : Finset (Euc2 × Euc2) := hfinD.toFinset
    let S_new1 : Finset (Euc2 × Euc2) := Finset.univ.image (fun i : Fin k => (a_new i, b_new i))
    let S_new2 : Finset (Euc2 × Euc2) := Finset.univ.image (fun i : Fin k => (b_new i, a_new i))
    have ha_inj : Injective a_new := fun i j h => by
      have hc := complexToEuc2CLE_A8.injective (smul_right_injective Euc2 hρ_pos.ne' (add_left_cancel h))
      by_contra hne
      exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hne)
        (Metric.ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true))
        (hc ▸ Metric.ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball j true))
    have hb_inj : Injective b_new := fun i j h => by
      have hc := complexToEuc2CLE_A8.injective (smul_right_injective Euc2 hρ_pos.ne' (add_left_cancel h))
      by_contra hne
      exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hne)
        (Metric.ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i false))
        (hc ▸ Metric.ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball j false))
    have hab_ne : ∀ i j : Fin k, a_new i ≠ b_new j := fun i j h => by
      have hc := complexToEuc2CLE_A8.injective (smul_right_injective Euc2 hρ_pos.ne' (add_left_cancel h))
      by_cases hij : i = j
      · subst hij; exact OAIBridge.multiKinkDP_ne i hc
      · exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hij)
          (Metric.ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true))
          (hc ▸ Metric.ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball j false))
    have hdisj_12 : Disjoint S_new1 S_new2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hp2
      exact hab_ne i j (congrArg Prod.fst hEq).symm
    -- Every old DP lies outside `closedBall u₀ ρ`, so `S_old` is disjoint from `S_new1 ∪ S_new2`:
    have hold_outside : ∀ p ∈ S_old, (1 / 2 : ℝ) * ρ ≤ ‖p.1 - u₀‖ ∧ (1 / 2 : ℝ) * ρ ≤ ‖p.2 - u₀‖ := by
      intro p hp
      have hp' := hfinD.mem_toFinset.mp hp
      have hge (x y : Euc2) (hx : x ∈ ClosedD2) (hy : y ∈ ClosedD2) (hne : x ≠ y)
          (hEq : discCoreMap4D D.disc x = discCoreMap4D D.disc y) : (1 / 2 : ℝ) * ρ ≤ ‖x - u₀‖ := by
        by_contra hlt; push Not at hlt
        have hx_Ogood : discCoreMap4D D.disc x ∈ O_good := hball_Ogood x 0 (by linarith) (by simp [hρ_pos.le])
        by_cases hy_far : r_core / 4 ≤ ‖y - u₀‖
        · exact hx_Ogood.2 (hEq.symm ▸ ⟨y, ⟨hy, fun hb => not_lt.mpr hy_far (by rwa [Metric.mem_ball, dist_eq_norm] at hb)⟩, rfl⟩)
        · have hx_inj : euc2ProdToEuc4 (x, 0) ∈ Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_inj := by
            rw [Metric.mem_ball]; exact (hball_dist x 0 (by linarith) (by simp [hρ_pos.le])).trans_lt h2ρ_lt_inj
          have hy_inj : euc2ProdToEuc4 (y, 0) ∈ Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_inj := by
            rw [Metric.mem_ball, dist_eq_norm]
            have h := norm_euc2ProdToEuc4_sub_le y 0 u₀ 0
            rw [sub_self, norm_zero, add_zero] at h
            have hrc : r_core ≤ r_inj := (min_le_left _ _).trans (min_le_left _ _)
            linarith [not_le.mp hy_far]
          have he := congrArg (fun z => (euc4ToEuc2Prod z).1) (hD_inj_ball hx_inj hy_inj hEq)
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at he
          exact hne he
      exact ⟨hge p.1 p.2 hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2,
        hge p.2 p.1 hp'.2.1 hp'.1 hp'.2.2.1.symm hp'.2.2.2.symm⟩
    have hdisj_old : Disjoint S_old (S_new1 ∪ S_new2) := by
      rw [Finset.disjoint_left]
      intro p hp hn
      have h1 := (hold_outside p hp).1
      rcases Finset.mem_union.mp hn with h | h
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        linarith [hnew_in_half i true]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        linarith [hnew_in_half i false]
    have hS'_eq : hfinD'.toFinset = S_old ∪ (S_new1 ∪ S_new2) := by
      ext ⟨u, v⟩
      rw [hfinD'.mem_toFinset, Finset.mem_union, Finset.mem_union, hfinD.mem_toFinset,
        Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨hu, hv, hne, hEq⟩
        rw [hD'_core_at u, hD'_core_at v] at hEq
        by_cases hu_in : ‖u - u₀‖ < (1 / 2 : ℝ) * ρ
        · have hv_in : ‖v - u₀‖ < (1 / 2 : ℝ) * ρ := by
            by_contra h; exact hNo_cross u hu v hv hu_in (le_of_not_gt h) hEq
          obtain ⟨i, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := (hInner_dp_iff u v hu_in hv_in hne).mp hEq
          · exact Or.inr (Or.inl ⟨i, Finset.mem_univ i, rfl⟩)
          · exact Or.inr (Or.inr ⟨i, Finset.mem_univ i, rfl⟩)
        · have hv_out : (1 / 2 : ℝ) * ρ ≤ ‖v - u₀‖ := by
            by_contra h; exact hNo_cross v hv u hu (lt_of_not_ge h) (le_of_not_gt hu_in) hEq.symm
          rw [hFraw_core_outer u (le_of_not_gt hu_in), hFraw_core_outer v hv_out] at hEq
          exact Or.inl ⟨hu, hv, hne, hEq⟩
      · rintro (⟨hu, hv, hne, hEq⟩ | ⟨i, _, hEq⟩ | ⟨i, _, hEq⟩)
        · have hge := hold_outside (u, v) (hfinD.mem_toFinset.mpr ⟨hu, hv, hne, hEq⟩)
          refine ⟨hu, hv, hne, ?_⟩
          rw [hD'_core_at u, hD'_core_at v, hFraw_core_outer u hge.1, hFraw_core_outer v hge.2]; exact hEq
        · cases hEq
          refine ⟨ha_in_D2 i, hb_in_D2 i, hab_ne i i, ?_⟩
          rw [hD'_core_at, hD'_core_at]
          exact (hInner_dp_iff _ _ (hnew_in_half i true) (hnew_in_half i false) (hab_ne i i)).mpr
            ⟨i, Or.inl ⟨rfl, rfl⟩⟩
        · cases hEq
          refine ⟨hb_in_D2 i, ha_in_D2 i, (hab_ne i i).symm, ?_⟩
          rw [hD'_core_at, hD'_core_at]
          exact (hInner_dp_iff _ _ (hnew_in_half i false) (hnew_in_half i true) (hab_ne i i).symm).mpr
            ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    have hOld_sum : ∑ p ∈ S_old, manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) p.1 p.2 =
        ∑ p ∈ S_old, manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) p.1 p.2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := hfinD.mem_toFinset.mp hp
      have hge := hold_outside p hp
      have hev1 := hOld_ev_eq p.1 hge.1 hp'.1 ⟨p.2, hp'.2.1, hp'.2.2.1.symm, hp'.2.2.2⟩
      have hev2 := hOld_ev_eq p.2 hge.2 hp'.2.1 ⟨p.1, hp'.1, hp'.2.2.1, hp'.2.2.2.symm⟩
      unfold manifoldTransverseSign4D
      rw [hev1.self_of_nhds]
      dsimp only
      congr 1
      unfold transverseSign
      dsimp only
      have h1 : fderiv ℝ (chartAt Euc4 (discCoreMap4D D.disc p.1) ∘ discCoreMap4D D'.disc) p.1 =
          fderiv ℝ (chartAt Euc4 (discCoreMap4D D.disc p.1) ∘ discCoreMap4D D.disc) p.1 :=
        (hev1.fun_comp _).fderiv_eq
      have h2 : fderiv ℝ (chartAt Euc4 (discCoreMap4D D.disc p.1) ∘ discCoreMap4D D'.disc) p.2 =
          fderiv ℝ (chartAt Euc4 (discCoreMap4D D.disc p.1) ∘ discCoreMap4D D.disc) p.2 :=
        (hev2.fun_comp _).fderiv_eq
      have hT : transverseDiffMap (show 2 + 2 = 4 by norm_num)
            (chartAt Euc4 (discCoreMap4D D.disc p.1) ∘ discCoreMap4D D'.disc)
            (chartAt Euc4 (discCoreMap4D D.disc p.1) ∘ discCoreMap4D D'.disc) p.1 p.2 =
          transverseDiffMap (show 2 + 2 = 4 by norm_num)
            (chartAt Euc4 (discCoreMap4D D.disc p.1) ∘ discCoreMap4D D.disc)
            (chartAt Euc4 (discCoreMap4D D.disc p.1) ∘ discCoreMap4D D.disc) p.1 p.2 := by
        apply ContinuousLinearMap.ext; intro z
        change fderiv ℝ (chartAt Euc4 (discCoreMap4D D.disc p.1) ∘ discCoreMap4D D'.disc) p.1
            (projLeft (show 2 + 2 = 4 by norm_num) z) +
          fderiv ℝ (chartAt Euc4 (discCoreMap4D D.disc p.1) ∘ discCoreMap4D D'.disc) p.2
            (projRight (show 2 + 2 = 4 by norm_num) z) = _
        rw [h1, h2]; rfl
      rw [hT]
    have hNew1_sum : ∑ p ∈ S_new1, manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) p.1 p.2 = m := by
      rw [Finset.sum_image (fun i _ j _ h => ha_inj (congrArg Prod.fst h))]
      have hterm : ∀ i : Fin k, manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) (a_new i) (b_new i) =
          s_D * (if σ i then 1 else -1) := fun i => by rw [hD'_core_eq]; exact hNew_sign i
      simp_rw [hterm, ← Finset.mul_sum]
      change s_D * OAIBridge.boolSignSum σ = m
      rw [hboolSum, ← mul_assoc]
      rcases hsD_pm with hs | hs <;> simp [hs]
    have hNew2_sum : ∑ p ∈ S_new2, manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) p.1 p.2 = m := by
      rw [Finset.sum_image (fun i _ j _ h => hb_inj (congrArg Prod.fst h))]
      have hterm : ∀ i : Fin k, manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) (b_new i) (a_new i) =
          s_D * (if σ i then 1 else -1) := fun i => by
        have hEq_ba : discCoreMap4D D'.disc (b_new i) = discCoreMap4D D'.disc (a_new i) := by
          rw [hD'_core_at, hD'_core_at]
          exact (hInner_dp_iff _ _ (hnew_in_half i false) (hnew_in_half i true) (hab_ne i i).symm).mpr
            ⟨i, Or.inr ⟨rfl, rfl⟩⟩
        rw [manifoldTransverseSign4D_swap orient hEq_ba.symm, hD'_core_eq]
        exact hNew_sign i
      simp_rw [hterm, ← Finset.mul_sum]
      change s_D * OAIBridge.boolSignSum σ = m
      rw [hboolSum, ← mul_assoc]
      rcases hsD_pm with hs | hs <;> simp [hs]
    unfold discSelfInterSignSum selfInterSignSum4D
    change (if h : (orderedDPSet4D (discCoreMap4D D'.disc)).Finite then
        (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) p.1 p.2) / 2 else 0) =
      (if h : (orderedDPSet4D (discCoreMap4D D.disc)).Finite then
        (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) p.1 p.2) / 2 else 0) + m
    rw [dite_eq_left_of_eq_true (eq_true hfinD'), dite_eq_left_of_eq_true (eq_true hfinD),
      hS'_eq, Finset.sum_union hdisj_old, Finset.sum_union hdisj_12, hOld_sum, hNew1_sum, hNew2_sum]
    change (∑ p ∈ S_old, manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) p.1 p.2 + (m + m)) / 2 =
      (∑ p ∈ S_old, manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) p.1 p.2) / 2 + m
    omega
  refine ⟨ρ, ε_tiny / 2, b', D', hρ_pos, hρ_lt_max, hρ_u₀_lt1, half_pos hεt_pos,
    ?_, ?_, ?_, hD'_dp_open, hD'_tr, hD'_no_triple, hSignSum, ?_⟩
  · intro u _ hu
    rw [hD'_core_at u]; exact hFraw_core_outer u (by linarith)
  · intro u _ hu
    rw [hD'_core_at u]
    by_cases hlt : ‖u - u₀‖ < (1 / 2 : ℝ) * ρ
    · exact (hFraw_core_inner_Ogood u hlt).1
    · rw [hFraw_core_outer u (le_of_not_gt hlt)]
      exact (hball_Ogood u 0 hu.le (by simp [hρ_pos.le])).1
  · rintro _ ⟨p, rfl⟩
    exact hFg_Ω ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩
  · intro z w hz hw
    change F_raw (nsq (complexTwoToEuc4CLE_A8 (z, w))) = _
    have hw_e : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (z, w))).2‖ ≤ ε_tiny / 2 := by
      simp [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8_norm]; exact hw.le
    rw [hnsq_eq_id _ hw_e]
    change D.disc.extMap (complexTwoToEuc4CLE_A8 (K_mod (z, w))) = _
    have hz_far : (7 / 8 : ℝ) * ρ ≤ ‖z - z₀‖ := by
      have htri : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
      linarith
    rw [hKmod_outer (z, w) hz_far, hboolSum]

/-- **Automatic Existence of a Double-Point-Free Interior Point off a Closed Set** and
**`±1` Kink Balancing (`l4Disk_balance_selfInter_by_kinks`)**:
For ANY regular, self-transverse, triple-free `D : SmoothCap4D b` having at least one interior
point `u_free ∈ OpenD2` with `D(u_free, 0) ∉ Z_avoid`, inserts `|discSelfInterSignSum orient D.disc|`
local kinks in a tiny ball around a nearby double-point-free point `u₀` to achieve exact
**`discSelfInterSignSum orient D'.disc = 0`**, while preserving `dp_open`, `transverse`,
`no_triple`, `Ω_open`-containment, `Z_avoid`-clearance on `OpenD2`, and the outer collar core! -/
theorem l4Disk_balance_selfInter_by_kinks
    (orient : SmoothOrientation4D M) {K : Set M} (hK : IsClosed K)
    {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    (hD_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (hD_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v)
    (hD_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w)
    {Ω_open : Set M} (hΩ_open : IsOpen Ω_open) (hΩ_disjK : Disjoint Ω_open K)
    (hΩ_core : range D.disc.core ⊆ Ω_open)
    {Z_avoid : Set M} (hZ_closed : IsClosed Z_avoid)
    {d_col : ℝ} (hd_col : 0 < d_col) (hd_col1 : d_col < 1)
    (hFree : ∃ u : Euc2, ‖u‖ < d_col ∧ discCoreMap4D D.disc u ∉ Z_avoid) :
    ∃ (u₀ : Euc2) (ρ ε_w : ℝ) (b' : FramedDiskBoundary M K) (D' : SmoothCap4D b'),
      0 < ρ ∧ ‖u₀‖ + ρ < d_col ∧ 0 < ε_w ∧
      (∀ u ∈ ClosedD2, ρ ≤ ‖u - u₀‖ → discCoreMap4D D'.disc u = discCoreMap4D D.disc u) ∧
      (∀ u ∈ ClosedD2, ‖u - u₀‖ < ρ → discCoreMap4D D'.disc u ∈ Ω_open \ Z_avoid) ∧
      range D'.disc.framing ⊆ Ω_open ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D D'.disc u = discCoreMap4D D'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D D'.disc u = discCoreMap4D D'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D D'.disc u = discCoreMap4D D'.disc v →
        discCoreMap4D D'.disc u = discCoreMap4D D'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient D'.disc = 0 ∧
      (∀ z w : ℂ, d_col ≤ ‖z‖ → ‖w‖ < ε_w →
        D'.disc.extMap (complexTwoToEuc4CLE_A8 (z, w)) =
          D.disc.extMap (complexTwoToEuc4CLE_A8
            (z, (OAIBridge.circlePow
              (2 * (frameOrientSign4D orient D.disc.extMap * (-discSelfInterSignSum orient D.disc)))
              (OAI.DifferentialTopology.radialDirection (z - complexToEuc2CLE_A8.symm u₀))).val * w))) := by
  obtain ⟨u_f, huf_lt, huf_avoid⟩ := hFree
  have hcore_cont : Continuous (discCoreMap4D D.disc) :=
    D.disc.contMDiff_extMap.continuous.comp
      (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  let U_free : Set Euc2 := Metric.ball (0 : Euc2) d_col ∩ (discCoreMap4D D.disc) ⁻¹' Z_avoidᶜ
  have hUfree_open : IsOpen U_free := Metric.isOpen_ball.inter (hZ_closed.isOpen_compl.preimage hcore_cont)
  have huf_mem : u_f ∈ U_free := ⟨mem_ball_zero_iff.mpr huf_lt, huf_avoid⟩
  -- The double-point projection `{u | ∃ v, (u, v) ∈ orderedDPSet4D}` is finite, while open nonempty `U_free` is infinite!
  have hfinD : (orderedDPSet4D (discCoreMap4D D.disc)).Finite :=
    finite_orderedDPSet4D orient D.disc.contMDiff_extMap
      (fun u hu => D.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hD_tr
  let DP1 : Set Euc2 := Prod.fst '' orderedDPSet4D (discCoreMap4D D.disc)
  have hDP1_fin : DP1.Finite := hfinD.image Prod.fst
  obtain ⟨r_f, hr_f_pos, hr_f_sub⟩ := Metric.isOpen_iff.mp hUfree_open u_f huf_mem
  have hball_inf : (Metric.ball u_f r_f).Infinite := by
    have hinj : Injective (fun t : ℝ => u_f + (t * (r_f / 2)) • euc2BasisFun 0) := by
      intro t₁ t₂ hEq
      have h1 := smul_left_injective ℝ (show euc2BasisFun 0 ≠ 0 by
        intro h0; have := congrArg (fun v : Euc2 => v 0) h0
        simp [euc2BasisFun, EuclideanSpace.basisFun_apply] at this) (add_left_cancel hEq)
      exact mul_right_cancel₀ (half_pos hr_f_pos).ne' h1
    refine ((Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).image hinj.injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg ht.1.le (half_pos hr_f_pos).le)]
    have hb0 : ‖euc2BasisFun 0‖ = 1 := by simp [euc2BasisFun]
    rw [hb0, mul_one]; nlinarith [ht.2, hr_f_pos]
  obtain ⟨u₀, hu₀_ball, hu₀_notDP⟩ := (hball_inf.sdiff hDP1_fin).nonempty
  have hu₀_mem : u₀ ∈ U_free := hr_f_sub hu₀_ball
  have hu₀_lt_d : ‖u₀‖ < d_col := mem_ball_zero_iff.mp hu₀_mem.1
  have hu₀_nodp : ∀ v ∈ ClosedD2, v ≠ u₀ → discCoreMap4D D.disc v ≠ discCoreMap4D D.disc u₀ := by
    intro v hv hne hEq
    exact hu₀_notDP ⟨(u₀, v), ⟨mem_closedBall_zero_iff.mpr (hu₀_lt_d.trans hd_col1).le, hv, hne.symm, hEq.symm⟩, rfl⟩
  obtain ⟨ρ, ε_w, b', D', hρ_pos, hρ_lt, _, hεw_pos, hOut, hIn, hΩ', hdp', htr', hnt', hSum, hTw⟩ :=
    l4Disk_insert_multiKink orient hK D hD_dp_open hD_tr hD_no_triple
      (hu₀_lt_d.trans hd_col1) hu₀_nodp hΩ_open hΩ_disjK hΩ_core hZ_closed hu₀_mem.2
      (sub_pos.mpr hu₀_lt_d) (-discSelfInterSignSum orient D.disc)
  refine ⟨u₀, ρ, ε_w, b', D', hρ_pos, by linarith, hεw_pos, hOut, hIn, hΩ', hdp', htr', hnt',
    by rw [hSum, add_neg_cancel], ?_⟩
  · intro z w hz hw
    exact hTw z w (by linarith) hw

end MultiKinkInsertion

/-! ## Section 3 — Relative Normal Euler Trivialization, Exact `SwarmLevel4OutletDisk` & Stage-3 Parent Gauge -/

section RelativeEulerAndOutletDisk

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Real-linear multiplication by `c : ℂ` transported to `Euc2` via `complexToEuc2CLE_A8`. -/
def l4Disk_complexMulCLM (c : ℂ) : Euc2 →L[ℝ] Euc2 :=
  complexToEuc2CLE_A8.toContinuousLinearMap.comp
    (((ContinuousLinearMap.mul ℝ ℂ) c).comp complexToEuc2CLE_A8.symm.toContinuousLinearMap)

@[simp] lemma l4Disk_complexMulCLM_apply (c : ℂ) (w : Euc2) :
    l4Disk_complexMulCLM c w = complexToEuc2CLE_A8 (c * complexToEuc2CLE_A8.symm w) := rfl

lemma l4Disk_complexMulCLM_one : l4Disk_complexMulCLM (1 : ℂ) = ContinuousLinearMap.id ℝ Euc2 := by
  apply ContinuousLinearMap.ext; intro w
  simp [l4Disk_complexMulCLM_apply]

lemma l4Disk_complexMulCLM_comp (c₁ c₂ : ℂ) :
    (l4Disk_complexMulCLM c₁).comp (l4Disk_complexMulCLM c₂) = l4Disk_complexMulCLM (c₁ * c₂) := by
  apply ContinuousLinearMap.ext; intro w
  simp [l4Disk_complexMulCLM_apply, mul_assoc]

lemma l4Disk_complexMulCLM_bijective {c : ℂ} (hc : c ≠ 0) :
    Function.Bijective (l4Disk_complexMulCLM c) := by
  refine ⟨fun w₁ w₂ h => ?_, fun w => ⟨l4Disk_complexMulCLM c⁻¹ w, ?_⟩⟩
  · have h1 := complexToEuc2CLE_A8.injective h
    exact complexToEuc2CLE_A8.symm.injective (mul_left_cancel₀ hc h1)
  · simp [l4Disk_complexMulCLM_apply, ← mul_assoc, mul_inv_cancel₀ hc]

/-- Two `SmoothCap4D`s with identical core maps on `ClosedD2` (and double points strictly in
`OpenD2`) share identical `dp_open`, `transverse`, `no_triple`, and `discSelfInterSignSum`! -/
theorem l4Disk_preserve_dp_invariants_of_eqCore
    (orient : SmoothOrientation4D M) {K : Set M}
    {b b' : FramedDiskBoundary M K} (D : SmoothCap4D b) (D' : SmoothCap4D b')
    (hCoreEq : ∀ u ∈ ClosedD2, discCoreMap4D D'.disc u = discCoreMap4D D.disc u)
    (hD_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (hD_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v)
    (hD_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w) :
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D'.disc u = discCoreMap4D D'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D'.disc u = discCoreMap4D D'.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) u v) ∧
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D D'.disc u = discCoreMap4D D'.disc v →
      discCoreMap4D D'.disc u = discCoreMap4D D'.disc w → u = v ∨ u = w ∨ v = w) ∧
    discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc := by
  have hev_open : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D D'.disc =ᶠ[𝓝 u] discCoreMap4D D.disc :=
    fun u hu => Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))
      fun w hw => hCoreEq w (Metric.ball_subset_closedBall hw)
  have hdp_open' : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D'.disc u = discCoreMap4D D'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
    intro u hu v hv hne hEq
    rw [hCoreEq u hu, hCoreEq v hv] at hEq
    exact hD_dp_open u hu v hv hne hEq
  have hsign_eq : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) u v =
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v := by
    intro u hu v hv hne hEq
    obtain ⟨hu1, hv1⟩ := hD_dp_open u hu v hv hne hEq
    have hev_u := hev_open u hu1
    have hev_v := hev_open v hv1
    unfold manifoldTransverseSign4D
    rw [hev_u.self_of_nhds]
    dsimp only
    congr 1
    unfold transverseSign
    dsimp only
    have hT : transverseDiffMap (show 2 + 2 = 4 by norm_num)
          (chartAt Euc4 (discCoreMap4D D.disc u) ∘ discCoreMap4D D'.disc)
          (chartAt Euc4 (discCoreMap4D D.disc u) ∘ discCoreMap4D D'.disc) u v =
        transverseDiffMap (show 2 + 2 = 4 by norm_num)
          (chartAt Euc4 (discCoreMap4D D.disc u) ∘ discCoreMap4D D.disc)
          (chartAt Euc4 (discCoreMap4D D.disc u) ∘ discCoreMap4D D.disc) u v := by
      apply ContinuousLinearMap.ext; intro z
      change fderiv ℝ (chartAt Euc4 (discCoreMap4D D.disc u) ∘ discCoreMap4D D'.disc) u
          (projLeft (show 2 + 2 = 4 by norm_num) z) +
        fderiv ℝ (chartAt Euc4 (discCoreMap4D D.disc u) ∘ discCoreMap4D D'.disc) v
          (projRight (show 2 + 2 = 4 by norm_num) z) = _
      rw [(hev_u.fun_comp _).fderiv_eq, (hev_v.fun_comp _).fderiv_eq]; rfl
    rw [hT]
  have htr' : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D'.disc u = discCoreMap4D D'.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) u v := by
    intro u hu v hv hne hEq
    have hEq0 : discCoreMap4D D.disc u = discCoreMap4D D.disc v := by
      rwa [hCoreEq u hu, hCoreEq v hv] at hEq
    rw [← manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq, hsign_eq u hu v hv hne hEq0,
      manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq0]
    exact hD_tr u hu v hv hne hEq0
  have hnt' : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D D'.disc u = discCoreMap4D D'.disc v →
      discCoreMap4D D'.disc u = discCoreMap4D D'.disc w → u = v ∨ u = w ∨ v = w := by
    intro u hu v hv w hw h1 h2
    rw [hCoreEq u hu, hCoreEq v hv] at h1
    rw [hCoreEq u hu, hCoreEq w hw] at h2
    exact hD_no_triple u hu v hv w hw h1 h2
  have hdp_set : orderedDPSet4D (discCoreMap4D D'.disc) = orderedDPSet4D (discCoreMap4D D.disc) := by
    ext ⟨u, v⟩
    simp only [orderedDPSet4D, mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hv, hne, hEq⟩
      exact ⟨hu, hv, hne, by rwa [hCoreEq u hu, hCoreEq v hv] at hEq⟩
    · rintro ⟨hu, hv, hne, hEq⟩
      exact ⟨hu, hv, hne, by rwa [hCoreEq u hu, hCoreEq v hv]⟩
  have hfinD : (orderedDPSet4D (discCoreMap4D D.disc)).Finite :=
    finite_orderedDPSet4D orient D.disc.contMDiff_extMap
      (fun u hu => D.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hD_tr
  have hfinD' : (orderedDPSet4D (discCoreMap4D D'.disc)).Finite := hdp_set ▸ hfinD
  refine ⟨hdp_open', htr', hnt', ?_⟩
  classical
  unfold discSelfInterSignSum selfInterSignSum4D
  change (if h : (orderedDPSet4D (discCoreMap4D D'.disc)).Finite then
      (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) p.1 p.2) / 2
    else 0) =
    (if h : (orderedDPSet4D (discCoreMap4D D.disc)).Finite then
      (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) p.1 p.2) / 2
    else 0)
  rw [dite_eq_left_of_eq_true (eq_true hfinD'), dite_eq_left_of_eq_true (eq_true hfinD)]
  congr 1
  have hfs : hfinD'.toFinset = hfinD.toFinset := by
    ext p; simp only [Set.Finite.mem_toFinset, hdp_set]
  rw [hfs]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := hfinD.mem_toFinset.mp hp
  exact hsign_eq p.1 hp'.1 p.2 hp'.2.1 hp'.2.2.1 hp'.2.2.2

/-- Smoothness of the normal 2×2 block `(u, w) ↦ normalBlock4D_A8 (fderiv ℝ H (u, 0)) w`
for any `C^∞` map `H : Euc4 → Euc4` on an open set `W_H` containing `Ann × {0}`. -/
lemma l4Disk_contDiffOn_normalBlock_fderiv
    {Ann : Set Euc2} {W_H : Set Euc4} {H : Euc4 → Euc4}
    (hWH_o : IsOpen W_H) (hH : ContDiffOn ℝ ∞ H W_H)
    (hAnn_sub : ∀ u ∈ Ann, euc2ProdToEuc4 (u, 0) ∈ W_H) :
    ContDiffOn ℝ ∞
      (fun p : Euc2 × Euc2 => normalBlock4D_A8 (fderiv ℝ H (euc2ProdToEuc4 (p.1, 0))) p.2)
      (Ann ×ˢ Set.univ) := by
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ H) W_H := by
    intro x hx
    exact ((hH.contDiffAt (hWH_o.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  have hfd_u : ContDiffOn ℝ ∞ (fun p : Euc2 × Euc2 => fderiv ℝ H (euc2ProdToEuc4 (p.1, 0)))
      (Ann ×ˢ Set.univ) :=
    hfd_cd.comp (contDiff_euc2ProdToEuc4.comp (contDiff_fst.prodMk contDiff_const)).contDiffOn
      (fun p hp => hAnn_sub p.1 hp.1)
  have hvec : ContDiffOn ℝ ∞ (fun p : Euc2 × Euc2 => euc2ProdToEuc4 (0, p.2)) (Ann ×ˢ Set.univ) :=
    (contDiff_euc2ProdToEuc4.comp (contDiff_const.prodMk contDiff_snd)).contDiffOn
  have happ : ContDiffOn ℝ ∞ (fun p : Euc2 × Euc2 => fderiv ℝ H (euc2ProdToEuc4 (p.1, 0))
      (euc2ProdToEuc4 (0, p.2))) (Ann ×ˢ Set.univ) :=
    hfd_u.clm_apply hvec
  exact (contDiff_snd.comp contDiff_euc4ToEuc2Prod).comp_contDiffOn happ

/-- **Explicit `C^∞` Gram–Schmidt + Cramer Inverse Isotopy (`l4Disk_smooth_isotopy_of_angleLift`)**:
Given a smooth family of positive-determinant normal blocks `A : Euc2 → (Euc2 →L[ℝ] Euc2)` on the
annulus `{d < ‖u‖ < R}` admitting a smooth real angle lift `θ : Euc2 → ℝ` for its normalized first
column (i.e. vanishing relative normal Euler obstruction `e = 0`), constructs an explicit closed-form
`C^∞` isotopy `P : ℝ × Euc2 → (Euc2 →L[ℝ] Euc2)` with `P(t, u) = id` for `t ≤ 0`,
`(A u).comp (P(t, u)) = id` for `t ≥ 1`, and `Function.Bijective (P(t, u))` everywhere! -/
theorem l4Disk_smooth_isotopy_of_angleLift
    {d R : ℝ} (A : Euc2 → (Euc2 →L[ℝ] Euc2)) (θ : Euc2 → ℝ)
    (hA_cd : ContDiffOn ℝ ∞ (fun p : Euc2 × Euc2 => A p.1 p.2)
      ({u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R} ×ˢ Set.univ))
    (hA_det : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → 0 < LinearMap.det (A u).toLinearMap)
    (hθ_cd : ContDiffOn ℝ ∞ θ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R})
    (hθ_cos : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      Real.cos (θ u) = A u (euc2BasisFun 0) 0 /
        Real.sqrt ((A u (euc2BasisFun 0) 0) ^ 2 + (A u (euc2BasisFun 0) 1) ^ 2))
    (hθ_sin : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      Real.sin (θ u) = A u (euc2BasisFun 0) 1 /
        Real.sqrt ((A u (euc2BasisFun 0) 0) ^ 2 + (A u (euc2BasisFun 0) 1) ^ 2)) :
    ∃ P : ℝ × Euc2 → (Euc2 →L[ℝ] Euc2),
      ContDiffOn ℝ ∞ (fun p : (ℝ × Euc2) × Euc2 => P p.1 p.2)
        ((Set.univ ×ˢ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R}) ×ˢ Set.univ) ∧
      (∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → ∀ t ≤ 0,
        P (t, u) = ContinuousLinearMap.id ℝ Euc2) ∧
      (∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → ∀ t ≥ 1,
        (A u).comp (P (t, u)) = ContinuousLinearMap.id ℝ Euc2) ∧
      (∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → ∀ t : ℝ, Function.Bijective (P (t, u))) := by
  let Ann : Set Euc2 := {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R}
  let fa : Euc2 → ℝ := fun u => A u (euc2BasisFun 0) 0
  let fc : Euc2 → ℝ := fun u => A u (euc2BasisFun 0) 1
  let fb : Euc2 → ℝ := fun u => A u (euc2BasisFun 1) 0
  let fd : Euc2 → ℝ := fun u => A u (euc2BasisFun 1) 1
  have hcol_cd (i : Fin 2) : ContDiffOn ℝ ∞ (fun u : Euc2 => A u (euc2BasisFun i)) Ann :=
    hA_cd.comp (contDiffOn_id.prodMk contDiffOn_const) (fun u hu => ⟨hu, mem_univ _⟩)
  have hfa_cd : ContDiffOn ℝ ∞ fa Ann := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn (hcol_cd 0)
  have hfc_cd : ContDiffOn ℝ ∞ fc Ann := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn (hcol_cd 0)
  have hfb_cd : ContDiffOn ℝ ∞ fb Ann := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn (hcol_cd 1)
  have hfd_cd : ContDiffOn ℝ ∞ fd Ann := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn (hcol_cd 1)
  have hadbc (u : Euc2) (hu : u ∈ Ann) : 0 < fa u * fd u - fb u * fc u := by
    have hd := hA_det u hu.1 hu.2
    rw [det_euc2_clm_A8] at hd; exact hd
  have hac_pos (u : Euc2) (hu : u ∈ Ann) : 0 < (fa u) ^ 2 + (fc u) ^ 2 := by
    by_contra hle; push Not at hle
    have ha0 : fa u = 0 := by nlinarith [sq_nonneg (fa u), sq_nonneg (fc u)]
    have hc0 : fc u = 0 := by nlinarith [sq_nonneg (fa u), sq_nonneg (fc u)]
    have hpos := hadbc u hu
    rw [ha0, hc0] at hpos; norm_num at hpos
  let fr : Euc2 → ℝ := fun u => Real.sqrt ((fa u) ^ 2 + (fc u) ^ 2)
  have hfr_pos (u : Euc2) (hu : u ∈ Ann) : 0 < fr u := Real.sqrt_pos.mpr (hac_pos u hu)
  have hfr_sq (u : Euc2) (hu : u ∈ Ann) : (fr u) ^ 2 = (fa u) ^ 2 + (fc u) ^ 2 :=
    Real.sq_sqrt (hac_pos u hu).le
  have hfr_cd : ContDiffOn ℝ ∞ fr Ann :=
    ((hfa_cd.pow 2).add (hfc_cd.pow 2)).sqrt (fun u hu => (hac_pos u hu).ne')
  let fα : Euc2 → ℝ := fun u => (fa u * fb u + fc u * fd u) / fr u
  let fβ : Euc2 → ℝ := fun u => (fa u * fd u - fb u * fc u) / fr u
  have hfβ_pos (u : Euc2) (hu : u ∈ Ann) : 0 < fβ u := div_pos (hadbc u hu) (hfr_pos u hu)
  have hfα_cd : ContDiffOn ℝ ∞ fα Ann :=
    ((hfa_cd.mul hfb_cd).add (hfc_cd.mul hfd_cd)).div hfr_cd (fun u hu => (hfr_pos u hu).ne')
  have hfβ_cd : ContDiffOn ℝ ∞ fβ Ann :=
    ((hfa_cd.mul hfd_cd).sub (hfb_cd.mul hfc_cd)).div hfr_cd (fun u hu => (hfr_pos u hu).ne')
  let s : ℝ → ℝ := Real.smoothTransition
  let u00 : ℝ × Euc2 → ℝ := fun p => (1 - s p.1) + s p.1 * fr p.2
  let u01 : ℝ × Euc2 → ℝ := fun p => s p.1 * fα p.2
  let u11 : ℝ × Euc2 → ℝ := fun p => (1 - s p.1) + s p.1 * fβ p.2
  let q00 : ℝ × Euc2 → ℝ := fun p => Real.cos (s p.1 * θ p.2) * u00 p
  let q01 : ℝ × Euc2 → ℝ := fun p => Real.cos (s p.1 * θ p.2) * u01 p - Real.sin (s p.1 * θ p.2) * u11 p
  let q10 : ℝ × Euc2 → ℝ := fun p => Real.sin (s p.1 * θ p.2) * u00 p
  let q11 : ℝ × Euc2 → ℝ := fun p => Real.sin (s p.1 * θ p.2) * u01 p + Real.cos (s p.1 * θ p.2) * u11 p
  let detQ : ℝ × Euc2 → ℝ := fun p => u00 p * u11 p
  have hu00_pos (p : ℝ × Euc2) (hp : p.2 ∈ Ann) : 0 < u00 p := by
    dsimp only [u00]
    have hs0 := Real.smoothTransition.nonneg p.1
    have hs1 := Real.smoothTransition.le_one p.1
    by_cases h0 : s p.1 = 0
    · rw [h0]; norm_num
    · have hpos : 0 < s p.1 := lt_of_le_of_ne hs0 (Ne.symm h0)
      nlinarith [hfr_pos p.2 hp]
  have hu11_pos (p : ℝ × Euc2) (hp : p.2 ∈ Ann) : 0 < u11 p := by
    dsimp only [u11]
    have hs0 := Real.smoothTransition.nonneg p.1
    have hs1 := Real.smoothTransition.le_one p.1
    by_cases h0 : s p.1 = 0
    · rw [h0]; norm_num
    · have hpos : 0 < s p.1 := lt_of_le_of_ne hs0 (Ne.symm h0)
      nlinarith [hfβ_pos p.2 hp]
  have hdetQ_pos (p : ℝ × Euc2) (hp : p.2 ∈ Ann) : 0 < detQ p :=
    mul_pos (hu00_pos p hp) (hu11_pos p hp)
  have hdetQ_eq (p : ℝ × Euc2) : q00 p * q11 p - q01 p * q10 p = detQ p := by
    have hcs : Real.cos (s p.1 * θ p.2) ^ 2 + Real.sin (s p.1 * θ p.2) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    dsimp only [q00, q01, q10, q11, detQ]
    linear_combination (u00 p * u11 p) * hcs
  let m00 : ℝ × Euc2 → ℝ := fun p => q11 p / detQ p
  let m01 : ℝ × Euc2 → ℝ := fun p => -(q01 p) / detQ p
  let m10 : ℝ × Euc2 → ℝ := fun p => -(q10 p) / detQ p
  let m11 : ℝ × Euc2 → ℝ := fun p => q00 p / detQ p
  let P : ℝ × Euc2 → (Euc2 →L[ℝ] Euc2) := fun p => mat2CLM_A8 (m00 p) (m01 p) (m10 p) (m11 p)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · -- Smoothness on `(univ ×ˢ Ann) ×ˢ univ`:
    let S := (Set.univ : Set ℝ) ×ˢ Ann
    have hs_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc2 => s p.1) S :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    have hθ_S : ContDiffOn ℝ ∞ (fun p : ℝ × Euc2 => θ p.2) S :=
      hθ_cd.comp contDiffOn_snd (fun _ hp => (by exact hp.2))
    have hfr_S : ContDiffOn ℝ ∞ (fun p : ℝ × Euc2 => fr p.2) S :=
      hfr_cd.comp contDiffOn_snd (fun _ hp => (by exact hp.2))
    have hfα_S : ContDiffOn ℝ ∞ (fun p : ℝ × Euc2 => fα p.2) S :=
      hfα_cd.comp contDiffOn_snd (fun _ hp => (by exact hp.2))
    have hfβ_S : ContDiffOn ℝ ∞ (fun p : ℝ × Euc2 => fβ p.2) S :=
      hfβ_cd.comp contDiffOn_snd (fun _ hp => (by exact hp.2))
    have hcos_S : ContDiffOn ℝ ∞ (fun p : ℝ × Euc2 => Real.cos (s p.1 * θ p.2)) S :=
      Real.contDiff_cos.comp_contDiffOn (hs_cd.mul hθ_S)
    have hsin_S : ContDiffOn ℝ ∞ (fun p : ℝ × Euc2 => Real.sin (s p.1 * θ p.2)) S :=
      Real.contDiff_sin.comp_contDiffOn (hs_cd.mul hθ_S)
    have hu00_S : ContDiffOn ℝ ∞ u00 S := (contDiffOn_const.sub hs_cd).add (hs_cd.mul hfr_S)
    have hu01_S : ContDiffOn ℝ ∞ u01 S := hs_cd.mul hfα_S
    have hu11_S : ContDiffOn ℝ ∞ u11 S := (contDiffOn_const.sub hs_cd).add (hs_cd.mul hfβ_S)
    have hq00_S : ContDiffOn ℝ ∞ q00 S := hcos_S.mul hu00_S
    have hq01_S : ContDiffOn ℝ ∞ q01 S := (hcos_S.mul hu01_S).sub (hsin_S.mul hu11_S)
    have hq10_S : ContDiffOn ℝ ∞ q10 S := hsin_S.mul hu00_S
    have hq11_S : ContDiffOn ℝ ∞ q11 S := (hsin_S.mul hu01_S).add (hcos_S.mul hu11_S)
    have hdetQ_S : ContDiffOn ℝ ∞ detQ S := hu00_S.mul hu11_S
    have hm00_S : ContDiffOn ℝ ∞ m00 S := hq11_S.div hdetQ_S (fun p hp => (hdetQ_pos p hp.2).ne')
    have hm01_S : ContDiffOn ℝ ∞ m01 S := hq01_S.neg.div hdetQ_S (fun p hp => (hdetQ_pos p hp.2).ne')
    have hm10_S : ContDiffOn ℝ ∞ m10 S := hq10_S.neg.div hdetQ_S (fun p hp => (hdetQ_pos p hp.2).ne')
    have hm11_S : ContDiffOn ℝ ∞ m11 S := hq00_S.div hdetQ_S (fun p hp => (hdetQ_pos p hp.2).ne')
    have hpi : ContDiffOn ℝ ∞ (fun p : (ℝ × Euc2) × Euc2 => fun i : Fin 2 =>
        ![m00 p.1 * p.2 0 + m01 p.1 * p.2 1, m10 p.1 * p.2 0 + m11 p.1 * p.2 1] i)
        (S ×ˢ Set.univ) := by
      refine contDiffOn_pi.mpr fun i => ?_
      fin_cases i
      · exact ((hm00_S.comp contDiffOn_fst (fun _ hp => (by exact hp.1))).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).contDiffOn).add
          ((hm01_S.comp contDiffOn_fst (fun _ hp => (by exact hp.1))).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).contDiffOn)
      · exact ((hm10_S.comp contDiffOn_fst (fun _ hp => (by exact hp.1))).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).contDiffOn).add
          ((hm11_S.comp contDiffOn_fst (fun _ hp => (by exact hp.1))).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).contDiffOn)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi
  · -- `t ≤ 0 → P (t, u) = id`:
    intro u _ _ t ht
    have hs0 : s t = 0 := Real.smoothTransition.zero_of_nonpos ht
    apply ContinuousLinearMap.ext; intro v
    apply PiLp.ext; intro i
    fin_cases i <;>
      simp [P, mat2CLM_A8_apply, m00, m01, m10, m11, q00, q01, q10, q11, detQ, u00, u01, u11, hs0, mkEuc2]
  · -- `t ≥ 1 → (A u).comp (P (t, u)) = id`:
    intro u hd hR t ht
    have hu : u ∈ Ann := ⟨hd, hR⟩
    have hs1 : s t = 1 := Real.smoothTransition.one_of_one_le ht
    have hcosθ : Real.cos (θ u) = fa u / fr u := hθ_cos u hd hR
    have hsinθ : Real.sin (θ u) = fc u / fr u := hθ_sin u hd hR
    have hq00_1 : q00 (t, u) = fa u := by
      simp only [q00, u00, hs1, one_mul, sub_self, zero_add, hcosθ]
      field_simp [(hfr_pos u hu).ne']
    have hq10_1 : q10 (t, u) = fc u := by
      simp only [q10, u00, hs1, one_mul, sub_self, zero_add, hsinθ]
      field_simp [(hfr_pos u hu).ne']
    have hq01_1 : q01 (t, u) = fb u := by
      simp only [q01, u01, u11, hs1, one_mul, sub_self, zero_add, hcosθ, hsinθ, fα, fβ]
      field_simp [(hfr_pos u hu).ne']
      rw [hfr_sq u hu]; ring
    have hq11_1 : q11 (t, u) = fd u := by
      simp only [q11, u01, u11, hs1, one_mul, sub_self, zero_add, hcosθ, hsinθ, fα, fβ]
      field_simp [(hfr_pos u hu).ne']
      rw [hfr_sq u hu]; ring
    have hdet1 : detQ (t, u) = fa u * fd u - fb u * fc u := by
      rw [← hdetQ_eq (t, u), hq00_1, hq01_1, hq10_1, hq11_1]
    have hdet1_ne : fa u * fd u - fb u * fc u ≠ 0 := (hadbc u hu).ne'
    apply ContinuousLinearMap.ext; intro v
    change A u (P (t, u) v) = v
    have hPv_decomp : P (t, u) v = (P (t, u) v 0) • euc2BasisFun 0 + (P (t, u) v 1) • euc2BasisFun 1 := by
      apply PiLp.ext; intro i; fin_cases i <;>
        simp [euc2BasisFun, EuclideanSpace.basisFun_apply]
    rw [hPv_decomp, map_add, map_smul, map_smul]
    apply PiLp.ext; intro i
    fin_cases i
    · simp only [P, mat2CLM_A8_apply, m00, m01, m10, m11, hq00_1, hq01_1, hq10_1, hq11_1, hdet1,
        mkEuc2, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (fd u / (fa u * fd u - fb u * fc u) * v 0 + -(fb u) / (fa u * fd u - fb u * fc u) * v 1) * fa u +
          (-(fc u) / (fa u * fd u - fb u * fc u) * v 0 + fa u / (fa u * fd u - fb u * fc u) * v 1) * fb u = v 0
      calc (fd u / (fa u * fd u - fb u * fc u) * v 0 + -(fb u) / (fa u * fd u - fb u * fc u) * v 1) * fa u +
            (-(fc u) / (fa u * fd u - fb u * fc u) * v 0 + fa u / (fa u * fd u - fb u * fc u) * v 1) * fb u
          = ((fa u * fd u - fb u * fc u) * v 0) / (fa u * fd u - fb u * fc u) := by ring
        _ = v 0 := mul_div_cancel_left₀ (v 0) hdet1_ne
    · simp only [P, mat2CLM_A8_apply, m00, m01, m10, m11, hq00_1, hq01_1, hq10_1, hq11_1, hdet1,
        mkEuc2, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (fd u / (fa u * fd u - fb u * fc u) * v 0 + -(fb u) / (fa u * fd u - fb u * fc u) * v 1) * fc u +
          (-(fc u) / (fa u * fd u - fb u * fc u) * v 0 + fa u / (fa u * fd u - fb u * fc u) * v 1) * fd u = v 1
      calc (fd u / (fa u * fd u - fb u * fc u) * v 0 + -(fb u) / (fa u * fd u - fb u * fc u) * v 1) * fc u +
            (-(fc u) / (fa u * fd u - fb u * fc u) * v 0 + fa u / (fa u * fd u - fb u * fc u) * v 1) * fd u
          = ((fa u * fd u - fb u * fc u) * v 1) / (fa u * fd u - fb u * fc u) := by ring
        _ = v 1 := mul_div_cancel_left₀ (v 1) hdet1_ne
  · -- `Bijective (P (t, u))` everywhere:
    intro u hd hR t
    have hdp : 0 < detQ (t, u) := hdetQ_pos (t, u) ⟨hd, hR⟩
    rw [bijective_iff_det_ne_zero_A8]
    dsimp only [P]
    rw [det_mat2CLM_A8]
    have hval : m00 (t, u) * m11 (t, u) - m01 (t, u) * m10 (t, u) = (detQ (t, u))⁻¹ := by
      dsimp only [m00, m01, m10, m11]
      have hne := hdp.ne'
      have hq := hdetQ_eq (t, u)
      field_simp [hne]
      linarith
    rw [hval]
    exact inv_ne_zero hdp.ne'

/-- **Balanced + Null-Euler Cap → Exact `SwarmLevel4OutletDisk` (`l4Disk_outletDisk_of_balanced_angleLift`)**:
Combines `l4Disk_smooth_isotopy_of_angleLift` with Module 1's `l4Disk_collar_blend_of_nullTransition`
to construct a literal `SwarmLevel4OutletDisk orient K g ψ D_o U_mod` whose core is IDENTICAL to `D`
on `ClosedD2` and whose full framing stays inside `Ω_open`. -/
theorem l4Disk_outletDisk_of_balanced_angleLift
    (orient : SmoothOrientation4D M) {K : Set M}
    {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    (g : FramedCircle) (ψ : complexTwoSpace → M)
    (D_o : ambientSelfMap) (U_mod : Set complexTwoSpace)
    (hD_diffeo : DiffeoOn D_o (zeroSlice closedUnitDisk))
    (hD_germ : SameBoundaryGerm D_o g.chart)
    (hModel_open : IsOpen U_mod)
    (hModel_disk : D_o '' zeroSlice (Metric.ball (0 : ℂ) 1) ⊆ U_mod)
    (hD_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (hD_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v)
    (hD_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w)
    (hD_balanced : discSelfInterSignSum orient D.disc = 0)
    {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4}
    (hUcol_o : IsOpen U_col) (hVcol_o : IsOpen V_col)
    {d R ε_col : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hR1 : 1 < R) (hεcol : 0 < ε_col)
    (hAnn_sub_U : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col)
    (hΦcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) U_col)
    (hΦcol_bij : ∀ q ∈ U_col, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
        (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm)) q))
    (hΦcol_maps : MapsTo (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv ((ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q)
    (hΦ_right : ∀ y ∈ V_col, (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y)
    (hCore_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      D.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    (θ : Euc2 → ℝ)
    (hA_det : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap)
    (hθ_cd : ContDiffOn ℝ ∞ θ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R})
    (hθ_cos : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))
      Real.cos (θ u) = A (euc2BasisFun 0) 0 /
        Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2))
    (hθ_sin : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))
      Real.sin (θ u) = A (euc2BasisFun 0) 1 /
        Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2))
    {Ω_open : Set M} (hΩo : IsOpen Ω_open) (hΩ_disjK : Disjoint Ω_open K)
    (hΩ_core : range D.disc.core ⊆ Ω_open) :
    ∃ F : SwarmLevel4OutletDisk orient K g ψ D_o U_mod,
      (∀ u ∈ ClosedD2, discCoreMap4D F.disc.disc u = discCoreMap4D D.disc u) ∧
      range F.disc.disc.framing ⊆ Ω_open := by
  let W_H : Set Euc4 := D.disc.extMap ⁻¹' V_col
  have hWH_o : IsOpen W_H := hVcol_o.preimage D.disc.contMDiff_extMap.continuous
  have hH_cd : ContDiffOn ℝ ∞ (Φ_inv ∘ D.disc.extMap) W_H :=
    contMDiffOn_iff_contDiffOn.mp
      (hΦinv_cd.comp D.disc.contMDiff_extMap.contMDiffOn (fun _ h => h))
  have hAnn_WH : ∀ u ∈ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R}, euc2ProdToEuc4 (u, 0) ∈ W_H := by
    intro u hu
    change D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col
    rw [hCore_match u hu.1 hu.2]
    exact hΦcol_maps (hAnn_sub_U ⟨by simpa using hu.1, by simpa using hu.2, by simpa using hεcol⟩)
  have hA_cd : ContDiffOn ℝ ∞ (fun p : Euc2 × Euc2 =>
      normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (p.1, 0))) p.2)
      ({u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R} ×ˢ Set.univ) :=
    l4Disk_contDiffOn_normalBlock_fderiv hWH_o hH_cd hAnn_WH
  obtain ⟨P, hP_cd, hP_zero, hP_one, hP_bij⟩ :=
    l4Disk_smooth_isotopy_of_angleLift
      (fun u => normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0))))
      θ hA_cd hA_det hθ_cd hθ_cos hθ_sin
  obtain ⟨b', D', hCollar, hCoreEq, hFraming⟩ :=
    l4Disk_collar_blend_of_nullTransition D g ψ hUcol_o hVcol_o hd0 hd1 hR1 hεcol
      hAnn_sub_U hΦcol_cd hΦcol_bij hΦcol_maps hΦinv_cd hΦ_left hΦ_right hCore_match hD_dp_open
      P hP_cd hP_zero hP_one hP_bij hΩo hΩ_disjK hΩ_core
  obtain ⟨hdp', htr', hnt', hSignEq⟩ :=
    l4Disk_preserve_dp_invariants_of_eqCore orient D D' hCoreEq hD_dp_open hD_tr hD_no_triple
  exact ⟨{
    b := b'
    disc := D'
    dp_open := hdp'
    transverse := htr'
    no_triple := hnt'
    balanced := hSignEq.trans hD_balanced
    collar := hCollar
    D_diffeo := hD_diffeo
    D_germ := hD_germ
    model_open := hModel_open
    model_disk := hModel_disk
  }, hCoreEq, hFraming⟩

/-- Helper: for any complex number `w` with `0 < w.re`, its unit radial direction equals
`Complex.exp ((Real.arctan (w.im / w.re) : ℂ) * Complex.I)`. -/
private lemma radialDirection_eq_exp_arctan {w : ℂ} (hw : 0 < w.re) :
    (OAI.DifferentialTopology.radialDirection w).val =
      Complex.exp ((Real.arctan (w.im / w.re) : ℂ) * Complex.I) := by
  have hw_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; exact lt_irrefl _ hw
  have hrad : (OAI.DifferentialTopology.radialDirection w).val = ‖w‖⁻¹ • w := by
    have hsc := OAI.DifferentialTopology.scale_radialDirection w
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    calc (OAI.DifferentialTopology.radialDirection w).val
        = ‖w‖⁻¹ • (‖w‖ • (OAI.DifferentialTopology.radialDirection w).val) := by rw [inv_smul_smul₀ hn]
      _ = ‖w‖⁻¹ • w := by rw [hsc]
  have hsq : (w.re * Real.sqrt (1 + (w.im / w.re) ^ 2)) ^ 2 = ‖w‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    field_simp [hw.ne']
  have hprod : w.re * Real.sqrt (1 + (w.im / w.re) ^ 2) = ‖w‖ := by
    have hpos1 : 0 ≤ w.re * Real.sqrt (1 + (w.im / w.re) ^ 2) := mul_nonneg hw.le (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg w, hsq]
  have hsqrt_pos : 0 < Real.sqrt (1 + (w.im / w.re) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  rw [hrad, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, Real.cos_arctan]
    rw [← hprod, mul_inv, mul_comm (w.re)⁻¹, mul_assoc, inv_mul_cancel₀ hw.ne', mul_one, one_div]
  · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.add_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, Real.sin_arctan]
    rw [← hprod, mul_inv]
    field_simp [hw.ne', hsqrt_pos.ne']

set_option maxHeartbeats 800000 in
/-- **Full Unbalanced Kink-Balancing + Null-Euler Blending → Exact `SwarmLevel4OutletDisk`
(`l4Disk_kinkBalanced_outletDisk_of_twistedAngleLift`)**:
Given ANY regular, self-transverse, triple-free (NOT YET BALANCED!) `D : SmoothCap4D b` whose core
matches `ψ ∘ g.chart` on `{d < ‖u‖ < R}`, avoiding a closed set `Z_avoid` at some interior point
`‖u_f‖ < d`, and satisfying the exact 4D relative Euler/kink condition `e(νD, Φ_col) + 2 s_D k(D) = 0`
(i.e. the kink-twisted normal block `A(u) ∘ rot((z/|z|)^{2 s_D (-k)})` has a smooth angle lift `θ₀`
independent of any kink basepoint!), inserts `|k|` local kinks via `l4Disk_balance_selfInter_by_kinks`,
factors out the smooth off-center `arctan` remainder isotopy `Re(1 - z₀/z) > 0`, and blends the
collar via Module 1's `l4Disk_collar_blend_of_nullTransition` to produce a **literal
`SwarmLevel4OutletDisk orient K g ψ D_o U_mod`** with exact collar germ, `balanced = 0`, preserved
outer core, and preserved `Z_avoid`-clearance! -/
theorem l4Disk_kinkBalanced_outletDisk_of_twistedAngleLift
    (orient : SmoothOrientation4D M) {K : Set M} (hK : IsClosed K)
    {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    (g : FramedCircle) (ψ : complexTwoSpace → M)
    (D_o : ambientSelfMap) (U_mod : Set complexTwoSpace)
    (hD_diffeo : DiffeoOn D_o (zeroSlice closedUnitDisk))
    (hD_germ : SameBoundaryGerm D_o g.chart)
    (hModel_open : IsOpen U_mod)
    (hModel_disk : D_o '' zeroSlice (Metric.ball (0 : ℂ) 1) ⊆ U_mod)
    (hD_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (hD_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v)
    (hD_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w)
    {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4}
    (hUcol_o : IsOpen U_col) (hVcol_o : IsOpen V_col)
    {d R ε_col : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hR1 : 1 < R) (hεcol : 0 < ε_col)
    (hAnn_sub_U : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col)
    (hΦcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) U_col)
    (hΦcol_bij : ∀ q ∈ U_col, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
        (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm)) q))
    (hΦcol_maps : MapsTo (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv ((ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q)
    (hΦ_right : ∀ y ∈ V_col, (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y)
    (hCore_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      D.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    (θ₀ : Euc2 → ℝ)
    (hA_det : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap)
    (hθ₀_cd : ContDiffOn ℝ ∞ θ₀ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R})
    (hθ₀_cos : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      let N : ℤ := 2 * (frameOrientSign4D orient D.disc.extMap * (-discSelfInterSignSum orient D.disc))
      let A_adj := (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
        (l4Disk_complexMulCLM ((OAIBridge.circlePow N
          (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val))
      Real.cos (θ₀ u) = A_adj (euc2BasisFun 0) 0 /
        Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2))
    (hθ₀_sin : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      let N : ℤ := 2 * (frameOrientSign4D orient D.disc.extMap * (-discSelfInterSignSum orient D.disc))
      let A_adj := (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
        (l4Disk_complexMulCLM ((OAIBridge.circlePow N
          (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val))
      Real.sin (θ₀ u) = A_adj (euc2BasisFun 0) 1 /
        Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2))
    {Ω_open : Set M} (hΩo : IsOpen Ω_open) (hΩ_disjK : Disjoint Ω_open K)
    (hΩ_core : range D.disc.core ⊆ Ω_open)
    {Z_avoid : Set M} (hZ_closed : IsClosed Z_avoid)
    (hFree : ∃ u : Euc2, ‖u‖ < d ∧ discCoreMap4D D.disc u ∉ Z_avoid) :
    ∃ F : SwarmLevel4OutletDisk orient K g ψ D_o U_mod,
      (∀ u ∈ ClosedD2, d ≤ ‖u‖ → discCoreMap4D F.disc.disc u = discCoreMap4D D.disc u) ∧
      range F.disc.disc.core ⊆ range D.disc.core ∪ (Ω_open \ Z_avoid) ∧
      range F.disc.disc.framing ⊆ Ω_open := by
  let Ann : Set Euc2 := {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R}
  let N : ℤ := 2 * (frameOrientSign4D orient D.disc.extMap * (-discSelfInterSignSum orient D.disc))
  -- Step 1: Balance `discSelfInterSignSum` to 0 by inserting local kinks strictly inside `ball 0 d`:
  obtain ⟨u₀, ρ, ε_w, b₁, D₁, hρ_pos, hu₀ρ_lt, hεw_pos, hOut₁, hIn₁, hΩ₁, hdp₁, htr₁, hnt₁, hBal₁, hTw₁⟩ :=
    l4Disk_balance_selfInter_by_kinks orient hK D hD_dp_open hD_tr hD_no_triple
      hΩo hΩ_disjK hΩ_core hZ_closed hd0 hd1 hFree
  let z₀ : ℂ := complexToEuc2CLE_A8.symm u₀
  have hz₀_lt_d : ‖z₀‖ < d := by rw [complexToEuc2CLE_A8_symm_norm]; linarith
  -- Step 2: Core matching of `D₁` on ALL of `Ann` (including `1 ≤ ‖u‖ < R`):
  have hCore₁ : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      D₁.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)) := by
    intro u hd hR
    have htw := hTw₁ (complexToEuc2CLE_A8.symm u) 0
      (by rw [complexToEuc2CLE_A8_symm_norm]; exact hd.le) (by simpa using hεw_pos)
    simp only [mul_zero, complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8.apply_symm_apply, map_zero] at htw
    exact htw.trans (hCore_match u hd hR)
  -- Step 3: Build smooth Gram–Schmidt isotopy `P_adj` for `A_adj(u) = A(u) ∘ R_0(u)`:
  let W_H : Set Euc4 := D.disc.extMap ⁻¹' V_col
  have hWH_o : IsOpen W_H := hVcol_o.preimage D.disc.contMDiff_extMap.continuous
  have hH_cd : ContDiffOn ℝ ∞ (Φ_inv ∘ D.disc.extMap) W_H :=
    contMDiffOn_iff_contDiffOn.mp
      (hΦinv_cd.comp D.disc.contMDiff_extMap.contMDiffOn (fun _ h => h))
  have hAnn_WH : ∀ u ∈ Ann, euc2ProdToEuc4 (u, 0) ∈ W_H := fun u hu => by
    change D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col
    rw [hCore_match u hu.1 hu.2]
    exact hΦcol_maps (hAnn_sub_U ⟨by simpa using hu.1, by simpa using hu.2, by simpa using hεcol⟩)
  have hA_cd := l4Disk_contDiffOn_normalBlock_fderiv hWH_o hH_cd hAnn_WH
  let R₀ : Euc2 → (Euc2 →L[ℝ] Euc2) := fun u =>
    l4Disk_complexMulCLM ((OAIBridge.circlePow N
      (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val)
  let A_adj : Euc2 → (Euc2 →L[ℝ] Euc2) := fun u =>
    (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp (R₀ u)
  have hR₀_cd : ContDiffOn ℝ ∞ (fun p : Euc2 × Euc2 => R₀ p.1 p.2) (Ann ×ˢ Set.univ) := by
    have hc_cd : ContDiffOn ℝ ∞ (fun p : Euc2 × Euc2 =>
        (OAIBridge.circlePow N (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm p.1))).val)
        (Ann ×ˢ Set.univ) := by
      intro p hp
      have hne : complexToEuc2CLE_A8.symm p.1 ≠ 0 := by
        rw [← norm_pos_iff, complexToEuc2CLE_A8_symm_norm]; linarith [hp.1.1]
      exact (ContDiffAt.comp (g := fun w : ℂ =>
          (OAIBridge.circlePow N (OAI.DifferentialTopology.radialDirection w)).val)
        (f := fun q : Euc2 × Euc2 => complexToEuc2CLE_A8.symm q.1) p
        (contDiffAt_circlePow_radialDirection N hne)
        (complexToEuc2CLE_A8.symm.contDiff.comp contDiff_fst).contDiffAt).contDiffWithinAt
    exact complexToEuc2CLE_A8.contDiff.comp_contDiffOn
      (hc_cd.mul (complexToEuc2CLE_A8.symm.contDiff.comp contDiff_snd).contDiffOn)
  have hAadj_cd : ContDiffOn ℝ ∞ (fun p : Euc2 × Euc2 => A_adj p.1 p.2) (Ann ×ˢ Set.univ) :=
    hA_cd.comp (contDiffOn_fst.prodMk hR₀_cd) (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hdet_rot : ∀ c : unitCircle, LinearMap.det (l4Disk_complexMulCLM c.val).toLinearMap = 1 := by
    intro c
    rw [det_euc2_clm_A8]
    have hnorm : c.val.re ^ 2 + c.val.im ^ 2 = 1 := by
      have h1 := mem_sphere_zero_iff_norm.mp c.2
      have h2 := Complex.normSq_eq_norm_sq c.val
      rw [h1, one_pow, Complex.normSq_apply] at h2; linarith
    simp only [l4Disk_complexMulCLM_apply, euc2BasisFun, EuclideanSpace.basisFun_apply, complexToEuc2CLE_A8]
    change (c.val * ⟨1, 0⟩).re * (c.val * ⟨0, 1⟩).im - (c.val * ⟨0, 1⟩).re * (c.val * ⟨1, 0⟩).im = 1
    simp only [Complex.mul_re, Complex.mul_im]
    linarith
  have hAadj_det : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → 0 < LinearMap.det (A_adj u).toLinearMap := by
    intro u hd hR
    dsimp only [A_adj]
    change 0 < LinearMap.det ((normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap)
      (euc2ProdToEuc4 (u, 0)))).toLinearMap.comp (R₀ u).toLinearMap)
    rw [LinearMap.det_comp, hdet_rot, mul_one]
    exact hA_det u hd hR
  obtain ⟨P_adj, hPadj_cd, hPadj_zero, hPadj_one, hPadj_bij⟩ :=
    l4Disk_smooth_isotopy_of_angleLift A_adj θ₀ hAadj_cd hAadj_det hθ₀_cd hθ₀_cos hθ₀_sin
  -- Step 4: Smooth off-center factor `q_rat(z) = 1 - z₀ / z` has `Re > 0` on `Ann`, yielding
  -- explicit smooth exponential isotopy `P_rem(t, u)` from `id` to `R_rem(u)⁻¹`!
  let q_rat : Euc2 → ℂ := fun u => 1 - z₀ / complexToEuc2CLE_A8.symm u
  have hq_re_pos (u : Euc2) (hu : u ∈ Ann) : 0 < (q_rat u).re := by
    have hz_pos : 0 < ‖complexToEuc2CLE_A8.symm u‖ := by
      rw [complexToEuc2CLE_A8_symm_norm]; linarith [hu.1]
    have hdiv_lt : ‖z₀ / complexToEuc2CLE_A8.symm u‖ < 1 := by
      rw [norm_div, div_lt_one hz_pos]
      exact hz₀_lt_d.trans (by rw [complexToEuc2CLE_A8_symm_norm]; exact hu.1)
    have hre_le : (z₀ / complexToEuc2CLE_A8.symm u).re ≤ ‖z₀ / complexToEuc2CLE_A8.symm u‖ :=
      Complex.re_le_norm _
    simp only [q_rat, Complex.sub_re, Complex.one_re]; linarith
  let φ : Euc2 → ℝ := fun u => Real.arctan ((q_rat u).im / (q_rat u).re)
  have hφ_cd : ContDiffOn ℝ ∞ φ Ann := by
    have hq_cd : ContDiffOn ℝ ∞ q_rat Ann := by
      have hinv : ContDiffOn ℝ ∞ (fun u : Euc2 => (complexToEuc2CLE_A8.symm u)⁻¹) Ann :=
        complexToEuc2CLE_A8.symm.contDiff.contDiffOn.inv
          (fun u hu => by rw [← norm_pos_iff, complexToEuc2CLE_A8_symm_norm]; linarith [hu.1])
      exact (contDiffOn_const.sub (contDiffOn_const.mul hinv)).congr
        (fun u _ => by dsimp only [q_rat]; rw [div_eq_mul_inv])
    have hre_cd : ContDiffOn ℝ ∞ (fun u => (q_rat u).re) Ann := Complex.reCLM.contDiff.comp_contDiffOn hq_cd
    have him_cd : ContDiffOn ℝ ∞ (fun u => (q_rat u).im) Ann := Complex.imCLM.contDiff.comp_contDiffOn hq_cd
    exact Real.contDiff_arctan.comp_contDiffOn (him_cd.div hre_cd (fun u hu => (hq_re_pos u hu).ne'))
  let P_rem : ℝ × Euc2 → (Euc2 →L[ℝ] Euc2) := fun p =>
    l4Disk_complexMulCLM (Complex.exp (((-(Real.smoothTransition p.1 * ((N : ℝ) * φ p.2)) : ℝ) : ℂ) * Complex.I))
  let P : ℝ × Euc2 → (Euc2 →L[ℝ] Euc2) := fun p => (P_rem p).comp (P_adj p)
  -- Verify normal block of `Φ_inv ∘ D₁.disc.extMap` at `(u, 0)` equals `A_adj u ∘ R_rem u`:
  have hNB₁_eq : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D₁.disc.extMap) (euc2ProdToEuc4 (u, 0))) =
        (A_adj u).comp (l4Disk_complexMulCLM (Complex.exp ((((N : ℝ) * φ u : ℝ) : ℂ) * Complex.I))) := by
    intro u hd hR
    have hu : u ∈ Ann := ⟨hd, hR⟩
    let z : ℂ := complexToEuc2CLE_A8.symm u
    have hz_ne : z ≠ 0 := by rw [← norm_pos_iff, complexToEuc2CLE_A8_symm_norm]; linarith
    have hq_ne : q_rat u ≠ 0 := fun h => by
      have hp := hq_re_pos u hu; rw [h, Complex.zero_re] at hp; exact lt_irrefl _ hp
    have hzz₀_eq : z - z₀ = z * q_rat u := by
      change z - z₀ = z * (1 - z₀ / z); field_simp [hz_ne]
    have hrad_mul : (OAI.DifferentialTopology.radialDirection (z - z₀)).val =
        (OAI.DifferentialTopology.radialDirection z).val *
          (OAI.DifferentialTopology.radialDirection (q_rat u)).val := by
      have hrad_of (w : ℂ) (hw : w ≠ 0) : (OAI.DifferentialTopology.radialDirection w).val = ‖w‖⁻¹ • w := by
        have hsc := OAI.DifferentialTopology.scale_radialDirection w
        calc (OAI.DifferentialTopology.radialDirection w).val
            = ‖w‖⁻¹ • (‖w‖ • (OAI.DifferentialTopology.radialDirection w).val) := by
              rw [inv_smul_smul₀ (norm_ne_zero_iff.mpr hw)]
          _ = ‖w‖⁻¹ • w := by rw [hsc]
      rw [hrad_of (z - z₀) (by rw [hzz₀_eq]; exact mul_ne_zero hz_ne hq_ne),
        hrad_of z hz_ne, hrad_of (q_rat u) hq_ne, hzz₀_eq, norm_mul, mul_inv]
      simp only [Complex.real_smul, Complex.ofReal_mul]; ring
    have hcp_mul : (OAIBridge.circlePow N (OAI.DifferentialTopology.radialDirection (z - z₀))).val =
        (OAIBridge.circlePow N (OAI.DifferentialTopology.radialDirection z)).val *
          Complex.exp ((((N : ℝ) * φ u : ℝ) : ℂ) * Complex.I) := by
      rw [OAIBridge.circlePow_val, OAIBridge.circlePow_val, hrad_mul, mul_zpow,
        radialDirection_eq_exp_arctan (hq_re_pos u hu), ← Complex.exp_int_mul]
      congr 1
      apply congrArg Complex.exp
      push_cast
      change (N : ℂ) * ((φ u : ℂ) * Complex.I) = (N : ℂ) * (φ u : ℂ) * Complex.I
      ring
    let c_tot : ℂ := (OAIBridge.circlePow N (OAI.DifferentialTopology.radialDirection (z - z₀))).val
    have h_ev : (fun w : Euc2 => (Φ_inv ∘ D₁.disc.extMap) (euc2ProdToEuc4 (u, w))) =ᶠ[𝓝 (0 : Euc2)]
        (fun w : Euc2 => (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, l4Disk_complexMulCLM c_tot w))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hεw_pos)] with w hw
      have htw := hTw₁ z (complexToEuc2CLE_A8.symm w)
        (by rw [complexToEuc2CLE_A8_symm_norm]; exact hd.le)
        (by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_ball_zero_iff.mp hw)
      exact congrArg Φ_inv
        (by simpa [complexTwoToEuc4CLE_A8_apply, z, z₀, N, l4Disk_complexMulCLM_apply, c_tot] using htw)
    have hslice_eq (G : Euc4 → Euc4) (hG : DifferentiableAt ℝ G (euc2ProdToEuc4 (u, 0))) :
        normalBlock4D_A8 (fderiv ℝ G (euc2ProdToEuc4 (u, 0))) =
          (ContinuousLinearMap.snd ℝ Euc2 Euc2).comp
            (euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap.comp
              (fderiv ℝ (fun w : Euc2 => G (euc2ProdToEuc4 (u, w))) 0)) := by
      have hmap : HasFDerivAt (fun w : Euc2 => euc2ProdToEuc4 (u, w))
          (euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2)) 0 := by
        have h1 : HasFDerivAt (fun w : Euc2 => (u, w)) (ContinuousLinearMap.inr ℝ Euc2 Euc2) 0 :=
          ((hasFDerivAt_const u (0 : Euc2)).prodMk (hasFDerivAt_id (0 : Euc2))).congr_fderiv
            (ContinuousLinearMap.ext fun _ => rfl)
        exact euc2ProdToEuc4CLE_A8.hasFDerivAt.comp (0 : Euc2) h1
      have hcomp := hG.hasFDerivAt.comp (0 : Euc2) hmap
      apply ContinuousLinearMap.ext; intro w
      change (euc4ToEuc2Prod (fderiv ℝ G (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (0, w)))).2 =
        (euc4ToEuc2Prod (fderiv ℝ (G ∘ fun w => euc2ProdToEuc4 (u, w)) 0 w)).2
      rw [hcomp.fderiv]; rfl
    have hD₁_WH : euc2ProdToEuc4 (u, 0) ∈ D₁.disc.extMap ⁻¹' V_col := by
      change D₁.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col
      rw [hCore₁ u hd hR]
      exact hΦcol_maps (hAnn_sub_U ⟨by simpa using hd, by simpa using hR, by simpa using hεcol⟩)
    have hH₁_diff : DifferentiableAt ℝ (Φ_inv ∘ D₁.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
      ((contMDiffOn_iff_contDiffOn.mp (hΦinv_cd.comp D₁.disc.contMDiff_extMap.contMDiffOn (fun _ h => h))).contDiffAt
        ((hVcol_o.preimage D₁.disc.contMDiff_extMap.continuous).mem_nhds hD₁_WH)).differentiableAt (by simp)
    have hH_diff : DifferentiableAt ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
      (hH_cd.contDiffAt (hWH_o.mem_nhds (hAnn_WH u hu))).differentiableAt (by simp)
    have hslice_D_diff : DifferentiableAt ℝ (fun w : Euc2 => (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, w))) 0 :=
      DifferentiableAt.comp (g := Φ_inv ∘ D.disc.extMap) (f := fun w : Euc2 => euc2ProdToEuc4 (u, w))
        (0 : Euc2) hH_diff
        ((contDiff_euc2ProdToEuc4.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.differentiableAt (by simp))
    have hfd_slice : fderiv ℝ (fun w : Euc2 => (Φ_inv ∘ D₁.disc.extMap) (euc2ProdToEuc4 (u, w))) 0 =
        (fderiv ℝ (fun w : Euc2 => (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, w))) 0).comp
          (l4Disk_complexMulCLM c_tot) := by
      rw [h_ev.fderiv_eq]
      have h0 : l4Disk_complexMulCLM c_tot 0 = 0 := map_zero _
      have hcomp := (h0 ▸ hslice_D_diff).hasFDerivAt.comp (0 : Euc2) (l4Disk_complexMulCLM c_tot).hasFDerivAt
      change fderiv ℝ ((fun w => (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, w))) ∘ l4Disk_complexMulCLM c_tot) 0 = _
      rw [hcomp.fderiv, h0]
    rw [hslice_eq _ hH₁_diff, hfd_slice, ← ContinuousLinearMap.comp_assoc euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap,
      ← ContinuousLinearMap.comp_assoc (ContinuousLinearMap.snd ℝ Euc2 Euc2), ← hslice_eq _ hH_diff]
    dsimp only [A_adj, R₀]
    rw [ContinuousLinearMap.comp_assoc, l4Disk_complexMulCLM_comp, ← hcp_mul]
  -- Verify `P` satisfies all 4 hypotheses of `l4Disk_collar_blend_of_nullTransition`:
  have hP_cd : ContDiffOn ℝ ∞ (fun p : (ℝ × Euc2) × Euc2 => P p.1 p.2)
      ((Set.univ ×ˢ Ann) ×ˢ Set.univ) := by
    let S := (Set.univ : Set ℝ) ×ˢ Ann
    have hexp_cd : ContDiffOn ℝ ∞ (fun p : (ℝ × Euc2) × Euc2 =>
        Complex.exp (((-(Real.smoothTransition p.1.1 * ((N : ℝ) * φ p.1.2)) : ℝ) : ℂ) * Complex.I))
        (S ×ˢ Set.univ) := by
      have hre_cd : ContDiffOn ℝ ∞ (fun p : (ℝ × Euc2) × Euc2 =>
          -(Real.smoothTransition p.1.1 * ((N : ℝ) * φ p.1.2))) (S ×ˢ Set.univ) :=
        ((Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffOn.mul
          (contDiffOn_const.mul (hφ_cd.comp (contDiff_snd.comp contDiff_fst).contDiffOn
            (by exact fun _ hp => hp.1.2)))).neg
      exact Complex.contDiff_exp.comp_contDiffOn
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn hre_cd).mul contDiffOn_const)
    exact complexToEuc2CLE_A8.contDiff.comp_contDiffOn
      (hexp_cd.mul (complexToEuc2CLE_A8.symm.contDiff.comp_contDiffOn hPadj_cd))
  have hP_zero : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → ∀ t ≤ 0, P (t, u) = ContinuousLinearMap.id ℝ Euc2 := by
    intro u hd hR t ht
    have hs0 : Real.smoothTransition t = 0 := Real.smoothTransition.zero_of_nonpos ht
    dsimp only [P, P_rem]
    rw [hs0, hPadj_zero u hd hR t ht]
    simp [l4Disk_complexMulCLM_one]
  have hP_one : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → ∀ t ≥ 1,
      (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D₁.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp (P (t, u)) =
        ContinuousLinearMap.id ℝ Euc2 := by
    intro u hd hR t ht
    have hs1 : Real.smoothTransition t = 1 := Real.smoothTransition.one_of_one_le ht
    rw [hNB₁_eq u hd hR]
    dsimp only [P, P_rem]
    rw [hs1, one_mul, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (l4Disk_complexMulCLM _),
      l4Disk_complexMulCLM_comp, ← Complex.exp_add]
    have h0 : ((((N : ℝ) * φ u : ℝ) : ℂ) * Complex.I + (((-((N : ℝ) * φ u) : ℝ) : ℂ) * Complex.I)) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, l4Disk_complexMulCLM_one, ContinuousLinearMap.id_comp, hPadj_one u hd hR t ht]
  have hP_bij : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → ∀ t : ℝ, Function.Bijective (P (t, u)) := fun u hd hR t =>
    (l4Disk_complexMulCLM_bijective (Complex.exp_ne_zero _)).comp (hPadj_bij u hd hR t)
  -- Step 5: Collar-blend `D₁` via Module 1's `l4Disk_collar_blend_of_nullTransition`:
  obtain ⟨b', D', hCollar, hCoreEq, hFraming⟩ :=
    l4Disk_collar_blend_of_nullTransition D₁ g ψ hUcol_o hVcol_o hd0 hd1 hR1 hεcol
      hAnn_sub_U hΦcol_cd hΦcol_bij hΦcol_maps hΦinv_cd hΦ_left hΦ_right hCore₁ hdp₁
      P hP_cd hP_zero hP_one hP_bij hΩo hΩ_disjK (D₁.disc.range_core_subset.trans hΩ₁)
  obtain ⟨hdp', htr', hnt', hSignEq⟩ :=
    l4Disk_preserve_dp_invariants_of_eqCore orient D₁ D' hCoreEq hdp₁ htr₁ hnt₁
  refine ⟨{
    b := b'
    disc := D'
    dp_open := hdp'
    transverse := htr'
    no_triple := hnt'
    balanced := hSignEq.trans hBal₁
    collar := hCollar
    D_diffeo := hD_diffeo
    D_germ := hD_germ
    model_open := hModel_open
    model_disk := hModel_disk
  }, ?_, ?_, hFraming⟩
  · intro u hu hd
    rw [hCoreEq u hu]
    apply hOut₁ u hu
    have htri : ‖u‖ - ‖u₀‖ ≤ ‖u - u₀‖ := norm_sub_norm_le u u₀
    linarith
  · rintro _ ⟨u, rfl⟩
    rw [← discCoreMap4D_eq_core D'.disc u, hCoreEq u.1 u.2]
    by_cases hlt : ‖u.1 - u₀‖ < ρ
    · exact Or.inr (hIn₁ u.1 u.2 hlt)
    · rw [hOut₁ u.1 u.2 (le_of_not_gt hlt), discCoreMap4D_eq_core D.disc u]
      exact Or.inl (mem_range_self u)

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Stage-3 Parent Normal-Gauge Cancellation (Spin-Free, Arbitrary Integer Twists)**:
Packages `swarm_level4_secondGauge_cancels_all_frames` together with `swarmNormalGauge` so that on
ANY resolved Stage-3 handle-site surface `C : HandleSites` with arbitrary oriented invertible
normal-plane transitions `A` on its `.second` outlets, there exists a single global smooth normal-bundle
gauge `Φ_g : C.ambientSurface × ℂ ≃ₜ C.ambientSurface × ℂ` fixing the zero section, preserving
every thickened carrier `S ×ˢ closedBall 0 r`, equal to `id` near the base sphere AND near every
`.first` generating circle, while contracting EVERY `.second` normal transition loop simultaneously
in `GL⁺(2, ℝ)` — requiring ZERO spin hypothesis on `M`. -/
theorem l4Disk_parentGauge_twist_stage3_chart
    (C : HandleSites) (A : ScaledDisk → unitCircle → ℂ →L[ℝ] ℂ)
    (hA : ∀ p ∈ C.sites, Continuous (A p))
    (hi : ∀ p ∈ C.sites, ∀ x, (A p x).IsInvertible)
    (hpos : ∀ p ∈ C.sites, ∀ x, detSign (A p x) = 1) :
    ∃ (h : C.ambientSurface → unitCircle) (hh : Continuous h),
      (∀ v, SmoothAt h v) ∧
      (∀ p ∈ C.sites, HomotopicOn (fun x => A p x ∘L planeRotation
        (h (C.generatingCircle p .second x))) (fun _ => 1) univ (isomorphismLocus ℂ ℂ)) ∧
      (∀ x : C.ambientSurface, swarmNormalGauge h hh (x, 0) = (x, 0)) ∧
      (∀ (j : C.ambientSurface × ℂ → M) (S : Set C.ambientSurface) (r : ℝ),
        (j ∘ swarmNormalGauge h hh) '' (S ×ˢ Metric.closedBall (0 : ℂ) r) =
          j '' (S ×ˢ Metric.closedBall (0 : ℂ) r)) ∧
      (∀ (j : C.ambientSurface × ℂ → M) (v : _) (_ : v ∈ C.sphereChartSource) (w : ℂ),
        j ∘ swarmNormalGauge h hh =ᶠ[𝓝 (C.sphereInclusion v, w)] j) ∧
      (∀ (j : C.ambientSurface × ℂ → M) (p : ScaledDisk) (_ : p ∈ C.sites) (x : unitCircle) (w : ℂ),
        j ∘ swarmNormalGauge h hh =ᶠ[𝓝 (C.generatingCircle p .first x, w)] j) := by
  obtain ⟨h, hsm, hcancel, hbase, hfirst⟩ := swarm_level4_secondGauge_cancels_all_frames C A hA hi hpos
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun v => (hsm v).continuousAt
  refine ⟨h, hh, hsm, hcancel, swarmNormalGauge_zero h hh, swarmNormalGauge_carrier h hh,
    fun j v hv w => swarmNormalGauge_agreesNear h hh j (C.sphereInclusion v) w (hbase v hv),
    fun j p hp x w => swarmNormalGauge_agreesNear h hh j (C.generatingCircle p .first x) w (hfirst p hp x)⟩

end RelativeEulerAndOutletDisk

/-! ## Section 4 — Automatic Orientation Preservation, Body Push-Down & Dual Surgery -/

section PushDownAndSeparation

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Pointwise orientation sign (`∈ {1, -1}`) of a global `SmoothDiffeo4D M` at `x : M`. -/
def diffeoOrientSign4D (orient : SmoothOrientation4D M) (Φ : SmoothDiffeo4D M) (x : M) : ℤ :=
  let e₁ := chartAt Euc4 x
  let e₂ := chartAt Euc4 (Φ x)
  orient.chartSign e₂ (Φ x) *
    (if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x)).toLinearMap then (1 : ℤ) else -1) *
    orient.chartSign e₁ x

/-- Pointwise orientation-preserving predicate at a single point `x : M`. -/
def IsOrientationPreservingAt4D (orient : SmoothOrientation4D M) (Φ : SmoothDiffeo4D M) (x : M) : Prop :=
  let e₁ := chartAt Euc4 x
  let e₂ := chartAt Euc4 (Φ x)
  orient.chartSign e₂ (Φ x) *
    (if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x)).toLinearMap then (1 : ℤ) else -1) =
  orient.chartSign e₁ x

lemma diffeoOrientSign4D_eq_one_iff (orient : SmoothOrientation4D M) (Φ : SmoothDiffeo4D M) (x : M) :
    diffeoOrientSign4D orient Φ x = 1 ↔ IsOrientationPreservingAt4D orient Φ x := by
  have hpm := orient.chartSign_eq_pm_one (chartAt Euc4 x) (IsManifold.chart_mem_maximalAtlas x) x
    (mem_chart_source Euc4 x)
  unfold diffeoOrientSign4D IsOrientationPreservingAt4D
  dsimp only
  rcases hpm with h | h <;> rw [h] <;> omega

lemma diffeoOrientSign4D_eq_one_of_eqOn_open (orient : SmoothOrientation4D M) (Φ : SmoothDiffeo4D M)
    {O : Set M} (hO : IsOpen O) (hΦ_id : ∀ y ∈ O, Φ y = y) {x : M} (hx : x ∈ O) :
    diffeoOrientSign4D orient Φ x = 1 := by
  rw [diffeoOrientSign4D_eq_one_iff]
  unfold IsOrientationPreservingAt4D
  have hΦx : Φ x = x := hΦ_id x hx
  let e := chartAt Euc4 x
  have hev : (e ∘ Φ ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    let U := e.target ∩ e.symm ⁻¹' (O ∩ e.source)
    have hU_o : IsOpen U :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target (hO.inter e.open_source)
    have hU_m : e x ∈ U := ⟨e.map_source (mem_chart_source Euc4 x), by
      change e.symm (e x) ∈ O ∧ e.symm (e x) ∈ e.source
      rw [e.left_inv (mem_chart_source Euc4 x)]; exact ⟨hx, mem_chart_source Euc4 x⟩⟩
    filter_upwards [hU_o.mem_nhds hU_m] with y hy
    change e (Φ (e.symm y)) = y
    rw [hΦ_id _ hy.2.1, e.right_inv hy.1]
  have hdet : LinearMap.det (fderiv ℝ (e ∘ Φ ∘ e.symm) (e x)).toLinearMap = 1 := by
    rw [hev.fderiv_eq, fderiv_id]; exact LinearMap.det_id
  change orient.chartSign (chartAt Euc4 (Φ x)) (Φ x) *
      (if 0 < LinearMap.det (fderiv ℝ (chartAt Euc4 (Φ x) ∘ Φ ∘ e.symm) (e x)).toLinearMap then (1 : ℤ) else -1) =
    orient.chartSign e x
  rw [hΦx]
  change orient.chartSign e x * (if 0 < LinearMap.det (fderiv ℝ (e ∘ Φ ∘ e.symm) (e x)).toLinearMap then (1 : ℤ) else -1) =
    orient.chartSign e x
  rw [hdet]; simp

/-- `diffeoOrientSign4D orient Φ : M → ℤ` is locally constant on `M`. -/
theorem l4Disk_diffeoOrientSign_locallyConstant
    (orient : SmoothOrientation4D M) (Φ : SmoothDiffeo4D M) :
    IsLocallyConstant (diffeoOrientSign4D orient Φ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x₀
  let e₁ := chartAt Euc4 x₀
  let e₂ := chartAt Euc4 (Φ x₀)
  have he₁ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) x₀
  have he₂ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Φ x₀)
  have hx₁ : x₀ ∈ e₁.source := mem_chart_source Euc4 x₀
  have hx₂ : Φ x₀ ∈ e₂.source := mem_chart_source Euc4 (Φ x₀)
  let W := e₁.source ∩ Φ ⁻¹' e₂.source
  have hW_o : IsOpen W := e₁.open_source.inter (e₂.open_source.preimage Φ.contMDiff_fwd.continuous)
  have hx₀_W : x₀ ∈ W := ⟨hx₁, hx₂⟩
  have hΨ_cd : ContDiffOn ℝ ∞ (e₂ ∘ Φ ∘ e₁.symm) (e₁ '' W) := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ x) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := x₀)).contMDiffAt
        (e₁.open_target.mem_nhds (e₁.map_source hx.1))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (e₁.symm (e₁ x)) :=
      Φ.contMDiff_fwd.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (Φ (e₁.symm (e₁ x))) := by
      rw [e₁.left_inv hx.1]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ x₀)).contMDiffAt (e₂.open_source.mem_nhds hx.2)
    exact (contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ x) (h2.comp (e₁ x) h1))).contDiffWithinAt
  have hΨ_inv_at (x : M) (hx : x ∈ W) : ContDiffAt ℝ ∞ (e₁ ∘ Φ.symm ∘ e₂.symm) (e₂ (Φ x)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂.symm (e₂ (Φ x)) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := Φ x₀)).contMDiffAt
        (e₂.open_target.mem_nhds (e₂.map_source hx.2))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ.symm (e₂.symm (e₂ (Φ x))) :=
      Φ.contMDiff_bwd.contMDiffAt
    have hΦ_l : ∀ z : M, Φ.symm (Φ z) = z := Φ.toHomeomorph.symm_apply_apply
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ (Φ.symm (e₂.symm (e₂ (Φ x)))) := by
      rw [e₂.left_inv hx.2, hΦ_l x]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := x₀)).contMDiffAt (e₁.open_source.mem_nhds hx.1)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₂ (Φ x)) (h2.comp (e₂ (Φ x)) h1))
  have hdet_ne (x : M) (hx : x ∈ W) :
      LinearMap.det (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x)).toLinearMap ≠ 0 := by
    have hΦ_l : ∀ z : M, Φ.symm (Φ z) = z := Φ.toHomeomorph.symm_apply_apply
    have hΨ_at : ContDiffAt ℝ ∞ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x) :=
      hΨ_cd.contDiffAt ((e₁.isOpen_image_of_subset_source hW_o inter_subset_left).mem_nhds (mem_image_of_mem _ hx))
    have hev : ((e₁ ∘ Φ.symm ∘ e₂.symm) ∘ (e₂ ∘ Φ ∘ e₁.symm)) =ᶠ[𝓝 (e₁ x)] id := by
      let O := e₁.target ∩ e₁.symm ⁻¹' W
      have hO : IsOpen O := e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target hW_o
      have hm : e₁ x ∈ O := ⟨e₁.map_source hx.1, by rw [mem_preimage, e₁.left_inv hx.1]; exact hx⟩
      filter_upwards [hO.mem_nhds hm] with y hy
      change e₁ (Φ.symm (e₂.symm (e₂ (Φ (e₁.symm y))))) = y
      rw [e₂.left_inv hy.2.2, hΦ_l, e₁.right_inv hy.1]
    have hcomp := ((show e₂ (Φ (e₁.symm (e₁ x))) = e₂ (Φ x) by rw [e₁.left_inv hx.1]) ▸
      ((hΨ_inv_at x hx).differentiableAt (by simp)).hasFDerivAt).comp (e₁ x)
      (hΨ_at.differentiableAt (by simp)).hasFDerivAt
    have hid : (fderiv ℝ (e₁ ∘ Φ.symm ∘ e₂.symm) (e₂ (Φ x))).comp
        (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x)) = ContinuousLinearMap.id ℝ Euc4 := by
      have h1 := hcomp.fderiv
      rw [hev.fderiv_eq, fderiv_id] at h1
      simpa [e₁.left_inv hx.1] using h1.symm
    have hdet := congrArg (fun T : Euc4 →L[ℝ] Euc4 => LinearMap.det T.toLinearMap) hid
    change LinearMap.det ((fderiv ℝ (e₁ ∘ Φ.symm ∘ e₂.symm) (e₂ (Φ x))).toLinearMap.comp
        (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x)).toLinearMap) =
      LinearMap.det (LinearMap.id : Euc4 →ₗ[ℝ] Euc4) at hdet
    rw [LinearMap.det_id, LinearMap.det_comp] at hdet
    exact right_ne_zero_of_mul_eq_one hdet
  -- Show `diffeoOrientSign4D orient Φ x = f_loc x` on `W` using `orient.chartSign_compat`:
  let f_loc : M → ℤ := fun x =>
    orient.chartSign e₂ (Φ x) *
      (if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x)).toLinearMap then (1 : ℤ) else -1) *
      orient.chartSign e₁ x
  have hEq_W : ∀ x ∈ W, diffeoOrientSign4D orient Φ x = f_loc x := by
    intro x hx
    let e₁' := chartAt Euc4 x
    let e₂' := chartAt Euc4 (Φ x)
    have he₁' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) x
    have he₂' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Φ x)
    have hx₁' : x ∈ e₁'.source := mem_chart_source Euc4 x
    have hx₂' : Φ x ∈ e₂'.source := mem_chart_source Euc4 (Φ x)
    have htr1_cd : ContDiffAt ℝ ∞ (e₁ ∘ e₁'.symm) (e₁' x) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁'.symm (e₁' x) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := x)).contMDiffAt
          (e₁'.open_target.mem_nhds (e₁'.map_source hx₁'))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ (e₁'.symm (e₁' x)) := by
        rw [e₁'.left_inv hx₁']
        exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := x₀)).contMDiffAt (e₁.open_source.mem_nhds hx.1)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp (e₁' x) h1)
    have htr2_cd : ContDiffAt ℝ ∞ (e₂' ∘ e₂.symm) (e₂ (Φ x)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂.symm (e₂ (Φ x)) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := Φ x₀)).contMDiffAt
          (e₂.open_target.mem_nhds (e₂.map_source hx.2))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂' (e₂.symm (e₂ (Φ x))) := by
        rw [e₂.left_inv hx.2]
        exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ x)).contMDiffAt (e₂'.open_source.mem_nhds hx₂')
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp (e₂ (Φ x)) h1)
    have hΨ_at : ContDiffAt ℝ ∞ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x) :=
      hΨ_cd.contDiffAt ((e₁.isOpen_image_of_subset_source hW_o inter_subset_left).mem_nhds (mem_image_of_mem _ hx))
    have hev_comp : (e₂' ∘ Φ ∘ e₁'.symm) =ᶠ[𝓝 (e₁' x)] ((e₂' ∘ e₂.symm) ∘ (e₂ ∘ Φ ∘ e₁.symm) ∘ (e₁ ∘ e₁'.symm)) := by
      let O := e₁'.target ∩ e₁'.symm ⁻¹' W
      have hO : IsOpen O := e₁'.continuousOn_symm.isOpen_inter_preimage e₁'.open_target hW_o
      have hm : e₁' x ∈ O := ⟨e₁'.map_source hx₁', by rw [mem_preimage, e₁'.left_inv hx₁']; exact hx⟩
      filter_upwards [hO.mem_nhds hm] with y hy
      change e₂' (Φ (e₁'.symm y)) = e₂' (e₂.symm (e₂ (Φ (e₁.symm (e₁ (e₁'.symm y))))))
      rw [e₁.left_inv hy.2.1, e₂.left_inv hy.2.2]
    have hfd_comp : fderiv ℝ (e₂' ∘ Φ ∘ e₁'.symm) (e₁' x) =
        (fderiv ℝ (e₂' ∘ e₂.symm) (e₂ (Φ x))).comp
          ((fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x)).comp (fderiv ℝ (e₁ ∘ e₁'.symm) (e₁' x))) := by
      rw [hev_comp.fderiv_eq]
      have h1 : (e₁ ∘ e₁'.symm) (e₁' x) = e₁ x := by change e₁ (e₁'.symm (e₁' x)) = _; rw [e₁'.left_inv hx₁']
      have h2 : (e₂ ∘ Φ ∘ e₁.symm) (e₁ x) = e₂ (Φ x) := by
        change e₂ (Φ (e₁.symm (e₁ x))) = _; rw [e₁.left_inv hx.1]
      have hc1 := ((h1 ▸ hΨ_at.differentiableAt (by simp)).hasFDerivAt).comp (e₁' x)
        (htr1_cd.differentiableAt (by simp)).hasFDerivAt
      have hc2 := (((show (e₂ ∘ Φ ∘ e₁.symm) ((e₁ ∘ e₁'.symm) (e₁' x)) = e₂ (Φ x) by rw [h1, h2]) ▸
        (htr2_cd.differentiableAt (by simp)).hasFDerivAt).comp (e₁' x) hc1)
      simpa [h1, h2, e₁'.left_inv hx₁', e₁.left_inv hx.1] using hc2.fderiv
    have hdet_mul : LinearMap.det (fderiv ℝ (e₂' ∘ Φ ∘ e₁'.symm) (e₁' x)).toLinearMap =
        LinearMap.det (fderiv ℝ (e₂' ∘ e₂.symm) (e₂ (Φ x))).toLinearMap *
          (LinearMap.det (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x)).toLinearMap *
           LinearMap.det (fderiv ℝ (e₁ ∘ e₁'.symm) (e₁' x)).toLinearMap) := by
      rw [hfd_comp]
      change LinearMap.det ((fderiv ℝ (e₂' ∘ e₂.symm) (e₂ (Φ x))).toLinearMap.comp
        ((fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x)).toLinearMap.comp (fderiv ℝ (e₁ ∘ e₁'.symm) (e₁' x)).toLinearMap)) = _
      rw [LinearMap.det_comp, LinearMap.det_comp]
    have hdet1_ne : LinearMap.det (fderiv ℝ (e₁ ∘ e₁'.symm) (e₁' x)).toLinearMap ≠ 0 := by
      have hbij := (bijective_iff_det_ne_zero_A8 _).mpr (hdet_ne x hx)
      -- Use chart-transition invertibility directly via `det_fderiv_chart_ne_zero_of_bij` on `e₁'.symm`!
      have hsym_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (e₁'.symm (e₁' x)) ∘ e₁'.symm) (e₁' x)) := by
        rw [e₁'.left_inv hx₁']
        have hev : (e₁' ∘ e₁'.symm) =ᶠ[𝓝 (e₁' x)] id :=
          Filter.eventually_of_mem (e₁'.open_target.mem_nhds (e₁'.map_source hx₁')) fun y hy => e₁'.right_inv hy
        change Function.Bijective (fderiv ℝ (e₁' ∘ e₁'.symm) (e₁' x))
        rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id
      exact det_fderiv_chart_ne_zero_of_bij
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := x)).contMDiffAt
          (e₁'.open_target.mem_nhds (e₁'.map_source hx₁')))
        hsym_bij (by rw [e₁'.left_inv hx₁']; exact hx.1)
    have hdet2_ne : LinearMap.det (fderiv ℝ (e₂' ∘ e₂.symm) (e₂ (Φ x))).toLinearMap ≠ 0 := by
      have hsym_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (e₂.symm (e₂ (Φ x))) ∘ e₂.symm) (e₂ (Φ x))) := by
        -- Wait: `chartAt Euc4 (Φ x)` IS `e₂'`, so we check invertibility of `e₂' ∘ e₂.symm` via `e₂ ∘ e₂'.symm`!
        have hev : (e₂ ∘ e₂.symm) =ᶠ[𝓝 (e₂ (Φ x))] id :=
          Filter.eventually_of_mem (e₂.open_target.mem_nhds (e₂.map_source hx.2)) fun y hy => e₂.right_inv hy
        -- Instead directly use `e₂ ∘ e₂'.symm`!
        exact ((bijective_iff_det_ne_zero_A8 _).mpr (by
          rw [e₂.left_inv hx.2]
          have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂.symm (e₂ (Φ x)) :=
            (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := Φ x₀)).contMDiffAt
              (e₂.open_target.mem_nhds (e₂.map_source hx.2))
          have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂' (e₂.symm (e₂ (Φ x))) := by
            rw [e₂.left_inv hx.2]
            exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ x)).contMDiffAt (e₂'.open_source.mem_nhds hx₂')
          have hinv_cd : ContDiffAt ℝ ∞ (e₂ ∘ e₂'.symm) (e₂' (Φ x)) := by
            have ha : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂'.symm (e₂' (Φ x)) :=
              (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := Φ x)).contMDiffAt
                (e₂'.open_target.mem_nhds (e₂'.map_source hx₂'))
            have hb : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (e₂'.symm (e₂' (Φ x))) := by
              rw [e₂'.left_inv hx₂']
              exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ x₀)).contMDiffAt (e₂.open_source.mem_nhds hx.2)
            exact contMDiffAt_iff_contDiffAt.mp (hb.comp (e₂' (Φ x)) ha)
          have hev_id : ((e₂ ∘ e₂'.symm) ∘ (e₂' ∘ e₂.symm)) =ᶠ[𝓝 (e₂ (Φ x))] id := by
            let O := e₂.target ∩ e₂.symm ⁻¹' (e₂.source ∩ e₂'.source)
            have hO : IsOpen O := e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target
              (e₂.open_source.inter e₂'.open_source)
            have hm : e₂ (Φ x) ∈ O := ⟨e₂.map_source hx.2, by
              rw [mem_preimage, e₂.left_inv hx.2]; exact ⟨hx.2, hx₂'⟩⟩
            filter_upwards [hO.mem_nhds hm] with y hy
            change e₂ (e₂'.symm (e₂' (e₂.symm y))) = y
            rw [e₂'.left_inv hy.2.2, e₂.right_inv hy.1]
          have hcomp := ((show e₂' (e₂.symm (e₂ (Φ x))) = e₂' (Φ x) by rw [e₂.left_inv hx.2]) ▸
            (hinv_cd.differentiableAt (by simp)).hasFDerivAt).comp (e₂ (Φ x))
            (htr2_cd.differentiableAt (by simp)).hasFDerivAt
          have hid : (fderiv ℝ (e₂ ∘ e₂'.symm) (e₂' (Φ x))).comp
              (fderiv ℝ (e₂' ∘ e₂.symm) (e₂ (Φ x))) = ContinuousLinearMap.id ℝ Euc4 := by
            have h := hcomp.fderiv
            rw [hev_id.fderiv_eq, fderiv_id] at h
            simpa [e₂.left_inv hx.2] using h.symm
          have hdet := congrArg (fun T : Euc4 →L[ℝ] Euc4 => LinearMap.det T.toLinearMap) hid
          change LinearMap.det ((fderiv ℝ (e₂ ∘ e₂'.symm) (e₂' (Φ x))).toLinearMap.comp
              (fderiv ℝ (e₂' ∘ e₂.symm) (e₂ (Φ x))).toLinearMap) =
            LinearMap.det (LinearMap.id : Euc4 →ₗ[ℝ] Euc4) at hdet
          rw [LinearMap.det_id, LinearMap.det_comp] at hdet
          exact right_ne_zero_of_mul_eq_one hdet))
      exact (bijective_iff_det_ne_zero_A8 _).mp (by simpa [e₂.left_inv hx.2] using hsym_bij)
    have hc1 := orient.chartSign_compat e₁' he₁' e₁ he₁ x hx₁' hx.1
    have hc2 := orient.chartSign_compat e₂ he₂ e₂' he₂' (Φ x) hx.2 hx₂'
    unfold diffeoOrientSign4D
    dsimp only [f_loc, e₁', e₂']
    rw [hdet_mul, sign_mul_nonzero_int_A8 hdet2_ne (mul_ne_zero (hdet_ne x hx) hdet1_ne),
      sign_mul_nonzero_int_A8 (hdet_ne x hx) hdet1_ne, hc2, hc1]
    set s1 := (if 0 < LinearMap.det (fderiv ℝ (e₁ ∘ e₁'.symm) (e₁' x)).toLinearMap then (1 : ℤ) else -1)
    set s2 := (if 0 < LinearMap.det (fderiv ℝ (e₂' ∘ e₂.symm) (e₂ (Φ x))).toLinearMap then (1 : ℤ) else -1)
    have hs1 : s1 = 1 ∨ s1 = -1 := by dsimp [s1]; split_ifs <;> simp
    have hs2 : s2 = 1 ∨ s2 = -1 := by dsimp [s2]; split_ifs <;> simp
    rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> rw [h1, h2] <;> ring
  -- Now prove `f_loc =ᶠ[𝓝 x₀] fun _ => f_loc x₀`!
  have hdet_cont : ContinuousAt (fun x => LinearMap.det (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x)).toLinearMap) x₀ := by
    have hΨ_at : ContDiffAt ℝ ∞ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x₀) :=
      hΨ_cd.contDiffAt ((e₁.isOpen_image_of_subset_source hW_o inter_subset_left).mem_nhds (mem_image_of_mem _ hx₀_W))
    exact (continuous_det_euc4_clm_A8.continuousAt.comp (hΨ_at.continuousAt_fderiv (by simp))).comp
      (e₁.continuousOn.continuousAt (e₁.open_source.mem_nhds hx₁))
  have hsign_ev : ∀ᶠ x in 𝓝 x₀,
      (if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x)).toLinearMap then (1 : ℤ) else -1) =
      (if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ x₀)).toLinearMap then (1 : ℤ) else -1) := by
    rcases lt_or_gt_of_ne (hdet_ne x₀ hx₀_W) with hneg | hpos
    · filter_upwards [hdet_cont.eventually (Iio_mem_nhds hneg)] with x hx
      simp [not_lt.mpr hx.le, not_lt.mpr hneg.le]
    · filter_upwards [hdet_cont.eventually (Ioi_mem_nhds hpos)] with x hx
      simp [hx, hpos]
  have hcs1_ev := orient.chartSign_locallyConstant e₁ he₁ x₀ hx₁
  have hcs2_ev : ∀ᶠ x in 𝓝 x₀, orient.chartSign e₂ (Φ x) = orient.chartSign e₂ (Φ x₀) :=
    Φ.contMDiff_fwd.continuous.continuousAt.preimage_mem_nhds
      (orient.chartSign_locallyConstant e₂ he₂ (Φ x₀) hx₂)
  filter_upwards [hW_o.mem_nhds hx₀_W, hsign_ev, hcs1_ev, hcs2_ev] with x hx hsg hc1 hc2
  rw [hEq_W x hx, hEq_W x₀ hx₀_W]
  dsimp only [f_loc]
  rw [hsg, hc1, hc2]

/-- If a diffeomorphism `Φ : SmoothDiffeo4D M` equals `id` on an open set `O` meeting a connected
set `S`, then `Φ` is AUTOMATICALLY orientation-preserving at every point of `S`! -/
theorem l4Disk_isOrientationPreservingAt_of_eqOn_open_connected
    (orient : SmoothOrientation4D M) (Φ : SmoothDiffeo4D M)
    {S O : Set M} (hS : IsConnected S) (hO : IsOpen O)
    (hΦ_id : ∀ y ∈ O, Φ y = y) (hMeet : (S ∩ O).Nonempty) :
    ∀ x ∈ S, IsOrientationPreservingAt4D orient Φ x := by
  obtain ⟨x₀, hx₀S, hx₀O⟩ := hMeet
  have hlc := l4Disk_diffeoOrientSign_locallyConstant orient Φ
  intro x hx
  rw [← diffeoOrientSign4D_eq_one_iff]
  have hconst : diffeoOrientSign4D orient Φ x = diffeoOrientSign4D orient Φ x₀ := by
    let c₀ := diffeoOrientSign4D orient Φ x₀
    let U₁ : Set M := (diffeoOrientSign4D orient Φ) ⁻¹' {c₀}
    let U₂ : Set M := (diffeoOrientSign4D orient Φ) ⁻¹' {c₀}ᶜ
    have hU₁ : IsOpen U₁ := hlc {c₀}
    have hU₂ : IsOpen U₂ := hlc {c₀}ᶜ
    have hcov : S ⊆ U₁ ∪ U₂ := fun y _ => by
      by_cases h : diffeoOrientSign4D orient Φ y = c₀
      · exact Or.inl h
      · exact Or.inr h
    rcases hS.isPreconnected.subset_or_subset hU₁ hU₂ (disjoint_left.mpr fun _ h1 h2 => h2 h1) hcov with h1 | h2
    · exact h1 hx
    · exact (h2 hx₀S rfl).elim
  rw [hconst]
  exact diffeoOrientSign4D_eq_one_of_eqOn_open orient Φ hO hΦ_id hx₀O

/-- Pointwise version of `l4Disk_manifoldTransverseSign_comp_diffeo`: requires
`IsOrientationPreservingAt4D orient Φ (α u)` only at the intersection point `α u`! -/
theorem l4Disk_manifoldTransverseSign_comp_diffeo_at
    (orient : SmoothOrientation4D M) (Φ : SmoothDiffeo4D M)
    {α β : Euc2 → M} {u v : Euc2}
    (hΦ_or : IsOrientationPreservingAt4D orient Φ (α u))
    (hα : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ α u)
    (hβ : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ β v)
    (hEq : α u = β v) :
    manifoldTransverseSign4D orient (Φ ∘ α) (Φ ∘ β) u v =
      manifoldTransverseSign4D orient α β u v := by
  let p := α u
  let e₁ := chartAt Euc4 p
  let e₂ := chartAt Euc4 (Φ p)
  have hp₁ : p ∈ e₁.source := mem_chart_source Euc4 p
  have hp₂ : Φ p ∈ e₂.source := mem_chart_source Euc4 (Φ p)
  have hΨ_cd : ContDiffAt ℝ ∞ (e₂ ∘ Φ ∘ e₁.symm) (e₁ p) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ p) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
        (e₁.open_target.mem_nhds (e₁.map_source hp₁))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (e₁.symm (e₁ p)) := Φ.contMDiff_fwd.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (Φ (e₁.symm (e₁ p))) := by
      rw [e₁.left_inv hp₁]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ p)).contMDiffAt (e₂.open_source.mem_nhds hp₂)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ p) (h2.comp (e₁ p) h1))
  have hΨ_inv_cd : ContDiffAt ℝ ∞ (e₁ ∘ Φ.symm ∘ e₂.symm) (e₂ (Φ p)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂.symm (e₂ (Φ p)) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := Φ p)).contMDiffAt
        (e₂.open_target.mem_nhds (e₂.map_source hp₂))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ.symm (e₂.symm (e₂ (Φ p))) := Φ.contMDiff_bwd.contMDiffAt
    have hΦ_l : ∀ z : M, Φ.symm (Φ z) = z := Φ.toHomeomorph.symm_apply_apply
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ (Φ.symm (e₂.symm (e₂ (Φ p)))) := by
      rw [e₂.left_inv hp₂, hΦ_l p]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt (e₁.open_source.mem_nhds hp₁)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₂ (Φ p)) (h2.comp (e₂ (Φ p)) h1))
  let L := fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ p)
  have hdetL_ne : LinearMap.det L.toLinearMap ≠ 0 := by
    have hΦ_l : ∀ z : M, Φ.symm (Φ z) = z := Φ.toHomeomorph.symm_apply_apply
    have hev : ((e₁ ∘ Φ.symm ∘ e₂.symm) ∘ (e₂ ∘ Φ ∘ e₁.symm)) =ᶠ[𝓝 (e₁ p)] id := by
      let O := e₁.target ∩ e₁.symm ⁻¹' (e₁.source ∩ Φ ⁻¹' e₂.source)
      have hO_o : IsOpen O :=
        e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target
          (e₁.open_source.inter (e₂.open_source.preimage Φ.contMDiff_fwd.continuous))
      have hO_mem : e₁ p ∈ O := ⟨e₁.map_source hp₁, by
        change e₁.symm (e₁ p) ∈ e₁.source ∧ Φ (e₁.symm (e₁ p)) ∈ e₂.source
        rw [e₁.left_inv hp₁]; exact ⟨hp₁, hp₂⟩⟩
      filter_upwards [hO_o.mem_nhds hO_mem] with y hy
      change e₁ (Φ.symm (e₂.symm (e₂ (Φ (e₁.symm y))))) = y
      rw [e₂.left_inv hy.2.2, hΦ_l, e₁.right_inv hy.1]
    have hcomp := ((show e₂ (Φ (e₁.symm (e₁ p))) = e₂ (Φ p) by rw [e₁.left_inv hp₁]) ▸
      (hΨ_inv_cd.differentiableAt (by simp)).hasFDerivAt).comp (e₁ p)
      (hΨ_cd.differentiableAt (by simp)).hasFDerivAt
    have hid : (fderiv ℝ (e₁ ∘ Φ.symm ∘ e₂.symm) (e₂ (Φ p))).comp L = ContinuousLinearMap.id ℝ Euc4 := by
      have h1 := hcomp.fderiv
      rw [hev.fderiv_eq, fderiv_id] at h1
      simpa [L, e₁.left_inv hp₁] using h1.symm
    have hdet := congrArg (fun T : Euc4 →L[ℝ] Euc4 => LinearMap.det T.toLinearMap) hid
    change LinearMap.det ((fderiv ℝ (e₁ ∘ Φ.symm ∘ e₂.symm) (e₂ (Φ p))).toLinearMap.comp L.toLinearMap) =
      LinearMap.det (LinearMap.id : Euc4 →ₗ[ℝ] Euc4) at hdet
    rw [LinearMap.det_id, LinearMap.det_comp] at hdet
    exact right_ne_zero_of_mul_eq_one hdet
  have hα₁ : ContDiffAt ℝ ∞ (e₁ ∘ α) u :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt (e₁.open_source.mem_nhds hp₁)).comp u hα)
  have hβ₁ : ContDiffAt ℝ ∞ (e₁ ∘ β) v :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
        (e₁.open_source.mem_nhds (hEq ▸ hp₁))).comp v hβ)
  have hev_α : (e₂ ∘ (Φ ∘ α)) =ᶠ[𝓝 u] ((e₂ ∘ Φ ∘ e₁.symm) ∘ (e₁ ∘ α)) :=
    Filter.eventually_of_mem (hα.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds hp₁))
      fun x hx => by change e₂ (Φ (α x)) = e₂ (Φ (e₁.symm (e₁ (α x)))); rw [e₁.left_inv hx]
  have hev_β : (e₂ ∘ (Φ ∘ β)) =ᶠ[𝓝 v] ((e₂ ∘ Φ ∘ e₁.symm) ∘ (e₁ ∘ β)) :=
    Filter.eventually_of_mem (hβ.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds (hEq ▸ hp₁)))
      fun y hy => by change e₂ (Φ (β y)) = e₂ (Φ (e₁.symm (e₁ (β y)))); rw [e₁.left_inv hy]
  have hfd_α : fderiv ℝ (e₂ ∘ (Φ ∘ α)) u = L.comp (fderiv ℝ (e₁ ∘ α) u) := by
    rw [hev_α.fderiv_eq, fderiv_comp u (hΨ_cd.differentiableAt (by simp)) (hα₁.differentiableAt (by simp))]; rfl
  have hfd_β : fderiv ℝ (e₂ ∘ (Φ ∘ β)) v = L.comp (fderiv ℝ (e₁ ∘ β) v) := by
    rw [hev_β.fderiv_eq]
    have hΨ_v : DifferentiableAt ℝ (e₂ ∘ Φ ∘ e₁.symm) ((e₁ ∘ β) v) := by
      change DifferentiableAt ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ (β v))
      rw [← hEq]; exact hΨ_cd.differentiableAt (by simp)
    rw [fderiv_comp v hΨ_v (hβ₁.differentiableAt (by simp))]
    change (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ (β v))).comp (fderiv ℝ (e₁ ∘ β) v) = _
    rw [← hEq]
  have hT_eq : (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₂ ∘ (Φ ∘ α)) (e₂ ∘ (Φ ∘ β)) u v).toLinearMap =
      L.toLinearMap.comp (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₁ ∘ α) (e₁ ∘ β) u v).toLinearMap := by
    apply LinearMap.ext; intro z
    change fderiv ℝ (e₂ ∘ (Φ ∘ α)) u (projLeft (show 2 + 2 = 4 by norm_num) z) +
        fderiv ℝ (e₂ ∘ (Φ ∘ β)) v (projRight (show 2 + 2 = 4 by norm_num) z) =
      L (fderiv ℝ (e₁ ∘ α) u (projLeft (show 2 + 2 = 4 by norm_num) z) +
        fderiv ℝ (e₁ ∘ β) v (projRight (show 2 + 2 = 4 by norm_num) z))
    rw [hfd_α, hfd_β, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_add]
  have hdet_mul : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₂ ∘ (Φ ∘ α)) (e₂ ∘ (Φ ∘ β)) u v).toLinearMap =
      LinearMap.det L.toLinearMap *
        LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₁ ∘ α) (e₁ ∘ β) u v).toLinearMap := by
    rw [hT_eq, LinearMap.det_comp]
  unfold manifoldTransverseSign4D
  change orient.chartSign e₂ (Φ p) *
      transverseSign (show 2 + 2 = 4 by norm_num) (e₂ ∘ (Φ ∘ α)) (e₂ ∘ (Φ ∘ β)) u v =
    orient.chartSign e₁ p *
      transverseSign (show 2 + 2 = 4 by norm_num) (e₁ ∘ α) (e₁ ∘ β) u v
  unfold transverseSign
  rw [hdet_mul]
  set dL := LinearMap.det L.toLinearMap
  set dT := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₁ ∘ α) (e₁ ∘ β) u v).toLinearMap
  have hor : orient.chartSign e₂ (Φ p) * (if 0 < dL then (1 : ℤ) else -1) = orient.chartSign e₁ p := hΦ_or
  by_cases hT0 : dT = 0
  · simp [hT0]
  · have hmul_ne : dL * dT ≠ 0 := mul_ne_zero hdetL_ne hT0
    have hT_eq' : (if 0 < dT then (1 : ℤ) else if dT < 0 then -1 else 0) = (if 0 < dT then 1 else -1) := by
      rcases lt_or_gt_of_ne hT0 with h | h <;> simp [h, not_lt.mpr h.le]
    have hM_eq : (if 0 < dL * dT then (1 : ℤ) else if dL * dT < 0 then -1 else 0) = (if 0 < dL * dT then 1 else -1) := by
      rcases lt_or_gt_of_ne hmul_ne with h | h <;> simp [h, not_lt.mpr h.le]
    rw [hM_eq, hT_eq', sign_mul_nonzero_int_A8 hdetL_ne hT0, ← mul_assoc, hor]

/-- **Unconditional Diffeomorphism Preservation when Fixing a Collar Neighborhood**:
Whenever `Φ : SmoothDiffeo4D M` equals `id` on an open neighborhood `O` of `range b.map` (with ZERO
external orientation hypothesis on `Φ`!), `C.mapDiffeoRel Φ` AUTOMATICALLY preserves `dp_open`,
`transverse`, `no_triple`, `discSelfInterSignSum`, AND the exact `attachingCircle` collar germ! -/
theorem l4Disk_mapDiffeoRel_preserves_invariants_of_openId
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (Φ : SmoothDiffeo4D M)
    (hK : Disjoint (Φ '' range C.disc.framing) K)
    (hfix : ∀ p : attachingRegion, Φ (b.map p) = b.map p)
    {O : Set M} (hO_open : IsOpen O) (hO_bdy : range b.map ⊆ O) (hΦ_id : ∀ x ∈ O, Φ x = x)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    let C' := C.mapDiffeoRel Φ hK hfix
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
    discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
    ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  intro C'
  have hS_conn : IsConnected (range C.disc.core) := by
    have hD2 : IsConnected (ClosedD2 : Set Euc2) :=
      ⟨⟨0, mem_closedBall_self zero_le_one⟩, (convex_closedBall (0 : Euc2) 1).isPreconnected⟩
    have hcd : Continuous (discCoreMap4D C.disc) :=
      C.disc.contMDiff_extMap.continuous.comp
        (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
    have hEq : range C.disc.core = discCoreMap4D C.disc '' ClosedD2 := by
      ext y; constructor
      · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, discCoreMap4D_eq_core C.disc u⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, (discCoreMap4D_eq_core C.disc ⟨u, hu⟩).symm⟩
    rw [hEq]
    exact hD2.image _ hcd.continuousOn
  have hMeet : (range C.disc.core ∩ O).Nonempty := by
    let p₀ : attachingRegion :=
      ⟨(⟨euc2BasisFun 0, mem_closedBall_zero_iff.mpr (by simp [euc2BasisFun])⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr (by simp [euc2BasisFun])⟩
    refine ⟨b.map p₀, ⟨p₀.1.1, C.disc.agrees_boundary p₀⟩, hO_bdy (mem_range_self p₀)⟩
  have hΦ_or_core : ∀ x ∈ range C.disc.core, IsOrientationPreservingAt4D orient Φ x :=
    l4Disk_isOrientationPreservingAt_of_eqOn_open_connected orient Φ hS_conn hO_open hΦ_id hMeet
  have hcore_eq : discCoreMap4D C'.disc = Φ ∘ discCoreMap4D C.disc := rfl
  have hcore_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C.disc) :=
    C.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hsign_eq : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v =
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v := fun u hu v _ hEq => by
    rw [hcore_eq]
    have hmem : discCoreMap4D C.disc u ∈ range C.disc.core :=
      ⟨⟨u, hu⟩, (discCoreMap4D_eq_core C.disc ⟨u, hu⟩).symm⟩
    exact l4Disk_manifoldTransverseSign_comp_diffeo_at orient Φ (hΦ_or_core _ hmem)
      hcore_cd.contMDiffAt hcore_cd.contMDiffAt hEq
  have hdp_set : orderedDPSet4D (discCoreMap4D C'.disc) = orderedDPSet4D (discCoreMap4D C.disc) := by
    ext ⟨u, v⟩
    simp only [orderedDPSet4D, mem_ofPred_eq, hcore_eq, Function.comp_apply, Φ.injective.eq_iff]
  refine ⟨?_, ?_, ?_, ?_, l4Disk_mapDiffeoRel_preserves_collarGerm C Φ hK hfix hO_open hO_bdy hΦ_id⟩
  · intro u hu v hv hne hEq
    exact h_dp_open u hu v hv hne (Φ.injective hEq)
  · intro u hu v hv hne hEq
    have hEq₀ : discCoreMap4D C.disc u = discCoreMap4D C.disc v := Φ.injective hEq
    rw [← manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq, hsign_eq u hu v hv hEq₀,
      manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq₀]
    exact h_tr u hu v hv hne hEq₀
  · intro u hu v hv w hw h1 h2
    exact h_no_triple u hu v hv w hw (Φ.injective h1) (Φ.injective h2)
  · have hfinC : (orderedDPSet4D (discCoreMap4D C.disc)).Finite :=
      finite_orderedDPSet4D orient C.disc.contMDiff_extMap
        (fun u hu => C.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) h_tr
    have hfinC' : (orderedDPSet4D (discCoreMap4D C'.disc)).Finite := hdp_set ▸ hfinC
    let e_dp : (orderedDPSet4D (discCoreMap4D C.disc) : Type) ≃
        (orderedDPSet4D (discCoreMap4D C'.disc) : Type) :=
      { toFun := fun p => ⟨p.1, hdp_set.symm ▸ p.2⟩
        invFun := fun p => ⟨p.1, hdp_set ▸ p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (fab2_selfInterSignSum_eq_of_signPreserving_equiv orient hfinC hfinC' e_dp
      (fun p => hsign_eq p.1.1 p.2.1 p.1.2 p.2.2.1 p.2.2.2.2)).symm

/-- **Push-Down Off a Finite Family of Fixed Caps Preserving Collar Germ & Sign Sum
(`l4Disk_pushDown_off_fixedCaps_preserving_invariants`)**:
Wraps `SmoothCap4D.exists_pushDown_across_fixedCaps` and applies `C.mapDiffeoRel Φ` together with
`l4Disk_mapDiffeoRel_preserves_invariants_of_openId` so pushing a Level-4 cap `C` off a finite
family of fixed caps `D i` (fixing a closed `Z₀` containing an open neighborhood `O` of `range b_C.map`)
produces `C'' : SmoothCap4D b_C` avoiding every `range (D i).disc.core`, staying inside `N`, and
preserving `dp_open`, `transverse`, `no_triple`, **`discSelfInterSignSum`**, AND the exact
`attachingCircle` collar germ! -/
theorem l4Disk_pushDown_off_fixedCaps_preserving_invariants
    (orient : SmoothOrientation4D M) {K_D K_C : Set M} {b_C : FramedDiskBoundary M K_C}
    {I : Type} [Finite I] {b : I → FramedDiskBoundary M K_D}
    (D : ∀ i, SmoothCap4D (b i)) (C : SmoothCap4D b_C)
    (N Z₀ O : Set M) (hNo : IsOpen N) (hZc : IsClosed Z₀) (hOo : IsOpen O)
    (hOZ : O ⊆ Z₀) (hObdy : range b_C.map ⊆ O)
    (hNK : Disjoint N K_C) (hCN : range C.disc.framing ⊆ N)
    (hDN : ∀ i, range (D i).disc.core ⊆ N)
    (hDZfin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ (D i).zeroSheetPush u ∈ Z₀}.Finite)
    (hCZ : ∀ i, Disjoint (range C.disc.core ∩ range (D i).disc.core) Z₀)
    (hEndZ : ∀ i, (D i).zeroSheetPush basePointS1.1 ∉ Z₀)
    (hEndOther : ∀ i j, i ≠ j → (D i).zeroSheetPush basePointS1.1 ∉ range (D j).disc.core)
    (hBd : ∀ i u, u ∈ BoundaryS1 → (D i).zeroSheetPush u ∉ range C.disc.core)
    (hSelfFin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      (D i).zeroSheetPush u = (D i).zeroSheetPush v}.Finite)
    (hCrossFin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ (D i).zeroSheetPush u ∈ range C.disc.core}.Finite)
    (hOtherFin : ∀ i j, i ≠ j → {u : Euc2 | u ∈ ClosedD2 ∧ (D i).zeroSheetPush u ∈ range (D j).disc.core}.Finite)
    (hSingle : ∀ i u, u ∈ ClosedD2 → (D i).zeroSheetPush u ∈ range C.disc.core →
      ∀ v ∈ ClosedD2, (D i).zeroSheetPush u = (D i).zeroSheetPush v → v = u)
    (hNoTriple : ∀ i j, i ≠ j → Disjoint (range C.disc.core ∩ range (D i).disc.core) (range (D j).disc.core))
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    ∃ (C'' : SmoothCap4D b_C) (Φ : SmoothDiffeo4D M),
      (∀ x ∉ N, Φ x = x) ∧ (∀ x ∈ Z₀, Φ x = x) ∧
      range C''.disc.framing ⊆ N ∧
      (∀ i, Disjoint (range C''.disc.core) (range (D i).disc.core)) ∧
      (∀ T ⊆ Z₀, range C''.disc.core ∩ T = range C.disc.core ∩ T) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C''.disc u = discCoreMap4D C''.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C''.disc u = discCoreMap4D C''.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C''.disc) (discCoreMap4D C''.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C''.disc u = discCoreMap4D C''.disc v →
        discCoreMap4D C''.disc u = discCoreMap4D C''.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C''.disc = discSelfInterSignSum orient C.disc ∧
      ((C''.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  obtain ⟨C', Φ, hΦout, hΦZ, _, hC'Fr, hC'N, hC'Core, hDisj, hProt⟩ :=
    SmoothCap4D.exists_pushDown_across_fixedCaps D C N Z₀ hNo hZc hNK hCN (hObdy.trans hOZ)
      hDN hDZfin hCZ hEndZ hEndOther hBd hSelfFin hCrossFin hOtherFin hSingle hNoTriple
  have hΦFrN : Φ '' range C.disc.framing ⊆ N := hC'Fr ▸ hC'N
  have hΦK : Disjoint (Φ '' range C.disc.framing) K_C := hNK.mono_left hΦFrN
  have hΦfix : ∀ p : attachingRegion, Φ (b_C.map p) = b_C.map p := fun p => hΦZ _ (hOZ (hObdy (mem_range_self p)))
  let C'' := C.mapDiffeoRel Φ hΦK hΦfix
  have hC''Core : range C''.disc.core = range C'.disc.core := by
    rw [hC'Core]
    ext y; constructor
    · rintro ⟨u, rfl⟩; exact ⟨C.disc.core u, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
  have hC''Fr : range C''.disc.framing = Φ '' range C.disc.framing := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨C.disc.framing p, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  obtain ⟨hdp'', htr'', hnt'', hSign'', hGerm''⟩ :=
    l4Disk_mapDiffeoRel_preserves_invariants_of_openId orient C Φ hΦK hΦfix hOo hObdy
      (fun x hx => hΦZ x (hOZ hx)) h_dp_open h_tr h_no_triple
  exact ⟨C'', Φ, hΦout, hΦZ, hC''Fr ▸ hΦFrN, fun i => hC''Core ▸ hDisj i,
    fun T hTZ => hC''Core ▸ hProt T hTZ, hdp'', htr'', hnt'', hSign'', hGerm''⟩

/-- **Within-Tower Batched Core Separation (`l4Disk_pushDown_separate_within_tower`)**:
Wraps `OAI_SwarmSep_FinitePush4D.sepFinite_batchedCorePush` to separate any finite family of
self-transverse, boundary-clear Level-4 caps inside an open `K`-disjoint room `N`, yielding
pairwise core-disjoint `SmoothCap4D (b j)` inside `N` preserving all boundaries `b j`. -/
theorem l4Disk_pushDown_separate_within_tower
    (orient : SmoothOrientation4D M) {K : Set M}
    {J : Type} [Finite J] (b : J → FramedDiskBoundary M K)
    (C : ∀ j, SmoothCap4D (b j))
    {N : Set M} (hNo : IsOpen N) (hNK : Disjoint N K)
    (hCN : ∀ j, range (C j).disc.framing ⊆ N)
    (hBdy : ∀ i j, i ≠ j → Disjoint (range (C i).disc.framing) (range (b j).map))
    (hSelf : ∀ i (x y : ClosedD2), x ≠ y → (C i).disc.core x = (C i).disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D (C i).disc)
        (discCoreMap4D (C i).disc) x.1 y.1 ≠ 0) :
    ∃ (E F : ∀ j, SmoothCap4D (b j)) (Φ : J → SmoothDiffeo4D M),
      (∀ j, range (E j).disc.framing ⊆ range (C j).disc.framing) ∧
      Pairwise (fun i j => Disjoint (range (F i).disc.core) (range (F j).disc.core)) ∧
      (∀ j, range (F j).disc.framing ⊆ N) ∧
      (∀ j x, x ∉ N → Φ j x = x) ∧
      (∀ j (p : attachingRegion), Φ j ((b j).map p) = (b j).map p) ∧
      (∀ j p, (F j).disc.framing p = Φ j ((E j).disc.framing p)) ∧
      (∀ j u, (F j).disc.core u = Φ j ((E j).disc.core u)) ∧
      (∀ j x y, (F j).disc.core x = (F j).disc.core y ↔ (E j).disc.core x = (E j).disc.core y) :=
  sepFinite_batchedCorePush orient b C hNo hNK hCN hBdy hSelf

/-- **Generic Dual Latitude Cap inside the Full Exterior Surgery Room**:
Re-exports `swarm_dual_exists_genericLatitude` and `swarm_dual_fullExterior_surgeryRoom` in tandem
for dual-tubing Level-4 caps off the 3-level root inside `interior (N₀ k) ∩ OG.obstacleWExtᶜ`. -/
theorem l4Disk_dualLatitude_genericCap_in_surgeryRoom
    [SecondCountableTopology M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hlf : LocallyFinite N₀)
    (hOther : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (k : OG.κ) {U : Set M} (hU : IsOpen U) (hDU : range (Q.dual k).framing ⊆ U) :
    ∃ (R : ℝ) (_ : 0 < R) (b : FramedDiskBoundary M OG.obstacleWExt) (C : SmoothCap4D b),
      (∀ p : attachingRegion, b.map p =
        (Q.dual k).framing (v3LatitudePlus (Q.hitSphere k) (R • p.1.1.1), p.1.2)) ∧
      range C.disc.framing ⊆ U ∩ interior (N₀ k) ∧
      Disjoint (range C.disc.framing) OG.obstacleWExt ∧
      Disjoint (range C.disc.framing) (G_W k).stage1.toThickened.coreSurface ∧
      (∀ j, Disjoint (range C.disc.framing) ((G_W k).stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range C.disc.framing) ((G_W k).stage2B j).toThickened.thickening) ∧
      (∀ l, k ≠ l → Disjoint (range C.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l, Disjoint (range C.disc.framing) (G_W l).toEmbeddedCappedGrope4D.capsCarrier) ∧
      (∀ l i, Disjoint (range C.disc.framing) (range (E.cap l i).disc.framing)) ∧
      (∀ l, Disjoint (range C.disc.framing) (range (OG.outerCollar l).collarMap)) ∧
      (∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        C.disc.core x = C.disc.core y → C.disc.core x ≠ C.disc.core z) :=
  swarm_dual_exists_genericLatitude E hGW hlf hOther k hU hDU

end PushDownAndSeparation

/-! ## Section 5 — Model-Side Separated Outlet Rooms -/

section ModelOutletRooms

/-- **Model-Side Separated Outlet Rooms (`l4Disk_separated_modelRooms_of_outletDisks`)**:
Given a 3-level `tower : Tower`, compact guard `L : Set complexTwoSpace`, and embedded model outlet
disks `D_o : tower.Terminal → ambientSelfMap` whose open interiors `D_o t '' zeroSlice (ball 0 1)`
are pairwise disjoint and disjoint from `tower.support ∪ L`, produces open neighborhoods `U_mod`
satisfying ALL four model-side obligations of `SwarmRouteBLocalPreparation` (`model_open`,
`model_avoid`, `model_pair`, `model_disk`). -/
theorem l4Disk_separated_modelRooms_of_outletDisks
    (tower : Tower) (L : Set complexTwoSpace) (hL : IsCompact L)
    (D_o : tower.Terminal → ambientSelfMap)
    (hD_diffeo : ∀ t, DiffeoOn (D_o t) (zeroSlice closedUnitDisk))
    (hD_germ : ∀ t, SameBoundaryGerm (D_o t) (tower.terminalBoundary t).chart)
    (hD_avoid : ∀ t, Disjoint (D_o t '' zeroSlice (Metric.ball (0 : ℂ) 1)) (tower.support ∪ L))
    (hD_pair : Pairwise fun t₁ t₂ =>
      Disjoint (D_o t₁ '' zeroSlice (Metric.ball (0 : ℂ) 1))
        (D_o t₂ '' zeroSlice (Metric.ball (0 : ℂ) 1))) :
    ∃ U_mod : tower.Terminal → Set complexTwoSpace,
      (∀ t, IsOpen (U_mod t)) ∧
      (∀ t, Disjoint (U_mod t) (tower.support ∪ L)) ∧
      Pairwise (fun t₁ t₂ => Disjoint (U_mod t₁) (U_mod t₂)) ∧
      (∀ t, D_o t '' zeroSlice (Metric.ball (0 : ℂ) 1) ⊆ U_mod t) := by
  let A_mod : tower.Terminal → Set complexTwoSpace := fun t => D_o t '' zeroSlice (Metric.ball (0 : ℂ) 1)
  have hBase_cl : IsClosed (tower.support ∪ L) := (tower.compact_support.union hL).isClosed
  have hA_cl : ∀ t, closure (A_mod t) ⊆ D_o t '' zeroSlice closedUnitDisk := by
    intro t
    have hc : IsCompact (D_o t '' zeroSlice closedUnitDisk) :=
      (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn (hD_diffeo t).cont
    exact closure_minimal (image_mono (prod_mono Metric.ball_subset_closedBall Subset.rfl)) hc.isClosed
  have hA_AA : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (closure (A_mod t₁)) (A_mod t₂) := by
    intro t₁ t₂ hne
    refine (disjoint_left.mpr ?_).mono_left (hA_cl t₁)
    rintro y ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ hy₂
    have hw0 : w = 0 := hw; subst hw0
    have hz_le : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    rcases hz_le.eq_or_lt with hz1 | hzlt
    · have hatt : (z, (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨hz1, rfl⟩
      have hmem_bdy : D_o t₁ (z, 0) ∈ (tower.terminalBoundary t₁).support := by
        rw [(hD_germ t₁).eqOn_attachingCircle hatt]
        exact mem_image_of_mem _ hatt
      exact disjoint_left.mp (hD_avoid t₂) hy₂ (Or.inl (tower.outlet_subset t₁ hmem_bdy))
    · exact disjoint_left.mp (hD_pair hne)
        (mem_image_of_mem _ (⟨mem_ball_zero_iff.mpr hzlt, rfl⟩ : (z, (0 : ℂ)) ∈ zeroSlice (Metric.ball (0 : ℂ) 1))) hy₂
  obtain ⟨U_mod, hUo, hUsub, hUdisj, hUpw⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hBase_cl A_mod hD_avoid hA_AA
  exact ⟨U_mod, hUo, hUdisj, hUpw, hUsub⟩

end ModelOutletRooms

#print axioms l4Disk_manifoldTransverseSign_comp_diffeo
#print axioms l4Disk_mapDiffeoRel_preserves_transverse_tripleFree_signSum
#print axioms l4Disk_mapDiffeoRel_preserves_collarGerm
#print axioms l4Disk_insert_multiKink
#print axioms l4Disk_balance_selfInter_by_kinks
#print axioms l4Disk_preserve_dp_invariants_of_eqCore
#print axioms l4Disk_smooth_isotopy_of_angleLift
#print axioms l4Disk_outletDisk_of_balanced_angleLift
#print axioms l4Disk_kinkBalanced_outletDisk_of_twistedAngleLift
#print axioms l4Disk_parentGauge_twist_stage3_chart
#print axioms l4Disk_diffeoOrientSign_locallyConstant
#print axioms l4Disk_isOrientationPreservingAt_of_eqOn_open_connected
#print axioms l4Disk_mapDiffeoRel_preserves_invariants_of_openId
#print axioms l4Disk_pushDown_off_fixedCaps_preserving_invariants
#print axioms l4Disk_pushDown_separate_within_tower
#print axioms l4Disk_dualLatitude_genericCap_in_surgeryRoom
#print axioms l4Disk_separated_modelRooms_of_outletDisks

end Poincare4DModern.Core
