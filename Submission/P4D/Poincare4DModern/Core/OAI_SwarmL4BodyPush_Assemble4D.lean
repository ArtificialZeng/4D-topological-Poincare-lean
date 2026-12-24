import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4BodyPush_RerootedOutlets4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4DualElim_BodyClearCaps4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4SingleSeal_ObstructionAndReduce4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4HeightRaise_Assemble4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Single-Index Body-Push Engine — Module 6: Raw-Cap `SwarmRouteBLevel4Only_ST` Builder, `flipV` Invariance, Gauge-Twist Geometry & Frontier #5 Reductions (`OAI_SwarmL4BodyPush_Assemble4D`)

Assembles the full 6-module `OAI_SwarmL4BodyPush_*` suite (AGY #27 v3):
1. **Exact Stage-3 Normal-Gauge vs. Disk-Normal-Rotation Lemma (`l4BodyPush_swarmNormalGauge_rotates_collarRadial`)**:
   Formally proves that `swarmNormalGauge h hh` on `outletChart p .second 1` fixes the tangential
   circle coordinate `e_a` (`circleParam w.re`) and rotates the Stage-3 normal coordinate `(e_r, e_b)`
   (`toComplex (-(1 - ‖z‖)) w.im`). Thus cancelling a nonzero kink-adjusted winding `w(D) - 2 s_D k(D) = m`
   (Freedman–Quinn §1.3 boundary twist) requires pairing `T → T_tw` (`l4BodyPush_twist_preserves_outletDisks`)
   with an `m`-turn collar bend of `D` (creating `|m|` transverse interior hits with `Σ₃`), rather than
   holding `D`'s core fixed.
2. **Automatic Normal-Block Invertibility (`l4BodyPush_normalBlock_det_ne_zero_of_coreMatch`) &
   Exact `flipV` Invariance of `A_adj (e₀)` (`l4BodyPush_flipV_preserves_kinkAdj_col0`)**:
   Proves `det A ≠ 0` automatically from `core_match` + regularity via `det_blockUpper_euc4_A8`, and
   proves that `D ↦ D.flipV` flips `det A → -det A` while leaving the kink-adjusted first normal column
   `A_adj (e₀)` **pointwise identical** (since `s_D → -s_D` flips `N → -N` and `flipV2CLM` conjugates
   `e^{-i N θ} ↦ e^{+i N θ}`!).
3. **`D_o`-Free, Collar-Inverse-Free, Orientation-Free, `θ₀`-Free, Balance-Free Raw-Cap Builder**:
   - `SwarmL4RawBodyClearCap`: raw body/collar-clear, `OG.obstacleWExt`-avoiding, self-transverse,
     triple-free `SmoothCap4D` with `core_match`, regularity, and zero kink-adjusted winding germ.
   - `l4BodyPush_singlePreOutletCap_of_rawCap`: upgrades any `SwarmL4RawBodyClearCap` directly into
     AGY #28's `SwarmL4SinglePreOutletCap` preserving `discCoreMap4D` and `range core`.
   - `l4BodyPush_singleIndex_preCarrier_of_rawCaps` & `l4BodyPush_singleIndex_level4Only_of_rawCaps`:
     attaches our unconditional teardrop `.second` outlet disks `W.D_o` and produces a literal
     `F : SwarmRouteBLevel4Only_ST W.T Ω_int` with `F.toUniv.carrier ⊆ Ω_int ∪ range W.T.collar.collarMap`!
   - `l4BodyPush_exists_singleIndex_level4Only_twisted`: same after an arbitrary Stage-3 normal-gauge
     twist `W → W_tw` via `l4BodyPush_twist_preserves_outletDisks`!
4. **100% Unconditional Embedded-Cap Theorem & Unconditional Single-Index Kit**:
   - `l4BodyPush_exists_singleIndex_level4Only_of_embeddedCaps`: unconditional single-index
     `SwarmRouteBLevel4Only_ST` when every Stage-2 core cap `E.cap k i` is injective on `ClosedD2`.
   - `l4BodyPush_p1b_tower_v2_of_embeddedCaps`: unconditional global `P1BSeparatedGeometricTowerAssemblyV3_v2`
     conclusion when all `E.cap k i` are injective on `ClosedD2`.
   - `l4BodyPush_unconditional_singleIndex_kit`: bundles unconditional pairwise-disjoint
     `W k : SwarmActualRerootedThreeLevelWithOutlets_ST`, open rooms `U_base k`, balanced closed dual
     spheres + `N` parallel slices, and initial relative smooth generic Level-4 caps.
5. **Minimal Raw-Cap Seam & Frontier #5 Reductions (Honest Scientific Status)**:
   - `SwarmL4RawBodyClearCapsSeam`: strictly eliminates `D_o`, `(U_col, V_col, Φ_inv)`, `A_det > 0`,
     `θ₀`, `balanced = 0`, collar-germ isotopy, `U_mod/V_t/Ω`, and opaque `Z_prot` (allowing optional
     Stage-3 normal-gauge twisting `W k → W_tw k`).
   - `l4BodyPush_p1b_tower_v2_of_rawCaps : SwarmL4RawBodyClearCapsSeam → P1BSeparatedGeometricTowerAssemblyV3_v2`.
   - `l4BodyPush_hP1B_v3_of_rawCaps : P1BHeight2CoreCapSeparationV3_v2 → SwarmL4RawBodyClearCapsSeam → hP1B_v3`.
   - Compatibility re-exports connecting AGY #40's `SwarmL4Finite2DObstacleSeam` and AGY #37's
     `SwarmL4HeightRaiseStructuredSeam`.

NOTE (Scientific Honesty): Unconditional global `P1BSeparatedGeometricTowerAssemblyV3_v2` for
arbitrarily self-intersecting Stage-2 core caps is NOT claimed here; `SwarmL4RawBodyClearCapsSeam`
records the exact remaining 4D surgery step (body/collar clearance + boundary twist / winding zeroing
+ cross-index core separation avoiding the verified obstructions: opaque `Z_prot`, resolved-kink
thimble framing `e(ν Δ₃) = ±1`, `Q.dual` meridian linking / dual ping-pong, and non-embedded dual
parallel-pushoff collisions).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy
`OAI_SwarmTower_BodyStages4D` imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Exact Geometry of `swarmNormalGauge` on `.second` Outlet Charts -/

section GaugeGeometry

/-- **Exact Action of `swarmNormalGauge` on `.second` Outlet Coordinates
(`l4BodyPush_swarmNormalGauge_rotates_collarRadial`)**:
On `C.outletChart p .second 1 (z, w)`, `swarmNormalGauge h hh` fixes the tangential surface point
`C.torusInclusion p (circleParam w.re, radialDirection z)` (so `e_a = ∂_{w.re}` is untouched!)
and multiplies the Stage-3 normal vector `toComplex (-(1 - ‖z‖)) w.im` (spanning `(e_r, e_b)`)
by `(h _).1 : ℂ`. In particular, for `h ≡ i` and `z = (1/2) • u`, `w = 0`, the inward radial
collar vector `-(1/2)` rotates into the normal direction `-(1/2) i` (`e_r ↦ e_b`), NOT leaving
a fixed cap core's collar direction invariant! -/
theorem l4BodyPush_swarmNormalGauge_rotates_collarRadial
    (C : HandleSites) (p : ScaledDisk)
    (h : C.ambientSurface → unitCircle) (hh : Continuous h) (z w : ℂ) :
    swarmNormalGauge h hh (C.outletChart p .second 1 (z, w)) =
      (C.torusInclusion p (circleParam w.re, radialDirection z),
       (h (C.torusInclusion p (circleParam w.re, radialDirection z))).1 *
         toComplex (-(1 - ‖z‖)) w.im) := by
  simp [swarmNormalGauge, HandleSites.outletChart, TorusFactor.outletCoordinates,
    TorusFactor.permute, TorusFactor.signedDistance]

/-- Concrete witness at `h ≡ i`: the inward radial collar point `((1/2) • u, 0)` maps under
`swarmNormalGauge` to normal fiber `-(1/2) * I` (`re = 0 ≠ -(1/2)`). -/
lemma l4BodyPush_swarmNormalGauge_constI_moves_radial
    (C : HandleSites) (p : ScaledDisk) (u : unitCircle) :
    let hI : C.ambientSurface → unitCircle := fun _ => ⟨Complex.I, by simp⟩
    (swarmNormalGauge hI continuous_const
      (C.outletChart p .second 1 (((1 / 2 : ℝ) • u.val), 0))).2 =
      toComplex 0 (-(1 / 2)) := by
  intro hI
  rw [l4BodyPush_swarmNormalGauge_rotates_collarRadial]
  have hn : ‖(1 / 2 : ℝ) • u.val‖ = 1 / 2 := by
    rw [norm_smul, unitSphere.unit, mul_one, Real.norm_of_nonneg (by norm_num)]
  rw [hn]
  (apply Complex.ext <;> simp [hI]); norm_num

end GaugeGeometry

/-! ## Section 2 — Automatic Normal-Block Invertibility & Exact `flipV` Invariance -/

section RawCapLinearAlgebra

private lemma l4bp_flipV2_conj_complexMul (N : ℤ) (u : unitCircle) :
    flipV2CLM (l4Disk_complexMulCLM (OAIBridge.circlePow (-N) u).val (euc2BasisFun 0)) =
      l4Disk_complexMulCLM (OAIBridge.circlePow N u).val (euc2BasisFun 0) := by
  have hpow : (OAIBridge.circlePow (-N) u).val = starRingEnd ℂ (OAIBridge.circlePow N u).val := by
    have hmul : (OAIBridge.circlePow (-N) u).val * (OAIBridge.circlePow N u).val = 1 := by
      change ((OAIBridge.circlePow (-N) u) * (OAIBridge.circlePow N u)).val = 1
      have hz : OAIBridge.circlePow (-N) u * OAIBridge.circlePow N u = 1 := by
        simp only [OAIBridge.circlePow, ← zpow_add, neg_add_cancel, zpow_zero]
      rw [hz]; rfl
    have hconj : starRingEnd ℂ (OAIBridge.circlePow N u).val * (OAIBridge.circlePow N u).val = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, unitSphere.unit]; norm_num
    exact mul_right_cancel₀ (unitSphere.ne (OAIBridge.circlePow N u)) (hmul.trans hconj.symm)
  rw [hpow]
  set w : ℂ := (OAIBridge.circlePow N u).val
  have he0 : complexToEuc2CLE_A8.symm (euc2BasisFun 0) = (1 : ℂ) := by
    rw [← complexToEuc2CLE_A8_one]; exact complexToEuc2CLE_A8.symm_apply_apply 1
  have h1 : l4Disk_complexMulCLM (starRingEnd ℂ w) (euc2BasisFun 0) =
      complexToEuc2CLE_A8 (starRingEnd ℂ w) := by
    change complexToEuc2CLE_A8 (starRingEnd ℂ w * complexToEuc2CLE_A8.symm (euc2BasisFun 0)) = _
    rw [he0, mul_one]
  have h2 : l4Disk_complexMulCLM w (euc2BasisFun 0) = complexToEuc2CLE_A8 w := by
    change complexToEuc2CLE_A8 (w * complexToEuc2CLE_A8.symm (euc2BasisFun 0)) = _
    rw [he0, mul_one]
  rw [h1, h2]
  ext i
  change flipV2 (mkEuc2 (starRingEnd ℂ w).re (starRingEnd ℂ w).im) i = mkEuc2 w.re w.im i
  fin_cases i <;> simp [flipV2, mkEuc2]

private lemma l4bp_det_flipV4CLM : LinearMap.det flipV4CLM.toLinearMap = -1 := by
  have heq : LinearMap.det flipV4CLM.toLinearMap =
      LinearMap.det (normalBlock4D_A8 flipV4CLM).toLinearMap :=
    det_blockUpper_euc4_A8 flipV4CLM fun u => by
      change flipV4 (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)
      simp [flipV4, flipV2_zero]
  rw [heq]
  have hnb : normalBlock4D_A8 flipV4CLM = flipV2CLM := by
    ext w i
    change (euc4ToEuc2Prod (flipV4 (euc2ProdToEuc4 (0, w)))).2 i = flipV2 w i
    simp [flipV4]
  rw [hnb, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis flipV2CLM.toLinearMap,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, flipV2CLM, flipV2, EuclideanSpace.basisFun_apply]

private lemma l4bp_frameOrientSign_flipV
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b)
    (hreg0 : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (0, 0))) ∘ D.disc.extMap)
        (euc2ProdToEuc4 (0, 0)))) :
    frameOrientSign4D orient D.flipV.disc.extMap = -frameOrientSign4D orient D.disc.extMap := by
  have h0_eq : flipV4 (euc2ProdToEuc4 ((0 : Euc2), (0 : Euc2))) = euc2ProdToEuc4 (0, 0) := by
    simp [flipV4, flipV2_zero]
  have hp_eq : D.flipV.disc.extMap (euc2ProdToEuc4 (0, 0)) =
      D.disc.extMap (euc2ProdToEuc4 (0, 0)) := by
    change D.disc.extMap (flipV4 (euc2ProdToEuc4 (0, 0))) = _
    rw [h0_eq]
  have hdiff : DifferentiableAt ℝ
      (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (0, 0))) ∘ D.disc.extMap)
      (euc2ProdToEuc4 (0, 0)) := by
    have hcd := ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4))
      (x := D.disc.extMap (euc2ProdToEuc4 (0, 0)))).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp
      (euc2ProdToEuc4 (0, 0)) (D.disc.contMDiff_extMap.contMDiffAt)
    exact (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
  have hcomp_fd : fderiv ℝ
      (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (0, 0))) ∘ D.flipV.disc.extMap)
      (euc2ProdToEuc4 (0, 0)) =
      (fderiv ℝ (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (0, 0))) ∘ D.disc.extMap)
        (euc2ProdToEuc4 (0, 0))).comp flipV4CLM := by
    let g_ch : Euc4 → Euc4 :=
      chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (0, 0))) ∘ D.disc.extMap
    have hdg : DifferentiableAt ℝ g_ch (flipV4CLM (euc2ProdToEuc4 (0, 0))) := by
      change DifferentiableAt ℝ g_ch (flipV4 (euc2ProdToEuc4 (0, 0)))
      rw [h0_eq]; exact hdiff
    have hc := (hdg.hasFDerivAt.comp (euc2ProdToEuc4 (0, 0)) flipV4CLM.hasFDerivAt).fderiv
    change fderiv ℝ (g_ch ∘ flipV4CLM) (euc2ProdToEuc4 (0, 0)) =
      (fderiv ℝ g_ch (euc2ProdToEuc4 (0, 0))).comp flipV4CLM
    rwa [show flipV4CLM (euc2ProdToEuc4 (0, 0)) = euc2ProdToEuc4 (0, 0) from h0_eq] at hc
  have hdet_eq : LinearMap.det (fderiv ℝ
      (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (0, 0))) ∘ D.flipV.disc.extMap)
      (euc2ProdToEuc4 (0, 0))).toLinearMap =
      -LinearMap.det (fderiv ℝ
        (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (0, 0))) ∘ D.disc.extMap)
        (euc2ProdToEuc4 (0, 0))).toLinearMap := by
    rw [hcomp_fd]
    change LinearMap.det (LinearMap.comp _ flipV4CLM.toLinearMap) = _
    rw [LinearMap.det_comp, l4bp_det_flipV4CLM]; ring
  have hdet_ne : LinearMap.det (fderiv ℝ
      (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (0, 0))) ∘ D.disc.extMap)
      (euc2ProdToEuc4 (0, 0))).toLinearMap ≠ 0 := by
    intro h0
    let L := (fderiv ℝ (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (0, 0))) ∘ D.disc.extMap)
      (euc2ProdToEuc4 (0, 0))).toLinearMap
    let e := LinearEquiv.ofBijective L hreg0
    have hmul : L.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => e.apply_symm_apply x
    have hdet1 := congrArg LinearMap.det hmul
    rw [LinearMap.det_comp, LinearMap.det_id, h0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  unfold frameOrientSign4D frameOrientSignAt4D
  dsimp only
  rw [hp_eq, hdet_eq]
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · split_ifs <;> linarith
  · split_ifs <;> linarith

private lemma l4bp_selfInterSignSum_flipV
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b) :
    discSelfInterSignSum orient D.flipV.disc = discSelfInterSignSum orient D.disc := by
  have hCore : (fun u : Euc2 => D.flipV.disc.extMap (euc2ProdToEuc4 (u, 0))) =
      fun u : Euc2 => D.disc.extMap (euc2ProdToEuc4 (u, 0)) := by
    funext u
    change D.disc.extMap (flipV4 (euc2ProdToEuc4 (u, 0))) = D.disc.extMap (euc2ProdToEuc4 (u, 0))
    simp [flipV4, flipV2_zero]
  unfold discSelfInterSignSum selfInterSignSum4D
  dsimp only
  rw [hCore]

/-- **Exact `flipV` Invariance of the Kink-Adjusted First Normal Column
(`l4BodyPush_flipV_preserves_kinkAdj_col0`)**:
Reversing the normal orientation `D ↦ D.flipV` negates `det A`, negates `frameOrientSign4D`, preserves
`discSelfInterSignSum`, and right-composes `A` with complex conjugation `flipV2CLM`, leaving
`A_adj (euc2BasisFun 0)` **pointwise identical**! -/
theorem l4BodyPush_flipV_preserves_kinkAdj_col0
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b)
    (hreg0 : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (0, 0))) ∘ D.disc.extMap)
        (euc2ProdToEuc4 (0, 0))))
    {V_col : Set M} {Φ_inv : M → Euc4} (hVcol_o : IsOpen V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    {u : Euc2} (huV : D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col) :
    let N' : ℤ := 2 * (frameOrientSign4D orient D.flipV.disc.extMap *
      (-discSelfInterSignSum orient D.flipV.disc))
    let N : ℤ := 2 * (frameOrientSign4D orient D.disc.extMap *
      (-discSelfInterSignSum orient D.disc))
    let A' := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.flipV.disc.extMap) (euc2ProdToEuc4 (u, 0)))
    let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))
    A' (l4Disk_complexMulCLM (OAIBridge.circlePow N'
        (radialDirection (complexToEuc2CLE_A8.symm u))).val (euc2BasisFun 0)) =
      A (l4Disk_complexMulCLM (OAIBridge.circlePow N
        (radialDirection (complexToEuc2CLE_A8.symm u))).val (euc2BasisFun 0)) := by
  intro N' N A' A
  have hN' : N' = -N := by
    dsimp only [N', N]
    rw [l4bp_frameOrientSign_flipV orient D hreg0, l4bp_selfInterSignSum_flipV orient D]
    ring
  have hA' : A' = A.comp flipV2CLM := by
    have hWH_o : IsOpen (D.disc.extMap ⁻¹' V_col) :=
      hVcol_o.preimage D.disc.contMDiff_extMap.continuous
    have hH_cd : ContDiffOn ℝ ∞ (Φ_inv ∘ D.disc.extMap) (D.disc.extMap ⁻¹' V_col) :=
      contMDiffOn_iff_contDiffOn.mp (hΦinv_cd.comp D.disc.contMDiff_extMap.contMDiffOn fun _ h => h)
    have hH_diff : DifferentiableAt ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
      (hH_cd.contDiffAt (hWH_o.mem_nhds huV)).differentiableAt (by simp)
    have hEq0 : flipV4 (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
      simp [flipV4, flipV2_zero]
    have hfd : fderiv ℝ (Φ_inv ∘ D.flipV.disc.extMap) (euc2ProdToEuc4 (u, 0)) =
        (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0))).comp flipV4CLM := by
      have hdg : DifferentiableAt ℝ (Φ_inv ∘ D.disc.extMap) (flipV4CLM (euc2ProdToEuc4 (u, 0))) := by
        change DifferentiableAt ℝ _ (flipV4 (euc2ProdToEuc4 (u, 0)))
        rw [hEq0]; exact hH_diff
      have hc := (hdg.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0)) flipV4CLM.hasFDerivAt).fderiv
      change fderiv ℝ ((Φ_inv ∘ D.disc.extMap) ∘ flipV4CLM) (euc2ProdToEuc4 (u, 0)) = _
      rwa [show flipV4CLM (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) from hEq0] at hc
    ext w i
    change (euc4ToEuc2Prod ((fderiv ℝ (Φ_inv ∘ D.flipV.disc.extMap) (euc2ProdToEuc4 (u, 0)))
      (euc2ProdToEuc4 (0, w)))).2 i =
      (euc4ToEuc2Prod ((fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))
        (euc2ProdToEuc4 (0, flipV2CLM w)))).2 i
    rw [hfd, ContinuousLinearMap.comp_apply]
    have hfl : flipV4CLM (euc2ProdToEuc4 (0, w)) = euc2ProdToEuc4 (0, flipV2CLM w) := by
      change flipV4 (euc2ProdToEuc4 (0, w)) = euc2ProdToEuc4 (0, flipV2 w)
      simp [flipV4]
    rw [hfl]
  rw [hN', hA', ContinuousLinearMap.comp_apply, l4bp_flipV2_conj_complexMul]

/-- **Automatic Normal-Block Invertibility from `core_match` + Regularity
(`l4BodyPush_normalBlock_det_ne_zero_of_coreMatch`)**:
When `D.disc.extMap (u, 0) = Φ_col (u, 0)` on the open annulus `{d < ‖u‖ < R_col}`, the 4×4
derivative `fderiv (Φ_inv ∘ D.disc.extMap) (u, 0)` fixes `Euc2 × {0}` pointwise, so
`det_blockUpper_euc4_A8` immediately yields `det (normalBlock4D_A8 _) ≠ 0`! -/
theorem l4BodyPush_normalBlock_det_ne_zero_of_coreMatch
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {Φ_col : Euc4 → M} {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4}
    (hUcol_o : IsOpen U_col) (hVcol_o : IsOpen V_col)
    {d R_col ε_col : ℝ} (hε_col : 0 < ε_col)
    (hann_sub : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_col ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col)
    (hΦcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col U_col)
    (hΦcol_maps : MapsTo Φ_col U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv (Φ_col q) = q)
    (hΦ_right : ∀ y ∈ V_col, Φ_col (Φ_inv y) = y)
    (hcore_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
      D.disc.extMap (euc2ProdToEuc4 (u, 0)) = Φ_col (euc2ProdToEuc4 (u, 0)))
    {u : Euc2} (hd : d < ‖u‖) (hR : ‖u‖ < R_col)
    (hreg : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ D.disc.extMap)
        (euc2ProdToEuc4 (u, 0)))) :
    LinearMap.det (normalBlock4D_A8
      (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap ≠ 0 := by
  let q₀ : Euc4 := euc2ProdToEuc4 (u, 0)
  have hq₀_U : q₀ ∈ U_col := hann_sub ⟨by simpa [q₀] using hd, by simpa [q₀] using hR, by simpa [q₀] using hε_col⟩
  have hDm : D.disc.extMap q₀ = Φ_col q₀ := hcore_match u hd hR
  have hDV : D.disc.extMap q₀ ∈ V_col := hDm ▸ hΦcol_maps hq₀_U
  -- 1. Tangential slice `(Φ_inv ∘ D.extMap)(v, 0) = (v, 0)` near `u`, so `L (h, 0) = (h, 0)`:
  have hfix : ∀ h : Euc2, fderiv ℝ (Φ_inv ∘ D.disc.extMap) q₀ (euc2ProdToEuc4 (h, 0)) =
      euc2ProdToEuc4 (h, 0) := fun h => by
    let ι₁ : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ Euc2 Euc2)
    have hH_diff : DifferentiableAt ℝ (Φ_inv ∘ D.disc.extMap) q₀ :=
      (contMDiffOn_iff_contDiffOn.mp
        (hΦinv_cd.comp D.disc.contMDiff_extMap.contMDiffOn fun _ hx => hx)
        |>.contDiffAt ((hVcol_o.preimage D.disc.contMDiff_extMap.continuous).mem_nhds hDV)).differentiableAt (by simp)
    have hcomp_eq : ((Φ_inv ∘ D.disc.extMap) ∘ ι₁) =ᶠ[𝓝 u] ι₁ := by
      have hAnn_o : IsOpen {v : Euc2 | d < ‖v‖ ∧ ‖v‖ < R_col} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      refine Filter.eventually_of_mem (hAnn_o.mem_nhds ⟨hd, hR⟩) fun v hv => ?_
      change Φ_inv (D.disc.extMap (euc2ProdToEuc4 (v, 0))) = euc2ProdToEuc4 (v, 0)
      rw [hcore_match v hv.1 hv.2]
      exact hΦ_left _ (hann_sub ⟨by simpa using hv.1, by simpa using hv.2, by simpa using hε_col⟩)
    have hfd := (hH_diff.hasFDerivAt.comp u ι₁.hasFDerivAt).fderiv
    rw [hcomp_eq.fderiv_eq, ι₁.fderiv] at hfd
    exact (congrArg (fun T : Euc2 →L[ℝ] Euc4 => T h) hfd).symm
  rw [← det_blockUpper_euc4_A8 _ hfix]
  -- 2. Factor `Φ_inv ∘ D.extMap = (Φ_inv ∘ chart.symm) ∘ (chart ∘ D.extMap)` near `q₀` to get bijectivity:
  let y₀ : M := D.disc.extMap q₀
  let ch := chartAt Euc4 y₀
  have hy₀_src : y₀ ∈ ch.source := mem_chart_source Euc4 y₀
  have hy₀_tgt : ch y₀ ∈ ch.target := ch.map_source hy₀_src
  have hch_inv_mem : ch.target ∩ ch.symm ⁻¹' V_col ∈ 𝓝 (ch y₀) :=
    (ch.continuousOn_symm.isOpen_inter_preimage ch.open_target hVcol_o).mem_nhds
      ⟨hy₀_tgt, by change ch.symm (ch y₀) ∈ V_col; rwa [ch.left_inv hy₀_src]⟩
  have h1_cd : ContDiffAt ℝ ∞ (Φ_inv ∘ ch.symm) (ch y₀) :=
    contMDiffAt_iff_contDiffAt.mp
      ((hΦinv_cd.contMDiffAt (hVcol_o.mem_nhds (by rwa [ch.left_inv hy₀_src]))).comp (ch y₀)
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := y₀)).contMDiffAt (ch.open_target.mem_nhds hy₀_tgt)))
  have h2_cd : ContDiffAt ℝ ∞ (ch ∘ Φ_col) q₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := y₀)).contMDiffAt
        (ch.open_source.mem_nhds (hDm ▸ hy₀_src))).comp q₀
        (hΦcol_cd.contMDiffAt (hUcol_o.mem_nhds hq₀_U)))
  have hD_cd : ContDiffAt ℝ ∞ (ch ∘ D.disc.extMap) q₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := y₀)).contMDiffAt
        (ch.open_source.mem_nhds hy₀_src)).comp q₀ D.disc.contMDiff_extMap.contMDiffAt)
  have hLR : (fderiv ℝ (Φ_inv ∘ ch.symm) (ch y₀)).comp (fderiv ℝ (ch ∘ Φ_col) q₀) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have hev : ((Φ_inv ∘ ch.symm) ∘ (ch ∘ Φ_col)) =ᶠ[𝓝 q₀] id := by
      have hsrc_ev : ∀ᶠ q in 𝓝 q₀, Φ_col q ∈ ch.source :=
        (hΦcol_cd.contMDiffAt (hUcol_o.mem_nhds hq₀_U)).continuousAt.eventually
          (ch.open_source.mem_nhds (hDm ▸ hy₀_src))
      filter_upwards [hUcol_o.mem_nhds hq₀_U, hsrc_ev] with q hq hqs
      change Φ_inv (ch.symm (ch (Φ_col q))) = q
      rw [ch.left_inv hqs, hΦ_left q hq]
    have hd1 : DifferentiableAt ℝ (Φ_inv ∘ ch.symm) ((ch ∘ Φ_col) q₀) := by
      change DifferentiableAt ℝ _ (ch (Φ_col q₀))
      rw [← hDm]; exact h1_cd.differentiableAt (by simp)
    have hc := (hd1.hasFDerivAt.comp q₀ (h2_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hev.fderiv_eq, fderiv_id] at hc
    rw [show (ch ∘ Φ_col) q₀ = ch y₀ from congrArg ch hDm.symm] at hc
    exact hc.symm
  have hRL : (fderiv ℝ (ch ∘ Φ_col) q₀).comp (fderiv ℝ (Φ_inv ∘ ch.symm) (ch y₀)) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have hev : ((ch ∘ Φ_col) ∘ (Φ_inv ∘ ch.symm)) =ᶠ[𝓝 (ch y₀)] id := by
      filter_upwards [hch_inv_mem] with z hz
      change ch (Φ_col (Φ_inv (ch.symm z))) = z
      rw [hΦ_right _ hz.2, ch.right_inv hz.1]
    have hΦy : Φ_inv (ch.symm (ch y₀)) = q₀ := by rw [ch.left_inv hy₀_src, show y₀ = Φ_col q₀ from hDm, hΦ_left q₀ hq₀_U]
    have hc := ((hΦy.symm ▸ h2_cd.differentiableAt (by simp)).hasFDerivAt.comp (ch y₀)
      (h1_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hev.fderiv_eq, fderiv_id] at hc; simpa [hΦy] using hc.symm
  have hinv_bij : Function.Bijective (fderiv ℝ (Φ_inv ∘ ch.symm) (ch y₀)) :=
    ⟨Function.LeftInverse.injective fun v => congrArg (fun T => T v) hRL,
     Function.RightInverse.surjective fun v => congrArg (fun T => T v) hLR⟩
  have hfac : fderiv ℝ (Φ_inv ∘ D.disc.extMap) q₀ =
      (fderiv ℝ (Φ_inv ∘ ch.symm) (ch y₀)).comp (fderiv ℝ (ch ∘ D.disc.extMap) q₀) := by
    have hev : (Φ_inv ∘ D.disc.extMap) =ᶠ[𝓝 q₀] ((Φ_inv ∘ ch.symm) ∘ (ch ∘ D.disc.extMap)) := by
      filter_upwards [D.disc.contMDiff_extMap.continuous.continuousAt.eventually
        (ch.open_source.mem_nhds hy₀_src)] with q hqs
      change Φ_inv (D.disc.extMap q) = Φ_inv (ch.symm (ch (D.disc.extMap q)))
      rw [ch.left_inv hqs]
    rw [hev.fderiv_eq]
    exact ((h1_cd.differentiableAt (by simp)).hasFDerivAt.comp q₀
      (hD_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hbij : Function.Bijective (fderiv ℝ (Φ_inv ∘ D.disc.extMap) q₀) := by
    rw [hfac]; exact hinv_bij.comp hreg
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective _ hbij)).ne_zero

end RawCapLinearAlgebra

/-! ## Section 3 — `D_o`-Free, Orientation-Free, Collar-Inverse-Free Single-Index Builder -/

section RawBodyClearBuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} {N_sep : OG.κ → Set M}

/-- **Minimal Raw Body-Clear Level-4 Cap (`SwarmL4RawBodyClearCap`)**:
Requires **NO** model outlet disk `D_o`, **NO** explicit collar inverse chart `(U_col, V_col, Φ_inv)`,
**NO** `0 < det A` orientation sign (automatically oriented by `flipV` + `l4BodyPush_flipV_preserves_kinkAdj_col0`!),
**NO** annular `θ₀` map, **NO** `discSelfInterSignSum = 0` kink balance, and **NO** collar-germ isotopy! -/
structure SwarmL4RawBodyClearCap
    {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) (t : T.tower.Terminal) where
  b_t : FramedDiskBoundary M OG.obstacleWExt
  D : SmoothCap4D b_t
  dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1
  transverse : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D D.disc u = discCoreMap4D D.disc v →
    IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v
  no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
    discCoreMap4D D.disc u = discCoreMap4D D.disc v →
    discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w
  openCore_avoid_ownBase : ∀ u : Euc2, ‖u‖ < 1 →
    discCoreMap4D D.disc u ∉ T.Φ '' (T.tower.support ∪ T.L)
  openCore_avoid_ownCollar : ∀ u : Euc2, ‖u‖ < 1 →
    discCoreMap4D D.disc u ∉ T.collar.collarMap '' outerCollarClosedHalf
  reg_zero : Function.Bijective
    (fderiv ℝ (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (0, 0))) ∘ D.disc.extMap)
      (euc2ProdToEuc4 (0, 0)))
  d₀ : ℝ
  R₀ : ℝ
  hd₀_pos : 0 < d₀
  hd₀_lt1 : d₀ < 1
  hR₀_gt1 : 1 < R₀
  core_match : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ →
    D.disc.extMap (euc2ProdToEuc4 (u, 0)) =
      (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0))
  collar_reg : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ →
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ D.disc.extMap)
        (euc2ProdToEuc4 (u, 0)))
  /-- Vanishing kink-adjusted boundary winding (`w(D) - 2 s_D k(D) = 0`), stated against ANY local
  left-inverse germ of the terminal boundary chart (independent of the choice of inverse AND
  invariant under `D ↦ D.flipV`!). -/
  zero_kinkAdj_winding :
    ∃ (V_inv : Set M) (Φ_inv : M → Euc4) (α : ℝ → ℝ),
      IsOpen V_inv ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_inv ∧
      (∀ᶠ q in 𝓝ˢ (complexTwoToEuc4CLE_A8 '' attachingCircle),
        (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q ∈ V_inv ∧
        Φ_inv ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q) ∧
      ContDiff ℝ ∞ α ∧ (∀ s : ℝ, α (s + 2 * Real.pi) = α s) ∧
      ∀ s : ℝ,
        let u : Euc2 := WithLp.toLp 2 ![Real.cos s, Real.sin s]
        let N : ℤ := 2 * (frameOrientSign4D P.orient D.disc.extMap * (-discSelfInterSignSum P.orient D.disc))
        let A_adj := (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
          (l4Disk_complexMulCLM ((OAIBridge.circlePow N
            (radialDirection (complexToEuc2CLE_A8.symm u))).val))
        Real.cos (α s) = A_adj (euc2BasisFun 0) 0 /
          Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2) ∧
        Real.sin (α s) = A_adj (euc2BasisFun 0) 1 /
          Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2)

/-- **Automatic Raw-Cap Upgrade to `SwarmL4SinglePreOutletCap` (`l4BodyPush_singlePreOutletCap_of_rawCap`)**:
Constructs the local collar inverse chart via `l4DualElim_rerooted_local_collar_chart`, proves
`det A ≠ 0` via `l4BodyPush_normalBlock_det_ne_zero_of_coreMatch`, aligns `0 < det A` via
`D` or `D.flipV`, transfers the `2π`-periodic angle lift `α` across BOTH the inverse germ change
AND any `flipV` sign flip (`l4BodyPush_flipV_preserves_kinkAdj_col0`), and builds a literal
`SwarmL4SinglePreOutletCap T t` preserving `discCoreMap4D` and `range core` identically! -/
theorem l4BodyPush_singlePreOutletCap_of_rawCap
    {k : OG.κ} {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {t : T.tower.Terminal}
    (R : SwarmL4RawBodyClearCap T t) :
    ∃ C : SwarmL4SinglePreOutletCap T t,
      discCoreMap4D C.D.disc = discCoreMap4D R.D.disc ∧
      range C.D.disc.core = range R.D.disc.core := by
  classical
  let Φ_col : Euc4 → M := T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm
  obtain ⟨U_col, V_col, Φ_inv, d_c, R_c, ε_c, hUo, hVo, hdc0, hdc1, hRc1, hεc0,
      hann_c, hΦcd, hΦbij, hΦmaps, hΦinv_cd, hΦleft, hΦright⟩ :=
    l4DualElim_rerooted_local_collar_chart T t
  let d : ℝ := max d_c R.d₀
  let R_col : ℝ := min R_c R.R₀
  have hd_pos : 0 < d := lt_of_lt_of_le hdc0 (le_max_left _ _)
  have hd_lt1 : d < 1 := max_lt hdc1 R.hd₀_lt1
  have hR_gt1 : 1 < R_col := lt_min hRc1 R.hR₀_gt1
  have hann : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_col ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_c} ⊆ U_col := fun q hq =>
    hann_c ⟨lt_of_le_of_lt (le_max_left _ _) hq.1, lt_of_lt_of_le hq.2.1 (min_le_left _ _), hq.2.2⟩
  have hcm : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
      R.D.disc.extMap (euc2ProdToEuc4 (u, 0)) = Φ_col (euc2ProdToEuc4 (u, 0)) := fun u h1 h2 =>
    R.core_match u (lt_of_le_of_lt (le_max_right _ _) h1) (lt_of_lt_of_le h2 (min_le_right _ _))
  have hmaps_u : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col → R.D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col :=
    fun u h1 h2 => by
      rw [hcm u h1 h2]; exact hΦmaps (hann ⟨by simpa using h1, by simpa using h2, by simpa using hεc0⟩)
  have hDet_ne : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
      LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ R.D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap ≠ 0 :=
    fun u h1 h2 =>
      l4BodyPush_normalBlock_det_ne_zero_of_coreMatch R.D hUo hVo hεc0 hann hΦcd hΦmaps hΦinv_cd
        hΦleft hΦright hcm h1 h2
        (R.collar_reg u (lt_of_le_of_lt (le_max_right _ _) h1) (lt_of_lt_of_le h2 (min_le_right _ _)))
  -- Unpack `R.zero_kinkAdj_winding` and transfer `fderiv` from its local inverse `Φ_inv₀` to `Φ_inv`!
  obtain ⟨V_inv₀, Φ_inv₀, α, hV0_o, hΦ0_cd, hΦ0_germ, hα_cd, hα_per, hα_eq⟩ := R.zero_kinkAdj_winding
  have hfd_agree (u : Euc2) (hu1 : ‖u‖ = 1) :
      fderiv ℝ (Φ_inv ∘ R.D.disc.extMap) (euc2ProdToEuc4 (u, 0)) =
        fderiv ℝ (Φ_inv₀ ∘ R.D.disc.extMap) (euc2ProdToEuc4 (u, 0)) := by
    let q₀ : Euc4 := euc2ProdToEuc4 (u, 0)
    have hq₀_att : q₀ ∈ complexTwoToEuc4CLE_A8 '' attachingCircle :=
      ⟨complexTwoToEuc4CLE_A8.symm q₀, by
        rw [attachingCircle_iff]; simp [q₀, complexToEuc2CLE_A8_symm_norm, hu1],
        complexTwoToEuc4CLE_A8.apply_symm_apply q₀⟩
    have hq₀_U : q₀ ∈ U_col := hann ⟨by simpa [q₀, hu1] using hd_lt1, by simpa [q₀, hu1] using hR_gt1, by simpa [q₀] using hεc0⟩
    have hinv_eq_y : Φ_inv =ᶠ[𝓝 (Φ_col q₀)] Φ_inv₀ := by
      have hg_q := eventually_nhdsSet_iff_forall.mp hΦ0_germ q₀ hq₀_att
      have hcont_inv : ContinuousAt Φ_inv (Φ_col q₀) :=
        (hΦinv_cd.contMDiffAt (hVo.mem_nhds (hΦmaps hq₀_U))).continuousAt
      have hinv_q : Φ_inv (Φ_col q₀) = q₀ := hΦleft q₀ hq₀_U
      filter_upwards [hVo.mem_nhds (hΦmaps hq₀_U),
        hcont_inv.eventually (hinv_q.symm ▸ hg_q)] with y hyV hyG
      have hr : Φ_col (Φ_inv y) = y := hΦright y hyV
      exact hyG.2.symm.trans (congrArg Φ_inv₀ hr)
    have hDm : R.D.disc.extMap q₀ = Φ_col q₀ := hcm u (hu1 ▸ hd_lt1) (hu1 ▸ hR_gt1)
    have hev_q : (Φ_inv ∘ R.D.disc.extMap) =ᶠ[𝓝 q₀] (Φ_inv₀ ∘ R.D.disc.extMap) :=
      hinv_eq_y.comp_tendsto (by rw [← hDm]; exact R.D.disc.contMDiff_extMap.continuous.continuousAt)
    exact hev_q.fderiv_eq
  -- Decide orientation sign at `euc2BasisFun 0`: either `R.D` or `R.D.flipV` has `0 < det A` on all of `Ann`!
  have hDetSign :
      (∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
        0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ R.D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap) ∨
      (∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
        0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ R.D.flipV.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap) := by
    -- Use `hDet_ne` and continuity on the path-connected annulus `{d < ‖u‖ < R_col}`:
    let Ann : Set Euc2 := {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R_col}
    let detFn : Euc2 → ℝ := fun u =>
      LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ R.D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap
    have hWH_o : IsOpen (R.D.disc.extMap ⁻¹' V_col) := hVo.preimage R.D.disc.contMDiff_extMap.continuous
    have hH_cd : ContDiffOn ℝ ∞ (Φ_inv ∘ R.D.disc.extMap) (R.D.disc.extMap ⁻¹' V_col) :=
      contMDiffOn_iff_contDiffOn.mp (hΦinv_cd.comp R.D.disc.contMDiff_extMap.contMDiffOn fun _ h => h)
    have hAnn_WH : ∀ u ∈ Ann, euc2ProdToEuc4 (u, 0) ∈ R.D.disc.extMap ⁻¹' V_col :=
      fun u hu => hmaps_u u hu.1 hu.2
    have hNB_cd := l4Disk_contDiffOn_normalBlock_fderiv hWH_o hH_cd hAnn_WH
    have hdet_cont : ContinuousOn detFn Ann := by
      have hcomp (i j : Fin 2) : ContinuousOn (fun u : Euc2 =>
          normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ R.D.disc.extMap) (euc2ProdToEuc4 (u, 0))) (euc2BasisFun i) j) Ann :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
          (hNB_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, trivial⟩)
      refine (((hcomp 0 0).mul (hcomp 1 1)).sub ((hcomp 0 1).mul (hcomp 1 0))).congr fun u _ => ?_
      change LinearMap.det _ = _
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, euc2BasisFun, EuclideanSpace.basisFun_apply]; ring
    have hAnn_conn : IsPreconnected Ann := by
      refine IsConnected.isPreconnected (IsPathConnected.isConnected ⟨euc2BasisFun 0,
        ⟨by simp [euc2BasisFun, hd_lt1], by simp [euc2BasisFun, hR_gt1]⟩, fun y hy => ?_⟩)
      let z_y : ℂ := complexToEuc2CLE_A8.symm y
      have hzy_norm : ‖z_y‖ = ‖y‖ := complexToEuc2CLE_A8_symm_norm y
      let φ : ℝ := Complex.arg z_y
      let path : unitInterval → Euc2 := fun s =>
        complexToEuc2CLE_A8 (((1 + (s : ℝ) * (‖y‖ - 1) : ℝ) : ℂ) *
          Complex.exp ((((s : ℝ) * φ : ℝ) : ℂ) * Complex.I))
      refine ⟨⟨⟨path, by fun_prop⟩, by simp [path, complexToEuc2CLE_A8_one], ?_⟩, fun s => ?_⟩
      · dsimp only [path]
        simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]
        rw [← hzy_norm, Complex.norm_mul_exp_arg_mul_I z_y]
        exact complexToEuc2CLE_A8.apply_symm_apply y
      · have hs0 : 0 ≤ (s : ℝ) := s.2.1; have hs1 : (s : ℝ) ≤ 1 := s.2.2
        have hy1 : d < ‖y‖ := hy.1; have hy2 : ‖y‖ < R_col := hy.2
        have hn1 : d < 1 + (s : ℝ) * (‖y‖ - 1) := by
          rcases hs0.eq_or_lt with h0 | hpos
          · rw [← h0]; linarith
          · nlinarith
        have hn2 : 1 + (s : ℝ) * (‖y‖ - 1) < R_col := by
          rcases hs0.eq_or_lt with h0 | hpos
          · rw [← h0]; linarith
          · nlinarith
        have hnp : ‖path s‖ = 1 + (s : ℝ) * (‖y‖ - 1) := by
          dsimp only [path]
          rw [complexToEuc2CLE_A8_norm, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨hnp ▸ hn1, hnp ▸ hn2⟩
    have he0 : euc2BasisFun 0 ∈ Ann := ⟨by simp [euc2BasisFun, hd_lt1], by simp [euc2BasisFun, hR_gt1]⟩
    have himg := hAnn_conn.image detFn hdet_cont
    by_cases hpos0 : 0 < detFn (euc2BasisFun 0)
    · left; intro u h1 h2; by_contra hle; push Not at hle
      obtain ⟨v, hv, hv0⟩ := himg.Icc_subset (mem_image_of_mem _ ⟨h1, h2⟩) (mem_image_of_mem _ he0)
        ⟨(lt_of_le_of_ne hle (hDet_ne u h1 h2)).le, hpos0.le⟩
      exact hDet_ne v hv.1 hv.2 hv0
    · right; intro u h1 h2
      have hneg_u : detFn u < 0 := by
        have hneg0 : detFn (euc2BasisFun 0) < 0 := lt_of_le_of_ne (not_lt.mp hpos0) (hDet_ne _ he0.1 he0.2)
        by_contra hge; push Not at hge
        obtain ⟨v, hv, hv0⟩ := himg.Icc_subset (mem_image_of_mem _ he0) (mem_image_of_mem _ ⟨h1, h2⟩)
          ⟨hneg0.le, (lt_of_le_of_ne hge (Ne.symm (hDet_ne u h1 h2))).le⟩
        exact hDet_ne v hv.1 hv.2 hv0
      have hH_diff : DifferentiableAt ℝ (Φ_inv ∘ R.D.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
        (hH_cd.contDiffAt (hWH_o.mem_nhds (hmaps_u u h1 h2))).differentiableAt (by simp)
      have hEq0 : flipV4 (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by simp [flipV4, flipV2_zero]
      have hA' : normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ R.D.flipV.disc.extMap) (euc2ProdToEuc4 (u, 0))) =
          (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ R.D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp flipV2CLM := by
        have hfd : fderiv ℝ (Φ_inv ∘ R.D.flipV.disc.extMap) (euc2ProdToEuc4 (u, 0)) =
            (fderiv ℝ (Φ_inv ∘ R.D.disc.extMap) (euc2ProdToEuc4 (u, 0))).comp flipV4CLM := by
          have hdg : DifferentiableAt ℝ (Φ_inv ∘ R.D.disc.extMap) (flipV4CLM (euc2ProdToEuc4 (u, 0))) := by
            change DifferentiableAt ℝ _ (flipV4 (euc2ProdToEuc4 (u, 0)))
            rw [hEq0]; exact hH_diff
          have hc := (hdg.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0)) flipV4CLM.hasFDerivAt).fderiv
          change fderiv ℝ ((Φ_inv ∘ R.D.disc.extMap) ∘ flipV4CLM) (euc2ProdToEuc4 (u, 0)) = _
          rwa [show flipV4CLM (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) from hEq0] at hc
        ext w i
        change (euc4ToEuc2Prod ((fderiv ℝ (Φ_inv ∘ R.D.flipV.disc.extMap) (euc2ProdToEuc4 (u, 0)))
          (euc2ProdToEuc4 (0, w)))).2 i =
          (euc4ToEuc2Prod ((fderiv ℝ (Φ_inv ∘ R.D.disc.extMap) (euc2ProdToEuc4 (u, 0)))
            (euc2ProdToEuc4 (0, flipV2CLM w)))).2 i
        rw [hfd, ContinuousLinearMap.comp_apply]
        have hfl : flipV4CLM (euc2ProdToEuc4 (0, w)) = euc2ProdToEuc4 (0, flipV2CLM w) := by
          change flipV4 (euc2ProdToEuc4 (0, w)) = euc2ProdToEuc4 (0, flipV2 w); simp [flipV4]
        rw [hfl]
      have hdet_fl2 : LinearMap.det flipV2CLM.toLinearMap = -1 := by
        rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis flipV2CLM.toLinearMap,
          Matrix.det_fin_two]
        simp [LinearMap.toMatrix_apply, flipV2CLM, flipV2, EuclideanSpace.basisFun_apply]
      rw [hA']
      change 0 < LinearMap.det (LinearMap.comp _ flipV2CLM.toLinearMap)
      rw [LinearMap.det_comp, hdet_fl2]
      linarith
  have hunit_norm (s : ℝ) : ‖(WithLp.toLp 2 ![Real.cos s, Real.sin s] : Euc2)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  rcases hDetSign with hAllPos | hFlipPos
  · exact l4SingleSeal_singlePreOutletCap_of_zeroWinding R.D
      R.dp_open R.transverse R.no_triple R.openCore_avoid_ownBase R.openCore_avoid_ownCollar
      hUo hVo hd_pos hd_lt1 hR_gt1 hεc0 hann hΦcd hΦbij hΦmaps hΦinv_cd hΦleft hΦright
      hcm hAllPos ⟨α, hα_cd, hα_per, fun s => by
        dsimp only
        rw [hfd_agree _ (hunit_norm s)]
        exact hα_eq s⟩
  · have hCoreFlip : discCoreMap4D R.D.flipV.disc = discCoreMap4D R.D.disc := by
      funext u
      change R.D.disc.extMap (flipV4 (euc2ProdToEuc4 (u, 0))) = R.D.disc.extMap (euc2ProdToEuc4 (u, 0))
      simp [flipV4, flipV2_zero]
    have hRngFlip : range R.D.flipV.disc.core = range R.D.disc.core := by
      ext y; constructor
      · rintro ⟨u, rfl⟩
        exact ⟨u, by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hCoreFlip]⟩
      · rintro ⟨u, rfl⟩
        exact ⟨u, by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hCoreFlip]⟩
    obtain ⟨C, hCmap, hCrng⟩ :=
      l4SingleSeal_singlePreOutletCap_of_zeroWinding R.D.flipV
        (by simpa [hCoreFlip] using R.dp_open)
        (by simpa [hCoreFlip] using R.transverse)
        (by simpa [hCoreFlip] using R.no_triple)
        (by simpa [hCoreFlip] using R.openCore_avoid_ownBase)
        (by simpa [hCoreFlip] using R.openCore_avoid_ownCollar)
        hUo hVo hd_pos hd_lt1 hR_gt1 hεc0 hann hΦcd hΦbij hΦmaps hΦinv_cd hΦleft hΦright
        (fun u h1 h2 => by
          have := congrFun hCoreFlip u
          change R.D.flipV.disc.extMap (euc2ProdToEuc4 (u, 0)) = R.D.disc.extMap (euc2ProdToEuc4 (u, 0)) at this
          rw [this]; exact hcm u h1 h2)
        hFlipPos
        ⟨α, hα_cd, hα_per, fun s => by
          let u : Euc2 := WithLp.toLp 2 ![Real.cos s, Real.sin s]
          have hu1 : ‖u‖ = 1 := hunit_norm s
          have hinv := l4BodyPush_flipV_preserves_kinkAdj_col0 P.orient R.D R.reg_zero hVo hΦinv_cd
            (hmaps_u u (hu1 ▸ hd_lt1) (hu1 ▸ hR_gt1))
          dsimp only [ContinuousLinearMap.comp_apply] at hinv ⊢
          rw [hinv, hfd_agree u hu1]
          exact hα_eq s⟩
    exact ⟨C, hCmap.trans hCoreFlip, hCrng.trans hRngFlip⟩

/-- **Single-Index Pre-Carrier from Raw Body-Clear Caps (`l4BodyPush_singleIndex_preCarrier_of_rawCaps`)**:
Combines `W : SwarmActualRerootedThreeLevelWithOutlets_ST` (carrying our unconditional embedded
framed `.second` teardrop outlet disks `W.D_o`) with raw body-clear caps `caps t` to produce a
literal `SwarmL4SingleIndexPreCarrierOn W.T ε_T` with identical `preCarrier`! -/
theorem l4BodyPush_singleIndex_preCarrier_of_rawCaps
    {ε_T : ControlRadius} {k : OG.κ}
    (W : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
    (caps : ∀ t : W.T.tower.Terminal, SwarmL4RawBodyClearCap W.T t)
    (hPair : Pairwise fun t₁ t₂ =>
      Disjoint (discCoreMap4D (caps t₁).D.disc '' OpenD2)
        (discCoreMap4D (caps t₂).D.disc '' OpenD2))
    (hSmall : HasControlDiameter r ε_T
      (l4CrossBaseCarrier W.T ∪ ⋃ t : W.T.tower.Terminal, range (caps t).D.disc.core)) :
    ∃ S : SwarmL4SingleIndexPreCarrierOn W.T ε_T,
      (∀ t, discCoreMap4D (S.cap t).D.disc = discCoreMap4D (caps t).D.disc) ∧
      (∀ t, range (S.cap t).D.disc.core = range (caps t).D.disc.core) ∧
      (SwarmL4SingleIndexPreCarrier.mk W.T S).preCarrier =
        l4CrossBaseCarrier W.T ∪ ⋃ t : W.T.tower.Terminal, range (caps t).D.disc.core := by
  classical
  choose C hCmap hCrng using fun t => l4BodyPush_singlePreOutletCap_of_rawCap (caps t)
  have hUn : (⋃ t : W.T.tower.Terminal, range (C t).D.disc.core) =
      ⋃ t : W.T.tower.Terminal, range (caps t).D.disc.core := iUnion_congr hCrng
  let S : SwarmL4SingleIndexPreCarrierOn W.T ε_T :=
    { D_o := W.D_o, D_diffeo := W.D_diffeo, D_germ := W.D_germ,
      D_avoid := W.D_avoid, D_pair := W.D_pair, cap := C,
      core_pair := fun t₁ t₂ hne => by dsimp only; rw [hCmap t₁, hCmap t₂]; exact hPair hne,
      small := hUn ▸ hSmall }
  exact ⟨S, hCmap, hCrng, by unfold SwarmL4SingleIndexPreCarrier.preCarrier; dsimp [S]; rw [hUn]⟩

/-- **Flagship Single-Index Body-Clear `SwarmRouteBLevel4Only_ST` Builder
(`l4BodyPush_singleIndex_level4Only_of_rawCaps`)**:
Given `W : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k`, raw body/collar-clear
zero-kink-adjusted-winding caps `caps`, and ANY open room `Ω_int ⊆ OG.obstacleWExtᶜ` containing
the base chart and raw cores (NOT required to contain `range W.T.collar.collarMap` at `OG.b_W k`!),
runs kink balancing (`l4Disk_balance_selfInter_by_kinks`) + collar blending
(`l4Disk_outletDisk_of_balanced_angleLift`) via `l4Cross_build_level4Only_of_singleIndex` to produce
a **literal `F : SwarmRouteBLevel4Only_ST W.T Ω_int`** with
`Ω_int ∪ range W.T.collar.collarMap ⊆ N₀ k ∪ OG.obstacleWExtᶜ`! -/
theorem l4BodyPush_singleIndex_level4Only_of_rawCaps
    {ε_T : ControlRadius} {k : OG.κ}
    (W : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
    (caps : ∀ t : W.T.tower.Terminal, SwarmL4RawBodyClearCap W.T t)
    (hPair : Pairwise fun t₁ t₂ =>
      Disjoint (discCoreMap4D (caps t₁).D.disc '' OpenD2)
        (discCoreMap4D (caps t₂).D.disc '' OpenD2))
    (hSmall : HasControlDiameter r ε_T
      (l4CrossBaseCarrier W.T ∪ ⋃ t : W.T.tower.Terminal, range (caps t).D.disc.core))
    {Ω_int : Set M} (hΩo : IsOpen Ω_int) (hΩ_obs : Ω_int ⊆ OG.obstacleWExtᶜ)
    (hSub : W.T.Φ '' (W.T.tower.support ∪ W.T.L) ∪
      ⋃ t : W.T.tower.Terminal, range (caps t).D.disc.core ⊆ Ω_int) :
    ∃ F : SwarmRouteBLevel4Only_ST W.T Ω_int,
      F.toUniv.carrier ⊆ Ω_int ∪ range W.T.collar.collarMap ∧
      Ω_int ∪ range W.T.collar.collarMap ⊆ N₀ k ∪ OG.obstacleWExtᶜ := by
  obtain ⟨S_on, _, hCrng, _⟩ := l4BodyPush_singleIndex_preCarrier_of_rawCaps W caps hPair hSmall
  let S : SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k := ⟨W.T, S_on⟩
  have hCC : S.chartAndCores ⊆ Ω_int := by
    unfold SwarmL4SingleIndexPreCarrier.chartAndCores; dsimp only [S]
    rwa [iUnion_congr hCrng]
  obtain ⟨F, hFsub⟩ := l4Cross_build_level4Only_of_singleIndex S hΩo hCC
  exact ⟨F, hFsub, union_subset (hΩ_obs.trans subset_union_right) (W.T.collar_sub.trans subset_union_left)⟩

/-- **Twisted Single-Index `SwarmRouteBLevel4Only_ST` Builder
(`l4BodyPush_exists_singleIndex_level4Only_twisted`)**:
First twists `W` via any Stage-3 normal-gauge family `h` fixing base spheres and `.first` circles
(`l4BodyPush_twist_preserves_outletDisks`), then applies `l4BodyPush_singleIndex_level4Only_of_rawCaps`
to raw caps attached to the twisted chart `W_tw`! -/
theorem l4BodyPush_exists_singleIndex_level4Only_twisted
    {ε_T : ControlRadius} {k : OG.κ}
    (W : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
    (h : ∀ o₁ o₂, (W.r₃ o₁ o₂).surface.sites.ambientSurface → unitCircle)
    (hsm : ∀ o₁ o₂ v, SmoothAt (h o₁ o₂) v)
    (hbase : ∀ o₁ o₂, ∀ v ∈ (W.r₃ o₁ o₂).surface.sites.sphereChartSource,
      h o₁ o₂ =ᶠ[𝓝 ((W.r₃ o₁ o₂).surface.sites.sphereInclusion v)] (fun _ => 1))
    (hfirst : ∀ o₁ o₂, ∀ p ∈ (W.r₃ o₁ o₂).surface.sites.sites, ∀ x,
      h o₁ o₂ =ᶠ[𝓝 ((W.r₃ o₁ o₂).surface.sites.generatingCircle p .first x)] (fun _ => 1))
    (hCaps : ∀ W_tw : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k,
      W_tw.T.tower = W.T.tower → W_tw.T.L = W.T.L →
      l4CrossBaseCarrier W_tw.T = l4CrossBaseCarrier W.T →
      (∀ o₁ o₂ (hh : Continuous (h o₁ o₂)) (p : (W.r₃ o₁ o₂).surface.sites.sites),
        (W_tw.T.Φ ∘ ((W.r₃ o₁ o₂).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
          (W.T.Φ ∘ (W.r₃ o₁ o₂).surface.chart ∘ swarmNormalGauge (h o₁ o₂) hh ∘
            (W.r₃ o₁ o₂).surface.sites.outletChart p.1 .second 1)) →
      ∃ caps : ∀ t : W_tw.T.tower.Terminal, SwarmL4RawBodyClearCap W_tw.T t,
        Pairwise (fun t₁ t₂ => Disjoint (discCoreMap4D (caps t₁).D.disc '' OpenD2)
          (discCoreMap4D (caps t₂).D.disc '' OpenD2)) ∧
        HasControlDiameter r ε_T
          (l4CrossBaseCarrier W_tw.T ∪ ⋃ t, range (caps t).D.disc.core)) :
    ∃ (W_tw : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
      (Ω_int : Set M) (F : SwarmRouteBLevel4Only_ST W_tw.T Ω_int),
      IsOpen Ω_int ∧
      l4CrossBaseCarrier W_tw.T = l4CrossBaseCarrier W.T ∧
      F.toUniv.carrier ⊆ Ω_int ∪ range W_tw.T.collar.collarMap ∧
      Ω_int ∪ range W_tw.T.collar.collarMap ⊆ N₀ k ∪ OG.obstacleWExtᶜ := by
  obtain ⟨W_tw, hTw, hL, _, _, _, _, _, _, hBaseEq, hOut⟩ :=
    l4BodyPush_twist_preserves_outletDisks W h hsm hbase hfirst
  obtain ⟨caps, hPair, hSmall⟩ := hCaps W_tw hTw hL hBaseEq hOut
  have hSub_obs : W_tw.T.Φ '' (W_tw.T.tower.support ∪ W_tw.T.L) ∪
      ⋃ t : W_tw.T.tower.Terminal, range (caps t).D.disc.core ⊆ OG.obstacleWExtᶜ :=
    union_subset
      ((image_mono W_tw.T.base_sub).trans (W_tw.T.image_sub.trans inter_subset_right))
      (iUnion_subset fun t _ hx ho =>
        disjoint_left.mp (caps t).D.disc.disjoint_K ((caps t).D.disc.range_core_subset hx) ho)
  obtain ⟨F, hFsub, hAll⟩ :=
    l4BodyPush_singleIndex_level4Only_of_rawCaps W_tw caps hPair hSmall
      OG.isClosed_obstacleWExt.isOpen_compl Subset.rfl hSub_obs
  exact ⟨W_tw, OG.obstacleWExtᶜ, F, OG.isClosed_obstacleWExt.isOpen_compl, hBaseEq, hFsub, hAll⟩

/-! ## Section 4 — 100% Unconditional Embedded-Cap Theorems & Single-Index Kit -/

/-- **100% UNCONDITIONAL Single-Index `SwarmRouteBLevel4Only_ST` When Stage-2 Caps Are Embedded
(`l4BodyPush_exists_singleIndex_level4Only_of_embeddedCaps`)**:
Whenever every Stage-2 core cap `E.cap k i` is embedded (`InjOn (discCoreMap4D _) ClosedD2`),
`W.T.tower.Terminal` is empty, yielding a literal `SwarmRouteBLevel4Only_ST W.T Ω_int` inside
`interior (N_sep k) ∩ OG.obstacleWExtᶜ` with **ZERO** unproved seams! -/
theorem l4BodyPush_exists_singleIndex_level4Only_of_embeddedCaps
    {ε_T : ControlRadius}
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (hδ_le : ∀ t, δ_out t ≤ ε_T t)
    (k : OG.κ)
    (hEmb : ∀ i : Height2CapIndex (G_W k), Set.InjOn (discCoreMap4D (E.cap k i).disc) ClosedD2) :
    ∃ (W : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
      (Ω_int : Set M) (F : SwarmRouteBLevel4Only_ST W.T Ω_int),
      IsOpen Ω_int ∧
      IsEmpty W.T.tower.Terminal ∧
      HasControlDiameter r ε_T (l4CrossBaseCarrier W.T) ∧
      F.toUniv.carrier ⊆ Ω_int ∪ range W.T.collar.collarMap ∧
      Ω_int ∪ range W.T.collar.collarMap ⊆ N₀ k ∪ OG.obstacleWExtᶜ := by
  obtain ⟨W, _, hEmpty_fn⟩ :=
    l4BodyPush_exists_actual_rerooted_threeLevel_with_outletDisks E hGW hGW_int hN₀_disj hPair k
  have hEmp : IsEmpty W.T.tower.Terminal := hEmpty_fn hEmb
  let _ : IsEmpty W.T.tower.Terminal := hEmp
  have hBase_small : HasControlDiameter r ε_T (l4CrossBaseCarrier W.T) :=
    fun x hx y hy =>
      lt_of_lt_of_le (E.N_sep_small k x (l4CrossBaseCarrier_subset_N_sep (E.N_sep_sup k) W.T hx)
        y (l4CrossBaseCarrier_subset_N_sep (E.N_sep_sup k) W.T hy)) (hδ_le (r x))
  have hUn_empty : (⋃ t : W.T.tower.Terminal, range (IsEmpty.elim hEmp t : SwarmL4RawBodyClearCap W.T t).D.disc.core) = ∅ :=
    iUnion_of_empty _
  let Ω_int : Set M := interior (N_sep k) ∩ OG.obstacleWExtᶜ
  obtain ⟨F, hFsub, hAll⟩ :=
    l4BodyPush_singleIndex_level4Only_of_rawCaps (ε_T := ε_T) W (fun t => IsEmpty.elim hEmp t)
      (fun t => IsEmpty.elim hEmp t)
      (by rwa [hUn_empty, union_empty])
      (isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl) inter_subset_right
      (union_subset ((image_mono W.T.base_sub).trans W.T.image_sub) (by rw [hUn_empty]; exact empty_subset _))
  exact ⟨W, Ω_int, F, isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl,
    hEmp, hBase_small, hFsub, hAll⟩

/-- **100% UNCONDITIONAL Global `P1BSeparatedGeometricTowerAssemblyV3_v2` Conclusion When All
Stage-2 Caps Are Embedded (`l4BodyPush_p1b_tower_v2_of_embeddedCaps`)**! -/
theorem l4BodyPush_p1b_tower_v2_of_embeddedCaps
    {ε_int : ControlRadius}
    (hδ_le : ∀ t, δ_out t ≤ chainControlRadius ε_int 3 (by omega) t)
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hNlf : LocallyFinite N₀)
    (hBody_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (hEmb : ∀ k (i : Height2CapIndex (G_W k)),
      Set.InjOn (discCoreMap4D (E.cap k i).disc) ClosedD2) :
    ∃ A : OG.κ → Set M,
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
      (∀ k, HasControlDiameter r ε_int (A k)) ∧
      ∃ C : OG.κ → OAIInwardTowerChart M,
        (∀ k, (C k).V ⊆ A k) ∧
        (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
          ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k))) := by
  let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
  obtain ⟨W, _, _, _, _, _, _, hBasePair, hBaseNsep, hEmpty_fn⟩ :=
    l4BodyPush_exists_pairwiseDisjoint_rerootedThreeLevel_with_outletDisks
      E hGW_sub hGW_int hN₀_disj hBody_pw hPair
  let S (k : OG.κ) : SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k :=
    let hEmp : IsEmpty (W k).T.tower.Terminal := hEmpty_fn k (hEmb k)
    ⟨(W k).T,
      { D_o := (W k).D_o, D_diffeo := (W k).D_diffeo, D_germ := (W k).D_germ,
        D_avoid := (W k).D_avoid, D_pair := (W k).D_pair,
        cap := fun t => IsEmpty.elim hEmp t,
        core_pair := fun t => IsEmpty.elim hEmp t,
        small := by
          have : (⋃ t : (W k).T.tower.Terminal,
              range (IsEmpty.elim hEmp t : SwarmL4SinglePreOutletCap (W k).T t).D.disc.core) = ∅ :=
            Set.iUnion_eq_empty.mpr fun t => hEmp.elim t
          rw [this, union_empty]
          exact fun x hx y hy =>
            lt_of_lt_of_le (E.N_sep_small k x (hBaseNsep k hx) y (hBaseNsep k hy)) (hδ_le (r x)) }⟩
  have hPreEq (k : OG.κ) : (S k).preCarrier = l4CrossBaseCarrier (W k).T := by
    have hEmp : IsEmpty (W k).T.tower.Terminal := hEmpty_fn k (hEmb k)
    unfold SwarmL4SingleIndexPreCarrier.preCarrier
    have : (⋃ t : (S k).T.tower.Terminal, range ((S k).data.cap t).D.disc.core) = ∅ :=
      Set.iUnion_eq_empty.mpr fun t => hEmp.elim t
    rw [this, union_empty]
  exact l4Cross_seamRelative_rooms_and_assembly hGW_sub hNlf S
    (fun k l hkl => by dsimp only; rw [hPreEq k, hPreEq l]; exact hBasePair hkl)

/-- **Unconditional Single-Index Frontier #5 Kit (`l4BodyPush_unconditional_singleIndex_kit`)**:
Bundles ALL unconditional geometric ingredients constructed in this lane directly from the frozen
V2 handoff inputs:
1. Pairwise-disjoint rerooted 3-level charts `W k : SwarmActualRerootedThreeLevelWithOutlets_ST`
   with embedded framed `.second` teardrop outlet disks `D_o` inside pairwise-disjoint open rooms `U_base k`,
2. For every `k` and every `N : ℕ`, a balanced closed Stage-1 dual sphere `S_bal` + `N` pairwise
   boundary-disjoint parallel dual latitude slices avoiding `OG.obstacleWExt`, foreign bodies, and all `E.cap`,
3. For every `k`, initial smooth relative self-transverse Level-4 caps `D_0 t` controlled at `ε_out`! -/
theorem l4BodyPush_unconditional_singleIndex_kit
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hNlf : LocallyFinite N₀)
    (hOther : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (ε_out : ControlRadius)
    (hδ : ∀ t, δ_out t ≤ chainControlRadius (chainControlRadius ε_out 3 (by omega)) 3 (by omega) t)
    (hη : ∀ t, η_fill t ≤ chainControlRadius (chainControlRadius ε_out 3 (by omega)) 3 (by omega) t) :
    ∃ (W : ∀ k : OG.κ, SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
      (U_base : OG.κ → Set M),
      (∀ k, IsOpen (U_base k)) ∧
      (∀ k, (W k).T.Φ '' (W k).T.W ⊆ U_base k) ∧
      Pairwise (fun k l => Disjoint (U_base k) (U_base l)) ∧
      Pairwise (fun k l => Disjoint (l4CrossBaseCarrier (W k).T) (l4CrossBaseCarrier (W l).T)) ∧
      (∀ (_ : OG.κ) (N : ℕ),
        ∃ (b_bal : FramedDiskBoundary M OG.obstacleWExt) (C_bal : SmoothCap4D b_bal)
          (S_bal : C(SphereS2, M))
          (b_s : Fin N → FramedDiskBoundary M OG.obstacleWExt)
          (C_s : ∀ i : Fin N, SmoothCap4D (b_s i)),
          discSelfInterSignSum P.orient C_bal.disc = 0 ∧
          Disjoint (range S_bal) OG.obstacleWExt ∧
          (∀ i, range (C_s i).disc.framing ⊆ range C_bal.disc.framing) ∧
          Pairwise (fun i j : Fin N => Disjoint (range (b_s i).map) (range (b_s j).map))) ∧
      (∀ k : OG.κ,
        ∃ (b : (W k).T.tower.Terminal → FramedDiskBoundary M OG.obstacleWExt)
          (D : ∀ t : (W k).T.tower.Terminal, SmoothCap4D (b t)),
          HasControlDiameter r ε_out
            (l4CrossBaseCarrier (W k).T ∪ ⋃ t, range (D t).disc.framing) ∧
          (∀ t₁ t₂, t₁ ≠ t₂ →
            Disjoint (range (D t₁).disc.core)
              ((W k).T.Φ '' ((W k).T.tower.terminalBoundary t₂).support))) := by
  obtain ⟨W, U_base, hUo, hΦU, _, _, hUpw, hBasePw, _, _⟩ :=
    l4BodyPush_exists_pairwiseDisjoint_rerootedThreeLevel_with_outletDisks
      E hGW hGW_int hN₀_disj hBody_pw hPair
  refine ⟨W, U_base, hUo, hΦU, hUpw, hBasePw, fun k N => ?_, fun k => ?_⟩
  · obtain ⟨_, _, b_bal, C_bal, S_bal, b_s, C_s, hSum, _, _, _, hObs, _, _, _, hSubF, hBpw⟩ :=
      l4DualElim_balanced_dual_N_slices E hGW hNlf hOther k N isOpen_univ isClosed_empty
        (subset_univ _) (disjoint_empty _)
    exact ⟨b_bal, C_bal, S_bal, b_s, C_s, hSum, hObs, hSubF, hBpw⟩
  · obtain ⟨b, D, _, _, _, _, _, hCtrl, _, _, _, hDisj⟩ :=
      l4DualElim_initial_relative_caps_of_rerooted E k (W k).T ε_out hδ hη
    exact ⟨b, D, hCtrl, hDisj⟩

end RawBodyClearBuilder

/-! ## Section 5 — Minimal Raw-Cap Seam & Frontier #5 Reductions -/

section Frontier5Reductions

/-- **Minimal Raw Body-Clear Level-4 Caps Seam (`SwarmL4RawBodyClearCapsSeam`)**:
Quantified ONLY over our unconditionally constructed pairwise-disjoint rerooted 3-level charts
`W k : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k` (and optionally allowing each `W k`
to be Stage-3 normal-gauge twisted into `W_tw k` with `l4CrossBaseCarrier W_tw.T = l4CrossBaseCarrier W.T`),
requiring ONLY pairwise-disjoint `ε_T`-controlled raw body/collar-clear caps `SwarmL4RawBodyClearCap`!

Eliminates ALL of:
- model `.second` outlet disks `D_o` (now **unconditionally discharged** by `RerootedOutlets4D`!),
- collar inverse charts `(U_col, V_col, Φ_inv)` (discharged by `l4DualElim_rerooted_local_collar_chart`),
- normal-block invertibility `det A ≠ 0` (discharged by `l4BodyPush_normalBlock_det_ne_zero_of_coreMatch`),
- orientation alignment `0 < det A` (discharged by `flipV` + `l4BodyPush_flipV_preserves_kinkAdj_col0`),
- annular angle lift `θ₀` (discharged by `l4SingleSeal_singlePreOutletCap_of_zeroWinding`),
- kink balancing `discSelfInterSignSum = 0` (`l4Disk_balance_selfInter_by_kinks`),
- collar-germ blending (`l4Disk_outletDisk_of_balanced_angleLift`),
- separated model/manifold rooms `U_mod`, `V_t`, `Ω` (`l4Cross_seamRelative_rooms_and_assembly`),
- the uninhabitable opaque-`Z_prot` hypothesis (refuted by AGY #37 & #40). -/
def SwarmL4RawBodyClearCapsSeam : Prop :=
  ∀ (ε : ControlRadius),
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M)
      (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (range (OG.outerCollar k₂).collarMap))
      (_hBody_pw : Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet)
      (Q : P1BGeometricHandoffV3 OG N₀ G_W)
      (_hNlf : LocallyFinite N₀)
      (N_sep : OG.κ → Set M)
      (E : V3BalancedCoreCaps_v2 Q N_sep)
      (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
      (W : ∀ k : OG.κ, SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
      (U_base : OG.κ → Set M)
      (_hUbo : ∀ k, IsOpen (U_base k))
      (_hUb_pw : Pairwise fun k l => Disjoint (U_base k) (U_base l))
      (_hBase_sub : ∀ k, l4CrossBaseCarrier (W k).T ⊆ U_base k ∩ N_sep k),
      ∃ (W_tw : ∀ k : OG.κ, SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
        (caps : ∀ k (t : (W_tw k).T.tower.Terminal), SwarmL4RawBodyClearCap (W_tw k).T t),
        (∀ k, l4CrossBaseCarrier (W_tw k).T = l4CrossBaseCarrier (W k).T) ∧
        (∀ k, Pairwise fun t₁ t₂ =>
          Disjoint (discCoreMap4D (caps k t₁).D.disc '' OpenD2)
            (discCoreMap4D (caps k t₂).D.disc '' OpenD2)) ∧
        (∀ k, HasControlDiameter r ε_T
          (l4CrossBaseCarrier (W_tw k).T ∪ ⋃ t, range (caps k t).D.disc.core)) ∧
        Pairwise fun k l =>
          Disjoint
            (l4CrossBaseCarrier (W_tw k).T ∪ ⋃ t, range (caps k t).D.disc.core)
            (l4CrossBaseCarrier (W_tw l).T ∪ ⋃ t, range (caps l t).D.disc.core)

/-- **Flagship Frontier #5 Reduction (`l4BodyPush_p1b_tower_v2_of_rawCaps`)**:
Chains `l4BodyPush_exists_pairwiseDisjoint_rerootedThreeLevel_with_outletDisks`,
`l4BodyPush_singleIndex_preCarrier_of_rawCaps`, and `l4Cross_seamRelative_rooms_and_assembly`
directly into literal frozen **`P1BSeparatedGeometricTowerAssemblyV3_v2`**! -/
theorem l4BodyPush_p1b_tower_v2_of_rawCaps
    (hSeam : SwarmL4RawBodyClearCapsSeam) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ hlf _
    _ _ _ _ _ _ _ _ N_sep E hPair _
  obtain ⟨W, U_base, hUbo, _, _, hBaseU, hUb_pw, _, hBaseNsep, _⟩ :=
    l4BodyPush_exists_pairwiseDisjoint_rerootedThreeLevel_with_outletDisks
      E hGW_sub hGW_int hN₀_disj hBody_pw hPair
  obtain ⟨W_tw, caps, _, hWithin, hSmall, hCross⟩ :=
    hSeam ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
      hCapBody_cross hInner_GW Q hlf N_sep E hPair W U_base hUbo hUb_pw
      (fun k => subset_inter (hBaseU k) (hBaseNsep k))
  choose S_on _ _ hPreEq using fun k =>
    l4BodyPush_singleIndex_preCarrier_of_rawCaps (W_tw k) (caps k) (hWithin k) (hSmall k)
  exact l4Cross_seamRelative_rooms_and_assembly hGW_sub hlf
    (fun k => SwarmL4SingleIndexPreCarrier.mk (W_tw k).T (S_on k))
    (fun k l hkl => by dsimp only; rw [hPreEq k, hPreEq l]; exact hCross hkl)

/-- **Frontier #4 + Raw Body-Clear Caps Seam → Exact Frozen `hP1B_v3` (`l4BodyPush_hP1B_v3_of_rawCaps`)**! -/
theorem l4BodyPush_hP1B_v3_of_rawCaps
    (hSep : P1BHeight2CoreCapSeparationV3_v2)
    (hSeam : SwarmL4RawBodyClearCapsSeam) :
    hP1B_v3 :=
  hP1B_v3_of_separatedGeometricTowerAssembly_v2 hSep
    (l4BodyPush_p1b_tower_v2_of_rawCaps hSeam)

/-- Compatibility bridge: AGY #40's repaired finite-2D-obstacle seam (`SwarmL4Finite2DObstacleSeam`)
discharges literal frozen `P1BSeparatedGeometricTowerAssemblyV3_v2`. -/
theorem l4BodyPush_p1b_tower_v2_of_finite2DObstacle
    (hFinite : SwarmL4Finite2DObstacleSeam) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 :=
  l4SingleSeal_p1b_tower_v2_of_finite2DObstacle hFinite

/-- Compatibility bridge: AGY #37's repaired structured height-raising seam
(`SwarmL4HeightRaiseStructuredSeam`) discharges literal frozen `P1BSeparatedGeometricTowerAssemblyV3_v2`. -/
theorem l4BodyPush_p1b_tower_v2_of_heightRaiseStructured
    (hHR : SwarmL4HeightRaiseStructuredSeam) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 :=
  swarm_l4HeightRaise_p1b_tower_v2_of_seam hHR

end Frontier5Reductions

#print axioms l4BodyPush_swarmNormalGauge_rotates_collarRadial
#print axioms l4BodyPush_flipV_preserves_kinkAdj_col0
#print axioms l4BodyPush_normalBlock_det_ne_zero_of_coreMatch
#print axioms l4BodyPush_singlePreOutletCap_of_rawCap
#print axioms l4BodyPush_singleIndex_preCarrier_of_rawCaps
#print axioms l4BodyPush_singleIndex_level4Only_of_rawCaps
#print axioms l4BodyPush_exists_singleIndex_level4Only_twisted
#print axioms l4BodyPush_exists_singleIndex_level4Only_of_embeddedCaps
#print axioms l4BodyPush_p1b_tower_v2_of_embeddedCaps
#print axioms l4BodyPush_unconditional_singleIndex_kit
#print axioms l4BodyPush_p1b_tower_v2_of_rawCaps
#print axioms l4BodyPush_hP1B_v3_of_rawCaps

end Poincare4DModern.Core
