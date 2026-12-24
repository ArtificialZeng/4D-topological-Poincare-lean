import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.AnnularFramedSphere4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step12_Morse23HandlebodyToRegular5D
import Submission.P4D.Poincare4DModern.Outer.ControlledHandleTrading5D
import Submission.P4D.Poincare4DModern.DiffTop.MorseSurgery

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1 (Part B) — Annular Smooth Framed 2-Spheres (`AnnularCInfFramedSphere`),
Automatic `LocalC1TransversePairData`, and Standard Smooth 5D 2/3-Handle Models (`StdHandle23`/`StdHandle32`)

This module provides the exact differential-topological interface between wall-trapped 5D Morse
handle layers and `Regular23HandleCobordism5D` / `LocalC1TransversePairData` (without requiring
belt or attaching 2-spheres to be nullhomotopic in `M_mid`!), using ONLY standard logical
foundations (`propext`, `Classical.choice`, `Quot.sound`):

1. **Part 1 — `AnnularCInfFramedSphere M K` & `mkLocalC1TransversePairData_of_annularSpheres`**:
   - Defines `AnnularCInfFramedSphere M K`: a `FramedImmersedSphere M K` equipped with an extension
     `extMap : Euc 3 × Euc 2 → M` that is **`ContMDiffOn ∞`** on the open punctured neighborhood
     `({x : Euc 3 | x ≠ 0} ×ˢ Set.univ)` of `SphereS2 × ClosedD2`!
   - Unlike `CInfFramedSphere` (whose global `Euc 3 × Euc 2 → M` smoothness forces `[core] = 0 ∈ π₂(M)`),
     `AnnularCInfFramedSphere` exists unconditionally for **EVERY** smooth framed embedded 2-sphere
     in **EVERY** smooth 4-manifold `M` (including non-nullhomotopic belt/attaching 2-spheres in
     `S² × S²` and `ℝ⁴ # (S² × S²)`!).
   - Proves `CInfFramedSphere.toAnnular`, `AnnularCInfFramedSphere.isSmooth2DTrace_parallelPushoff`,
     `AnnularCInfFramedSphere.isSmooth2DTrace_core`, `AnnularCInfFramedSphere.compDiffeo`,
     radial smooth extension `annularExtOfLocal`, and
     **`mkLocalC1TransversePairData_of_annularSpheres`** directly discharging `LocalC1TransversePairData R`!

2. **Part 2 — Standard Smooth 5D Morse 2-Handle & 3-Handle Models (`StdHandle23`, `StdHandle32`)**:
   - Defines `StdHandle23 ε = {p : Euc 2 × Euc 3 | -ε ≤ morseModel 2 3 p ∧ ‖p.2‖² ≤ ε}` and
     its exact upside-down dual `StdHandle32 ε = {p : Euc 3 × Euc 2 | ‖p.1‖² ≤ ε ∧ morseModel 3 2 p ≤ ε}`.
   - Proves explicit cap-aligned homeomorphisms `stdHandle23HomeoModelH2Cap : StdHandle23 ε ≃ₜ ModelH2`
     and `stdHandle32HomeoModelH3Cap : StdHandle32 ε ≃ₜ ModelH3` whose belt/attaching boundary maps
     are **LITERALLY LINEAR**:
     `(X, Y) ↦ (√(2ε) • X, √ε • Y)` on `ModelBelt2` and `(X, Y) ↦ (√ε • X, √(2ε) • Y)` on `ModelAttach3`!
   - Proves exact `stdHandle23HomeoAdded : StdHandle23 ε ≃ₜ handleAddedRegion 2 3 ε` and
     `stdHandle32HomeoAdded : StdHandle32 ε ≃ₜ handleAddedRegion 3 2 ε`.
   - Proves exact closed-form hyperbolic flow projection from `{‖v‖² = ε}` onto the constant level
     `{morseModel 2 3 = c_hi}` (`c_hi > 0`) with explicit `C^∞` regularity and bijective differential
     at EVERY `θ ∈ SphereS2`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function unitInterval
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — `AnnularCInfFramedSphere` & Automatic `LocalC1TransversePairData` -/

section AnnularFramedSphere4D

private def euc4ProdCLEAnn : Euc4 ≃L[ℝ] (Euc 2 × Euc 2) :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun a b => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
     map_smul' := fun c a => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) } :
    Euc4 ≃ₗ[ℝ] (Euc 2 × Euc 2)).toContinuousLinearEquiv

private def continuousLinearEquiv_of_injective_finDim_ann
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (L : E →L[ℝ] F) (hinj : Function.Injective L) :
    E ≃L[ℝ] F :=
  (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩).toContinuousLinearEquiv

set_option maxHeartbeats 800000 in
/-- **Automatic `LocalC1TransversePairData` from `AnnularCInfFramedSphere`s**:
Exact annular generalization of `mkLocalC1TransversePairData_of_cinfSpheres`!
Given ANY `R : Regular23HandleCobordism5D` whose radius-2 tubes `loTube` and `hiTube` arise from
`AnnularCInfFramedSphere M_mid ∅`s with bijective framing differentials and transverse core
intersections at `p i`, unconditionally builds a literal **`LocalC1TransversePairData R`** with
ZERO nullhomotopy assumption on `M_mid`! -/
def mkLocalC1TransversePairData_of_annularSpheres
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (beltAnn : ι → AnnularCInfFramedSphere M_mid ∅)
    (attAnn : κ → AnnularCInfFramedSphere M_mid ∅)
    (cS : ι → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (cT : κ → ℝ) (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hloTube_eq : ∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (beltAnn i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (hhiTube_eq : ∀ (j : κ) (θ : unitSphere 3) (v : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, v) = (attAnn j).framing (θ, ⟨cT j • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hv : ‖v.1‖ ≤ 2 := mem_closedBall_zero_iff.mp v.2
        nlinarith only [hv, hcT_pos j, hcT_le j]⟩))
    (perm : ι ≃ κ)
    (p : ι → M_mid) (θ_S θ_T : ι → unitSphere 3)
    (hp_S : ∀ i, (beltAnn i).core (θ_S i) = p i)
    (hp_T : ∀ i, (attAnn (perm i)).core (θ_T i) = p i)
    (hbelt_bij : ∀ i, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (p i) ∘ annularLocalFramedMap4D (beltAnn i) (θ_S i))
        (euc2ProdToEuc4 (sphereLocalCoord4D (θ_S i), (0 : Euc 2)))))
    (hatt_bij : ∀ i, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (p i) ∘ annularLocalFramedMap4D (attAnn (perm i)) (θ_T i))
        (euc2ProdToEuc4 (sphereLocalCoord4D (θ_T i), (0 : Euc 2)))))
    (hTrans : ∀ i, IsManifoldTransverseAt 4
      (annularLocalCoreMap4D (beltAnn i) (θ_S i))
      (annularLocalCoreMap4D (attAnn (perm i)) (θ_T i))
      (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i))) :
    LocalC1TransversePairData R := by
  classical
  have hbuild : ∀ i : ι,
      ∃ (ρ : ℝ) (Φ : (Euc 2 × Euc 2) → (Euc 2 × Euc 2))
        (L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2)) (A₀ : Euc 2 ≃L[ℝ] Euc 2),
        0 < ρ ∧ ∃ (hρ_le : ρ ≤ 1), Φ (0, 0) = (0, 0) ∧
        HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) ∧
        (∀ u, (L (u, 0)).1 = A₀ u) ∧
        (∀ (x y : Euc 2) (_hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ),
          ∃ h1 : ‖(Φ (x, y)).1‖ ≤ 2,
            R.loTube i (⟨(Φ (x, y)).1, mem_closedBall_zero_iff.mpr h1⟩,
              householder3Sphere northPoleU3 (θ_S i) (gnomonicN (Φ (x, y)).2)) =
            R.hiTube (perm i) (householder3Sphere southPoleU3 (θ_T i) (gnomonicS x),
              ⟨y, mem_closedBall_zero_iff.mpr (by linarith only [hy, hρ_le])⟩)) := by
    intro i
    let e := chartAt Euc4 (p i)
    let mapS : (Euc 2 × Euc 2) → M_mid := fun q =>
      (beltAnn i).extMap (householder3 northPoleU3 (θ_S i) (gnomonicN q.2).1, cS i • q.1)
    let mapT : (Euc 2 × Euc 2) → M_mid := fun q =>
      (attAnn (perm i)).extMap (householder3 southPoleU3 (θ_T i) (gnomonicS q.1).1, cT (perm i) • q.2)
    let gS : (Euc 2 × Euc 2) → Euc4 := e ∘ mapS
    let gT : (Euc 2 × Euc 2) → Euc4 := e ∘ mapT
    have hmapS0 : mapS (0, 0) = p i := by
      dsimp only [mapS]
      rw [gnomonicN_zero, householder3_apply_left northPoleU3 (θ_S i), smul_zero]
      exact ((beltAnn i).extMap_eq (θ_S i) ⟨0, mem_closedBall_self zero_le_one⟩).trans (hp_S i)
    have hmapT0 : mapT (0, 0) = p i := by
      dsimp only [mapT]
      rw [gnomonicS_zero, householder3_apply_left southPoleU3 (θ_T i), smul_zero]
      exact ((attAnn (perm i)).extMap_eq (θ_T i) ⟨0, mem_closedBall_self zero_le_one⟩).trans (hp_T i)
    let ψS : (Euc 2 × Euc 2) → Euc4 := fun q => euc2ProdToEuc4 (gnomonicToStereoN (θ_S i) q.2, cS i • q.1)
    let ψT : (Euc 2 × Euc 2) → Euc4 := fun q => euc2ProdToEuc4 (gnomonicToStereoS (θ_T i) q.1, cT (perm i) • q.2)
    have hψS0 : ψS (0, 0) = euc2ProdToEuc4 (sphereLocalCoord4D (θ_S i), (0 : Euc 2)) := by
      dsimp only [ψS]; rw [smul_zero, gnomonicToStereoN_zero (θ_S i)]
    have hψT0 : ψT (0, 0) = euc2ProdToEuc4 (sphereLocalCoord4D (θ_T i), (0 : Euc 2)) := by
      dsimp only [ψT]; rw [smul_zero, gnomonicToStereoS_zero (θ_T i)]
    have hψS_cd : ContDiffAt ℝ ∞ ψS (0, 0) :=
      euc4ProdCLEAnn.symm.contDiff.contDiffAt.comp (0, 0)
        ((ContDiffAt.comp (g := gnomonicToStereoN (θ_S i)) (f := fun q : Euc 2 × Euc 2 => q.2) (0, 0)
          (contDiffAt_gnomonicToStereoN_zero (θ_S i)) contDiffAt_snd).prodMk
          (((cS i) • ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).contDiff.contDiffAt))
    have hψT_cd : ContDiffAt ℝ ∞ ψT (0, 0) :=
      euc4ProdCLEAnn.symm.contDiff.contDiffAt.comp (0, 0)
        ((ContDiffAt.comp (g := gnomonicToStereoS (θ_T i)) (f := fun q : Euc 2 × Euc 2 => q.1) (0, 0)
          (contDiffAt_gnomonicToStereoS_zero (θ_T i)) contDiffAt_fst).prodMk
          (((cT (perm i)) • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).contDiff.contDiffAt))
    have hgS_ev : gS =ᶠ[𝓝 (0, 0)] ((e ∘ annularLocalFramedMap4D (beltAnn i) (θ_S i)) ∘ ψS) := by
      have hev := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoN (θ_S i)).comp_tendsto
        (continuous_snd.continuousAt (x := ((0 : Euc 2), (0 : Euc 2))))
      filter_upwards [hev] with q hq
      dsimp only [Function.comp_def] at hq
      simp only [Function.comp_def, gS, mapS, annularLocalFramedMap4D, ψS, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hq]
    have hgT_ev : gT =ᶠ[𝓝 (0, 0)] ((e ∘ annularLocalFramedMap4D (attAnn (perm i)) (θ_T i)) ∘ ψT) := by
      have hev := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoS (θ_T i)).comp_tendsto
        (continuous_fst.continuousAt (x := ((0 : Euc 2), (0 : Euc 2))))
      filter_upwards [hev] with q hq
      dsimp only [Function.comp_def] at hq
      simp only [Function.comp_def, gT, mapT, annularLocalFramedMap4D, ψT, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hq]
    have hfS_cd : ContDiffAt ℝ ∞ (e ∘ annularLocalFramedMap4D (beltAnn i) (θ_S i)) (ψS (0, 0)) := by
      rw [hψS0]; simpa [e, hp_S i] using contDiffAt_chart_annularLocalFramedMap4D (beltAnn i) (θ_S i)
    have hfT_cd : ContDiffAt ℝ ∞ (e ∘ annularLocalFramedMap4D (attAnn (perm i)) (θ_T i)) (ψT (0, 0)) := by
      rw [hψT0]; simpa [e, hp_T i] using contDiffAt_chart_annularLocalFramedMap4D (attAnn (perm i)) (θ_T i)
    have hgS_cd : ContDiffAt ℝ ∞ gS (0, 0) :=
      (hfS_cd.comp (0, 0) hψS_cd).congr_of_eventuallyEq hgS_ev
    have hgT_cd : ContDiffAt ℝ ∞ gT (0, 0) :=
      (hfT_cd.comp (0, 0) hψT_cd).congr_of_eventuallyEq hgT_ev
    have hψS_fderiv : HasFDerivAt ψS
        (euc4ProdCLEAnn.symm.toContinuousLinearMap.comp
          (((fderiv ℝ (gnomonicToStereoN (θ_S i)) 0).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))).prod
            ((cS i) • ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)))) (0, 0) :=
      euc4ProdCLEAnn.symm.toContinuousLinearMap.hasFDerivAt.comp (0, 0)
        ((HasFDerivAt.comp (g := gnomonicToStereoN (θ_S i)) (f := fun q : Euc 2 × Euc 2 => q.2) (0, 0)
          ((contDiffAt_gnomonicToStereoN_zero (θ_S i)).differentiableAt (by simp)).hasFDerivAt
          (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).hasFDerivAt).prodMk
          ((cS i) • ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).hasFDerivAt)
    have hψT_fderiv : HasFDerivAt ψT
        (euc4ProdCLEAnn.symm.toContinuousLinearMap.comp
          (((fderiv ℝ (gnomonicToStereoS (θ_T i)) 0).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))).prod
            ((cT (perm i)) • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)))) (0, 0) :=
      euc4ProdCLEAnn.symm.toContinuousLinearMap.hasFDerivAt.comp (0, 0)
        ((HasFDerivAt.comp (g := gnomonicToStereoS (θ_T i)) (f := fun q : Euc 2 × Euc 2 => q.1) (0, 0)
          ((contDiffAt_gnomonicToStereoS_zero (θ_T i)).differentiableAt (by simp)).hasFDerivAt
          (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).hasFDerivAt).prodMk
          ((cT (perm i)) • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).hasFDerivAt)
    have hψS_bij : Function.Bijective (fderiv ℝ ψS (0, 0)) := by
      rw [hψS_fderiv.fderiv]
      have hτ := bijective_fderiv_gnomonicToStereoN_zero (θ_S i)
      have hinj : Function.Injective (euc4ProdCLEAnn.symm.toContinuousLinearMap.comp
          (((fderiv ℝ (gnomonicToStereoN (θ_S i)) 0).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))).prod
            ((cS i) • ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)))) := by
        intro q₁ q₂ hEq
        have hpair := euc4ProdCLEAnn.symm.injective hEq
        exact Prod.ext
          (smul_right_injective (Euc 2) (hcS_pos i).ne' (congrArg Prod.snd hpair))
          (hτ.1 (congrArg Prod.fst hpair))
      have hdim : Module.finrank ℝ (Euc 2 × Euc 2) = Module.finrank ℝ Euc4 := by
        rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    have hψT_bij : Function.Bijective (fderiv ℝ ψT (0, 0)) := by
      rw [hψT_fderiv.fderiv]
      have hτ := bijective_fderiv_gnomonicToStereoS_zero (θ_T i)
      have hinj : Function.Injective (euc4ProdCLEAnn.symm.toContinuousLinearMap.comp
          (((fderiv ℝ (gnomonicToStereoS (θ_T i)) 0).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))).prod
            ((cT (perm i)) • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)))) := by
        intro q₁ q₂ hEq
        have hpair := euc4ProdCLEAnn.symm.injective hEq
        exact Prod.ext
          (hτ.1 (congrArg Prod.fst hpair))
          (smul_right_injective (Euc 2) (hcT_pos (perm i)).ne' (congrArg Prod.snd hpair))
      have hdim : Module.finrank ℝ (Euc 2 × Euc 2) = Module.finrank ℝ Euc4 := by
        rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    have hgS_bij : Function.Bijective (fderiv ℝ gS (0, 0)) := by
      rw [hgS_ev.fderiv_eq, fderiv_comp (0, 0) (hfS_cd.differentiableAt (by simp)) (hψS_cd.differentiableAt (by simp))]
      have hfS_bij : Function.Bijective (fderiv ℝ (e ∘ annularLocalFramedMap4D (beltAnn i) (θ_S i)) (ψS (0, 0))) := by
        rw [hψS0]; exact hbelt_bij i
      exact hfS_bij.comp hψS_bij
    have hgT_bij : Function.Bijective (fderiv ℝ gT (0, 0)) := by
      rw [hgT_ev.fderiv_eq, fderiv_comp (0, 0) (hfT_cd.differentiableAt (by simp)) (hψT_cd.differentiableAt (by simp))]
      have hfT_bij : Function.Bijective (fderiv ℝ (e ∘ annularLocalFramedMap4D (attAnn (perm i)) (θ_T i)) (ψT (0, 0))) := by
        rw [hψT0]; exact hatt_bij i
      exact hfT_bij.comp hψT_bij
    let DS : (Euc 2 × Euc 2) ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ gS (0, 0)).toLinearMap hgS_bij).toContinuousLinearEquiv
    let DT : (Euc 2 × Euc 2) ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ gT (0, 0)).toLinearMap hgT_bij).toContinuousLinearEquiv
    have hgS_strict : HasStrictFDerivAt gS (DS : (Euc 2 × Euc 2) →L[ℝ] Euc4) (0, 0) :=
      hgS_cd.hasStrictFDerivAt_fderiv (by simp)
    have hgT_strict : HasStrictFDerivAt gT (DT : (Euc 2 × Euc 2) →L[ℝ] Euc4) (0, 0) :=
      hgT_cd.hasStrictFDerivAt_fderiv (by simp)
    let locS := hgS_strict.toOpenPartialHomeomorph gS
    let Φ : (Euc 2 × Euc 2) → (Euc 2 × Euc 2) := fun q => locS.symm (gT q)
    let L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2) := DT.trans DS.symm
    have hgEq0 : gT (0, 0) = gS (0, 0) := by
      change e (mapT (0, 0)) = e (mapS (0, 0)); rw [hmapS0, hmapT0]
    have hΦ0 : Φ (0, 0) = (0, 0) := by
      dsimp only [Φ]; rw [hgEq0]; exact locS.left_inv hgS_strict.mem_toOpenPartialHomeomorph_source
    have hΦ_strict : HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) :=
      (by rw [hgEq0]; exact hgS_strict.to_localInverse : HasStrictFDerivAt locS.symm
        (DS.symm : Euc4 →L[ℝ] (Euc 2 × Euc 2)) (gT (0, 0))).comp (0, 0) hgT_strict
    let inl2 : Euc 2 →L[ℝ] (Euc 2 × Euc 2) := ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)
    let inr2 : Euc 2 →L[ℝ] (Euc 2 × Euc 2) := ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)
    let A0_clm : Euc 2 →L[ℝ] Euc 2 :=
      (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp ((L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)).comp inl2)
    have hrange_S : LinearMap.range ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2).toLinearMap =
        LinearMap.range (fderiv ℝ (e ∘ annularLocalCoreMap4D (beltAnn i) (θ_S i))
          (sphereLocalCoord4D (θ_S i))).toLinearMap := by
      have hsub_eq : ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2) =
          (fderiv ℝ (e ∘ annularLocalCoreMap4D (beltAnn i) (θ_S i)) (sphereLocalCoord4D (θ_S i))).comp
            (fderiv ℝ (gnomonicToStereoN (θ_S i)) 0) := by
        have hcomp1 : HasFDerivAt (fun v : Euc 2 => gS (0, v))
            ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2) 0 :=
          hgS_strict.hasFDerivAt.comp 0 inr2.hasFDerivAt
        have hcomp2 : (fun v : Euc 2 => gS (0, v)) =ᶠ[𝓝 0]
            ((e ∘ annularLocalCoreMap4D (beltAnn i) (θ_S i)) ∘ gnomonicToStereoN (θ_S i)) := by
          have hev := hgS_ev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
          filter_upwards [hev] with v hv
          simpa [ψS, annularLocalFramedMap4D, annularLocalCoreMap4D] using hv
        have hcd_core : DifferentiableAt ℝ (e ∘ annularLocalCoreMap4D (beltAnn i) (θ_S i))
            (sphereLocalCoord4D (θ_S i)) := by
          have hcore_eq : e ∘ annularLocalCoreMap4D (beltAnn i) (θ_S i) =
              (e ∘ annularLocalFramedMap4D (beltAnn i) (θ_S i)) ∘
                (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2))) := by
            funext u; simp only [Function.comp_def, annularLocalCoreMap4D, annularLocalFramedMap4D,
              euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hcore_eq]
          have h1 : DifferentiableAt ℝ (e ∘ annularLocalFramedMap4D (beltAnn i) (θ_S i))
              (euc2ProdToEuc4 (sphereLocalCoord4D (θ_S i), (0 : Euc 2))) := by
            rw [← hψS0]; exact hfS_cd.differentiableAt (by simp)
          exact h1.comp (sphereLocalCoord4D (θ_S i))
            (euc4ProdCLEAnn.symm.differentiableAt.comp (sphereLocalCoord4D (θ_S i))
              (differentiableAt_id.prodMk (differentiableAt_const (0 : Euc 2))))
        rw [← hcomp1.fderiv, hcomp2.fderiv_eq,
          fderiv_comp 0 (by rw [gnomonicToStereoN_zero (θ_S i)]; exact hcd_core)
            ((contDiffAt_gnomonicToStereoN_zero (θ_S i)).differentiableAt (by simp)),
          gnomonicToStereoN_zero (θ_S i)]
      rw [hsub_eq]
      have hsurj := (bijective_fderiv_gnomonicToStereoN_zero (θ_S i)).2
      ext w; constructor
      · rintro ⟨v, rfl⟩; exact ⟨fderiv ℝ (gnomonicToStereoN (θ_S i)) 0 v, rfl⟩
      · rintro ⟨u, rfl⟩; obtain ⟨v, rfl⟩ := hsurj u; exact ⟨v, rfl⟩
    have hrange_T : LinearMap.range ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2).toLinearMap =
        LinearMap.range (fderiv ℝ (e ∘ annularLocalCoreMap4D (attAnn (perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_T i))).toLinearMap := by
      have hsub_eq : ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2) =
          (fderiv ℝ (e ∘ annularLocalCoreMap4D (attAnn (perm i)) (θ_T i)) (sphereLocalCoord4D (θ_T i))).comp
            (fderiv ℝ (gnomonicToStereoS (θ_T i)) 0) := by
        have hcomp1 : HasFDerivAt (fun u : Euc 2 => gT (u, 0))
            ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2) 0 :=
          HasFDerivAt.comp (g := gT) (f := fun u : Euc 2 => (u, (0 : Euc 2))) 0
            hgT_strict.hasFDerivAt inl2.hasFDerivAt
        have hcomp2 : (fun u : Euc 2 => gT (u, 0)) =ᶠ[𝓝 0]
            ((e ∘ annularLocalCoreMap4D (attAnn (perm i)) (θ_T i)) ∘ gnomonicToStereoS (θ_T i)) := by
          have hev := hgT_ev.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
          filter_upwards [hev] with u hu
          simpa [ψT, annularLocalFramedMap4D, annularLocalCoreMap4D] using hu
        have hcd_core : DifferentiableAt ℝ (e ∘ annularLocalCoreMap4D (attAnn (perm i)) (θ_T i))
            (sphereLocalCoord4D (θ_T i)) := by
          have hcore_eq : e ∘ annularLocalCoreMap4D (attAnn (perm i)) (θ_T i) =
              (e ∘ annularLocalFramedMap4D (attAnn (perm i)) (θ_T i)) ∘
                (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2))) := by
            funext u; simp only [Function.comp_def, annularLocalCoreMap4D, annularLocalFramedMap4D,
              euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hcore_eq]
          have h1 : DifferentiableAt ℝ (e ∘ annularLocalFramedMap4D (attAnn (perm i)) (θ_T i))
              (euc2ProdToEuc4 (sphereLocalCoord4D (θ_T i), (0 : Euc 2))) := by
            rw [← hψT0]; exact hfT_cd.differentiableAt (by simp)
          exact h1.comp (sphereLocalCoord4D (θ_T i))
            (euc4ProdCLEAnn.symm.differentiableAt.comp (sphereLocalCoord4D (θ_T i))
              (differentiableAt_id.prodMk (differentiableAt_const (0 : Euc 2))))
        rw [← hcomp1.fderiv, hcomp2.fderiv_eq,
          fderiv_comp 0 (by rw [gnomonicToStereoS_zero (θ_T i)]; exact hcd_core)
            ((contDiffAt_gnomonicToStereoS_zero (θ_T i)).differentiableAt (by simp)),
          gnomonicToStereoS_zero (θ_T i)]
      rw [hsub_eq]
      have hsurj := (bijective_fderiv_gnomonicToStereoS_zero (θ_T i)).2
      ext w; constructor
      · rintro ⟨u, rfl⟩; exact ⟨fderiv ℝ (gnomonicToStereoS (θ_T i)) 0 u, rfl⟩
      · rintro ⟨u', rfl⟩; obtain ⟨u, rfl⟩ := hsurj u'; exact ⟨u, rfl⟩
    have hsup_top : LinearMap.range ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2).toLinearMap ⊔
        LinearMap.range ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2).toLinearMap = ⊤ := by
      rw [hrange_S, hrange_T]
      have hEq_pt : annularLocalCoreMap4D (beltAnn i) (θ_S i) (sphereLocalCoord4D (θ_S i)) =
          annularLocalCoreMap4D (attAnn (perm i)) (θ_T i) (sphereLocalCoord4D (θ_T i)) := by
        rw [annularLocalCoreMap4D_apply_coord (beltAnn i) (θ_S i),
          annularLocalCoreMap4D_apply_coord (attAnn (perm i)) (θ_T i), hp_S i, hp_T i]
      have ht := hTrans i hEq_pt
      rwa [annularLocalCoreMap4D_apply_coord (beltAnn i) (θ_S i), hp_S i] at ht
    have hinf_bot : LinearMap.range ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2).toLinearMap ⊓
        LinearMap.range ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2).toLinearMap = ⊥ := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2).toLinearMap)
        (LinearMap.range ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2).toLinearMap)
      rw [hsup_top, finrank_top, finrank_euclideanSpace_fin] at hadd
      have hleS : Module.finrank ℝ (LinearMap.range ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2).toLinearMap) ≤ 2 :=
        (LinearMap.finrank_range_le _).trans (by rw [finrank_euclideanSpace_fin])
      have hleT : Module.finrank ℝ (LinearMap.range ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2).toLinearMap) ≤ 2 :=
        (LinearMap.finrank_range_le _).trans (by rw [finrank_euclideanSpace_fin])
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hA0_inj : Function.Injective A0_clm := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have hLv : L (u, 0) = (0, (L (u, 0)).2) := Prod.ext hu rfl
      have hDT_eq_DS : DT (u, 0) = DS (0, (L (u, 0)).2) := by simpa [L] using congrArg DS hLv
      have hmem : DT (u, 0) ∈ LinearMap.range ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2).toLinearMap ⊓
          LinearMap.range ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2).toLinearMap :=
        ⟨⟨(L (u, 0)).2, hDT_eq_DS.symm⟩, ⟨u, rfl⟩⟩
      rw [hinf_bot, Submodule.mem_bot] at hmem
      exact congrArg Prod.fst (DT.injective (hmem.trans (map_zero DT).symm))
    let A₀ : Euc 2 ≃L[ℝ] Euc 2 := continuousLinearEquiv_of_injective_finDim_ann rfl A0_clm hA0_inj
    have hgT0_tgt : gT (0, 0) ∈ locS.target := by
      rw [hgEq0]; exact locS.map_source hgS_strict.mem_toOpenPartialHomeomorph_source
    have hmapS_cont : Continuous mapS :=
      (beltAnn i).contMDiffOn_extMap.continuousOn.comp_continuous
        (((householder3 northPoleU3 (θ_S i)).continuous.comp
          (continuous_subtype_val.comp (continuous_gnomonicN.comp continuous_snd))).prodMk
          (continuous_fst.const_smul (cS i)))
        (fun q => mem_annularSphereDomain_of_sphere (householder3Sphere northPoleU3 (θ_S i) (gnomonicN q.2)) _)
    have hmapT_cont : Continuous mapT :=
      (attAnn (perm i)).contMDiffOn_extMap.continuousOn.comp_continuous
        (((householder3 southPoleU3 (θ_T i)).continuous.comp
          (continuous_subtype_val.comp (continuous_gnomonicS.comp continuous_fst))).prodMk
          (continuous_snd.const_smul (cT (perm i))))
        (fun q => mem_annularSphereDomain_of_sphere (householder3Sphere southPoleU3 (θ_T i) (gnomonicS q.1)) _)
    have hev_all : ∀ᶠ q : Euc 2 × Euc 2 in 𝓝 (0, 0),
        gT q ∈ locS.target ∧ ‖(Φ q).1‖ ≤ 2 ∧ mapS (Φ q) ∈ e.source ∧ mapT q ∈ e.source := by
      have h1 : ∀ᶠ q in 𝓝 (0, 0), gT q ∈ locS.target :=
        hgT_strict.continuousAt.eventually (locS.open_target.mem_nhds hgT0_tgt)
      have h2 : ∀ᶠ q in 𝓝 (0, 0), ‖(Φ q).1‖ < 2 :=
        ((continuous_norm.comp continuous_fst).continuousAt.comp hΦ_strict.continuousAt).eventually
          (isOpen_Iio.mem_nhds (by change ‖(Φ (0, 0)).1‖ < 2; rw [hΦ0]; norm_num))
      have h3 : ∀ᶠ q in 𝓝 (0, 0), mapS (Φ q) ∈ e.source :=
        (hmapS_cont.continuousAt.comp hΦ_strict.continuousAt).eventually
          (e.open_source.mem_nhds (by change mapS (Φ (0, 0)) ∈ e.source; rw [hΦ0, hmapS0]; exact mem_chart_source Euc4 (p i)))
      have h4 : ∀ᶠ q in 𝓝 (0, 0), mapT q ∈ e.source :=
        hmapT_cont.continuousAt.eventually
          (e.open_source.mem_nhds (by rw [hmapT0]; exact mem_chart_source Euc4 (p i)))
      filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
      exact ⟨hq1, hq2.le, hq3, hq4⟩
    obtain ⟨δ_ev, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev_all
    let ρ : ℝ := min 1 (δ_ev / 2)
    have hρ_pos : 0 < ρ := lt_min one_pos (by positivity)
    have hρ_le : ρ ≤ 1 := min_le_left _ _
    refine ⟨ρ, Φ, L, A₀, hρ_pos, ⟨hρ_le, hΦ0, hΦ_strict, fun _ => rfl, ?_⟩⟩
    intro x y hx hy
    have hdist : dist (x, y) (0, 0) < δ_ev := by
      rw [show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right, Prod.norm_def]
      exact (max_le hx hy).trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith only [hδ_pos]))
    obtain ⟨hgt_tgt, hΦ1_le, hS_src, hT_src⟩ := hδ_ball hdist
    refine ⟨hΦ1_le, ?_⟩
    have hEq_M : mapS (Φ (x, y)) = mapT (x, y) := e.injOn hS_src hT_src (locS.right_inv hgt_tgt)
    rw [hloTube_eq i, hhiTube_eq (perm i)]
    have hS_ext : (beltAnn i).framing
        ((householder3Sphere northPoleU3 (θ_S i) (gnomonicN (Φ (x, y)).2) : SphereS2),
          ⟨cS i • (Φ (x, y)).1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
            nlinarith only [hΦ1_le, hcS_pos i, hcS_le i]⟩) = mapS (Φ (x, y)) :=
      ((beltAnn i).extMap_eq _ _).symm
    have hT_ext : (attAnn (perm i)).framing
        ((householder3Sphere southPoleU3 (θ_T i) (gnomonicS x) : SphereS2),
          ⟨cT (perm i) • y, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos (perm i))]
            have hy2 : ‖y‖ ≤ 2 := by linarith only [hy, hρ_le]
            nlinarith only [hy2, hcT_pos (perm i), hcT_le (perm i)]⟩) = mapT (x, y) :=
      ((attAnn (perm i)).extMap_eq _ _).symm
    exact hS_ext.trans (hEq_M.trans hT_ext.symm)
  choose ρ Φ L A₀ hρ_pos hrest using hbuild
  exact
    { perm := perm
      p := p
      θ_S := θ_S
      θ_T := θ_T
      hp_S := fun i => by
        rw [hloTube_eq i]
        have h0 : (⟨cS i • (0 : Euc 2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
            have hu : ‖(0 : Euc 2)‖ ≤ 2 := by simp
            nlinarith only [hu, hcS_pos i, hcS_le i]⟩ : ClosedD2) =
          ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (smul_zero _)
        rw [h0]; exact hp_S i
      hp_T := fun i => by
        rw [hhiTube_eq (perm i)]
        have h0 : (⟨cT (perm i) • (0 : Euc 2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos (perm i))]
            have hv : ‖(0 : Euc 2)‖ ≤ 2 := by simp
            nlinarith only [hv, hcT_pos (perm i), hcT_le (perm i)]⟩ : ClosedD2) =
          ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (smul_zero _)
        rw [h0]; exact hp_T i
      ρ := ρ
      hρ_pos := hρ_pos
      hρ_le := fun i => (hrest i).choose
      Φ := Φ
      hΦ0 := fun i => (hrest i).choose_spec.1
      L := L
      hΦ_strict := fun i => (hrest i).choose_spec.2.1
      A₀ := A₀
      hA₀ := fun i => (hrest i).choose_spec.2.2.1
      hΦ_compat := fun i x y hx hy => (hrest i).choose_spec.2.2.2 x y hx hy }

end AnnularFramedSphere4D

/-! ## Part 2 — Standard Smooth 5D Morse 2-Handle & 3-Handle Models (`StdHandle23`, `StdHandle32`) -/

section StandardSmoothHandleModels5D

/-- Standard smooth 5D 2-handle body `{p : Euc 2 × Euc 3 | -ε ≤ morseModel 2 3 p ∧ ‖p.2‖² ≤ ε}`:
its bottom attaching face sits at constant level `morseModel 2 3 = -ε`, its top belt face
`{‖p.2‖² = ε ∧ ‖p.1‖² ≤ 2ε}` is strictly transverse to `morseGradVec 2 5` and linearly
parametrized by `(√(2ε) • X, √ε • Y)` for `(X, Y) ∈ D² × S²`! -/
def StdHandle23 (ε : ℝ) : Set (Euc 2 × Euc 3) :=
  {p | -ε ≤ morseModel 2 3 p ∧ ‖p.2‖ ^ 2 ≤ ε}

/-- Standard upside-down smooth 5D 3-handle body `{p : Euc 3 × Euc 2 | ‖p.1‖² ≤ ε ∧ morseModel 3 2 p ≤ ε}`:
exact image of `StdHandle23 ε` under `upsideDown23Equiv32`, with bottom attaching face
`{‖p.1‖² = ε ∧ ‖p.2‖² ≤ 2ε}` linearly parametrized by `(√ε • X, √(2ε) • Y)` for `(X, Y) ∈ S² × D²`,
and top belt face at constant level `morseModel 3 2 = +ε`! -/
def StdHandle32 (ε : ℝ) : Set (Euc 3 × Euc 2) :=
  {p | ‖p.1‖ ^ 2 ≤ ε ∧ morseModel 3 2 p ≤ ε}

lemma isCompact_stdHandle23 {ε : ℝ} (hε : 0 < ε) : IsCompact (StdHandle23 ε) := by
  have hcl : IsClosed (StdHandle23 ε) :=
    (isClosed_le continuous_const (((continuous_norm.comp continuous_fst).pow 2).neg.add
      ((continuous_norm.comp continuous_snd).pow 2))).inter
      (isClosed_le ((continuous_norm.comp continuous_snd).pow 2) continuous_const)
  have hsub : StdHandle23 ε ⊆
      Metric.closedBall (0 : Euc 2) (Real.sqrt (2 * ε)) ×ˢ
        Metric.closedBall (0 : Euc 3) (Real.sqrt ε) := by
    rintro p ⟨hlo, hhi⟩
    have hu : ‖p.1‖ ^ 2 ≤ 2 * ε := by unfold morseModel at hlo; linarith
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : Real.sqrt (2 * ε) ^ 2 = 2 * ε := Real.sq_sqrt (by linarith)
      nlinarith [norm_nonneg p.1, Real.sqrt_nonneg (2 * ε)]
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
      nlinarith [norm_nonneg p.2, Real.sqrt_nonneg ε]
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset hcl hsub

lemma isCompact_stdHandle32 {ε : ℝ} (hε : 0 < ε) : IsCompact (StdHandle32 ε) := by
  have hEq : StdHandle32 ε = upsideDown23Equiv32 '' StdHandle23 ε := by
    ext ⟨u, v⟩
    simp only [StdHandle32, StdHandle23, mem_ofPred_eq, mem_image, upsideDown23Equiv32]
    constructor
    · rintro ⟨hu, hhi⟩
      refine ⟨(v, u), ⟨?_, hu⟩, rfl⟩
      unfold morseModel at hhi ⊢; linarith
    · rintro ⟨⟨a, b⟩, ⟨hlo, hb⟩, hEq⟩
      change (b, a) = (u, v) at hEq
      cases hEq
      refine ⟨hb, ?_⟩
      unfold morseModel at hlo ⊢; linarith
  rw [hEq]
  exact (isCompact_stdHandle23 hε).image upsideDown23Equiv32.continuous

lemma stdHandle23_hyperbolic_le {ε : ℝ} (hε : 0 < ε) {p : Euc 2 × Euc 3} (hp : p ∈ StdHandle23 ε) :
    ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 2 * ε ^ 2 ∧
    (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 = 2 * ε ^ 2 ↔ morseModel 2 3 p = -ε ∧ ‖p.2‖ ^ 2 = ε) := by
  have hlo : -ε ≤ -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := hp.1
  have hhi : ‖p.2‖ ^ 2 ≤ ε := hp.2
  have hu : ‖p.1‖ ^ 2 ≤ 2 * ε := by linarith
  refine ⟨by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖], ?_⟩
  constructor
  · intro hEq
    have hv_eq : ‖p.2‖ ^ 2 = ε := by
      by_contra hne
      have hlt : ‖p.2‖ ^ 2 < ε := lt_of_le_of_ne hhi hne
      nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    have hu_eq : ‖p.1‖ ^ 2 = 2 * ε := by nlinarith [hε]
    exact ⟨by unfold morseModel; linarith, hv_eq⟩
  · rintro ⟨hm, hv⟩
    unfold morseModel at hm
    have hu_eq : ‖p.1‖ ^ 2 = 2 * ε := by linarith
    rw [hu_eq, hv]; ring

/-- Explicit `C^∞` diffeomorphism `StdHandle23 ε ≃ₜ unitDisk 2 × unitDisk 3`. -/
def stdHandle23HomeoDisk {ε : ℝ} (hε : 0 < ε) :
    StdHandle23 ε ≃ₜ (unitDisk 2 × unitDisk 3) where
  toFun p :=
    (⟨(1 / Real.sqrt (‖p.1.2‖ ^ 2 + ε)) • p.1.1, by
      rw [unitDisk, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity)))]
      have hden : 0 < ‖p.1.2‖ ^ 2 + ε := by positivity
      have hsq : ‖p.1.1‖ ^ 2 ≤ Real.sqrt (‖p.1.2‖ ^ 2 + ε) ^ 2 := by
        rw [Real.sq_sqrt hden.le]
        have hlo : -ε ≤ -‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 := p.2.1
        linarith
      have hle : ‖p.1.1‖ ≤ Real.sqrt (‖p.1.2‖ ^ 2 + ε) := by
        nlinarith [norm_nonneg p.1.1, Real.sqrt_nonneg (‖p.1.2‖ ^ 2 + ε)]
      rw [one_div_mul_eq_div, div_le_one (Real.sqrt_pos.mpr hden)]; exact hle⟩,
     ⟨(1 / Real.sqrt ε) • p.1.2, by
      rw [unitDisk, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hε))]
      have hsq : ‖p.1.2‖ ^ 2 ≤ Real.sqrt ε ^ 2 := by rw [Real.sq_sqrt hε.le]; exact p.2.2
      have hle : ‖p.1.2‖ ≤ Real.sqrt ε := by nlinarith [norm_nonneg p.1.2, Real.sqrt_nonneg ε]
      rw [one_div_mul_eq_div, div_le_one (Real.sqrt_pos.mpr hε)]; exact hle⟩)
  invFun q :=
    ⟨(Real.sqrt (ε * (‖q.2.1‖ ^ 2 + 1)) • q.1.1, Real.sqrt ε • q.2.1), by
      have hq1 : ‖q.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
      have hq2 : ‖q.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
      have hq1sq : ‖q.1.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.1.1]
      have hq2sq : ‖q.2.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.2.1]
      have hny : ‖Real.sqrt ε • q.2.1‖ ^ 2 = ε * ‖q.2.1‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ε), mul_pow, Real.sq_sqrt hε.le]
      have hnx : ‖Real.sqrt (ε * (‖q.2.1‖ ^ 2 + 1)) • q.1.1‖ ^ 2 = ε * (‖q.2.1‖ ^ 2 + 1) * ‖q.1.1‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by positivity)]
      refine ⟨?_, by rw [hny]; nlinarith⟩
      unfold morseModel; rw [hnx, hny]; nlinarith⟩
  left_inv p := by
    apply Subtype.ext; ext1
    · have hden : 0 < ‖p.1.2‖ ^ 2 + ε := by positivity
      have hny : ‖(1 / Real.sqrt ε) • p.1.2‖ ^ 2 = ‖p.1.2‖ ^ 2 / ε := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow, Real.sq_sqrt hε.le,
          inv_mul_eq_div]
      have hfac : ε * (‖(1 / Real.sqrt ε) • p.1.2‖ ^ 2 + 1) = ‖p.1.2‖ ^ 2 + ε := by
        rw [hny]; field_simp [hε.ne']
      change Real.sqrt (ε * (‖(1 / Real.sqrt ε) • p.1.2‖ ^ 2 + 1)) •
          ((1 / Real.sqrt (‖p.1.2‖ ^ 2 + ε)) • p.1.1) = p.1.1
      rw [hfac, smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr hden).ne', one_smul]
    · change Real.sqrt ε • ((1 / Real.sqrt ε) • p.1.2) = p.1.2
      rw [smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr hε).ne', one_smul]
  right_inv q := by
    have hny : ‖Real.sqrt ε • q.2.1‖ ^ 2 = ε * ‖q.2.1‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ε), mul_pow, Real.sq_sqrt hε.le]
    have hfac : ‖Real.sqrt ε • q.2.1‖ ^ 2 + ε = ε * (‖q.2.1‖ ^ 2 + 1) := by rw [hny]; ring
    ext1
    · apply Subtype.ext
      change (1 / Real.sqrt (‖Real.sqrt ε • q.2.1‖ ^ 2 + ε)) •
          (Real.sqrt (ε * (‖q.2.1‖ ^ 2 + 1)) • q.1.1) = q.1.1
      rw [hfac, smul_smul, one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne', one_smul]
    · apply Subtype.ext
      change (1 / Real.sqrt ε) • (Real.sqrt ε • q.2.1) = q.2.1
      rw [smul_smul, one_div_mul_cancel (Real.sqrt_pos.mpr hε).ne', one_smul]
  continuous_toFun := by
    have h1 : Continuous (fun p : StdHandle23 ε => (1 / Real.sqrt (‖p.1.2‖ ^ 2 + ε)) • p.1.1) :=
      (continuous_const.div
        (Real.continuous_sqrt.comp (((continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).pow 2).add continuous_const))
        (fun p => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)).ne')).smul
        (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous (fun p : StdHandle23 ε => (1 / Real.sqrt ε) • p.1.2) :=
      (continuous_snd.comp continuous_subtype_val).const_smul (1 / Real.sqrt ε)
    exact (h1.subtype_mk _).prodMk (h2.subtype_mk _)
  continuous_invFun := by
    have h1 : Continuous (fun q : unitDisk 2 × unitDisk 3 => Real.sqrt (ε * (‖q.2.1‖ ^ 2 + 1)) • q.1.1) :=
      (Real.continuous_sqrt.comp (continuous_const.mul
        (((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).pow 2).add continuous_const))).smul
        (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous (fun q : unitDisk 2 × unitDisk 3 => Real.sqrt ε • q.2.1) :=
      (continuous_subtype_val.comp continuous_snd).const_smul (Real.sqrt ε)
    exact (h1.prodMk h2).subtype_mk _

lemma stdHandle23HomeoDisk_attach {ε : ℝ} (hε : 0 < ε) (p : StdHandle23 ε) :
    (stdHandle23HomeoDisk hε p).1.1 ∈ unitSphere 2 ↔ morseModel 2 3 p.1 = -ε := by
  have hden : 0 < ‖p.1.2‖ ^ 2 + ε := by positivity
  rw [unitSphere, mem_sphere_zero_iff_norm]
  have hsq : ‖(stdHandle23HomeoDisk hε p).1.1‖ ^ 2 = ‖p.1.1‖ ^ 2 / (‖p.1.2‖ ^ 2 + ε) := by
    change ‖(1 / Real.sqrt (‖p.1.2‖ ^ 2 + ε)) • p.1.1‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow, Real.sq_sqrt hden.le, inv_mul_eq_div]
  have h1 : ‖(stdHandle23HomeoDisk hε p).1.1‖ = 1 ↔ ‖(stdHandle23HomeoDisk hε p).1.1‖ ^ 2 = 1 :=
    ⟨fun h => by rw [h]; norm_num, fun h => by nlinarith [norm_nonneg (stdHandle23HomeoDisk hε p).1.1]⟩
  rw [h1, hsq, div_eq_one_iff_eq hden.ne']
  unfold morseModel; constructor <;> intro h <;> linarith

lemma stdHandle23HomeoDisk_belt {ε : ℝ} (hε : 0 < ε) (p : StdHandle23 ε) :
    (stdHandle23HomeoDisk hε p).2.1 ∈ unitSphere 3 ↔ ‖p.1.2‖ ^ 2 = ε := by
  rw [unitSphere, mem_sphere_zero_iff_norm]
  have hsq : ‖(stdHandle23HomeoDisk hε p).2.1‖ ^ 2 = ‖p.1.2‖ ^ 2 / ε := by
    change ‖(1 / Real.sqrt ε) • p.1.2‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow, Real.sq_sqrt hε.le, inv_mul_eq_div]
  have h1 : ‖(stdHandle23HomeoDisk hε p).2.1‖ = 1 ↔ ‖(stdHandle23HomeoDisk hε p).2.1‖ ^ 2 = 1 :=
    ⟨fun h => by rw [h]; norm_num, fun h => by nlinarith [norm_nonneg (stdHandle23HomeoDisk hε p).2.1]⟩
  rw [h1, hsq, div_eq_one_iff_eq hε.ne']

lemma stdHandle23HomeoDisk_cocore {ε : ℝ} (hε : 0 < ε) (p : StdHandle23 ε) :
    (stdHandle23HomeoDisk hε p).1.1 = 0 ↔ p.1.1 = 0 := by
  have hne : (1 / Real.sqrt (‖p.1.2‖ ^ 2 + ε)) ≠ 0 :=
    (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).ne'
  change (1 / Real.sqrt (‖p.1.2‖ ^ 2 + ε)) • p.1.1 = 0 ↔ p.1.1 = 0
  rw [smul_eq_zero, or_iff_right hne]

/-- Cap-aligned homeomorphism `StdHandle23 ε ≃ₜ ModelH2` directly matching `modelH2ToDiskCap one_pos`! -/
def stdHandle23HomeoModelH2Cap {ε : ℝ} (hε : 0 < ε) : StdHandle23 ε ≃ₜ ModelH2 :=
  (stdHandle23HomeoDisk hε).trans (modelH2ToDiskCap one_pos).symm

lemma stdHandle23HomeoModelH2Cap_attach {ε : ℝ} (hε : 0 < ε) (p : StdHandle23 ε) :
    (stdHandle23HomeoModelH2Cap hε p).1 ∈ ModelA2 ↔ morseModel 2 3 p.1 = -ε := by
  rw [← modelH2ToDiskCap_mem_ModelA2 one_pos, stdHandle23HomeoModelH2Cap, Homeomorph.trans_apply,
    (modelH2ToDiskCap one_pos).apply_symm_apply, stdHandle23HomeoDisk_attach hε]

lemma stdHandle23HomeoModelH2Cap_belt {ε : ℝ} (hε : 0 < ε) (p : StdHandle23 ε) :
    (stdHandle23HomeoModelH2Cap hε p).1 ∈ ModelBelt2 ↔ ‖p.1.2‖ ^ 2 = ε := by
  rw [← modelH2ToDiskCap_mem_ModelBelt2 one_pos, stdHandle23HomeoModelH2Cap, Homeomorph.trans_apply,
    (modelH2ToDiskCap one_pos).apply_symm_apply, stdHandle23HomeoDisk_belt hε]

/-- **Exact Linear Belt Formula**: on `ModelBelt2`, `(stdHandle23HomeoModelH2Cap hε).symm` evaluates
to `(√(2ε) • X, √ε • Y)` where `(X, Y) = modelH2ToDiskCap one_pos q`! -/
lemma stdHandle23HomeoModelH2Cap_symm_belt {ε : ℝ} (hε : 0 < ε) (q : ModelBelt2) :
    ((stdHandle23HomeoModelH2Cap hε).symm ⟨q.1, q.2.1⟩).1 =
      (Real.sqrt (2 * ε) • (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1,
       Real.sqrt ε • (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1) := by
  have hY : ‖(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2)
  change (Real.sqrt (ε * (‖(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1‖ ^ 2 + 1)) •
      (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1,
    Real.sqrt ε • (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1) = _
  rw [hY]; norm_num; rw [mul_comm]

/-- Explicit upside-down `C^∞` diffeomorphism `StdHandle32 ε ≃ₜ unitDisk 3 × unitDisk 2`. -/
def stdHandle32HomeoDisk {ε : ℝ} (hε : 0 < ε) :
    StdHandle32 ε ≃ₜ (unitDisk 3 × unitDisk 2) where
  toFun p :=
    (⟨(1 / Real.sqrt ε) • p.1.1, by
      rw [unitDisk, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hε))]
      have hsq : ‖p.1.1‖ ^ 2 ≤ Real.sqrt ε ^ 2 := by rw [Real.sq_sqrt hε.le]; exact p.2.1
      have hle : ‖p.1.1‖ ≤ Real.sqrt ε := by nlinarith [norm_nonneg p.1.1, Real.sqrt_nonneg ε]
      rw [one_div_mul_eq_div, div_le_one (Real.sqrt_pos.mpr hε)]; exact hle⟩,
     ⟨(1 / Real.sqrt (‖p.1.1‖ ^ 2 + ε)) • p.1.2, by
      rw [unitDisk, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity)))]
      have hden : 0 < ‖p.1.1‖ ^ 2 + ε := by positivity
      have hsq : ‖p.1.2‖ ^ 2 ≤ Real.sqrt (‖p.1.1‖ ^ 2 + ε) ^ 2 := by
        rw [Real.sq_sqrt hden.le]
        have hhi : -‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 ≤ ε := p.2.2
        linarith
      have hle : ‖p.1.2‖ ≤ Real.sqrt (‖p.1.1‖ ^ 2 + ε) := by
        nlinarith [norm_nonneg p.1.2, Real.sqrt_nonneg (‖p.1.1‖ ^ 2 + ε)]
      rw [one_div_mul_eq_div, div_le_one (Real.sqrt_pos.mpr hden)]; exact hle⟩)
  invFun q :=
    ⟨(Real.sqrt ε • q.1.1, Real.sqrt (ε * (‖q.1.1‖ ^ 2 + 1)) • q.2.1), by
      have hq1 : ‖q.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
      have hq2 : ‖q.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
      have hq1sq : ‖q.1.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.1.1]
      have hq2sq : ‖q.2.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.2.1]
      have hnx : ‖Real.sqrt ε • q.1.1‖ ^ 2 = ε * ‖q.1.1‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ε), mul_pow, Real.sq_sqrt hε.le]
      have hny : ‖Real.sqrt (ε * (‖q.1.1‖ ^ 2 + 1)) • q.2.1‖ ^ 2 = ε * (‖q.1.1‖ ^ 2 + 1) * ‖q.2.1‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by positivity)]
      refine ⟨by rw [hnx]; nlinarith, ?_⟩
      unfold morseModel; rw [hnx, hny]; nlinarith⟩
  left_inv p := by
    apply Subtype.ext; ext1
    · change Real.sqrt ε • ((1 / Real.sqrt ε) • p.1.1) = p.1.1
      rw [smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr hε).ne', one_smul]
    · have hden : 0 < ‖p.1.1‖ ^ 2 + ε := by positivity
      have hnx : ‖(1 / Real.sqrt ε) • p.1.1‖ ^ 2 = ‖p.1.1‖ ^ 2 / ε := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow, Real.sq_sqrt hε.le, inv_mul_eq_div]
      have hfac : ε * (‖(1 / Real.sqrt ε) • p.1.1‖ ^ 2 + 1) = ‖p.1.1‖ ^ 2 + ε := by
        rw [hnx]; field_simp [hε.ne']
      change Real.sqrt (ε * (‖(1 / Real.sqrt ε) • p.1.1‖ ^ 2 + 1)) •
          ((1 / Real.sqrt (‖p.1.1‖ ^ 2 + ε)) • p.1.2) = p.1.2
      rw [hfac, smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr hden).ne', one_smul]
  right_inv q := by
    have hnx : ‖Real.sqrt ε • q.1.1‖ ^ 2 = ε * ‖q.1.1‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ε), mul_pow, Real.sq_sqrt hε.le]
    have hfac : ‖Real.sqrt ε • q.1.1‖ ^ 2 + ε = ε * (‖q.1.1‖ ^ 2 + 1) := by rw [hnx]; ring
    ext1
    · apply Subtype.ext
      change (1 / Real.sqrt ε) • (Real.sqrt ε • q.1.1) = q.1.1
      rw [smul_smul, one_div_mul_cancel (Real.sqrt_pos.mpr hε).ne', one_smul]
    · apply Subtype.ext
      change (1 / Real.sqrt (‖Real.sqrt ε • q.1.1‖ ^ 2 + ε)) •
          (Real.sqrt (ε * (‖q.1.1‖ ^ 2 + 1)) • q.2.1) = q.2.1
      rw [hfac, smul_smul, one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne', one_smul]
  continuous_toFun := by
    have h1 : Continuous (fun p : StdHandle32 ε => (1 / Real.sqrt ε) • p.1.1) :=
      (continuous_fst.comp continuous_subtype_val).const_smul (1 / Real.sqrt ε)
    have h2 : Continuous (fun p : StdHandle32 ε => (1 / Real.sqrt (‖p.1.1‖ ^ 2 + ε)) • p.1.2) :=
      (continuous_const.div
        (Real.continuous_sqrt.comp (((continuous_norm.comp (continuous_fst.comp continuous_subtype_val)).pow 2).add continuous_const))
        (fun p => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)).ne')).smul
        (continuous_snd.comp continuous_subtype_val)
    exact (h1.subtype_mk _).prodMk (h2.subtype_mk _)
  continuous_invFun := by
    have h1 : Continuous (fun q : unitDisk 3 × unitDisk 2 => Real.sqrt ε • q.1.1) :=
      (continuous_subtype_val.comp continuous_fst).const_smul (Real.sqrt ε)
    have h2 : Continuous (fun q : unitDisk 3 × unitDisk 2 => Real.sqrt (ε * (‖q.1.1‖ ^ 2 + 1)) • q.2.1) :=
      (Real.continuous_sqrt.comp (continuous_const.mul
        (((continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).pow 2).add continuous_const))).smul
        (continuous_subtype_val.comp continuous_snd)
    exact (h1.prodMk h2).subtype_mk _

lemma stdHandle32HomeoDisk_attach {ε : ℝ} (hε : 0 < ε) (p : StdHandle32 ε) :
    (stdHandle32HomeoDisk hε p).1.1 ∈ unitSphere 3 ↔ ‖p.1.1‖ ^ 2 = ε := by
  rw [unitSphere, mem_sphere_zero_iff_norm]
  have hsq : ‖(stdHandle32HomeoDisk hε p).1.1‖ ^ 2 = ‖p.1.1‖ ^ 2 / ε := by
    change ‖(1 / Real.sqrt ε) • p.1.1‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow, Real.sq_sqrt hε.le, inv_mul_eq_div]
  have h1 : ‖(stdHandle32HomeoDisk hε p).1.1‖ = 1 ↔ ‖(stdHandle32HomeoDisk hε p).1.1‖ ^ 2 = 1 :=
    ⟨fun h => by rw [h]; norm_num, fun h => by nlinarith [norm_nonneg (stdHandle32HomeoDisk hε p).1.1]⟩
  rw [h1, hsq, div_eq_one_iff_eq hε.ne']

lemma stdHandle32HomeoDisk_belt {ε : ℝ} (hε : 0 < ε) (p : StdHandle32 ε) :
    (stdHandle32HomeoDisk hε p).2.1 ∈ unitSphere 2 ↔ morseModel 3 2 p.1 = ε := by
  have hden : 0 < ‖p.1.1‖ ^ 2 + ε := by positivity
  rw [unitSphere, mem_sphere_zero_iff_norm]
  have hsq : ‖(stdHandle32HomeoDisk hε p).2.1‖ ^ 2 = ‖p.1.2‖ ^ 2 / (‖p.1.1‖ ^ 2 + ε) := by
    change ‖(1 / Real.sqrt (‖p.1.1‖ ^ 2 + ε)) • p.1.2‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow, Real.sq_sqrt hden.le, inv_mul_eq_div]
  have h1 : ‖(stdHandle32HomeoDisk hε p).2.1‖ = 1 ↔ ‖(stdHandle32HomeoDisk hε p).2.1‖ ^ 2 = 1 :=
    ⟨fun h => by rw [h]; norm_num, fun h => by nlinarith [norm_nonneg (stdHandle32HomeoDisk hε p).2.1]⟩
  rw [h1, hsq, div_eq_one_iff_eq hden.ne']
  unfold morseModel; constructor <;> intro h <;> linarith

/-- Cap-aligned homeomorphism `StdHandle32 ε ≃ₜ ModelH3` directly matching `modelH3ToDiskCap one_pos`! -/
def stdHandle32HomeoModelH3Cap {ε : ℝ} (hε : 0 < ε) : StdHandle32 ε ≃ₜ ModelH3 :=
  (stdHandle32HomeoDisk hε).trans (modelH3ToDiskCap one_pos).symm

lemma stdHandle32HomeoModelH3Cap_attach {ε : ℝ} (hε : 0 < ε) (p : StdHandle32 ε) :
    (stdHandle32HomeoModelH3Cap hε p).1 ∈ ModelAttach3 ↔ ‖p.1.1‖ ^ 2 = ε := by
  rw [← modelH3ToDiskCap_mem_ModelAttach3 one_pos, stdHandle32HomeoModelH3Cap, Homeomorph.trans_apply,
    (modelH3ToDiskCap one_pos).apply_symm_apply, stdHandle32HomeoDisk_attach hε]

lemma stdHandle32HomeoModelH3Cap_belt {ε : ℝ} (hε : 0 < ε) (p : StdHandle32 ε) :
    (stdHandle32HomeoModelH3Cap hε p).1 ∈ ModelBelt3 ↔ morseModel 3 2 p.1 = ε := by
  rw [← modelH3ToDiskCap_mem_ModelBelt3 one_pos, stdHandle32HomeoModelH3Cap, Homeomorph.trans_apply,
    (modelH3ToDiskCap one_pos).apply_symm_apply, stdHandle32HomeoDisk_belt hε]

/-- **Exact Linear Attaching Formula**: on `ModelAttach3`, `(stdHandle32HomeoModelH3Cap hε).symm`
evaluates to `(√ε • X, √(2ε) • Y)` where `(X, Y) = modelH3ToDiskCap one_pos q`! -/
lemma stdHandle32HomeoModelH3Cap_symm_attach {ε : ℝ} (hε : 0 < ε) (q : ModelAttach3) :
    ((stdHandle32HomeoModelH3Cap hε).symm ⟨q.1, q.2.1⟩).1 =
      (Real.sqrt ε • (modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1,
       Real.sqrt (2 * ε) • (modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1) := by
  have hX : ‖(modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelAttach3 one_pos ⟨q.1, q.2.1⟩).mpr q.2)
  change (Real.sqrt ε • (modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1,
    Real.sqrt (ε * (‖(modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1‖ ^ 2 + 1)) •
      (modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1) = _
  rw [hX]; norm_num; rw [mul_comm]

/-- Homeomorphism `StdHandle23 ε ≃ₜ handleAddedRegion 2 3 ε` preserving attaching, belt, and cocore! -/
def stdHandle23HomeoAdded {ε : ℝ} (hε : 0 < ε) :
    StdHandle23 ε ≃ₜ handleAddedRegion 2 3 ε :=
  (stdHandle23HomeoDisk hε).trans (morse_crossing_homeo_handle 2 3 hε).choose.symm

/-- Homeomorphism `StdHandle32 ε ≃ₜ handleAddedRegion 3 2 ε` preserving attaching and belt! -/
def stdHandle32HomeoAdded {ε : ℝ} (hε : 0 < ε) :
    StdHandle32 ε ≃ₜ handleAddedRegion 3 2 ε :=
  (stdHandle32HomeoDisk hε).trans (morse_crossing_homeo_handle 3 2 hε).choose.symm

/-! ### Closed-Form Hyperbolic Flow Projection to Constant Regular Level `{morseModel 2 3 = c_hi}` -/

/-- Exact positive hyperbolic flow factor `s = e^{2t}` carrying `(u₀, v₀)` (`‖v₀‖² = ε > 0`) along
`morseGradVec 2 5` (`u(t) = e^{-t} u₀, v(t) = e^t v₀`) onto the constant level `{morseModel 2 3 = c_hi}`! -/
def morse23FlowFactor (ε c_hi : ℝ) (u₀ : Euc 2) : ℝ :=
  (c_hi + Real.sqrt (c_hi ^ 2 + 4 * ε * ‖u₀‖ ^ 2)) / (2 * ε)

lemma morse23FlowFactor_pos {ε c_hi : ℝ} (hε : 0 < ε) (hc : 0 < c_hi) (u₀ : Euc 2) :
    0 < morse23FlowFactor ε c_hi u₀ := by
  unfold morse23FlowFactor
  exact div_pos (add_pos_of_pos_of_nonneg hc (Real.sqrt_nonneg _)) (by positivity)

lemma morse23FlowFactor_ge {ε c_hi : ℝ} (hε : 0 < ε) (hc : 0 < c_hi) (u₀ : Euc 2) :
    c_hi / ε ≤ morse23FlowFactor ε c_hi u₀ := by
  unfold morse23FlowFactor
  have hsq : c_hi ≤ Real.sqrt (c_hi ^ 2 + 4 * ε * ‖u₀‖ ^ 2) := by
    have h1 : c_hi ^ 2 ≤ Real.sqrt (c_hi ^ 2 + 4 * ε * ‖u₀‖ ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg ‖u₀‖]
    nlinarith [Real.sqrt_nonneg (c_hi ^ 2 + 4 * ε * ‖u₀‖ ^ 2)]
  rw [div_le_div_iff₀ hε (by positivity)]
  nlinarith

lemma morse23FlowFactor_zero {ε c_hi : ℝ} (hc : 0 < c_hi) :
    morse23FlowFactor ε c_hi 0 = c_hi / ε := by
  unfold morse23FlowFactor
  rw [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq hc.le]
  ring

lemma contDiff_morse23FlowFactor {ε c_hi : ℝ} (hε : 0 < ε) (hc : 0 < c_hi) :
    ContDiff ℝ ∞ (morse23FlowFactor ε c_hi) := by
  unfold morse23FlowFactor
  have hinner : ContDiff ℝ ∞ (fun u₀ : Euc 2 => c_hi ^ 2 + 4 * ε * ‖u₀‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.norm_sq ℝ))
  have hne : ∀ u₀ : Euc 2, c_hi ^ 2 + 4 * ε * ‖u₀‖ ^ 2 ≠ 0 := fun u₀ => by positivity
  exact (contDiff_const.add (hinner.sqrt hne)).div_const (2 * ε)

/-- Explicit closed-form flow map carrying `(u₀, v₀)` (`‖v₀‖² = ε`) along `morseGradVec 2 5` to
`{morseModel 2 3 = c_hi}`! -/
def morse23FlowToConstLevel (ε c_hi : ℝ) (u₀ : Euc 2) (v₀ : Euc 3) : Euc 2 × Euc 3 :=
  let s := morse23FlowFactor ε c_hi u₀
  ((1 / Real.sqrt s) • u₀, Real.sqrt s • v₀)

lemma morseModel_morse23FlowToConstLevel {ε c_hi : ℝ} (hε : 0 < ε) (hc : 0 < c_hi)
    (u₀ : Euc 2) {v₀ : Euc 3} (hv₀ : ‖v₀‖ ^ 2 = ε) :
    morseModel 2 3 (morse23FlowToConstLevel ε c_hi u₀ v₀) = c_hi := by
  set s := morse23FlowFactor ε c_hi u₀
  have hs_pos : 0 < s := morse23FlowFactor_pos hε hc u₀
  have hquad : ε * s ^ 2 - c_hi * s - ‖u₀‖ ^ 2 = 0 := by
    have hD : Real.sqrt (c_hi ^ 2 + 4 * ε * ‖u₀‖ ^ 2) ^ 2 = c_hi ^ 2 + 4 * ε * ‖u₀‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h2s : 2 * ε * s = c_hi + Real.sqrt (c_hi ^ 2 + 4 * ε * ‖u₀‖ ^ 2) := by
      dsimp only [s, morse23FlowFactor]; field_simp [hε.ne']
    have hsub : (2 * ε * s - c_hi) ^ 2 = c_hi ^ 2 + 4 * ε * ‖u₀‖ ^ 2 := by
      rw [← hD]; congr 1; linarith
    nlinarith [hε]
  have hn1 : ‖(1 / Real.sqrt s) • u₀‖ ^ 2 = ‖u₀‖ ^ 2 / s := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow, Real.sq_sqrt hs_pos.le,
      inv_mul_eq_div]
  have hn2 : ‖Real.sqrt s • v₀‖ ^ 2 = s * ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s), mul_pow,
      Real.sq_sqrt hs_pos.le, hv₀]
  unfold morseModel morse23FlowToConstLevel
  dsimp only
  rw [hn1, hn2]
  field_simp [hs_pos.ne']
  linarith

lemma norm_sq_morse23FlowToConstLevel_le {ε c_hi : ℝ} (hε : 0 < ε) (hc : 0 < c_hi)
    {u₀ : Euc 2} {v₀ : Euc 3} (hv₀ : ‖v₀‖ ^ 2 = ε) :
    ‖prodEucIso 2 3 (morse23FlowToConstLevel ε c_hi u₀ v₀)‖ ^ 2 ≤ c_hi + 2 * (ε / c_hi) * ‖u₀‖ ^ 2 := by
  set s := morse23FlowFactor ε c_hi u₀
  have hs_pos : 0 < s := morse23FlowFactor_pos hε hc u₀
  have hs_ge : c_hi / ε ≤ s := morse23FlowFactor_ge hε hc u₀
  have hmod := morseModel_morse23FlowToConstLevel hε hc u₀ hv₀
  have hn1 : ‖(morse23FlowToConstLevel ε c_hi u₀ v₀).1‖ ^ 2 = ‖u₀‖ ^ 2 / s := by
    change ‖(1 / Real.sqrt s) • u₀‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow, Real.sq_sqrt hs_pos.le,
      inv_mul_eq_div]
  have hn1_le : ‖(morse23FlowToConstLevel ε c_hi u₀ v₀).1‖ ^ 2 ≤ (ε / c_hi) * ‖u₀‖ ^ 2 := by
    rw [hn1, div_le_iff₀ hs_pos]
    have h1 : 1 ≤ s * (ε / c_hi) := by
      have := mul_le_mul_of_nonneg_right hs_ge (div_nonneg hε.le hc.le)
      have hcancel : c_hi / ε * (ε / c_hi) = 1 := by field_simp [hε.ne', hc.ne']
      linarith
    nlinarith [sq_nonneg ‖u₀‖]
  rw [prodEucIso_norm_sq]
  unfold morseModel at hmod
  linarith

lemma contDiff_morse23FlowToConstLevel {ε c_hi : ℝ} (hε : 0 < ε) (hc : 0 < c_hi) :
    ContDiff ℝ ∞ (fun p : Euc 2 × Euc 3 => morse23FlowToConstLevel ε c_hi p.1 p.2) := by
  have hs : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 3 => morse23FlowFactor ε c_hi p.1) :=
    (contDiff_morse23FlowFactor hε hc).comp contDiff_fst
  have hsqrt : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 3 => Real.sqrt (morse23FlowFactor ε c_hi p.1)) :=
    hs.sqrt fun p => (morse23FlowFactor_pos hε hc p.1).ne'
  have hinv : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 3 => 1 / Real.sqrt (morse23FlowFactor ε c_hi p.1)) :=
    contDiff_const.div hsqrt fun p => (Real.sqrt_pos.mpr (morse23FlowFactor_pos hε hc p.1)).ne'
  exact (hinv.smul contDiff_fst).prodMk (hsqrt.smul contDiff_snd)

lemma morse23FlowToConstLevel_injective_on_sphere {ε c_hi : ℝ} (hε : 0 < ε) (hc : 0 < c_hi) :
    ∀ {u₁ u₂ : Euc 2} {v₁ v₂ : Euc 3}, ‖v₁‖ ^ 2 = ε → ‖v₂‖ ^ 2 = ε →
      morse23FlowToConstLevel ε c_hi u₁ v₁ = morse23FlowToConstLevel ε c_hi u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂ := by
  intro u₁ u₂ v₁ v₂ hv₁ hv₂ hEq
  have h1 := congrArg Prod.fst hEq
  have h2 := congrArg Prod.snd hEq
  set s₁ := morse23FlowFactor ε c_hi u₁
  set s₂ := morse23FlowFactor ε c_hi u₂
  have hs₁ : 0 < s₁ := morse23FlowFactor_pos hε hc u₁
  have hs₂ : 0 < s₂ := morse23FlowFactor_pos hε hc u₂
  have hn2 : ‖Real.sqrt s₁ • v₁‖ ^ 2 = ‖Real.sqrt s₂ • v₂‖ ^ 2 := by
    change ‖(morse23FlowToConstLevel ε c_hi u₁ v₁).2‖ ^ 2 =
      ‖(morse23FlowToConstLevel ε c_hi u₂ v₂).2‖ ^ 2
    rw [h2]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hs₁.le, Real.sq_sqrt hs₂.le, hv₁, hv₂] at hn2
  have hs_eq : s₁ = s₂ := mul_right_cancel₀ hε.ne' hn2
  have hu : u₁ = u₂ := by
    have h1' : (1 / Real.sqrt s₁) • u₁ = (1 / Real.sqrt s₁) • u₂ := by
      change (1 / Real.sqrt s₁) • u₁ = (1 / Real.sqrt s₂) • u₂ at h1
      rw [hs_eq] at h1 ⊢
      exact h1
    exact smul_right_injective (Euc 2) (div_pos one_pos (Real.sqrt_pos.mpr hs₁)).ne' h1'
  have hv : v₁ = v₂ := by
    have h2' : Real.sqrt s₁ • v₁ = Real.sqrt s₁ • v₂ := by
      change Real.sqrt s₁ • v₁ = Real.sqrt s₂ • v₂ at h2
      rw [hs_eq] at h2 ⊢
      exact h2
    exact smul_right_injective (Euc 3) (Real.sqrt_pos.mpr hs₁).ne' h2'
  exact ⟨hu, hv⟩

/-- Derivative of `morse23FlowToConstLevel` along `(y, w) ↦ (scaleU • w, √ε • y)` at `(θ, 0)`
is **INJECTIVE** from `Euc4` (`(du, dw)`) into `Euc 5`! -/
lemma fderiv_morse23FlowToConstLevel_injective_at_core
    {ε c_hi scaleU : ℝ} (hε : 0 < ε) (hc : 0 < c_hi) (hscale : 0 < scaleU) (θ : SphereS2) :
    let F_euc : Euc4 → Euc 5 := fun z =>
      prodEucIso 2 3 (morse23FlowToConstLevel ε c_hi
        (scaleU • (euc4ToEuc2Prod z).2)
        (Real.sqrt ε • sphereLocalParam4D θ (euc4ToEuc2Prod z).1))
    Function.Injective (fderiv ℝ F_euc (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)))) := by
  intro F_euc
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))
  let s₀ : ℝ := c_hi / ε
  have hs₀_pos : 0 < s₀ := div_pos hc hε
  -- Compute exact Fréchet derivative of `morse23FlowFactor ε c_hi (scaleU • w)` at `w = 0` (= 0!):
  have hs_fd0 : HasFDerivAt (fun w : Euc 2 => morse23FlowFactor ε c_hi (scaleU • w))
      (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have hsq : HasFDerivAt (fun w : Euc 2 => ‖scaleU • w‖ ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have hEq : (fun w : Euc 2 => ‖scaleU • w‖ ^ 2) =
          fun w => (scaleU * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) w) ^ 2 +
            (scaleU * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) w) ^ 2 := by
        funext w
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hEq]
      have hp0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := (0 : Euc 2))).const_mul scaleU
      have hp1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := (0 : Euc 2))).const_mul scaleU
      have hsum := (hp0.pow 2).add (hp1.pow 2)
      have hzero : ((2 : ℕ) • (scaleU * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) 0) ^ (2 - 1)) •
            (scaleU • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
          ((2 : ℕ) • (scaleU * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) 0) ^ (2 - 1)) •
            (scaleU • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) = (0 : Euc 2 →L[ℝ] ℝ) := by
        ext v; simp
      rw [hzero] at hsum
      exact hsum
    have hinner : HasFDerivAt (fun w : Euc 2 => c_hi ^ 2 + 4 * ε * ‖scaleU • w‖ ^ 2)
        (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have h := (hsq.const_mul (4 * ε)).const_add (c_hi ^ 2)
      simpa using h
    have hsqrt : HasFDerivAt (fun w : Euc 2 => Real.sqrt (c_hi ^ 2 + 4 * ε * ‖scaleU • w‖ ^ 2))
        (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have h := (Real.hasDerivAt_sqrt (by positivity : c_hi ^ 2 + 4 * ε * ‖scaleU • (0 : Euc 2)‖ ^ 2 ≠ 0)).comp_hasFDerivAt 0 hinner
      have hL : (1 / (2 * Real.sqrt (c_hi ^ 2 + 4 * ε * ‖scaleU • (0 : Euc 2)‖ ^ 2))) • (0 : Euc 2 →L[ℝ] ℝ) = 0 :=
        smul_zero _
      rwa [hL] at h
    have htot := (hsqrt.const_add c_hi).mul_const ((2 * ε)⁻¹)
    have hL : (0 : Euc 2 →L[ℝ] ℝ).smulRight ((2 * ε)⁻¹) = 0 := by ext v; simp
    have hfun : (fun w : Euc 2 => (c_hi + Real.sqrt (c_hi ^ 2 + 4 * ε * ‖scaleU • w‖ ^ 2)) * (2 * ε)⁻¹) =
        (fun w : Euc 2 => morse23FlowFactor ε c_hi (scaleU • w)) := by
      funext w; simp [morse23FlowFactor, div_eq_mul_inv]
    rw [hfun] at htot
    simpa using htot
  have hsqrt_s_fd0 : HasFDerivAt (fun w : Euc 2 => Real.sqrt (morse23FlowFactor ε c_hi (scaleU • w)))
      (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have hval0 : morse23FlowFactor ε c_hi (scaleU • (0 : Euc 2)) = s₀ := by
      rw [smul_zero]; exact morse23FlowFactor_zero hc
    have h := (Real.hasDerivAt_sqrt (hval0.symm ▸ hs₀_pos.ne')).comp_hasFDerivAt 0 hs_fd0
    have hL : (1 / (2 * Real.sqrt (morse23FlowFactor ε c_hi (scaleU • (0 : Euc 2))))) • (0 : Euc 2 →L[ℝ] ℝ) = 0 :=
      smul_zero _
    rwa [hL] at h
  have hinv_s_fd0 : HasFDerivAt (fun w : Euc 2 => 1 / Real.sqrt (morse23FlowFactor ε c_hi (scaleU • w)))
      (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have hval0 : morse23FlowFactor ε c_hi (scaleU • (0 : Euc 2)) = s₀ := by
      rw [smul_zero]; exact morse23FlowFactor_zero hc
    have hne : Real.sqrt (morse23FlowFactor ε c_hi (scaleU • (0 : Euc 2))) ≠ 0 := by
      rw [hval0]; exact (Real.sqrt_pos.mpr hs₀_pos).ne'
    have h := (hasDerivAt_inv hne).comp_hasFDerivAt 0 hsqrt_s_fd0
    have hL : (-(Real.sqrt (morse23FlowFactor ε c_hi (scaleU • (0 : Euc 2))) ^ 2)⁻¹) • (0 : Euc 2 →L[ℝ] ℝ) = 0 :=
      smul_zero _
    rw [hL] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [one_div])
  -- Derivative of component 1 (`u`-part) at `z₀`: `(scaleU / √s₀) • (euc4ToEuc2Prod dz).2`!
  let proj1 : Euc4 →L[ℝ] Euc 2 := (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEAnn.toContinuousLinearMap
  let proj2 : Euc4 →L[ℝ] Euc 2 := (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLEAnn.toContinuousLinearMap
  have hproj1_0 : proj1 z₀ = sphereLocalCoord4D θ := by
    simp [proj1, z₀, euc4ProdCLEAnn, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hproj2_0 : proj2 z₀ = 0 := by
    simp [proj2, z₀, euc4ProdCLEAnn, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hF1_fd : HasFDerivAt (fun z : Euc4 => (morse23FlowToConstLevel ε c_hi (scaleU • proj2 z)
      (Real.sqrt ε • sphereLocalParam4D θ (proj1 z))).1)
      ((scaleU / Real.sqrt s₀) • proj2) z₀ := by
    have hsc : HasFDerivAt (fun z : Euc4 => 1 / Real.sqrt (morse23FlowFactor ε c_hi (scaleU • proj2 z)))
        (0 : Euc4 →L[ℝ] ℝ) z₀ := by
      have h0' : HasFDerivAt (fun w : Euc 2 => 1 / Real.sqrt (morse23FlowFactor ε c_hi (scaleU • w)))
          (0 : Euc 2 →L[ℝ] ℝ) (proj2 z₀) := by rw [hproj2_0]; exact hinv_s_fd0
      have h := h0'.comp z₀ proj2.hasFDerivAt
      have hL : (0 : Euc 2 →L[ℝ] ℝ).comp proj2 = 0 := ContinuousLinearMap.zero_comp _
      rwa [hL] at h
    have hv : HasFDerivAt (fun z : Euc4 => scaleU • proj2 z) (scaleU • proj2) z₀ :=
      (scaleU • proj2).hasFDerivAt
    have hsm : HasFDerivAt (fun z : Euc4 =>
        (1 / Real.sqrt (morse23FlowFactor ε c_hi (scaleU • proj2 z))) • (scaleU • proj2 z))
        ((1 / Real.sqrt (morse23FlowFactor ε c_hi (scaleU • proj2 z₀))) • (scaleU • proj2) +
          (0 : Euc4 →L[ℝ] ℝ).smulRight (scaleU • proj2 z₀)) z₀ := hsc.smul hv
    have hval0 : morse23FlowFactor ε c_hi (scaleU • proj2 z₀) = s₀ := by
      rw [hproj2_0, smul_zero]; exact morse23FlowFactor_zero hc
    have hL : (1 / Real.sqrt (morse23FlowFactor ε c_hi (scaleU • proj2 z₀))) • (scaleU • proj2) +
        (0 : Euc4 →L[ℝ] ℝ).smulRight (scaleU • proj2 z₀) = (scaleU / Real.sqrt s₀) • proj2 := by
      ext dz
      rw [hval0]
      simp [smul_smul, div_eq_mul_inv, mul_comm]
    rw [hL] at hsm
    exact hsm
  -- Derivative of component 2 (`v`-part) at `z₀`: `(√s₀ * √ε) • D(sphereLocalParam4D θ) (proj1 dz)`!
  have hF2_fd : HasFDerivAt (fun z : Euc4 => (morse23FlowToConstLevel ε c_hi (scaleU • proj2 z)
      (Real.sqrt ε • sphereLocalParam4D θ (proj1 z))).2)
      ((Real.sqrt s₀ * Real.sqrt ε) •
        ((fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)).comp proj1)) z₀ := by
    have hsc : HasFDerivAt (fun z : Euc4 => Real.sqrt (morse23FlowFactor ε c_hi (scaleU • proj2 z)))
        (0 : Euc4 →L[ℝ] ℝ) z₀ := by
      have h0' : HasFDerivAt (fun w : Euc 2 => Real.sqrt (morse23FlowFactor ε c_hi (scaleU • w)))
          (0 : Euc 2 →L[ℝ] ℝ) (proj2 z₀) := by rw [hproj2_0]; exact hsqrt_s_fd0
      have h := h0'.comp z₀ proj2.hasFDerivAt
      have hL : (0 : Euc 2 →L[ℝ] ℝ).comp proj2 = 0 := ContinuousLinearMap.zero_comp _
      rwa [hL] at h
    have hpar_diff : HasFDerivAt (sphereLocalParam4D θ)
        (fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)) (proj1 z₀) := by
      rw [hproj1_0]
      exact ((contDiff_sphereLocalParam4D θ).differentiable (by simp) _).hasFDerivAt
    have hv : HasFDerivAt (fun z : Euc4 => Real.sqrt ε • sphereLocalParam4D θ (proj1 z))
        (Real.sqrt ε • ((fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)).comp proj1)) z₀ :=
      (hpar_diff.comp z₀ proj1.hasFDerivAt).const_smul (Real.sqrt ε)
    have hsm : HasFDerivAt (fun z : Euc4 =>
        Real.sqrt (morse23FlowFactor ε c_hi (scaleU • proj2 z)) •
          (Real.sqrt ε • sphereLocalParam4D θ (proj1 z)))
        (Real.sqrt (morse23FlowFactor ε c_hi (scaleU • proj2 z₀)) •
          (Real.sqrt ε • ((fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)).comp proj1)) +
          (0 : Euc4 →L[ℝ] ℝ).smulRight (Real.sqrt ε • sphereLocalParam4D θ (proj1 z₀))) z₀ := hsc.smul hv
    have hval0 : morse23FlowFactor ε c_hi (scaleU • proj2 z₀) = s₀ := by
      rw [hproj2_0, smul_zero]; exact morse23FlowFactor_zero hc
    have hL : Real.sqrt (morse23FlowFactor ε c_hi (scaleU • proj2 z₀)) •
          (Real.sqrt ε • ((fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)).comp proj1)) +
          (0 : Euc4 →L[ℝ] ℝ).smulRight (Real.sqrt ε • sphereLocalParam4D θ (proj1 z₀)) =
        (Real.sqrt s₀ * Real.sqrt ε) •
          ((fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)).comp proj1) := by
      ext dz
      rw [hval0]
      simp [smul_smul]
    rw [hL] at hsm
    exact hsm
  have hF_fd : HasFDerivAt F_euc
      ((prodEucIso 2 3).toContinuousLinearMap.comp
        (((scaleU / Real.sqrt s₀) • proj2).prod
          ((Real.sqrt s₀ * Real.sqrt ε) •
            ((fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)).comp proj1)))) z₀ :=
    (prodEucIso 2 3).toContinuousLinearMap.hasFDerivAt.comp z₀ (hF1_fd.prodMk hF2_fd)
  rw [hF_fd.fderiv]
  -- Injectivity of `fderiv (sphereLocalParam4D θ) (sphereLocalCoord4D θ)`:
  have hpar_inj : Function.Injective (fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)) := by
    -- Direct 4-line proof via `bijective_fderiv_gnomonicToStereoN_zero`:
    let θu : unitSphere 3 := ⟨θ.1, θ.2⟩
    have hcomp_eq : (fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)).comp
        (fderiv ℝ (gnomonicToStereoN θu) 0) =
        (householder3 northPoleU3 θu).toContinuousLinearEquiv.toContinuousLinearMap.comp mkEuc3InlCLM := by
      have h1 : fderiv ℝ (fun y : Euc 2 => sphereLocalParam4D θ (gnomonicToStereoN θu y)) 0 =
          fderiv ℝ (fun y : Euc 2 => householder3 northPoleU3 θu (gnomonicN y).1) 0 :=
        (eventuallyEq_sphereLocalParam4D_gnomonicToStereoN θu).fderiv_eq
      have h2 : HasFDerivAt (fun y : Euc 2 => householder3 northPoleU3 θu (gnomonicN y).1)
          ((householder3 northPoleU3 θu).toContinuousLinearEquiv.toContinuousLinearMap.comp mkEuc3InlCLM) 0 :=
        (householder3 northPoleU3 θu).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
          hasFDerivAt_gnomonicN_val_zero
      have hch := fderiv_comp 0 ((contDiff_sphereLocalParam4D θ).differentiable (by simp) (gnomonicToStereoN θu 0))
        ((contDiffAt_gnomonicToStereoN_zero θu).differentiableAt (by simp))
      rw [gnomonicToStereoN_zero θu] at hch
      exact hch.symm.trans (h1.trans h2.fderiv)
    intro u₁ u₂ hEq
    obtain ⟨v₁, rfl⟩ := (bijective_fderiv_gnomonicToStereoN_zero θu).2 u₁
    obtain ⟨v₂, rfl⟩ := (bijective_fderiv_gnomonicToStereoN_zero θu).2 u₂
    have h1 : ((fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)).comp
        (fderiv ℝ (gnomonicToStereoN θu) 0)) v₁ =
      ((fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)).comp
        (fderiv ℝ (gnomonicToStereoN θu) 0)) v₂ := by
      simpa using hEq
    rw [hcomp_eq] at h1
    have hv : v₁ = v₂ := mkEuc3InlCLM_injective ((householder3 northPoleU3 θu).injective h1)
    rw [hv]
  intro dz₁ dz₂ hEq
  have hpair := (prodEucIso 2 3).injective hEq
  have h1 : (scaleU / Real.sqrt s₀) • proj2 dz₁ = (scaleU / Real.sqrt s₀) • proj2 dz₂ :=
    congrArg Prod.fst hpair
  have h2 : (Real.sqrt s₀ * Real.sqrt ε) • fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ) (proj1 dz₁) =
      (Real.sqrt s₀ * Real.sqrt ε) • fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ) (proj1 dz₂) :=
    congrArg Prod.snd hpair
  have hp2 : proj2 dz₁ = proj2 dz₂ :=
    smul_right_injective (Euc 2) (div_pos hscale (Real.sqrt_pos.mpr hs₀_pos)).ne' h1
  have hp1 : proj1 dz₁ = proj1 dz₂ :=
    hpar_inj (smul_right_injective (Euc 3)
      (mul_pos (Real.sqrt_pos.mpr hs₀_pos) (Real.sqrt_pos.mpr hε)).ne' h2)
  exact euc4ProdCLEAnn.injective (Prod.ext hp1 hp2)

end StandardSmoothHandleModels5D

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.mkLocalC1TransversePairData_of_annularSpheres
#print axioms Poincare4DModern.Outer.stdHandle23HomeoModelH2Cap
#print axioms Poincare4DModern.Outer.stdHandle32HomeoModelH3Cap
#print axioms Poincare4DModern.Outer.fderiv_morse23FlowToConstLevel_injective_at_core

