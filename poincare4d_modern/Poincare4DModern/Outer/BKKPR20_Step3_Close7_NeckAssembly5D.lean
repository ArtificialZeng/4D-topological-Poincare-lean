import Poincare4DModern.Outer.BKKPR20_Step3_Close7_GenericPartners5D
import Poincare4DModern.Outer.BKKPR20_Step3_Close7_NeckGuides5D
import Poincare4DModern.Outer.BKKPR20_Step3_A7_AttDuals5D
import Poincare4DModern.Outer.BKKPR20_Step3_SelectedA7RawNecks5D
import Poincare4DModern.Outer.BKKPR20_Step3_PreparedInputLocalFiniteness5D
import Poincare4DModern.Outer.BKKPR20_Step3_OrientedCanonicalPrepared5D
import Poincare4DModern.Outer.BKKPR20_Step3_NeckGuideOrientedFamily5D
import Poincare4DModern.Outer.BKKPR20_Step3_FinalNeckLocalFiniteness5D
import Poincare4DModern.Outer.BKKPR20_Step3_DoubleTubeCrossTransport5D
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D

/-!
# Close7 Module 3B: Complete Smooth Double-Tube Neck Family Assembly & Frontier #7 Closure

Unconditionally constructs `Step3PreparedSmoothNeckWitness5D orient X.C X.S_big` for the
A7 regular geometric-dual producer `exists_step3_fingerMoveProducer_regular_A7`, closing:
- Frontier #7: `Step3SelectedA7RawNeckProducerResidual5D`
- Step 3 Obligation: `BKKPR20Step3Obligation5D_preparedSmoothNecks`
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

/-! ## Section 1 — Core Equality Transport, Cap Sign, and Cylinder Helpers -/

section AssemblyHelpers

private lemma isManifoldTransverseAt_of_sign_ne_zero_c7
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hsign : manifoldTransverseSign4D orient α β x y ≠ 0) :
    IsManifoldTransverseAt 4 α β x y := by
  intro hEq
  let e := chartAt Euc4 (α x)
  have hdet_ne : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).toLinearMap ≠ 0 := by
    intro h0
    apply hsign
    unfold manifoldTransverseSign4D transverseSign
    dsimp only
    change orient.chartSign e (α x) *
      (if 0 < LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).toLinearMap
        then (1 : ℤ) else if LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).toLinearMap < 0
        then -1 else 0) = 0
    rw [h0]
    simp
  exact (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).mp hdet_ne

private lemma smoothNeckGuideCylinder_subset_B_cyl_c7 (D : NeckBlendData_A6) {ε : ℝ} (hε : ε ≤ D.ε) :
    smoothNeckGuideCylinder ε ⊆ D.B_cyl :=
  fun _ hz => ⟨hz.1, hz.2.1.trans (by linarith), hz.2.2.trans (by linarith)⟩

private lemma step3MapFrameSign_capFrameMap_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (g : AnnularCInfFramedSphere M K)
    (θ : SphereS2) (v : ClosedD2) (B : Euc 2 ≃L[ℝ] Euc 2)
    (hreg : Function.Bijective (fderiv ℝ (chartAt Euc4 (g.framing (θ, v)) ∘ annularSphereLocalFramedMap4D g θ)
      (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))))
    (cap : Euc 2 → Euc 3) (τ : Euc 2 → Euc 2) (hτ0 : τ 0 = sphereLocalCoord4D θ)
    (hτcd : DifferentiableAt ℝ τ 0) (hτdet : LinearMap.det (fderiv ℝ τ 0).toLinearMap ≠ 0)
    (hτ : cap =ᶠ[𝓝 (0 : Euc 2)] sphereLocalParam4D θ ∘ τ) :
    let F := step3CapFrameMap g cap v.1 B
    step3MapFrameSign orient F 0 =
      (if 0 < LinearMap.det (fderiv ℝ τ 0).toLinearMap * LinearMap.det B.toLinearEquiv.toLinearMap then 1 else -1) *
        step3AnnularFrameSign orient g θ v := by
  intro F
  have hcap0 : cap 0 = θ.1 := by
    rw [hτ.eq_of_nhds, Function.comp_apply, hτ0, sphereLocalParam4D_apply_coord]
  have hF0 : F 0 = g.framing (θ, v) := by
    change g.extMap (cap (euc4PrjL_A6 0), v.1 + B (euc4PrjR_A6 0)) = _
    simp only [map_zero, add_zero, hcap0]
    exact g.extMap_eq θ v
  have hdet := step3_capFrameMap_det_transport g θ v B cap τ hτ0 hτcd hτ
  have hdG_ne : step3FrameDet g θ v ≠ 0 := (det_ne_zero_iff_injective _).mpr hreg.1
  have hdB_ne : LinearMap.det B.toLinearEquiv.toLinearMap ≠ 0 :=
    (det_ne_zero_iff_injective B.toContinuousLinearMap).mpr B.injective
  have hc_ne : LinearMap.det (fderiv ℝ τ 0).toLinearMap * LinearMap.det B.toLinearEquiv.toLinearMap ≠ 0 :=
    mul_ne_zero hτdet hdB_ne
  rw [step3AnnularFrameSign_eq_det orient g θ v hreg]
  unfold step3MapFrameSign
  dsimp only
  change orient.chartSign (chartAt Euc4 (F 0)) (F 0) *
      (if 0 < LinearMap.det (fderiv ℝ (chartAt Euc4 (F 0) ∘ F) 0).toLinearMap then (1 : ℤ)
        else if LinearMap.det (fderiv ℝ (chartAt Euc4 (F 0) ∘ F) 0).toLinearMap < 0 then -1 else 0) = _
  rw [hdet, hF0]
  change orient.chartSign (chartAt Euc4 (g.framing (θ, v))) (g.framing (θ, v)) *
      (if 0 < step3FrameDet g θ v * (LinearMap.det (fderiv ℝ τ 0).toLinearMap * LinearMap.det B.toLinearEquiv.toLinearMap)
        then (1 : ℤ)
        else if step3FrameDet g θ v * (LinearMap.det (fderiv ℝ τ 0).toLinearMap * LinearMap.det B.toLinearEquiv.toLinearMap) < 0
        then -1 else 0) = _
  set dG := step3FrameDet g θ v
  set c := LinearMap.det (fderiv ℝ τ 0).toLinearMap * LinearMap.det B.toLinearEquiv.toLinearMap
  rcases lt_or_gt_of_ne hdG_ne with hdG | hdG <;> rcases lt_or_gt_of_ne hc_ne with hc | hc
  · have hpos : 0 < dG * c := mul_pos_of_neg_of_neg hdG hc
    simp [hpos, not_lt_of_ge hdG.le, not_lt_of_ge hc.le]
  · have hneg : dG * c < 0 := mul_neg_of_neg_of_pos hdG hc
    simp [hneg, not_lt_of_ge hneg.le, not_lt_of_ge hdG.le, hc]
  · have hneg : dG * c < 0 := mul_neg_of_pos_of_neg hdG hc
    simp [hneg, not_lt_of_ge hneg.le, hdG, not_lt_of_ge hc.le]
  · have hpos : 0 < dG * c := mul_pos hdG hc
    simp [hpos, hdG, hc]

private lemma annular_pairInter_of_core_eq_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (A₁ A₂ B₁ B₂ : AnnularCInfFramedSphere M ∅)
    (hAc : A₁.core = A₂.core) (hAl : ∀ w, annularSphereLocalCoreMap4D A₁ w = annularSphereLocalCoreMap4D A₂ w)
    (hBc : B₁.core = B₂.core) (hBl : ∀ w, annularSphereLocalCoreMap4D B₁ w = annularSphereLocalCoreMap4D B₂ w)
    (hfin₁ : {q : SphereS2 × SphereS2 | A₁.core q.1 = B₁.core q.2}.Finite)
    (htr₁ : ∀ q : SphereS2 × SphereS2, A₁.core q.1 = B₁.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A₁ q.1)
        (annularSphereLocalCoreMap4D B₁ q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ hfin₂ : {q : SphereS2 × SphereS2 | A₂.core q.1 = B₂.core q.2}.Finite,
      (∀ q : SphereS2 × SphereS2, A₂.core q.1 = B₂.core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A₂ q.1)
          (annularSphereLocalCoreMap4D B₂ q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
      annularAlgInter orient A₂ B₂ hfin₂ = annularAlgInter orient A₁ B₁ hfin₁ := by
  have hset : {q : SphereS2 × SphereS2 | A₂.core q.1 = B₂.core q.2} =
      {q : SphereS2 × SphereS2 | A₁.core q.1 = B₁.core q.2} := by
    ext q; simp [hAc, hBc]
  have hfin₂ : {q : SphereS2 × SphereS2 | A₂.core q.1 = B₂.core q.2}.Finite := hset ▸ hfin₁
  refine ⟨hfin₂, fun q hq => ?_, ?_⟩
  · rw [← hAl q.1, ← hBl q.2]; exact htr₁ q (by simpa [hAc, hBc] using hq)
  · let : Fintype {q : SphereS2 × SphereS2 | A₂.core q.1 = B₂.core q.2} := hfin₂.fintype
    let : Fintype {q : SphereS2 × SphereS2 | A₁.core q.1 = B₁.core q.2} := hfin₁.fintype
    unfold annularAlgInter
    refine Fintype.sum_equiv
      ⟨fun q => ⟨q.1, hset ▸ q.2⟩, fun q => ⟨q.1, hset.symm ▸ q.2⟩, fun _ => rfl, fun _ => rfl⟩ _ _ fun q => ?_
    change manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A₂ q.1.1)
        (annularSphereLocalCoreMap4D B₂ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) =
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A₁ q.1.1)
        (annularSphereLocalCoreMap4D B₁ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
    rw [hAl, hBl]

private lemma annular_selfInter_of_core_eq_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (A₁ A₂ : AnnularCInfFramedSphere M ∅)
    (hAc : A₁.core = A₂.core) (hAl : ∀ w, annularSphereLocalCoreMap4D A₁ w = annularSphereLocalCoreMap4D A₂ w)
    (hfin₁ : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A₁.core q.1 = A₁.core q.2}.Finite)
    (htr₁ : ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → A₁.core q.1 = A₁.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A₁ q.1)
        (annularSphereLocalCoreMap4D A₁ q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ hfin₂ : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A₂.core q.1 = A₂.core q.2}.Finite,
      (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → A₂.core q.1 = A₂.core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A₂ q.1)
          (annularSphereLocalCoreMap4D A₂ q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
      (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A₂.core q.1 = A₂.core q.2} := hfin₂.fintype
       letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A₁.core q.1 = A₁.core q.2} := hfin₁.fintype
       (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A₂.core q.1 = A₂.core q.2},
         manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A₂ q.1.1)
           (annularSphereLocalCoreMap4D A₂ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
       (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A₁.core q.1 = A₁.core q.2},
         manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A₁ q.1.1)
           (annularSphereLocalCoreMap4D A₁ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))) := by
  have hset : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A₂.core q.1 = A₂.core q.2} =
      {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A₁.core q.1 = A₁.core q.2} := by
    ext q; simp [hAc]
  have hfin₂ : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A₂.core q.1 = A₂.core q.2}.Finite := hset ▸ hfin₁
  refine ⟨hfin₂, fun q hne hq => ?_, ?_⟩
  · rw [← hAl q.1, ← hAl q.2]; exact htr₁ q hne (by simpa [hAc] using hq)
  · let : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A₂.core q.1 = A₂.core q.2} := hfin₂.fintype
    let : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ A₁.core q.1 = A₁.core q.2} := hfin₁.fintype
    refine Fintype.sum_equiv
      ⟨fun q => ⟨q.1, hset ▸ q.2⟩, fun q => ⟨q.1, hset.symm ▸ q.2⟩, fun _ => rfl, fun _ => rfl⟩ _ _ fun q => ?_
    change manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A₂ q.1.1)
        (annularSphereLocalCoreMap4D A₂ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) =
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A₁ q.1.1)
        (annularSphereLocalCoreMap4D A₁ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
    rw [hAl, hAl]

private lemma disc_annularInter_of_core_eq_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K_D : Set M} {b : FramedDiskBoundary M K_D}
    (D : CInfFramedDisc b) (A₁ A₂ : AnnularCInfFramedSphere M ∅)
    (hAc : A₁.core = A₂.core) (hAl : ∀ w, annularSphereLocalCoreMap4D A₁ w = annularSphereLocalCoreMap4D A₂ w)
    (hfin₁ : {q : ClosedD2 × SphereS2 | D.core q.1 = A₁.core q.2}.Finite)
    (htr₁ : ∀ q : ClosedD2 × SphereS2, D.core q.1 = A₁.core q.2 →
      manifoldTransverseSign4D orient (discCoreMap4D D)
        (annularSphereLocalCoreMap4D A₁ q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ hfin₂ : {q : ClosedD2 × SphereS2 | D.core q.1 = A₂.core q.2}.Finite,
      (∀ q : ClosedD2 × SphereS2, D.core q.1 = A₂.core q.2 →
        manifoldTransverseSign4D orient (discCoreMap4D D)
          (annularSphereLocalCoreMap4D A₂ q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
      (letI : Fintype {q : ClosedD2 × SphereS2 | D.core q.1 = A₂.core q.2} := hfin₂.fintype
       letI : Fintype {q : ClosedD2 × SphereS2 | D.core q.1 = A₁.core q.2} := hfin₁.fintype
       (∑ q : {q : ClosedD2 × SphereS2 | D.core q.1 = A₂.core q.2},
         manifoldTransverseSign4D orient (discCoreMap4D D)
           (annularSphereLocalCoreMap4D A₂ q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) =
       (∑ q : {q : ClosedD2 × SphereS2 | D.core q.1 = A₁.core q.2},
         manifoldTransverseSign4D orient (discCoreMap4D D)
           (annularSphereLocalCoreMap4D A₁ q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2))) := by
  have hset : {q : ClosedD2 × SphereS2 | D.core q.1 = A₂.core q.2} =
      {q : ClosedD2 × SphereS2 | D.core q.1 = A₁.core q.2} := by
    ext q; simp [hAc]
  have hfin₂ : {q : ClosedD2 × SphereS2 | D.core q.1 = A₂.core q.2}.Finite := hset ▸ hfin₁
  refine ⟨hfin₂, fun q hq => ?_, ?_⟩
  · rw [← hAl q.2]; exact htr₁ q (by simpa [hAc] using hq)
  · let : Fintype {q : ClosedD2 × SphereS2 | D.core q.1 = A₂.core q.2} := hfin₂.fintype
    let : Fintype {q : ClosedD2 × SphereS2 | D.core q.1 = A₁.core q.2} := hfin₁.fintype
    refine Fintype.sum_equiv
      ⟨fun q => ⟨q.1, hset ▸ q.2⟩, fun q => ⟨q.1, hset.symm ▸ q.2⟩, fun _ => rfl, fun _ => rfl⟩ _ _ fun q => ?_
    change manifoldTransverseSign4D orient (discCoreMap4D D)
        (annularSphereLocalCoreMap4D A₂ q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2) =
      manifoldTransverseSign4D orient (discCoreMap4D D)
        (annularSphereLocalCoreMap4D A₁ q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)
    rw [hAl]

private lemma annular_reparamS2_shiftFrame_reverseOrientZ4D_localCore_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K)
    {μ : ℝ} (Φ_pos Φ_neg : SmoothS2Diffeo)
    (hΦp : ∀ w, Φ_pos.toFun w = mobiusBoostZ μ w)
    (hΦn : ∀ w, Φ_neg.toFun w = mobiusBoostZ (-μ) w)
    (v : Euc 2) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1) (w : SphereS2) :
    annularSphereLocalCoreMap4D (((G.reparamS2 Φ_pos).shiftFrame v r hr hb).reverseOrientZ4D) w =
      annularSphereLocalCoreMap4D (((G.shiftFrame v r hr hb).reverseOrientZ4D).reparamS2 Φ_neg) w := by
  funext u
  exact annular_reparamS2_shiftFrame_reverseOrientZ4D_extMap_c7 G Φ_pos Φ_neg hΦp hΦn v r hr hb
    (sphereLocalParam4D w u, 0)

private lemma annular_reparamS2_shiftFrame_localCore_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) (Φ : SmoothS2Diffeo)
    (v : Euc 2) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1) (w : SphereS2) :
    annularSphereLocalCoreMap4D ((G.reparamS2 Φ).shiftFrame v r hr hb) w =
      annularSphereLocalCoreMap4D ((G.shiftFrame v r hr hb).reparamS2 Φ) w := rfl

private lemma archSheet4D_mem_whitneyModelOuterThickOpen_c7 {R : ℝ} (hRlo : 0 ≤ R) (hRhi : R < 1 + 1 / 4096)
    (s : ℝ) (hs : |s| = R) :
    archSheet4D (WithLp.toLp 2 ![(0 : ℝ), s]) ∈ whitneyModelOuterThickOpen := by
  apply (show whitneyModelBigCollar ⊆ whitneyModelOuterThickOpen from by
    rw [← whitneyBigCollarTubeParam_image_Q3Closed_one]
    exact (Set.image_mono (Set.prod_mono Subset.rfl fun y hy =>
      lt_of_le_of_lt (show q3Gauge y ≤ 1 from hy) (by norm_num))).trans
      whitneyBigCollarTubeParam_image_open_subset_outerThickOpen)
  apply thinBox_1_4096_subset_bigCollar
  simp only [archSheet4D, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  change s ^ 2 + 0 ^ 2 < (1 + 1 / 4096) ^ 2
  rw [zero_pow (by decide : 2 ≠ 0), add_zero, ← sq_abs s, hs]
  exact sq_lt_sq' (by linarith) hRhi

private lemma archSheet4D_notMem_whitneyModelOuterCollar_c7 {R : ℝ} (hR : 1 < R) (s : ℝ) (hs : |s| = R) :
    archSheet4D (WithLp.toLp 2 ![(0 : ℝ), s]) ∉ whitneyModelOuterCollar := by
  intro hmem
  have hsq : (archSheet4D (WithLp.toLp 2 ![(0 : ℝ), s])) 2 ^ 2 +
      (archSheet4D (WithLp.toLp 2 ![(0 : ℝ), s])) 3 ^ 2 ≤ 1 := hmem.1.2.2
  simp [archSheet4D] at hsq
  rw [hs] at hsq
  linarith

private lemma mobiusBoostZ_eq_southPole_iff_c7 {μ : ℝ} (hμ : |μ| < 1) (w : SphereS2) :
    (⟨mobiusBoostZ μ w.1, mobiusBoostZ_mem_sphere hμ w⟩ : SphereS2) = southPoleS2 ↔ w = southPoleS2 := by
  constructor
  · intro h
    have hval : mobiusBoostZ μ w.1 = southPoleS2.1 := congrArg Subtype.val h
    rw [← mobiusBoostZ_southPole_c7 hμ] at hval
    exact (mobiusBoostZ_eq_iff_sphere hμ).mp hval
  · rintro rfl
    exact Subtype.ext (mobiusBoostZ_southPole_c7 hμ)

private lemma norm_euc4IncL_A6_c7 (q : Euc 2) : ‖euc4IncL_A6 q‖ = ‖q‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two]
  simp [euc4IncL_A6_apply, euc2ProdToEuc4]

private lemma euc4PrjL_incL_c7 (q : Euc 2) : euc4PrjL_A6 (euc4IncL_A6 q) = q := by
  rw [euc4PrjL_A6_apply, euc4IncL_A6_apply, euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma euc4PrjR_incL_c7 (q : Euc 2) : euc4PrjR_A6 (euc4IncL_A6 q) = 0 := by
  rw [euc4PrjR_A6_apply, euc4IncL_A6_apply, euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma norm_reflectV0Euc2CLE_c7 (v : Euc 2) : ‖reflectV0Euc2CLE v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [reflectV0Euc2CLE]

private lemma southPoleS2_coord2_c7 : southPoleS2.1 2 = -1 := by
  simp [southPoleS2]

end AssemblyHelpers

/-! ## Section 2 — Main Prepared Smooth Neck Witness Assembly -/

section MainAssembly

set_option maxHeartbeats 8000000 in
/-- Core assembly over an abstract smooth oriented stably-parallelizable 4-manifold `M`
(keeps `ChartedSpace`/`IsManifold` opaque for fast elaboration and kernel checking). -/
private theorem exists_step3_preparedSmoothNeckWitness_core_c7
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D_end : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D_end eU) δ_in}
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (hSP : IsSmoothStablyParallelizable4D M)
    (A' : BKKPR20Step2Data5D hU Wctrl orient)
    (G_dual : Step3GeometricDualPackage_A7 A'.belt A'.att)
    (hG_reg : ∀ (i : A'.ι ⊕ A'.κ) (w : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((G_dual.dual i).framing (w, v)) ∘
          annularSphereLocalFramedMap4D (G_dual.dual i) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M)
    (hpS : ∀ i, (A'.belt i).core (θ_S i) = p i)
    (hpT : ∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i)
    (hdiag : ∀ i, manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
      (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
      (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) :
    let Col := Classical.choice
      (exists_step3_outerCollarAvoidingDuals_5d A' G_dual θ_S θ_T p hpS hpT hdiag)
    let F := G_dual.toLocallyFiniteGeometry Col
    let X := step3_fixedRawGeometry A' F hSP
    Nonempty (Step3PreparedSmoothNeckWitness5D orient X.C X.S_big) := by
  classical
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Col := Classical.choice
    (exists_step3_outerCollarAvoidingDuals_5d A' G_dual θ_S θ_T p hpS hpT hdiag)
  let F := G_dual.toLocallyFiniteGeometry Col
  let X := step3_fixedRawGeometry A' F hSP
  let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let Ocol : Set M := ⋃ l : Col.χ, closure (Col.C.φ l '' whitneyModelOuterThickOpen)
  let Osph : Set M := ⋃ i : A'.ι ⊕ A'.κ, Set.range (SmoothOuterCollarSystem.sph A'.belt A'.att i).core

  -- Step 1: Locally finite prepared discs and oriented canonical Clifford tori `I₁`.
  obtain ⟨I_raw, hdisc_lf⟩ := exists_step3_fixedRawPreparedInput_locallyFinite A' F hSP
  have homit : ∀ k : Col.χ, (A'.att (Col.pairY k)).core (G_dual.s_dual (Sum.inr (Col.pairY k))) ∉
      X.C.φ k '' whitneyModelOuterThickOpen := by
    intro k hmem
    have h1 : (A'.att (Col.pairY k)).core (G_dual.s_dual (Sum.inr (Col.pairY k))) ∈
        closure (Col.C.φ k '' whitneyModelOuterThickOpen) := subset_closure (X.hsub k hmem)
    exact Set.disjoint_left.mp (Col.coll_disj_dual k (Sum.inr (Col.pairY k))) h1
      ⟨G_dual.pole (Sum.inr (Col.pairY k)), (G_dual.hit (Sum.inr (Col.pairY k))).symm⟩
  obtain ⟨I₁, hdisc_eq, hKW, hdiag_L, a, b, R, hRlo, hRhi, ha0, hb0, hy, hz, hpos, hpa, hpb,
      harch, hqNS_ex⟩ :=
    canonical_preparedNeckInput_of_discs_oriented orient X.C X.S_big I_raw
      (fun _ => step3_zero_controlDiameter _ _) X.hbc
      A'.hatt_inj A'.hatt_bij
      (fun j => G_dual.s_dual (Sum.inr j)) homit
  choose qN qS hqN_eq hqS_eq hqN_ne hqNS_opp using hqNS_ex

  -- Step 2: Fix global pole alignment `Φ_align` once and define `L₀ k := (I₁.L k).reparamS2 Φ_align`.
  obtain ⟨Φ_align, hΦN, hΦS, hΦeq⟩ := exists_mobiusAlignHitPair a b ha0 hb0 hy hz hpos
  let L₀ : Col.χ → AnnularCInfFramedSphere M ∅ := fun k => (I₁.L k).reparamS2 Φ_align
  have hL₀_bij (k : Col.χ) := (I₁.L k).reparamS2_bijective_fderiv Φ_align (I₁.L_bij k)
  have hL₀_inj (k : Col.χ) : Function.Injective (L₀ k).framing := by
    intro x y h
    have h' := I₁.L_inj k h
    injection h' with h1 h2
    exact Prod.ext (Φ_align.toHomeomorph.injective h1) h2
  have hL₀_N (k : Col.χ) : (L₀ k).core northPoleS2 = (A'.att (Col.pairY k)).core (qN k) := by
    change (I₁.L k).core (Φ_align.toHomeomorph northPoleS2) = _
    rw [hΦN, (hqN_eq k).symm]
  have hL₀_S (k : Col.χ) : (L₀ k).core southPoleS2 = (A'.att (Col.pairY k)).core (qS k) := by
    change (I₁.L k).core (Φ_align.toHomeomorph southPoleS2) = _
    rw [hΦS, (hqS_eq k).symm]
  have hL₀_arch (k : Col.χ) (w : SphereS2) :
      (L₀ k).core w ∈ Set.range (A'.att (Col.pairY k)).core ↔ w = northPoleS2 ∨ w = southPoleS2 := by
    change (I₁.L k).core (Φ_align.toHomeomorph w) ∈ _ ↔ _
    rw [harch k, ← hΦN, ← hΦS]
    simp only [Φ_align.toHomeomorph.injective.eq_iff]
  have hL₀_range_thick (k : Col.χ) : Set.range (L₀ k).framing ⊆ X.C.φ k '' whitneyModelOuterThickOpen := by
    rw [AnnularCInfFramedSphere.reparamS2_range_framing]; exact I₁.L_sub_thick k
  have hL₀_core_Ocol (k : Col.χ) : Set.range (L₀ k).core ⊆ Ocol := by
    rintro _ ⟨w, rfl⟩
    exact mem_iUnion.mpr ⟨k, subset_closure (X.hsub k (hL₀_range_thick k ⟨(w, z₀), rfl⟩))⟩

  -- Step 3: Prescribed signs `s_S k`, `s_N k = -s_S k`, and frame sign `σ_L k` for `L₀ k`.
  let s_S : Col.χ → ℤ := fun k =>
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k))
      (annularSphereLocalCoreMap4D (L₀ k) southPoleS2)
      (sphereLocalCoord4D (qS k)) (sphereLocalCoord4D southPoleS2)
  let s_N : Col.χ → ℤ := fun k =>
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qN k))
      (annularSphereLocalCoreMap4D (L₀ k) northPoleS2)
      (sphereLocalCoord4D (qN k)) (sphereLocalCoord4D northPoleS2)
  have hs_N_eq_old (k : Col.χ) : s_N k =
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qN k))
        (annularSphereLocalCoreMap4D (I₁.L k) a)
        (sphereLocalCoord4D (qN k)) (sphereLocalCoord4D a) := by
    have hhit : annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qN k) (sphereLocalCoord4D (qN k)) =
        (I₁.L k).core (Φ_align.toHomeomorph northPoleS2) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, hΦN, hqN_eq k]
    have h := manifoldTransverseSign4D_annular_reparamS2_right orient
      (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qN k)) (I₁.L k) Φ_align
      (sphereLocalCoord4D (qN k)) northPoleS2 hhit
    simpa only [s_N, L₀, hΦN] using h
  have hs_S_eq_old (k : Col.χ) : s_S k =
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k))
        (annularSphereLocalCoreMap4D (I₁.L k) b)
        (sphereLocalCoord4D (qS k)) (sphereLocalCoord4D b) := by
    have hhit : annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k) (sphereLocalCoord4D (qS k)) =
        (I₁.L k).core (Φ_align.toHomeomorph southPoleS2) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, hΦS, hqS_eq k]
    have h := manifoldTransverseSign4D_annular_reparamS2_right orient
      (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k)) (I₁.L k) Φ_align
      (sphereLocalCoord4D (qS k)) southPoleS2 hhit
    simpa only [s_S, L₀, hΦS] using h
  have hs_opp (k : Col.χ) : s_N k = -s_S k := by
    rw [hs_N_eq_old k, hs_S_eq_old k]; exact hqNS_opp k
  have hs_S_ne (k : Col.χ) : s_S k ≠ 0 := by
    intro h0; apply hqN_ne k; rw [← hs_N_eq_old k, hs_opp k, h0, neg_zero]
  have hs_S_pm (k : Col.χ) : s_S k = 1 ∨ s_S k = -1 := by
    have hne := hs_S_ne k
    have hcs := orient.chartSign_eq_pm_one
      (chartAt Euc4 (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k) (sphereLocalCoord4D (qS k))))
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) _ (mem_chart_source _ _)
    unfold s_S manifoldTransverseSign4D transverseSign at hne ⊢
    dsimp only at hne ⊢
    set d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (chartAt Euc4 (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k) (sphereLocalCoord4D (qS k))) ∘
        annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k))
      (chartAt Euc4 (annularSphereLocalCoreMap4D (A'.att (Col.pairY k)) (qS k) (sphereLocalCoord4D (qS k))) ∘
        annularSphereLocalCoreMap4D (L₀ k) southPoleS2)
      (sphereLocalCoord4D (qS k)) (sphereLocalCoord4D southPoleS2)).toLinearMap
    rcases lt_trichotomy d 0 with hlt | heq | hgt
    · rcases hcs with hc | hc <;> simp [hc, hlt, not_lt_of_ge hlt.le]
    · simp [heq] at hne
    · rcases hcs with hc | hc <;> simp [hc, hgt]
  let σ_L : Col.χ → ℤ := fun k => step3AnnularFrameSign orient (L₀ k) northPoleS2 z₀
  have hσ_L_pm (k : Col.χ) : σ_L k = 1 ∨ σ_L k = -1 := by
    rw [show σ_L k = _ from step3AnnularFrameSign_eq_det orient (L₀ k) northPoleS2 z₀ (hL₀_bij k northPoleS2 z₀)]
    have hcs := orient.chartSign_eq_pm_one
      (chartAt Euc4 ((L₀ k).framing (northPoleS2, z₀)))
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) _ (mem_chart_source _ _)
    by_cases hp : 0 < step3FrameDet (L₀ k) northPoleS2 z₀
    · rcases hcs with hc | hc <;> simp [hc, hp]
    · rcases hcs with hc | hc <;> simp [hc, hp]

  -- Step 4: Construct the generic transversal partner family `GP` via Module 2 (`exists_step3_genericPartnerFamily_c7`).
  have hdisc_core_lf : LocallyFinite (fun k : Col.χ => Set.range (I₁.discCInf k).core) := by
    rw [hdisc_eq]
    exact hdisc_lf.subset fun k => (I_raw.discCInf k).range_core_subset
  have hdisc_bdy_Ocol : ∀ k : Col.χ, Set.range (X.C.b_int k).map ⊆ Ocol := by
    rintro k _ ⟨q, rfl⟩
    exact mem_iUnion.mpr ⟨k, subset_closure (X.hsub k ⟨whitneyInnerParam q.1,
      whitneyModelOuterCollar_subset_outerThickOpen' (whitneyInnerParam_mem_outerCollar_of_attaching q), rfl⟩)⟩
  have hdisc_avoid_Osph : ∀ (k : Col.χ) (u : ClosedD2), (I₁.discCInf k).core u ∉ Osph := by
    intro k u hmem
    exact Set.disjoint_left.mp (I₁.discCInf k).disjoint_K
      ((I₁.discCInf k).range_core_subset ⟨u, rfl⟩) (Or.inl hmem)
  obtain ⟨GP⟩ := exists_step3_genericPartnerFamily_c7 orient G_dual Col
    (fun j w v => hG_reg (Sum.inr j) w v)
    A'.hatt_inj
    I₁.discCInf hdisc_core_lf hdisc_bdy_Ocol hdisc_avoid_Osph s_S σ_L hs_S_pm hσ_L_pm

  -- Helper: shifted base partner spheres `G_all (k, true) = gPos_base k`, `G_all (k, false) = gNeg_base k`.
  let G_all : Col.χ × Bool → AnnularCInfFramedSphere M ∅ := fun q =>
    if q.2 then (GP.G₀ q.1).shiftFrame (GP.v₁ q.1) (GP.r₀ q.1) (GP.hr₀ q.1) (GP.hb₁ q.1)
    else (GP.G₀ q.1).shiftFrame (GP.v₂ q.1) (GP.r₀ q.1) (GP.hr₀ q.1) (GP.hb₂ q.1)
  have hG_all_core_eq (k : Col.χ) (b : Bool) (w : SphereS2) :
      (G_all (k, b)).core w = (GP.G₀ k).extMap (w.1, if b then GP.v₁ k else GP.v₂ k) := by
    cases b
    · change ((GP.G₀ k).shiftFrame (GP.v₂ k) (GP.r₀ k) (GP.hr₀ k) (GP.hb₂ k)).framing (w, z₀) = _
      rw [← ((GP.G₀ k).shiftFrame (GP.v₂ k) (GP.r₀ k) (GP.hr₀ k) (GP.hb₂ k)).extMap_eq w z₀]
      change (GP.G₀ k).extMap (w.1, GP.v₂ k + GP.r₀ k • (0 : Euc 2)) = _
      simp
    · change ((GP.G₀ k).shiftFrame (GP.v₁ k) (GP.r₀ k) (GP.hr₀ k) (GP.hb₁ k)).framing (w, z₀) = _
      rw [← ((GP.G₀ k).shiftFrame (GP.v₁ k) (GP.r₀ k) (GP.hr₀ k) (GP.hb₁ k)).extMap_eq w z₀]
      change (GP.G₀ k).extMap (w.1, GP.v₁ k + GP.r₀ k • (0 : Euc 2)) = _
      simp
  have hG_all_range_sub (q : Col.χ × Bool) : Set.range (G_all q).core ⊆ Set.range (GP.G₀ q.1).framing := by
    rcases q with ⟨k, b⟩
    cases b
    · exact (G_all (k, false)).range_core_subset.trans
        ((GP.G₀ k).shiftFrame_range_subset (GP.v₂ k) (GP.r₀ k) (GP.hr₀ k) (GP.hb₂ k))
    · exact (G_all (k, true)).range_core_subset.trans
        ((GP.G₀ k).shiftFrame_range_subset (GP.v₁ k) (GP.r₀ k) (GP.hr₀ k) (GP.hb₁ k))
  let v₁_cl : Col.χ → ClosedD2 := fun k => ⟨GP.v₁ k, mem_closedBall_zero_iff.mpr (by linarith [GP.hb₁ k, GP.hr₀ k])⟩
  let v₂_cl : Col.χ → ClosedD2 := fun k => ⟨GP.v₂ k, mem_closedBall_zero_iff.mpr (by linarith [GP.hb₂ k, GP.hr₀ k])⟩

  -- Step 5: Guide-tube endpoints and oriented guide tubes (`exists_step3NeckGuideTubes_oriented`).
  let pair : Col.χ → A'.ι ⊕ A'.κ := fun k => Sum.inr (Col.pairY k)
  let lp : Col.χ × Bool → SphereS2 := fun q => if q.2 then northPoleS2 else southPoleS2
  let gp : Col.χ × Bool → SphereS2 := fun _ => southPoleS2
  let L_end : Col.χ × Bool → M := fun q => (L₀ q.1).core (lp q)
  let G_end : Col.χ × Bool → M := fun q => (G_all q).core southPoleS2
  have hL_end_arch (k : Col.χ) (b : Bool) :
      L_end (k, b) = X.C.φ k (archSheet4D (WithLp.toLp 2 ![(0 : ℝ), if b then -R else R])) := by
    cases b
    · change (L₀ k).core southPoleS2 = _
      rw [hL₀_S k, hqS_eq k, hpb k]; rfl
    · change (L₀ k).core northPoleS2 = _
      rw [hL₀_N k, hqN_eq k, hpa k]; rfl
  have hL_end_in_att (q : Col.χ × Bool) : L_end q ∈ Set.range (X.S_sys.sph (pair q.1)).core := by
    rw [X.hs]
    cases hqb : q.2
    · exact ⟨qS q.1, by change (A'.att (Col.pairY q.1)).core (qS q.1) = (L₀ q.1).core (if q.2 then _ else _)
                        rw [hqb]; exact (hL₀_S q.1).symm⟩
    · exact ⟨qN q.1, by change (A'.att (Col.pairY q.1)).core (qN q.1) = (L₀ q.1).core (if q.2 then _ else _)
                        rw [hqb]; exact (hL₀_N q.1).symm⟩
  have hG_end_in_att (q : Col.χ × Bool) : G_end q ∈ Set.range (X.S_sys.sph (pair q.1)).core := by
    rw [X.hs]
    cases hqb : q.2
    · have h := (GP.G₀_pole_in_att q.1 (v₂_cl q.1)).1
      have heq : G_end q = (GP.G₀ q.1).framing (southPoleS2, v₂_cl q.1) := by
        change (G_all (q.1, q.2)).core southPoleS2 = _
        rw [hqb, hG_all_core_eq]; exact (GP.G₀ q.1).extMap_eq southPoleS2 (v₂_cl q.1)
      rw [heq]; exact h
    · have h := (GP.G₀_pole_in_att q.1 (v₁_cl q.1)).1
      have heq : G_end q = (GP.G₀ q.1).framing (southPoleS2, v₁_cl q.1) := by
        change (G_all (q.1, q.2)).core southPoleS2 = _
        rw [hqb, hG_all_core_eq]; exact (GP.G₀ q.1).extMap_eq southPoleS2 (v₁_cl q.1)
      rw [heq]; exact h
  have hL_end_good (q : Col.χ × Bool) :
      L_end q ∉ ((⋃ j ∈ ({j : A'.ι ⊕ A'.κ | j ≠ pair q.1} : Set (A'.ι ⊕ A'.κ)),
        Set.range (X.S_sys.sph j).core) ∪ X.S_sys.ObsCol) := by
    rcases q with ⟨k, b⟩
    have hR0 : 0 ≤ R := by linarith
    set s : ℝ := if b then -R else R
    have hs_abs : |s| = R := by cases b <;> simp [s, abs_neg, abs_of_nonneg hR0]
    have hthick : archSheet4D (WithLp.toLp 2 ![(0 : ℝ), s]) ∈ whitneyModelOuterThickOpen :=
      archSheet4D_mem_whitneyModelOuterThickOpen_c7 hR0 hRhi s hs_abs
    have hnotcol : archSheet4D (WithLp.toLp 2 ![(0 : ℝ), s]) ∉ whitneyModelOuterCollar :=
      archSheet4D_notMem_whitneyModelOuterCollar_c7 hRlo s hs_abs
    have hpt : L_end (k, b) = X.C.φ k (archSheet4D (WithLp.toLp 2 ![(0 : ℝ), s])) := hL_end_arch k b
    rintro (hsph | hcol)
    · rcases mem_iUnion₂.mp hsph with ⟨j, hjne, hjmem⟩
      rw [X.hs] at hjmem
      cases j with
      | inl x =>
        by_cases hx : x = Col.pairX k
        · subst hx
          have hB : L_end (k, b) ∈ X.C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1 = 1 ∧ z 2 = 0} := by
            rw [← X.C.φ_B_thick k]; exact ⟨hjmem, hpt ▸ ⟨_, hthick, rfl⟩⟩
          rcases hB with ⟨z, ⟨hzth, hz1, _⟩, hzEq⟩
          have hz_eq : z = archSheet4D (WithLp.toLp 2 ![(0 : ℝ), s]) := congrArg Subtype.val
            ((X.C.φ_open k).injective (show X.C.φ k (⟨z, hzth⟩ : whitneyModelOuterThickOpen).1 =
              X.C.φ k (⟨_, hthick⟩ : whitneyModelOuterThickOpen).1 from hzEq.trans hpt))
          rw [hz_eq] at hz1
          simp [archSheet4D] at hz1
        · exact Set.disjoint_left.mp (X.C.φ_otherB_thick k x hx) hjmem (hpt ▸ ⟨_, hthick, rfl⟩)
      | inr y =>
        have hyne : y ≠ Col.pairY k := fun h => hjne (congrArg Sum.inr h)
        exact Set.disjoint_left.mp (X.C.φ_otherA_thick k y hyne) hjmem (hpt ▸ ⟨_, hthick, rfl⟩)
    · rcases mem_iUnion.mp hcol with ⟨l, hl⟩
      rw [X.hc l] at hl
      rcases hl with ⟨z, hzcol, hzEq⟩
      by_cases hlk : l = k
      · subst hlk
        have hz_eq : z = archSheet4D (WithLp.toLp 2 ![(0 : ℝ), s]) := congrArg Subtype.val
          ((X.C.φ_open l).injective (show X.C.φ l (⟨z, whitneyModelOuterCollar_subset_outerThickOpen' hzcol⟩ :
              whitneyModelOuterThickOpen).1 =
            X.C.φ l (⟨_, hthick⟩ : whitneyModelOuterThickOpen).1 from hzEq.trans hpt))
        exact hnotcol (hz_eq ▸ hzcol)
      · exact Set.disjoint_left.mp (X.C.φ_pw hlk) ⟨z, whitneyModelOuterCollar_subset_outerThickOpen' hzcol, hzEq⟩
          (hpt ▸ ⟨_, hthick, rfl⟩)
  have hG_end_good (q : Col.χ × Bool) :
      G_end q ∉ ((⋃ j ∈ ({j : A'.ι ⊕ A'.κ | j ≠ pair q.1} : Set (A'.ι ⊕ A'.κ)),
        Set.range (X.S_sys.sph j).core) ∪ X.S_sys.ObsCol) := by
    have hnot : G_end q ∉ Ocol ∪
        ⋃ j ∈ ({j : A'.ι ⊕ A'.κ | j ≠ Sum.inr (Col.pairY q.1)} : Set (A'.ι ⊕ A'.κ)),
          Set.range (SmoothOuterCollarSystem.sph A'.belt A'.att j).core := by
      cases hqb : q.2
      · have heq : G_end q = (GP.G₀ q.1).framing (southPoleS2, v₂_cl q.1) := by
          change (G_all (q.1, q.2)).core southPoleS2 = _
          rw [hqb, hG_all_core_eq]; exact (GP.G₀ q.1).extMap_eq southPoleS2 (v₂_cl q.1)
        rw [heq]; exact (GP.G₀_pole_in_att q.1 (v₂_cl q.1)).2
      · have heq : G_end q = (GP.G₀ q.1).framing (southPoleS2, v₁_cl q.1) := by
          change (G_all (q.1, q.2)).core southPoleS2 = _
          rw [hqb, hG_all_core_eq]; exact (GP.G₀ q.1).extMap_eq southPoleS2 (v₁_cl q.1)
        rw [heq]; exact (GP.G₀_pole_in_att q.1 (v₁_cl q.1)).2
    rintro (hsph | hcol)
    · rw [X.hs] at hsph; exact hnot (Or.inr hsph)
    · rcases mem_iUnion.mp hcol with ⟨l, hl⟩
      rw [X.hc l] at hl
      rcases hl with ⟨z, hzcol, hzEq⟩
      exact hnot (Or.inl (mem_iUnion.mpr ⟨l, subset_closure (X.hsub l
        ⟨z, whitneyModelOuterCollar_subset_outerThickOpen' hzcol, hzEq⟩)⟩))
  have hL_end_inj : Function.Injective L_end := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hEq
    have hk : k₁ = k₂ := by
      by_contra hne
      have h1 : L_end (k₁, b₁) ∈ X.C.φ k₁ '' whitneyModelOuterThickOpen :=
        hL₀_range_thick k₁ ⟨(lp (k₁, b₁), z₀), rfl⟩
      have h2 : L_end (k₂, b₂) ∈ X.C.φ k₂ '' whitneyModelOuterThickOpen :=
        hL₀_range_thick k₂ ⟨(lp (k₂, b₂), z₀), rfl⟩
      rw [← hEq] at h2
      exact Set.disjoint_left.mp (X.C.φ_pw hne) h1 h2
    subst hk
    have hlp : lp (k₁, b₁) = lp (k₁, b₂) := (Prod.mk.inj (hL₀_inj k₁ hEq)).1
    cases b₁ <;> cases b₂
    · rfl
    · exfalso; have h2 := congrArg (fun w : SphereS2 => w.1 2) hlp; norm_num [lp, northPoleS2, southPoleS2] at h2
    · exfalso; have h2 := congrArg (fun w : SphereS2 => w.1 2) hlp; norm_num [lp, northPoleS2, southPoleS2] at h2
    · rfl
  have hG_end_inj : Function.Injective G_end := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hEq
    have hGe (k : Col.χ) (b : Bool) : G_end (k, b) = (GP.G₀ k).framing (southPoleS2, if b then v₁_cl k else v₂_cl k) := by
      cases b
      · change (G_all (k, false)).core southPoleS2 = (GP.G₀ k).framing (southPoleS2, v₂_cl k)
        rw [hG_all_core_eq]; exact (GP.G₀ k).extMap_eq southPoleS2 (v₂_cl k)
      · change (G_all (k, true)).core southPoleS2 = (GP.G₀ k).framing (southPoleS2, v₁_cl k)
        rw [hG_all_core_eq]; exact (GP.G₀ k).extMap_eq southPoleS2 (v₁_cl k)
    rw [hGe k₁ b₁, hGe k₂ b₂] at hEq
    have hk : k₁ = k₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (GP.G₀_pole_pw hne)
        ⟨if b₁ then v₁_cl k₁ else v₂_cl k₁, rfl⟩ ⟨if b₂ then v₁_cl k₂ else v₂_cl k₂, hEq.symm⟩
    subst hk
    have hv := GP.G₀_pole_inj k₁ hEq
    cases b₁ <;> cases b₂
    · rfl
    · exact (GP.hv_ne k₁ (congrArg Subtype.val hv).symm).elim
    · exact (GP.hv_ne k₁ (congrArg Subtype.val hv)).elim
    · rfl
  have hLG_ne : ∀ q t : Col.χ × Bool, L_end q ≠ G_end t := fun q t hEq => by
    have hmem : L_end q ∈ Ocol := hL₀_core_Ocol q.1 ⟨lp q, rfl⟩
    rw [hEq] at hmem
    exact GP.G₀_avoid_Ocol t.1 (hG_all_range_sub t ⟨southPoleS2, rfl⟩) hmem
  obtain ⟨x_ep, hx_ep_eq, hx_ep_reg, hx_ep_inj⟩ := exists_step3NeckGuideEndpointParams X.S_sys pair
    L_end G_end hL_end_in_att hG_end_in_att hL_end_good hG_end_good
    (step3NeckEndpoint_injective hL_end_inj hG_end_inj hLG_ne)
  have hpair_fin : ∀ i : A'.ι ⊕ A'.κ, {k : Col.χ | pair k = i}.Finite := by
    intro i
    cases i with
    | inl x =>
      have hempty : {k : Col.χ | pair k = Sum.inl x} = ∅ := by ext k; simp [pair]
      rw [hempty]; exact Set.finite_empty
    | inr y =>
      have hfin_K : {k : Col.χ | (Col.K_coll k ∩ Set.range (A'.att y).core).Nonempty}.Finite :=
        Col.K_coll_lf.finite_nonempty_inter_compact (isCompact_range (A'.att y).core.continuous)
      refine hfin_K.subset fun k hk => ?_
      have hky : Col.pairY k = y := Sum.inr.inj hk
      refine ⟨(L₀ k).core northPoleS2,
        Col.coll_sub_K k (X.hsub k (hL₀_range_thick k ⟨(northPoleS2, z₀), rfl⟩)), ?_⟩
      rw [← hky]; exact ⟨qN k, (hL₀_N k).symm⟩
  have hguide_ne : ∀ i : A'.ι ⊕ A'.κ, (step3GuideRegion X.S_sys i).Nonempty := by
    intro i
    refine ⟨G_dual.s_dual i, ?_⟩
    change (X.S_sys.sph i).core (G_dual.s_dual i) ∉ _
    rw [X.hs]
    rintro (hsph | hcol)
    · exact G_dual.hit_out_sph i hsph
    · rcases mem_iUnion.mp hcol with ⟨l, hl⟩
      rw [X.hc l] at hl
      rcases hl with ⟨z, hzcol, hzEq⟩
      exact Set.disjoint_left.mp (Col.coll_disj_dual l i)
        (subset_closure (X.hsub l ⟨z, whitneyModelOuterCollar_subset_outerThickOpen' hzcol, hzEq⟩))
        ⟨G_dual.pole i, (G_dual.hit i).symm⟩
  have hguide_proper : ∀ i : A'.ι ⊕ A'.κ, (step3GuideRegion X.S_sys i)ᶜ.Nonempty := by
    intro i
    cases i with
    | inl x =>
      refine ⟨θ_S x, ?_⟩
      change ¬ ((X.S_sys.sph (Sum.inl x)).core (θ_S x) ∉ _)
      push Not; left; rw [X.hs]
      refine mem_iUnion₂.mpr ⟨Sum.inr (A'.perm x), by simp, ?_⟩
      exact ⟨θ_T x, (hpT x).trans (hpS x).symm⟩
    | inr y =>
      refine ⟨θ_T (A'.perm.symm y), ?_⟩
      change ¬ ((X.S_sys.sph (Sum.inr y)).core (θ_T (A'.perm.symm y)) ∉ _)
      push Not; left; rw [X.hs]
      refine mem_iUnion₂.mpr ⟨Sum.inl (A'.perm.symm y), by simp, ?_⟩
      have hp' := hpT (A'.perm.symm y)
      rw [A'.perm.apply_symm_apply] at hp'
      exact ⟨θ_S (A'.perm.symm y), (hpS (A'.perm.symm y)).trans hp'.symm⟩
  have hL_only : ∀ (k : Col.χ) (w : SphereS2) (i : A'.ι ⊕ A'.κ),
      (L₀ k).core w ∈ Set.range (X.S_sys.sph i).core → i = pair k ∧ ∃ b : Bool, w = lp (k, b) := by
    intro k w i hi
    rw [X.hs] at hi
    have hw_th : (L₀ k).core w ∈ X.C.φ k '' whitneyModelOuterThickOpen :=
      hL₀_range_thick k ⟨(w, z₀), rfl⟩
    cases i with
    | inl x =>
      exfalso
      have hKW_mem : (I₁.L k).framing (Φ_align.toHomeomorph w, z₀) ∈ X.C.K_W :=
        Or.inl (mem_iUnion.mpr ⟨Sum.inl x, hi⟩)
      have hInAtt : (L₀ k).core w ∈ Set.range (A'.att (Col.pairY k)).core := hKW k _ z₀ hKW_mem
      rcases (hL₀_arch k w).mp hInAtt with rfl | rfl
      · exact hL_end_good (k, true) (Or.inl (mem_iUnion₂.mpr ⟨Sum.inl x, by simp [pair], by rw [X.hs]; exact hi⟩))
      · exact hL_end_good (k, false) (Or.inl (mem_iUnion₂.mpr ⟨Sum.inl x, by simp [pair], by rw [X.hs]; exact hi⟩))
    | inr y =>
      have hy : y = Col.pairY k := by
        by_contra hne
        exact Set.disjoint_left.mp (X.C.φ_otherA_thick k y hne) hi hw_th
      subst hy
      rcases (hL₀_arch k w).mp hi with rfl | rfl
      · exact ⟨rfl, true, rfl⟩
      · exact ⟨rfl, false, rfl⟩
  have hG_only : ∀ (q : Col.χ × Bool) (w : SphereS2) (i : A'.ι ⊕ A'.κ),
      (G_all q).core w ∈ Set.range (X.S_sys.sph i).core → i = pair q.1 ∧ w = gp q := by
    intro q w i hi
    rw [X.hs] at hi
    have hGe (w' : SphereS2) : (G_all q).core w' = (GP.G₀ q.1).framing (w', if q.2 then v₁_cl q.1 else v₂_cl q.1) := by
      rcases q with ⟨k, b⟩
      cases b
      · change (G_all (k, false)).core w' = (GP.G₀ k).framing (w', v₂_cl k)
        rw [hG_all_core_eq]; exact (GP.G₀ k).extMap_eq w' (v₂_cl k)
      · change (G_all (k, true)).core w' = (GP.G₀ k).framing (w', v₁_cl k)
        rw [hG_all_core_eq]; exact (GP.G₀ k).extMap_eq w' (v₁_cl k)
    rw [hGe w] at hi
    have hw : w = southPoleS2 := by
      by_contra hne
      exact GP.G₀_avoid_Osph_off_pole q.1 w _ hne (mem_iUnion.mpr ⟨i, hi⟩)
    subst hw
    have hi_eq : i = Sum.inr (Col.pairY q.1) := by
      by_contra hne
      exact (GP.G₀_pole_in_att q.1 _).2 (Or.inr (mem_iUnion₂.mpr ⟨i, hne, hi⟩))
    exact ⟨hi_eq, rfl⟩
  have hL₀_lf : LocallyFinite (fun k : Col.χ => Set.range (L₀ k).core) :=
    X.C.φ_lf.subset fun k => (L₀ k).range_core_subset.trans (hL₀_range_thick k)
  have hG_all_lf : LocallyFinite (fun q : Col.χ × Bool => Set.range (G_all q).core) := by
    intro m
    obtain ⟨U₀, hU₀, hfin⟩ := GP.G₀_lf m
    refine ⟨U₀, hU₀, (hfin.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset ?_⟩
    rintro ⟨k, b⟩ ⟨y, hyG, hyU⟩
    exact ⟨⟨y, hG_all_range_sub (k, b) hyG, hyU⟩, mem_univ b⟩
  let Disc : Set M := ⋃ l : Col.χ, Set.range (I₁.discCInf l).core
  have hDisc_cl : IsClosed Disc :=
    hdisc_core_lf.isClosed_iUnion fun l => (isCompact_range (I₁.discCInf l).core.continuous).isClosed
  have hDisc_disj : ∀ i : A'.ι ⊕ A'.κ, Disjoint Disc (Set.range (X.S_sys.sph i).core) := by
    intro i
    rw [Set.disjoint_left, X.hs]
    rintro y hyD hyS
    rcases mem_iUnion.mp hyD with ⟨l, u, rfl⟩
    exact hdisc_avoid_Osph l u (mem_iUnion.mpr ⟨i, hyS⟩)
  let UL : Col.χ × Bool → Set SphereS2 := fun q => if q.2 then {w | 0 < w.1 2} else {w | w.1 2 < 0}
  let UG : Col.χ × Bool → Set SphereS2 := fun _ => {w | w.1 2 < 0}
  have hUL_open (q : Col.χ × Bool) : IsOpen (UL q) := by
    cases hqb : q.2
    · change IsOpen (if q.2 then _ else _); rw [hqb]
      exact isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
    · change IsOpen (if q.2 then _ else _); rw [hqb]
      exact isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
  have hUG_open (q : Col.χ × Bool) : IsOpen (UG q) :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
  have hUL_hit (q : Col.χ × Bool) : lp q ∈ UL q := by
    cases hqb : q.2 <;> simp [lp, UL, hqb, northPoleS2, southPoleS2]
  have hUG_hit (q : Col.χ × Bool) : gp q ∈ UG q := by
    simp [gp, UG, southPoleS2]
  obtain ⟨V, ρ_g, E_g, inv_g, ε_g, hV_cpt, hV_pw, hV_lf, hV_obs, hE_spec⟩ :=
    exists_step3NeckGuideTubes_oriented orient X.S_sys pair L₀ G_all lp gp x_ep
      hpair_fin hx_ep_inj hx_ep_reg hguide_ne hguide_proper
      (fun q => by rw [hx_ep_eq q q.2]; simp [step3NeckEndpoint, L_end])
      (fun q => by rw [hx_ep_eq q (!q.2)]; cases hqb : q.2 <;> simp [step3NeckEndpoint, G_end, gp, hqb])
      hL_only hG_only hL₀_lf hG_all_lf Disc hDisc_cl hDisc_disj UL UG hUL_open hUG_open hUL_hit hUG_hit

  -- Step 6: Build the four cap frame charts and normalized `NeckBlendData_A6` (`D₁ k`, `D₂ k`) for every `k`.
  let F₁₀ : Col.χ → Euc4 → M := fun k =>
    step3CapFrameMap (GP.G₀ k) neckSouthStereoInv (GP.v₁ k) (ContinuousLinearEquiv.refl ℝ (Euc 2))
  let F₁₁ : Col.χ → Euc4 → M := fun k =>
    step3CapFrameMap (L₀ k) (neckGnomonicInv 1) 0 reflectV1Euc2CLE
  let F₂₀ : Col.χ → Euc4 → M := fun k =>
    step3CapFrameMap (L₀ k) (neckGnomonicInv (-1)) 0 (ContinuousLinearEquiv.refl ℝ (Euc 2))
  let F₂₁ : Col.χ → Euc4 → M := fun k =>
    step3CapFrameMap (GP.G₀ k) neckSouthStereoInv (GP.v₂ k) (reflectV1Euc2CLE.trans reflectV0Euc2CLE)

  have hG_x_eq (k : Col.χ) (b : Bool) :
      (A'.att (Col.pairY k)).core (x_ep (k, b) (!b)) = (G_all (k, b)).core southPoleS2 := by
    have h := hx_ep_eq (k, b) (!b)
    rw [X.hs] at h
    dsimp only [pair, SmoothOuterCollarSystem.sph] at h
    cases b <;> simpa [step3NeckEndpoint, G_end] using h
  have hL_x_eq (k : Col.χ) (b : Bool) :
      (A'.att (Col.pairY k)).core (x_ep (k, b) b) = (L₀ k).core (lp (k, b)) := by
    have h := hx_ep_eq (k, b) b
    rw [X.hs] at h
    dsimp only [pair, SmoothOuterCollarSystem.sph] at h
    simpa [step3NeckEndpoint, L_end] using h
  have hx_eq_qN (k : Col.χ) : x_ep (k, true) true = qN k :=
    A'.hatt_inj (Col.pairY k) ((hL_x_eq k true).trans (hL₀_N k))
  have hx_eq_qS (k : Col.χ) : x_ep (k, false) false = qS k :=
    A'.hatt_inj (Col.pairY k) ((hL_x_eq k false).trans (hL₀_S k))

  -- Obtain concrete normalized blend data for Neck 1 `(k, true)` and Neck 2 `(k, false)`.
  have hblend₁_ex (k : Col.χ) :
      ∃ (D_nf : Euc4 ≃ₜ Euc4) (ρ_box : ℝ) (B : NeckBlendData_A6),
        0 < ρ_box ∧ ContDiff ℝ ∞ D_nf ∧ ContDiff ℝ ∞ D_nf.symm ∧
        D_nf (step3GuideAxisParam (-1)) = step3GuideAxisParam (-1) ∧
        D_nf (step3GuideAxisParam 1) = step3GuideAxisParam 1 ∧
        (∀ z, ((D_nf z) 0 = 0 ∧ (D_nf z) 1 = 0) ↔ (z 0 = 0 ∧ z 1 = 0)) ∧
        D_nf '' step3GuideClosedBox ρ_box ⊆ Metric.thickening (ρ_g (k, true)) step3GuideAxis ∧
        ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (E_g (k, true) ∘ D_nf) ∧
        Set.InjOn (E_g (k, true) ∘ D_nf) (step3GuideClosedBox ρ_box) ∧
        (∀ z ∈ step3GuideClosedBox ρ_box,
          Function.Bijective (fderiv ℝ (chartAt Euc4 ((E_g (k, true) ∘ D_nf) z) ∘ (E_g (k, true) ∘ D_nf)) z)) ∧
        Set.InjOn B.H₀ (Metric.ball 0 B.r_H) ∧
        Set.InjOn B.H₁ (Metric.ball 0 B.r_H) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) B.r_H, D_nf (B.H₀ z) ∈ Metric.thickening (ρ_g (k, true)) step3GuideAxis) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) B.r_H, D_nf (B.H₁ z) ∈ Metric.thickening (ρ_g (k, true)) step3GuideAxis) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) B.r_H, (E_g (k, true) ∘ D_nf) (B.H₀ z) = F₁₀ k z) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) B.r_H, (E_g (k, true) ∘ D_nf) (B.H₁ z) = F₁₁ k z) ∧
        (∀ δ u, B.cap₀ δ u = δ • blendCapMap 0 u) ∧
        (∀ δ u, B.cap₁ δ u = δ • blendCapMap 1 u) := by
    obtain ⟨hρ, hEsm, hEinj, hEbij, _, hVop, hInv, hEi, hiE, hiU, hEL, hEG, _, hεpm, hEsign⟩ := hE_spec (k, true)
    simp only [↓reduceIte] at hEL hEG
    dsimp only at hEsign
    -- Cap 0: `F₁₀ k` (`G₀ k`, `neckSouthStereoInv`, `v₁ k`, `refl`)
    obtain ⟨hcap0_cd, hcap0_mem, hcap0_0, τ0, hτ0_0, hτ0_cd, hτ0_bij, hτ0_ev⟩ := neckSouthStereoInv_regular_chart
    obtain ⟨hF0_sm, hF0_0, hF0_bij, _⟩ := step3_capFrameMap_regular (GP.G₀ k) southPoleS2 (v₁_cl k)
      (ContinuousLinearEquiv.refl ℝ (Euc 2)) (GP.G₀_bij k southPoleS2 (v₁_cl k))
      neckSouthStereoInv hcap0_cd hcap0_mem hcap0_0 τ0 hτ0_0 hτ0_cd hτ0_bij hτ0_ev
    have hF0_eq : F₁₀ k 0 = E_g (k, true) (step3GuideAxisParam (-1)) := by
      dsimp only [F₁₀]; rw [hF0_0, hEG]
      change (GP.G₀ k).framing (southPoleS2, v₁_cl k) = (G_all (k, true)).core southPoleS2
      rw [hG_all_core_eq]; exact ((GP.G₀ k).extMap_eq southPoleS2 (v₁_cl k)).symm
    -- Cap 1: `F₁₁ k` (`L₀ k`, `neckGnomonicInv 1`, `0`, `reflectV1Euc2CLE`)
    obtain ⟨hcap1_cd, hcap1_mem, hcap1_0, τ1, hτ1_0, hτ1_cd, hτ1_bij, hτ1_ev⟩ := neckGnomonicInv_north_regular_chart
    obtain ⟨hF1_sm, hF1_0, hF1_bij, _⟩ := step3_capFrameMap_regular (L₀ k) northPoleS2 z₀
      reflectV1Euc2CLE (hL₀_bij k northPoleS2 z₀)
      (neckGnomonicInv 1) hcap1_cd hcap1_mem hcap1_0 τ1 hτ1_0 hτ1_cd hτ1_bij hτ1_ev
    have hF1_eq : F₁₁ k 0 = E_g (k, true) (step3GuideAxisParam 1) := by
      dsimp only [F₁₁]; rw [hF1_0, hEL]; rfl
    -- Intrinsic frame signs of `F₁₀ k` and `F₁₁ k`: both equal `-σ_L k`!
    have hF0_fsign : step3MapFrameSign orient (F₁₀ k) 0 = -σ_L k := by
      have h := step3MapFrameSign_capFrameMap_c7 orient (GP.G₀ k) southPoleS2 (v₁_cl k)
        (ContinuousLinearEquiv.refl ℝ (Euc 2)) (GP.G₀_bij k southPoleS2 (v₁_cl k))
        neckSouthStereoInv neckSouthStereoTransition neckSouthStereoTransition_zero
        neckSouthStereoTransition.differentiableAt (by rw [det_neckSouthStereoTransition]; norm_num)
        (Filter.EventuallyEq.of_eq neckSouthStereoInv_eq_transition)
      rw [det_neckSouthStereoTransition, show (ContinuousLinearEquiv.refl ℝ (Euc 2)).toLinearEquiv.toLinearMap = LinearMap.id from rfl,
        LinearMap.det_id, mul_one] at h
      rw [h, step3AnnularFrameSign_const orient (GP.G₀ k) (GP.G₀_bij k) southPoleS2 southPoleS2 (v₁_cl k) z₀,
        GP.G₀_frameSign k]
      norm_num
    have hF1_fsign : step3MapFrameSign orient (F₁₁ k) 0 = -σ_L k := by
      have h := step3MapFrameSign_capFrameMap_c7 orient (L₀ k) northPoleS2 z₀
        reflectV1Euc2CLE (hL₀_bij k northPoleS2 z₀)
        (neckGnomonicInv 1) (gnomonicToStereoN northPoleS2) (gnomonicToStereoN_zero _)
        ((contDiffAt_gnomonicToStereoN_zero _).differentiableAt (by simp))
        (by rw [det_neckGnomonicToStereoN_zero]; norm_num)
        (by
          have hev := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoN northPoleS2).symm
          have hhh (u : Euc 3) : householder3 northPoleU3 northPoleS2 u = u := by
            have hp : northPoleU3 = northPoleS2 := rfl; unfold householder3; rw [dite_eq_left hp]; rfl
          filter_upwards [hev] with u hu
          change neckGnomonicInv 1 u = sphereLocalParam4D northPoleS2 (gnomonicToStereoN northPoleS2 u)
          rw [neckGnomonicInv_eq_gnomonicN, ← hu, hhh])
      rw [det_neckGnomonicToStereoN_zero, det_reflectV1Euc2CLE] at h
      rw [h]; norm_num [σ_L]
    -- Horizontal transverse signs against `E_g (k, true)` vertical sheet: both equal `-ε_g (k, true) * s_S k`!
    have hF0_tsign : manifoldTransverseSign4D orient (F₁₀ k ∘ euc4IncL_A6)
        (fun v : Euc 2 => E_g (k, true) (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0 0 =
        -ε_g (k, true) * s_S k := by
      have ht := step3_capFrameMap_transverseSign_transport orient (GP.G₀ k) southPoleS2 (v₁_cl k)
        (ContinuousLinearEquiv.refl ℝ (Euc 2)) neckSouthStereoInv neckSouthStereoTransition
        neckSouthStereoTransition_zero neckSouthStereoTransition.differentiableAt
        (by rw [det_neckSouthStereoTransition]; norm_num)
        (Filter.EventuallyEq.of_eq neckSouthStereoInv_eq_transition)
        (fun v : Euc 2 => E_g (k, true) (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0
      rw [det_neckSouthStereoTransition] at ht
      have hA_eq : (fun u : Euc 2 => (GP.G₀ k).extMap (sphereLocalParam4D southPoleS2 u, (v₁_cl k).1)) =
          annularSphereLocalCoreMap4D (G_all (k, true)) southPoleS2 := by
        funext u
        change (GP.G₀ k).extMap (sphereLocalParam4D southPoleS2 u, GP.v₁ k) =
          (GP.G₀ k).extMap (sphereLocalParam4D southPoleS2 u, GP.v₁ k + GP.r₀ k • (0 : Euc 2))
        simp
      have hhit : annularSphereLocalCoreMap4D (G_all (k, true)) southPoleS2 (sphereLocalCoord4D southPoleS2) =
          (X.S_sys.sph (pair k)).core (x_ep (k, true) false) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, X.hs]
        exact (hG_x_eq k true).symm
      have hev := hEsign false (annularSphereLocalCoreMap4D (G_all (k, true)) southPoleS2)
        (sphereLocalCoord4D southPoleS2) hhit
      rw [ht, hA_eq]
      simp only [Bool.false_eq_true, ↓reduceIte] at hev
      rw [hev]
      have hsw := manifoldTransverseSign4D_swap_s3b orient
        (hhit.trans (annularSphereLocalCoreMap4D_apply_coord (X.S_sys.sph (pair k)) (x_ep (k, true) false)).symm)
      rw [← hsw]
      have hGP := (GP.gPos_pole_hit k).2 (x_ep (k, true) false) (hG_x_eq k true)
      have hGP' : manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (X.S_sys.sph (pair k)) (x_ep (k, true) false))
          (annularSphereLocalCoreMap4D (G_all (k, true)) southPoleS2)
          (sphereLocalCoord4D (x_ep (k, true) false)) (sphereLocalCoord4D southPoleS2) = s_S k := by
        rw [X.hs]; exact hGP
      rw [hGP']; norm_num
    have hF1_tsign : manifoldTransverseSign4D orient (F₁₁ k ∘ euc4IncL_A6)
        (fun v : Euc 2 => E_g (k, true) (step3GuideAxisParam 1 + euc4IncR_A6 v)) 0 0 =
        -ε_g (k, true) * s_S k := by
      have ht := step3_capFrameMap_transverseSign_transport orient (L₀ k) northPoleS2 z₀
        reflectV1Euc2CLE (neckGnomonicInv 1) (gnomonicToStereoN northPoleS2)
        (gnomonicToStereoN_zero _) ((contDiffAt_gnomonicToStereoN_zero _).differentiableAt (by simp))
        (by rw [det_neckGnomonicToStereoN_zero]; norm_num)
        (by
          have hev := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoN northPoleS2).symm
          have hhh (u : Euc 3) : householder3 northPoleU3 northPoleS2 u = u := by
            have hp : northPoleU3 = northPoleS2 := rfl; unfold householder3; rw [dite_eq_left hp]; rfl
          filter_upwards [hev] with u hu
          change neckGnomonicInv 1 u = sphereLocalParam4D northPoleS2 (gnomonicToStereoN northPoleS2 u)
          rw [neckGnomonicInv_eq_gnomonicN, ← hu, hhh])
        (fun v : Euc 2 => E_g (k, true) (step3GuideAxisParam 1 + euc4IncR_A6 v)) 0
      rw [det_neckGnomonicToStereoN_zero] at ht
      have hhit : annularSphereLocalCoreMap4D (L₀ k) northPoleS2 (sphereLocalCoord4D northPoleS2) =
          (X.S_sys.sph (pair k)).core (x_ep (k, true) true) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, X.hs]; exact (hL_x_eq k true).symm
      have hev := hEsign true (annularSphereLocalCoreMap4D (L₀ k) northPoleS2)
        (sphereLocalCoord4D northPoleS2) hhit
      simp only [↓reduceIte] at hev
      rw [ht]; change (if (0 : ℝ) < 1 / 4 then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L₀ k) northPoleS2)
          (fun v : Euc 2 => E_g (k, true) (step3GuideAxisParam 1 + euc4IncR_A6 v))
          (sphereLocalCoord4D northPoleS2) 0 = _
      rw [hev]
      have hsw := manifoldTransverseSign4D_swap_s3b orient
        (hhit.trans (annularSphereLocalCoreMap4D_apply_coord (X.S_sys.sph (pair k)) (x_ep (k, true) true)).symm)
      rw [← hsw]
      have hLsign : manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (X.S_sys.sph (pair k)) (x_ep (k, true) true))
          (annularSphereLocalCoreMap4D (L₀ k) northPoleS2)
          (sphereLocalCoord4D (x_ep (k, true) true)) (sphereLocalCoord4D northPoleS2) = -s_S k := by
        rw [X.hs, hx_eq_qN k]; exact hs_opp k
      rw [hLsign]; norm_num
    have htsign_ne : -ε_g (k, true) * s_S k ≠ 0 := by
      rcases hεpm with hε | hε <;> rcases hs_S_pm k with hs | hs <;> simp [hε, hs]
    exact exists_neckBlendData_from_guide_c7 orient hρ (E_g (k, true)) (inv_g (k, true))
      hEsm hEinj hEbij hVop hInv hEi hiE hiU (F₁₀ k) (F₁₁ k) hF0_sm hF1_sm hF0_eq hF1_eq
      hF0_bij hF1_bij
      (isManifoldTransverseAt_of_sign_ne_zero_c7 orient (hF0_tsign.symm ▸ htsign_ne))
      (isManifoldTransverseAt_of_sign_ne_zero_c7 orient (hF1_tsign.symm ▸ htsign_ne))
      (hF0_fsign.trans hF1_fsign.symm) (hF0_tsign.trans hF1_tsign.symm)
      0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

  have hblend₂_ex (k : Col.χ) :
      ∃ (D_nf : Euc4 ≃ₜ Euc4) (ρ_box : ℝ) (B : NeckBlendData_A6),
        0 < ρ_box ∧ ContDiff ℝ ∞ D_nf ∧ ContDiff ℝ ∞ D_nf.symm ∧
        D_nf (step3GuideAxisParam (-1)) = step3GuideAxisParam (-1) ∧
        D_nf (step3GuideAxisParam 1) = step3GuideAxisParam 1 ∧
        (∀ z, ((D_nf z) 0 = 0 ∧ (D_nf z) 1 = 0) ↔ (z 0 = 0 ∧ z 1 = 0)) ∧
        D_nf '' step3GuideClosedBox ρ_box ⊆ Metric.thickening (ρ_g (k, false)) step3GuideAxis ∧
        ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (E_g (k, false) ∘ D_nf) ∧
        Set.InjOn (E_g (k, false) ∘ D_nf) (step3GuideClosedBox ρ_box) ∧
        (∀ z ∈ step3GuideClosedBox ρ_box,
          Function.Bijective (fderiv ℝ (chartAt Euc4 ((E_g (k, false) ∘ D_nf) z) ∘ (E_g (k, false) ∘ D_nf)) z)) ∧
        Set.InjOn B.H₀ (Metric.ball 0 B.r_H) ∧
        Set.InjOn B.H₁ (Metric.ball 0 B.r_H) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) B.r_H, D_nf (B.H₀ z) ∈ Metric.thickening (ρ_g (k, false)) step3GuideAxis) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) B.r_H, D_nf (B.H₁ z) ∈ Metric.thickening (ρ_g (k, false)) step3GuideAxis) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) B.r_H, (E_g (k, false) ∘ D_nf) (B.H₀ z) = F₂₀ k z) ∧
        (∀ z ∈ Metric.ball (0 : Euc4) B.r_H, (E_g (k, false) ∘ D_nf) (B.H₁ z) = F₂₁ k z) ∧
        (∀ δ u, B.cap₀ δ u = δ • blendCapMap 1 u) ∧
        (∀ δ u, B.cap₁ δ u = δ • blendCapMap 0 u) := by
    obtain ⟨hρ, hEsm, hEinj, hEbij, _, hVop, hInv, hEi, hiE, hiU, hEL, hEG, _, hεpm, hEsign⟩ := hE_spec (k, false)
    simp only [Bool.false_eq_true, ↓reduceIte] at hEL hEG
    dsimp only at hEsign
    -- Cap 0: `F₂₀ k` (`L₀ k`, `neckGnomonicInv (-1)`, `0`, `refl`)
    obtain ⟨hcap0_cd, hcap0_mem, hcap0_0, τ0, hτ0_0, hτ0_cd, hτ0_bij, hτ0_ev⟩ := neckGnomonicInv_south_regular_chart
    obtain ⟨hF0_sm, hF0_0, hF0_bij, _⟩ := step3_capFrameMap_regular (L₀ k) southPoleS2 z₀
      (ContinuousLinearEquiv.refl ℝ (Euc 2)) (hL₀_bij k southPoleS2 z₀)
      (neckGnomonicInv (-1)) hcap0_cd hcap0_mem hcap0_0 τ0 hτ0_0 hτ0_cd hτ0_bij hτ0_ev
    have hF0_eq : F₂₀ k 0 = E_g (k, false) (step3GuideAxisParam (-1)) := by
      dsimp only [F₂₀]; rw [hF0_0, hEL]; rfl
    -- Cap 1: `F₂₁ k` (`G₀ k`, `neckSouthStereoInv`, `v₂ k`, `reflectV1.trans reflectV0`)
    obtain ⟨hcap1_cd, hcap1_mem, hcap1_0, τ1, hτ1_0, hτ1_cd, hτ1_bij, hτ1_ev⟩ := neckSouthStereoInv_regular_chart
    obtain ⟨hF1_sm, hF1_0, hF1_bij, _⟩ := step3_capFrameMap_regular (GP.G₀ k) southPoleS2 (v₂_cl k)
      (reflectV1Euc2CLE.trans reflectV0Euc2CLE) (GP.G₀_bij k southPoleS2 (v₂_cl k))
      neckSouthStereoInv hcap1_cd hcap1_mem hcap1_0 τ1 hτ1_0 hτ1_cd hτ1_bij hτ1_ev
    have hF1_eq : F₂₁ k 0 = E_g (k, false) (step3GuideAxisParam 1) := by
      dsimp only [F₂₁]; rw [hF1_0, hEG]
      change (GP.G₀ k).framing (southPoleS2, v₂_cl k) = (G_all (k, false)).core southPoleS2
      rw [hG_all_core_eq]; exact ((GP.G₀ k).extMap_eq southPoleS2 (v₂_cl k)).symm
    -- Intrinsic frame signs of `F₂₀ k` and `F₂₁ k`: both equal `-σ_L k`!
    have hF0_fsign : step3MapFrameSign orient (F₂₀ k) 0 = -σ_L k := by
      have h := step3MapFrameSign_capFrameMap_c7 orient (L₀ k) southPoleS2 z₀
        (ContinuousLinearEquiv.refl ℝ (Euc 2)) (hL₀_bij k southPoleS2 z₀)
        (neckGnomonicInv (-1)) (gnomonicToStereoS southPoleS2) (gnomonicToStereoS_zero _)
        ((contDiffAt_gnomonicToStereoS_zero _).differentiableAt (by simp))
        (by rw [det_neckGnomonicToStereoS_zero]; norm_num)
        (by
          have hev := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoS southPoleS2).symm
          have hhh (u : Euc 3) : householder3 southPoleU3 southPoleS2 u = u := by
            have hp : southPoleU3 = southPoleS2 := rfl; unfold householder3; rw [dite_eq_left hp]; rfl
          filter_upwards [hev] with u hu
          change neckGnomonicInv (-1) u = sphereLocalParam4D southPoleS2 (gnomonicToStereoS southPoleS2 u)
          rw [neckGnomonicInv_eq_gnomonicS, ← hu, hhh])
      rw [det_neckGnomonicToStereoS_zero,
        show (ContinuousLinearEquiv.refl ℝ (Euc 2)).toLinearEquiv.toLinearMap = LinearMap.id from rfl,
        LinearMap.det_id, mul_one] at h
      rw [h, step3AnnularFrameSign_const orient (L₀ k) (hL₀_bij k) southPoleS2 northPoleS2 z₀ z₀]
      norm_num [σ_L]
    have hF1_fsign : step3MapFrameSign orient (F₂₁ k) 0 = -σ_L k := by
      have h := step3MapFrameSign_capFrameMap_c7 orient (GP.G₀ k) southPoleS2 (v₂_cl k)
        (reflectV1Euc2CLE.trans reflectV0Euc2CLE) (GP.G₀_bij k southPoleS2 (v₂_cl k))
        neckSouthStereoInv neckSouthStereoTransition neckSouthStereoTransition_zero
        neckSouthStereoTransition.differentiableAt (by rw [det_neckSouthStereoTransition]; norm_num)
        (Filter.EventuallyEq.of_eq neckSouthStereoInv_eq_transition)
      rw [det_neckSouthStereoTransition, det_reflectV1_trans_reflectV0, mul_one] at h
      rw [h, step3AnnularFrameSign_const orient (GP.G₀ k) (GP.G₀_bij k) southPoleS2 southPoleS2 (v₂_cl k) z₀,
        GP.G₀_frameSign k]
      norm_num
    -- Horizontal transverse signs against `E_g (k, false)` vertical sheet: both equal `-ε_g (k, false) * s_S k`!
    have hF0_tsign : manifoldTransverseSign4D orient (F₂₀ k ∘ euc4IncL_A6)
        (fun v : Euc 2 => E_g (k, false) (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0 0 =
        -ε_g (k, false) * s_S k := by
      have ht := step3_capFrameMap_transverseSign_transport orient (L₀ k) southPoleS2 z₀
        (ContinuousLinearEquiv.refl ℝ (Euc 2)) (neckGnomonicInv (-1)) (gnomonicToStereoS southPoleS2)
        (gnomonicToStereoS_zero _) ((contDiffAt_gnomonicToStereoS_zero _).differentiableAt (by simp))
        (by rw [det_neckGnomonicToStereoS_zero]; norm_num)
        (by
          have hev := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoS southPoleS2).symm
          have hhh (u : Euc 3) : householder3 southPoleU3 southPoleS2 u = u := by
            have hp : southPoleU3 = southPoleS2 := rfl; unfold householder3; rw [dite_eq_left hp]; rfl
          filter_upwards [hev] with u hu
          change neckGnomonicInv (-1) u = sphereLocalParam4D southPoleS2 (gnomonicToStereoS southPoleS2 u)
          rw [neckGnomonicInv_eq_gnomonicS, ← hu, hhh])
        (fun v : Euc 2 => E_g (k, false) (step3GuideAxisParam (-1) + euc4IncR_A6 v)) 0
      rw [det_neckGnomonicToStereoS_zero] at ht
      have hhit : annularSphereLocalCoreMap4D (L₀ k) southPoleS2 (sphereLocalCoord4D southPoleS2) =
          (X.S_sys.sph (pair k)).core (x_ep (k, false) false) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, X.hs]; exact (hL_x_eq k false).symm
      have hev := hEsign false (annularSphereLocalCoreMap4D (L₀ k) southPoleS2)
        (sphereLocalCoord4D southPoleS2) hhit
      simp only [Bool.false_eq_true, ↓reduceIte] at hev
      rw [ht]; change (if (0 : ℝ) < -1 / 4 then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L₀ k) southPoleS2)
          (fun v : Euc 2 => E_g (k, false) (step3GuideAxisParam (-1) + euc4IncR_A6 v))
          (sphereLocalCoord4D southPoleS2) 0 = _
      rw [hev]
      have hsw := manifoldTransverseSign4D_swap_s3b orient
        (hhit.trans (annularSphereLocalCoreMap4D_apply_coord (X.S_sys.sph (pair k)) (x_ep (k, false) false)).symm)
      rw [← hsw]
      have hLsign : manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (X.S_sys.sph (pair k)) (x_ep (k, false) false))
          (annularSphereLocalCoreMap4D (L₀ k) southPoleS2)
          (sphereLocalCoord4D (x_ep (k, false) false)) (sphereLocalCoord4D southPoleS2) = s_S k := by
        rw [X.hs, hx_eq_qS k]; rfl
      rw [hLsign]; norm_num
    have hF1_tsign : manifoldTransverseSign4D orient (F₂₁ k ∘ euc4IncL_A6)
        (fun v : Euc 2 => E_g (k, false) (step3GuideAxisParam 1 + euc4IncR_A6 v)) 0 0 =
        -ε_g (k, false) * s_S k := by
      have ht := step3_capFrameMap_transverseSign_transport orient (GP.G₀ k) southPoleS2 (v₂_cl k)
        (reflectV1Euc2CLE.trans reflectV0Euc2CLE) neckSouthStereoInv neckSouthStereoTransition
        neckSouthStereoTransition_zero neckSouthStereoTransition.differentiableAt
        (by rw [det_neckSouthStereoTransition]; norm_num)
        (Filter.EventuallyEq.of_eq neckSouthStereoInv_eq_transition)
        (fun v : Euc 2 => E_g (k, false) (step3GuideAxisParam 1 + euc4IncR_A6 v)) 0
      rw [det_neckSouthStereoTransition] at ht
      have hA_eq : (fun u : Euc 2 => (GP.G₀ k).extMap (sphereLocalParam4D southPoleS2 u, (v₂_cl k).1)) =
          annularSphereLocalCoreMap4D (G_all (k, false)) southPoleS2 := by
        funext u
        change (GP.G₀ k).extMap (sphereLocalParam4D southPoleS2 u, GP.v₂ k) =
          (GP.G₀ k).extMap (sphereLocalParam4D southPoleS2 u, GP.v₂ k + GP.r₀ k • (0 : Euc 2))
        simp
      have hhit : annularSphereLocalCoreMap4D (G_all (k, false)) southPoleS2 (sphereLocalCoord4D southPoleS2) =
          (X.S_sys.sph (pair k)).core (x_ep (k, false) true) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, X.hs]; exact (hG_x_eq k false).symm
      have hev := hEsign true (annularSphereLocalCoreMap4D (G_all (k, false)) southPoleS2)
        (sphereLocalCoord4D southPoleS2) hhit
      simp only [↓reduceIte] at hev
      rw [ht, hA_eq, hev]
      have hsw := manifoldTransverseSign4D_swap_s3b orient
        (hhit.trans (annularSphereLocalCoreMap4D_apply_coord (X.S_sys.sph (pair k)) (x_ep (k, false) true)).symm)
      rw [← hsw]
      have hGP := (GP.gNeg_base_pole_hit k).2 (x_ep (k, false) true) (hG_x_eq k false)
      have hGP' : manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (X.S_sys.sph (pair k)) (x_ep (k, false) true))
          (annularSphereLocalCoreMap4D (G_all (k, false)) southPoleS2)
          (sphereLocalCoord4D (x_ep (k, false) true)) (sphereLocalCoord4D southPoleS2) = s_S k := by
        rw [X.hs]; exact hGP
      rw [hGP']; norm_num
    have htsign_ne : -ε_g (k, false) * s_S k ≠ 0 := by
      rcases hεpm with hε | hε <;> rcases hs_S_pm k with hs | hs <;> simp [hε, hs]
    exact exists_neckBlendData_from_guide_c7 orient hρ (E_g (k, false)) (inv_g (k, false))
      hEsm hEinj hEbij hVop hInv hEi hiE hiU (F₂₀ k) (F₂₁ k) hF0_sm hF1_sm hF0_eq hF1_eq
      hF0_bij hF1_bij
      (isManifoldTransverseAt_of_sign_ne_zero_c7 orient (hF0_tsign.symm ▸ htsign_ne))
      (isManifoldTransverseAt_of_sign_ne_zero_c7 orient (hF1_tsign.symm ▸ htsign_ne))
      (hF0_fsign.trans hF1_fsign.symm) (hF0_tsign.trans hF1_tsign.symm)
      1 0 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩

  choose D_nf₁ ρ_box₁ B₁ hρ_box₁ _ _ _ _ hDplane₁ hDbox₁ hE'₁_sm hE'₁_inj hE'₁_bij
    hB₁_H₀_inj hB₁_H₁_inj hB₁_H₀_U hB₁_H₁_U hB₁_F₀ hB₁_F₁ hB₁_cap₀ hB₁_cap₁ using hblend₁_ex
  choose D_nf₂ ρ_box₂ B₂ hρ_box₂ _ _ _ _ hDplane₂ hDbox₂ hE'₂_sm hE'₂_inj hE'₂_bij
    hB₂_H₀_inj hB₂_H₁_inj hB₂_H₀_U hB₂_H₁_U hB₂_F₀ hB₂_F₁ hB₂_cap₀ hB₂_cap₁ using hblend₂_ex

  -- Step 7: Retained-cap quantitative isolation, endpoint patches, and compact box clearance.
  have hret₁G_ex (k : Col.χ) := (B₁ k).exists_neck1_avoid_retained_G (hB₁_H₀_inj k) (hB₁_cap₀ k)
  choose a₁G ha₁G_pos ha₁G_le d₁G hd₁G_pos hret₁G using hret₁G_ex
  have hret₁L_ex (k : Col.χ) := (B₁ k).exists_neck1_avoid_retained_L (hB₁_H₁_inj k) (hB₁_cap₁ k)
  choose a₁L ha₁L_pos ha₁L_le d₁L hd₁L_pos hret₁L using hret₁L_ex
  have hret₂L_ex (k : Col.χ) := (B₂ k).exists_neck2_avoid_retained_L (hB₂_H₀_inj k) (hB₂_cap₀ k)
  choose a₂L ha₂L_pos ha₂L_le d₂L hd₂L_pos hret₂L using hret₂L_ex
  have hret₂G_ex (k : Col.χ) := (B₂ k).exists_neck2_avoid_retained_G (hB₂_H₁_inj k) (hB₂_cap₁ k)
  choose a₂G ha₂G_pos ha₂G_le d₂G hd₂G_pos hret₂G using hret₂G_ex

  have hpat₁G_ex (k : Col.χ) := exists_neckSouthStereo_patch (ha₁G_pos k)
  choose η₁G hη₁G_pos _ hpat₁G using hpat₁G_ex
  have hpat₁L_ex (k : Col.χ) := exists_neckGnomonic_patch (ha₁L_pos k)
  choose η₁L hη₁L_pos _ hpat₁L_N _ using hpat₁L_ex
  have hpat₂L_ex (k : Col.χ) := exists_neckGnomonic_patch (ha₂L_pos k)
  choose η₂L hη₂L_pos _ _ hpat₂L_S using hpat₂L_ex
  have hpat₂G_ex (k : Col.χ) := exists_neckSouthStereo_patch (ha₂G_pos k)
  choose η₂G hη₂G_pos _ hpat₂G using hpat₂G_ex

  let C₁G : Col.χ → Set M := fun k => (G_all (k, true)).core '' {w : SphereS2 | -1 + η₁G k ≤ w.1 2}
  let C₁L : Col.χ → Set M := fun k => (L₀ k).core '' {w : SphereS2 | w.1 2 ≤ 1 - η₁L k}
  let C₂G : Col.χ → Set M := fun k => (G_all (k, false)).core '' {w : SphereS2 | -1 + η₂G k ≤ w.1 2}
  let C₂L : Col.χ → Set M := fun k => (L₀ k).core '' {w : SphereS2 | -1 + η₂L k ≤ w.1 2}

  have hclr₁_ex (k : Col.χ) :
      ∃ ρ_b > 0, step3GuideClosedBox ρ_b ⊆ step3GuideBox (ρ_box₁ k) ∧
        (E_g (k, true) ∘ D_nf₁ k) '' step3GuideClosedBox ρ_b ⊆ (C₁G k ∪ C₁L k)ᶜ := by
    have hC₁G_cl : IsClosed (C₁G k) :=
      ((isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        continuous_subtype_val)).isCompact.image (G_all (k, true)).core.continuous).isClosed
    have hC₁L_cl : IsClosed (C₁L k) :=
      ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        continuous_subtype_val) continuous_const).isCompact.image (L₀ k).core.continuous).isClosed
    have haxis_sub : step3GuideAxis ⊆ step3GuideBox (ρ_box₁ k) := by
      rintro _ ⟨s, hs, rfl⟩
      have hs' := abs_le.mpr hs
      refine ⟨?_, ?_, ?_⟩
      · have h0 : (euc4ToEuc2Prod (step3GuideAxisParam s)).1 = 0 := by ext i; fin_cases i <;> rfl
        rw [h0, norm_zero]; exact hρ_box₁ k
      · simp [step3GuideAxisParam]; exact hρ_box₁ k
      · simp [step3GuideAxisParam]; linarith [hρ_box₁ k]
    have hclear : (E_g (k, true) ∘ D_nf₁ k) '' step3GuideAxis ⊆ (C₁G k ∪ C₁L k)ᶜ := by
      rintro _ ⟨z, ⟨s, hs, rfl⟩, rfl⟩ hbad
      have hz_box : step3GuideAxisParam s ∈ step3GuideClosedBox (ρ_box₁ k) :=
        step3GuideBox_subset_closedBox _ (haxis_sub ⟨s, hs, rfl⟩)
      have hz_U : D_nf₁ k (step3GuideAxisParam s) ∈ Metric.thickening (ρ_g (k, true)) step3GuideAxis :=
        hDbox₁ k ⟨_, hz_box, rfl⟩
      have hz_01 : (D_nf₁ k (step3GuideAxisParam s)) 0 = 0 ∧ (D_nf₁ k (step3GuideAxisParam s)) 1 = 0 :=
        (hDplane₁ k _).mpr ⟨rfl, rfl⟩
      have hEsph : E_g (k, true) (D_nf₁ k (step3GuideAxisParam s)) ∈ Set.range (X.S_sys.sph (pair k)).core :=
        ((hE_spec (k, true)).2.2.2.2.2.2.2.2.2.2.2.2.1 _ hz_U).mpr hz_01
      have hEV : E_g (k, true) (D_nf₁ k (step3GuideAxisParam s)) ∈ closure (V (k, true)) :=
        subset_closure ((hE_spec (k, true)).2.2.2.2.1 ⟨_, hz_U, rfl⟩)
      rcases hbad with ⟨w, hw, hEq⟩ | ⟨w, hw, hEq⟩
      · have hw_sp := (hG_only (k, true) w (pair k) (hEq.symm ▸ hEsph)).2
        subst hw_sp; simp [gp, southPoleS2] at hw
        linarith [hη₁G_pos k]
      · rcases (hL_only k w (pair k) (hEq.symm ▸ hEsph)).2 with ⟨b, rfl⟩
        cases b
        · have hobs : (L₀ k).core (lp (k, false)) ∈ step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k, true) :=
            Or.inr (Or.inl (mem_iUnion.mpr ⟨k, lp (k, false), fun h => by
              have h2 := h.2; norm_num [lp, UL, southPoleS2] at h2, rfl⟩))
          rw [hEq] at hobs
          exact Set.disjoint_left.mp (hV_obs (k, true)) hEV hobs
        · simp [lp, northPoleS2] at hw
          linarith [hη₁L_pos k]
    exact exists_step3GuideBox_clearance (step3GuideBox_isOpen _) haxis_sub
      (hE'₁_sm k).continuous.continuousOn (hC₁G_cl.union hC₁L_cl).isOpen_compl hclear

  have hclr₂_ex (k : Col.χ) :
      ∃ ρ_b > 0, step3GuideClosedBox ρ_b ⊆ step3GuideBox (ρ_box₂ k) ∧
        (E_g (k, false) ∘ D_nf₂ k) '' step3GuideClosedBox ρ_b ⊆ (C₂G k ∪ C₂L k)ᶜ := by
    have hC₂G_cl : IsClosed (C₂G k) :=
      ((isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        continuous_subtype_val)).isCompact.image (G_all (k, false)).core.continuous).isClosed
    have hC₂L_cl : IsClosed (C₂L k) :=
      ((isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        continuous_subtype_val)).isCompact.image (L₀ k).core.continuous).isClosed
    have haxis_sub : step3GuideAxis ⊆ step3GuideBox (ρ_box₂ k) := by
      rintro _ ⟨s, hs, rfl⟩
      have hs' := abs_le.mpr hs
      refine ⟨?_, ?_, ?_⟩
      · have h0 : (euc4ToEuc2Prod (step3GuideAxisParam s)).1 = 0 := by ext i; fin_cases i <;> rfl
        rw [h0, norm_zero]; exact hρ_box₂ k
      · simp [step3GuideAxisParam]; exact hρ_box₂ k
      · simp [step3GuideAxisParam]; linarith [hρ_box₂ k]
    have hclear : (E_g (k, false) ∘ D_nf₂ k) '' step3GuideAxis ⊆ (C₂G k ∪ C₂L k)ᶜ := by
      rintro _ ⟨z, ⟨s, hs, rfl⟩, rfl⟩ hbad
      have hz_box : step3GuideAxisParam s ∈ step3GuideClosedBox (ρ_box₂ k) :=
        step3GuideBox_subset_closedBox _ (haxis_sub ⟨s, hs, rfl⟩)
      have hz_U : D_nf₂ k (step3GuideAxisParam s) ∈ Metric.thickening (ρ_g (k, false)) step3GuideAxis :=
        hDbox₂ k ⟨_, hz_box, rfl⟩
      have hz_01 : (D_nf₂ k (step3GuideAxisParam s)) 0 = 0 ∧ (D_nf₂ k (step3GuideAxisParam s)) 1 = 0 :=
        (hDplane₂ k _).mpr ⟨rfl, rfl⟩
      have hEsph : E_g (k, false) (D_nf₂ k (step3GuideAxisParam s)) ∈ Set.range (X.S_sys.sph (pair k)).core :=
        ((hE_spec (k, false)).2.2.2.2.2.2.2.2.2.2.2.2.1 _ hz_U).mpr hz_01
      have hEV : E_g (k, false) (D_nf₂ k (step3GuideAxisParam s)) ∈ closure (V (k, false)) :=
        subset_closure ((hE_spec (k, false)).2.2.2.2.1 ⟨_, hz_U, rfl⟩)
      rcases hbad with ⟨w, hw, hEq⟩ | ⟨w, hw, hEq⟩
      · have hw_sp := (hG_only (k, false) w (pair k) (hEq.symm ▸ hEsph)).2
        subst hw_sp; simp [gp, southPoleS2] at hw
        linarith [hη₂G_pos k]
      · rcases (hL_only k w (pair k) (hEq.symm ▸ hEsph)).2 with ⟨b, rfl⟩
        cases b
        · simp [lp, southPoleS2] at hw
          linarith [hη₂L_pos k]
        · have hobs : (L₀ k).core (lp (k, true)) ∈ step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k, false) :=
            Or.inr (Or.inl (mem_iUnion.mpr ⟨k, lp (k, true), fun h => by
              have h2 := h.2; norm_num [lp, UL, northPoleS2] at h2, rfl⟩))
          rw [hEq] at hobs
          exact Set.disjoint_left.mp (hV_obs (k, false)) hEV hobs
    exact exists_step3GuideBox_clearance (step3GuideBox_isOpen _) haxis_sub
      (hE'₂_sm k).continuous.continuousOn (hC₂G_cl.union hC₂L_cl).isOpen_compl hclear

  choose ρ_b1 hρ_b1_pos hρ_b1_sub hclr₁ using hclr₁_ex
  choose ρ_b2 hρ_b2_pos hρ_b2_sub hclr₂ using hclr₂_ex

  -- Step 8: Build per-index neck guide builder (`exists_smoothNeckData_from_guides`) + shaft nonvanishing.
  have hneck_ex (k : Col.χ) :=
    exists_smoothNeckData_from_guides (GP.G₀ k) (L₀ k) (GP.v₁ k) (GP.v₂ k) (B₁ k) (B₂ k)
      (E_g (k, true) ∘ D_nf₁ k) (E_g (k, false) ∘ D_nf₂ k) (hE'₁_sm k) (hE'₂_sm k)
      (hE'₁_inj k) (hE'₂_inj k) (hE'₁_bij k) (hE'₂_bij k) (hρ_b1_pos k) (hρ_b2_pos k)
      ((step3GuideBox_subset_closedBox _).trans ((hρ_b1_sub k).trans (step3GuideBox_subset_closedBox _)))
      ((step3GuideBox_subset_closedBox _).trans ((hρ_b2_sub k).trans (step3GuideBox_subset_closedBox _)))
      (fun _ _ _ => Set.notMem_empty _) (fun _ _ _ => Set.notMem_empty _)
      (hB₁_cap₀ k) (hB₁_cap₁ k) (hB₂_cap₀ k) (hB₂_cap₁ k)
      (hB₁_F₀ k) (hB₁_F₁ k) (hB₂_F₀ k) (hB₂_F₁ k)
  choose δ₀_n hδ₀_n_pos ε₀_n hε₀_n_pos hε₀_n_le hneck_build using hneck_ex

  have hsh₁_ex (k : Col.χ) := (B₁ k).exists_neckBlend_in_guide (E_g (k, true) ∘ D_nf₁ k) (hE'₁_sm k)
    (hE'₁_inj k) (hE'₁_bij k) (hρ_b1_pos k)
    ((step3GuideBox_subset_closedBox _).trans ((hρ_b1_sub k).trans (step3GuideBox_subset_closedBox _)))
  choose d_sh1 hd_sh1_pos hsh₁_spec using hsh₁_ex
  have hsh₂_ex (k : Col.χ) := (B₂ k).exists_neckBlend_in_guide (E_g (k, false) ∘ D_nf₂ k) (hE'₂_sm k)
    (hE'₂_inj k) (hE'₂_bij k) (hρ_b2_pos k)
    ((step3GuideBox_subset_closedBox _).trans ((hρ_b2_sub k).trans (step3GuideBox_subset_closedBox _)))
  choose d_sh2 hd_sh2_pos hsh₂_spec using hsh₂_ex

  -- Step 9: Choose `δ k`, build `Ψ k` and thin width `η_L k`, choose `ε k` and `r_final k = δ k * ε k`.
  let δ : Col.χ → ℝ := fun k =>
    min (min (δ₀_n k) (GP.δ_zone k))
      (min (min (d₁G k) (d₁L k)) (min (min (d₂L k) (d₂G k)) (min (d_sh1 k) (d_sh2 k))))
  have hδ_pos (k : Col.χ) : 0 < δ k :=
    lt_min (lt_min (hδ₀_n_pos k) (GP.hδ_zone_pos k))
      (lt_min (lt_min (hd₁G_pos k) (hd₁L_pos k)) (lt_min (lt_min (hd₂L_pos k) (hd₂G_pos k)) (lt_min (hd_sh1_pos k) (hd_sh2_pos k))))
  have hΨ_ex (k : Col.χ) := exists_neckPoleStretch (δ k) (hδ_pos k)
  choose Ψ hΨ_to hΨ_N hΨ_S hΨ_eq using hΨ_ex
  obtain ⟨η_L, hη_L_pos, hI_adapt⟩ :=
    adapt_poleAligned_L_c7 orient X.C X.S_big I₁ hKW hdiag_L a b harch Φ_align hΦN hΦS hΦeq
      Ψ hΨ_N hΨ_S hΨ_eq

  let ε : Col.χ → ℝ := fun k =>
    min (min (ε₀_n k) (min (B₁ k).ε (B₂ k).ε))
      (min (min (η_L k) (min (GP.r₀ k) 1)) (1 / 16) / δ k)
  have hε_pos (k : Col.χ) : 0 < ε k :=
    lt_min (lt_min (hε₀_n_pos k) (lt_min (B₁ k).ε_pos (B₂ k).ε_pos))
      (div_pos (lt_min (lt_min (hη_L_pos k) (lt_min (GP.hr₀ k) one_pos)) (by norm_num)) (hδ_pos k))
  let r_final : Col.χ → ℝ := fun k => δ k * ε k
  have hr_final_pos (k : Col.χ) : 0 < r_final k := mul_pos (hδ_pos k) (hε_pos k)
  have hr_le_min (k : Col.χ) : r_final k ≤ min (min (η_L k) (min (GP.r₀ k) 1)) (1 / 16) := by
    have h1 : ε k ≤ min (min (η_L k) (min (GP.r₀ k) 1)) (1 / 16) / δ k := min_le_right _ _
    dsimp only [r_final]
    have h2 := mul_le_mul_of_nonneg_left h1 (hδ_pos k).le
    rwa [mul_div_cancel₀ _ (hδ_pos k).ne'] at h2
  have hr_le_ηL (k : Col.χ) : r_final k ≤ η_L k :=
    (hr_le_min k).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_le_r₀ (k : Col.χ) : r_final k ≤ GP.r₀ k :=
    (hr_le_min k).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_le_1 (k : Col.χ) : r_final k ≤ 1 :=
    (hr_le_min k).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hb₀_f (k : Col.χ) : ‖(0 : Euc 2)‖ + r_final k ≤ 1 := by simpa using hr_le_1 k
  have hb₁_f (k : Col.χ) : ‖GP.v₁ k‖ + r_final k ≤ 1 := by linarith [GP.hb₁ k, hr_le_r₀ k]
  have hb₂_f (k : Col.χ) : ‖GP.v₂ k‖ + r_final k ≤ 1 := by linarith [GP.hb₂ k, hr_le_r₀ k]

  -- Build `Φ_δ k`, `Φ_δ_neg k`, `I_final`, and the actual double-tube neck family `N k`.
  have hΦδ_ex (k : Col.χ) := exists_mobiusBoostZDiffeo (mobiusSouthParam_abs_lt_one (hδ_pos k))
  choose Φ_δ hΦδ_to _ using hΦδ_ex
  have hΦδn_ex (k : Col.χ) := exists_mobiusBoostZDiffeo (by rw [abs_neg]; exact mobiusSouthParam_abs_lt_one (hδ_pos k))
  choose Φ_δ_neg hΦδn_to _ using hΦδn_ex
  obtain ⟨I_final, hI_final_disc, hI_final_L⟩ := hI_adapt r_final hr_final_pos hr_le_ηL hr_le_1

  have hN_ex (k : Col.χ) :=
    hneck_build k (δ k) (hδ_pos k) ((min_le_left _ _).trans (min_le_left _ _))
      (ε k) (hε_pos k) ((min_le_left _ _).trans (min_le_left _ _))
      (Φ_δ k) (Ψ k) (hΦδ_to k) (hΨ_to k) (hb₀_f k) (hb₁_f k) (hb₂_f k) (hr_final_pos k)
  choose N hN_ε₁ hN_ε₂ hN_ψ₁ hN_ψ₂ hN_inj₁ hN_inj₂ hN_box₁ hN_box₂ using hN_ex

  -- Shorthands matching `SmoothDoubleTubedCliffordNeckFamily` fields cleanly!
  let G_final : Col.χ → AnnularCInfFramedSphere M ∅ := fun k => (GP.G₀ k).reparamS2 (Φ_δ k)
  let L_final : Col.χ → AnnularCInfFramedSphere M ∅ := fun k =>
    ((L₀ k).reparamS2 (Ψ k)).shiftFrame 0 (r_final k) (hr_final_pos k) (hb₀_f k)
  have hL_final_eq (k : Col.χ) : I_final.L k = L_final k := hI_final_L k
  have hL_final_core_eq (k : Col.χ) (w : SphereS2) :
      (L_final k).core w = (L₀ k).core ((Ψ k).toHomeomorph w) := by
    change ((L₀ k).reparamS2 (Ψ k)).framing (w, ⟨0 + r_final k • 0, _⟩) = _
    simp only [smul_zero, add_zero]
    rfl
  have hL_final_range_core (k : Col.χ) : Set.range (L_final k).core = Set.range (L₀ k).core := by
    ext m; constructor
    · rintro ⟨w, rfl⟩; exact ⟨(Ψ k).toHomeomorph w, (hL_final_core_eq k w).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(Ψ k).toHomeomorph.symm w, by rw [hL_final_core_eq, (Ψ k).toHomeomorph.apply_symm_apply]⟩

  -- Key containment facts for neck images in `V (k, true)` / `V (k, false)` and shaft nonvanishing!
  have hneck₁_in_box (k : Col.χ) (q : SphereS2 × ClosedD2) (hq : |q.1.1 2 - 1 / 2| ≤ 1 / 8) :
      (B₁ k).Φ_final (δ k) (neckModelMapZ (1 / 2) (N k).ε₁ (q.1.1, q.2.1)) ∈ step3GuideBox (ρ_b1 k) := by
    rw [hN_ε₁ k]
    exact hN_box₁ k _ ((B₁ k).neck_source_mem_cyl (Or.inl rfl) (hε_pos k)
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      q.1 q.2.1 (hq.trans (by norm_num)) ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num)))
  have hneck₂_in_box (k : Col.χ) (q : SphereS2 × ClosedD2) (hq : |q.1.1 2 + 1 / 2| ≤ 1 / 8) :
      (B₂ k).Φ_final (δ k) (neckModelMapZ (-1 / 2) (N k).ε₂ (q.1.1, q.2.1)) ∈ step3GuideBox (ρ_b2 k) := by
    rw [hN_ε₂ k]
    have hq' : |q.1.1 2 - (-1 / 2)| ≤ 1 / 8 := by simpa [show (-1 / 2 : ℝ) = -(1 / 2) by ring, sub_neg_eq_add] using hq
    exact hN_box₂ k _ ((B₂ k).neck_source_mem_cyl (Or.inr rfl) (hε_pos k)
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      q.1 q.2.1 (hq'.trans (by norm_num)) ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num)))
  have hbox₁_in_V (k : Col.χ) {z : Euc4} (hz : z ∈ step3GuideBox (ρ_b1 k)) :
      (E_g (k, true) ∘ D_nf₁ k) z ∈ V (k, true) := by
    have hz_U : D_nf₁ k z ∈ Metric.thickening (ρ_g (k, true)) step3GuideAxis :=
      hDbox₁ k ⟨z, step3GuideBox_subset_closedBox _ (hρ_b1_sub k (step3GuideBox_subset_closedBox _ hz)), rfl⟩
    exact (hE_spec (k, true)).2.2.2.2.1 ⟨_, hz_U, rfl⟩
  have hbox₂_in_V (k : Col.χ) {z : Euc4} (hz : z ∈ step3GuideBox (ρ_b2 k)) :
      (E_g (k, false) ∘ D_nf₂ k) z ∈ V (k, false) := by
    have hz_U : D_nf₂ k z ∈ Metric.thickening (ρ_g (k, false)) step3GuideAxis :=
      hDbox₂ k ⟨z, step3GuideBox_subset_closedBox _ (hρ_b2_sub k (step3GuideBox_subset_closedBox _ hz)), rfl⟩
    exact (hE_spec (k, false)).2.2.2.2.1 ⟨_, hz_U, rfl⟩
  have hneck₁_in_V (k : Col.χ) (q : SphereS2 × ClosedD2) (hq : |q.1.1 2 - 1 / 2| ≤ 1 / 8) :
      (N k).ψ₁ (neckModelMapZ (1 / 2) (N k).ε₁ (q.1.1, q.2.1)) ∈ V (k, true) := by
    rw [hN_ψ₁ k]; exact hbox₁_in_V k (hneck₁_in_box k q hq)
  have hneck₂_in_V (k : Col.χ) (q : SphereS2 × ClosedD2) (hq : |q.1.1 2 + 1 / 2| ≤ 1 / 8) :
      (N k).ψ₂ (neckModelMapZ (-1 / 2) (N k).ε₂ (q.1.1, q.2.1)) ∈ V (k, false) := by
    rw [hN_ψ₂ k]; exact hbox₂_in_V k (hneck₂_in_box k q hq)
  have hneck₁_core_in_V (k : Col.χ) (w : SphereS2) (hw : |w.1 2 - 1 / 2| ≤ 1 / 8) :
      (N k).toAnnularCInfFramedSphere.core w ∈ V (k, true) := by
    rw [step3_doubleTube_core_neck1_c7 (N k) hw]
    exact hneck₁_in_V k (w, z₀) hw
  have hneck₂_core_in_V (k : Col.χ) (w : SphereS2) (hw : |w.1 2 + 1 / 2| ≤ 1 / 8) :
      (N k).toAnnularCInfFramedSphere.core w ∈ V (k, false) := by
    rw [step3_doubleTube_core_neck2_c7 (N k) hw]
    exact hneck₂_in_V k (w, z₀) hw

  -- Step 10: Neck avoidance of `X.C.K_W` and `X.C.b_int l`.
  have hneck₁_disj_KW : ∀ (k : Col.χ) (q : SphereS2 × ClosedD2), |q.1.1 2 - 1 / 2| ≤ 1 / 8 →
      (N k).ψ₁ (neckModelMapZ (1 / 2) (N k).ε₁ (q.1.1, q.2.1)) ∉ X.C.K_W := by
    intro k q hq hmem
    have hVmem : (N k).ψ₁ (neckModelMapZ (1 / 2) (N k).ε₁ (q.1.1, q.2.1)) ∈ closure (V (k, true)) :=
      subset_closure (hneck₁_in_V k q hq)
    rcases hmem with hsph | hcol
    · rcases mem_iUnion.mp hsph with ⟨i, hi⟩
      by_cases hip : i = pair k
      · subst hip
        have hε16 : ε k ≤ 1 / 16 := ((min_le_left _ _).trans (min_le_left _ _)).trans (hε₀_n_le k)
        have hεB : ε k ≤ (B₁ k).ε := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have hδsh : δ k ≤ d_sh1 k :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have hshaft := ((hsh₁_spec k (δ k) (hδ_pos k) hδsh).2.2.2 _
          ((B₁ k).neck_source_mem_cyl (Or.inl rfl) (hε_pos k) hεB q.1 q.2.1
            (hq.trans (by norm_num)) ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num)))
          ((neckModelMapZ_blendCylinder (Or.inl rfl) (hε_pos k) hε16 q.1 q.2.1
            (hq.trans (by norm_num)) ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num))).1.le))
        have hz_box := hneck₁_in_box k q hq
        rw [hN_ε₁ k] at hz_box
        have hz_U : D_nf₁ k ((B₁ k).Φ_final (δ k) (neckModelMapZ (1 / 2) (ε k) (q.1.1, q.2.1))) ∈
            Metric.thickening (ρ_g (k, true)) step3GuideAxis :=
          hDbox₁ k ⟨_, step3GuideBox_subset_closedBox _ (hρ_b1_sub k (step3GuideBox_subset_closedBox _ hz_box)), rfl⟩
        rw [hN_ψ₁ k, hN_ε₁ k] at hi
        have h01 := ((hE_spec (k, true)).2.2.2.2.2.2.2.2.2.2.2.2.1 _ hz_U).mp (by rw [X.hs]; exact hi)
        have h01' := (hDplane₁ k _).mp h01
        apply hshaft
        ext j; fin_cases j
        · exact h01'.1
        · exact h01'.2
      · exact Set.disjoint_left.mp (hV_obs (k, true)) hVmem
          (Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨i, hip, by rw [X.hs]; exact hi⟩))))
    · rcases mem_iUnion.mp hcol with ⟨l, z, hz, hzEq⟩
      have hcol_obs : (N k).ψ₁ (neckModelMapZ (1 / 2) (N k).ε₁ (q.1.1, q.2.1)) ∈ X.S_sys.ObsCol :=
        mem_iUnion.mpr ⟨l, by rw [X.hc l]; exact ⟨z, ⟨hz.1, hz.2.le⟩, hzEq⟩⟩
      exact Set.disjoint_left.mp (hV_obs (k, true)) hVmem (Or.inl (Or.inl (Or.inr hcol_obs)))

  have hneck₂_disj_KW : ∀ (k : Col.χ) (q : SphereS2 × ClosedD2), |q.1.1 2 + 1 / 2| ≤ 1 / 8 →
      (N k).ψ₂ (neckModelMapZ (-1 / 2) (N k).ε₂ (q.1.1, q.2.1)) ∉ X.C.K_W := by
    intro k q hq hmem
    have hVmem : (N k).ψ₂ (neckModelMapZ (-1 / 2) (N k).ε₂ (q.1.1, q.2.1)) ∈ closure (V (k, false)) :=
      subset_closure (hneck₂_in_V k q hq)
    rcases hmem with hsph | hcol
    · rcases mem_iUnion.mp hsph with ⟨i, hi⟩
      by_cases hip : i = pair k
      · subst hip
        have hε16 : ε k ≤ 1 / 16 := ((min_le_left _ _).trans (min_le_left _ _)).trans (hε₀_n_le k)
        have hεB : ε k ≤ (B₂ k).ε := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hδsh : δ k ≤ d_sh2 k :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have hq' : |q.1.1 2 - (-1 / 2)| ≤ 1 / 8 := by simpa [show (-1 / 2 : ℝ) = -(1 / 2) by ring, sub_neg_eq_add] using hq
        have hshaft := ((hsh₂_spec k (δ k) (hδ_pos k) hδsh).2.2.2 _
          ((B₂ k).neck_source_mem_cyl (Or.inr rfl) (hε_pos k) hεB q.1 q.2.1
            (hq'.trans (by norm_num)) ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num)))
          ((neckModelMapZ_blendCylinder (Or.inr rfl) (hε_pos k) hε16 q.1 q.2.1
            (hq'.trans (by norm_num)) ((mem_closedBall_zero_iff.mp q.2.2).trans (by norm_num))).1.le))
        have hz_box := hneck₂_in_box k q hq
        rw [hN_ε₂ k] at hz_box
        have hz_U : D_nf₂ k ((B₂ k).Φ_final (δ k) (neckModelMapZ (-1 / 2) (ε k) (q.1.1, q.2.1))) ∈
            Metric.thickening (ρ_g (k, false)) step3GuideAxis :=
          hDbox₂ k ⟨_, step3GuideBox_subset_closedBox _ (hρ_b2_sub k (step3GuideBox_subset_closedBox _ hz_box)), rfl⟩
        rw [hN_ψ₂ k, hN_ε₂ k] at hi
        have h01 := ((hE_spec (k, false)).2.2.2.2.2.2.2.2.2.2.2.2.1 _ hz_U).mp (by rw [X.hs]; exact hi)
        have h01' := (hDplane₂ k _).mp h01
        apply hshaft
        ext j; fin_cases j
        · exact h01'.1
        · exact h01'.2
      · exact Set.disjoint_left.mp (hV_obs (k, false)) hVmem
          (Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨i, hip, by rw [X.hs]; exact hi⟩))))
    · rcases mem_iUnion.mp hcol with ⟨l, z, hz, hzEq⟩
      have hcol_obs : (N k).ψ₂ (neckModelMapZ (-1 / 2) (N k).ε₂ (q.1.1, q.2.1)) ∈ X.S_sys.ObsCol :=
        mem_iUnion.mpr ⟨l, by rw [X.hc l]; exact ⟨z, ⟨hz.1, hz.2.le⟩, hzEq⟩⟩
      exact Set.disjoint_left.mp (hV_obs (k, false)) hVmem (Or.inl (Or.inl (Or.inr hcol_obs)))

  have hneck₁_disj_bdy : ∀ (k l : Col.χ) (q : SphereS2 × ClosedD2), |q.1.1 2 - 1 / 2| ≤ 1 / 8 →
      (N k).ψ₁ (neckModelMapZ (1 / 2) (N k).ε₁ (q.1.1, q.2.1)) ∉ Set.range (X.C.b_int l).map := by
    rintro k l q hq ⟨p_b, hp_b⟩
    have hobs : (X.C.b_int l).map p_b ∈ X.S_sys.ObsCol :=
      mem_iUnion.mpr ⟨l, by rw [X.hc l]; exact ⟨whitneyInnerParam p_b.1, whitneyInnerParam_mem_outerCollar_of_attaching p_b, rfl⟩⟩
    exact Set.disjoint_left.mp (hV_obs (k, true)) (subset_closure (hneck₁_in_V k q hq))
      (hp_b ▸ Or.inl (Or.inl (Or.inr hobs)))

  have hneck₂_disj_bdy : ∀ (k l : Col.χ) (q : SphereS2 × ClosedD2), |q.1.1 2 + 1 / 2| ≤ 1 / 8 →
      (N k).ψ₂ (neckModelMapZ (-1 / 2) (N k).ε₂ (q.1.1, q.2.1)) ∉ Set.range (X.C.b_int l).map := by
    rintro k l q hq ⟨p_b, hp_b⟩
    have hobs : (X.C.b_int l).map p_b ∈ X.S_sys.ObsCol :=
      mem_iUnion.mpr ⟨l, by rw [X.hc l]; exact ⟨whitneyInnerParam p_b.1, whitneyInnerParam_mem_outerCollar_of_attaching p_b, rfl⟩⟩
    exact Set.disjoint_left.mp (hV_obs (k, false)) (subset_closure (hneck₂_in_V k q hq))
      (hp_b ▸ Or.inl (Or.inl (Or.inr hobs)))

  -- Step 11: Transport all partner self, disc, and cross-index intersection properties to `(G_final, r_final)`.
  let gP_base : Col.χ → AnnularCInfFramedSphere M ∅ := fun k =>
    (GP.G₀ k).shiftFrame (GP.v₁ k) (GP.r₀ k) (GP.hr₀ k) (GP.hb₁ k)
  let gN_base : Col.χ → AnnularCInfFramedSphere M ∅ := fun k =>
    ((GP.G₀ k).shiftFrame (GP.v₂ k) (GP.r₀ k) (GP.hr₀ k) (GP.hb₂ k)).reverseOrientZ4D
  let gP_final : Col.χ → AnnularCInfFramedSphere M ∅ := fun k =>
    (G_final k).shiftFrame (GP.v₁ k) (r_final k) (hr_final_pos k) (hb₁_f k)
  let gN_final : Col.χ → AnnularCInfFramedSphere M ∅ := fun k =>
    ((G_final k).shiftFrame (GP.v₂ k) (r_final k) (hr_final_pos k) (hb₂_f k)).reverseOrientZ4D

  have hgP_core_eq (k : Col.χ) : (gP_final k).core = ((gP_base k).reparamS2 (Φ_δ k)).core := by
    apply ContinuousMap.ext; intro w
    rw [annular_reparamS2_shiftFrame_core_c7 (GP.G₀ k) (Φ_δ k)]
    change ((GP.G₀ k).shiftFrame (GP.v₁ k) (r_final k) (hr_final_pos k) (hb₁_f k)).core ((Φ_δ k).toHomeomorph w) = _
    rw [annular_shiftFrame_radius_core_eq_c7 (GP.G₀ k) (GP.v₁ k) (hr_final_pos k) (GP.hr₀ k) (hb₁_f k) (GP.hb₁ k)]
    rfl
  have hgP_loc_eq (k : Col.χ) (w : SphereS2) :
      annularSphereLocalCoreMap4D (gP_final k) w = annularSphereLocalCoreMap4D ((gP_base k).reparamS2 (Φ_δ k)) w := by
    funext u
    change (GP.G₀ k).extMap ((Φ_δ k).toFun (unitVec3 (sphereLocalParam4D w u)), GP.v₁ k + r_final k • (0 : Euc 2)) =
      (GP.G₀ k).extMap ((Φ_δ k).toFun (unitVec3 (sphereLocalParam4D w u)), GP.v₁ k + GP.r₀ k • (0 : Euc 2))
    simp
  have hgN_core_eq (k : Col.χ) : (gN_final k).core = ((gN_base k).reparamS2 (Φ_δ_neg k)).core := by
    apply ContinuousMap.ext; intro w
    rw [annular_reparamS2_shiftFrame_reverseOrientZ4D_core_c7 (GP.G₀ k) (Φ_δ k) (Φ_δ_neg k)
      (hΦδ_to k) (hΦδn_to k)]
    change (((GP.G₀ k).shiftFrame (GP.v₂ k) (r_final k) (hr_final_pos k) (hb₂_f k)).reverseOrientZ4D).core
      ((Φ_δ_neg k).toHomeomorph w) = _
    rw [annular_shiftFrame_reverseOrientZ4D_radius_core_eq_c7 (GP.G₀ k) (GP.v₂ k)
      (hr_final_pos k) (GP.hr₀ k) (hb₂_f k) (GP.hb₂ k)]
    rfl
  have hgN_loc_eq (k : Col.χ) (w : SphereS2) :
      annularSphereLocalCoreMap4D (gN_final k) w = annularSphereLocalCoreMap4D ((gN_base k).reparamS2 (Φ_δ_neg k)) w := by
    rw [annular_reparamS2_shiftFrame_reverseOrientZ4D_localCore_c7 (GP.G₀ k) (Φ_δ k) (Φ_δ_neg k)
      (hΦδ_to k) (hΦδn_to k)]
    funext u
    change (GP.G₀ k).extMap (reflectZEuc3CLE ((Φ_δ_neg k).toFun (unitVec3 (sphereLocalParam4D w u))),
        GP.v₂ k + r_final k • reflectV0Euc2CLE 0) =
      (GP.G₀ k).extMap (reflectZEuc3CLE ((Φ_δ_neg k).toFun (unitVec3 (sphereLocalParam4D w u))),
        GP.v₂ k + GP.r₀ k • reflectV0Euc2CLE 0)
    simp [reflectV0Euc2CLE_zero]

  have hΦδ_homeo (k : Col.χ) (w : SphereS2) :
      (Φ_δ k).toHomeomorph w = ⟨mobiusBoostZ (mobiusSouthParam (δ k)) w.1,
        mobiusBoostZ_mem_sphere (mobiusSouthParam_abs_lt_one (hδ_pos k)) w⟩ :=
    Subtype.ext (hΦδ_to k w.1)
  have hΦδn_homeo (k : Col.χ) (w : SphereS2) :
      (Φ_δ_neg k).toHomeomorph w = ⟨mobiusBoostZ (-mobiusSouthParam (δ k)) w.1,
        mobiusBoostZ_mem_sphere (by rw [abs_neg]; exact mobiusSouthParam_abs_lt_one (hδ_pos k)) w⟩ :=
    Subtype.ext (hΦδn_to k w.1)
  have hδ_le_zone (k : Col.χ) : δ k ≤ GP.δ_zone k := (min_le_left _ _).trans (min_le_right _ _)

  -- Helper: `gP_final k` / `gN_final k` range subsets of `G_all (k, true/false)` and `Ocolᶜ`.
  have hgP_range_G_all (k : Col.χ) : Set.range (gP_final k).core ⊆ Set.range (G_all (k, true)).core := by
    rintro _ ⟨w, rfl⟩
    rw [hgP_core_eq k]; exact ⟨(Φ_δ k).toHomeomorph w, rfl⟩
  have hgN_range_G_all (k : Col.χ) : Set.range (gN_final k).core ⊆ Set.range (G_all (k, false)).core := by
    rintro _ ⟨w, rfl⟩
    rw [hgN_core_eq k]
    refine ⟨reflectZSphereS2 ((Φ_δ_neg k).toHomeomorph w), ?_⟩
    change (G_all (k, false)).core (reflectZSphereS2 ((Φ_δ_neg k).toHomeomorph w)) =
      (gN_base k).core ((Φ_δ_neg k).toHomeomorph w)
    rw [hG_all_core_eq]
    change (GP.G₀ k).extMap (reflectZEuc3CLE ((Φ_δ_neg k).toHomeomorph w).1, GP.v₂ k) =
      (GP.G₀ k).framing (reflectZSphereS2 ((Φ_δ_neg k).toHomeomorph w), ⟨GP.v₂ k + GP.r₀ k • reflectV0Euc2CLE 0, _⟩)
    rw [← (GP.G₀ k).extMap_eq]; simp [reflectV0Euc2CLE_zero]; rfl
  have hgP_avoid_Ocol (k : Col.χ) : Set.range (gP_final k).core ⊆ Ocolᶜ :=
    (hgP_range_G_all k).trans ((hG_all_range_sub (k, true)).trans (GP.G₀_avoid_Ocol k))
  have hgN_avoid_Ocol (k : Col.χ) : Set.range (gN_final k).core ⊆ Ocolᶜ :=
    (hgN_range_G_all k).trans ((hG_all_range_sub (k, false)).trans (GP.G₀_avoid_Ocol k))

  -- Transport self-intersections (`hfin_PP/NN/PN`, `htr_PP/NN/PN`, `hsum_G`) for every `k`.
  have hself_tr (k : Col.χ) :
      ∃ (hPP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP_final k).core q.1 = (gP_final k).core q.2}.Finite)
        (hNN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN_final k).core q.1 = (gN_final k).core q.2}.Finite)
        (hPN : {q : SphereS2 × SphereS2 | (gP_final k).core q.1 = (gN_final k).core q.2}.Finite),
        (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → (gP_final k).core q.1 = (gP_final k).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_final k) q.1)
            (annularSphereLocalCoreMap4D (gP_final k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → (gN_final k).core q.1 = (gN_final k).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_final k) q.1)
            (annularSphereLocalCoreMap4D (gN_final k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, (gP_final k).core q.1 = (gN_final k).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_final k) q.1)
            (annularSphereLocalCoreMap4D (gN_final k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP_final k).core q.1 = (gP_final k).core q.2} := hPP.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN_final k).core q.1 = (gN_final k).core q.2} := hNN.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | (gP_final k).core q.1 = (gN_final k).core q.2} := hPN.fintype
         (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP_final k).core q.1 = (gP_final k).core q.2},
           manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_final k) q.1.1)
             (annularSphereLocalCoreMap4D (gP_final k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
         (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN_final k).core q.1 = (gN_final k).core q.2},
           manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_final k) q.1.1)
             (annularSphereLocalCoreMap4D (gN_final k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
         2 * (∑ q : {q : SphereS2 × SphereS2 | (gP_final k).core q.1 = (gN_final k).core q.2},
           manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_final k) q.1.1)
             (annularSphereLocalCoreMap4D (gN_final k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
    obtain ⟨hPP1, htPP1, hsPP1⟩ := annular_selfInter_reparamS2_c7 orient (gP_base k) (Φ_δ k) (GP.hfin_PP k) (GP.htr_PP k)
    obtain ⟨hPP2, htPP2, hsPP2⟩ := annular_selfInter_of_core_eq_c7 orient _ (gP_final k)
      (hgP_core_eq k).symm (fun w => (hgP_loc_eq k w).symm) hPP1 htPP1
    obtain ⟨hNN1, htNN1, hsNN1⟩ := annular_selfInter_reparamS2_c7 orient (gN_base k) (Φ_δ_neg k) (GP.hfin_NN k) (GP.htr_NN k)
    obtain ⟨hNN2, htNN2, hsNN2⟩ := annular_selfInter_of_core_eq_c7 orient _ (gN_final k)
      (hgN_core_eq k).symm (fun w => (hgN_loc_eq k w).symm) hNN1 htNN1
    obtain ⟨hPN1, htPN1, hsPN1⟩ := annular_pairInter_reparamS2_both_c7 orient (gP_base k) (gN_base k)
      (Φ_δ k) (Φ_δ_neg k) (GP.hfin_PN k) (GP.htr_PN k)
    obtain ⟨hPN2, htPN2, hsPN2⟩ := annular_pairInter_of_core_eq_c7 orient _ (gP_final k) _ (gN_final k)
      (hgP_core_eq k).symm (fun w => (hgP_loc_eq k w).symm)
      (hgN_core_eq k).symm (fun w => (hgN_loc_eq k w).symm) hPN1 htPN1
    refine ⟨hPP2, hNN2, hPN2, htPP2, htNN2, htPN2, ?_⟩
    have hPN_eq : (letI : Fintype {q : SphereS2 × SphereS2 | (gP_final k).core q.1 = (gN_final k).core q.2} := hPN2.fintype
        ∑ q : {q : SphereS2 × SphereS2 | (gP_final k).core q.1 = (gN_final k).core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_final k) q.1.1)
            (annularSphereLocalCoreMap4D (gN_final k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
      (letI : Fintype {q : SphereS2 × SphereS2 | (gP_base k).core q.1 = (gN_base k).core q.2} := (GP.hfin_PN k).fintype
        ∑ q : {q : SphereS2 × SphereS2 | (gP_base k).core q.1 = (gN_base k).core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_base k) q.1.1)
            (annularSphereLocalCoreMap4D (gN_base k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) :=
      hsPN2.trans hsPN1
    rw [hsPP2, hsPP1, hsNN2, hsNN1, hPN_eq]
    exact GP.hsum_self k

  -- Transport disc vs partner intersections for every `(k₁, k₂)`.
  have hdisc_tr (k₁ k₂ : Col.χ) :
      ∃ (hP : {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gP_final k₂).core q.2}.Finite)
        (hN : {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gN_final k₂).core q.2}.Finite),
        (∀ q : ClosedD2 × SphereS2, (I_final.discCInf k₁).core q.1 = (gP_final k₂).core q.2 →
          manifoldTransverseSign4D orient (discCoreMap4D (I_final.discCInf k₁))
            (annularSphereLocalCoreMap4D (gP_final k₂) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : ClosedD2 × SphereS2, (I_final.discCInf k₁).core q.1 = (gN_final k₂).core q.2 →
          manifoldTransverseSign4D orient (discCoreMap4D (I_final.discCInf k₁))
            (annularSphereLocalCoreMap4D (gN_final k₂) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gP_final k₂).core q.2} := hP.fintype
         letI : Fintype {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gN_final k₂).core q.2} := hN.fintype
         (∑ q : {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gP_final k₂).core q.2},
           manifoldTransverseSign4D orient (discCoreMap4D (I_final.discCInf k₁))
             (annularSphereLocalCoreMap4D (gP_final k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
         (∑ q : {q : ClosedD2 × SphereS2 | (I_final.discCInf k₁).core q.1 = (gN_final k₂).core q.2},
           manifoldTransverseSign4D orient (discCoreMap4D (I_final.discCInf k₁))
             (annularSphereLocalCoreMap4D (gN_final k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0) := by
    have hdeq : I_final.discCInf k₁ = I₁.discCInf k₁ := congrFun hI_final_disc k₁
    rw [hdeq]
    obtain ⟨hP1, htP1, hsP1⟩ := disc_annularInter_reparamS2_right_c7 orient (I₁.discCInf k₁) (gP_base k₂) (Φ_δ k₂)
      (GP.disc_gP_fin k₁ k₂) (GP.disc_gP_tr k₁ k₂)
    obtain ⟨hP2, htP2, hsP2⟩ := disc_annularInter_of_core_eq_c7 orient (I₁.discCInf k₁) _ (gP_final k₂)
      (hgP_core_eq k₂).symm (fun w => (hgP_loc_eq k₂ w).symm) hP1 htP1
    obtain ⟨hN1, htN1, hsN1⟩ := disc_annularInter_reparamS2_right_c7 orient (I₁.discCInf k₁) (gN_base k₂) (Φ_δ_neg k₂)
      (GP.disc_gN_fin k₁ k₂) (GP.disc_gN_tr k₁ k₂)
    obtain ⟨hN2, htN2, hsN2⟩ := disc_annularInter_of_core_eq_c7 orient (I₁.discCInf k₁) _ (gN_final k₂)
      (hgN_core_eq k₂).symm (fun w => (hgN_loc_eq k₂ w).symm) hN1 htN1
    refine ⟨hP2, hN2, htP2, htN2, ?_⟩
    rw [hsP2, hsP1, hsN2, hsN1]
    exact GP.disc_g_cancel k₁ k₂

  -- Transport cross-partner (`k₁ ≠ k₂`) intersections from `GP` to `(N k₁)` vs `(gP_final k₂, gN_final k₂)`!
  have hcross_tr (k₁ k₂ : Col.χ) (hne : k₁ ≠ k₂) :
      ∃ (hP : {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 = (gP_final k₂).core q.2}.Finite)
        (hN : {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 = (gN_final k₂).core q.2}.Finite),
        (∀ q : SphereS2 × SphereS2, (N k₁).toAnnularCInfFramedSphere.core q.1 = (gP_final k₂).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (N k₁).toAnnularCInfFramedSphere q.1)
            (annularSphereLocalCoreMap4D (gP_final k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, (N k₁).toAnnularCInfFramedSphere.core q.1 = (gN_final k₂).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (N k₁).toAnnularCInfFramedSphere q.1)
            (annularSphereLocalCoreMap4D (gN_final k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        annularAlgInter orient (N k₁).toAnnularCInfFramedSphere (gP_final k₂) hP +
        annularAlgInter orient (N k₁).toAnnularCInfFramedSphere (gN_final k₂) hN = 0 := by
    -- Helper: `(gP_final k₂, gN_final k₂)` avoid `L_final k₁` and both neck bands of `N k₁`!
    have hT_L_disj (T : AnnularCInfFramedSphere M ∅) (hT : Set.range T.core ⊆ Ocolᶜ) :
        Disjoint (Set.range T.core) (Set.range (L_final k₁).core) :=
      Set.disjoint_left.mpr fun _ h1 h2 => hT h1 (hL₀_core_Ocol k₁ (hL_final_range_core k₁ ▸ h2))
    have hT_avoid₁ (b_t : Bool) (T : AnnularCInfFramedSphere M ∅) (hT : Set.range T.core ⊆ Set.range (G_all (k₂, b_t)).core) :
        ∀ (a w : SphereS2), |w.1 2 - 1 / 2| ≤ 1 / 8 → T.core a ≠ (N k₁).toAnnularCInfFramedSphere.core w := by
      intro a w hw hEq
      have hobs : T.core a ∈ step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k₁, true) := by
        obtain ⟨u, hu⟩ := hT ⟨a, rfl⟩
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₂, b_t), u, fun h => hne (congrArg Prod.fst h.1).symm, hu⟩))
      exact Set.disjoint_left.mp (hV_obs (k₁, true)) (subset_closure (hneck₁_core_in_V k₁ w hw)) (hEq ▸ hobs)
    have hT_avoid₂ (b_t : Bool) (T : AnnularCInfFramedSphere M ∅) (hT : Set.range T.core ⊆ Set.range (G_all (k₂, b_t)).core) :
        ∀ (a w : SphereS2), |w.1 2 + 1 / 2| ≤ 1 / 8 → T.core a ≠ (N k₁).toAnnularCInfFramedSphere.core w := by
      intro a w hw hEq
      have hobs : T.core a ∈ step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k₁, false) := by
        obtain ⟨u, hu⟩ := hT ⟨a, rfl⟩
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₂, b_t), u, fun h => hne (congrArg Prod.fst h.1).symm, hu⟩))
      exact Set.disjoint_left.mp (hV_obs (k₁, false)) (subset_closure (hneck₂_core_in_V k₁ w hw)) (hEq ▸ hobs)
    -- Transport the 4 cross-partner pairs `(k₂, k₁)`!
    have hne' : k₂ ≠ k₁ := hne.symm
    obtain ⟨hPP1, htPP1, hsPP1⟩ := annular_pairInter_reparamS2_both_c7 orient (gP_base k₂) (gP_base k₁)
      (Φ_δ k₂) (Φ_δ k₁) (GP.cross_PP_fin k₂ k₁ hne') (GP.cross_PP_tr k₂ k₁ hne')
    obtain ⟨hPP2, htPP2, hsPP2⟩ := annular_pairInter_of_core_eq_c7 orient _ (gP_final k₂) _ (gP_final k₁)
      (hgP_core_eq k₂).symm (fun w => (hgP_loc_eq k₂ w).symm)
      (hgP_core_eq k₁).symm (fun w => (hgP_loc_eq k₁ w).symm) hPP1 htPP1
    obtain ⟨hPN1, htPN1, hsPN1⟩ := annular_pairInter_reparamS2_both_c7 orient (gP_base k₂) (gN_base k₁)
      (Φ_δ k₂) (Φ_δ_neg k₁) (GP.cross_PN_fin k₂ k₁ hne') (GP.cross_PN_tr k₂ k₁ hne')
    obtain ⟨hPN2, htPN2, hsPN2⟩ := annular_pairInter_of_core_eq_c7 orient _ (gP_final k₂) _ (gN_final k₁)
      (hgP_core_eq k₂).symm (fun w => (hgP_loc_eq k₂ w).symm)
      (hgN_core_eq k₁).symm (fun w => (hgN_loc_eq k₁ w).symm) hPN1 htPN1
    obtain ⟨hNP1, htNP1, hsNP1⟩ := annular_pairInter_reparamS2_both_c7 orient (gN_base k₂) (gP_base k₁)
      (Φ_δ_neg k₂) (Φ_δ k₁) (GP.cross_NP_fin k₂ k₁ hne') (GP.cross_NP_tr k₂ k₁ hne')
    obtain ⟨hNP2, htNP2, hsNP2⟩ := annular_pairInter_of_core_eq_c7 orient _ (gN_final k₂) _ (gP_final k₁)
      (hgN_core_eq k₂).symm (fun w => (hgN_loc_eq k₂ w).symm)
      (hgP_core_eq k₁).symm (fun w => (hgP_loc_eq k₁ w).symm) hNP1 htNP1
    obtain ⟨hNN1, htNN1, hsNN1⟩ := annular_pairInter_reparamS2_both_c7 orient (gN_base k₂) (gN_base k₁)
      (Φ_δ_neg k₂) (Φ_δ_neg k₁) (GP.cross_NN_fin k₂ k₁ hne') (GP.cross_NN_tr k₂ k₁ hne')
    obtain ⟨hNN2, htNN2, hsNN2⟩ := annular_pairInter_of_core_eq_c7 orient _ (gN_final k₂) _ (gN_final k₁)
      (hgN_core_eq k₂).symm (fun w => (hgN_loc_eq k₂ w).symm)
      (hgN_core_eq k₁).symm (fun w => (hgN_loc_eq k₁ w).symm) hNN1 htNN1
    -- Zone conditions for `gP_final k₁` and `gN_final k₁` against `gP_final k₂` and `gN_final k₂`!
    have hPzone_P : ∀ a w : SphereS2, (gP_final k₂).core a = (gP_final k₁).core w → -1 / 4 < w.1 2 := fun a w hEq => by
      rw [hgP_core_eq k₂, hgP_core_eq k₁] at hEq
      exact GP.zone_gP_of_mobius k₁ (δ k₁) (hδ_pos k₁) (hδ_le_zone k₁) w
        (Or.inr (Or.inr (Or.inr ⟨k₂, hne', Or.inl ⟨(Φ_δ k₂).toHomeomorph a, by rw [← hΦδ_homeo k₁ w]; exact hEq⟩⟩)))
    have hNzone_P : ∀ a w : SphereS2, (gP_final k₂).core a = (gN_final k₁).core w → w.1 2 < 1 / 4 := fun a w hEq => by
      rw [hgP_core_eq k₂, hgN_core_eq k₁] at hEq
      exact GP.zone_gN_of_mobius k₁ (δ k₁) (hδ_pos k₁) (hδ_le_zone k₁) w
        (Or.inr (Or.inr (Or.inr ⟨k₂, hne', Or.inl ⟨(Φ_δ k₂).toHomeomorph a, by rw [← hΦδn_homeo k₁ w]; exact hEq⟩⟩)))
    have hPzone_N : ∀ a w : SphereS2, (gN_final k₂).core a = (gP_final k₁).core w → -1 / 4 < w.1 2 := fun a w hEq => by
      rw [hgN_core_eq k₂, hgP_core_eq k₁] at hEq
      exact GP.zone_gP_of_mobius k₁ (δ k₁) (hδ_pos k₁) (hδ_le_zone k₁) w
        (Or.inr (Or.inr (Or.inr ⟨k₂, hne', Or.inr ⟨(Φ_δ_neg k₂).toHomeomorph a, by rw [← hΦδ_homeo k₁ w]; exact hEq⟩⟩)))
    have hNzone_N : ∀ a w : SphereS2, (gN_final k₂).core a = (gN_final k₁).core w → w.1 2 < 1 / 4 := fun a w hEq => by
      rw [hgN_core_eq k₂, hgN_core_eq k₁] at hEq
      exact GP.zone_gN_of_mobius k₁ (δ k₁) (hδ_pos k₁) (hδ_le_zone k₁) w
        (Or.inr (Or.inr (Or.inr ⟨k₂, hne', Or.inr ⟨(Φ_δ_neg k₂).toHomeomorph a, by rw [← hΦδn_homeo k₁ w]; exact hEq⟩⟩)))
    -- Transport via `smoothDoubleTube_partner_intersections_transport`!
    obtain ⟨hD_P, htD_P, hsD_P⟩ := smoothDoubleTube_partner_intersections_transport orient (N k₁) (gP_final k₂)
      (hT_L_disj _ (hgP_avoid_Ocol k₂)) (hT_avoid₁ true _ (hgP_range_G_all k₂))
      (hT_avoid₂ true _ (hgP_range_G_all k₂)) hPzone_P hNzone_P hPP2 hPN2 htPP2 htPN2
    obtain ⟨hD_N, htD_N, hsD_N⟩ := smoothDoubleTube_partner_intersections_transport orient (N k₁) (gN_final k₂)
      (hT_L_disj _ (hgN_avoid_Ocol k₂)) (hT_avoid₁ false _ (hgN_range_G_all k₂))
      (hT_avoid₂ false _ (hgN_range_G_all k₂)) hPzone_N hNzone_N hNP2 hNN2 htNP2 htNN2
    refine ⟨hD_P, hD_N, htD_P, htD_N, ?_⟩
    rw [hsD_P, hsD_N, hsPP2, hsPP1, hsPN2, hsPN1, hsNP2, hsNP1, hsNN2, hsNN1]
    have hsum := GP.cross_cancel k₂ k₁ hne'
    linarith

  -- Step 12: Neck-vs-rest avoidance (`hNeck₁_avoid_rest`, `hNeck₂_avoid_rest`) via compact clearance + retained-cap isolation!
  have hNeck₁_avoid_rest : ∀ (k : Col.χ) (w₁ w₂ : SphereS2), |w₁.1 2 - 1 / 2| ≤ 1 / 8 →
      (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
      (N k).toAnnularCInfFramedSphere.core w₁ ≠ (N k).toAnnularCInfFramedSphere.core w₂ := by
    intro k w₁ w₂ hw₁ hw₂ hEq
    have h1_val : (N k).toAnnularCInfFramedSphere.core w₁ =
        (E_g (k, true) ∘ D_nf₁ k) ((B₁ k).Φ_final (δ k) (neckModelMapZ (1 / 2) (ε k) (w₁.1, 0))) := by
      rw [step3_doubleTube_core_neck1_c7 (N k) hw₁, hN_ψ₁ k, hN_ε₁ k]; rfl
    have hz1_box : (B₁ k).Φ_final (δ k) (neckModelMapZ (1 / 2) (ε k) (w₁.1, 0)) ∈ step3GuideClosedBox (ρ_b1 k) :=
      step3GuideBox_subset_closedBox _ (by simpa [hN_ε₁ k] using hneck₁_in_box k (w₁, z₀) hw₁)
    have h1_clr : (N k).toAnnularCInfFramedSphere.core w₁ ∉ C₁G k ∪ C₁L k :=
      hclr₁ k (h1_val ▸ ⟨_, hz1_box, rfl⟩)
    have h1_V : (N k).toAnnularCInfFramedSphere.core w₁ ∈ closure (V (k, true)) :=
      subset_closure (hneck₁_core_in_V k w₁ hw₁)
    have hz1_U : D_nf₁ k ((B₁ k).Φ_final (δ k) (neckModelMapZ (1 / 2) (ε k) (w₁.1, 0))) ∈
        Metric.thickening (ρ_g (k, true)) step3GuideAxis :=
      hDbox₁ k ⟨_, step3GuideBox_subset_closedBox _ (hρ_b1_sub k hz1_box), rfl⟩
    rcases hw₂ with hmid | hnorth | hsouth
    · obtain ⟨h2_val, h2_lat⟩ := step3_doubleTube_core_mid_c7 (N k) hmid
      set b : SphereS2 := ⟨doubleBeltMid w₂.1, doubleBeltMid_mem_sphere (hmid.trans (by norm_num))⟩
      set y : SphereS2 := (Ψ k).toHomeomorph b
      have hy_eq : (N k).toAnnularCInfFramedSphere.core w₂ = (L₀ k).core y := by
        rw [h2_val, hL_final_core_eq k b]
      by_cases hy_pat : 1 - η₁L k < y.1 2
      · obtain ⟨hq_lt, hq_inv⟩ := hpat₁L_N k y hy_pat
        set q : Euc 2 := neckPolarGnomonic y.1
        have hq_ball : euc4IncL_A6 q ∈ Metric.ball (0 : Euc4) (B₁ k).r_H := by
          rw [mem_ball_zero_iff, norm_euc4IncL_A6_c7]; exact hq_lt.trans_le (ha₁L_le k)
        have h2_H₁ : (N k).toAnnularCInfFramedSphere.core w₂ = (E_g (k, true) ∘ D_nf₁ k) ((B₁ k).H₁ (euc4IncL_A6 q)) := by
          rw [hB₁_F₁ k _ hq_ball, hy_eq]
          change (L₀ k).core y = (L₀ k).extMap (neckGnomonicInv 1 (euc4PrjL_A6 (euc4IncL_A6 q)),
            0 + reflectV1Euc2CLE (euc4PrjR_A6 (euc4IncL_A6 q)))
          rw [euc4PrjL_incL_c7, euc4PrjR_incL_c7, map_zero, add_zero, hq_inv]
          exact ((L₀ k).extMap_eq y z₀).symm
        rw [h1_val, h2_H₁] at hEq
        have hE_cancel := (hE_spec (k, true)).2.2.1 hz1_U (hB₁_H₁_U k _ hq_ball) hEq
        have hΦ_eq := (D_nf₁ k).injective hE_cancel
        exact hret₁L k (δ k) (hδ_pos k) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
          (ε k) (hε_pos k) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          w₁ hw₁ q b hq_lt (abs_lt.mp h2_lat).2 (hq_inv.trans (hΨ_to k b.1)) hΦ_eq
      · exact h1_clr (Or.inr ⟨y, le_of_not_gt hy_pat, hy_eq.symm.trans hEq.symm⟩)
    · obtain ⟨h2_val, h2_lat⟩ := step3_doubleTube_core_north_c7 (N k) hnorth
      set b : SphereS2 := ⟨doubleCapNorth w₂.1, doubleCapNorth_mem_sphere (by linarith)⟩
      set y : SphereS2 := (Φ_δ k).toHomeomorph b
      have hy_eq : (N k).toAnnularCInfFramedSphere.core w₂ = (G_all (k, true)).core y := by
        rw [h2_val, show ((G_final k).shiftFrame (GP.v₁ k) (r_final k) (hr_final_pos k) (hb₁_f k)).core b =
          (gP_final k).core b from rfl, hgP_core_eq k]; rfl
      by_cases hy_pat : y.1 2 < -1 + η₁G k
      · obtain ⟨hq_lt, hq_inv⟩ := hpat₁G k y hy_pat
        set q : Euc 2 := neckSouthStereo y.1
        have hq_ball : euc4IncL_A6 q ∈ Metric.ball (0 : Euc4) (B₁ k).r_H := by
          rw [mem_ball_zero_iff, norm_euc4IncL_A6_c7]; exact hq_lt.trans_le (ha₁G_le k)
        have h2_H₀ : (N k).toAnnularCInfFramedSphere.core w₂ = (E_g (k, true) ∘ D_nf₁ k) ((B₁ k).H₀ (euc4IncL_A6 q)) := by
          rw [hB₁_F₀ k _ hq_ball, hy_eq, hG_all_core_eq]
          change (GP.G₀ k).extMap (y.1, GP.v₁ k) =
            (GP.G₀ k).extMap (neckSouthStereoInv (euc4PrjL_A6 (euc4IncL_A6 q)),
              GP.v₁ k + (ContinuousLinearEquiv.refl ℝ (Euc 2)) (euc4PrjR_A6 (euc4IncL_A6 q)))
          rw [euc4PrjL_incL_c7, euc4PrjR_incL_c7, map_zero, add_zero, hq_inv]
        rw [h1_val, h2_H₀] at hEq
        have hE_cancel := (hE_spec (k, true)).2.2.1 hz1_U (hB₁_H₀_U k _ hq_ball) hEq
        have hΦ_eq := (D_nf₁ k).injective hE_cancel
        exact hret₁G k (δ k) (hδ_pos k) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
          (ε k) (hε_pos k) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          w₁ hw₁ q b hq_lt h2_lat (hq_inv.trans (hΦδ_to k b.1)) hΦ_eq
      · exact h1_clr (Or.inl ⟨y, le_of_not_gt hy_pat, hy_eq.symm.trans hEq.symm⟩)
    · obtain ⟨h2_val, _⟩ := step3_doubleTube_core_south_c7 (N k) hsouth
      obtain ⟨u, hu⟩ := hgN_range_G_all k ⟨⟨doubleCapSouth w₂.1, doubleCapSouth_mem_sphere (by linarith)⟩, rfl⟩
      have hobs : (N k).toAnnularCInfFramedSphere.core w₂ ∈
          step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k, true) :=
        Or.inr (Or.inr (mem_iUnion.mpr ⟨(k, false), u, fun h => Bool.false_ne_true (congrArg Prod.snd h.1), hu.trans h2_val.symm⟩))
      exact Set.disjoint_left.mp (hV_obs (k, true)) h1_V (hEq ▸ hobs)

  have hNeck₂_avoid_rest : ∀ (k : Col.χ) (w₁ w₂ : SphereS2), |w₁.1 2 + 1 / 2| ≤ 1 / 8 →
      (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
      (N k).toAnnularCInfFramedSphere.core w₁ ≠ (N k).toAnnularCInfFramedSphere.core w₂ := by
    intro k w₁ w₂ hw₁ hw₂ hEq
    have h1_val : (N k).toAnnularCInfFramedSphere.core w₁ =
        (E_g (k, false) ∘ D_nf₂ k) ((B₂ k).Φ_final (δ k) (neckModelMapZ (-1 / 2) (ε k) (w₁.1, 0))) := by
      rw [step3_doubleTube_core_neck2_c7 (N k) hw₁, hN_ψ₂ k, hN_ε₂ k]; rfl
    have hz1_box : (B₂ k).Φ_final (δ k) (neckModelMapZ (-1 / 2) (ε k) (w₁.1, 0)) ∈ step3GuideClosedBox (ρ_b2 k) :=
      step3GuideBox_subset_closedBox _ (by simpa [hN_ε₂ k] using hneck₂_in_box k (w₁, z₀) hw₁)
    have h1_clr : (N k).toAnnularCInfFramedSphere.core w₁ ∉ C₂G k ∪ C₂L k :=
      hclr₂ k (h1_val ▸ ⟨_, hz1_box, rfl⟩)
    have h1_V : (N k).toAnnularCInfFramedSphere.core w₁ ∈ closure (V (k, false)) :=
      subset_closure (hneck₂_core_in_V k w₁ hw₁)
    have hz1_U : D_nf₂ k ((B₂ k).Φ_final (δ k) (neckModelMapZ (-1 / 2) (ε k) (w₁.1, 0))) ∈
        Metric.thickening (ρ_g (k, false)) step3GuideAxis :=
      hDbox₂ k ⟨_, step3GuideBox_subset_closedBox _ (hρ_b2_sub k hz1_box), rfl⟩
    rcases hw₂ with hmid | hnorth | hsouth
    · obtain ⟨h2_val, h2_lat⟩ := step3_doubleTube_core_mid_c7 (N k) hmid
      set b : SphereS2 := ⟨doubleBeltMid w₂.1, doubleBeltMid_mem_sphere (hmid.trans (by norm_num))⟩
      set y : SphereS2 := (Ψ k).toHomeomorph b
      have hy_eq : (N k).toAnnularCInfFramedSphere.core w₂ = (L₀ k).core y := by
        rw [h2_val, hL_final_core_eq k b]
      by_cases hy_pat : y.1 2 < -1 + η₂L k
      · obtain ⟨hq_lt, hq_inv⟩ := hpat₂L_S k y hy_pat
        set q : Euc 2 := neckPolarGnomonic y.1
        have hq_ball : euc4IncL_A6 q ∈ Metric.ball (0 : Euc4) (B₂ k).r_H := by
          rw [mem_ball_zero_iff, norm_euc4IncL_A6_c7]; exact hq_lt.trans_le (ha₂L_le k)
        have h2_H₀ : (N k).toAnnularCInfFramedSphere.core w₂ = (E_g (k, false) ∘ D_nf₂ k) ((B₂ k).H₀ (euc4IncL_A6 q)) := by
          rw [hB₂_F₀ k _ hq_ball, hy_eq]
          change (L₀ k).core y = (L₀ k).extMap (neckGnomonicInv (-1) (euc4PrjL_A6 (euc4IncL_A6 q)),
            0 + (ContinuousLinearEquiv.refl ℝ (Euc 2)) (euc4PrjR_A6 (euc4IncL_A6 q)))
          rw [euc4PrjL_incL_c7, euc4PrjR_incL_c7, map_zero, add_zero, hq_inv]
          exact ((L₀ k).extMap_eq y z₀).symm
        rw [h1_val, h2_H₀] at hEq
        have hE_cancel := (hE_spec (k, false)).2.2.1 hz1_U (hB₂_H₀_U k _ hq_ball) hEq
        have hΦ_eq := (D_nf₂ k).injective hE_cancel
        exact hret₂L k (δ k) (hδ_pos k)
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
          (ε k) (hε_pos k) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          w₁ hw₁ q b hq_lt (by linarith [(abs_lt.mp h2_lat).1]) (hq_inv.trans (hΨ_to k b.1)) hΦ_eq
      · exact h1_clr (Or.inr ⟨y, le_of_not_gt hy_pat, hy_eq.symm.trans hEq.symm⟩)
    · obtain ⟨h2_val, _⟩ := step3_doubleTube_core_north_c7 (N k) hnorth
      obtain ⟨u, hu⟩ := hgP_range_G_all k ⟨⟨doubleCapNorth w₂.1, doubleCapNorth_mem_sphere (by linarith)⟩, rfl⟩
      have hobs : (N k).toAnnularCInfFramedSphere.core w₂ ∈
          step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k, false) :=
        Or.inr (Or.inr (mem_iUnion.mpr ⟨(k, true), u, fun h => Bool.false_ne_true (congrArg Prod.snd h.1).symm, hu.trans h2_val.symm⟩))
      exact Set.disjoint_left.mp (hV_obs (k, false)) h1_V (hEq ▸ hobs)
    · obtain ⟨h2_val, h2_lat⟩ := step3_doubleTube_core_south_c7 (N k) hsouth
      set b : SphereS2 := ⟨doubleCapSouth w₂.1, doubleCapSouth_mem_sphere (by linarith)⟩
      set b' : SphereS2 := reflectZSphereS2 b
      have hb'_lat : -1 / 4 < b'.1 2 := by change -1 / 4 < -b.1 2; linarith
      set y : SphereS2 := (Φ_δ k).toHomeomorph b'
      have hy_eq : (N k).toAnnularCInfFramedSphere.core w₂ = (G_all (k, false)).core y := by
        rw [h2_val, hG_all_core_eq]
        change (((G_final k).shiftFrame (GP.v₂ k) (r_final k) (hr_final_pos k) (hb₂_f k)).reverseOrientZ4D).framing (b, z₀) = _
        rw [← (((G_final k).shiftFrame (GP.v₂ k) (r_final k) (hr_final_pos k) (hb₂_f k)).reverseOrientZ4D).extMap_eq b z₀]
        change (GP.G₀ k).extMap ((Φ_δ k).toFun (unitVec3 b'.1), GP.v₂ k + r_final k • reflectV0Euc2CLE 0) = _
        rw [unitVec3_of_mem_sphere b'.2, reflectV0Euc2CLE_zero, smul_zero, add_zero]; rfl
      by_cases hy_pat : y.1 2 < -1 + η₂G k
      · obtain ⟨hq_lt, hq_inv⟩ := hpat₂G k y hy_pat
        set q : Euc 2 := neckSouthStereo y.1
        have hq_ball : euc4IncL_A6 q ∈ Metric.ball (0 : Euc4) (B₂ k).r_H := by
          rw [mem_ball_zero_iff, norm_euc4IncL_A6_c7]; exact hq_lt.trans_le (ha₂G_le k)
        have h2_H₁ : (N k).toAnnularCInfFramedSphere.core w₂ = (E_g (k, false) ∘ D_nf₂ k) ((B₂ k).H₁ (euc4IncL_A6 q)) := by
          rw [hB₂_F₁ k _ hq_ball, hy_eq, hG_all_core_eq]
          change (GP.G₀ k).extMap (y.1, GP.v₂ k) =
            (GP.G₀ k).extMap (neckSouthStereoInv (euc4PrjL_A6 (euc4IncL_A6 q)),
              GP.v₂ k + (reflectV1Euc2CLE.trans reflectV0Euc2CLE) (euc4PrjR_A6 (euc4IncL_A6 q)))
          rw [euc4PrjL_incL_c7, euc4PrjR_incL_c7, map_zero, add_zero, hq_inv]
        rw [h1_val, h2_H₁] at hEq
        have hE_cancel := (hE_spec (k, false)).2.2.1 hz1_U (hB₂_H₁_U k _ hq_ball) hEq
        have hΦ_eq := (D_nf₂ k).injective hE_cancel
        exact hret₂G k (δ k) (hδ_pos k)
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
          (ε k) (hε_pos k) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          w₁ hw₁ q b' hq_lt hb'_lat (hq_inv.trans (hΦδ_to k b'.1)) hΦ_eq
      · exact h1_clr (Or.inl ⟨y, le_of_not_gt hy_pat, hy_eq.symm.trans hEq.symm⟩)

  -- Step 13: Assemble `SmoothDoubleTubedCliffordNeckFamily orient X.C I_final.discCInf I_final.L`!
  have hL_final_eq_fun : I_final.L = L_final := funext hL_final_eq
  let F_neck : SmoothDoubleTubedCliffordNeckFamily orient X.C I_final.discCInf L_final :=
    { G := G_final
      G_bij := fun k => (GP.G₀ k).reparamS2_bijective_fderiv (Φ_δ k) (GP.G₀_bij k)
      G_disj_bdy := fun k l => Set.disjoint_left.mpr fun m hmG hmb => by
        rw [AnnularCInfFramedSphere.reparamS2_range_framing] at hmG
        exact GP.G₀_avoid_Ocol k hmG (hdisc_bdy_Ocol l hmb)
      v₁ := GP.v₁
      v₂ := GP.v₂
      r₀ := r_final
      hr₀ := hr_final_pos
      hb₁ := hb₁_f
      hb₂ := hb₂_f
      gPos_retained_disj_KW := fun k w v hw hKW_mem => by
        let w' := (Φ_δ k).toHomeomorph w
        have hw'_ne : w' ≠ southPoleS2 := by
          intro hsp
          have h1 : (⟨mobiusBoostZ (mobiusSouthParam (δ k)) w.1,
              mobiusBoostZ_mem_sphere (mobiusSouthParam_abs_lt_one (hδ_pos k)) w⟩ : SphereS2) = southPoleS2 :=
            (hΦδ_homeo k w).symm.trans hsp
          have hw_sp := (mobiusBoostZ_eq_southPole_iff_c7 (mobiusSouthParam_abs_lt_one (hδ_pos k)) w).mp h1
          rw [hw_sp, southPoleS2_coord2_c7] at hw; linarith
        have hfr : (gP_final k).framing (w, v) = (GP.G₀ k).framing (w', ⟨GP.v₁ k + r_final k • v.1, by
            rw [mem_closedBall_zero_iff]
            have hv := mem_closedBall_zero_iff.mp v.2
            calc ‖GP.v₁ k + r_final k • v.1‖ ≤ ‖GP.v₁ k‖ + ‖r_final k • v.1‖ := norm_add_le _ _
              _ = ‖GP.v₁ k‖ + r_final k * ‖v.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr_final_pos k)]
              _ ≤ 1 := by nlinarith [hb₁_f k, hr_final_pos k]⟩) := rfl
        rw [hfr] at hKW_mem
        rcases hKW_mem with hsph | hcol
        · exact GP.G₀_avoid_Osph_off_pole k w' _ hw'_ne hsph
        · rcases mem_iUnion.mp hcol with ⟨l, z, hz, hzEq⟩
          exact GP.G₀_avoid_Ocol k ⟨(w', _), rfl⟩ (mem_iUnion.mpr ⟨l, subset_closure (X.hsub l
            ⟨z, whitneyModelOuterCollar_subset_outerThickOpen' ⟨hz.1, hz.2.le⟩, hzEq⟩)⟩)
      gNeg_retained_disj_KW := fun k w v hw hKW_mem => by
        let w' := (Φ_δ k).toHomeomorph (reflectZSphereS2 w)
        have hw'_ne : w' ≠ southPoleS2 := by
          intro hsp
          have h1 : (⟨mobiusBoostZ (mobiusSouthParam (δ k)) (reflectZSphereS2 w).1,
              mobiusBoostZ_mem_sphere (mobiusSouthParam_abs_lt_one (hδ_pos k)) (reflectZSphereS2 w)⟩ : SphereS2) =
              southPoleS2 := (hΦδ_homeo k (reflectZSphereS2 w)).symm.trans hsp
          have hwr := (mobiusBoostZ_eq_southPole_iff_c7 (mobiusSouthParam_abs_lt_one (hδ_pos k)) (reflectZSphereS2 w)).mp h1
          have h2 := congrArg (fun z : SphereS2 => z.1 2) hwr
          change -w.1 2 = -1 at h2; linarith
        have hfr : (gN_final k).framing (w, v) = (GP.G₀ k).framing (w', ⟨GP.v₂ k + r_final k • reflectV0Euc2CLE v.1, by
            rw [mem_closedBall_zero_iff]
            have hv : ‖reflectV0Euc2CLE v.1‖ ≤ 1 := by
              rw [norm_reflectV0Euc2CLE_c7]; exact mem_closedBall_zero_iff.mp v.2
            calc ‖GP.v₂ k + r_final k • reflectV0Euc2CLE v.1‖ ≤ ‖GP.v₂ k‖ + ‖r_final k • reflectV0Euc2CLE v.1‖ := norm_add_le _ _
              _ = ‖GP.v₂ k‖ + r_final k * ‖reflectV0Euc2CLE v.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr_final_pos k)]
              _ ≤ 1 := by nlinarith [hb₂_f k, hr_final_pos k]⟩) := rfl
        rw [hfr] at hKW_mem
        rcases hKW_mem with hsph | hcol
        · exact GP.G₀_avoid_Osph_off_pole k w' _ hw'_ne hsph
        · rcases mem_iUnion.mp hcol with ⟨l, z, hz, hzEq⟩
          exact GP.G₀_avoid_Ocol k ⟨(w', _), rfl⟩ (mem_iUnion.mpr ⟨l, subset_closure (X.hsub l
            ⟨z, whitneyModelOuterCollar_subset_outerThickOpen' ⟨hz.1, hz.2.le⟩, hzEq⟩)⟩)
      N := N
      neck₁_disj_KW := hneck₁_disj_KW
      neck₂_disj_KW := hneck₂_disj_KW
      neck₁_disj_bdy := hneck₁_disj_bdy
      neck₂_disj_bdy := hneck₂_disj_bdy
      D_small := fun _ => step3_zero_controlDiameter _ _
      lf_family := by
        have hdisc_lf' : LocallyFinite (fun k : Col.χ => Set.range (I_final.discCInf k).framing) := by
          rw [hI_final_disc, hdisc_eq]; exact hdisc_lf
        have hL_lf' : LocallyFinite (fun k : Col.χ => Set.range (L_final k).framing) :=
          X.C.φ_lf.subset fun k => by rw [← hL_final_eq k]; exact I_final.L_sub_thick k
        have hG_lf' : LocallyFinite (fun k : Col.χ => Set.range (G_final k).framing) :=
          GP.G₀_lf.subset fun k => by rw [AnnularCInfFramedSphere.reparamS2_range_framing]
        have hV1_lf : LocallyFinite (fun k : Col.χ => closure (V (k, true))) :=
          hV_lf.comp_injective fun _ _ h => congrArg Prod.fst h
        have hV2_lf : LocallyFinite (fun k : Col.χ => closure (V (k, false))) :=
          hV_lf.comp_injective fun _ _ h => congrArg Prod.fst h
        refine step3_locallyFinite_union hdisc_lf'
          (step3_smoothDoubleTube_final_framing_locallyFinite L_final G_final GP.v₁ GP.v₂
            r_final hr_final_pos hb₁_f hb₂_f N hL_lf' hG_lf'
            (fun k => closure (V (k, true))) (fun k => closure (V (k, false))) hV1_lf hV2_lf ?_ ?_)
        · rintro k _ ⟨_, ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩, rfl⟩
          exact subset_closure (hneck₁_in_V k (⟨p.1, hp1⟩, ⟨p.2, hp3⟩) hp2)
        · rintro k _ ⟨_, ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩, rfl⟩
          exact subset_closure (hneck₂_in_V k (⟨p.1, hp1⟩, ⟨p.2, hp3⟩) hp2)
      disc_avoid_neck₁ := fun k₁ k₂ u w hw hEq => by
        have hD : (I_final.discCInf k₁).core u ∈ Disc :=
          mem_iUnion.mpr ⟨k₁, u, by rw [congrFun hI_final_disc k₁]⟩
        exact Set.disjoint_left.mp (hV_obs (k₂, true)) (subset_closure (hneck₁_core_in_V k₂ w hw))
          (hEq ▸ Or.inl (Or.inr hD))
      disc_avoid_neck₂ := fun k₁ k₂ u w hw hEq => by
        have hD : (I_final.discCInf k₁).core u ∈ Disc :=
          mem_iUnion.mpr ⟨k₁, u, by rw [congrFun hI_final_disc k₁]⟩
        exact Set.disjoint_left.mp (hV_obs (k₂, false)) (subset_closure (hneck₂_core_in_V k₂ w hw))
          (hEq ▸ Or.inl (Or.inr hD))
      disc_gPos_north := fun k₁ k₂ u w hEq => by
        rw [congrFun hI_final_disc k₁, hgP_core_eq k₂] at hEq
        exact GP.zone_gP_of_mobius k₂ (δ k₂) (hδ_pos k₂) (hδ_le_zone k₂) w
          (Or.inr (Or.inr (Or.inl ⟨k₁, u, by rw [← hΦδ_homeo k₂ w]; exact hEq⟩)))
      disc_gNeg_south := fun k₁ k₂ u w hEq => by
        rw [congrFun hI_final_disc k₁, hgN_core_eq k₂] at hEq
        exact GP.zone_gN_of_mobius k₂ (δ k₂) (hδ_pos k₂) (hδ_le_zone k₂) w
          (Or.inr (Or.inr (Or.inl ⟨k₁, u, by rw [← hΦδn_homeo k₂ w]; exact hEq⟩)))
      disc_gPos_fin := fun k₁ k₂ => (hdisc_tr k₁ k₂).choose
      disc_gNeg_fin := fun k₁ k₂ => (hdisc_tr k₁ k₂).choose_spec.choose
      disc_gPos_tr := fun k₁ k₂ => (hdisc_tr k₁ k₂).choose_spec.choose_spec.1
      disc_gNeg_tr := fun k₁ k₂ => (hdisc_tr k₁ k₂).choose_spec.choose_spec.2.1
      disc_g_cancel := fun k₁ k₂ => (hdisc_tr k₁ k₂).choose_spec.choose_spec.2.2
      L_avoid_neck₁ := fun k₁ k₂ hne w₁ w₂ hw₂ hEq => by
        have hobs : (L_final k₁).core w₁ ∈ step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k₂, true) := by
          rw [hL_final_core_eq k₁ w₁]
          exact Or.inr (Or.inl (mem_iUnion.mpr ⟨k₁, (Ψ k₁).toHomeomorph w₁, fun h => hne h.1, rfl⟩))
        exact Set.disjoint_left.mp (hV_obs (k₂, true)) (subset_closure (hneck₁_core_in_V k₂ w₂ hw₂)) (hEq ▸ hobs)
      L_avoid_neck₂ := fun k₁ k₂ hne w₁ w₂ hw₂ hEq => by
        have hobs : (L_final k₁).core w₁ ∈ step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k₂, false) := by
          rw [hL_final_core_eq k₁ w₁]
          exact Or.inr (Or.inl (mem_iUnion.mpr ⟨k₁, (Ψ k₁).toHomeomorph w₁, fun h => hne h.1, rfl⟩))
        exact Set.disjoint_left.mp (hV_obs (k₂, false)) (subset_closure (hneck₂_core_in_V k₂ w₂ hw₂)) (hEq ▸ hobs)
      L_gPos_zone := fun k₁ k₂ w₁ w₂ hEq =>
        (hgP_avoid_Ocol k₂ ⟨w₂, rfl⟩ (hEq ▸ hL₀_core_Ocol k₁ (hL_final_range_core k₁ ▸ ⟨w₁, rfl⟩))).elim
      L_gNeg_zone := fun k₁ k₂ w₁ w₂ hEq =>
        (hgN_avoid_Ocol k₂ ⟨w₂, rfl⟩ (hEq ▸ hL₀_core_Ocol k₁ (hL_final_range_core k₁ ▸ ⟨w₁, rfl⟩))).elim
      L_gPos_fin := fun k₁ k₂ => by
        have he : {q : SphereS2 × SphereS2 | (L_final k₁).core q.1 = (gP_final k₂).core q.2} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
            hgP_avoid_Ocol k₂ ⟨q.2, rfl⟩ (hq ▸ hL₀_core_Ocol k₁ (hL_final_range_core k₁ ▸ ⟨q.1, rfl⟩))
        rw [he]; exact Set.finite_empty
      L_gNeg_fin := fun k₁ k₂ => by
        have he : {q : SphereS2 × SphereS2 | (L_final k₁).core q.1 = (gN_final k₂).core q.2} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
            hgN_avoid_Ocol k₂ ⟨q.2, rfl⟩ (hq ▸ hL₀_core_Ocol k₁ (hL_final_range_core k₁ ▸ ⟨q.1, rfl⟩))
        rw [he]; exact Set.finite_empty
      L_gPos_tr := fun k₁ k₂ q hq =>
        (hgP_avoid_Ocol k₂ ⟨q.2, rfl⟩ (hq ▸ hL₀_core_Ocol k₁ (hL_final_range_core k₁ ▸ ⟨q.1, rfl⟩))).elim
      L_gNeg_tr := fun k₁ k₂ q hq =>
        (hgN_avoid_Ocol k₂ ⟨q.2, rfl⟩ (hq ▸ hL₀_core_Ocol k₁ (hL_final_range_core k₁ ▸ ⟨q.1, rfl⟩))).elim
      L_g_cancel := fun k₁ k₂ => by
        have heP : ∀ q : {q : SphereS2 × SphereS2 | (L_final k₁).core q.1 = (gP_final k₂).core q.2}, False := fun q =>
          hgP_avoid_Ocol k₂ ⟨q.1.2, rfl⟩ (q.2 ▸ hL₀_core_Ocol k₁ (hL_final_range_core k₁ ▸ ⟨q.1.1, rfl⟩))
        have heN : ∀ q : {q : SphereS2 × SphereS2 | (L_final k₁).core q.1 = (gN_final k₂).core q.2}, False := fun q =>
          hgN_avoid_Ocol k₂ ⟨q.1.2, rfl⟩ (q.2 ▸ hL₀_core_Ocol k₁ (hL_final_range_core k₁ ▸ ⟨q.1.1, rfl⟩))
        dsimp only
        rw [Finset.sum_eq_zero fun q _ => (heP q).elim, Finset.sum_eq_zero fun q _ => (heN q).elim, add_zero]
      dual_avoid_neck₁ := fun k₁ k₂ hne w₁ w₂ hw₂ hEq => by
        have hV2 : (N k₂).toAnnularCInfFramedSphere.core w₂ ∈ closure (V (k₂, true)) :=
          subset_closure (hneck₁_core_in_V k₂ w₂ hw₂)
        rcases (N k₁).range_core_subset_step3 ⟨w₁, rfl⟩ with (((hL | hP) | hN) | hB1) | hB2
        · obtain ⟨u, hu⟩ := hL
          have hobs : (N k₁).toAnnularCInfFramedSphere.core w₁ ∈
              step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k₂, true) :=
            Or.inr (Or.inl (mem_iUnion.mpr ⟨k₁, (Ψ k₁).toHomeomorph u, fun h => hne h.1, (hL_final_core_eq k₁ u).symm.trans hu⟩))
          exact Set.disjoint_left.mp (hV_obs (k₂, true)) hV2 (hEq ▸ hobs)
        · obtain ⟨u, hu⟩ := hgP_range_G_all k₁ hP
          have hobs : (N k₁).toAnnularCInfFramedSphere.core w₁ ∈
              step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k₂, true) :=
            Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₁, true), u, fun h => hne (congrArg Prod.fst h.1), hu⟩))
          exact Set.disjoint_left.mp (hV_obs (k₂, true)) hV2 (hEq ▸ hobs)
        · obtain ⟨u, hu⟩ := hgN_range_G_all k₁ hN
          have hobs : (N k₁).toAnnularCInfFramedSphere.core w₁ ∈
              step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k₂, true) :=
            Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₁, false), u, fun h => hne (congrArg Prod.fst h.1), hu⟩))
          exact Set.disjoint_left.mp (hV_obs (k₂, true)) hV2 (hEq ▸ hobs)
        · obtain ⟨u, hu, huEq⟩ := hB1
          exact Set.disjoint_left.mp (hV_pw (show (k₁, true) ≠ (k₂, true) from fun h => hne (congrArg Prod.fst h)))
            (huEq ▸ subset_closure (hneck₁_core_in_V k₁ u hu)) (hEq.symm ▸ hV2)
        · obtain ⟨u, hu, huEq⟩ := hB2
          exact Set.disjoint_left.mp (hV_pw (show (k₁, false) ≠ (k₂, true) from fun h => by cases h))
            (huEq ▸ subset_closure (hneck₂_core_in_V k₁ u hu)) (hEq.symm ▸ hV2)
      dual_avoid_neck₂ := fun k₁ k₂ hne w₁ w₂ hw₂ hEq => by
        have hV2 : (N k₂).toAnnularCInfFramedSphere.core w₂ ∈ closure (V (k₂, false)) :=
          subset_closure (hneck₂_core_in_V k₂ w₂ hw₂)
        rcases (N k₁).range_core_subset_step3 ⟨w₁, rfl⟩ with (((hL | hP) | hN) | hB1) | hB2
        · obtain ⟨u, hu⟩ := hL
          have hobs : (N k₁).toAnnularCInfFramedSphere.core w₁ ∈
              step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k₂, false) :=
            Or.inr (Or.inl (mem_iUnion.mpr ⟨k₁, (Ψ k₁).toHomeomorph u, fun h => hne h.1, (hL_final_core_eq k₁ u).symm.trans hu⟩))
          exact Set.disjoint_left.mp (hV_obs (k₂, false)) hV2 (hEq ▸ hobs)
        · obtain ⟨u, hu⟩ := hgP_range_G_all k₁ hP
          have hobs : (N k₁).toAnnularCInfFramedSphere.core w₁ ∈
              step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k₂, false) :=
            Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₁, true), u, fun h => hne (congrArg Prod.fst h.1), hu⟩))
          exact Set.disjoint_left.mp (hV_obs (k₂, false)) hV2 (hEq ▸ hobs)
        · obtain ⟨u, hu⟩ := hgN_range_G_all k₁ hN
          have hobs : (N k₁).toAnnularCInfFramedSphere.core w₁ ∈
              step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k₂, false) :=
            Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₁, false), u, fun h => hne (congrArg Prod.fst h.1), hu⟩))
          exact Set.disjoint_left.mp (hV_obs (k₂, false)) hV2 (hEq ▸ hobs)
        · obtain ⟨u, hu, huEq⟩ := hB1
          exact Set.disjoint_left.mp (hV_pw (show (k₁, true) ≠ (k₂, false) from fun h => by cases h))
            (huEq ▸ subset_closure (hneck₁_core_in_V k₁ u hu)) (hEq.symm ▸ hV2)
        · obtain ⟨u, hu, huEq⟩ := hB2
          exact Set.disjoint_left.mp (hV_pw (show (k₁, false) ≠ (k₂, false) from fun h => hne (congrArg Prod.fst h)))
            (huEq ▸ subset_closure (hneck₂_core_in_V k₁ u hu)) (hEq.symm ▸ hV2)
      dual_L_mid := fun k₁ k₂ hne w₁ w₂ hEq => by
        exfalso
        rcases (N k₁).range_core_subset_step3 ⟨w₁, rfl⟩ with (((hL | hP) | hN) | hB1) | hB2
        · have hdisj : Disjoint (Set.range (I_final.L k₁).framing) (Set.range (I_final.L k₂).framing) :=
            I_final.L_pw hne
          rw [hL_final_eq k₁, hL_final_eq k₂] at hdisj
          exact Set.disjoint_left.mp hdisj ((L_final k₁).range_core_subset hL)
            (hEq ▸ (L_final k₂).range_core_subset ⟨w₂, rfl⟩)
        · exact hgP_avoid_Ocol k₁ hP (hEq ▸ hL₀_core_Ocol k₂ (hL_final_range_core k₂ ▸ ⟨w₂, rfl⟩))
        · exact hgN_avoid_Ocol k₁ hN (hEq ▸ hL₀_core_Ocol k₂ (hL_final_range_core k₂ ▸ ⟨w₂, rfl⟩))
        · obtain ⟨u, hu, huEq⟩ := hB1
          have hobs : (L_final k₂).core w₂ ∈ step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k₁, true) :=
            Or.inr (Or.inl (mem_iUnion.mpr ⟨k₂, (Ψ k₂).toHomeomorph w₂, fun h => hne h.1.symm, (hL_final_core_eq k₂ w₂).symm⟩))
          exact Set.disjoint_left.mp (hV_obs (k₁, true)) (huEq ▸ subset_closure (hneck₁_core_in_V k₁ u hu)) (hEq ▸ hobs)
        · obtain ⟨u, hu, huEq⟩ := hB2
          have hobs : (L_final k₂).core w₂ ∈ step3NeckGuideObstacle X.S_sys pair L₀ G_all Disc UL UG (k₁, false) :=
            Or.inr (Or.inl (mem_iUnion.mpr ⟨k₂, (Ψ k₂).toHomeomorph w₂, fun h => hne h.1.symm, (hL_final_core_eq k₂ w₂).symm⟩))
          exact Set.disjoint_left.mp (hV_obs (k₁, false)) (huEq ▸ subset_closure (hneck₂_core_in_V k₁ u hu)) (hEq ▸ hobs)
      dual_gPos_north := fun k₁ k₂ hne =>
        (N k₁).external_zone_of_parts (gP_final k₂) (fun w => -1 / 4 < w.1 2)
          (Set.disjoint_left.mpr fun _ h1 h2 => hgP_avoid_Ocol k₂ h2 (hL₀_core_Ocol k₁ (hL_final_range_core k₁ ▸ h1)))
          (Set.disjoint_left.mpr fun _ ⟨u, hu, huEq⟩ h2 => by
            obtain ⟨v, hv⟩ := hgP_range_G_all k₂ h2
            exact Set.disjoint_left.mp (hV_obs (k₁, true)) (huEq ▸ subset_closure (hneck₁_core_in_V k₁ u hu))
              (Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₂, true), v, fun h => hne (congrArg Prod.fst h.1).symm, hv⟩))))
          (Set.disjoint_left.mpr fun _ ⟨u, hu, huEq⟩ h2 => by
            obtain ⟨v, hv⟩ := hgP_range_G_all k₂ h2
            exact Set.disjoint_left.mp (hV_obs (k₁, false)) (huEq ▸ subset_closure (hneck₂_core_in_V k₁ u hu))
              (Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₂, true), v, fun h => hne (congrArg Prod.fst h.1).symm, hv⟩))))
          (fun a w hEq => by
            rw [hgP_core_eq k₁, hgP_core_eq k₂] at hEq
            exact GP.zone_gP_of_mobius k₂ (δ k₂) (hδ_pos k₂) (hδ_le_zone k₂) w
              (Or.inr (Or.inr (Or.inr ⟨k₁, hne, Or.inl ⟨(Φ_δ k₁).toHomeomorph a, by rw [← hΦδ_homeo k₂ w]; exact hEq⟩⟩))))
          (fun a w hEq => by
            rw [hgN_core_eq k₁, hgP_core_eq k₂] at hEq
            exact GP.zone_gP_of_mobius k₂ (δ k₂) (hδ_pos k₂) (hδ_le_zone k₂) w
              (Or.inr (Or.inr (Or.inr ⟨k₁, hne, Or.inr ⟨(Φ_δ_neg k₁).toHomeomorph a, by rw [← hΦδ_homeo k₂ w]; exact hEq⟩⟩))))
      dual_gNeg_south := fun k₁ k₂ hne =>
        (N k₁).external_zone_of_parts (gN_final k₂) (fun w => w.1 2 < 1 / 4)
          (Set.disjoint_left.mpr fun _ h1 h2 => hgN_avoid_Ocol k₂ h2 (hL₀_core_Ocol k₁ (hL_final_range_core k₁ ▸ h1)))
          (Set.disjoint_left.mpr fun _ ⟨u, hu, huEq⟩ h2 => by
            obtain ⟨v, hv⟩ := hgN_range_G_all k₂ h2
            exact Set.disjoint_left.mp (hV_obs (k₁, true)) (huEq ▸ subset_closure (hneck₁_core_in_V k₁ u hu))
              (Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₂, false), v, fun h => hne (congrArg Prod.fst h.1).symm, hv⟩))))
          (Set.disjoint_left.mpr fun _ ⟨u, hu, huEq⟩ h2 => by
            obtain ⟨v, hv⟩ := hgN_range_G_all k₂ h2
            exact Set.disjoint_left.mp (hV_obs (k₁, false)) (huEq ▸ subset_closure (hneck₂_core_in_V k₁ u hu))
              (Or.inr (Or.inr (mem_iUnion.mpr ⟨(k₂, false), v, fun h => hne (congrArg Prod.fst h.1).symm, hv⟩))))
          (fun a w hEq => by
            rw [hgP_core_eq k₁, hgN_core_eq k₂] at hEq
            exact GP.zone_gN_of_mobius k₂ (δ k₂) (hδ_pos k₂) (hδ_le_zone k₂) w
              (Or.inr (Or.inr (Or.inr ⟨k₁, hne, Or.inl ⟨(Φ_δ k₁).toHomeomorph a, by rw [← hΦδn_homeo k₂ w]; exact hEq⟩⟩))))
          (fun a w hEq => by
            rw [hgN_core_eq k₁, hgN_core_eq k₂] at hEq
            exact GP.zone_gN_of_mobius k₂ (δ k₂) (hδ_pos k₂) (hδ_le_zone k₂) w
              (Or.inr (Or.inr (Or.inr ⟨k₁, hne, Or.inr ⟨(Φ_δ_neg k₁).toHomeomorph a, by rw [← hΦδn_homeo k₂ w]; exact hEq⟩⟩))))
      dual_gPos_fin := fun k₁ k₂ hne => (hcross_tr k₁ k₂ hne).choose
      dual_gNeg_fin := fun k₁ k₂ hne => (hcross_tr k₁ k₂ hne).choose_spec.choose
      dual_gPos_tr := fun k₁ k₂ hne => (hcross_tr k₁ k₂ hne).choose_spec.choose_spec.1
      dual_gNeg_tr := fun k₁ k₂ hne => (hcross_tr k₁ k₂ hne).choose_spec.choose_spec.2.1
      dual_g_cancel := fun k₁ k₂ hne => (hcross_tr k₁ k₂ hne).choose_spec.choose_spec.2.2
      hNeck₁_inj := fun k => by
        have hε16 : (N k).ε₁ ≤ 1 / 16 := by rw [hN_ε₁ k]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (hε₀_n_le k)
        have hεB : (N k).ε₁ ≤ (B₁ k).ε := by rw [hN_ε₁ k]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        exact ((N k).inj_core_neck1_extended hε16
          ((hN_inj₁ k).mono (smoothNeckGuideCylinder_subset_B_cyl_c7 (B₁ k) hεB))).mono
          fun (w : SphereS2) (hw : |w.1 2 - 1 / 2| ≤ 1 / 8) => lt_of_le_of_lt hw (by norm_num)
      hNeck₂_inj := fun k => by
        have hε16 : (N k).ε₂ ≤ 1 / 16 := by rw [hN_ε₂ k]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (hε₀_n_le k)
        have hεB : (N k).ε₂ ≤ (B₂ k).ε := by rw [hN_ε₂ k]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        exact ((N k).inj_core_neck2_extended hε16
          ((hN_inj₂ k).mono (smoothNeckGuideCylinder_subset_B_cyl_c7 (B₂ k) hεB))).mono
          fun (w : SphereS2) (hw : |w.1 2 + 1 / 2| ≤ 1 / 8) => lt_of_le_of_lt hw (by norm_num)
      hNecks_disj := fun k w₁ w₂ hw₁ hw₂ hEq =>
        Set.disjoint_left.mp (hV_pw (show (k, true) ≠ (k, false) from fun h => by cases h))
          (subset_closure (hneck₁_core_in_V k w₁ hw₁)) (hEq ▸ subset_closure (hneck₂_core_in_V k w₂ hw₂))
      hNeck₁_avoid_rest := hNeck₁_avoid_rest
      hNeck₂_avoid_rest := hNeck₂_avoid_rest
      hPP_zone := fun k w₁ w₂ hne hEq => by
        rw [hgP_core_eq k] at hEq
        refine ⟨GP.zone_gP_of_mobius k (δ k) (hδ_pos k) (hδ_le_zone k) w₁
            (Or.inl ⟨(Φ_δ k).toHomeomorph w₂, fun h => hne ((Φ_δ k).toHomeomorph.injective ((hΦδ_homeo k w₁).trans h)),
              by rw [← hΦδ_homeo k w₁]; exact hEq⟩),
          GP.zone_gP_of_mobius k (δ k) (hδ_pos k) (hδ_le_zone k) w₂
            (Or.inl ⟨(Φ_δ k).toHomeomorph w₁, fun h => hne ((Φ_δ k).toHomeomorph.injective ((hΦδ_homeo k w₂).trans h)).symm,
              by rw [← hΦδ_homeo k w₂]; exact hEq.symm⟩)⟩
      hNN_zone := fun k w₁ w₂ hne hEq => by
        rw [hgN_core_eq k] at hEq
        refine ⟨GP.zone_gN_of_mobius k (δ k) (hδ_pos k) (hδ_le_zone k) w₁
            (Or.inl ⟨(Φ_δ_neg k).toHomeomorph w₂, fun h => hne ((Φ_δ_neg k).toHomeomorph.injective ((hΦδn_homeo k w₁).trans h)),
              by rw [← hΦδn_homeo k w₁]; exact hEq⟩),
          GP.zone_gN_of_mobius k (δ k) (hδ_pos k) (hδ_le_zone k) w₂
            (Or.inl ⟨(Φ_δ_neg k).toHomeomorph w₁, fun h => hne ((Φ_δ_neg k).toHomeomorph.injective ((hΦδn_homeo k w₂).trans h)).symm,
              by rw [← hΦδn_homeo k w₂]; exact hEq.symm⟩)⟩
      hPN_zone := fun k wP wN hEq => by
        rw [hgP_core_eq k, hgN_core_eq k] at hEq
        refine ⟨GP.zone_gP_of_mobius k (δ k) (hδ_pos k) (hδ_le_zone k) wP
            (Or.inr (Or.inl ⟨(Φ_δ_neg k).toHomeomorph wN, by rw [← hΦδ_homeo k wP]; exact hEq⟩)),
          GP.zone_gN_of_mobius k (δ k) (hδ_pos k) (hδ_le_zone k) wN
            (Or.inr (Or.inl ⟨(Φ_δ k).toHomeomorph wP, by rw [← hΦδn_homeo k wN]; exact hEq⟩))⟩
      hfin_PP := fun k => (hself_tr k).choose
      hfin_NN := fun k => (hself_tr k).choose_spec.choose
      hfin_PN := fun k => (hself_tr k).choose_spec.choose_spec.choose
      htr_PP := fun k => (hself_tr k).choose_spec.choose_spec.choose_spec.1
      htr_NN := fun k => (hself_tr k).choose_spec.choose_spec.choose_spec.2.1
      htr_PN := fun k => (hself_tr k).choose_spec.choose_spec.choose_spec.2.2.1
      hsum_G := fun k => (hself_tr k).choose_spec.choose_spec.choose_spec.2.2.2 }
  exact ⟨⟨I_final, hL_final_eq_fun.symm ▸ F_neck⟩⟩

/-- **Close7 Module 3 Main Witness Theorem**: For any regular A7 dual package `G_dual`,
diagonal data `(θ_S, θ_T, p)`, outer collar `Col`, and fixed raw geometry `X`, constructs
a complete `Step3PreparedSmoothNeckWitness5D orient X.C X.S_big`. -/
theorem exists_step3_preparedSmoothNeckWitness_c7
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D_end : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D_end eU δ_in) :
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid)
      (A' : BKKPR20Step2Data5D hU S.Wctrl orient)
      (G_dual : Step3GeometricDualPackage_A7 A'.belt A'.att)
      (_hG_reg : ∀ (i : A'.ι ⊕ A'.κ) (w : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((G_dual.dual i).framing (w, v)) ∘
            annularSphereLocalFramedMap4D (G_dual.dual i) w)
            (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
      (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid)
      (hpS : ∀ i, (A'.belt i).core (θ_S i) = p i)
      (hpT : ∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i)
      (hdiag : ∀ i, manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
        (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
        (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1),
      let Col := Classical.choice
        (exists_step3_outerCollarAvoidingDuals_5d A' G_dual θ_S θ_T p hpS hpT hdiag)
      let F := G_dual.toLocallyFiniteGeometry Col
      let X := step3_fixedRawGeometry A' F
        (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
          S.F_self_smooth_int S.regular_level_five_halves)
      Nonempty (Step3PreparedSmoothNeckWitness5D orient X.C X.S_big) := by
  let M_mid := BKKPR20MiddleLevel5D S
  let : ChartedSpace Euc4 M_mid :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : LocallyCompactSpace M_mid := ChartedSpace.locallyCompactSpace Euc4 M_mid
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A' G_dual hG_reg θ_S θ_T p hpS hpT hdiag
  exact exists_step3_preparedSmoothNeckWitness_core_c7 orient
    (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
      S.F_self_smooth_int S.regular_level_five_halves)
    A' G_dual hG_reg θ_S θ_T p hpS hpT hdiag

end MainAssembly

/-! ## Section 3 — Unconditional Closure of Frontier #7 and Step 3 -/

/-- **Unconditional Closure of Frontier #7 (`Step3SelectedA7RawNeckProducerResidual5D`)**
via the A7 regular finger-move producer and Close7 generic partner + smooth double-tube assembly. -/
theorem step3SelectedA7RawNeckProducerResidual5D_closed :
    Step3SelectedA7RawNeckProducerResidual5D := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ_small L₀ hL₀_track
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', G_dual, hG_reg⟩ :=
    exists_step3_fingerMoveProducer_regular_A7 S pkg hδ_small L₀ hL₀_track orient A
  exact ⟨A', G_dual, fun θ_S θ_T p hpS hpT hdiag =>
    exists_step3_preparedSmoothNeckWitness_c7 S orient A' G_dual hG_reg θ_S θ_T p hpS hpT hdiag⟩

/-- **Unconditional Closure of Step 3 (`BKKPR20Step3Obligation5D_preparedSmoothNecks`)**. -/
theorem step3_unconditional_closed :
    BKKPR20Step3Obligation5D_preparedSmoothNecks :=
  step3_prepared_smooth_obligation_of_selectedA7Necks step3SelectedA7RawNeckProducerResidual5D_closed

#print axioms exists_step3_preparedSmoothNeckWitness_c7
#print axioms step3SelectedA7RawNeckProducerResidual5D_closed
#print axioms step3_unconditional_closed

end Poincare4DModern.Outer
