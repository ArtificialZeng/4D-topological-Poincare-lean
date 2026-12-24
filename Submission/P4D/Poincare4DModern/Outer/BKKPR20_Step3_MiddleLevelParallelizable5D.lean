import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SpinParityAndCollarTwist5D
import Submission.P4D.Poincare4DModern.Outer.SmoothCappedCylinder5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — Unconditional Stable Parallelizability of Regular Middle Levels (Audit #3 `N6`)

This module closes **Audit #3 `N6`**: every smooth regular level set
`M_c = {w : CappedInterior U // g w = c}` inside the open capped cylinder `CappedInterior U ≅ P × (0, 1)`
over ANY smooth, metrizable, second-countable, locally compact, **contractible** 4-manifold `P`
is **smoothly stably parallelizable** (`IsSmoothStablyParallelizable4D M_c`, i.e. `TM_c ⊕ ℝ ≅ M_c × ℝ⁵`),
using ONLY standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Part 1 — Smooth CLM Matrix Inversion (`clmInv`) & Perturbation Invertibility**:
   - Explicit `C^∞` matrix-adjugate inverse `clmInv : (Euc m →L[ℝ] Euc m) → (Euc m →L[ℝ] Euc m)` on
     bijective linear endomorphisms of `Euc m`.
   - Operator-norm perturbation invertibility: `‖T‖ < 1 → Function.Bijective (id + T)`.
2. **Part 2 — Continuous Tangent Frame on Any Contractible Smooth `m`-Manifold**:
   - Uses `ContractibleSpace.hequiv_unit` to obtain a contraction homotopy `H : I × M → M`,
     constructs local cylinder trivializations of `H^* TM` on `I × U_p` via `lebesgue_number_lemma_of_metric`
     and uniform grid parallel transport, extracts a countable `SmoothPartitionOfUnity` over `ℕ`,
     and glues via Hatcher's clutching sequence (`stepMap`, `compMap`) to produce a global
     `ContinuousTangentFrame m M`.
3. **Part 3 — Smooth Approximation of a Continuous Tangent Frame**:
   - Approximates any `ContinuousTangentFrame m M` by locally constant chart frames weighted by a
     `SmoothPartitionOfUnity` so the error operator has norm `≤ 1/2 < 1`, yielding a genuine `C^∞`
     global tangent frame `SmoothTangentFrame m M` (`TM ≅ M × ℝ^m`).
4. **Part 4 — Product Frame on `CappedInterior U` & `SmoothStableFrame5D` on Any Regular Level Set**:
   - Pulls back `SmoothTangentFrame 4 P` to `SmoothTangentFrame 5 (CappedInterior U)` via `block41CLM`.
   - For ANY smooth 5-manifold `X` admitting `SmoothTangentFrame 5 X` and ANY smooth `g : X → ℝ` with
     regular value `c`, uses the frame-trivialized Riesz gradient of `g` as the global transverse 5th
     vector to construct `SmoothStableFrame5D {x : X // g x = c}`, proving:
     - `isSmoothStablyParallelizable4D_of_smoothTangentFrame5D_regularLevel`
     - `isSmoothStablyParallelizable4D_regularLevel_cappedInterior`
     - `isSmoothStablyParallelizable4D_regularLevel_cappedCylinder`
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Matrix Matrix.Norms.Operator

/-! ## Part 0 — Global Continuous and Smooth Tangent Frames on a Smooth `m`-Manifold -/

section TangentFrameDefs

/-- Global **continuous** tangent frame (`TM ≅ M × ℝ^m`) on a smooth `m`-manifold `M`. -/
structure ContinuousTangentFrame (m : ℕ)
    (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc m) M]
    [IsManifold (𝓘(ℝ, Euc m)) ∞ M] where
  frame : ∀ (e : OpenPartialHomeomorph M (Euc m)),
    e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M → M → (Euc m →L[ℝ] Euc m)
  continuousOn_frame : ∀ e he,
    ContinuousOn (frame e he) e.source
  bijective_frame : ∀ e he, ∀ x ∈ e.source, Function.Bijective (frame e he x)
  compat : ∀ e₁ he₁ e₂ he₂, ∀ x ∈ e₁.source ∩ e₂.source,
    (frame e₂ he₂ x).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) = frame e₁ he₁ x

/-- Global **`C^∞` smooth** tangent frame (`TM ≅ M × ℝ^m`) on a smooth `m`-manifold `M`. -/
structure SmoothTangentFrame (m : ℕ)
    (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc m) M]
    [IsManifold (𝓘(ℝ, Euc m)) ∞ M] where
  frame : ∀ (e : OpenPartialHomeomorph M (Euc m)),
    e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M → M → (Euc m →L[ℝ] Euc m)
  contDiffOn_frame : ∀ e he,
    ContDiffOn ℝ ∞ (fun y : Euc m => frame e he (e.symm y)) e.target
  bijective_frame : ∀ e he, ∀ x ∈ e.source, Function.Bijective (frame e he x)
  compat : ∀ e₁ he₁ e₂ he₂, ∀ x ∈ e₁.source ∩ e₂.source,
    (frame e₂ he₂ x).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) = frame e₁ he₁ x

end TangentFrameDefs

/-! ## Part 1 — Smooth CLM Inversion (`clmInv`), Chart Transitions, & Perturbation Invertibility -/

section LinearAndChartHelpers

/-- Continuous linear equivalence between `Euc m →L[ℝ] Euc m` and `Matrix (Fin m) (Fin m) ℝ`
in the standard basis `EuclideanSpace.basisFun (Fin m) ℝ`. -/
private def mlp_clmToMatrix (m : ℕ) :
    (Euc m →L[ℝ] Euc m) ≃L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  ({ toFun := fun L => LinearMap.toMatrix b b L.toLinearMap
     invFun := fun A => (Matrix.toLin b b A).toContinuousLinearMap
     map_add' := fun L₁ L₂ => by simp [map_add]
     map_smul' := fun c L => by simp [map_smul]
     left_inv := fun L => by
       apply ContinuousLinearMap.ext
       intro v
       change (Matrix.toLin b b (LinearMap.toMatrix b b L.toLinearMap)) v = L v
       rw [Matrix.toLin_toMatrix]
       rfl
     right_inv := fun A => by
       change LinearMap.toMatrix b b (Matrix.toLin b b A) = A
       exact LinearMap.toMatrix_toLin b b A } :
    (Euc m →L[ℝ] Euc m) ≃ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ).toContinuousLinearEquiv

private lemma mlp_clmToMatrix_id (m : ℕ) :
    mlp_clmToMatrix m (ContinuousLinearMap.id ℝ (Euc m)) = (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  change LinearMap.toMatrix b b (LinearMap.id : Euc m →ₗ[ℝ] Euc m) = 1
  exact LinearMap.toMatrix_id b

private lemma mlp_clmToMatrix_comp {m : ℕ} (L₂ L₁ : Euc m →L[ℝ] Euc m) :
    mlp_clmToMatrix m (L₂.comp L₁) = mlp_clmToMatrix m L₂ * mlp_clmToMatrix m L₁ := by
  change LinearMap.toMatrix _ _ (L₂.toLinearMap.comp L₁.toLinearMap) = _
  exact LinearMap.toMatrix_comp _ _ _ L₂.toLinearMap L₁.toLinearMap

private lemma mlp_det_clmToMatrix {m : ℕ} (L : Euc m →L[ℝ] Euc m) :
    (mlp_clmToMatrix m L).det = LinearMap.det L.toLinearMap :=
  LinearMap.det_toMatrix _ L.toLinearMap

private lemma mlp_det_ne_zero_of_bijective {m : ℕ} {L : Euc m →L[ℝ] Euc m}
    (hL : Function.Bijective L) :
    (mlp_clmToMatrix m L).det ≠ 0 := by
  rw [mlp_det_clmToMatrix]
  let eL : Euc m ≃ₗ[ℝ] Euc m := LinearEquiv.ofBijective L.toLinearMap hL
  intro h0
  have hcomp : eL.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by
    apply LinearMap.ext; intro v; exact eL.symm_apply_apply v
  have hdet := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_id, h0, mul_zero] at hdet
  exact zero_ne_one hdet

/-- Explicit smooth Cramer-rule inverse on `Euc m →L[ℝ] Euc m`. -/
private def mlp_clmInv {m : ℕ} (L : Euc m →L[ℝ] Euc m) : Euc m →L[ℝ] Euc m :=
  (mlp_clmToMatrix m).symm (((mlp_clmToMatrix m L).det)⁻¹ • Matrix.adjugate (mlp_clmToMatrix m L))

private lemma mlp_clmInv_comp_self {m : ℕ} {L : Euc m →L[ℝ] Euc m} (hL : Function.Bijective L) :
    (mlp_clmInv L).comp L = ContinuousLinearMap.id ℝ (Euc m) := by
  apply (mlp_clmToMatrix m).injective
  rw [mlp_clmToMatrix_comp, mlp_clmToMatrix_id]
  unfold mlp_clmInv
  rw [(mlp_clmToMatrix m).apply_symm_apply, Matrix.smul_mul, Matrix.adjugate_mul,
    smul_smul, inv_mul_cancel₀ (mlp_det_ne_zero_of_bijective hL), one_smul]

private lemma mlp_comp_clmInv_self {m : ℕ} {L : Euc m →L[ℝ] Euc m} (hL : Function.Bijective L) :
    L.comp (mlp_clmInv L) = ContinuousLinearMap.id ℝ (Euc m) := by
  apply (mlp_clmToMatrix m).injective
  rw [mlp_clmToMatrix_comp, mlp_clmToMatrix_id]
  unfold mlp_clmInv
  rw [(mlp_clmToMatrix m).apply_symm_apply, Matrix.mul_smul, Matrix.mul_adjugate,
    smul_smul, inv_mul_cancel₀ (mlp_det_ne_zero_of_bijective hL), one_smul]

private lemma mlp_clmInv_bijective {m : ℕ} {L : Euc m →L[ℝ] Euc m} (hL : Function.Bijective L) :
    Function.Bijective (mlp_clmInv L) := by
  refine ⟨fun a b hab => ?_, fun y => ⟨L y, ?_⟩⟩
  · have ha := DFunLike.congr_fun (mlp_comp_clmInv_self hL) a
    have hb := DFunLike.congr_fun (mlp_comp_clmInv_self hL) b
    simpa [hab] using ha.symm.trans (congrArg L hab |>.trans hb)
  · simpa using DFunLike.congr_fun (mlp_clmInv_comp_self hL) y

private lemma mlp_contDiffAt_clmInv {m : ℕ} {L : Euc m →L[ℝ] Euc m} (hL : Function.Bijective L) :
    ContDiffAt ℝ ∞ (mlp_clmInv (m := m)) L := by
  have hdet_cd : ContDiff ℝ ∞ (fun A : Euc m →L[ℝ] Euc m => (mlp_clmToMatrix m A).det) :=
    (contDiff_matrix_det m).comp (mlp_clmToMatrix m).contDiff
  have hadj_cd : ContDiff ℝ ∞ (fun A : Euc m →L[ℝ] Euc m => Matrix.adjugate (mlp_clmToMatrix m A)) :=
    (contDiff_matrix_adjugate m).comp (mlp_clmToMatrix m).contDiff
  have hinv_cd : ContDiffAt ℝ ∞ (fun A : Euc m →L[ℝ] Euc m => ((mlp_clmToMatrix m A).det)⁻¹) L :=
    hdet_cd.contDiffAt.inv (mlp_det_ne_zero_of_bijective hL)
  exact (mlp_clmToMatrix m).symm.contDiff.contDiffAt.comp L (hinv_cd.smul hadj_cd.contDiffAt)

private lemma mlp_continuousAt_clmInv {m : ℕ} {L : Euc m →L[ℝ] Euc m} (hL : Function.Bijective L) :
    ContinuousAt (mlp_clmInv (m := m)) L :=
  (mlp_contDiffAt_clmInv hL).continuousAt

/-- Elementary finite-dimensional invertibility of `id + T` whenever `‖T‖ < 1`. -/
private lemma mlp_bijective_id_add_of_norm_lt_one {m : ℕ} {T : Euc m →L[ℝ] Euc m} (hT : ‖T‖ < 1) :
    Function.Bijective (ContinuousLinearMap.id ℝ (Euc m) + T) := by
  have hinj : Function.Injective (ContinuousLinearMap.id ℝ (Euc m) + T).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hv_eq : v = -(T v) := eq_neg_of_add_eq_zero_left hv
    have hnorm : ‖v‖ ≤ ‖T‖ * ‖v‖ := by
      calc ‖v‖ = ‖-(T v)‖ := congrArg norm hv_eq
        _ = ‖T v‖ := norm_neg _
        _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
    nlinarith
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Smoothness of chart transition maps on the overlap of two maximal-atlas charts. -/
private lemma mlp_trans_contDiffOn {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M) :
    ContDiffOn ℝ ∞ (e₂ ∘ e₁.symm) (e₁.target ∩ e₁.symm ⁻¹' e₂.source) := by
  have hmd : ContMDiffOn (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ (e₂ ∘ e₁.symm)
      (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
    (contMDiffOn_of_mem_maximalAtlas he₂).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas he₁).mono Set.inter_subset_left)
      Set.inter_subset_right
  exact contMDiffOn_iff_contDiffOn.mp hmd

private lemma mlp_trans_contDiffAt {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    ContDiffAt ℝ ∞ (e₂ ∘ e₁.symm) (e₁ x) := by
  have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
    e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
  have hmem : e₁ x ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source :=
    ⟨e₁.map_source hx₁, by simpa [Set.mem_preimage, e₁.left_inv hx₁] using hx₂⟩
  exact (mlp_trans_contDiffOn he₁ he₂).contDiffAt (hopen.mem_nhds hmem)

private lemma mlp_trans_fderiv_self {m : ℕ} {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (Euc m)} {x : M} (hx : x ∈ e.source) :
    fderiv ℝ (e ∘ e.symm) (e x) = ContinuousLinearMap.id ℝ (Euc m) := by
  have hev : (e ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
    exact e.right_inv hz
  exact ((hasFDerivAt_id (e x)).congr_of_eventuallyEq hev).fderiv

private lemma mlp_trans_fderiv_comp {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {e₁ e₂ e₃ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₃ : e₃ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) (hx₃ : x ∈ e₃.source) :
    (fderiv ℝ (e₃ ∘ e₂.symm) (e₂ x)).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) =
      fderiv ℝ (e₃ ∘ e₁.symm) (e₁ x) := by
  have h23 := (mlp_trans_contDiffAt he₂ he₃ hx₂ hx₃).differentiableAt (by simp)
  have h12 := (mlp_trans_contDiffAt he₁ he₂ hx₁ hx₂).differentiableAt (by simp)
  have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
    e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
  have hmem : e₁ x ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source :=
    ⟨e₁.map_source hx₁, by simpa [Set.mem_preimage, e₁.left_inv hx₁] using hx₂⟩
  have hev : (e₃ ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)] (e₃ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm) := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    simp only [Function.comp_apply, e₂.left_inv hz.2]
  have h23' : HasFDerivAt (e₃ ∘ e₂.symm) (fderiv ℝ (e₃ ∘ e₂.symm) (e₂ x)) ((e₂ ∘ e₁.symm) (e₁ x)) := by
    simpa [Function.comp_apply, e₁.left_inv hx₁] using h23.hasFDerivAt
  exact (((h23'.comp (e₁ x) h12.hasFDerivAt).congr_of_eventuallyEq hev).fderiv).symm

private lemma mlp_trans_fderiv_bijective {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    Function.Bijective (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) := by
  have h1 := (mlp_trans_fderiv_comp he₁ he₂ he₁ hx₁ hx₂ hx₁).trans (mlp_trans_fderiv_self hx₁)
  have h2 := (mlp_trans_fderiv_comp he₂ he₁ he₂ hx₂ hx₁ hx₂).trans (mlp_trans_fderiv_self hx₂)
  refine ⟨fun a b hab => ?_, fun y => ⟨fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x) y, ?_⟩⟩
  · have ha := DFunLike.congr_fun h1 a
    have hb := DFunLike.congr_fun h1 b
    simpa using ha.symm.trans ((congrArg (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)) hab).trans hb)
  · simpa using DFunLike.congr_fun h2 y

private lemma mlp_trans_fderiv_continuousOn {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M) :
    ContinuousOn (fun x : M => fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) (e₁.source ∩ e₂.source) := by
  have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
    e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
  have hfd : ContinuousOn (fderiv ℝ (e₂ ∘ e₁.symm)) (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
    (((mlp_trans_contDiffOn he₁ he₂).fderiv_of_isOpen hopen (m := 0) (by simp))).continuousOn
  exact hfd.comp (e₁.continuousOn.mono Set.inter_subset_left) fun x hx =>
    ⟨e₁.map_source hx.1, by simpa [Set.mem_preimage, e₁.left_inv hx.1] using hx.2⟩

end LinearAndChartHelpers

/-! ## Part 2 — Global Continuous Tangent Frame on Any Contractible Smooth `m`-Manifold -/

section ContractibleContinuousFrame

variable {m : ℕ} {M : Type*} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]

/-- Local trivialization data of the pullback tangent bundle `H^* TM` over a cylinder `I × U`. -/
private structure LocalPullbackFrame (m : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    (H : C(unitInterval × M, M)) (U : Set M) where
  frame : ∀ (e : OpenPartialHomeomorph M (Euc m)),
    e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M → unitInterval × M → (Euc m →L[ℝ] Euc m)
  continuousOn_frame : ∀ e he,
    ContinuousOn (frame e he) {q : unitInterval × M | q.2 ∈ U ∧ H q ∈ e.source}
  bijective_frame : ∀ e he, ∀ q : unitInterval × M,
    q.2 ∈ U → H q ∈ e.source → Function.Bijective (frame e he q)
  compat : ∀ e₁ he₁ e₂ he₂, ∀ q : unitInterval × M,
    q.2 ∈ U → H q ∈ e₁.source → H q ∈ e₂.source →
    (frame e₂ he₂ q).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ (H q))) = frame e₁ he₁ q

/-- Grid point `k / N ∈ [0, 1]` for `0 < N` and `k ≤ N`. -/
private def mlp_gridPt (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) : unitInterval :=
  ⟨(k : ℝ) / (N : ℝ),
    div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N),
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hk)⟩

/-- Around every point `p : M`, there is an open neighborhood `U ∋ p` and a uniform grid
`0 < N` with charts `c : Fin N → OpenPartialHomeomorph M (Euc m)` covering each slab
`[k/N, (k+1)/N] × U` under `H`. -/
private lemma exists_local_slab_charts (H : C(unitInterval × M, M)) (p : M) :
    ∃ (U : Set M) (_hU : IsOpen U) (_hp : p ∈ U)
      (N : ℕ) (_hN : 0 < N)
      (c : Fin N → OpenPartialHomeomorph M (Euc m)),
      (∀ k, c k ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M) ∧
      ∀ (k : Fin N) (t : unitInterval) (x : M),
        (k.1 : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) →
        x ∈ U → H (t, x) ∈ (c k).source := by
  -- For each `t ∈ I`, pick open `A t ∋ t` and open `B t ∋ p` with `H (A t × B t) ⊆ (chartAt (H (t, p))).source`.
  have hrect : ∀ t : unitInterval,
      ∃ (A : Set unitInterval) (B : Set M),
        IsOpen A ∧ IsOpen B ∧ t ∈ A ∧ p ∈ B ∧
        ∀ q ∈ A ×ˢ B, H q ∈ (chartAt (Euc m) (H (t, p))).source := by
    intro t
    have hopen : IsOpen (H ⁻¹' (chartAt (Euc m) (H (t, p))).source) :=
      (chartAt (Euc m) (H (t, p))).open_source.preimage H.continuous
    have hmem : (t, p) ∈ H ⁻¹' (chartAt (Euc m) (H (t, p))).source :=
      mem_chart_source (Euc m) (H (t, p))
    obtain ⟨A, B, hA, hB, htA, hpB, hAB⟩ := isOpen_prod_iff.mp hopen t p hmem
    exact ⟨A, B, hA, hB, htA, hpB, fun q hq => hAB hq⟩
  choose A B hA_open hB_open htA hpB hAB using hrect
  have hcov : (Set.univ : Set unitInterval) ⊆ ⋃ t : unitInterval, A t :=
    fun t _ => mem_iUnion.mpr ⟨t, htA t⟩
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover A hA_open hcov
  let U : Set M := ⋂ t ∈ S, B t
  have hU_open : IsOpen U := isOpen_biInter_finset fun t _ => hB_open t
  have hp_U : p ∈ U := mem_iInter₂.mpr fun t _ => hpB t
  have hcovS : (Set.univ : Set unitInterval) ⊆ ⋃ t : S, A t.1 := by
    intro t _
    rcases mem_iUnion₂.mp (hScov (mem_univ t)) with ⟨s, hs, hts⟩
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hts⟩
  obtain ⟨δ, hδ_pos, hleb⟩ :=
    lebesgue_number_lemma_of_metric (isCompact_univ : IsCompact (Set.univ : Set unitInterval))
      (fun t : S => hA_open t.1) hcovS
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    have : (0 : ℝ) < 2 / δ := div_pos (by norm_num) hδ_pos
    linarith
  have hstep : (1 : ℝ) / (N : ℝ) < δ / 2 := by
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_div_iff₀ hN_real (by norm_num)]
    have h1 : 2 < δ * (N : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp hN_gt
      linarith
    linarith
  have hchoose : ∀ k : Fin N,
      ∃ s : S, Metric.ball (mlp_gridPt N hN_pos k.1 k.2.le) δ ⊆ A s.1 :=
    fun k => hleb (mlp_gridPt N hN_pos k.1 k.2.le) (mem_univ _)
  choose s_of hs_ball using hchoose
  refine ⟨U, hU_open, hp_U, N, hN_pos, fun k => chartAt (Euc m) (H ((s_of k).1, p)),
    fun k => IsManifold.chart_mem_maximalAtlas _, fun k t x hlo hhi hxU => ?_⟩
  have hdist : dist t (mlp_gridPt N hN_pos k.1 k.2.le) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(t : ℝ) - (k.1 : ℝ) / (N : ℝ)| < δ
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    have hdiff : ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) - (k.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      push_cast; ring
    linarith
  have ht_in : t ∈ A (s_of k).1 := hs_ball k hdist
  have hx_in : x ∈ B (s_of k).1 := mem_iInter₂.mp hxU (s_of k).1 (s_of k).2
  exact hAB (s_of k).1 (t, x) ⟨ht_in, hx_in⟩

set_option maxHeartbeats 1000000 in
/-- Construct a `LocalPullbackFrame m H U` from uniform slab charts on `I × U`. -/
private lemma exists_localPullbackFrame (H : C(unitInterval × M, M)) (p : M) :
    ∃ (U : Set M), IsOpen U ∧ p ∈ U ∧ Nonempty (LocalPullbackFrame m H U) := by
  obtain ⟨U, hU_open, hp_U, N, hN_pos, c, hc_atlas, hc_cov⟩ := exists_local_slab_charts (m := m) H p
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  -- Glue matrices `G k x` inductively across the grid seams `k / N`.
  let G : ℕ → M → (Euc m →L[ℝ] Euc m) := Nat.rec
    (fun _ => ContinuousLinearMap.id ℝ (Euc m))
    (fun k prev x =>
      if hk : k + 1 < N then
        (prev x).comp
          (fderiv ℝ (c ⟨k, by omega⟩ ∘ (c ⟨k + 1, hk⟩).symm)
            (c ⟨k + 1, hk⟩ (H (mlp_gridPt N hN_pos (k + 1) hk.le, x))))
      else prev x)
  have hG_cont : ∀ k, k < N → ContinuousOn (G k) U := by
    intro k
    induction k with
    | zero =>
      intro _
      exact continuousOn_const
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hH_cont : Continuous (fun x : M => H (mlp_gridPt N hN_pos (k + 1) hk.le, x)) :=
        H.continuous.comp (continuous_const.prodMk continuous_id)
      have hsrc : ∀ x ∈ U, H (mlp_gridPt N hN_pos (k + 1) hk.le, x) ∈
          (c ⟨k + 1, hk⟩).source ∩ (c ⟨k, by omega⟩).source := fun x hx => by
        refine ⟨hc_cov ⟨k + 1, hk⟩ (mlp_gridPt N hN_pos (k + 1) hk.le) x le_rfl ?_ hx,
          hc_cov ⟨k, by omega⟩ (mlp_gridPt N hN_pos (k + 1) hk.le) x ?_ le_rfl hx⟩
        · change ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) / (N : ℝ)
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hN_real.le
        · change (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hN_real.le
      have hfd_cont : ContinuousOn (fun x : M =>
          fderiv ℝ (c ⟨k, by omega⟩ ∘ (c ⟨k + 1, hk⟩).symm)
            (c ⟨k + 1, hk⟩ (H (mlp_gridPt N hN_pos (k + 1) hk.le, x)))) U :=
        (mlp_trans_fderiv_continuousOn (hc_atlas ⟨k + 1, hk⟩) (hc_atlas ⟨k, by omega⟩)).comp
          hH_cont.continuousOn hsrc
      have hcomp_cont : ContinuousOn (fun x : M =>
          (G k x).comp (fderiv ℝ (c ⟨k, by omega⟩ ∘ (c ⟨k + 1, hk⟩).symm)
            (c ⟨k + 1, hk⟩ (H (mlp_gridPt N hN_pos (k + 1) hk.le, x))))) U :=
        ((ContinuousLinearMap.compL ℝ (Euc m) (Euc m) (Euc m)).isBoundedBilinearMap.continuous).comp_continuousOn
          (ih'.prodMk hfd_cont)
      exact hcomp_cont.congr fun x _ => by simp [G, hk]
  have hG_bij : ∀ k (hk : k < N) (x : M), x ∈ U → Function.Bijective (G k x) := by
    intro k
    induction k with
    | zero =>
      intro _ _ _
      exact Function.bijective_id
    | succ k ih =>
      intro hk x hx
      have ih' := ih (by omega) x hx
      have hsrc1 : H (mlp_gridPt N hN_pos (k + 1) hk.le, x) ∈ (c ⟨k + 1, hk⟩).source :=
        hc_cov ⟨k + 1, hk⟩ (mlp_gridPt N hN_pos (k + 1) hk.le) x le_rfl
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hN_real.le) hx
      have hsrc0 : H (mlp_gridPt N hN_pos (k + 1) hk.le, x) ∈ (c ⟨k, by omega⟩).source :=
        hc_cov ⟨k, by omega⟩ (mlp_gridPt N hN_pos (k + 1) hk.le) x
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hN_real.le) le_rfl hx
      have hfb := mlp_trans_fderiv_bijective (hc_atlas ⟨k + 1, hk⟩) (hc_atlas ⟨k, by omega⟩) hsrc1 hsrc0
      have hEq : G (k + 1) x = (G k x).comp (fderiv ℝ (c ⟨k, by omega⟩ ∘ (c ⟨k + 1, hk⟩).symm)
          (c ⟨k + 1, hk⟩ (H (mlp_gridPt N hN_pos (k + 1) hk.le, x)))) := by
        simp [G, hk]
      rw [hEq]
      exact ih'.comp hfb
  -- Define the slab index `idx t := min (N - 1) ⌊t * N⌋₊ : Fin N`.
  let idx : unitInterval → Fin N := fun t =>
    ⟨min (N - 1) ⌊(t : ℝ) * (N : ℝ)⌋₊, by omega⟩
  let frameFn : ∀ (e : OpenPartialHomeomorph M (Euc m)),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M → unitInterval × M → (Euc m →L[ℝ] Euc m) :=
    fun e _ q =>
      (G (idx q.1).1 q.2).comp (fderiv ℝ (c (idx q.1) ∘ e.symm) (e (H q)))
  -- Key seam lemma: on the entire closed slab `[k/N, (k+1)/N] × U`, `frameFn` agrees with the `k`-th chart formula!
  have hframe_slab : ∀ (k : Fin N) (e : OpenPartialHomeomorph M (Euc m))
      (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M) (q : unitInterval × M),
      (k.1 : ℝ) / (N : ℝ) ≤ (q.1 : ℝ) → (q.1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) →
      q.2 ∈ U → H q ∈ e.source →
      frameFn e he q = (G k.1 q.2).comp (fderiv ℝ (c k ∘ e.symm) (e (H q))) := by
    intro k e he q hlo hhi hqU hqe
    rcases lt_or_eq_of_le hhi with hlt | heq
    · have hfl : ⌊(q.1 : ℝ) * (N : ℝ)⌋₊ = k.1 := by
        rw [Nat.floor_eq_iff (mul_nonneg q.1.2.1 hN_real.le)]
        constructor
        · exact (div_le_iff₀ hN_real).mp hlo
        · exact (lt_div_iff₀ hN_real).mp (by simpa [Nat.cast_add, Nat.cast_one] using hlt)
      have hidx : idx q.1 = k := Fin.ext (by simp [idx, hfl]; omega)
      simp [frameFn, hidx]
    · by_cases hlast : k.1 + 1 = N
      · have hq1 : (q.1 : ℝ) * (N : ℝ) = (N : ℝ) := by
          rw [heq, hlast, div_mul_cancel₀ _ hN_real.ne']
        have hfl : ⌊(q.1 : ℝ) * (N : ℝ)⌋₊ = N := by
          rw [hq1]; exact Nat.floor_natCast N
        have hidx : idx q.1 = k := Fin.ext (by simp [idx, hfl]; omega)
        simp [frameFn, hidx]
      · have hk1 : k.1 + 1 < N := by omega
        have hqval : (q.1 : ℝ) * (N : ℝ) = ((k.1 + 1 : ℕ) : ℝ) := by
          rw [heq, div_mul_cancel₀ _ hN_real.ne']
        have hfl : ⌊(q.1 : ℝ) * (N : ℝ)⌋₊ = k.1 + 1 := by
          rw [hqval]; exact Nat.floor_natCast (k.1 + 1)
        have hidx : idx q.1 = ⟨k.1 + 1, hk1⟩ := Fin.ext (by simp [idx, hfl]; omega)
        have hq_pt : q.1 = mlp_gridPt N hN_pos (k.1 + 1) hk1.le := Subtype.ext heq
        have hsrc1 : H q ∈ (c ⟨k.1 + 1, hk1⟩).source := by
          rw [show q = (q.1, q.2) from rfl, hq_pt]
          exact hc_cov ⟨k.1 + 1, hk1⟩ (mlp_gridPt N hN_pos (k.1 + 1) hk1.le) q.2 le_rfl
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hN_real.le) hqU
        have hsrc0 : H q ∈ (c k).source := hc_cov k q.1 q.2 hlo hhi hqU
        have hG_step : G (k.1 + 1) q.2 = (G k.1 q.2).comp
            (fderiv ℝ (c k ∘ (c ⟨k.1 + 1, hk1⟩).symm) (c ⟨k.1 + 1, hk1⟩ (H q))) := by
          change (if hk : k.1 + 1 < N then
              (G k.1 q.2).comp (fderiv ℝ (c ⟨k.1, by omega⟩ ∘ (c ⟨k.1 + 1, hk⟩).symm)
                (c ⟨k.1 + 1, hk⟩ (H (mlp_gridPt N hN_pos (k.1 + 1) hk.le, q.2))))
            else G k.1 q.2) = _
          rw [dite_eq_left hk1, ← hq_pt]
        have hch := mlp_trans_fderiv_comp he (hc_atlas ⟨k.1 + 1, hk1⟩) (hc_atlas k) hqe hsrc1 hsrc0
        dsimp only [frameFn]
        rw [hidx, hG_step, ContinuousLinearMap.comp_assoc, hch]
  -- Every `t ∈ unitInterval` lies in some slab `[k/N, (k+1)/N]`.
  have hmem_slab : ∀ t : unitInterval, ∃ k : Fin N,
      (k.1 : ℝ) / (N : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) := fun t => by
    refine ⟨idx t, ?_, ?_⟩
    · by_cases hlt : ⌊(t : ℝ) * (N : ℝ)⌋₊ < N
      · have hmin : (idx t).1 = ⌊(t : ℝ) * (N : ℝ)⌋₊ := by simp [idx]; omega
        rw [hmin, div_le_iff₀ hN_real]
        exact Nat.floor_le (mul_nonneg t.2.1 hN_real.le)
      · have hmin : (idx t).1 = N - 1 := by simp [idx]; omega
        rw [hmin, div_le_iff₀ hN_real]
        have hge : (N : ℝ) ≤ (t : ℝ) * (N : ℝ) := by
          have h1 : N ≤ ⌊(t : ℝ) * (N : ℝ)⌋₊ := not_lt.mp hlt
          exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (mul_nonneg t.2.1 hN_real.le))
        have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
        linarith
    · by_cases hlt : ⌊(t : ℝ) * (N : ℝ)⌋₊ < N
      · have hmin : (idx t).1 = ⌊(t : ℝ) * (N : ℝ)⌋₊ := by simp [idx]; omega
        rw [hmin, le_div_iff₀ hN_real, Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one ((t : ℝ) * (N : ℝ))).le
      · have hmin : (idx t).1 = N - 1 := by simp [idx]; omega
        rw [hmin, show (N - 1 + 1 : ℕ) = N by omega, div_self hN_real.ne']
        exact t.2.2
  refine ⟨U, hU_open, hp_U, ⟨{
    frame := frameFn
    continuousOn_frame := fun e he => by
      let Dom : Set (unitInterval × M) := {q | q.2 ∈ U ∧ H q ∈ e.source}
      let S : Fin N → Set (unitInterval × M) := fun k =>
        {q : unitInterval × M | (k.1 : ℝ) / (N : ℝ) ≤ (q.1 : ℝ) ∧
          (q.1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)}
      have hS_closed : ∀ k : Fin N, IsClosed (S k) := fun k =>
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
          (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
      have hS_cont : ∀ k : Fin N, ContinuousOn (frameFn e he) (Dom ∩ S k) := fun k => by
        have hG_c : ContinuousOn (fun q : unitInterval × M => G k.1 q.2) (Dom ∩ S k) :=
          (hG_cont k.1 k.2).comp continuous_snd.continuousOn fun q hq => hq.1.1
        have hfd_c : ContinuousOn (fun q : unitInterval × M =>
            fderiv ℝ (c k ∘ e.symm) (e (H q))) (Dom ∩ S k) :=
          (mlp_trans_fderiv_continuousOn he (hc_atlas k)).comp H.continuous.continuousOn
            fun q hq => ⟨hq.1.2, hc_cov k q.1 q.2 hq.2.1 hq.2.2 hq.1.1⟩
        have hprod_c : ContinuousOn (fun q : unitInterval × M =>
            (G k.1 q.2).comp (fderiv ℝ (c k ∘ e.symm) (e (H q)))) (Dom ∩ S k) :=
          ((ContinuousLinearMap.compL ℝ (Euc m) (Euc m) (Euc m)).isBoundedBilinearMap.continuous).comp_continuousOn
            (hG_c.prodMk hfd_c)
        exact hprod_c.congr fun q hq => hframe_slab k e he q hq.2.1 hq.2.2 hq.1.1 hq.1.2
      -- The finite closed-slab cover in the subtype Dom gives continuity.
      let T : Fin N → Set Dom := fun k => Subtype.val ⁻¹' S k
      have hT_closed : ∀ k, IsClosed (T k) := fun k =>
        (hS_closed k).preimage continuous_subtype_val
      have hT_cont : ∀ k, ContinuousOn (fun q : Dom => frameFn e he q.1) (T k) := fun k =>
        (hS_cont k).comp continuous_subtype_val.continuousOn (fun q hq => ⟨q.2, hq⟩)
      have hT_cov : ⋃ k, T k = univ := by
        ext q
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨k, hk1, hk2⟩ := hmem_slab q.1.1
        exact ⟨k, hk1, hk2⟩
      exact continuousOn_iff_continuous_restrict.mpr
        ((locallyFinite_of_finite T).continuous hT_cov hT_closed hT_cont)
    bijective_frame := fun e he q hqU hqe => by
      rcases hmem_slab q.1 with ⟨k, hk1, hk2⟩
      rw [hframe_slab k e he q hk1 hk2 hqU hqe]
      exact (hG_bij k.1 k.2 q.2 hqU).comp
        (mlp_trans_fderiv_bijective he (hc_atlas k) hqe (hc_cov k q.1 q.2 hk1 hk2 hqU))
    compat := fun e₁ he₁ e₂ he₂ q hqU hqe₁ hqe₂ => by
      rcases hmem_slab q.1 with ⟨k, hk1, hk2⟩
      rw [hframe_slab k e₁ he₁ q hk1 hk2 hqU hqe₁, hframe_slab k e₂ he₂ q hk1 hk2 hqU hqe₂,
        ContinuousLinearMap.comp_assoc,
        mlp_trans_fderiv_comp he₁ he₂ (hc_atlas k) hqe₁ hqe₂ (hc_cov k q.1 q.2 hk1 hk2 hqU)] }⟩⟩

set_option maxHeartbeats 2000000 in
/-- **Unconditional Continuous Tangent Frame on Any Contractible Smooth `m`-Manifold**:
Via Hatcher's clutching construction with a countable `SmoothPartitionOfUnity` over `ℕ`. -/
theorem exists_continuousTangentFrame_of_contractible [ContractibleSpace M] :
    Nonempty (ContinuousTangentFrame m M) := by
  classical
  -- Step 1: Extract a basepoint `x₀ : M` and contraction homotopy `H : I × M → M` with `H(0,x)=x`, `H(1,x)=x₀`.
  obtain ⟨heq⟩ := ContractibleSpace.hequiv_unit M
  let x₀ : M := heq.invFun PUnit.unit
  let H_raw : ContinuousMap.Homotopy (heq.invFun.comp heq.toFun) (ContinuousMap.id M) :=
    heq.left_inv.some
  let H_hom : ContinuousMap.Homotopy (ContinuousMap.id M) (heq.invFun.comp heq.toFun) := H_raw.symm
  let H : C(unitInterval × M, M) := H_hom.toContinuousMap
  have hH0 : ∀ x : M, H (0, x) = x := fun x => H_hom.apply_zero x
  have hH1 : ∀ x : M, H (1, x) = x₀ := fun x =>
    (H_hom.apply_one x).trans (congrArg heq.invFun (Subsingleton.elim (heq.toFun x) PUnit.unit))
  -- Step 2: Cover `M` by open sets `U_p` with `LocalPullbackFrame m H U_p`, refine to a countable cover over `ℕ`.
  choose U_of hU_open hp_U hFrame_of using fun p : M => exists_localPullbackFrame (m := m) H p
  obtain ⟨s, hs_cnt, hs_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U_of hU_open
  have hs_univ : (⋃ p ∈ s, U_of p) = Set.univ := by
    rw [hs_cov]
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨x, hp_U x⟩
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : x₀ ∈ (Set.univ : Set M) := mem_univ x₀
    rw [← hs_univ, hemp] at this
    simp at this
  obtain ⟨p_seq, hp_range⟩ := hs_cnt.exists_eq_range hs_ne
  let V : ℕ → Set M := fun n => U_of (p_seq n)
  have hV_open : ∀ n, IsOpen (V n) := fun n => hU_open (p_seq n)
  have hV_cov : (Set.univ : Set M) ⊆ ⋃ n : ℕ, V n := by
    intro x _
    have hx : x ∈ ⋃ p ∈ s, U_of p := by rw [hs_univ]; exact mem_univ x
    rcases mem_iUnion₂.mp hx with ⟨p, hps, hxp⟩
    rw [hp_range] at hps
    rcases hps with ⟨n, rfl⟩
    exact mem_iUnion.mpr ⟨n, hxp⟩
  let Φ : ∀ n : ℕ, LocalPullbackFrame m H (V n) := fun n => (hFrame_of (p_seq n)).some
  -- Step 3: Obtain a countable smooth partition of unity `ρ` over `ℕ` subordinate to `V`.
  obtain ⟨ρ, hρ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Euc m)) (M := M) isClosed_univ V hV_open hV_cov
  have hρ_tsupp_lf : LocallyFinite (fun n : ℕ => tsupport (ρ n)) := ρ.locallyFinite.closure
  -- Partial sums `ψ n x = ∑_{k < n} ρ k x ∈ [0, 1]`.
  have hsum_le_one : ∀ (n : ℕ) (x : M), ∑ k ∈ Finset.range n, ρ k x ≤ 1 := fun n x => by
    have hfin : (Function.support fun k : ℕ => ρ k x).Finite := by
      have hlf := ρ.locallyFinite x
      rcases hlf with ⟨W, hW, hWfin⟩
      refine hWfin.subset fun k hk => ?_
      exact ⟨x, hk, mem_of_mem_nhds hW⟩
    let T := Finset.range n ∪ hfin.toFinset
    have hsupp : (Function.support fun k : ℕ => ρ k x) ⊆ T := by
      intro k hk
      exact Finset.mem_union_right _ (hfin.mem_toFinset.mpr hk)
    rw [← ρ.sum_eq_one (mem_univ x), finsum_eq_sum_of_support_subset _ hsupp]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun k _ _ => ρ.nonneg k x)
  let ψ : ℕ → M → unitInterval := fun n x =>
    ⟨∑ k ∈ Finset.range n, ρ k x,
      Finset.sum_nonneg fun k _ => ρ.nonneg k x,
      hsum_le_one n x⟩
  have hψ_cont : ∀ n : ℕ, Continuous (ψ n) := fun n =>
    Continuous.subtype_mk (continuous_finsetSum _ fun k _ => (ρ k).2.continuous) _
  have hψ_zero : ∀ x : M, ψ 0 x = 0 := fun x => Subtype.ext (by simp [ψ])
  have hψ_eq_of_notMem : ∀ (n : ℕ) (x : M), x ∉ tsupport (ρ n) → ψ (n + 1) x = ψ n x := fun n x hx => by
    apply Subtype.ext
    change ∑ k ∈ Finset.range (n + 1), ρ k x = ∑ k ∈ Finset.range n, ρ k x
    rw [Finset.sum_range_succ, image_eq_zero_of_notMem_tsupport hx, add_zero]
  -- Local stabilization of `ρ` and `ψ` on a neighborhood of every point `x : M`.
  have hstab_nhds : ∀ x : M, ∃ (W : Set M) (N : ℕ),
      IsOpen W ∧ x ∈ W ∧ (∀ y ∈ W, ∀ n ≥ N, y ∉ tsupport (ρ n)) ∧
      (∀ y ∈ W, ∀ n ≥ N, ψ n y = 1) := by
    intro x
    obtain ⟨W₀, hW₀_nhds, hW₀_fin⟩ := hρ_tsupp_lf x
    obtain ⟨W, hW_sub, hW_open, hxW⟩ := _root_.mem_nhds_iff.mp hW₀_nhds
    let S : Finset ℕ := hW₀_fin.toFinset
    let N : ℕ := S.sup id + 1
    refine ⟨W, N, hW_open, hxW, ?_, ?_⟩
    · intro y hyW n hn hy_ts
      have hn_mem : n ∈ S := hW₀_fin.mem_toFinset.mpr ⟨y, hy_ts, hW_sub hyW⟩
      have hle : n ≤ S.sup id := Finset.le_sup (f := id) hn_mem
      omega
    · intro y hyW n hn
      apply Subtype.ext
      change ∑ k ∈ Finset.range n, ρ k y = 1
      have hsupp : (Function.support fun k : ℕ => ρ k y) ⊆ Finset.range n := by
        intro k hk
        simp only [Finset.mem_coe, Finset.mem_range]
        by_contra hge
        have hkn : n ≤ k := not_lt.mp hge
        have hk_ts : y ∈ tsupport (ρ k) := subset_tsupport _ hk
        have hkn_mem : k ∈ S := hW₀_fin.mem_toFinset.mpr ⟨y, hk_ts, hW_sub hyW⟩
        have hle : k ≤ S.sup id := Finset.le_sup (f := id) hkn_mem
        omega
      rw [← finsum_eq_sum_of_support_subset _ hsupp]
      exact ρ.sum_eq_one (mem_univ y)
  -- Step 4: One-step clutching map `stepMap n e₁ e₂ x`.
  let stepMap : ℕ →
      ∀ (e₁ : OpenPartialHomeomorph M (Euc m)), e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M →
      ∀ (e₂ : OpenPartialHomeomorph M (Euc m)), e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M →
      M → (Euc m →L[ℝ] Euc m) :=
    fun n e₁ he₁ e₂ he₂ x =>
      if x ∈ V n then
        (mlp_clmInv ((Φ n).frame e₂ he₂ (ψ (n + 1) x, x))).comp ((Φ n).frame e₁ he₁ (ψ n x, x))
      else
        fderiv ℝ (e₂ ∘ e₁.symm) (e₁ (H (ψ n x, x)))
  have hstep_notMem : ∀ n e₁ he₁ e₂ he₂ x,
      x ∉ tsupport (ρ n) →
      H (ψ n x, x) ∈ e₁.source → H (ψ n x, x) ∈ e₂.source →
      stepMap n e₁ he₁ e₂ he₂ x = fderiv ℝ (e₂ ∘ e₁.symm) (e₁ (H (ψ n x, x))) := by
    intro n e₁ he₁ e₂ he₂ x hnot h1 h2
    dsimp only [stepMap]
    split_ifs with hxV
    · rw [hψ_eq_of_notMem n x hnot]
      have hcomp := (Φ n).compat e₁ he₁ e₂ he₂ (ψ n x, x) hxV h1 h2
      rw [← hcomp, ← ContinuousLinearMap.comp_assoc,
        mlp_clmInv_comp_self ((Φ n).bijective_frame e₂ he₂ (ψ n x, x) hxV h2),
        ContinuousLinearMap.id_comp]
    · rfl
  have hstep_eq_id : ∀ n e he x,
      x ∉ tsupport (ρ n) → H (ψ n x, x) ∈ e.source →
      stepMap n e he e he x = ContinuousLinearMap.id ℝ (Euc m) := fun n e he x hnot h1 => by
    rw [hstep_notMem n e he e he x hnot h1 h1, mlp_trans_fderiv_self h1]
  have hstep_bij : ∀ n e₁ he₁ e₂ he₂ x,
      H (ψ n x, x) ∈ e₁.source → H (ψ (n + 1) x, x) ∈ e₂.source →
      Function.Bijective (stepMap n e₁ he₁ e₂ he₂ x) := by
    intro n e₁ he₁ e₂ he₂ x h1 h2
    dsimp only [stepMap]
    split_ifs with hxV
    · exact (mlp_clmInv_bijective ((Φ n).bijective_frame e₂ he₂ (ψ (n + 1) x, x) hxV h2)).comp
        ((Φ n).bijective_frame e₁ he₁ (ψ n x, x) hxV h1)
    · have hnot : x ∉ tsupport (ρ n) := fun hts => hxV (hρ_sub n hts)
      rw [hψ_eq_of_notMem n x hnot] at h2
      exact mlp_trans_fderiv_bijective he₁ he₂ h1 h2
  have hstep_compat_right : ∀ n e₁ he₁ e₁' he₁' e₂ he₂ x,
      H (ψ n x, x) ∈ e₁.source → H (ψ n x, x) ∈ e₁'.source → H (ψ (n + 1) x, x) ∈ e₂.source →
      (stepMap n e₁' he₁' e₂ he₂ x).comp (fderiv ℝ (e₁' ∘ e₁.symm) (e₁ (H (ψ n x, x)))) =
        stepMap n e₁ he₁ e₂ he₂ x := by
    intro n e₁ he₁ e₁' he₁' e₂ he₂ x h1 h1' h2
    dsimp only [stepMap]
    split_ifs with hxV
    · rw [ContinuousLinearMap.comp_assoc, (Φ n).compat e₁ he₁ e₁' he₁' (ψ n x, x) hxV h1 h1']
    · have hnot : x ∉ tsupport (ρ n) := fun hts => hxV (hρ_sub n hts)
      rw [hψ_eq_of_notMem n x hnot] at h2
      exact mlp_trans_fderiv_comp he₁ he₁' he₂ h1 h1' h2
  have hstep_compat_left : ∀ n (e₁ : OpenPartialHomeomorph M (Euc m))
      (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
      (e₂ : OpenPartialHomeomorph M (Euc m)) (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
      (e₂' : OpenPartialHomeomorph M (Euc m)) (he₂' : e₂' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M) x,
      H (ψ n x, x) ∈ e₁.source → H (ψ (n + 1) x, x) ∈ e₂.source → H (ψ (n + 1) x, x) ∈ e₂'.source →
      (fderiv ℝ (e₂' ∘ e₂.symm) (e₂ (H (ψ (n + 1) x, x)))).comp (stepMap n e₁ he₁ e₂ he₂ x) =
        stepMap n e₁ he₁ e₂' he₂' x := by
    intro n e₁ he₁ e₂ he₂ e₂' he₂' x h1 h2 h2'
    dsimp only [stepMap]
    split_ifs with hxV
    · have hbij2' := (Φ n).bijective_frame e₂' he₂' (ψ (n + 1) x, x) hxV h2'
      have hcompat := (Φ n).compat e₂ he₂ e₂' he₂' (ψ (n + 1) x, x) hxV h2 h2'
      have hinv_eq : (fderiv ℝ (e₂' ∘ e₂.symm) (e₂ (H (ψ (n + 1) x, x)))).comp
          (mlp_clmInv ((Φ n).frame e₂ he₂ (ψ (n + 1) x, x))) =
          mlp_clmInv ((Φ n).frame e₂' he₂' (ψ (n + 1) x, x)) := by
        calc (fderiv ℝ (e₂' ∘ e₂.symm) (e₂ (H (ψ (n + 1) x, x)))).comp
              (mlp_clmInv ((Φ n).frame e₂ he₂ (ψ (n + 1) x, x)))
            = (mlp_clmInv ((Φ n).frame e₂' he₂' (ψ (n + 1) x, x))).comp
                (((Φ n).frame e₂' he₂' (ψ (n + 1) x, x)).comp
                  ((fderiv ℝ (e₂' ∘ e₂.symm) (e₂ (H (ψ (n + 1) x, x)))).comp
                    (mlp_clmInv ((Φ n).frame e₂ he₂ (ψ (n + 1) x, x))))) := by
              rw [← ContinuousLinearMap.comp_assoc, mlp_clmInv_comp_self hbij2',
                ContinuousLinearMap.id_comp]
          _ = (mlp_clmInv ((Φ n).frame e₂' he₂' (ψ (n + 1) x, x))).comp
                ((((Φ n).frame e₂' he₂' (ψ (n + 1) x, x)).comp
                  (fderiv ℝ (e₂' ∘ e₂.symm) (e₂ (H (ψ (n + 1) x, x))))).comp
                  (mlp_clmInv ((Φ n).frame e₂ he₂ (ψ (n + 1) x, x)))) := by
              rw [ContinuousLinearMap.comp_assoc]
          _ = mlp_clmInv ((Φ n).frame e₂' he₂' (ψ (n + 1) x, x)) := by
              rw [hcompat, mlp_comp_clmInv_self ((Φ n).bijective_frame e₂ he₂ (ψ (n + 1) x, x) hxV h2),
                ContinuousLinearMap.comp_id]
      rw [← ContinuousLinearMap.comp_assoc, hinv_eq]
    · have hnot : x ∉ tsupport (ρ n) := fun hts => hxV (hρ_sub n hts)
      rw [hψ_eq_of_notMem n x hnot] at h2 h2' ⊢
      exact mlp_trans_fderiv_comp he₁ he₂ he₂' h1 h2 h2'
  have hstep_cont : ∀ n e₁ he₁ e₂ he₂,
      ContinuousOn (stepMap n e₁ he₁ e₂ he₂)
        {x : M | H (ψ n x, x) ∈ e₁.source ∧ H (ψ (n + 1) x, x) ∈ e₂.source} := by
    intro n e₁ he₁ e₂ he₂
    let D : Set M := {x | H (ψ n x, x) ∈ e₁.source ∧ H (ψ (n + 1) x, x) ∈ e₂.source}
    have hD_open : IsOpen D :=
      (e₁.open_source.preimage (H.continuous.comp ((hψ_cont n).prodMk continuous_id))).inter
        (e₂.open_source.preimage (H.continuous.comp ((hψ_cont (n + 1)).prodMk continuous_id)))
    intro x hx
    by_cases hxV : x ∈ V n
    · have hopen : IsOpen (D ∩ V n) := hD_open.inter (hV_open n)
      have hc1 : ContinuousOn (fun y : M => (Φ n).frame e₁ he₁ (ψ n y, y)) (D ∩ V n) :=
        ((Φ n).continuousOn_frame e₁ he₁).comp ((hψ_cont n).prodMk continuous_id).continuousOn
          fun y hy => ⟨hy.2, hy.1.1⟩
      have hc2_raw : ContinuousOn (fun y : M => (Φ n).frame e₂ he₂ (ψ (n + 1) y, y)) (D ∩ V n) :=
        ((Φ n).continuousOn_frame e₂ he₂).comp ((hψ_cont (n + 1)).prodMk continuous_id).continuousOn
          fun y hy => ⟨hy.2, hy.1.2⟩
      have hc2 : ContinuousOn (fun y : M => mlp_clmInv ((Φ n).frame e₂ he₂ (ψ (n + 1) y, y))) (D ∩ V n) :=
        fun y hy => ContinuousAt.comp_continuousWithinAt
          (f := fun y : M => (Φ n).frame e₂ he₂ (ψ (n + 1) y, y))
          (g := mlp_clmInv (m := m))
          (mlp_continuousAt_clmInv ((Φ n).bijective_frame e₂ he₂ (ψ (n + 1) y, y) hy.2 hy.1.2))
          (hc2_raw y hy)
      have hprod : ContinuousOn (fun y : M =>
          (mlp_clmInv ((Φ n).frame e₂ he₂ (ψ (n + 1) y, y))).comp ((Φ n).frame e₁ he₁ (ψ n y, y))) (D ∩ V n) :=
        ((ContinuousLinearMap.compL ℝ (Euc m) (Euc m) (Euc m)).isBoundedBilinearMap.continuous).comp_continuousOn
          (hc2.prodMk hc1)
      have hcongr : ContinuousOn (stepMap n e₁ he₁ e₂ he₂) (D ∩ V n) :=
        hprod.congr fun y hy => by simp [stepMap, hy.2]
      exact (hcongr.continuousAt (hopen.mem_nhds ⟨hx, hxV⟩)).continuousWithinAt
    · have hx_not : x ∉ tsupport (ρ n) := fun hts => hxV (hρ_sub n hts)
      have hopen : IsOpen (D ∩ (tsupport (ρ n))ᶜ) := hD_open.inter (isClosed_tsupport _).isOpen_compl
      have hfd : ContinuousOn (fun y : M => fderiv ℝ (e₂ ∘ e₁.symm) (e₁ (H (ψ n y, y))))
          (D ∩ (tsupport (ρ n))ᶜ) :=
        (mlp_trans_fderiv_continuousOn he₁ he₂).comp
          (H.continuous.comp ((hψ_cont n).prodMk continuous_id)).continuousOn fun y hy => by
            refine ⟨hy.1.1, ?_⟩
            have h2 := hy.1.2
            rwa [hψ_eq_of_notMem n y hy.2] at h2
      have hcongr : ContinuousOn (stepMap n e₁ he₁ e₂ he₂) (D ∩ (tsupport (ρ n))ᶜ) :=
        hfd.congr fun y hy => by
          have h2 := hy.1.2
          rw [hψ_eq_of_notMem n y hy.2] at h2
          exact hstep_notMem n e₁ he₁ e₂ he₂ y hy.2 hy.1.1 h2
      exact (hcongr.continuousAt (hopen.mem_nhds ⟨hx, hx_not⟩)).continuousWithinAt
  -- Step 5: Finite clutching composition `compMap N e_end e_start x` from `t = 0` to `t = ψ N x`.
  let compMap : ℕ →
      ∀ (e_end : OpenPartialHomeomorph M (Euc m)), e_end ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M →
      ∀ (e_start : OpenPartialHomeomorph M (Euc m)), e_start ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M →
      M → (Euc m →L[ℝ] Euc m) :=
    Nat.rec
      (fun e_end _ e_start _ x => fderiv ℝ (e_end ∘ e_start.symm) (e_start x))
      (fun N prev e_end he_end e_start he_start x =>
        let e_mid := chartAt (Euc m) (H (ψ N x, x))
        let he_mid : e_mid ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M := IsManifold.chart_mem_maximalAtlas (H (ψ N x, x))
        (stepMap N e_mid he_mid e_end he_end x).comp (prev e_mid he_mid e_start he_start x))
  have hcomp_props : ∀ N : ℕ,
      (∀ e_end he_end e_start he_start x,
        x ∈ e_start.source → H (ψ N x, x) ∈ e_end.source →
        Function.Bijective (compMap N e_end he_end e_start he_start x)) ∧
      (∀ e_end he_end e₁ he₁ e₂ he₂ x,
        x ∈ e₁.source → x ∈ e₂.source → H (ψ N x, x) ∈ e_end.source →
        (compMap N e_end he_end e₂ he₂ x).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) =
          compMap N e_end he_end e₁ he₁ x) ∧
      (∀ (e_end : OpenPartialHomeomorph M (Euc m))
        (he_end : e_end ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
        (e_end' : OpenPartialHomeomorph M (Euc m))
        (he_end' : e_end' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
        (e_start : OpenPartialHomeomorph M (Euc m))
        (he_start : e_start ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M) x,
        x ∈ e_start.source → H (ψ N x, x) ∈ e_end.source → H (ψ N x, x) ∈ e_end'.source →
        (fderiv ℝ (e_end' ∘ e_end.symm) (e_end (H (ψ N x, x)))).comp
            (compMap N e_end he_end e_start he_start x) =
          compMap N e_end' he_end' e_start he_start x) ∧
      (∀ e_end he_end e_start he_start,
        ContinuousOn (compMap N e_end he_end e_start he_start)
          {x : M | x ∈ e_start.source ∧ H (ψ N x, x) ∈ e_end.source}) := by
    intro N
    induction N with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e_end he_end e_start he_start x hxS hxE
        rw [hψ_zero, hH0] at hxE
        exact mlp_trans_fderiv_bijective he_start he_end hxS hxE
      · intro e_end he_end e₁ he₁ e₂ he₂ x hx1 hx2 hxE
        rw [hψ_zero, hH0] at hxE
        exact mlp_trans_fderiv_comp he₁ he₂ he_end hx1 hx2 hxE
      · intro e_end he_end e_end' he_end' e_start he_start x hxS hxE hxE'
        rw [hψ_zero, hH0] at hxE hxE' ⊢
        exact mlp_trans_fderiv_comp he_start he_end he_end' hxS hxE hxE'
      · intro e_end he_end e_start he_start
        have hEq : {x : M | x ∈ e_start.source ∧ H (ψ 0 x, x) ∈ e_end.source} =
            e_start.source ∩ e_end.source := by
          ext x; simp [hψ_zero, hH0]
        rw [hEq]
        exact mlp_trans_fderiv_continuousOn he_start he_end
    | succ N ih =>
      rcases ih with ⟨ih_bij, ih_right, ih_left, ih_cont⟩
      have hsucc_eq_chart : ∀ e_mid he_mid e_end he_end e_start he_start x,
          x ∈ e_start.source → H (ψ N x, x) ∈ e_mid.source → H (ψ (N + 1) x, x) ∈ e_end.source →
          (stepMap N e_mid he_mid e_end he_end x).comp (compMap N e_mid he_mid e_start he_start x) =
            compMap (N + 1) e_end he_end e_start he_start x := by
        intro e_mid he_mid e_end he_end e_start he_start x hxS hxM hxE
        let e₀ := chartAt (Euc m) (H (ψ N x, x))
        have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M := IsManifold.chart_mem_maximalAtlas (H (ψ N x, x))
        have hx₀ : H (ψ N x, x) ∈ e₀.source := mem_chart_source (Euc m) _
        change (stepMap N e_mid he_mid e_end he_end x).comp (compMap N e_mid he_mid e_start he_start x) =
          (stepMap N e₀ he₀ e_end he_end x).comp (compMap N e₀ he₀ e_start he_start x)
        rw [← ih_left e₀ he₀ e_mid he_mid e_start he_start x hxS hx₀ hxM,
          ← ContinuousLinearMap.comp_assoc,
          hstep_compat_right N e₀ he₀ e_mid he_mid e_end he_end x hx₀ hxM hxE]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e_end he_end e_start he_start x hxS hxE
        let e₀ := chartAt (Euc m) (H (ψ N x, x))
        have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M := IsManifold.chart_mem_maximalAtlas (H (ψ N x, x))
        have hx₀ : H (ψ N x, x) ∈ e₀.source := mem_chart_source (Euc m) _
        exact (hstep_bij N e₀ he₀ e_end he_end x hx₀ hxE).comp
          (ih_bij e₀ he₀ e_start he_start x hxS hx₀)
      · intro e_end he_end e₁ he₁ e₂ he₂ x hx1 hx2 hxE
        let e₀ := chartAt (Euc m) (H (ψ N x, x))
        have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M := IsManifold.chart_mem_maximalAtlas (H (ψ N x, x))
        have hx₀ : H (ψ N x, x) ∈ e₀.source := mem_chart_source (Euc m) _
        change ((stepMap N e₀ he₀ e_end he_end x).comp (compMap N e₀ he₀ e₂ he₂ x)).comp
            (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) =
          (stepMap N e₀ he₀ e_end he_end x).comp (compMap N e₀ he₀ e₁ he₁ x)
        rw [ContinuousLinearMap.comp_assoc, ih_right e₀ he₀ e₁ he₁ e₂ he₂ x hx1 hx2 hx₀]
      · intro e_end he_end e_end' he_end' e_start he_start x hxS hxE hxE'
        let e₀ := chartAt (Euc m) (H (ψ N x, x))
        have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M := IsManifold.chart_mem_maximalAtlas (H (ψ N x, x))
        have hx₀ : H (ψ N x, x) ∈ e₀.source := mem_chart_source (Euc m) _
        change (fderiv ℝ (e_end' ∘ e_end.symm) (e_end (H (ψ (N + 1) x, x)))).comp
            ((stepMap N e₀ he₀ e_end he_end x).comp (compMap N e₀ he₀ e_start he_start x)) =
          (stepMap N e₀ he₀ e_end' he_end' x).comp (compMap N e₀ he₀ e_start he_start x)
        rw [← ContinuousLinearMap.comp_assoc,
          hstep_compat_left N e₀ he₀ e_end he_end e_end' he_end' x hx₀ hxE hxE']
      · intro e_end he_end e_start he_start x hx
        let e_mid := chartAt (Euc m) (H (ψ N x, x))
        have he_mid : e_mid ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M := IsManifold.chart_mem_maximalAtlas (H (ψ N x, x))
        let W : Set M := {y | y ∈ e_start.source ∧ H (ψ N y, y) ∈ e_mid.source ∧ H (ψ (N + 1) y, y) ∈ e_end.source}
        have hW_open : IsOpen W :=
          e_start.open_source.inter
            ((e_mid.open_source.preimage (H.continuous.comp ((hψ_cont N).prodMk continuous_id))).inter
              (e_end.open_source.preimage (H.continuous.comp ((hψ_cont (N + 1)).prodMk continuous_id))))
        have hxW : x ∈ W := ⟨hx.1, mem_chart_source (Euc m) _, hx.2⟩
        have hc1 : ContinuousOn (compMap N e_mid he_mid e_start he_start) W :=
          (ih_cont e_mid he_mid e_start he_start).mono fun y hy => ⟨hy.1, hy.2.1⟩
        have hc2 : ContinuousOn (stepMap N e_mid he_mid e_end he_end) W :=
          (hstep_cont N e_mid he_mid e_end he_end).mono fun y hy => ⟨hy.2.1, hy.2.2⟩
        have hprod : ContinuousOn (fun y : M =>
            (stepMap N e_mid he_mid e_end he_end y).comp (compMap N e_mid he_mid e_start he_start y)) W :=
          ((ContinuousLinearMap.compL ℝ (Euc m) (Euc m) (Euc m)).isBoundedBilinearMap.continuous).comp_continuousOn
            (hc2.prodMk hc1)
        have hcongr : ContinuousOn (compMap (N + 1) e_end he_end e_start he_start) W :=
          hprod.congr fun y hy => (hsucc_eq_chart e_mid he_mid e_end he_end e_start he_start y hy.1 hy.2.1 hy.2.2).symm
        exact (hcongr.continuousAt (hW_open.mem_nhds hxW)).continuousWithinAt
  -- Stabilization of `compMap` once `n ≥ N` has `x ∉ tsupport (ρ n)`.
  have hcomp_stable : ∀ (N K : ℕ) (e_end : OpenPartialHomeomorph M (Euc m))
      (he_end : e_end ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
      (e_start : OpenPartialHomeomorph M (Euc m))
      (he_start : e_start ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M) (x : M),
      x ∈ e_start.source → H (ψ N x, x) ∈ e_end.source →
      (∀ n ≥ N, x ∉ tsupport (ρ n)) →
      compMap (N + K) e_end he_end e_start he_start x = compMap N e_end he_end e_start he_start x := by
    intro N K
    induction K with
    | zero => intro _ _ _ _ _ _ _ _; rfl
    | succ K ih =>
      intro e_end he_end e_start he_start x hxS hxE hnot
      have hψK : ψ (N + K) x = ψ N x := by
        clear ih
        induction K with
        | zero => rfl
        | succ k ihk =>
          rw [show N + (k + 1) = (N + k) + 1 by omega, hψ_eq_of_notMem _ x (hnot _ (by omega)), ihk]
      have hψK1 : ψ (N + K + 1) x = ψ N x := by
        rw [hψ_eq_of_notMem _ x (hnot _ (by omega)), hψK]
      have hxEK : H (ψ (N + K) x, x) ∈ e_end.source := by rwa [hψK]
      have hxEK1 : H (ψ (N + K + 1) x, x) ∈ e_end.source := by rwa [hψK1]
      -- Evaluate step `N + K` using `e_mid := e_end`!
      let e₀ := chartAt (Euc m) (H (ψ (N + K) x, x))
      have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M := IsManifold.chart_mem_maximalAtlas (H (ψ (N + K) x, x))
      have hx₀ : H (ψ (N + K) x, x) ∈ e₀.source := mem_chart_source (Euc m) _
      have hstep_rewrite : compMap (N + K + 1) e_end he_end e_start he_start x =
          (stepMap (N + K) e_end he_end e_end he_end x).comp
            (compMap (N + K) e_end he_end e_start he_start x) := by
        change (stepMap (N + K) e₀ he₀ e_end he_end x).comp
            (compMap (N + K) e₀ he₀ e_start he_start x) = _
        rw [← (hcomp_props (N + K)).2.2.1 e₀ he₀ e_end he_end e_start he_start x hxS hx₀ hxEK,
          ← ContinuousLinearMap.comp_assoc,
          hstep_compat_right (N + K) e₀ he₀ e_end he_end e_end he_end x hx₀ hxEK hxEK1]
      rw [show N + (K + 1) = N + K + 1 by omega, hstep_rewrite,
        hstep_eq_id (N + K) e_end he_end x (hnot _ (by omega)) hxEK,
        ContinuousLinearMap.id_comp, ih e_end he_end e_start he_start x hxS hxE hnot]
  -- Step 6: Assemble the global `ContinuousTangentFrame m M` at `e_end := chartAt (Euc m) x₀`!
  let e_base := chartAt (Euc m) x₀
  have he_base : e_base ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas x₀
  have hx₀_base : x₀ ∈ e_base.source := mem_chart_source (Euc m) x₀
  let N_of : M → ℕ := fun x => (hstab_nhds x).choose_spec.choose
  have hN_of_not : ∀ x : M, ∀ n ≥ N_of x, x ∉ tsupport (ρ n) := fun x =>
    (hstab_nhds x).choose_spec.choose_spec.2.2.1 x (hstab_nhds x).choose_spec.choose_spec.2.1
  have hN_of_one : ∀ x : M, ψ (N_of x) x = 1 := fun x =>
    (hstab_nhds x).choose_spec.choose_spec.2.2.2 x (hstab_nhds x).choose_spec.choose_spec.2.1 (N_of x) le_rfl
  -- Independence of `compMap N e_base e x` for any `N` past `tsupport (ρ n)` at `x`.
  have hcomp_eq_of_past : ∀ (N : ℕ) (e : OpenPartialHomeomorph M (Euc m))
      (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M) (x : M),
      x ∈ e.source → (∀ n ≥ N, x ∉ tsupport (ρ n)) → ψ N x = 1 →
      compMap (N_of x) e_base he_base e he x = compMap N e_base he_base e he x := by
    intro N e he x hxS hnot hψ1
    let Mmax := max (N_of x) N
    have h1 := hcomp_stable (N_of x) (Mmax - N_of x) e_base he_base e he x hxS
      (by rw [hN_of_one x, hH1]; exact hx₀_base) (hN_of_not x)
    have h2 := hcomp_stable N (Mmax - N) e_base he_base e he x hxS
      (by rw [hψ1, hH1]; exact hx₀_base) hnot
    rw [show N_of x + (Mmax - N_of x) = Mmax by omega] at h1
    rw [show N + (Mmax - N) = Mmax by omega] at h2
    exact h1.symm.trans h2
  refine ⟨{
    frame := fun e he x => compMap (N_of x) e_base he_base e he x
    continuousOn_frame := fun e he x hx => by
      obtain ⟨W, N, hW_open, hxW, hW_not, hW_one⟩ := hstab_nhds x
      have hopen : IsOpen (e.source ∩ W) := e.open_source.inter hW_open
      have hc : ContinuousOn (compMap N e_base he_base e he) (e.source ∩ W) :=
        ((hcomp_props N).2.2.2 e_base he_base e he).mono fun y hy => by
          refine ⟨hy.1, ?_⟩
          rw [hW_one y hy.2 N le_rfl, hH1]
          exact hx₀_base
      have hcongr : ContinuousOn (fun y => compMap (N_of y) e_base he_base e he y) (e.source ∩ W) :=
        hc.congr fun y hy => hcomp_eq_of_past N e he y hy.1 (hW_not y hy.2) (hW_one y hy.2 N le_rfl)
      exact (hcongr.continuousAt (hopen.mem_nhds ⟨hx, hxW⟩)).continuousWithinAt
    bijective_frame := fun e he x hx =>
      (hcomp_props (N_of x)).1 e_base he_base e he x hx (by rw [hN_of_one x, hH1]; exact hx₀_base)
    compat := fun e₁ he₁ e₂ he₂ x hx =>
      (hcomp_props (N_of x)).2.1 e_base he_base e₁ he₁ e₂ he₂ x hx.1 hx.2
        (by rw [hN_of_one x, hH1]; exact hx₀_base) }⟩

end ContractibleContinuousFrame

/-! ## Part 3 — Smooth Approximation (`ContinuousTangentFrame m M → SmoothTangentFrame m M`) -/

section SmoothApproximation

variable {m : ℕ} {M : Type*} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]

/-- **Unconditional Smooth Approximation of a Global Continuous Tangent Frame**:
Given any `ContinuousTangentFrame m M`, approximates it via locally constant chart frames weighted
by a `SmoothPartitionOfUnity` so the relative error operator has norm `≤ 1/2 < 1`, producing a
genuine `C^∞` `SmoothTangentFrame m M`. -/
theorem exists_smoothTangentFrame_of_continuous (Fc : ContinuousTangentFrame m M) :
    Nonempty (SmoothTangentFrame m M) := by
  classical
  -- Around each `p : M`, pick open `V p ⊆ (chartAt p).source` with `p ∈ V p` and relative drift `< 1/2`.
  have hloc : ∀ p : M, ∃ V : Set M,
      IsOpen V ∧ p ∈ V ∧ V ⊆ (chartAt (Euc m) p).source ∧
      ∀ x ∈ V,
        ‖(Fc.frame (chartAt (Euc m) p) (IsManifold.chart_mem_maximalAtlas p) p -
          Fc.frame (chartAt (Euc m) p) (IsManifold.chart_mem_maximalAtlas p) x).comp
            (mlp_clmInv (Fc.frame (chartAt (Euc m) p) (IsManifold.chart_mem_maximalAtlas p) x))‖ < 1 / 2 := by
    intro p
    let ep := chartAt (Euc m) p
    have hep : ep ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M := IsManifold.chart_mem_maximalAtlas p
    have hp_src : p ∈ ep.source := mem_chart_source (Euc m) p
    let Δ : M → (Euc m →L[ℝ] Euc m) := fun x =>
      (Fc.frame ep hep p - Fc.frame ep hep x).comp (mlp_clmInv (Fc.frame ep hep x))
    have hΔ_p : Δ p = 0 := by simp [Δ]
    have hΔ_cont : ContinuousAt Δ p := by
      have hf_at : ContinuousAt (Fc.frame ep hep) p :=
        (Fc.continuousOn_frame ep hep).continuousAt (ep.open_source.mem_nhds hp_src)
      have hinv_at : ContinuousAt (fun x => mlp_clmInv (Fc.frame ep hep x)) p :=
        (mlp_continuousAt_clmInv (Fc.bijective_frame ep hep p hp_src)).comp hf_at
      exact ((ContinuousLinearMap.compL ℝ (Euc m) (Euc m) (Euc m)).isBoundedBilinearMap.continuous).continuousAt.comp
        ((continuousAt_const.sub hf_at).prodMk hinv_at)
    have hlt_ev : ∀ᶠ x in 𝓝 p, ‖Δ x‖ < (1 / 2 : ℝ) := by
      have hn_cont : ContinuousAt (fun x => ‖Δ x‖) p := continuous_norm.continuousAt.comp hΔ_cont
      exact hn_cont.eventually (Iio_mem_nhds (by change ‖Δ p‖ < 1 / 2; rw [hΔ_p, norm_zero]; norm_num))
    obtain ⟨W, hW_sub, hW_open, hpW⟩ := _root_.mem_nhds_iff.mp hlt_ev
    exact ⟨W ∩ ep.source, hW_open.inter ep.open_source, ⟨hpW, hp_src⟩, Set.inter_subset_right,
      fun x hx => hW_sub hx.1⟩
  choose V hV_open hpV hV_src hV_err using hloc
  have hV_cov : (Set.univ : Set M) ⊆ ⋃ p : M, V p := fun p _ => mem_iUnion.mpr ⟨p, hpV p⟩
  obtain ⟨ρ, hρ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Euc m)) (M := M) isClosed_univ V hV_open hV_cov
  -- Define each term `term p e x := ρ p x • ((Fc.frame e_p _ p).comp (fderiv ℝ (e_p ∘ e.symm) (e x)))`.
  let term : M → ∀ (e : OpenPartialHomeomorph M (Euc m)), M → (Euc m →L[ℝ] Euc m) :=
    fun p e x =>
      ρ p x • ((Fc.frame (chartAt (Euc m) p) (IsManifold.chart_mem_maximalAtlas p) p).comp
        (fderiv ℝ (chartAt (Euc m) p ∘ e.symm) (e x)))
  let frameSm : ∀ (e : OpenPartialHomeomorph M (Euc m)),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M → M → (Euc m →L[ℝ] Euc m) :=
    fun e _ x => ∑ᶠ p : M, term p e x
  have hterm_zero : ∀ p e x, x ∉ tsupport (ρ p) → term p e x = 0 := fun p e x hx => by
    simp [term, image_eq_zero_of_notMem_tsupport hx]
  have hterm_cd : ∀ (p : M) (e : OpenPartialHomeomorph M (Euc m))
      (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M),
      ContDiffOn ℝ ∞ (fun y : Euc m => term p e (e.symm y)) e.target := by
    intro p e he y hy
    let ep := chartAt (Euc m) p
    have hep : ep ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M := IsManifold.chart_mem_maximalAtlas p
    by_cases hts : e.symm y ∈ tsupport (ρ p)
    · have hsrc_p : e.symm y ∈ ep.source := hV_src p (hρ_sub p hts)
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' ep.source) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target ep.open_source
      have hymem : y ∈ e.target ∩ e.symm ⁻¹' ep.source := ⟨hy, hsrc_p⟩
      have hρ_cd : ContDiffAt ℝ ∞ (fun z : Euc m => ρ p (e.symm z)) y := by
        have hmd : ContMDiffAt (𝓘(ℝ, Euc m)) 𝓘(ℝ, ℝ) ∞ (ρ p ∘ e.symm) y :=
          ((ρ p).contMDiff (e.symm y)).comp y
            ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hy))
        exact contMDiffAt_iff_contDiffAt.mp hmd
      have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ (ep ∘ e.symm)) y :=
        ((mlp_trans_contDiffOn he hep).fderiv_of_isOpen hopen (by simp)).contDiffAt (hopen.mem_nhds hymem)
      have hcomp_cd : ContDiffAt ℝ ∞ (fun z : Euc m =>
          (Fc.frame ep hep p).comp (fderiv ℝ (ep ∘ e.symm) z)) y :=
        ((ContinuousLinearMap.compL ℝ (Euc m) (Euc m) (Euc m) (Fc.frame ep hep p)).contDiff.contDiffAt).comp y hfd_cd
      have hsmul_cd : ContDiffAt ℝ ∞ (fun z : Euc m =>
          ρ p (e.symm z) • ((Fc.frame ep hep p).comp (fderiv ℝ (ep ∘ e.symm) z))) y :=
        hρ_cd.smul hcomp_cd
      have hev : (fun z : Euc m => term p e (e.symm z)) =ᶠ[𝓝 y]
          fun z => ρ p (e.symm z) • ((Fc.frame ep hep p).comp (fderiv ℝ (ep ∘ e.symm) z)) := by
        filter_upwards [e.open_target.mem_nhds hy] with z hz
        simp [term, ep, e.right_inv hz]
      exact (hsmul_cd.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (tsupport (ρ p))ᶜ) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (isClosed_tsupport _).isOpen_compl
      have hev : (fun z : Euc m => term p e (e.symm z)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds ⟨hy, hts⟩] with z hz
        exact hterm_zero p e (e.symm z) hz.2
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  refine ⟨{
    frame := frameSm
    contDiffOn_frame := fun e he y hy => by
      obtain ⟨W₀, hW₀_nhds, hW₀_fin⟩ := (ρ.locallyFinite.closure) (e.symm y)
      obtain ⟨W, hW_sub, hW_open, hyW⟩ := _root_.mem_nhds_iff.mp hW₀_nhds
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hW_open
      have hymem : y ∈ e.target ∩ e.symm ⁻¹' W := ⟨hy, hyW⟩
      let S : Finset M := hW₀_fin.toFinset
      have hsum_cd : ContDiffAt ℝ ∞ (fun z : Euc m => ∑ p ∈ S, term p e (e.symm z)) y :=
        ContDiffAt.sum fun p _ => (hterm_cd p e he).contDiffAt (e.open_target.mem_nhds hy)
      have hev : (fun z : Euc m => frameSm e he (e.symm z)) =ᶠ[𝓝 y]
          fun z => ∑ p ∈ S, term p e (e.symm z) := by
        filter_upwards [hopen.mem_nhds hymem] with z hz
        dsimp only [frameSm]
        refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
        have hts : e.symm z ∈ tsupport (ρ p) := by
          by_contra hnot
          exact hp (hterm_zero p e (e.symm z) hnot)
        exact Finset.mem_coe.mpr (hW₀_fin.mem_toFinset.mpr ⟨e.symm z, hts, hW_sub hz.2⟩)
      exact (hsum_cd.congr_of_eventuallyEq hev).contDiffWithinAt
    bijective_frame := fun e he x hx => by
      -- Express `frameSm e he x = (id + T).comp (Fc.frame e he x)` with `‖T‖ ≤ 1/2 < 1`!
      obtain ⟨W₀, hW₀_nhds, hW₀_fin⟩ := (ρ.locallyFinite.closure) x
      let S : Finset M := hW₀_fin.toFinset
      have hxW₀ : x ∈ W₀ := mem_of_mem_nhds hW₀_nhds
      have hsupp_ρ : (Function.support fun p : M => ρ p x) ⊆ (S : Set M) := fun p hp =>
        Finset.mem_coe.mpr (hW₀_fin.mem_toFinset.mpr ⟨x, subset_tsupport _ hp, hxW₀⟩)
      have hsupp_term : (Function.support fun p : M => term p e x) ⊆ (S : Set M) := fun p hp => by
        have hts : x ∈ tsupport (ρ p) := by
          by_contra hnot; exact hp (hterm_zero p e x hnot)
        exact Finset.mem_coe.mpr (hW₀_fin.mem_toFinset.mpr ⟨x, hts, hxW₀⟩)
      have hsum_ρ : ∑ p ∈ S, ρ p x = 1 := by
        rw [← finsum_eq_sum_of_support_subset _ hsupp_ρ]
        exact ρ.sum_eq_one (mem_univ x)
      let Δ : M → (Euc m →L[ℝ] Euc m) := fun p =>
        if x ∈ V p then
          (Fc.frame (chartAt (Euc m) p) (IsManifold.chart_mem_maximalAtlas p) p -
            Fc.frame (chartAt (Euc m) p) (IsManifold.chart_mem_maximalAtlas p) x).comp
              (mlp_clmInv (Fc.frame (chartAt (Euc m) p) (IsManifold.chart_mem_maximalAtlas p) x))
        else 0
      let T : Euc m →L[ℝ] Euc m := ∑ p ∈ S, ρ p x • Δ p
      have hT_norm : ‖T‖ < 1 := by
        calc ‖T‖ ≤ ∑ p ∈ S, ‖ρ p x • Δ p‖ := norm_sum_le S _
          _ = ∑ p ∈ S, ρ p x * ‖Δ p‖ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg p x)]
          _ ≤ ∑ p ∈ S, ρ p x * (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg p x)
            dsimp only [Δ]
            split_ifs with hxV
            · exact (hV_err p x hxV).le
            · rw [norm_zero]; norm_num
          _ = (∑ p ∈ S, ρ p x) * (1 / 2 : ℝ) := (Finset.sum_mul S _ _).symm
          _ = 1 / 2 := by rw [hsum_ρ, one_mul]
          _ < 1 := by norm_num
      have hfact : frameSm e he x = (ContinuousLinearMap.id ℝ (Euc m) + T).comp (Fc.frame e he x) := by
        dsimp only [frameSm]
        rw [finsum_eq_sum_of_support_subset _ hsupp_term]
        have hterm_eq : ∀ p ∈ S,
            term p e x = (ρ p x • (ContinuousLinearMap.id ℝ (Euc m) + Δ p)).comp (Fc.frame e he x) := by
          intro p _
          by_cases hρ0 : ρ p x = 0
          · simp [term, hρ0]
          · have hxV : x ∈ V p := hρ_sub p (subset_tsupport _ hρ0)
            have hx_ep : x ∈ (chartAt (Euc m) p).source := hV_src p hxV
            let ep := chartAt (Euc m) p
            have hep : ep ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M := IsManifold.chart_mem_maximalAtlas p
            have hcompat := Fc.compat e he ep hep x ⟨hx, hx_ep⟩
            have hbij_p := Fc.bijective_frame ep hep x hx_ep
            have hfd_eq : fderiv ℝ (ep ∘ e.symm) (e x) =
                (mlp_clmInv (Fc.frame ep hep x)).comp (Fc.frame e he x) := by
              rw [← hcompat, ← ContinuousLinearMap.comp_assoc, mlp_clmInv_comp_self hbij_p,
                ContinuousLinearMap.id_comp]
            have hsum_id : ContinuousLinearMap.id ℝ (Euc m) + Δ p =
                (Fc.frame ep hep p).comp (mlp_clmInv (Fc.frame ep hep x)) := by
              dsimp only [Δ]
              rw [ite_eq_left hxV]
              apply ContinuousLinearMap.ext
              intro v
              simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply]
              have hv := DFunLike.congr_fun (mlp_comp_clmInv_self hbij_p) v
              simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
              rw [hv]
              change v + ((Fc.frame ep hep p) ((mlp_clmInv (Fc.frame ep hep x)) v) - v) = _
              abel
            dsimp only [term]
            rw [hsum_id, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, ← hfd_eq]
        rw [Finset.sum_congr rfl hterm_eq]
        apply ContinuousLinearMap.ext
        intro v
        simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.id_apply, T, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
          hsum_ρ, one_smul]
      rw [hfact]
      exact (mlp_bijective_id_add_of_norm_lt_one hT_norm).comp (Fc.bijective_frame e he x hx)
    compat := fun e₁ he₁ e₂ he₂ x hx => by
      obtain ⟨W₀, hW₀_nhds, hW₀_fin⟩ := (ρ.locallyFinite.closure) x
      let S : Finset M := hW₀_fin.toFinset
      have hxW₀ : x ∈ W₀ := mem_of_mem_nhds hW₀_nhds
      have hsupp₁ : (Function.support fun p : M => term p e₁ x) ⊆ (S : Set M) := fun p hp => by
        have hts : x ∈ tsupport (ρ p) := by by_contra hnot; exact hp (hterm_zero p e₁ x hnot)
        exact Finset.mem_coe.mpr (hW₀_fin.mem_toFinset.mpr ⟨x, hts, hxW₀⟩)
      have hsupp₂ : (Function.support fun p : M => term p e₂ x) ⊆ (S : Set M) := fun p hp => by
        have hts : x ∈ tsupport (ρ p) := by by_contra hnot; exact hp (hterm_zero p e₂ x hnot)
        exact Finset.mem_coe.mpr (hW₀_fin.mem_toFinset.mpr ⟨x, hts, hxW₀⟩)
      dsimp only [frameSm]
      rw [finsum_eq_sum_of_support_subset _ hsupp₁, finsum_eq_sum_of_support_subset _ hsupp₂]
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hρ0 : ρ p x = 0
      · simp [term, hρ0]
      · have hx_ep : x ∈ (chartAt (Euc m) p).source := hV_src p (hρ_sub p (subset_tsupport _ hρ0))
        have hch := mlp_trans_fderiv_comp he₁ he₂ (IsManifold.chart_mem_maximalAtlas p) hx.1 hx.2 hx_ep
        simp only [term, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
        rw [← ContinuousLinearMap.comp_apply (fderiv ℝ (chartAt (Euc m) p ∘ e₂.symm) (e₂ x)), hch] }⟩

/-- **Unconditional Smooth Parallelizability of Every Contractible Smooth `m`-Manifold**:
Combines Parts 2 and 3 to produce a `C^∞` global tangent frame `TM ≅ M × ℝ^m`. -/
theorem exists_smoothTangentFrame_of_contractible [ContractibleSpace M] :
    Nonempty (SmoothTangentFrame m M) :=
  let ⟨Fc⟩ := exists_continuousTangentFrame_of_contractible (m := m) (M := M)
  exists_smoothTangentFrame_of_continuous Fc

end SmoothApproximation

/-! ## Part 4 — Product Frame on `CappedInterior U` & `SmoothStableFrame5D` on Any Regular Level Set -/

section RegularLevelStableParallelizability

/-- Derivative of `mkCappedInteriorChart U e₂ ∘ (mkCappedInteriorChart U e₁).symm` is `block41CLM` of
the base chart transition derivative! -/
private lemma mlp_fderiv_cappedInterior_transition
    {P : Type*} [TopologicalSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    (U : Set P) {e₁ e₂ : OpenPartialHomeomorph P Euc4}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P)
    {w : CappedInterior U} (hw₁ : w.1.1.1 ∈ e₁.source) (hw₂ : w.1.1.1 ∈ e₂.source) :
    fderiv ℝ (mkCappedInteriorChart U e₂ ∘ (mkCappedInteriorChart U e₁).symm)
        (mkCappedInteriorChart U e₁ w) =
      block41CLM (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ w.1.1.1)) := by
  let E₁ := mkCappedInteriorChart U e₁
  let E₂ := mkCappedInteriorChart U e₂
  have hopen : IsOpen (E₁.target ∩ E₁.symm ⁻¹' E₂.source) :=
    E₁.continuousOn_symm.isOpen_inter_preimage E₁.open_target E₂.open_source
  have hmem : E₁ w ∈ E₁.target ∩ E₁.symm ⁻¹' E₂.source :=
    ⟨E₁.map_source (by rw [mkCappedInteriorChart_source]; exact hw₁), by
      rw [Set.mem_preimage, E₁.left_inv (by rw [mkCappedInteriorChart_source]; exact hw₁),
        mkCappedInteriorChart_source]
      exact hw₂⟩
  let g : Euc 5 → Euc 5 := fun z =>
    euc4ProdRealIsoEuc5 ((e₂ ∘ e₁.symm) (euc4ProdRealIsoEuc5.symm z).1, (euc4ProdRealIsoEuc5.symm z).2)
  have hev : (E₂ ∘ E₁.symm) =ᶠ[𝓝 (E₁ w)] g := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hht : ((E₁.symm z).1.1.2 : ℝ) = z 4 := mkCappedInteriorChart_symm_height U e₁ hz.1
    change euc4ProdRealIsoEuc5 (e₂ ((E₁.symm z).1.1.1), ((E₁.symm z).1.1.2 : ℝ)) =
      euc4ProdRealIsoEuc5 (e₂ (e₁.symm (euc4ProdRealIsoEuc5.symm z).1), (euc4ProdRealIsoEuc5.symm z).2)
    rw [hht]
    rfl
  have h12_fd : HasFDerivAt (e₂ ∘ e₁.symm) (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ w.1.1.1))
      (euc4ProdRealIsoEuc5.symm (E₁ w)).1 := by
    have hEq : (euc4ProdRealIsoEuc5.symm (E₁ w)).1 = e₁ w.1.1.1 := by
      change (euc4ProdRealIsoEuc5.symm (euc4ProdRealIsoEuc5 (e₁ w.1.1.1, (w.1.1.2 : ℝ)))).1 = _
      rw [euc4ProdRealIsoEuc5.symm_apply_apply]
    rw [hEq]
    exact ((mlp_trans_contDiffAt he₁ he₂ hw₁ hw₂).differentiableAt (by simp)).hasFDerivAt
  have hfst : HasFDerivAt (fun z : Euc 5 => (e₂ ∘ e₁.symm) (euc4ProdRealIsoEuc5.symm z).1)
      ((fderiv ℝ (e₂ ∘ e₁.symm) (e₁ w.1.1.1)).comp
        ((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap))
      (E₁ w) :=
    h12_fd.comp (E₁ w)
      ((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap).hasFDerivAt
  have hsnd : HasFDerivAt (fun z : Euc 5 => (euc4ProdRealIsoEuc5.symm z).2)
      ((ContinuousLinearMap.snd ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap) (E₁ w) :=
    ((ContinuousLinearMap.snd ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap).hasFDerivAt
  have hg_fd : HasFDerivAt g (block41CLM (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ w.1.1.1))) (E₁ w) := by
    have hprod := euc4ProdRealIsoEuc5.toContinuousLinearMap.hasFDerivAt.comp (E₁ w) (hfst.prodMk hsnd)
    convert hprod using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro v
    ext i
    fin_cases i <;> rfl
  exact (hg_fd.congr_of_eventuallyEq hev).fderiv

/-- `mkCappedInteriorChart U eP` belongs to the maximal `C^∞` atlas of `CappedInterior U`
for EVERY maximal-atlas chart `eP` of `P`. -/
private lemma mlp_mkCappedInteriorChart_mem_maximalAtlas
    {P : Type*} [TopologicalSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    (U : Set P) {eP : OpenPartialHomeomorph P Euc4}
    (heP : eP ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P) :
    mkCappedInteriorChart U eP ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) := by
  refine mem_maximalAtlas_iff.mpr fun e' he' => ?_
  rcases he' with ⟨e₀, he₀, rfl⟩
  have hcomp := mem_maximalAtlas_iff.mp heP e₀ he₀
  have hdir : ∀ {f₁ f₂ : OpenPartialHomeomorph P Euc4},
      f₁.symm ≫ₕ f₂ ∈ contDiffGroupoid ∞ (𝓘(ℝ, Euc4)) →
      ContDiffOn ℝ ∞ (mkCappedInteriorChart U f₂ ∘ (mkCappedInteriorChart U f₁).symm)
        ((mkCappedInteriorChart U f₁).symm ≫ₕ mkCappedInteriorChart U f₂).source := by
    intro f₁ f₂ hf12
    have hcd12 : ContDiffOn ℝ ∞ (f₂ ∘ f₁.symm) (f₁.symm ≫ₕ f₂).source := by
      simpa [contDiffPregroupoid, Function.comp_def] using hf12.1
    let g : Euc 5 → Euc 5 := fun z =>
      euc4ProdRealIsoEuc5 ((f₂ ∘ f₁.symm) (euc4ProdRealIsoEuc5.symm z).1,
        (euc4ProdRealIsoEuc5.symm z).2)
    have hfst : ContDiffOn ℝ ∞ (fun z : Euc 5 => (f₂ ∘ f₁.symm) (euc4ProdRealIsoEuc5.symm z).1)
        ((mkCappedInteriorChart U f₁).symm ≫ₕ mkCappedInteriorChart U f₂).source :=
      hcd12.comp (contDiff_fst.comp euc4ProdRealIsoEuc5.symm.contDiff).contDiffOn fun z hz => by
        rcases hz with ⟨hz_tgt, hz_src⟩
        change z ∈ (mkCappedInteriorChart U f₁).target at hz_tgt
        change (mkCappedInteriorChart U f₁).symm z ∈ (mkCappedInteriorChart U f₂).source at hz_src
        rw [mkCappedInteriorChart_target] at hz_tgt
        rw [mkCappedInteriorChart_source] at hz_src
        exact ⟨hz_tgt.1, hz_src⟩
    have hsnd : ContDiffOn ℝ ∞ (fun z : Euc 5 => (euc4ProdRealIsoEuc5.symm z).2)
        ((mkCappedInteriorChart U f₁).symm ≫ₕ mkCappedInteriorChart U f₂).source :=
      (contDiff_snd.comp euc4ProdRealIsoEuc5.symm.contDiff).contDiffOn
    have hg_cd : ContDiffOn ℝ ∞ g
        ((mkCappedInteriorChart U f₁).symm ≫ₕ mkCappedInteriorChart U f₂).source :=
      euc4ProdRealIsoEuc5.contDiff.comp_contDiffOn (hfst.prodMk hsnd)
    refine hg_cd.congr fun z hz => ?_
    have hht := mkCappedInteriorChart_symm_height U f₁ hz.1
    change euc4ProdRealIsoEuc5 (f₂ (((mkCappedInteriorChart U f₁).symm z).1.1.1),
        (((mkCappedInteriorChart U f₁).symm z).1.1.2 : ℝ)) = g z
    rw [hht]
    rfl
  have hgroup : ∀ {f₁ f₂ : OpenPartialHomeomorph P Euc4},
      f₁.symm ≫ₕ f₂ ∈ contDiffGroupoid ∞ (𝓘(ℝ, Euc4)) →
      (mkCappedInteriorChart U f₁).symm ≫ₕ mkCappedInteriorChart U f₂ ∈ contDiffGroupoid ∞ (𝓘(ℝ, Euc 5)) :=
    fun hf12 =>
      ⟨by simpa [contDiffPregroupoid, Function.comp_def] using hdir hf12,
       by simpa [contDiffPregroupoid, Function.comp_def] using
         hdir ((contDiffGroupoid ∞ (𝓘(ℝ, Euc4))).symm hf12)⟩
  exact ⟨hgroup hcomp.1, hgroup hcomp.2⟩

/-- Lift a `SmoothTangentFrame 4 P` on the 4-manifold `P` to a `SmoothTangentFrame 5 (CappedInterior U)`
on the 5-dimensional open capped cylinder `CappedInterior U ≅ P × (0, 1)`. -/
def smoothTangentFrame_cappedInterior_of_base
    {P : Type*} [TopologicalSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    (U : Set P) (FP : SmoothTangentFrame 4 P) :
    SmoothTangentFrame 5 (CappedInterior U) := by
  let frameFn : ∀ (E : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
      E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) →
      CappedInterior U → (Euc 5 →L[ℝ] Euc 5) :=
    fun E _ w =>
      (block41CLM (FP.frame (chartAt Euc4 w.1.1.1) (IsManifold.chart_mem_maximalAtlas _) w.1.1.1)).comp
        (fderiv ℝ (mkCappedInteriorChart U (chartAt Euc4 w.1.1.1) ∘ E.symm) (E w))
  have hframe_eq_of_base : ∀ (E : OpenPartialHomeomorph (CappedInterior U) (Euc 5))
      (hE : E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U))
      (eP : OpenPartialHomeomorph P Euc4)
      (heP : eP ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P)
      (w : CappedInterior U),
      w ∈ E.source → w.1.1.1 ∈ eP.source →
      frameFn E hE w =
        (block41CLM (FP.frame eP heP w.1.1.1)).comp
          (fderiv ℝ (mkCappedInteriorChart U eP ∘ E.symm) (E w)) := by
    intro E hE eP heP w hwE hwP
    let e₀ := chartAt Euc4 w.1.1.1
    have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P := IsManifold.chart_mem_maximalAtlas w.1.1.1
    have hw₀ : w.1.1.1 ∈ e₀.source := mem_chart_source Euc4 w.1.1.1
    have hE₀ : mkCappedInteriorChart U e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
      mlp_mkCappedInteriorChart_mem_maximalAtlas U he₀
    have hEP : mkCappedInteriorChart U eP ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
      mlp_mkCappedInteriorChart_mem_maximalAtlas U heP
    have hwE₀ : w ∈ (mkCappedInteriorChart U e₀).source := by
      rw [mkCappedInteriorChart_source]; exact hw₀
    have hwEP : w ∈ (mkCappedInteriorChart U eP).source := by
      rw [mkCappedInteriorChart_source]; exact hwP
    have hch := mlp_trans_fderiv_comp hE hEP hE₀ hwE hwEP hwE₀
    have htr := mlp_fderiv_cappedInterior_transition U heP he₀ hwP hw₀
    dsimp only [frameFn]
    rw [← hch, htr, ← ContinuousLinearMap.comp_assoc, ← block41CLM_comp,
      FP.compat eP heP e₀ he₀ w.1.1.1 ⟨hwP, hw₀⟩]
  exact
    { frame := frameFn
      contDiffOn_frame := fun E hE y hy => by
        let w₀ := E.symm y
        let eP := chartAt Euc4 w₀.1.1.1
        have heP : eP ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P := IsManifold.chart_mem_maximalAtlas w₀.1.1.1
        have hw₀P : w₀.1.1.1 ∈ eP.source := mem_chart_source Euc4 w₀.1.1.1
        let EP := mkCappedInteriorChart U eP
        have hEP := mlp_mkCappedInteriorChart_mem_maximalAtlas U heP
        have hopen : IsOpen (E.target ∩ E.symm ⁻¹' EP.source) :=
          E.continuousOn_symm.isOpen_inter_preimage E.open_target EP.open_source
        have hymem : y ∈ E.target ∩ E.symm ⁻¹' EP.source :=
          ⟨hy, by rw [Set.mem_preimage, mkCappedInteriorChart_source]; exact hw₀P⟩
        have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ (EP ∘ E.symm)) y :=
          ((mlp_trans_contDiffOn hE hEP).fderiv_of_isOpen hopen (by simp)).contDiffAt
            (hopen.mem_nhds hymem)
        have hbase_cd : ContDiffAt ℝ ∞ (fun z : Euc 5 => eP (E.symm z).1.1.1) y := by
          have h1 : ContDiffAt ℝ ∞ (EP ∘ E.symm) y := (mlp_trans_contDiffOn hE hEP).contDiffAt (hopen.mem_nhds hymem)
          have h2 : ContDiffAt ℝ ∞ (fun z : Euc 5 => (euc4ProdRealIsoEuc5.symm (EP (E.symm z))).1) y :=
            (contDiff_fst.comp euc4ProdRealIsoEuc5.symm.contDiff).contDiffAt.comp y h1
          exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
            change eP (E.symm z).1.1.1 =
              (euc4ProdRealIsoEuc5.symm (euc4ProdRealIsoEuc5 (eP (E.symm z).1.1.1, ((E.symm z).1.1.2 : ℝ)))).1
            rw [euc4ProdRealIsoEuc5.symm_apply_apply])
        have hFP_cd : ContDiffAt ℝ ∞ (fun z : Euc 5 => block41CLM (FP.frame eP heP (E.symm z).1.1.1)) y := by
          have hblk : ContDiffOn ℝ ∞ (fun u : Euc4 => block41CLM (FP.frame eP heP (eP.symm u))) eP.target :=
            contDiffOn_block41CLM (FP.contDiffOn_frame eP heP)
          have hc := (hblk.contDiffAt (eP.open_target.mem_nhds (eP.map_source hw₀P))).comp y hbase_cd
          refine hc.congr_of_eventuallyEq ?_
          filter_upwards [hopen.mem_nhds hymem] with z hz
          have hzP : (E.symm z).1.1.1 ∈ eP.source := by
            have hzEP : E.symm z ∈ EP.source := hz.2
            rwa [mkCappedInteriorChart_source] at hzEP
          simp only [Function.comp_apply, eP.left_inv hzP]
        have hprod_cd : ContDiffAt ℝ ∞ (fun z : Euc 5 =>
            (block41CLM (FP.frame eP heP (E.symm z).1.1.1)).comp (fderiv ℝ (EP ∘ E.symm) z)) y :=
          ((ContinuousLinearMap.compL ℝ (Euc 5) (Euc 5) (Euc 5)).isBoundedBilinearMap.contDiff.contDiffAt).comp y
            (hFP_cd.prodMk hfd_cd)
        have hev : (fun z : Euc 5 => frameFn E hE (E.symm z)) =ᶠ[𝓝 y]
            fun z => (block41CLM (FP.frame eP heP (E.symm z).1.1.1)).comp (fderiv ℝ (EP ∘ E.symm) z) := by
          filter_upwards [hopen.mem_nhds hymem] with z hz
          have hzP : (E.symm z).1.1.1 ∈ eP.source := by
            have hzEP : E.symm z ∈ EP.source := hz.2
            rwa [mkCappedInteriorChart_source] at hzEP
          rw [hframe_eq_of_base E hE eP heP (E.symm z) (E.map_target hz.1) hzP, E.right_inv hz.1]
        exact (hprod_cd.congr_of_eventuallyEq hev).contDiffWithinAt
      bijective_frame := fun E hE w hw => by
        let e₀ := chartAt Euc4 w.1.1.1
        have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P := IsManifold.chart_mem_maximalAtlas w.1.1.1
        have hw₀ : w.1.1.1 ∈ e₀.source := mem_chart_source Euc4 w.1.1.1
        have hE₀ := mlp_mkCappedInteriorChart_mem_maximalAtlas U he₀
        have hwE₀ : w ∈ (mkCappedInteriorChart U e₀).source := by
          rw [mkCappedInteriorChart_source]; exact hw₀
        exact (block41CLM_bijective (FP.bijective_frame e₀ he₀ w.1.1.1 hw₀)).comp
          (mlp_trans_fderiv_bijective hE hE₀ hw hwE₀)
      compat := fun E₁ hE₁ E₂ hE₂ w hw => by
        let e₀ := chartAt Euc4 w.1.1.1
        have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P := IsManifold.chart_mem_maximalAtlas w.1.1.1
        have hw₀ : w.1.1.1 ∈ e₀.source := mem_chart_source Euc4 w.1.1.1
        have hE₀ := mlp_mkCappedInteriorChart_mem_maximalAtlas U he₀
        have hwE₀ : w ∈ (mkCappedInteriorChart U e₀).source := by
          rw [mkCappedInteriorChart_source]; exact hw₀
        dsimp only [frameFn]
        rw [ContinuousLinearMap.comp_assoc, mlp_trans_fderiv_comp hE₁ hE₂ hE₀ hw.1 hw.2 hwE₀] }

/-- Immersion property of `Subtype.val : {x : X // g x = c} → X` (self-contained). -/
private lemma mlp_regularLevel_val_fderiv_injective
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {p : {x : X // g x = c}}
    {e : OpenPartialHomeomorph {x : X // g x = c} Euc4}
    {E : OpenPartialHomeomorph X (Euc 5)}
    (he :
      let _ := regularLevelChartedSpace hg hreg
      let _ := (regular_level_is_smooth_4manifold hg hreg).1
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c})
    (hE : E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X)
    (hp_e : p ∈ e.source) (hp_E : p.1 ∈ E.source) :
    Function.Injective (fderiv ℝ (E ∘ Subtype.val ∘ e.symm) (e p)) := by
  let _ := regularLevelChartedSpace hg hreg
  let _ := (regular_level_is_smooth_4manifold hg hreg).1
  have hval_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (Subtype.val : {x : X // g x = c} → X) :=
    (regular_level_is_smooth_4manifold hg hreg).2
  let e₀ := chartAt Euc4 p
  let E₀ := chartAt (Euc 5) p.1
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c} :=
    IsManifold.chart_mem_maximalAtlas p
  have hE₀ : E₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X :=
    IsManifold.chart_mem_maximalAtlas p.1
  have hp₀ : p ∈ e₀.source := mem_chart_source Euc4 p
  have hpE₀ : p.1 ∈ E₀.source := mem_chart_source (Euc 5) p.1
  -- In canonical charts `(E₀, e₀)`, `e₀ x = dropCoord5 j (E₀ x.1)` definitionally.
  have hex : ∃ j : Fin 5,
      fderiv ℝ (g ∘ E₀.symm) (E₀ p.1) (EuclideanSpace.single j (1 : ℝ)) ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : fderiv ℝ (g ∘ E₀.symm) (E₀ p.1) = 0 := by
      ext v
      have hv : v = ∑ j : Fin 5, v j • EuclideanSpace.single j (1 : ℝ) := by
        ext i; simp [EuclideanSpace.single, Pi.single_apply]
      rw [hv, map_sum]
      exact Finset.sum_eq_zero fun j _ => by simp [h j]
    exact hreg p.1 p.2 ((isCriticalPt_iff_chart hE₀ hpE₀ ((hg p.1).of_le (by norm_num))).mpr h0)
  let j : Fin 5 := hex.choose
  have hj : ∀ x : {x : X // g x = c}, e₀ x = dropCoord5 j (E₀ x.1) := fun _ => rfl
  have hcd₀ : ContDiffAt ℝ ∞ (E₀ ∘ Subtype.val ∘ e₀.symm) (e₀ p) := by
    have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (E₀ ∘ Subtype.val ∘ e₀.symm) (e₀ p) :=
      ((contMDiffOn_of_mem_maximalAtlas hE₀).contMDiffAt
        (E₀.open_source.mem_nhds (by simp only [Function.comp_apply, e₀.left_inv hp₀]; exact hpE₀))).comp (e₀ p)
        ((hval_sm (e₀.symm (e₀ p))).comp (e₀ p)
          ((contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt
            (e₀.open_target.mem_nhds (e₀.map_source hp₀))))
    exact contMDiffAt_iff_contDiffAt.mp hmd
  have hleft_inv₀ : (dropCoord5 j).comp (fderiv ℝ (E₀ ∘ Subtype.val ∘ e₀.symm) (e₀ p)) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have hev : (dropCoord5 j) ∘ (E₀ ∘ Subtype.val ∘ e₀.symm) =ᶠ[𝓝 (e₀ p)] id := by
      filter_upwards [e₀.open_target.mem_nhds (e₀.map_source hp₀)] with u hu
      simp only [Function.comp_apply, id_eq]
      rw [← hj (e₀.symm u), e₀.right_inv hu]
    have h1 := (dropCoord5 j).hasFDerivAt.comp (e₀ p) (hcd₀.differentiableAt (by simp)).hasFDerivAt
    exact (h1.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (e₀ p))
  have hinj₀ : Function.Injective (fderiv ℝ (E₀ ∘ Subtype.val ∘ e₀.symm) (e₀ p)) := by
    intro u₁ u₂ hEq
    have h := congrArg (dropCoord5 j) hEq
    have h1 := DFunLike.congr_fun hleft_inv₀ u₁
    have h2 := DFunLike.congr_fun hleft_inv₀ u₂
    simpa using h1.symm.trans (h.trans h2)
  have hfactor : fderiv ℝ (E ∘ Subtype.val ∘ e.symm) (e p) =
      (fderiv ℝ (E ∘ E₀.symm) (E₀ p.1)).comp
        ((fderiv ℝ (E₀ ∘ Subtype.val ∘ e₀.symm) (e₀ p)).comp (fderiv ℝ (e₀ ∘ e.symm) (e p))) := by
    have hopen_u : IsOpen (e.target ∩ e.symm ⁻¹' (e₀.source ∩ Subtype.val ⁻¹' E₀.source)) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target
        (e₀.open_source.inter (E₀.open_source.preimage continuous_subtype_val))
    have hmem_u : e p ∈ e.target ∩ e.symm ⁻¹' (e₀.source ∩ Subtype.val ⁻¹' E₀.source) :=
      ⟨e.map_source hp_e, by rw [Set.mem_preimage, e.left_inv hp_e]; exact ⟨hp₀, hpE₀⟩⟩
    have hev : (E ∘ Subtype.val ∘ e.symm) =ᶠ[𝓝 (e p)]
        (E ∘ E₀.symm) ∘ ((E₀ ∘ Subtype.val ∘ e₀.symm) ∘ (e₀ ∘ e.symm)) := by
      filter_upwards [hopen_u.mem_nhds hmem_u] with u hu
      simp only [Function.comp_apply, e₀.left_inv hu.2.1, E₀.left_inv hu.2.2]
    have h1 := ((mlp_trans_contDiffAt he he₀ hp_e hp₀).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (E₀ ∘ Subtype.val ∘ e₀.symm) (fderiv ℝ (E₀ ∘ Subtype.val ∘ e₀.symm) (e₀ p))
        ((e₀ ∘ e.symm) (e p)) := by
      simpa [Function.comp_apply, e.left_inv hp_e] using (hcd₀.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (E ∘ E₀.symm) (fderiv ℝ (E ∘ E₀.symm) (E₀ p.1))
        (((E₀ ∘ Subtype.val ∘ e₀.symm) ∘ (e₀ ∘ e.symm)) (e p)) := by
      simpa [Function.comp_apply, e.left_inv hp_e, e₀.left_inv hp₀] using
        ((mlp_trans_contDiffAt hE₀ hE hpE₀ hp_E).differentiableAt (by simp)).hasFDerivAt
    exact ((h3.comp (e p) (h2.comp (e p) h1)).congr_of_eventuallyEq hev).fderiv
  rw [hfactor]
  exact (mlp_trans_fderiv_bijective hE₀ hE hpE₀ hp_E).1.comp
    (hinj₀.comp (mlp_trans_fderiv_bijective he he₀ hp_e hp₀).1)

/-- **Regular Level Set of Any Smoothly Parallelizable 5-Manifold Is Stably Parallelizable**:
Given `FX : SmoothTangentFrame 5 X` and any `C^∞` `g : X → ℝ` with regular value `c`, constructs a
global `SmoothStableFrame5D {x : X // g x = c}` (`TM_c ⊕ ℝ ≅ M_c × ℝ⁵`) using the frame-trivialized
Riesz gradient of `g` as the 5th frame vector. -/
def smoothStableFrame5D_of_smoothTangentFrame5D_regularLevel
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    (FX : SmoothTangentFrame 5 X)
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x) :
    letI : ChartedSpace Euc4 {x : X // g x = c} := regularLevelChartedSpace hg hreg
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c} :=
      (regular_level_is_smooth_4manifold hg hreg).1
    SmoothStableFrame5D {x : X // g x = c} := by
  letI : ChartedSpace Euc4 {x : X // g x = c} := regularLevelChartedSpace hg hreg
  letI : IsManifold (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c} :=
    (regular_level_is_smooth_4manifold hg hreg).1
  have hval_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (Subtype.val : {x : X // g x = c} → X) :=
    (regular_level_is_smooth_4manifold hg hreg).2
  -- Frame-trivialized differential `α_E x := d(g ∘ E.symm)(E x) ∘ (FX E x)⁻¹ : Euc 5 →L[ℝ] ℝ`
  -- and its Euclidean Riesz vector `n_E x ∈ Euc 5`.
  let αOf : ∀ (E : OpenPartialHomeomorph X (Euc 5)),
      E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X → X → (Euc 5 →L[ℝ] ℝ) :=
    fun E hE x => (fderiv ℝ (g ∘ E.symm) (E x)).comp (mlp_clmInv (FX.frame E hE x))
  let nOf : ∀ (E : OpenPartialHomeomorph X (Euc 5)),
      E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X → X → Euc 5 :=
    fun E hE x => WithLp.toLp 2 fun j : Fin 5 => αOf E hE x (EuclideanSpace.single j (1 : ℝ))
  let nGlobal : X → Euc 5 := fun x =>
    nOf (chartAt (Euc 5) x) (IsManifold.chart_mem_maximalAtlas x) x
  -- Chart independence of `αOf` and `nOf`!
  have hα_indep : ∀ E₁ hE₁ E₂ hE₂ x, x ∈ E₁.source → x ∈ E₂.source →
      αOf E₁ hE₁ x = αOf E₂ hE₂ x := by
    intro E₁ hE₁ E₂ hE₂ x hx₁ hx₂
    have hdg : fderiv ℝ (g ∘ E₁.symm) (E₁ x) =
        (fderiv ℝ (g ∘ E₂.symm) (E₂ x)).comp (fderiv ℝ (E₂ ∘ E₁.symm) (E₁ x)) := by
      have hg2 : ContDiffAt ℝ ∞ (g ∘ E₂.symm) (E₂ x) :=
        (contDiffOn_comp_chart_symm le_rfl hE₂ hg).contDiffAt (E₂.open_target.mem_nhds (E₂.map_source hx₂))
      have hopen : IsOpen (E₁.target ∩ E₁.symm ⁻¹' E₂.source) :=
        E₁.continuousOn_symm.isOpen_inter_preimage E₁.open_target E₂.open_source
      have hmem : E₁ x ∈ E₁.target ∩ E₁.symm ⁻¹' E₂.source :=
        ⟨E₁.map_source hx₁, by simpa [Set.mem_preimage, E₁.left_inv hx₁] using hx₂⟩
      have hev : (g ∘ E₁.symm) =ᶠ[𝓝 (E₁ x)] (g ∘ E₂.symm) ∘ (E₂ ∘ E₁.symm) := by
        filter_upwards [hopen.mem_nhds hmem] with z hz
        simp only [Function.comp_apply, E₂.left_inv hz.2]
      have h1 : HasFDerivAt (g ∘ E₂.symm) (fderiv ℝ (g ∘ E₂.symm) (E₂ x)) ((E₂ ∘ E₁.symm) (E₁ x)) := by
        simpa [Function.comp_apply, E₁.left_inv hx₁] using (hg2.differentiableAt (by simp)).hasFDerivAt
      have h2 := ((mlp_trans_contDiffAt hE₁ hE₂ hx₁ hx₂).differentiableAt (by simp)).hasFDerivAt
      exact ((h1.comp (E₁ x) h2).congr_of_eventuallyEq hev).fderiv
    have hinv_rel : (fderiv ℝ (E₂ ∘ E₁.symm) (E₁ x)).comp (mlp_clmInv (FX.frame E₁ hE₁ x)) =
        mlp_clmInv (FX.frame E₂ hE₂ x) := by
      have hbij₂ := FX.bijective_frame E₂ hE₂ x hx₂
      have hbij₁ := FX.bijective_frame E₁ hE₁ x hx₁
      have hcomp := FX.compat E₁ hE₁ E₂ hE₂ x ⟨hx₁, hx₂⟩
      calc (fderiv ℝ (E₂ ∘ E₁.symm) (E₁ x)).comp (mlp_clmInv (FX.frame E₁ hE₁ x))
          = (mlp_clmInv (FX.frame E₂ hE₂ x)).comp
              ((FX.frame E₂ hE₂ x).comp
                ((fderiv ℝ (E₂ ∘ E₁.symm) (E₁ x)).comp (mlp_clmInv (FX.frame E₁ hE₁ x)))) := by
            rw [← ContinuousLinearMap.comp_assoc, mlp_clmInv_comp_self hbij₂, ContinuousLinearMap.id_comp]
        _ = (mlp_clmInv (FX.frame E₂ hE₂ x)).comp
              (((FX.frame E₂ hE₂ x).comp (fderiv ℝ (E₂ ∘ E₁.symm) (E₁ x))).comp
                (mlp_clmInv (FX.frame E₁ hE₁ x))) := by rw [ContinuousLinearMap.comp_assoc]
        _ = mlp_clmInv (FX.frame E₂ hE₂ x) := by
            rw [hcomp, mlp_comp_clmInv_self hbij₁, ContinuousLinearMap.comp_id]
    dsimp only [αOf]
    rw [hdg, ContinuousLinearMap.comp_assoc, hinv_rel]
  have hnGlobal_eq : ∀ E hE x, x ∈ E.source → nGlobal x = nOf E hE x := fun E hE x hx => by
    dsimp only [nGlobal, nOf]
    rw [hα_indep (chartAt (Euc 5) x) (IsManifold.chart_mem_maximalAtlas x) E hE x
      (mem_chart_source (Euc 5) x) hx]
  have hn_pairing : ∀ E hE x, αOf E hE x (nOf E hE x) = ‖nOf E hE x‖ ^ 2 := fun E hE x => by
    have hv : nOf E hE x = ∑ j : Fin 5, (nOf E hE x j) • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, Real.norm_eq_abs, sq_abs, sq]
  have hn_pos : ∀ E hE (p : {x : X // g x = c}), p.1 ∈ E.source → 0 < ‖nOf E hE p.1‖ ^ 2 := by
    intro E hE p hpE
    have hne : nOf E hE p.1 ≠ 0 := by
      intro h0
      have hα0 : αOf E hE p.1 = 0 := by
        ext v
        have hv : v = ∑ j : Fin 5, v j • EuclideanSpace.single j (1 : ℝ) := by
          ext i; simp [EuclideanSpace.single, Pi.single_apply]
        rw [hv, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : αOf E hE p.1 (EuclideanSpace.single j (1 : ℝ)) = 0 := congrArg (fun u : Euc 5 => u j) h0
        rw [map_smul, hj, smul_zero]
      have hdg0 : fderiv ℝ (g ∘ E.symm) (E p.1) = 0 := by
        have h1 : (αOf E hE p.1).comp (FX.frame E hE p.1) = fderiv ℝ (g ∘ E.symm) (E p.1) := by
          dsimp only [αOf]
          rw [ContinuousLinearMap.comp_assoc, mlp_clmInv_comp_self (FX.bijective_frame E hE p.1 hpE),
            ContinuousLinearMap.comp_id]
        rw [← h1, hα0, ContinuousLinearMap.zero_comp]
      exact hreg p.1 p.2 ((isCriticalPt_iff_chart hE hpE ((hg p.1).of_le (by norm_num))).mpr hdg0)
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  -- Helper linear projections from `Euc 5 ≃ Euc4 × ℝ`.
  let π4 : Euc 5 →L[ℝ] Euc4 :=
    (ContinuousLinearMap.fst ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap
  let π1 : Euc 5 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap
  -- Chart-based stable 5-frame formula using any ambient 5D chart `E`.
  let frameWith : ∀ (E : OpenPartialHomeomorph X (Euc 5)),
      E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X →
      OpenPartialHomeomorph {x : X // g x = c} Euc4 →
      {x : X // g x = c} → (Euc 5 →L[ℝ] Euc 5) :=
    fun E hE e p =>
      ((FX.frame E hE p.1).comp (fderiv ℝ (E ∘ Subtype.val ∘ e.symm) (e p))).comp π4 +
        π1.smulRight (nOf E hE p.1)
  let frameFn : ∀ (e : OpenPartialHomeomorph {x : X // g x = c} Euc4),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c} →
      {x : X // g x = c} → (Euc 5 →L[ℝ] Euc 5) :=
    fun e _ p => frameWith (chartAt (Euc 5) p.1) (IsManifold.chart_mem_maximalAtlas p.1) e p
  -- Ambient-chart independence of `frameWith`!
  have hframe_indep : ∀ (e : OpenPartialHomeomorph {x : X // g x = c} Euc4)
      (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c})
      E₁ hE₁ E₂ hE₂ (p : {x : X // g x = c}),
      p ∈ e.source → p.1 ∈ E₁.source → p.1 ∈ E₂.source →
      frameWith E₁ hE₁ e p = frameWith E₂ hE₂ e p := by
    intro e he E₁ hE₁ E₂ hE₂ p hpe hpE₁ hpE₂
    have hD_comp : fderiv ℝ (E₂ ∘ Subtype.val ∘ e.symm) (e p) =
        (fderiv ℝ (E₂ ∘ E₁.symm) (E₁ p.1)).comp (fderiv ℝ (E₁ ∘ Subtype.val ∘ e.symm) (e p)) := by
      have hD1_cd : ContDiffAt ℝ ∞ (E₁ ∘ Subtype.val ∘ e.symm) (e p) := by
        have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (E₁ ∘ Subtype.val ∘ e.symm) (e p) :=
          ((contMDiffOn_of_mem_maximalAtlas hE₁).contMDiffAt
            (E₁.open_source.mem_nhds (by simp only [Function.comp_apply, e.left_inv hpe]; exact hpE₁))).comp (e p)
            ((hval_sm (e.symm (e p))).comp (e p)
              ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
                (e.open_target.mem_nhds (e.map_source hpe))))
        exact contMDiffAt_iff_contDiffAt.mp hmd
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' E₁.source)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (E₁.open_source.preimage continuous_subtype_val)
      have hmem : e p ∈ e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' E₁.source) :=
        ⟨e.map_source hpe, by rw [Set.mem_preimage, Set.mem_preimage, e.left_inv hpe]; exact hpE₁⟩
      have hev : (E₂ ∘ Subtype.val ∘ e.symm) =ᶠ[𝓝 (e p)]
          (E₂ ∘ E₁.symm) ∘ (E₁ ∘ Subtype.val ∘ e.symm) := by
        filter_upwards [hopen.mem_nhds hmem] with z hz
        simp only [Function.comp_apply, E₁.left_inv hz.2]
      have h1 : HasFDerivAt (E₂ ∘ E₁.symm) (fderiv ℝ (E₂ ∘ E₁.symm) (E₁ p.1))
          ((E₁ ∘ Subtype.val ∘ e.symm) (e p)) := by
        simpa [Function.comp_apply, e.left_inv hpe] using
          ((mlp_trans_contDiffAt hE₁ hE₂ hpE₁ hpE₂).differentiableAt (by simp)).hasFDerivAt
      have h2 := (hD1_cd.differentiableAt (by simp)).hasFDerivAt
      exact ((h1.comp (e p) h2).congr_of_eventuallyEq hev).fderiv
    have hn_eq : nOf E₁ hE₁ p.1 = nOf E₂ hE₂ p.1 := by
      dsimp only [nOf]
      rw [hα_indep E₁ hE₁ E₂ hE₂ p.1 hpE₁ hpE₂]
    dsimp only [frameWith]
    rw [hn_eq, hD_comp, ← ContinuousLinearMap.comp_assoc (FX.frame E₂ hE₂ p.1),
      FX.compat E₁ hE₁ E₂ hE₂ p.1 ⟨hpE₁, hpE₂⟩]
  -- Differential of `g` vanishes on vectors tangent to `{g = c}`.
  have hdg_tangent : ∀ (e : OpenPartialHomeomorph {x : X // g x = c} Euc4)
      (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c})
      (E : OpenPartialHomeomorph X (Euc 5))
      (hE : E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X)
      (p : {x : X // g x = c}) (u : Euc4),
      p ∈ e.source → p.1 ∈ E.source →
      fderiv ℝ (g ∘ E.symm) (E p.1) (fderiv ℝ (E ∘ Subtype.val ∘ e.symm) (e p) u) = 0 := by
    intro e he E hE p u hpe hpE
    have h1_cd : ContDiffAt ℝ ∞ (g ∘ E.symm) (E p.1) :=
      (contDiffOn_comp_chart_symm le_rfl hE hg).contDiffAt (E.open_target.mem_nhds (E.map_source hpE))
    have h2_cd : ContDiffAt ℝ ∞ (E ∘ Subtype.val ∘ e.symm) (e p) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (E ∘ Subtype.val ∘ e.symm) (e p) :=
        ((contMDiffOn_of_mem_maximalAtlas hE).contMDiffAt
          (E.open_source.mem_nhds (by simp only [Function.comp_apply, e.left_inv hpe]; exact hpE))).comp (e p)
          ((hval_sm (e.symm (e p))).comp (e p)
            ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
              (e.open_target.mem_nhds (e.map_source hpe))))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' E.source)) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target (E.open_source.preimage continuous_subtype_val)
    have hmem : e p ∈ e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' E.source) :=
      ⟨e.map_source hpe, by rw [Set.mem_preimage, Set.mem_preimage, e.left_inv hpe]; exact hpE⟩
    have hev : (g ∘ E.symm) ∘ (E ∘ Subtype.val ∘ e.symm) =ᶠ[𝓝 (e p)] fun _ => c := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      simp only [Function.comp_apply, E.left_inv hz.2]
      exact (e.symm z).2
    have h1 : HasFDerivAt (g ∘ E.symm) (fderiv ℝ (g ∘ E.symm) (E p.1)) ((E ∘ Subtype.val ∘ e.symm) (e p)) := by
      simpa [Function.comp_apply, e.left_inv hpe] using (h1_cd.differentiableAt (by simp)).hasFDerivAt
    have h2 := (h2_cd.differentiableAt (by simp)).hasFDerivAt
    have hzero := ((h1.comp (e p) h2).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const c (e p))
    exact DFunLike.congr_fun hzero u
  exact
    { frame := frameFn
      contDiffOn_frame := fun e he y hy => by
        let p₀ := e.symm y
        let E₀ := chartAt (Euc 5) p₀.1
        have hE₀ : E₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X := IsManifold.chart_mem_maximalAtlas p₀.1
        have hp₀E : p₀.1 ∈ E₀.source := mem_chart_source (Euc 5) p₀.1
        let U_e : Set Euc4 := e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' E₀.source)
        have hUe_open : IsOpen U_e :=
          e.continuousOn_symm.isOpen_inter_preimage e.open_target (E₀.open_source.preimage continuous_subtype_val)
        have hy_Ue : y ∈ U_e := ⟨hy, hp₀E⟩
        have hmap_cd : ContDiffOn ℝ ∞ (E₀ ∘ Subtype.val ∘ e.symm) U_e := by
          have hmd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (E₀ ∘ Subtype.val ∘ e.symm) U_e :=
            (contMDiffOn_of_mem_maximalAtlas hE₀).comp
              (hval_sm.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas he).mono Set.inter_subset_left))
              Set.inter_subset_right
          exact contMDiffOn_iff_contDiffOn.mp hmd
        have hmap_at : ContDiffAt ℝ ∞ (E₀ ∘ Subtype.val ∘ e.symm) y :=
          hmap_cd.contDiffAt (hUe_open.mem_nhds hy_Ue)
        have hD_at : ContDiffAt ℝ ∞ (fderiv ℝ (E₀ ∘ Subtype.val ∘ e.symm)) y :=
          (hmap_cd.fderiv_of_isOpen hUe_open (by simp)).contDiffAt (hUe_open.mem_nhds hy_Ue)
        have hFX_at : ContDiffAt ℝ ∞ (fun z : Euc4 => FX.frame E₀ hE₀ (e.symm z).1) y := by
          have h1 := ((FX.contDiffOn_frame E₀ hE₀).contDiffAt (E₀.open_target.mem_nhds (E₀.map_source hp₀E))).comp y hmap_at
          refine h1.congr_of_eventuallyEq ?_
          filter_upwards [hUe_open.mem_nhds hy_Ue] with z hz
          simp only [Function.comp_apply, E₀.left_inv hz.2]
        have hFXinv_at : ContDiffAt ℝ ∞ (fun z : Euc4 => mlp_clmInv (FX.frame E₀ hE₀ (e.symm z).1)) y :=
          ContDiffAt.comp y (g := mlp_clmInv (m := 5))
            (f := fun z : Euc4 => FX.frame E₀ hE₀ (e.symm z).1)
            (mlp_contDiffAt_clmInv (FX.bijective_frame E₀ hE₀ p₀.1 hp₀E)) hFX_at
        have hdg_at : ContDiffAt ℝ ∞ (fun z : Euc4 => fderiv ℝ (g ∘ E₀.symm) (E₀ (e.symm z).1)) y := by
          have hg_cd : ContDiffOn ℝ ∞ (g ∘ E₀.symm) E₀.target := contDiffOn_comp_chart_symm le_rfl hE₀ hg
          have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ (g ∘ E₀.symm)) (E₀ p₀.1) :=
            (hg_cd.fderiv_of_isOpen E₀.open_target (by simp)).contDiffAt (E₀.open_target.mem_nhds (E₀.map_source hp₀E))
          exact hfd_cd.comp y hmap_at
        have hα_at : ContDiffAt ℝ ∞ (fun z : Euc4 => αOf E₀ hE₀ (e.symm z).1) y :=
          ((ContinuousLinearMap.compL ℝ (Euc 5) (Euc 5) ℝ).isBoundedBilinearMap.contDiff.contDiffAt).comp y
            (hdg_at.prodMk hFXinv_at)
        have hn_at : ContDiffAt ℝ ∞ (fun z : Euc4 => nOf E₀ hE₀ (e.symm z).1) y := by
          let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc 5 :=
            (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
          have hpi : ContDiffAt ℝ ∞ (fun z : Euc4 => fun j : Fin 5 =>
              αOf E₀ hE₀ (e.symm z).1 (EuclideanSpace.single j (1 : ℝ))) y :=
            contDiffAt_pi.mpr fun j =>
              (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.contDiffAt.comp y hα_at
          exact toEuc.contDiff.contDiffAt.comp y hpi
        have hpart1 : ContDiffAt ℝ ∞ (fun z : Euc4 =>
            ((FX.frame E₀ hE₀ (e.symm z).1).comp (fderiv ℝ (E₀ ∘ Subtype.val ∘ e.symm) z)).comp π4) y :=
          ((ContinuousLinearMap.compL ℝ (Euc 5) Euc4 (Euc 5)).flip π4).contDiff.contDiffAt.comp y
            (((ContinuousLinearMap.compL ℝ Euc4 (Euc 5) (Euc 5)).isBoundedBilinearMap.contDiff.contDiffAt).comp y
              (hFX_at.prodMk hD_at))
        have hpart2 : ContDiffAt ℝ ∞ (fun z : Euc4 => π1.smulRight (nOf E₀ hE₀ (e.symm z).1)) y :=
          ((ContinuousLinearMap.smulRightL ℝ (Euc 5) (Euc 5)) π1).contDiff.contDiffAt.comp y hn_at
        have hsum_at : ContDiffAt ℝ ∞ (fun z : Euc4 =>
            ((FX.frame E₀ hE₀ (e.symm z).1).comp (fderiv ℝ (E₀ ∘ Subtype.val ∘ e.symm) z)).comp π4 +
              π1.smulRight (nOf E₀ hE₀ (e.symm z).1)) y := hpart1.add hpart2
        have hev : (fun z : Euc4 => frameFn e he (e.symm z)) =ᶠ[𝓝 y]
            fun z => ((FX.frame E₀ hE₀ (e.symm z).1).comp (fderiv ℝ (E₀ ∘ Subtype.val ∘ e.symm) z)).comp π4 +
              π1.smulRight (nOf E₀ hE₀ (e.symm z).1) := by
          filter_upwards [hUe_open.mem_nhds hy_Ue] with z hz
          dsimp only [frameFn]
          rw [hframe_indep e he (chartAt (Euc 5) (e.symm z).1) (IsManifold.chart_mem_maximalAtlas _)
            E₀ hE₀ (e.symm z) (e.map_target hz.1) (mem_chart_source (Euc 5) _) hz.2]
          dsimp only [frameWith]
          rw [e.right_inv hz.1]
        exact (hsum_at.congr_of_eventuallyEq hev).contDiffWithinAt
      bijective_frame := fun e he p hpe => by
        let E₀ := chartAt (Euc 5) p.1
        have hE₀ : E₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X := IsManifold.chart_mem_maximalAtlas p.1
        have hpE : p.1 ∈ E₀.source := mem_chart_source (Euc 5) p.1
        have hinj : Function.Injective (frameFn e he p).toLinearMap := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          have hv' : FX.frame E₀ hE₀ p.1 (fderiv ℝ (E₀ ∘ Subtype.val ∘ e.symm) (e p) (π4 v)) +
              (π1 v) • nOf E₀ hE₀ p.1 = 0 := by
            simpa [frameFn, frameWith] using hv
          have hL := congrArg (αOf E₀ hE₀ p.1) hv'
          have hα_tan : αOf E₀ hE₀ p.1
              (FX.frame E₀ hE₀ p.1 (fderiv ℝ (E₀ ∘ Subtype.val ∘ e.symm) (e p) (π4 v))) = 0 := by
            dsimp only [αOf]
            have hinv := DFunLike.congr_fun (mlp_clmInv_comp_self (FX.bijective_frame E₀ hE₀ p.1 hpE))
              (fderiv ℝ (E₀ ∘ Subtype.val ∘ e.symm) (e p) (π4 v))
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv ⊢
            rw [hinv]
            exact hdg_tangent e he E₀ hE₀ p (π4 v) hpe hpE
          rw [map_add, map_smul, smul_eq_mul, map_zero, hα_tan, zero_add, hn_pairing] at hL
          have hpos := hn_pos E₀ hE₀ p hpE
          have ht0 : π1 v = 0 := (mul_eq_zero.mp hL).resolve_right hpos.ne'
          rw [ht0, zero_smul, add_zero] at hv'
          have hD0 : fderiv ℝ (E₀ ∘ Subtype.val ∘ e.symm) (e p) (π4 v) = 0 :=
            (FX.bijective_frame E₀ hE₀ p.1 hpE).1 (hv'.trans (map_zero _).symm)
          have hu0 : π4 v = 0 :=
            mlp_regularLevel_val_fderiv_injective hg hreg he hE₀ hpe hpE (hD0.trans (map_zero _).symm)
          have hpair : euc4ProdRealIsoEuc5.symm v = 0 := Prod.ext hu0 ht0
          simpa [map_zero] using congrArg euc4ProdRealIsoEuc5 hpair
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      compat := fun e₁ he₁ e₂ he₂ p hp => by
        let E₀ := chartAt (Euc 5) p.1
        have hE₀ : E₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X := IsManifold.chart_mem_maximalAtlas p.1
        have hpE : p.1 ∈ E₀.source := mem_chart_source (Euc 5) p.1
        have hD_comp : (fderiv ℝ (E₀ ∘ Subtype.val ∘ e₂.symm) (e₂ p)).comp
            (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)) =
            fderiv ℝ (E₀ ∘ Subtype.val ∘ e₁.symm) (e₁ p) := by
          have hD2_cd : ContDiffAt ℝ ∞ (E₀ ∘ Subtype.val ∘ e₂.symm) (e₂ p) := by
            have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (E₀ ∘ Subtype.val ∘ e₂.symm) (e₂ p) :=
              ((contMDiffOn_of_mem_maximalAtlas hE₀).contMDiffAt
                (E₀.open_source.mem_nhds (by simp only [Function.comp_apply, e₂.left_inv hp.2]; exact hpE))).comp (e₂ p)
                ((hval_sm (e₂.symm (e₂ p))).comp (e₂ p)
                  ((contMDiffOn_symm_of_mem_maximalAtlas he₂).contMDiffAt
                    (e₂.open_target.mem_nhds (e₂.map_source hp.2))))
            exact contMDiffAt_iff_contDiffAt.mp hmd
          have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
            e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
          have hmem : e₁ p ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source :=
            ⟨e₁.map_source hp.1, by simpa [Set.mem_preimage, e₁.left_inv hp.1] using hp.2⟩
          have hev : (E₀ ∘ Subtype.val ∘ e₁.symm) =ᶠ[𝓝 (e₁ p)]
              (E₀ ∘ Subtype.val ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm) := by
            filter_upwards [hopen.mem_nhds hmem] with z hz
            simp only [Function.comp_apply, e₂.left_inv hz.2]
          have h1 : HasFDerivAt (E₀ ∘ Subtype.val ∘ e₂.symm)
              (fderiv ℝ (E₀ ∘ Subtype.val ∘ e₂.symm) (e₂ p)) ((e₂ ∘ e₁.symm) (e₁ p)) := by
            simpa [Function.comp_apply, e₁.left_inv hp.1] using (hD2_cd.differentiableAt (by simp)).hasFDerivAt
          have h2 := ((mlp_trans_contDiffAt he₁ he₂ hp.1 hp.2).differentiableAt (by simp)).hasFDerivAt
          exact (((h1.comp (e₁ p) h2).congr_of_eventuallyEq hev).fderiv).symm
        apply ContinuousLinearMap.ext
        intro v
        have hπ4 : π4 (block41CLM (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)) v) =
            fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p) (π4 v) := by
          ext i
          fin_cases i <;> rfl
        have hπ1 : π1 (block41CLM (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)) v) = π1 v := rfl
        change FX.frame E₀ hE₀ p.1
            (fderiv ℝ (E₀ ∘ Subtype.val ∘ e₂.symm) (e₂ p)
              (π4 (block41CLM (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)) v))) +
            (π1 (block41CLM (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)) v)) • nOf E₀ hE₀ p.1 =
          FX.frame E₀ hE₀ p.1 (fderiv ℝ (E₀ ∘ Subtype.val ∘ e₁.symm) (e₁ p) (π4 v)) +
            (π1 v) • nOf E₀ hE₀ p.1
        rw [hπ4, hπ1, ← ContinuousLinearMap.comp_apply (fderiv ℝ (E₀ ∘ Subtype.val ∘ e₂.symm) (e₂ p)),
          hD_comp] }

/-- **Every Regular Level Set of a Smoothly Parallelizable 5-Manifold Is Stably Parallelizable**. -/
theorem isSmoothStablyParallelizable4D_of_smoothTangentFrame5D_regularLevel
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    (FX : SmoothTangentFrame 5 X)
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x) :
    letI : ChartedSpace Euc4 {x : X // g x = c} := regularLevelChartedSpace hg hreg
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c} :=
      (regular_level_is_smooth_4manifold hg hreg).1
    IsSmoothStablyParallelizable4D {x : X // g x = c} :=
  ⟨smoothStableFrame5D_of_smoothTangentFrame5D_regularLevel FX hg hreg⟩

/-- **AUDIT #3 `N6` CLOSURE (`isSmoothStablyParallelizable4D_regularLevel_cappedInterior`)**:
For ANY smooth, metrizable, second-countable, locally compact, **contractible** 4-manifold `P`,
ANY open `U ⊆ P`, ANY `C^∞` function `g : CappedInterior U → ℝ`, and ANY regular value `c : ℝ`,
the smooth 4-manifold `{w : CappedInterior U // g w = c}` (with `regularLevelChartedSpace hg hreg`)
is unconditionally **smoothly stably parallelizable** (`IsSmoothStablyParallelizable4D`)! -/
theorem isSmoothStablyParallelizable4D_regularLevel_cappedInterior
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {g : CappedInterior U → ℝ}
    (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ w : CappedInterior U, g w = c → ¬ IsCriticalPt 5 g w) :
    letI : ChartedSpace Euc4 {w : CappedInterior U // g w = c} :=
      regularLevelChartedSpace hg hreg
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // g w = c} :=
      (regular_level_is_smooth_4manifold hg hreg).1
    IsSmoothStablyParallelizable4D {w : CappedInterior U // g w = c} := by
  obtain ⟨FP⟩ := exists_smoothTangentFrame_of_contractible (m := 4) (M := P)
  exact isSmoothStablyParallelizable4D_of_smoothTangentFrame5D_regularLevel
    (smoothTangentFrame_cappedInterior_of_base U FP) hg hreg

/-- **Direct `CappedCylinder U` Regular-Level Specialization (`BKKPR20MiddleLevel5D` at `c = 5 / 2`)**:
Discharges Audit #3 `N6` directly for `{w : CappedInterior U // F w.1 = c}`! -/
theorem isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {F : CappedCylinder U → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F ∘ Subtype.val : CappedInterior U → ℝ))
    {c : ℝ} (hreg : ∀ w : CappedInterior U, F w.1 = c → ¬ IsCriticalPt 5 (F ∘ Subtype.val) w) :
    letI : ChartedSpace Euc4 {w : CappedInterior U // F w.1 = c} :=
      regularLevelChartedSpace (g := F ∘ Subtype.val) hF hreg
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // F w.1 = c} :=
      (regular_level_is_smooth_4manifold (g := F ∘ Subtype.val) hF hreg).1
    IsSmoothStablyParallelizable4D {w : CappedInterior U // F w.1 = c} :=
  isSmoothStablyParallelizable4D_regularLevel_cappedInterior (g := F ∘ Subtype.val) hF hreg

end RegularLevelStableParallelizability

#print axioms exists_continuousTangentFrame_of_contractible
#print axioms exists_smoothTangentFrame_of_contractible
#print axioms isSmoothStablyParallelizable4D_regularLevel_cappedCylinder

end Poincare4DModern.Outer
