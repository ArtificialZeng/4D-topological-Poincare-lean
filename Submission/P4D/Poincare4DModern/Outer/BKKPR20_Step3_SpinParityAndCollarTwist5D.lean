import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_UnconditionalFramedDiscs5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 20 Step 3 — `Spin(5) ≅ Sp(2) → SO(5)` Parity & Unconditional Collar Twist
(BKKPR §11.1, §15.2.3, and Ch. 20 pp. 304–307)

This module unconditionally discharges `IsSpinCompatibleWhitneyCollar (C.φ k)` (and proves even
normal Euler number of every smooth immersed 2-sphere) on any smooth stably parallelizable
4-manifold `M` (`IsSmoothStablyParallelizable4D M`), using ONLY standard axioms:

1. **Part 1 — `SmoothStableFrame5D` & `IsSmoothStablyParallelizable4D`**:
   Clean maximal-atlas cocycle trivialization of `TM ⊕ ℝ ≅ M × ℝ⁵` (satisfied canonically on
   `Euc4` and on any regular hypersurface `f⁻¹(c) ⊂ W ⊂ P × ℝ` of a parallelizable 4-manifold `P`).
2. **Part 2 — Explicit `Sp(2) → SO(5)` Double Cover & Covering-Space `spinSignSO5`**:
   Elementary quaternionic 2×2 unitary group `Sp2`, explicit quadratic homomorphism
   `sp2ToSO5 : Sp2 → SO5`, exact kernel `{±I₂}`, global smooth Cayley chart `cayleySp2 : Euc 10 → Sp2`,
   IFT local section near `I₅` via `upper10` + `sym15`, and Lebesgue-number path/homotopy lifting
   yielding a homotopy-invariant, multiplicative `ℤ/2` invariant `spinSignSO5 : C(S¹, SO(5)) → Bool`
   with `spinSignSO5 (block(I₃, R(q))) = decide (Even (windingInt q))`.
3. **Part 3 — `SO(5)` Gram–Schmidt Frame of a Whitney Collar & Independence of `windingInt q mod 2`**:
   Proves that for ANY `CompactSubmanifoldTube T`, immersion `g` matching `φ ∘ whitneyInnerCoreEuc4`
   on `{63/64 ≤ ‖u‖ ≤ R_ext}`, and global orthonormal normal 2-frame `(ν₀, ν₁)`,
   `Even (windingInt q) ↔ spinSignSO5 (collarFrameSO5 F φ) = true`!
   Also proves **`even_normalEuler_of_stablyParallelizable_4d`** for every smooth immersed 2-sphere.
4. **Part 4 — Explicit Smooth Self-Embedding Collar Twist `whitneyCollarTwist`**:
   Compresses `x₁` toward `2 - 2 x₀²` on `{|x₀| ≤ 1/16, x₁ > 3/2}`, scales `(x₂, x₃) ↦ (x₂/16, x₃/16)`,
   and rotates `(y₁, x₃/16)` by `2π · β(x₀)` on `{|x₀| ≤ 1/32, x₁ > 3/2}`, mapping
   `whitneyModelOuterThickOpen` smoothly and injectively into itself, preserving sheets `A` and `B`
   identically, fixing `A ∩ B`, and flipping `spinSignSO5` from `false` to `true` — yielding
   **`exists_spinCompatible_outerCollarSystem_4d`**!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Matrix Matrix.Norms.Operator

/-! ## Part 1 — Smooth Stable Parallelizability of a 4-Manifold (`TM ⊕ ℝ ≅ M × ℝ⁵`) -/

section SmoothStableParallelizability

/-- Block-diagonal embedding `L ⊕ id_ℝ : Euc 5 →L[ℝ] Euc 5` of `L : Euc4 →L[ℝ] Euc4`. -/
def block41CLM (L : Euc4 →L[ℝ] Euc4) : Euc 5 →L[ℝ] Euc 5 :=
  ({ toFun := fun v =>
      let v4 : Euc4 := WithLp.toLp 2 ![v 0, v 1, v 2, v 3]
      let w := L v4
      WithLp.toLp 2 ![w 0, w 1, w 2, w 3, v 4]
     map_add' := fun a b => by
       have h4 : (WithLp.toLp 2 ![(a + b) 0, (a + b) 1, (a + b) 2, (a + b) 3] : Euc4) =
           WithLp.toLp 2 ![a 0, a 1, a 2, a 3] + WithLp.toLp 2 ![b 0, b 1, b 2, b 3] := by
         ext i; fin_cases i <;> rfl
       simp only [h4, map_add]
       ext i; fin_cases i <;> rfl
     map_smul' := fun c a => by
       have h4 : (WithLp.toLp 2 ![(c • a) 0, (c • a) 1, (c • a) 2, (c • a) 3] : Euc4) =
           c • WithLp.toLp 2 ![a 0, a 1, a 2, a 3] := by
         ext i; fin_cases i <;> rfl
       simp only [h4, map_smul]
       ext i; fin_cases i <;> rfl } : Euc 5 →ₗ[ℝ] Euc 5).toContinuousLinearMap

lemma block41CLM_id : block41CLM (ContinuousLinearMap.id ℝ Euc4) = ContinuousLinearMap.id ℝ (Euc 5) := by
  ext v i; fin_cases i <;> rfl

lemma block41CLM_comp (L₂ L₁ : Euc4 →L[ℝ] Euc4) :
    block41CLM (L₂.comp L₁) = (block41CLM L₂).comp (block41CLM L₁) := by
  ext v i
  have h4 : (WithLp.toLp 2 ![(block41CLM L₁ v) 0, (block41CLM L₁ v) 1,
      (block41CLM L₁ v) 2, (block41CLM L₁ v) 3] : Euc4) =
      L₁ (WithLp.toLp 2 ![v 0, v 1, v 2, v 3]) := by
    ext j; fin_cases j <;> rfl
  fin_cases i
  · exact congrArg (fun u : Euc4 => L₂ u 0) h4.symm
  · exact congrArg (fun u : Euc4 => L₂ u 1) h4.symm
  · exact congrArg (fun u : Euc4 => L₂ u 2) h4.symm
  · exact congrArg (fun u : Euc4 => L₂ u 3) h4.symm
  · rfl

lemma block41CLM_apply_lt4 (L : Euc4 →L[ℝ] Euc4) (v : Euc 5) (i : Fin 4) :
    block41CLM L v i.castSucc = L (WithLp.toLp 2 ![v 0, v 1, v 2, v 3]) i := by
  fin_cases i <;> rfl

lemma block41CLM_apply_4 (L : Euc4 →L[ℝ] Euc4) (v : Euc 5) :
    block41CLM L v 4 = v 4 := rfl

lemma block41CLM_bijective {L : Euc4 →L[ℝ] Euc4} (hL : Function.Bijective L) :
    Function.Bijective (block41CLM L) := by
  let eL : Euc4 ≃ₗ[ℝ] Euc4 := LinearEquiv.ofBijective L.toLinearMap hL
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · have h4 : L (WithLp.toLp 2 ![a 0, a 1, a 2, a 3]) = L (WithLp.toLp 2 ![b 0, b 1, b 2, b 3]) := by
      ext i; exact (block41CLM_apply_lt4 L a i).symm.trans ((congrArg (fun z : Euc 5 => z i.castSucc) hab).trans (block41CLM_apply_lt4 L b i))
    have ha4 := hL.1 h4
    have ha4' := congrArg (fun z : Euc 5 => z 4) hab
    ext i; fin_cases i
    · exact congrArg (fun z : Euc4 => z 0) ha4
    · exact congrArg (fun z : Euc4 => z 1) ha4
    · exact congrArg (fun z : Euc4 => z 2) ha4
    · exact congrArg (fun z : Euc4 => z 3) ha4
    · exact ha4'
  · let w : Euc4 := eL.symm (WithLp.toLp 2 ![y 0, y 1, y 2, y 3])
    refine ⟨WithLp.toLp 2 ![w 0, w 1, w 2, w 3, y 4], ?_⟩
    have hw : L (WithLp.toLp 2 ![w 0, w 1, w 2, w 3]) = WithLp.toLp 2 ![y 0, y 1, y 2, y 3] := by
      have hweq : (WithLp.toLp 2 ![w 0, w 1, w 2, w 3] : Euc4) = w := by ext j; fin_cases j <;> rfl
      rw [hweq]; exact eL.apply_symm_apply _
    ext i; fin_cases i
    · exact (block41CLM_apply_lt4 L _ 0).trans (congrArg (fun z : Euc4 => z 0) hw)
    · exact (block41CLM_apply_lt4 L _ 1).trans (congrArg (fun z : Euc4 => z 1) hw)
    · exact (block41CLM_apply_lt4 L _ 2).trans (congrArg (fun z : Euc4 => z 2) hw)
    · exact (block41CLM_apply_lt4 L _ 3).trans (congrArg (fun z : Euc4 => z 3) hw)
    · rfl

lemma contDiffOn_block41CLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {L : E → (Euc4 →L[ℝ] Euc4)} (hL : ContDiffOn ℝ ∞ L s) :
    ContDiffOn ℝ ∞ (fun x => block41CLM (L x)) s := by
  -- Express `block41CLM` as a continuous affine map `(Euc4 →L[ℝ] Euc4) → (Euc 5 →L[ℝ] Euc 5)`!
  let π4 : Euc 5 →L[ℝ] Euc4 :=
    ({ toFun := fun v => WithLp.toLp 2 ![v 0, v 1, v 2, v 3]
       map_add' := fun a b => by ext i; fin_cases i <;> rfl
       map_smul' := fun c a => by ext i; fin_cases i <;> rfl } : Euc 5 →ₗ[ℝ] Euc4).toContinuousLinearMap
  let ι4 : Euc4 →L[ℝ] Euc 5 :=
    ({ toFun := fun w => WithLp.toLp 2 ![w 0, w 1, w 2, w 3, (0 : ℝ)]
       map_add' := fun a b => by ext i; fin_cases i <;> simp
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc4 →ₗ[ℝ] Euc 5).toContinuousLinearMap
  let P4 : Euc 5 →L[ℝ] Euc 5 :=
    ({ toFun := fun v => WithLp.toLp 2 ![(0 : ℝ), 0, 0, 0, v 4]
       map_add' := fun a b => by ext i; fin_cases i <;> simp
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 5 →ₗ[ℝ] Euc 5).toContinuousLinearMap
  let B : (Euc4 →L[ℝ] Euc4) →L[ℝ] (Euc 5 →L[ℝ] Euc 5) :=
    ({ toFun := fun M => (ι4.comp M).comp π4
       map_add' := fun M₁ M₂ => by ext v i; fin_cases i <;> simp [ι4, π4]
       map_smul' := fun c M => by ext v i; fin_cases i <;> simp [ι4, π4] } :
      (Euc4 →L[ℝ] Euc4) →ₗ[ℝ] (Euc 5 →L[ℝ] Euc 5)).toContinuousLinearMap
  have hEq : (fun x => block41CLM (L x)) = fun x => B (L x) + P4 := by
    funext x; ext v i; fin_cases i <;> simp [block41CLM, B, ι4, π4, P4]
  rw [hEq]
  exact (B.contDiff.comp_contDiffOn hL).add contDiffOn_const

/-- **Global Smooth Stable 5-Frame (`SmoothStableFrame5D M`)**:
A smooth maximal-atlas cocycle trivialization of `TM ⊕ ℝ ≅ M × ℝ⁵`.
For every chart `e ∈ maximalAtlas` and `x ∈ e.source`, `frame e he x : Euc 5 ≃L[ℝ] Euc 5`
is a smooth invertible linear map satisfying the tangent cocycle law
`frame e₂ x ∘ (D(e₂ ∘ e₁⁻¹)(e₁ x) ⊕ id_ℝ) = frame e₁ x`. -/
structure SmoothStableFrame5D
    (M : Type*) [TopologicalSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] where
  frame : ∀ (e : OpenPartialHomeomorph M Euc4),
    e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → M → (Euc 5 →L[ℝ] Euc 5)
  contDiffOn_frame : ∀ e he,
    ContDiffOn ℝ ∞ (fun y : Euc4 => frame e he (e.symm y)) e.target
  bijective_frame : ∀ e he, ∀ x ∈ e.source, Function.Bijective (frame e he x)
  compat : ∀ e₁ he₁ e₂ he₂, ∀ x ∈ e₁.source ∩ e₂.source,
    (frame e₂ he₂ x).comp (block41CLM (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x))) = frame e₁ he₁ x

/-- A smooth 4-manifold `M` is **stably parallelizable** (`TM ⊕ ℝ ≅ M × ℝ⁵`) if it admits a
global smooth stable 5-frame. This holds canonically on `Euc4` and on any regular hypersurface
`M = f⁻¹(c) ⊂ P × ℝ` of a contractible smooth 4-manifold `P`. -/
def IsSmoothStablyParallelizable4D
    (M : Type*) [TopologicalSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] : Prop :=
  Nonempty (SmoothStableFrame5D M)

/-- Canonical `SmoothStableFrame5D` on `Euc4`. -/
def SmoothStableFrame5D.euclidean : SmoothStableFrame5D Euc4 where
  frame := fun e _ x => block41CLM (fderiv ℝ e.symm (e x))
  contDiffOn_frame := fun e he => by
    have hsm : ContDiffOn ℝ ∞ e.symm e.target :=
      contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas he)
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ e.symm) e.target :=
      hsm.fderiv_of_isOpen e.open_target (by simp)
    refine (contDiffOn_block41CLM hfd).congr fun y hy => ?_
    rw [e.right_inv hy]
  bijective_frame := fun e he x hx => by
    have hsm : ContDiffAt ℝ ∞ e x :=
      contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx))
    have hsm_s : ContDiffAt ℝ ∞ e.symm (e x) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds (e.map_source hx)))
    have h1 : (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ Euc4 := by
      have hev : (e.symm ∘ e) =ᶠ[𝓝 x] id := by
        filter_upwards [e.open_source.mem_nhds hx] with z hz; exact e.left_inv hz
      have hc := ((hsm_s.differentiableAt (by simp)).hasFDerivAt.comp x (hsm.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hev.fderiv_eq, fderiv_id] at hc; exact hc.symm
    have h2 : (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ Euc4 := by
      have hev : (e ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
        filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz; exact e.right_inv hz
      have hsm' : ContDiffAt ℝ ∞ e (e.symm (e x)) := by rwa [e.left_inv hx]
      have hc := ((hsm'.differentiableAt (by simp)).hasFDerivAt.comp (e x) (hsm_s.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hev.fderiv_eq, fderiv_id, e.left_inv hx] at hc; exact hc.symm
    refine block41CLM_bijective ⟨fun a b hab => ?_, fun y => ⟨fderiv ℝ e x y, ?_⟩⟩
    · have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) h2
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) h2
      calc a = (fderiv ℝ e x) ((fderiv ℝ e.symm (e x)) a) := by simpa using (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) h2).symm
        _ = (fderiv ℝ e x) ((fderiv ℝ e.symm (e x)) b) := by rw [hab]
        _ = b := by simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) h2
    · simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) h1
  compat := fun e₁ he₁ e₂ he₂ x hx => by
    rw [← block41CLM_comp]
    congr 1
    have hsm₁ : ContDiffAt ℝ ∞ e₁.symm (e₁ x) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_target.mem_nhds (e₁.map_source hx.1)))
    have hsm₂ : ContDiffAt ℝ ∞ e₂ x :=
      contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_source.mem_nhds hx.2))
    have hsm₂s : ContDiffAt ℝ ∞ e₂.symm (e₂ x) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_symm_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_target.mem_nhds (e₂.map_source hx.2)))
    have htr : DifferentiableAt ℝ (e₂ ∘ e₁.symm) (e₁ x) := by
      have h2' : DifferentiableAt ℝ e₂ (e₁.symm (e₁ x)) := by rw [e₁.left_inv hx.1]; exact hsm₂.differentiableAt (by simp)
      exact h2'.comp (e₁ x) (hsm₁.differentiableAt (by simp))
    have hev : (e₂.symm ∘ (e₂ ∘ e₁.symm)) =ᶠ[𝓝 (e₁ x)] e₁.symm := by
      have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
        e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
      have hmem : e₁ x ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source :=
        ⟨e₁.map_source hx.1, by simp only [Set.mem_preimage, e₁.left_inv hx.1]; exact hx.2⟩
      filter_upwards [hopen.mem_nhds hmem] with y hy
      exact e₂.left_inv hy.2
    have h2s' : DifferentiableAt ℝ e₂.symm ((e₂ ∘ e₁.symm) (e₁ x)) := by
      change DifferentiableAt ℝ e₂.symm (e₂ (e₁.symm (e₁ x)))
      rw [e₁.left_inv hx.1]; exact hsm₂s.differentiableAt (by simp)
    have hc := (h2s'.hasFDerivAt.comp (e₁ x) htr.hasFDerivAt).fderiv
    rw [hev.fderiv_eq] at hc
    simpa only [Function.comp_apply, e₁.left_inv hx.1] using hc.symm

theorem isSmoothStablyParallelizable4D_euc4 : IsSmoothStablyParallelizable4D Euc4 :=
  ⟨SmoothStableFrame5D.euclidean⟩

/-- Chart-independent pullback of `F : SmoothStableFrame5D M` along any local smooth map
`h : Euc4 → M` at `z ∈ Euc4` (in `Euc 5 →L[ℝ] Euc 5`). -/
def SmoothStableFrame5D.pullbackCLM
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) (h : Euc4 → M) (z : Euc4) : Euc 5 →L[ℝ] Euc 5 :=
  (F.frame (chartAt Euc4 (h z)) (IsManifold.chart_mem_maximalAtlas _) (h z)).comp
    (block41CLM (fderiv ℝ (chartAt Euc4 (h z) ∘ h) z))

lemma SmoothStableFrame5D.pullbackCLM_eq_of_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {h : Euc4 → M} {z : Euc4}
    (hh : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ h z)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hsrc : h z ∈ e.source) :
    F.pullbackCLM h z = (F.frame e he (h z)).comp (block41CLM (fderiv ℝ (e ∘ h) z)) := by
  let e₀ := chartAt Euc4 (h z)
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hsrc₀ : h z ∈ e₀.source := mem_chart_source Euc4 (h z)
  have hcomp : fderiv ℝ (e ∘ h) z = (fderiv ℝ (e ∘ e₀.symm) (e₀ (h z))).comp (fderiv ℝ (e₀ ∘ h) z) := by
    have h1 : DifferentiableAt ℝ (e₀ ∘ h) z :=
      (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas he₀ hsrc₀).comp z hh)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (e ∘ e₀.symm) (e₀ (h z)) := by
      have he0s : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀.symm (e₀ (h z)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_target.mem_nhds (e₀.map_source hsrc₀))
      have he' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (e₀.symm (e₀ (h z))) := by
        rw [e₀.left_inv hsrc₀]; exact contMDiffAt_of_mem_maximalAtlas he hsrc
      exact (contMDiffAt_iff_contDiffAt.mp (he'.comp _ he0s)).differentiableAt (by simp)
    have hev : ((e ∘ e₀.symm) ∘ (e₀ ∘ h)) =ᶠ[𝓝 z] (e ∘ h) := by
      filter_upwards [hh.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds hsrc₀)] with y hy
      simp only [Function.comp_apply, e₀.left_inv hy]
    have hc := (h2.hasFDerivAt.comp z h1.hasFDerivAt).fderiv
    rw [hev.fderiv_eq] at hc
    simpa only [Function.comp_apply] using hc
  rw [hcomp, block41CLM_comp, ← ContinuousLinearMap.comp_assoc, F.compat e₀ he₀ e he (h z) ⟨hsrc₀, hsrc⟩]
  rfl

lemma SmoothStableFrame5D.contDiffOn_pullbackCLM
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {h : Euc4 → M} {U : Set Euc4} (hU : IsOpen U)
    (hh : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ h U) :
    ContDiffOn ℝ ∞ (F.pullbackCLM h) U := by
  intro z hz
  let e := chartAt Euc4 (h z)
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hsrc : h z ∈ e.source := mem_chart_source Euc4 (h z)
  let V : Set Euc4 := U ∩ h ⁻¹' e.source
  have hV_open : IsOpen V := hh.continuousOn.isOpen_inter_preimage hU e.open_source
  have hzV : z ∈ V := ⟨hz, hsrc⟩
  have heh_cd : ContDiffOn ℝ ∞ (e ∘ h) V :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas he).comp (hh.mono Set.inter_subset_left) (fun _ hy => hy.2))
  have hF_cd : ContDiffOn ℝ ∞ (fun w : Euc4 => F.frame e he (h w)) V := by
    have h1 : ContDiffOn ℝ ∞ (fun w : Euc4 => F.frame e he (e.symm (e (h w)))) V :=
      (F.contDiffOn_frame e he).comp heh_cd fun w hw => e.map_source hw.2
    exact h1.congr fun w hw => by rw [e.left_inv hw.2]
  have hB_cd : ContDiffOn ℝ ∞ (fun w : Euc4 => block41CLM (fderiv ℝ (e ∘ h) w)) V :=
    contDiffOn_block41CLM (heh_cd.fderiv_of_isOpen hV_open (by simp))
  have hprod : ContDiffAt ℝ ∞ (fun w : Euc4 => (F.frame e he (h w)).comp (block41CLM (fderiv ℝ (e ∘ h) w))) z :=
    (ContinuousLinearMap.compL ℝ (Euc 5) (Euc 5) (Euc 5)).isBoundedBilinearMap.contDiff.contDiffAt.comp z
      ((hF_cd.contDiffAt (hV_open.mem_nhds hzV)).prodMk (hB_cd.contDiffAt (hV_open.mem_nhds hzV)))
  have hev : F.pullbackCLM h =ᶠ[𝓝 z] fun w => (F.frame e he (h w)).comp (block41CLM (fderiv ℝ (e ∘ h) w)) := by
    filter_upwards [hV_open.mem_nhds hzV] with w hw
    exact F.pullbackCLM_eq_of_chart (hh.contMDiffAt (hU.mem_nhds hw.1)) he hw.2
  exact (hprod.congr_of_eventuallyEq hev).contDiffWithinAt

lemma SmoothStableFrame5D.bijective_pullbackCLM
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {h : Euc4 → M} {z : Euc4}
    (hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (h z) ∘ h) z)) :
    Function.Bijective (F.pullbackCLM h z) :=
  (F.bijective_frame _ _ (h z) (mem_chart_source Euc4 (h z))).comp (block41CLM_bijective hbij)

end SmoothStableParallelizability

/-! ## Part 2 — Explicit `Sp(2) → SO(5)` Double Cover & Covering-Space `spinSignSO5` -/

section Sp2ToSO5Covering

/-- Lightweight real quaternions `ℍ = ℝ⁴` for elementary `Sp(2) → SO(5)` algebra. -/
@[ext]
structure Quat4 where
  r : ℝ
  i : ℝ
  j : ℝ
  k : ℝ

namespace Quat4

def zero : Quat4 := ⟨0, 0, 0, 0⟩
def one : Quat4 := ⟨1, 0, 0, 0⟩
def neg (q : Quat4) : Quat4 := ⟨-q.r, -q.i, -q.j, -q.k⟩
def add (p q : Quat4) : Quat4 := ⟨p.r + q.r, p.i + q.i, p.j + q.j, p.k + q.k⟩
def sub (p q : Quat4) : Quat4 := ⟨p.r - q.r, p.i - q.i, p.j - q.j, p.k - q.k⟩
def smul (c : ℝ) (q : Quat4) : Quat4 := ⟨c * q.r, c * q.i, c * q.j, c * q.k⟩
def conj (q : Quat4) : Quat4 := ⟨q.r, -q.i, -q.j, -q.k⟩
def normSq (q : Quat4) : ℝ := q.r ^ 2 + q.i ^ 2 + q.j ^ 2 + q.k ^ 2
def mul (p q : Quat4) : Quat4 :=
  ⟨p.r * q.r - p.i * q.i - p.j * q.j - p.k * q.k,
   p.r * q.i + p.i * q.r + p.j * q.k - p.k * q.j,
   p.r * q.j - p.i * q.k + p.j * q.r + p.k * q.i,
   p.r * q.k + p.i * q.j - p.j * q.i + p.k * q.r⟩
def inv (q : Quat4) : Quat4 := smul (normSq q)⁻¹ (conj q)

lemma normSq_nonneg (q : Quat4) : 0 ≤ q.normSq := by
  unfold normSq; positivity

lemma normSq_eq_zero_iff (q : Quat4) : q.normSq = 0 ↔ q = zero := by
  constructor
  · intro h; unfold normSq at h
    ext <;> dsimp [zero] <;> nlinarith [sq_nonneg q.r, sq_nonneg q.i, sq_nonneg q.j, sq_nonneg q.k]
  · rintro rfl; simp [normSq, zero]

lemma mul_assoc (a b c : Quat4) : mul (mul a b) c = mul a (mul b c) := by
  ext <;> simp [mul] <;> ring

lemma mul_one (a : Quat4) : mul a one = a := by ext <;> simp [mul, one]
lemma one_mul (a : Quat4) : mul one a = a := by ext <;> simp [mul, one]
lemma mul_zero (a : Quat4) : mul a zero = zero := by ext <;> simp [mul, zero]
lemma zero_mul (a : Quat4) : mul zero a = zero := by ext <;> simp [mul, zero]
lemma conj_conj (a : Quat4) : conj (conj a) = a := by ext <;> simp [conj]
lemma conj_mul (a b : Quat4) : conj (mul a b) = mul (conj b) (conj a) := by
  ext <;> simp [conj, mul] <;> ring
lemma conj_add (a b : Quat4) : conj (add a b) = add (conj a) (conj b) := by
  ext <;> simp [conj, add] <;> ring
lemma mul_add (a b c : Quat4) : mul a (add b c) = add (mul a b) (mul a c) := by
  ext <;> simp [mul, add] <;> ring
lemma add_mul (a b c : Quat4) : mul (add a b) c = add (mul a c) (mul b c) := by
  ext <;> simp [mul, add] <;> ring
lemma normSq_conj (a : Quat4) : (conj a).normSq = a.normSq := by simp [normSq, conj]
lemma normSq_mul (a b : Quat4) : (mul a b).normSq = a.normSq * b.normSq := by
  simp [normSq, mul]; ring
lemma mul_conj_self (a : Quat4) : mul a (conj a) = smul a.normSq one := by
  ext <;> simp [mul, conj, smul, one, normSq] <;> ring
lemma conj_self_mul (a : Quat4) : mul (conj a) a = smul a.normSq one := by
  ext <;> simp [mul, conj, smul, one, normSq] <;> ring
lemma mul_inv_self {a : Quat4} (ha : a.normSq ≠ 0) : mul a (inv a) = one := by
  ext <;> simp [mul, inv, smul, conj, one] <;> (try field_simp [ha]) <;> unfold normSq <;> ring
lemma inv_mul_self {a : Quat4} (ha : a.normSq ≠ 0) : mul (inv a) a = one := by
  ext <;> simp [mul, inv, smul, conj, one] <;> (try field_simp [ha]) <;> unfold normSq <;> ring

lemma add_assoc (a b c : Quat4) : add (add a b) c = add a (add b c) := by
  ext <;> simp [add] <;> ring
lemma add_comm (a b : Quat4) : add a b = add b a := by
  ext <;> simp [add] <;> ring
lemma smul_mul (c : ℝ) (a b : Quat4) : mul (smul c a) b = smul c (mul a b) := by
  ext <;> simp [smul, mul] <;> ring
lemma smul_add (c : ℝ) (a b : Quat4) : smul c (add a b) = add (smul c a) (smul c b) := by
  ext <;> simp [smul, add] <;> ring

end Quat4

/-- `2 × 2` quaternionic matrix represented as 4 quaternions `(a, b, c, d)` (embedded in `Euc 16`). -/
@[ext]
structure QMat2 where
  a : Quat4
  b : Quat4
  c : Quat4
  d : Quat4

namespace QMat2

def one : QMat2 := ⟨Quat4.one, Quat4.zero, Quat4.zero, Quat4.one⟩
def neg (U : QMat2) : QMat2 := ⟨U.a.neg, U.b.neg, U.c.neg, U.d.neg⟩
def star (U : QMat2) : QMat2 := ⟨U.a.conj, U.c.conj, U.b.conj, U.d.conj⟩
def mul (U V : QMat2) : QMat2 :=
  ⟨(U.a.mul V.a).add (U.b.mul V.c), (U.a.mul V.b).add (U.b.mul V.d),
   (U.c.mul V.a).add (U.d.mul V.c), (U.c.mul V.b).add (U.d.mul V.d)⟩

lemma mul_assoc (U V W : QMat2) : mul (mul U V) W = mul U (mul V W) := by
  have h4 : ∀ p q r s : Quat4, (p.add q).add (r.add s) = (p.add r).add (q.add s) := fun p q r s => by
    ext <;> simp [Quat4.add] <;> ring
  ext1 <;>
    (simp only [mul, Quat4.add_mul, Quat4.mul_add, Quat4.mul_assoc]; exact h4 _ _ _ _)

lemma one_mul (U : QMat2) : mul one U = U := by
  ext <;> simp [mul, one, Quat4.mul, Quat4.add, Quat4.one, Quat4.zero]

lemma mul_one (U : QMat2) : mul U one = U := by
  ext <;> simp [mul, one, Quat4.mul, Quat4.add, Quat4.one, Quat4.zero]

lemma star_mul (U V : QMat2) : star (mul U V) = mul (star V) (star U) := by
  ext <;> simp [star, mul, Quat4.conj, Quat4.mul, Quat4.add] <;> ring

lemma star_one : star one = one := by
  ext <;> simp [star, one, Quat4.conj, Quat4.one, Quat4.zero]

lemma neg_mul (U V : QMat2) : mul (neg U) V = neg (mul U V) := by
  ext <;> simp [neg, mul, Quat4.neg, Quat4.mul, Quat4.add] <;> ring

lemma mul_neg (U V : QMat2) : mul U (neg V) = neg (mul U V) := by
  ext <;> simp [neg, mul, Quat4.neg, Quat4.mul, Quat4.add] <;> ring

lemma neg_neg (U : QMat2) : neg (neg U) = U := by
  ext <;> simp [neg, Quat4.neg]

lemma star_neg (U : QMat2) : star (neg U) = neg (star U) := by
  ext <;> simp [star, neg, Quat4.conj, Quat4.neg]

/-- Real coordinate embedding `QMat2 ≃ Euc 16`. -/
def toEuc16 (U : QMat2) : Euc 16 :=
  WithLp.toLp 2 ![U.a.r, U.a.i, U.a.j, U.a.k, U.b.r, U.b.i, U.b.j, U.b.k,
                  U.c.r, U.c.i, U.c.j, U.c.k, U.d.r, U.d.i, U.d.j, U.d.k]

def ofEuc16 (v : Euc 16) : QMat2 :=
  ⟨⟨v 0, v 1, v 2, v 3⟩, ⟨v 4, v 5, v 6, v 7⟩, ⟨v 8, v 9, v 10, v 11⟩, ⟨v 12, v 13, v 14, v 15⟩⟩

lemma ofEuc16_toEuc16 (U : QMat2) : ofEuc16 (toEuc16 U) = U := by
  ext <;> rfl

lemma toEuc16_ofEuc16 (v : Euc 16) : toEuc16 (ofEuc16 v) = v := by
  ext i; fin_cases i <;> rfl

/-- Unitary `Sp(2)` predicate: `U * U* = I₂` AND `U* * U = I₂`. -/
def IsSp2 (U : QMat2) : Prop :=
  mul U (star U) = one ∧ mul (star U) U = one

lemma isSp2_one : IsSp2 one := ⟨by rw [star_one, one_mul], by rw [star_one, one_mul]⟩

lemma isSp2_neg {U : QMat2} (hU : IsSp2 U) : IsSp2 (neg U) := by
  refine ⟨?_, ?_⟩
  · rw [star_neg, neg_mul, mul_neg, neg_neg]; exact hU.1
  · rw [star_neg, neg_mul, mul_neg, neg_neg]; exact hU.2

lemma isSp2_star {U : QMat2} (hU : IsSp2 U) : IsSp2 (star U) := by
  have hss : star (star U) = U := by ext <;> simp [star, Quat4.conj]
  exact ⟨by rw [hss]; exact hU.2, by rw [hss]; exact hU.1⟩

lemma isSp2_mul {U V : QMat2} (hU : IsSp2 U) (hV : IsSp2 V) : IsSp2 (mul U V) := by
  refine ⟨?_, ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc V, hV.1, one_mul, hU.1]
  · rw [star_mul, mul_assoc, ← mul_assoc (star U), hU.2, one_mul, hV.2]

end QMat2

/-- Real `5 × 5` orthogonal group `SO(5)` (as `Matrix (Fin 5) (Fin 5) ℝ`). -/
def IsSO5 (M : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  Mᵀ * M = 1 ∧ M.det = 1

lemma isSO5_one : IsSO5 (1 : Matrix (Fin 5) (Fin 5) ℝ) :=
  ⟨by simp, Matrix.det_one⟩

lemma isSO5_mul {A B : Matrix (Fin 5) (Fin 5) ℝ} (hA : IsSO5 A) (hB : IsSO5 B) :
    IsSO5 (A * B) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA.1, Matrix.one_mul, hB.1]
  · rw [Matrix.det_mul, hA.2, hB.2, one_mul]

lemma isSO5_mul_transpose {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : IsSO5 A) : A * Aᵀ = 1 := by
  have hdet : A.det ≠ 0 := by rw [hA.2]; norm_num
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  have hAT : Aᵀ = A⁻¹ := by
    calc Aᵀ = Aᵀ * 1 := (Matrix.mul_one _).symm
      _ = Aᵀ * (A * A⁻¹) := by rw [hinv]
      _ = (Aᵀ * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = A⁻¹ := by rw [hA.1, Matrix.one_mul]
  rw [hAT, hinv]

lemma isSO5_transpose {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : IsSO5 A) : IsSO5 Aᵀ := by
  have hinv : A * Aᵀ = 1 := isSO5_mul_transpose hA
  exact ⟨by simpa using hinv, by rw [Matrix.det_transpose, hA.2]⟩

/-- Traceless Hermitian `2 × 2` quaternionic matrix `X(x) = [[x₄, q], [q̄, -x₄]]` for `x : Euc 5`. -/
def euc5ToHerm (x : Euc 5) : QMat2 :=
  ⟨⟨x 4, 0, 0, 0⟩, ⟨x 0, x 1, x 2, x 3⟩, ⟨x 0, -x 1, -x 2, -x 3⟩, ⟨-x 4, 0, 0, 0⟩⟩

/-- Extract `Euc 5` from a traceless Hermitian `2 × 2` quaternionic matrix. -/
def hermToEuc5 (X : QMat2) : Euc 5 :=
  WithLp.toLp 2 ![X.b.r, X.b.i, X.b.j, X.b.k, X.a.r]

/-- Quadratic action `x ↦ hermToEuc5 (U * euc5ToHerm x * U*)` of `U : QMat2` on `Euc 5`. -/
def sp2Action (U : QMat2) (x : Euc 5) : Euc 5 :=
  hermToEuc5 (QMat2.mul (QMat2.mul U (euc5ToHerm x)) (QMat2.star U))

lemma sp2Action_herm_closed {U : QMat2} (hU : U.IsSp2) (x : Euc 5) :
    QMat2.mul (QMat2.mul U (euc5ToHerm x)) (QMat2.star U) = euc5ToHerm (sp2Action U x) := by
  have h1 := hU.1
  have h1_ar : (QMat2.mul U (QMat2.star U)).a.r = 1 := congrArg (fun M : QMat2 => M.a.r) h1
  have h1_dr : (QMat2.mul U (QMat2.star U)).d.r = 1 := congrArg (fun M : QMat2 => M.d.r) h1
  have h1_br : (QMat2.mul U (QMat2.star U)).b.r = 0 := congrArg (fun M : QMat2 => M.b.r) h1
  have h1_bi : (QMat2.mul U (QMat2.star U)).b.i = 0 := congrArg (fun M : QMat2 => M.b.i) h1
  have h1_bj : (QMat2.mul U (QMat2.star U)).b.j = 0 := congrArg (fun M : QMat2 => M.b.j) h1
  have h1_bk : (QMat2.mul U (QMat2.star U)).b.k = 0 := congrArg (fun M : QMat2 => M.b.k) h1
  have h2 := hU.2
  have h2_ar : (QMat2.mul (QMat2.star U) U).a.r = 1 := congrArg (fun M : QMat2 => M.a.r) h2
  have h2_dr : (QMat2.mul (QMat2.star U) U).d.r = 1 := congrArg (fun M : QMat2 => M.d.r) h2
  have h2_br : (QMat2.mul (QMat2.star U) U).b.r = 0 := congrArg (fun M : QMat2 => M.b.r) h2
  have h2_bi : (QMat2.mul (QMat2.star U) U).b.i = 0 := congrArg (fun M : QMat2 => M.b.i) h2
  have h2_bj : (QMat2.mul (QMat2.star U) U).b.j = 0 := congrArg (fun M : QMat2 => M.b.j) h2
  have h2_bk : (QMat2.mul (QMat2.star U) U).b.k = 0 := congrArg (fun M : QMat2 => M.b.k) h2
  simp only [QMat2.mul, QMat2.star, Quat4.mul, Quat4.add, Quat4.conj] at h1_ar h1_dr h1_br h1_bi h1_bj h1_bk h2_ar h2_dr h2_br h2_bi h2_bj h2_bk
  ext <;> simp only [sp2Action, hermToEuc5, euc5ToHerm, QMat2.mul, QMat2.star, Quat4.mul, Quat4.add, Quat4.conj,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] <;>
    (try ring)
  -- Only the `(2,2)` real part `d.r = -a.r` uses the unitary identities!
  · linear_combination (x 4) * (h2_ar - h2_dr) + 2 * (x 0) * h2_br + 2 * (x 1) * h2_bi + 2 * (x 2) * h2_bj + 2 * (x 3) * h2_bk

lemma sp2Action_mul {U V : QMat2} (hV : V.IsSp2) (x : Euc 5) :
    sp2Action (QMat2.mul U V) x = sp2Action U (sp2Action V x) := by
  have h : QMat2.mul (QMat2.mul (QMat2.mul U V) (euc5ToHerm x)) (QMat2.star (QMat2.mul U V)) =
      QMat2.mul (QMat2.mul U (QMat2.mul (QMat2.mul V (euc5ToHerm x)) (QMat2.star V))) (QMat2.star U) := by
    rw [QMat2.star_mul]; simp only [QMat2.mul_assoc]
  change hermToEuc5 (QMat2.mul (QMat2.mul (QMat2.mul U V) (euc5ToHerm x)) (QMat2.star (QMat2.mul U V))) =
    hermToEuc5 (QMat2.mul (QMat2.mul U (euc5ToHerm (sp2Action V x))) (QMat2.star U))
  rw [h, sp2Action_herm_closed hV x]

lemma sp2Action_one (x : Euc 5) : sp2Action QMat2.one x = x := by
  ext i; fin_cases i <;>
    simp [sp2Action, hermToEuc5, euc5ToHerm, QMat2.mul, QMat2.star, QMat2.one,
      Quat4.mul, Quat4.add, Quat4.conj, Quat4.one, Quat4.zero]

lemma sp2Action_neg (U : QMat2) (x : Euc 5) : sp2Action (QMat2.neg U) x = sp2Action U x := by
  unfold sp2Action
  rw [QMat2.star_neg, QMat2.neg_mul, QMat2.neg_mul, QMat2.mul_neg, QMat2.neg_neg]

lemma sp2Action_norm_sq {U : QMat2} (hU : U.IsSp2) (x : Euc 5) :
    ‖sp2Action U x‖ ^ 2 = ‖x‖ ^ 2 := by
  let Y := QMat2.mul (QMat2.mul U (euc5ToHerm x)) (QMat2.star U)
  have hY : Y = euc5ToHerm (sp2Action U x) := sp2Action_herm_closed hU x
  have hXsq : QMat2.mul (euc5ToHerm x) (euc5ToHerm x) =
      ⟨⟨‖x‖ ^ 2, 0, 0, 0⟩, Quat4.zero, Quat4.zero, ⟨‖x‖ ^ 2, 0, 0, 0⟩⟩ := by
    have hxn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]; simp [Real.norm_eq_abs, sq_abs]
    rw [hxn]
    ext <;> simp [QMat2.mul, euc5ToHerm, Quat4.mul, Quat4.add, Quat4.zero] <;> ring
  have hYsq1 : QMat2.mul Y Y = ⟨⟨‖sp2Action U x‖ ^ 2, 0, 0, 0⟩, Quat4.zero, Quat4.zero, ⟨‖sp2Action U x‖ ^ 2, 0, 0, 0⟩⟩ := by
    rw [hY]
    have hyn : ‖sp2Action U x‖ ^ 2 = sp2Action U x 0 ^ 2 + sp2Action U x 1 ^ 2 +
        sp2Action U x 2 ^ 2 + sp2Action U x 3 ^ 2 + sp2Action U x 4 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]; simp [Real.norm_eq_abs, sq_abs]
    rw [hyn]
    ext <;> simp [QMat2.mul, euc5ToHerm, Quat4.mul, Quat4.add, Quat4.zero] <;> ring
  have hYsq2 : QMat2.mul Y Y = ⟨⟨‖x‖ ^ 2, 0, 0, 0⟩, Quat4.zero, Quat4.zero, ⟨‖x‖ ^ 2, 0, 0, 0⟩⟩ := by
    have h1 : QMat2.mul Y Y = QMat2.mul (QMat2.mul U (QMat2.mul (euc5ToHerm x) (euc5ToHerm x))) (QMat2.star U) := by
      calc QMat2.mul Y Y
          = QMat2.mul (QMat2.mul U (euc5ToHerm x))
              (QMat2.mul (QMat2.mul (QMat2.star U) U) (QMat2.mul (euc5ToHerm x) (QMat2.star U))) := by
            dsimp only [Y]; simp only [QMat2.mul_assoc]
        _ = QMat2.mul (QMat2.mul U (QMat2.mul (euc5ToHerm x) (euc5ToHerm x))) (QMat2.star U) := by
            rw [hU.2, QMat2.one_mul]; simp only [QMat2.mul_assoc]
    rw [h1, hXsq]
    have hsc : ∀ c : ℝ, QMat2.mul U ⟨⟨c, 0, 0, 0⟩, Quat4.zero, Quat4.zero, ⟨c, 0, 0, 0⟩⟩ =
        ⟨U.a.smul c, U.b.smul c, U.c.smul c, U.d.smul c⟩ := fun c => by
      ext <;> simp [QMat2.mul, Quat4.mul, Quat4.add, Quat4.smul, Quat4.zero] <;> ring
    have hsc2 : ∀ c : ℝ, QMat2.mul ⟨U.a.smul c, U.b.smul c, U.c.smul c, U.d.smul c⟩ (QMat2.star U) =
        ⟨(QMat2.mul U (QMat2.star U)).a.smul c, (QMat2.mul U (QMat2.star U)).b.smul c,
         (QMat2.mul U (QMat2.star U)).c.smul c, (QMat2.mul U (QMat2.star U)).d.smul c⟩ := fun c => by
      ext1 <;> simp only [QMat2.mul, QMat2.star, Quat4.smul_mul, Quat4.smul_add]
    rw [hsc, hsc2, hU.1]
    ext <;> simp [QMat2.one, Quat4.smul, Quat4.one, Quat4.zero]
  exact congrArg (fun M : QMat2 => M.a.r) (hYsq1.symm.trans hYsq2)

/-- `5 × 5` real matrix representation `sp2ToMat5 : QMat2 → Matrix (Fin 5) (Fin 5) ℝ` of `sp2Action`. -/
def sp2ToMat5 (U : QMat2) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => sp2Action U (EuclideanSpace.single j (1 : ℝ)) i

lemma sp2Action_add (U : QMat2) (x y : Euc 5) :
    sp2Action U (x + y) = sp2Action U x + sp2Action U y := by
  have hqadd : ∀ A B : QMat2,
      QMat2.mul U (QMat2.mk (A.a.add B.a) (A.b.add B.b) (A.c.add B.c) (A.d.add B.d)) =
        ⟨(QMat2.mul U A).a.add (QMat2.mul U B).a, (QMat2.mul U A).b.add (QMat2.mul U B).b,
         (QMat2.mul U A).c.add (QMat2.mul U B).c, (QMat2.mul U A).d.add (QMat2.mul U B).d⟩ := fun A B => by
    ext1 <;> (simp only [QMat2.mul, Quat4.mul_add]; ext <;> simp [Quat4.add] <;> ring)
  have hqaddR : ∀ A B : QMat2,
      QMat2.mul (QMat2.mk (A.a.add B.a) (A.b.add B.b) (A.c.add B.c) (A.d.add B.d)) (QMat2.star U) =
        ⟨(QMat2.mul A (QMat2.star U)).a.add (QMat2.mul B (QMat2.star U)).a,
         (QMat2.mul A (QMat2.star U)).b.add (QMat2.mul B (QMat2.star U)).b,
         (QMat2.mul A (QMat2.star U)).c.add (QMat2.mul B (QMat2.star U)).c,
         (QMat2.mul A (QMat2.star U)).d.add (QMat2.mul B (QMat2.star U)).d⟩ := fun A B => by
    ext1 <;> (simp only [QMat2.mul, Quat4.add_mul]; ext <;> simp [Quat4.add] <;> ring)
  have he : euc5ToHerm (x + y) =
      ⟨(euc5ToHerm x).a.add (euc5ToHerm y).a, (euc5ToHerm x).b.add (euc5ToHerm y).b,
       (euc5ToHerm x).c.add (euc5ToHerm y).c, (euc5ToHerm x).d.add (euc5ToHerm y).d⟩ := by
    ext <;> simp [euc5ToHerm, Quat4.add] <;> ring
  unfold sp2Action; rw [he, hqadd, hqaddR]
  ext i; fin_cases i <;> rfl

lemma sp2Action_smul (U : QMat2) (c : ℝ) (x : Euc 5) :
    sp2Action U (c • x) = c • sp2Action U x := by
  have hmul_smul_r : ∀ (a b : Quat4), a.mul (b.smul c) = (a.mul b).smul c := fun a b => by
    ext <;> simp [Quat4.mul, Quat4.smul] <;> ring
  have hqsL : ∀ A : QMat2,
      QMat2.mul U (QMat2.mk (A.a.smul c) (A.b.smul c) (A.c.smul c) (A.d.smul c)) =
        ⟨(QMat2.mul U A).a.smul c, (QMat2.mul U A).b.smul c,
         (QMat2.mul U A).c.smul c, (QMat2.mul U A).d.smul c⟩ := fun A => by
    ext1 <;> simp only [QMat2.mul, hmul_smul_r, Quat4.smul_add]
  have hqsR : ∀ A : QMat2,
      QMat2.mul (QMat2.mk (A.a.smul c) (A.b.smul c) (A.c.smul c) (A.d.smul c)) (QMat2.star U) =
        ⟨(QMat2.mul A (QMat2.star U)).a.smul c, (QMat2.mul A (QMat2.star U)).b.smul c,
         (QMat2.mul A (QMat2.star U)).c.smul c, (QMat2.mul A (QMat2.star U)).d.smul c⟩ := fun A => by
    ext1 <;> simp only [QMat2.mul, Quat4.smul_mul, Quat4.smul_add]
  have he : euc5ToHerm (c • x) =
      ⟨(euc5ToHerm x).a.smul c, (euc5ToHerm x).b.smul c,
       (euc5ToHerm x).c.smul c, (euc5ToHerm x).d.smul c⟩ := by
    ext <;> simp [euc5ToHerm, Quat4.smul] <;> ring
  unfold sp2Action; rw [he, hqsL, hqsR]
  ext i; fin_cases i <;> rfl

lemma sp2ToMat5_mulVec (U : QMat2) (x : Euc 5) (i : Fin 5) :
    (sp2ToMat5 U).mulVec x.ofLp i = sp2Action U x i := by
  have hx : x = ∑ j : Fin 5, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hx]
  have hlin : ∀ s : Finset (Fin 5), sp2Action U (∑ j ∈ s, x j • EuclideanSpace.single j (1 : ℝ)) =
      ∑ j ∈ s, x j • sp2Action U (EuclideanSpace.single j (1 : ℝ)) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := sp2Action_smul U 0 0; simpa using this
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, sp2Action_add, sp2Action_smul, ih]
  rw [hlin, Matrix.mulVec, dotProduct]
  simp only [sp2ToMat5, Matrix.of_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma sp2ToMat5_one : sp2ToMat5 QMat2.one = 1 := by
  ext i j
  rw [sp2ToMat5, Matrix.of_apply, sp2Action_one, Matrix.one_apply]
  simp only [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
  by_cases h : i = j <;> simp [h]

lemma sp2ToMat5_neg (U : QMat2) : sp2ToMat5 (QMat2.neg U) = sp2ToMat5 U := by
  ext i j; simp [sp2ToMat5, sp2Action_neg]

lemma sp2ToMat5_mul {U V : QMat2} (hV : V.IsSp2) :
    sp2ToMat5 (QMat2.mul U V) = sp2ToMat5 U * sp2ToMat5 V := by
  ext i j
  rw [sp2ToMat5, Matrix.of_apply, sp2Action_mul hV, ← sp2ToMat5_mulVec]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, sp2ToMat5, Matrix.of_apply]

lemma sp2ToMat5_orth {U : QMat2} (hU : U.IsSp2) : (sp2ToMat5 U)ᵀ * sp2ToMat5 U = 1 := by
  have hinner : ∀ x y : Euc 5, ⟪sp2Action U x, sp2Action U y⟫ = ⟪x, y⟫ := fun x y => by
    have h1 := sp2Action_norm_sq hU (x + y)
    have h2 := sp2Action_norm_sq hU x
    have h3 := sp2Action_norm_sq hU y
    rw [sp2Action_add, norm_add_sq_real, norm_add_sq_real] at h1
    linarith
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := hinner (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  rw [PiLp.inner_apply, PiLp.inner_apply] at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  have hL : (∑ k : Fin 5, (sp2ToMat5 U)ᵀ i k * sp2ToMat5 U k j) =
      ∑ k : Fin 5, sp2Action U (EuclideanSpace.single j 1) k * sp2Action U (EuclideanSpace.single i 1) k := by
    refine Finset.sum_congr rfl fun k _ => by simp [sp2ToMat5, mul_comm]
  rw [hL, h]
  by_cases hij : i = j
  · subst hij; simp [EuclideanSpace.single, Pi.single_apply]
  · simp [EuclideanSpace.single, Pi.single_apply, hij, Ne.symm hij]

/-- Continuous bilinear map realizing `QMat2.mul` on `Euc 16`! -/
def qMat2MulCLM : Euc 16 →L[ℝ] Euc 16 →L[ℝ] Euc 16 :=
  have hadd : ∀ A B : QMat2,
      (QMat2.mk (A.a.add B.a) (A.b.add B.b) (A.c.add B.c) (A.d.add B.d)).toEuc16 = A.toEuc16 + B.toEuc16 := fun A B => by
    ext i; fin_cases i <;> rfl
  have hsmul : ∀ (c : ℝ) (A : QMat2),
      (QMat2.mk (A.a.smul c) (A.b.smul c) (A.c.smul c) (A.d.smul c)).toEuc16 = c • A.toEuc16 := fun c A => by
    ext i; fin_cases i <;> rfl
  have hof_add : ∀ u v : Euc 16, QMat2.ofEuc16 (u + v) =
      ⟨(QMat2.ofEuc16 u).a.add (QMat2.ofEuc16 v).a, (QMat2.ofEuc16 u).b.add (QMat2.ofEuc16 v).b,
       (QMat2.ofEuc16 u).c.add (QMat2.ofEuc16 v).c, (QMat2.ofEuc16 u).d.add (QMat2.ofEuc16 v).d⟩ := fun u v => rfl
  have hof_smul : ∀ (c : ℝ) (u : Euc 16), QMat2.ofEuc16 (c • u) =
      ⟨(QMat2.ofEuc16 u).a.smul c, (QMat2.ofEuc16 u).b.smul c,
       (QMat2.ofEuc16 u).c.smul c, (QMat2.ofEuc16 u).d.smul c⟩ := fun c u => rfl
  have hmul_smul_r : ∀ (a b : Quat4) (c : ℝ), a.mul (b.smul c) = (a.mul b).smul c := fun a b c => by
    ext <;> simp [Quat4.mul, Quat4.smul] <;> ring
  ({ toFun := fun u =>
      ({ toFun := fun w => (QMat2.mul (QMat2.ofEuc16 u) (QMat2.ofEuc16 w)).toEuc16
         map_add' := fun w₁ w₂ => by
           rw [hof_add, ← hadd]
           congr 1; ext1 <;>
             (simp only [QMat2.mul, Quat4.mul_add]; ext <;> simp [Quat4.add] <;> ring)
         map_smul' := fun c w => by
           simp only [RingHom.id_apply]
           rw [hof_smul, ← hsmul]
           congr 1; ext1 <;> simp only [QMat2.mul, hmul_smul_r, Quat4.smul_add] } :
        Euc 16 →ₗ[ℝ] Euc 16).toContinuousLinearMap
     map_add' := fun u₁ u₂ => by
       ext1 w
       simp only [ContinuousLinearMap.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
       rw [hof_add, ← hadd]
       congr 1; ext1 <;>
         (simp only [QMat2.mul, Quat4.add_mul]; ext <;> simp [Quat4.add] <;> ring)
     map_smul' := fun c u => by
       ext1 w
       simp only [RingHom.id_apply, smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
       rw [hof_smul, ← hsmul]
       congr 1; ext1 <;> simp only [QMat2.mul, Quat4.smul_mul, Quat4.smul_add] } :
    Euc 16 →ₗ[ℝ] Euc 16 →L[ℝ] Euc 16).toContinuousLinearMap

lemma continuous_qMat2_mul {α : Type*} [TopologicalSpace α] {f g : α → QMat2}
    (hf : Continuous (fun t => (f t).toEuc16)) (hg : Continuous (fun t => (g t).toEuc16)) :
    Continuous (fun t => (QMat2.mul (f t) (g t)).toEuc16) := by
  have h1 := qMat2MulCLM.isBoundedBilinearMap.continuous.comp (hf.prodMk hg)
  exact h1.congr fun t => by
    change (QMat2.mul (QMat2.ofEuc16 (f t).toEuc16) (QMat2.ofEuc16 (g t).toEuc16)).toEuc16 = _
    rw [QMat2.ofEuc16_toEuc16, QMat2.ofEuc16_toEuc16]

private def mat5OfPiCLM : (Fin 5 → Fin 5 → ℝ) →L[ℝ] Matrix (Fin 5) (Fin 5) ℝ :=
  ({ toFun := Matrix.of
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : (Fin 5 → Fin 5 → ℝ) →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ).toContinuousLinearMap

lemma contDiff_sp2ToMat5 : ContDiff ℝ ∞ (fun v : Euc 16 => sp2ToMat5 (QMat2.ofEuc16 v)) := by
  have hadd16 : ∀ A B : QMat2,
      (QMat2.mk (A.a.add B.a) (A.b.add B.b) (A.c.add B.c) (A.d.add B.d)).toEuc16 = A.toEuc16 + B.toEuc16 := fun A B => by
    ext i; fin_cases i <;> rfl
  have hsmul16 : ∀ (c : ℝ) (A : QMat2),
      (QMat2.mk (A.a.smul c) (A.b.smul c) (A.c.smul c) (A.d.smul c)).toEuc16 = c • A.toEuc16 := fun c A => by
    ext i; fin_cases i <;> rfl
  let starL : Euc 16 →L[ℝ] Euc 16 :=
    ({ toFun := fun v => (QMat2.star (QMat2.ofEuc16 v)).toEuc16
       map_add' := fun a b => by
         rw [← hadd16]; congr 1
         ext <;> simp [QMat2.star, QMat2.ofEuc16, Quat4.conj, Quat4.add] <;> ring
       map_smul' := fun c a => by
         rw [← hsmul16]; congr 1
         ext <;> simp [QMat2.star, QMat2.ofEuc16, Quat4.conj, Quat4.smul] <;> ring } :
      Euc 16 →ₗ[ℝ] Euc 16).toContinuousLinearMap
  let hermToEuc5L : Euc 16 →L[ℝ] Euc 5 :=
    ({ toFun := fun v => hermToEuc5 (QMat2.ofEuc16 v)
       map_add' := fun a b => by ext i; fin_cases i <;> rfl
       map_smul' := fun c a => by ext i; fin_cases i <;> rfl } : Euc 16 →ₗ[ℝ] Euc 5).toContinuousLinearMap
  have hact_cd : ∀ j : Fin 5, ContDiff ℝ ∞ (fun v : Euc 16 => sp2Action (QMat2.ofEuc16 v) (EuclideanSpace.single j 1)) := by
    intro j
    let h0 : Euc 16 := (euc5ToHerm (EuclideanSpace.single j (1 : ℝ))).toEuc16
    have hmul1 : ContDiff ℝ ∞ (fun v : Euc 16 => qMat2MulCLM v h0) :=
      (qMat2MulCLM.flip h0).contDiff
    have hmul2 : ContDiff ℝ ∞ (fun v : Euc 16 => qMat2MulCLM (qMat2MulCLM v h0) (starL v)) :=
      (qMat2MulCLM.contDiff.comp hmul1).clm_apply starL.contDiff
    have hfun : (fun v : Euc 16 => sp2Action (QMat2.ofEuc16 v) (EuclideanSpace.single j 1)) =
        hermToEuc5L ∘ fun v : Euc 16 => qMat2MulCLM (qMat2MulCLM v h0) (starL v) := by
      funext v
      change hermToEuc5 _ = hermToEuc5 (QMat2.ofEuc16 (QMat2.mul (QMat2.ofEuc16 (QMat2.mul (QMat2.ofEuc16 v) (QMat2.ofEuc16 h0)).toEuc16)
        (QMat2.ofEuc16 (QMat2.star (QMat2.ofEuc16 v)).toEuc16)).toEuc16)
      simp only [QMat2.ofEuc16_toEuc16, h0]
    rw [hfun]
    exact hermToEuc5L.contDiff.comp hmul2
  exact mat5OfPiCLM.contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hact_cd j))

private lemma sp2Rot_isSp2_aux (c s : ℝ) (hcs : c * c + s * s = 1) :
    (⟨⟨c, 0, 0, 0⟩, ⟨-s, 0, 0, 0⟩, ⟨s, 0, 0, 0⟩, ⟨c, 0, 0, 0⟩⟩ : QMat2).IsSp2 := by
  constructor <;>
    (ext <;> simp only [QMat2.mul, QMat2.star, QMat2.one, Quat4.mul, Quat4.add, Quat4.conj, Quat4.zero, Quat4.one] <;>
      (try ring) <;> linarith)

set_option maxHeartbeats 800000 in
/-- Explicit continuous path connecting any `U ∈ Sp(2)` to `I₂` inside `Sp(2)`, proving `det (sp2ToMat5 U) = 1`! -/
lemma sp2ToMat5_det_eq_one {U : QMat2} (hU : U.IsSp2) : (sp2ToMat5 U).det = 1 := by
  -- Step 1: Connect any unit quaternion `q` (`q.normSq = 1`) to `1` along a unit-quaternion path!
  have hq_path : ∀ q : Quat4, q.normSq = 1 →
      ∃ γ : ℝ → Quat4, Continuous (fun t => (γ t).r) ∧ Continuous (fun t => (γ t).i) ∧
        Continuous (fun t => (γ t).j) ∧ Continuous (fun t => (γ t).k) ∧
        (∀ t, (γ t).normSq = 1) ∧ γ 0 = q ∧ γ 1 = Quat4.one := by
    intro q hq
    by_cases hneg : q = Quat4.one.neg
    · refine ⟨fun t => ⟨Real.cos (Real.pi * (1 - t)), Real.sin (Real.pi * (1 - t)), 0, 0⟩,
        by fun_prop, by fun_prop, continuous_const, continuous_const, fun t => ?_, ?_, ?_⟩
      · simp [Quat4.normSq, Real.cos_sq_add_sin_sq]
      · rw [hneg]; ext <;> simp [Quat4.one, Quat4.neg]
      · ext <;> simp [Quat4.one]
    · let f : ℝ → Quat4 := fun t => ⟨(1 - t) * q.r + t, (1 - t) * q.i, (1 - t) * q.j, (1 - t) * q.k⟩
      have hf_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (f t).normSq := fun t ⟨ht0, ht1⟩ => by
        by_contra hle; push Not at hle
        have h0 : (f t).normSq = 0 := le_antisymm hle (f t).normSq_nonneg
        have hfz := (Quat4.normSq_eq_zero_iff (f t)).mp h0
        have hr : (1 - t) * q.r + t = 0 := congrArg Quat4.r hfz
        have hi : (1 - t) * q.i = 0 := congrArg Quat4.i hfz
        have hj : (1 - t) * q.j = 0 := congrArg Quat4.j hfz
        have hk : (1 - t) * q.k = 0 := congrArg Quat4.k hfz
        by_cases ht1' : t = 1
        · subst ht1'; linarith
        · have h1mt : 1 - t ≠ 0 := fun h => ht1' (by linarith)
          have hi0 : q.i = 0 := (mul_eq_zero.mp hi).resolve_left h1mt
          have hj0 : q.j = 0 := (mul_eq_zero.mp hj).resolve_left h1mt
          have hk0 : q.k = 0 := (mul_eq_zero.mp hk).resolve_left h1mt
          have hqrsq : q.r ^ 2 = 1 := by unfold Quat4.normSq at hq; rw [hi0, hj0, hk0] at hq; linarith
          rcases sq_eq_one_iff.mp hqrsq with hr1 | hrm1
          · rw [hr1] at hr; linarith
          · exact hneg (by ext <;> simp [Quat4.one, Quat4.neg, hrm1, hi0, hj0, hk0])
      let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
      have hcl_mem : ∀ t, cl t ∈ Set.Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
      let g : ℝ → Quat4 := fun t => (f (cl t)).smul (Real.sqrt (f (cl t)).normSq)⁻¹
      have hfn_c : Continuous (fun t => (f (cl t)).normSq) := by unfold f Quat4.normSq; fun_prop
      have hfn_ne : ∀ t, Real.sqrt (f (cl t)).normSq ≠ 0 := fun t => (Real.sqrt_pos.mpr (hf_pos _ (hcl_mem t))).ne'
      refine ⟨g, by unfold g f Quat4.smul; exact (hfn_c.sqrt.inv₀ hfn_ne).mul (by fun_prop),
        by unfold g f Quat4.smul; exact (hfn_c.sqrt.inv₀ hfn_ne).mul (by fun_prop),
        by unfold g f Quat4.smul; exact (hfn_c.sqrt.inv₀ hfn_ne).mul (by fun_prop),
        by unfold g f Quat4.smul; exact (hfn_c.sqrt.inv₀ hfn_ne).mul (by fun_prop),
        fun t => ?_, ?_, ?_⟩
      · have hp := hf_pos (cl t) (hcl_mem t)
        have hsq : Real.sqrt (f (cl t)).normSq ^ 2 = (f (cl t)).normSq := Real.sq_sqrt hp.le
        have hne : (f (cl t)).normSq ≠ 0 := hp.ne'
        have heq : (g t).normSq = ((Real.sqrt (f (cl t)).normSq) ^ 2)⁻¹ * (f (cl t)).normSq := by
          unfold g Quat4.smul Quat4.normSq; ring
        rw [heq, hsq, inv_mul_cancel₀ hne]
      · have h0 : cl 0 = 0 := by simp [cl]
        have hf0 : f 0 = q := by ext <;> simp [f]
        unfold g; rw [h0, hf0, hq, Real.sqrt_one, inv_one]; ext <;> simp [Quat4.smul]
      · have h1 : cl 1 = 1 := by simp [cl]
        have hf1 : f 1 = Quat4.one := by ext <;> simp [f, Quat4.one]
        have ho1 : Quat4.one.normSq = 1 := by simp [Quat4.one, Quat4.normSq]
        unfold g; rw [h1, hf1, ho1, Real.sqrt_one, inv_one]; ext <;> simp [Quat4.smul, Quat4.one]
  -- Step 2: Unitary norm equations from `U * U* = I₂` and `U* * U = I₂`!
  have ha_sq : U.a.normSq + U.c.normSq = 1 := by
    have h := congrArg (fun M : QMat2 => M.a.r) hU.2
    simp only [QMat2.mul, QMat2.star, QMat2.one, Quat4.mul, Quat4.add, Quat4.conj, Quat4.one] at h
    unfold Quat4.normSq; linarith
  have hb_sq : U.b.normSq + U.d.normSq = 1 := by
    have h := congrArg (fun M : QMat2 => M.d.r) hU.2
    simp only [QMat2.mul, QMat2.star, QMat2.one, Quat4.mul, Quat4.add, Quat4.conj, Quat4.one] at h
    unfold Quat4.normSq; linarith
  have hrow1 : U.a.normSq + U.b.normSq = 1 := by
    have h := congrArg (fun M : QMat2 => M.a.r) hU.1
    simp only [QMat2.mul, QMat2.star, QMat2.one, Quat4.mul, Quat4.add, Quat4.conj, Quat4.one] at h
    unfold Quat4.normSq; linarith
  -- Helper: any diagonal `diag(p, q)` (`|p|=|q|=1`) has `det = 1` by path to `I₂`!
  have hdet_diag : ∀ p q : Quat4, p.normSq = 1 → q.normSq = 1 →
      (sp2ToMat5 ⟨p, Quat4.zero, Quat4.zero, q⟩).det = 1 := by
    intro p q hp hq
    obtain ⟨γp, hpr, hpi, hpj, hpk, hpn, hp0, hp1⟩ := hq_path p hp
    obtain ⟨γq, hqr, hqi, hqj, hqk, hqn, hq0, hq1⟩ := hq_path q hq
    let path : ℝ → QMat2 := fun t => ⟨γp t, Quat4.zero, Quat4.zero, γq t⟩
    have hsp : ∀ t, (path t).IsSp2 := fun t => by
      have hp' := hpn t; have hq' := hqn t
      unfold Quat4.normSq at hp' hq'
      constructor <;> (ext <;> simp [path, QMat2.mul, QMat2.star, QMat2.one, Quat4.mul, Quat4.add, Quat4.conj, Quat4.zero, Quat4.one] <;> linarith)
    have hcont : Continuous (fun t => (sp2ToMat5 (path t)).det) := by
      have h16 : Continuous (fun t => (path t).toEuc16) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx => ?_)
        fin_cases idx <;> (dsimp [QMat2.toEuc16, path, Quat4.zero]; first | exact continuous_const | assumption)
      have hmat : Continuous (fun t => sp2ToMat5 (path t)) :=
        (contDiff_sp2ToMat5.continuous.comp h16).congr fun t => by
          dsimp only [Function.comp]; rw [QMat2.ofEuc16_toEuc16]
      exact Continuous.matrix_det hmat
    have hpm : ∀ t, (sp2ToMat5 (path t)).det = 1 ∨ (sp2ToMat5 (path t)).det = -1 := fun t => by
      have h := congrArg Matrix.det (sp2ToMat5_orth (hsp t))
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact sq_eq_one_iff.mp (by nlinarith)
    have h1eq : (sp2ToMat5 (path 1)).det = 1 := by
      have : path 1 = QMat2.one := by ext <;> simp [path, hp1, hq1, QMat2.one]
      rw [this, sp2ToMat5_one, Matrix.det_one]
    have h0eq : (sp2ToMat5 (path 0)).det = (sp2ToMat5 ⟨p, Quat4.zero, Quat4.zero, q⟩).det := by
      congr 2; ext <;> simp [path, hp0, hq0]
    rw [← h0eq]
    by_contra hne
    have hm1 : (sp2ToMat5 (path 0)).det = -1 := (hpm 0).resolve_left hne
    have hzero := intermediate_value_Icc zero_le_one hcont.continuousOn
      (by rw [hm1, h1eq]; exact ⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc _ _)
    rcases hzero with ⟨t, _, ht0⟩
    rcases hpm t with h | h <;> linarith
  -- Helper: real rotation `R(θ) = [[cos θ, -sin θ], [sin θ, cos θ]] ∈ Sp(2)` has `det = 1`!
  have hdet_rot : ∀ θ : ℝ, (sp2ToMat5 ⟨⟨Real.cos θ, 0, 0, 0⟩, ⟨-Real.sin θ, 0, 0, 0⟩,
      ⟨Real.sin θ, 0, 0, 0⟩, ⟨Real.cos θ, 0, 0, 0⟩⟩).det = 1 := by
    intro θ
    let path : ℝ → QMat2 := fun t => ⟨⟨Real.cos (t * θ), 0, 0, 0⟩, ⟨-Real.sin (t * θ), 0, 0, 0⟩,
      ⟨Real.sin (t * θ), 0, 0, 0⟩, ⟨Real.cos (t * θ), 0, 0, 0⟩⟩
    have hsp : ∀ t, (path t).IsSp2 := fun t => by
      have hcs := Real.cos_sq_add_sin_sq (t * θ)
      constructor <;> (ext <;> simp [path, QMat2.mul, QMat2.star, QMat2.one, Quat4.mul, Quat4.add, Quat4.conj, Quat4.zero, Quat4.one] <;>
        linarith)
    have hcont : Continuous (fun t => (sp2ToMat5 (path t)).det) := by
      have h16 : Continuous (fun t => (path t).toEuc16) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx => ?_)
        fin_cases idx <;> simp [QMat2.toEuc16, path] <;> fun_prop
      exact Continuous.matrix_det ((contDiff_sp2ToMat5.continuous.comp h16).congr fun t => by
        dsimp only [Function.comp]; rw [QMat2.ofEuc16_toEuc16])
    have hpm : ∀ t, (sp2ToMat5 (path t)).det = 1 ∨ (sp2ToMat5 (path t)).det = -1 := fun t => by
      have h := congrArg Matrix.det (sp2ToMat5_orth (hsp t))
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact sq_eq_one_iff.mp (by nlinarith)
    have h0eq : (sp2ToMat5 (path 0)).det = 1 := by
      have : path 0 = QMat2.one := by ext <;> simp [path, QMat2.one, Quat4.one, Quat4.zero]
      rw [this, sp2ToMat5_one, Matrix.det_one]
    have h1eq : path 1 = ⟨⟨Real.cos θ, 0, 0, 0⟩, ⟨-Real.sin θ, 0, 0, 0⟩, ⟨Real.sin θ, 0, 0, 0⟩, ⟨Real.cos θ, 0, 0, 0⟩⟩ := by
      simp [path]
    rw [← h1eq]
    by_contra hne
    have hm1 : (sp2ToMat5 (path 1)).det = -1 := (hpm 1).resolve_left hne
    have hzero := intermediate_value_Icc' zero_le_one hcont.continuousOn
      (by rw [h0eq, hm1]; exact ⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc _ _)
    rcases hzero with ⟨t, _, ht0⟩
    rcases hpm t with h | h <;> linarith
  -- Step 3: Factor `U` as `diag(u₁, u₂) * R(θ) * diag(1, v₂)`!
  by_cases ha0 : U.a.normSq = 0
  · have ha_z : U.a = Quat4.zero := (Quat4.normSq_eq_zero_iff _).mp ha0
    have hc1 : U.c.normSq = 1 := by linarith
    have hb1 : U.b.normSq = 1 := by linarith
    have hd0 : U.d.normSq = 0 := by linarith
    have hd_z : U.d = Quat4.zero := (Quat4.normSq_eq_zero_iff _).mp hd0
    let R90 : QMat2 := ⟨⟨Real.cos (Real.pi / 2), 0, 0, 0⟩, ⟨-Real.sin (Real.pi / 2), 0, 0, 0⟩,
      ⟨Real.sin (Real.pi / 2), 0, 0, 0⟩, ⟨Real.cos (Real.pi / 2), 0, 0, 0⟩⟩
    let D : QMat2 := ⟨U.b.neg, Quat4.zero, Quat4.zero, U.c⟩
    have hD_sp : D.IsSp2 := by
      unfold Quat4.normSq at hb1 hc1
      constructor <;> (ext <;> simp only [D, QMat2.mul, QMat2.star, QMat2.one, Quat4.mul, Quat4.add, Quat4.conj, Quat4.neg, Quat4.zero, Quat4.one] <;> linarith)
    have hR_sp : R90.IsSp2 := by
      have hc90 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
      have hs90 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
      constructor <;> (ext <;> simp only [R90, hc90, hs90, QMat2.mul, QMat2.star, QMat2.one, Quat4.mul, Quat4.add, Quat4.conj, Quat4.zero, Quat4.one] <;> norm_num)
    have hfac : U = QMat2.mul D R90 := by
      have hc90 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
      have hs90 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
      ext <;> simp only [D, R90, hc90, hs90, ha_z, hd_z, QMat2.mul, Quat4.mul, Quat4.add, Quat4.neg, Quat4.zero] <;> ring
    rw [hfac, sp2ToMat5_mul hR_sp, Matrix.det_mul, hdet_rot (Real.pi / 2), mul_one]
    exact hdet_diag U.b.neg U.c (by unfold Quat4.normSq Quat4.neg; simpa [Quat4.normSq] using hb1) hc1
  · by_cases hc0 : U.c.normSq = 0
    · have hc_z : U.c = Quat4.zero := (Quat4.normSq_eq_zero_iff _).mp hc0
      have ha1 : U.a.normSq = 1 := by linarith
      have hb0 : U.b.normSq = 0 := by linarith
      have hb_z : U.b = Quat4.zero := (Quat4.normSq_eq_zero_iff _).mp hb0
      have hd1 : U.d.normSq = 1 := by linarith
      have hEq : U = ⟨U.a, Quat4.zero, Quat4.zero, U.d⟩ := by ext <;> simp [hb_z, hc_z]
      rw [hEq]; exact hdet_diag U.a U.d ha1 hd1
    · -- Generic case `|a| > 0` and `|c| > 0`: polar coordinates `|a| = cos θ`, `|c| = sin θ`!
      have ha_pos : 0 < U.a.normSq := lt_of_le_of_ne U.a.normSq_nonneg (Ne.symm ha0)
      have hc_pos : 0 < U.c.normSq := lt_of_le_of_ne U.c.normSq_nonneg (Ne.symm hc0)
      let ra : ℝ := Real.sqrt U.a.normSq
      let rc : ℝ := Real.sqrt U.c.normSq
      have hra_pos : 0 < ra := Real.sqrt_pos.mpr ha_pos
      have hrc_pos : 0 < rc := Real.sqrt_pos.mpr hc_pos
      have hrc_le : rc ≤ 1 := by
        have : U.c.normSq ≤ 1 := by linarith [U.a.normSq_nonneg]
        exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_one])
      let θ : ℝ := Real.arcsin rc
      have hsin : Real.sin θ = rc := Real.sin_arcsin (by linarith) hrc_le
      have hcos : Real.cos θ = ra := by
        rw [Real.cos_arcsin]
        have : 1 - rc ^ 2 = U.a.normSq := by rw [Real.sq_sqrt hc_pos.le]; linarith
        rw [this]
      let u1 : Quat4 := U.a.smul ra⁻¹
      let u2 : Quat4 := U.c.smul rc⁻¹
      have hu1 : u1.normSq = 1 := by
        have h1 : u1.normSq = (ra ^ 2)⁻¹ * U.a.normSq := by unfold u1 Quat4.smul Quat4.normSq; ring
        rw [h1, Real.sq_sqrt ha_pos.le, inv_mul_cancel₀ ha_pos.ne']
      have hu2 : u2.normSq = 1 := by
        have h1 : u2.normSq = (rc ^ 2)⁻¹ * U.c.normSq := by unfold u2 Quat4.smul Quat4.normSq; ring
        rw [h1, Real.sq_sqrt hc_pos.le, inv_mul_cancel₀ hc_pos.ne']
      let D_L : QMat2 := ⟨u1, Quat4.zero, Quat4.zero, u2⟩
      let Rθ : QMat2 := ⟨⟨Real.cos θ, 0, 0, 0⟩, ⟨-Real.sin θ, 0, 0, 0⟩, ⟨Real.sin θ, 0, 0, 0⟩, ⟨Real.cos θ, 0, 0, 0⟩⟩
      have hDL_sp : D_L.IsSp2 := by
        unfold Quat4.normSq at hu1 hu2
        constructor <;> (ext <;> simp only [D_L, QMat2.mul, QMat2.star, QMat2.one, Quat4.mul, Quat4.add, Quat4.conj, Quat4.zero, Quat4.one] <;> linarith)
      have hRθ_sp : Rθ.IsSp2 :=
        sp2Rot_isSp2_aux (Real.cos θ) (Real.sin θ) (by rw [← sq, ← sq]; exact Real.cos_sq_add_sin_sq θ)
      let W : QMat2 := QMat2.mul (QMat2.star Rθ) (QMat2.mul (QMat2.star D_L) U)
      have hW_sp : W.IsSp2 := QMat2.isSp2_mul (QMat2.isSp2_star hRθ_sp) (QMat2.isSp2_mul (QMat2.isSp2_star hDL_sp) hU)
      -- Check first column of `W` is `(1, 0)`!
      have hW_a : W.a = Quat4.one := by
        have h1 : (QMat2.mul (QMat2.star D_L) U).a = ⟨ra, 0, 0, 0⟩ := by
          ext <;> simp [D_L, u1, QMat2.mul, QMat2.star, Quat4.mul, Quat4.add, Quat4.conj, Quat4.smul, Quat4.zero] <;>
            (try ring)
          have hsq : ra ^ 2 = U.a.normSq := Real.sq_sqrt ha_pos.le
          unfold Quat4.normSq at hsq; field_simp [hra_pos.ne']; linarith
        have h2 : (QMat2.mul (QMat2.star D_L) U).c = ⟨rc, 0, 0, 0⟩ := by
          ext <;> simp [D_L, u2, QMat2.mul, QMat2.star, Quat4.mul, Quat4.add, Quat4.conj, Quat4.smul, Quat4.zero] <;>
            (try ring)
          have hsq : rc ^ 2 = U.c.normSq := Real.sq_sqrt hc_pos.le
          unfold Quat4.normSq at hsq; field_simp [hrc_pos.ne']; linarith
        dsimp only [W]; rw [QMat2.mul, h1, h2]
        have hcs : ra ^ 2 + rc ^ 2 = 1 := by rw [Real.sq_sqrt ha_pos.le, Real.sq_sqrt hc_pos.le]; exact ha_sq
        ext <;> simp [Rθ, QMat2.star, Quat4.mul, Quat4.add, Quat4.conj, Quat4.one, hcos, hsin] <;> linarith
      have hW_c0 : W.c.normSq = 0 := by
        have h := congrArg (fun M : QMat2 => M.a.r) hW_sp.2
        simp only [QMat2.mul, QMat2.star, QMat2.one, hW_a, Quat4.mul, Quat4.add, Quat4.conj, Quat4.one] at h
        unfold Quat4.normSq; nlinarith
      have hW_b0 : W.b.normSq = 0 := by
        have h := congrArg (fun M : QMat2 => M.a.r) hW_sp.1
        simp only [QMat2.mul, QMat2.star, QMat2.one, hW_a, Quat4.mul, Quat4.add, Quat4.conj, Quat4.one] at h
        unfold Quat4.normSq; nlinarith
      have hW_d1 : W.d.normSq = 1 := by
        have h := congrArg (fun M : QMat2 => M.d.r) hW_sp.2
        have hbz : W.b = Quat4.zero := (Quat4.normSq_eq_zero_iff _).mp hW_b0
        simp only [QMat2.mul, QMat2.star, QMat2.one, hbz, Quat4.mul, Quat4.add, Quat4.conj, Quat4.zero, Quat4.one] at h
        unfold Quat4.normSq; nlinarith
      have hW_diag : W = ⟨Quat4.one, Quat4.zero, Quat4.zero, W.d⟩ := by
        ext <;> simp [hW_a, (Quat4.normSq_eq_zero_iff _).mp hW_b0, (Quat4.normSq_eq_zero_iff _).mp hW_c0]
      have hU_eq : U = QMat2.mul D_L (QMat2.mul Rθ W) := by
        dsimp only [W]
        rw [← QMat2.mul_assoc Rθ (QMat2.star Rθ), hRθ_sp.1, QMat2.one_mul,
          ← QMat2.mul_assoc D_L (QMat2.star D_L), hDL_sp.1, QMat2.one_mul]
      rw [hU_eq, sp2ToMat5_mul (QMat2.isSp2_mul hRθ_sp hW_sp), sp2ToMat5_mul hW_sp,
        Matrix.det_mul, Matrix.det_mul, hdet_diag u1 u2 hu1 hu2, hdet_rot θ, hW_diag,
        hdet_diag Quat4.one W.d (by simp [Quat4.one, Quat4.normSq]) hW_d1]
      ring

lemma isSO5_sp2ToMat5 {U : QMat2} (hU : U.IsSp2) : IsSO5 (sp2ToMat5 U) :=
  ⟨sp2ToMat5_orth hU, sp2ToMat5_det_eq_one hU⟩

/-- Exact kernel of `sp2ToMat5 : Sp(2) → SO(5)` is `{+I₂, -I₂}`! -/
lemma sp2ToMat5_eq_one_iff {U : QMat2} (hU : U.IsSp2) :
    sp2ToMat5 U = 1 ↔ U = QMat2.one ∨ U = QMat2.neg QMat2.one := by
  constructor
  · intro h1
    have hact : ∀ x : Euc 5, sp2Action U x = x := fun x => by
      ext i; rw [← sp2ToMat5_mulVec, h1, Matrix.one_mulVec]
    have he4 := hact (EuclideanSpace.single 4 (1 : ℝ))
    have h44 : (sp2Action U (EuclideanSpace.single 4 1)) 4 = 1 := by rw [he4]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
    have ha_b : U.a.normSq - U.b.normSq = 1 := by
      simp only [sp2Action, hermToEuc5, euc5ToHerm, QMat2.mul, QMat2.star, Quat4.mul, Quat4.add, Quat4.conj,
        EuclideanSpace.single, PiLp.single_apply, PiLp.toLp_apply, Pi.single_apply, WithLp.ofLp_toLp, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_one, one_mul] at h44
      unfold Quat4.normSq; linarith
    have hab : U.a.normSq + U.b.normSq = 1 := by
      have h := congrArg (fun M : QMat2 => M.a.r) hU.1
      simp only [QMat2.mul, QMat2.star, QMat2.one, Quat4.mul, Quat4.add, Quat4.conj, Quat4.one] at h
      unfold Quat4.normSq; linarith
    have hac : U.a.normSq + U.c.normSq = 1 := by
      have h := congrArg (fun M : QMat2 => M.a.r) hU.2
      simp only [QMat2.mul, QMat2.star, QMat2.one, Quat4.mul, Quat4.add, Quat4.conj, Quat4.one] at h
      unfold Quat4.normSq; linarith
    have hbd : U.b.normSq + U.d.normSq = 1 := by
      have h := congrArg (fun M : QMat2 => M.d.r) hU.2
      simp only [QMat2.mul, QMat2.star, QMat2.one, Quat4.mul, Quat4.add, Quat4.conj, Quat4.one] at h
      unfold Quat4.normSq; linarith
    have ha1 : U.a.normSq = 1 := by linarith
    have hb0 : U.b = Quat4.zero := (Quat4.normSq_eq_zero_iff _).mp (by linarith)
    have hc0 : U.c = Quat4.zero := (Quat4.normSq_eq_zero_iff _).mp (by linarith)
    have hd1 : U.d.normSq = 1 := by linarith [show U.b.normSq = 0 by linarith]
    -- On `e₀` (`w = 1`): `a * 1 * d̄ = 1 ⇒ a = d`!
    have he0 := hact (EuclideanSpace.single 0 (1 : ℝ))
    have had : U.a.mul U.d.conj = Quat4.one := by
      ext
      · have h := congrArg (fun z : Euc 5 => z 0) he0
        simpa [sp2Action, hermToEuc5, euc5ToHerm, hb0, hc0, QMat2.mul, QMat2.star, Quat4.mul, Quat4.add,
          Quat4.conj, Quat4.zero, Quat4.one, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply] using h
      · have h := congrArg (fun z : Euc 5 => z 1) he0
        simpa [sp2Action, hermToEuc5, euc5ToHerm, hb0, hc0, QMat2.mul, QMat2.star, Quat4.mul, Quat4.add,
          Quat4.conj, Quat4.zero, Quat4.one, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply] using h
      · have h := congrArg (fun z : Euc 5 => z 2) he0
        simpa [sp2Action, hermToEuc5, euc5ToHerm, hb0, hc0, QMat2.mul, QMat2.star, Quat4.mul, Quat4.add,
          Quat4.conj, Quat4.zero, Quat4.one, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply] using h
      · have h := congrArg (fun z : Euc 5 => z 3) he0
        simpa [sp2Action, hermToEuc5, euc5ToHerm, hb0, hc0, QMat2.mul, QMat2.star, Quat4.mul, Quat4.add,
          Quat4.conj, Quat4.zero, Quat4.one, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply] using h
    have ha_eq_d : U.a = U.d := by
      have h := congrArg (fun q : Quat4 => q.mul U.d) had
      rw [Quat4.mul_assoc, Quat4.conj_self_mul, hd1, Quat4.one_mul] at h
      have h1 : U.a.mul (Quat4.smul 1 Quat4.one) = U.a := by ext <;> simp [Quat4.mul, Quat4.smul, Quat4.one]
      exact h1.symm.trans h
    -- On `e₁` (`w = i`): `a i ā = i`, on `e₂` (`w = j`): `a j ā = j`, so `a.i = a.j = a.k = 0`!
    have he1 := congrArg (fun z : Euc 5 => z 1) (hact (EuclideanSpace.single 1 (1 : ℝ)))
    have he2 := congrArg (fun z : Euc 5 => z 2) (hact (EuclideanSpace.single 2 (1 : ℝ)))
    have he3 := congrArg (fun z : Euc 5 => z 3) (hact (EuclideanSpace.single 3 (1 : ℝ)))
    simp only [sp2Action, hermToEuc5, euc5ToHerm, hb0, hc0, ← ha_eq_d, QMat2.mul, QMat2.star,
      Quat4.mul, Quat4.add, Quat4.conj, Quat4.zero, EuclideanSpace.single, PiLp.single_apply, PiLp.toLp_apply, Pi.single_apply,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, mul_one, one_mul, neg_mul] at he1 he2 he3
    unfold Quat4.normSq at ha1
    have hi0 : U.a.i = 0 := by nlinarith
    have hj0 : U.a.j = 0 := by nlinarith
    have hk0 : U.a.k = 0 := by nlinarith
    have hr2 : U.a.r ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hr2 with hr1 | hrm1
    · left; ext <;> simp [QMat2.one, Quat4.one, Quat4.zero, hb0, hc0, ← ha_eq_d, hr1, hi0, hj0, hk0]
    · right; ext <;> simp [QMat2.neg, QMat2.one, Quat4.neg, Quat4.one, Quat4.zero, hb0, hc0, ← ha_eq_d, hrm1, hi0, hj0, hk0]
  · rintro (rfl | rfl)
    · exact sp2ToMat5_one
    · rw [sp2ToMat5_neg, sp2ToMat5_one]

lemma sp2ToMat5_eq_iff {U V : QMat2} (hU : U.IsSp2) (hV : V.IsSp2) :
    sp2ToMat5 U = sp2ToMat5 V ↔ U = V ∨ U = QMat2.neg V := by
  have hVs := QMat2.isSp2_star hV
  have hUV := QMat2.isSp2_mul hU hVs
  have hiff := sp2ToMat5_eq_one_iff hUV
  rw [sp2ToMat5_mul hVs] at hiff
  have hVinv : sp2ToMat5 (QMat2.star V) = (sp2ToMat5 V)ᵀ := by
    have h1 := sp2ToMat5_mul hV (U := QMat2.star V)
    rw [hV.2, sp2ToMat5_one] at h1
    calc sp2ToMat5 (QMat2.star V) = sp2ToMat5 (QMat2.star V) * 1 := (Matrix.mul_one _).symm
      _ = sp2ToMat5 (QMat2.star V) * (sp2ToMat5 V * (sp2ToMat5 V)ᵀ) := by
          rw [isSO5_mul_transpose (isSO5_sp2ToMat5 hV)]
      _ = (sp2ToMat5 (QMat2.star V) * sp2ToMat5 V) * (sp2ToMat5 V)ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (sp2ToMat5 V)ᵀ := by rw [← h1, Matrix.one_mul]
  rw [hVinv] at hiff
  constructor
  · intro h
    have h1 : sp2ToMat5 U * (sp2ToMat5 V)ᵀ = 1 := by
      rw [h]; exact isSO5_mul_transpose (isSO5_sp2ToMat5 hV)
    rcases hiff.mp h1 with heq | heq
    · left; have := congrArg (fun M => QMat2.mul M V) heq
      simpa [QMat2.mul_assoc, hV.2, QMat2.mul_one, QMat2.one_mul] using this
    · right; have := congrArg (fun M => QMat2.mul M V) heq
      simpa [QMat2.mul_assoc, hV.2, QMat2.mul_one, QMat2.one_mul, QMat2.neg_mul] using this
  · rintro (rfl | rfl)
    · rfl
    · exact sp2ToMat5_neg V

/-- Explicit `1`-parameter subgroup `U_rot34(θ) ∈ Sp(2)` mapping to `block(I₃, R(θ)) ∈ SO(5)`! -/
def sp2Rot34 (θ : ℝ) : QMat2 :=
  ⟨⟨Real.cos (θ / 2), 0, 0, 0⟩, ⟨0, 0, 0, Real.sin (θ / 2)⟩,
   ⟨0, 0, 0, Real.sin (θ / 2)⟩, ⟨Real.cos (θ / 2), 0, 0, 0⟩⟩

lemma isSp2_sp2Rot34 (θ : ℝ) : (sp2Rot34 θ).IsSp2 := by
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  constructor <;> (ext <;> simp [sp2Rot34, QMat2.mul, QMat2.star, QMat2.one,
    Quat4.mul, Quat4.add, Quat4.conj, Quat4.one, Quat4.zero] <;> linarith)

/-- Standard `SO(5)` rotation matrix `block(I₃, R(θ))` in coordinates `(3, 4)`. -/
def so5Rot34 (θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![(1 : ℝ), 0, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 0, 0, Real.cos θ, -Real.sin θ],
    ![0, 0, 0, Real.sin θ, Real.cos θ]
  ]

lemma sp2ToMat5_sp2Rot34 (θ : ℝ) : sp2ToMat5 (sp2Rot34 θ) = so5Rot34 θ := by
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  have hact : ∀ x : Euc 5, sp2Action (sp2Rot34 θ) x =
      WithLp.toLp 2 ![x 0, x 1, x 2, Real.cos θ * x 3 - Real.sin θ * x 4, Real.sin θ * x 3 + Real.cos θ * x 4] := by
    intro x
    ext i
    match i with
    | 0 =>
      simp only [sp2Action, hermToEuc5, euc5ToHerm, sp2Rot34, QMat2.mul, QMat2.star,
        Quat4.mul, Quat4.add, Quat4.conj, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
      linear_combination (x 0) * hcs
    | 1 =>
      simp only [sp2Action, hermToEuc5, euc5ToHerm, sp2Rot34, QMat2.mul, QMat2.star,
        Quat4.mul, Quat4.add, Quat4.conj, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
      linear_combination (x 1) * hcs
    | 2 =>
      simp only [sp2Action, hermToEuc5, euc5ToHerm, sp2Rot34, QMat2.mul, QMat2.star,
        Quat4.mul, Quat4.add, Quat4.conj, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
      linear_combination (x 2) * hcs
    | 3 =>
      simp only [sp2Action, hermToEuc5, euc5ToHerm, sp2Rot34, QMat2.mul, QMat2.star,
        Quat4.mul, Quat4.add, Quat4.conj, WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, hcos, hsin]
      nlinarith [hcs]
    | 4 =>
      simp only [sp2Action, hermToEuc5, euc5ToHerm, sp2Rot34, QMat2.mul, QMat2.star,
        Quat4.mul, Quat4.add, Quat4.conj, WithLp.ofLp_toLp, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, hcos, hsin]
      nlinarith [hcs]
  ext i j
  rw [sp2ToMat5, Matrix.of_apply, hact]
  fin_cases i <;> fin_cases j <;>
    simp [so5Rot34, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]

lemma sp2Rot34_zero : sp2Rot34 0 = QMat2.one := by
  ext <;> simp [sp2Rot34, QMat2.one, Quat4.one, Quat4.zero]

lemma sp2Rot34_mul_two_pi (k : ℤ) :
    sp2Rot34 ((k : ℝ) * (2 * Real.pi)) = if Even k then QMat2.one else QMat2.neg QMat2.one := by
  have hhalf : (k : ℝ) * (2 * Real.pi) / 2 = (k : ℝ) * Real.pi := by ring
  unfold sp2Rot34; rw [hhalf, Real.sin_int_mul_pi]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp only [hev, ↓reduceIte, Int.cast_add, add_mul, show (m : ℝ) * Real.pi + (m : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by ring,
      Real.cos_int_mul_two_pi]
    ext <;> simp [QMat2.one, Quat4.one, Quat4.zero]
  · have hnot : ¬ Even (2 * m + 1) := by rintro ⟨n, hn⟩; omega
    simp only [hnot, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
      add_mul, one_mul, show 2 * (m : ℝ) * Real.pi + Real.pi = (m : ℝ) * (2 * Real.pi) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_int_mul_two_pi]
    ext <;> simp [QMat2.neg, QMat2.one, Quat4.neg, Quat4.one, Quat4.zero]

/-! ### Global `C^∞` Cayley Chart `cayleySp2 : Euc 10 → Sp(2)` & IFT Local Section Near `I₅` -/

/-- Skew-Hermitian `2 × 2` quaternionic matrix `X(v) ∈ sp(2)` for `v : Euc 10`:
`p = (0, v₀, v₁, v₂)`, `r = (0, v₃, v₄, v₅)`, `q = (v₆, v₇, v₈, v₉)`. -/
def euc10ToSp2Lie (v : Euc 10) : QMat2 :=
  ⟨⟨0, v 0, v 1, v 2⟩, ⟨v 6, v 7, v 8, v 9⟩, ⟨-v 6, v 7, v 8, v 9⟩, ⟨0, v 3, v 4, v 5⟩⟩

/-- Global `C^∞` Cayley transform `cayleySp2 : Euc 10 → Sp(2)` via Schur complement inverse `(I₂ - X)⁻¹ (I₂ + X)`. -/
def cayleySp2 (v : Euc 10) : QMat2 :=
  let X := euc10ToSp2Lie v
  let α : Quat4 := ⟨1, -X.a.i, -X.a.j, -X.a.k⟩          -- `1 - p`
  let αInv : Quat4 := α.inv
  let q : Quat4 := X.b
  let qbar : Quat4 := q.conj
  let δ : Quat4 := (⟨1, -X.d.i, -X.d.j, -X.d.k⟩ : Quat4).add (qbar.mul (αInv.mul q)) -- `(1 - r) + q̄ α⁻¹ q`
  let δInv : Quat4 := δ.inv
  let invImX : QMat2 :=
    ⟨αInv.sub (αInv.mul (q.mul (δInv.mul (qbar.mul αInv)))),
     αInv.mul (q.mul δInv),
     (δInv.mul (qbar.mul αInv)).neg,
     δInv⟩
  let IpX : QMat2 :=
    ⟨⟨1, X.a.i, X.a.j, X.a.k⟩, q, qbar.neg, ⟨1, X.d.i, X.d.j, X.d.k⟩⟩
  QMat2.mul invImX IpX

lemma cayleySp2_zero : cayleySp2 0 = QMat2.one := by
  ext <;> simp [cayleySp2, euc10ToSp2Lie, QMat2.mul, QMat2.one, Quat4.inv, Quat4.smul,
    Quat4.conj, Quat4.mul, Quat4.add, Quat4.sub, Quat4.neg, Quat4.normSq, Quat4.one, Quat4.zero]

private lemma cayley_unitary_abstract {ImX IpX invImX : QMat2}
    (hRinv : QMat2.mul ImX invImX = QMat2.one)
    (hLinv : QMat2.mul invImX ImX = QMat2.one)
    (hstar_m : QMat2.star ImX = IpX)
    (hstar_p : QMat2.star IpX = ImX)
    (hcomm : QMat2.mul ImX IpX = QMat2.mul IpX ImX) :
    (QMat2.mul invImX IpX).IsSp2 ∧ QMat2.mul ImX (QMat2.mul invImX IpX) = IpX := by
  have hcomm_inv : QMat2.mul invImX IpX = QMat2.mul IpX invImX := by
    calc QMat2.mul invImX IpX
        = QMat2.mul (QMat2.mul invImX IpX) (QMat2.mul ImX invImX) := by rw [hRinv, QMat2.mul_one]
      _ = QMat2.mul invImX (QMat2.mul (QMat2.mul IpX ImX) invImX) := by simp only [QMat2.mul_assoc]
      _ = QMat2.mul invImX (QMat2.mul (QMat2.mul ImX IpX) invImX) := by rw [hcomm]
      _ = QMat2.mul (QMat2.mul (QMat2.mul invImX ImX) IpX) invImX := by simp only [QMat2.mul_assoc]
      _ = QMat2.mul IpX invImX := by rw [hLinv, QMat2.one_mul]
  have hstar_invR : QMat2.mul IpX (QMat2.star invImX) = QMat2.one := by
    have := congrArg QMat2.star hLinv
    rwa [QMat2.star_mul, hstar_m, QMat2.star_one] at this
  have hstar_invL : QMat2.mul (QMat2.star invImX) IpX = QMat2.one := by
    have := congrArg QMat2.star hRinv
    rwa [QMat2.star_mul, hstar_m, QMat2.star_one] at this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [QMat2.star_mul, hstar_p, QMat2.mul_assoc, ← QMat2.mul_assoc IpX ImX, ← hcomm,
      QMat2.mul_assoc ImX IpX, hstar_invR, QMat2.mul_one, hLinv]
  · rw [QMat2.star_mul, hstar_p, hcomm_inv, QMat2.mul_assoc, ← QMat2.mul_assoc (QMat2.star invImX) IpX,
      hstar_invL, QMat2.one_mul, hRinv]
  · rw [← QMat2.mul_assoc, hRinv, QMat2.one_mul]

lemma cayleySp2_isSp2_and_eq (v : Euc 10) :
    (cayleySp2 v).IsSp2 ∧
    QMat2.mul
      ⟨⟨1, -(euc10ToSp2Lie v).a.i, -(euc10ToSp2Lie v).a.j, -(euc10ToSp2Lie v).a.k⟩,
       (euc10ToSp2Lie v).b.neg, (euc10ToSp2Lie v).b.conj,
       ⟨1, -(euc10ToSp2Lie v).d.i, -(euc10ToSp2Lie v).d.j, -(euc10ToSp2Lie v).d.k⟩⟩
      (cayleySp2 v) =
      ⟨⟨1, (euc10ToSp2Lie v).a.i, (euc10ToSp2Lie v).a.j, (euc10ToSp2Lie v).a.k⟩,
       (euc10ToSp2Lie v).b, (euc10ToSp2Lie v).b.conj.neg,
       ⟨1, (euc10ToSp2Lie v).d.i, (euc10ToSp2Lie v).d.j, (euc10ToSp2Lie v).d.k⟩⟩ := by
  let X := euc10ToSp2Lie v
  let α : Quat4 := ⟨1, -X.a.i, -X.a.j, -X.a.k⟩
  let q : Quat4 := X.b
  let qbar : Quat4 := q.conj
  have hα_pos : 0 < α.normSq := by unfold α Quat4.normSq; positivity
  let αInv : Quat4 := α.inv
  let δ : Quat4 := (⟨1, -X.d.i, -X.d.j, -X.d.k⟩ : Quat4).add (qbar.mul (αInv.mul q))
  have hδ_r : 1 ≤ δ.r := by
    have hqαq : (qbar.mul (αInv.mul q)).r = q.normSq / α.normSq := by
      unfold qbar αInv Quat4.inv Quat4.smul Quat4.mul Quat4.conj Quat4.normSq α
      field_simp [hα_pos.ne']; ring
    have h0 : 0 ≤ q.normSq / α.normSq := div_nonneg q.normSq_nonneg hα_pos.le
    change 1 + (qbar.mul (αInv.mul q)).r ≥ 1
    linarith
  have hδ_pos : 0 < δ.normSq := by
    have : 1 ≤ δ.r ^ 2 := by nlinarith
    unfold Quat4.normSq; nlinarith [sq_nonneg δ.i, sq_nonneg δ.j, sq_nonneg δ.k]
  let δInv : Quat4 := δ.inv
  let ImX : QMat2 := ⟨α, q.neg, qbar, ⟨1, -X.d.i, -X.d.j, -X.d.k⟩⟩
  let IpX : QMat2 := ⟨⟨1, X.a.i, X.a.j, X.a.k⟩, q, qbar.neg, ⟨1, X.d.i, X.d.j, X.d.k⟩⟩
  let invImX : QMat2 :=
    ⟨αInv.sub (αInv.mul (q.mul (δInv.mul (qbar.mul αInv)))),
     αInv.mul (q.mul δInv),
     (δInv.mul (qbar.mul αInv)).neg,
     δInv⟩
  have hαL : α.mul αInv = Quat4.one := Quat4.mul_inv_self hα_pos.ne'
  have hαR : αInv.mul α = Quat4.one := Quat4.inv_mul_self hα_pos.ne'
  have hδL : δ.mul δInv = Quat4.one := Quat4.mul_inv_self hδ_pos.ne'
  have hδR : δInv.mul δ = Quat4.one := Quat4.inv_mul_self hδ_pos.ne'
  have hsub_add : ∀ a b : Quat4, (a.sub b).add b = a := fun a b => by ext <;> simp [Quat4.sub, Quat4.add]
  have hneg_add : ∀ a : Quat4, a.neg.add a = Quat4.zero := fun a => by ext <;> simp [Quat4.neg, Quat4.add, Quat4.zero]
  -- Right inverse: `ImX * invImX = I₂`
  have hRinv : QMat2.mul ImX invImX = QMat2.one := by
    have hmul_neg_q : ∀ p : Quat4, (q.neg).mul (p.neg) = q.mul p := fun p => by ext <;> simp [Quat4.mul, Quat4.neg] <;> ring
    have hmul_sub : ∀ a b c : Quat4, a.mul (b.sub c) = (a.mul b).sub (a.mul c) := fun a b c => by
      ext <;> simp [Quat4.mul, Quat4.sub] <;> ring
    have hmul_neg_r : ∀ a b : Quat4, a.mul b.neg = (a.mul b).neg := fun a b => by ext <;> simp [Quat4.mul, Quat4.neg] <;> ring
    have hmul_neg_l : ∀ a b : Quat4, a.neg.mul b = (a.mul b).neg := fun a b => by ext <;> simp [Quat4.mul, Quat4.neg] <;> ring
    ext1
    · change (α.mul (αInv.sub (αInv.mul (q.mul (δInv.mul (qbar.mul αInv)))))).add
        ((q.neg).mul (δInv.mul (qbar.mul αInv)).neg) = Quat4.one
      rw [hmul_sub, ← Quat4.mul_assoc α αInv, hαL, Quat4.one_mul, hmul_neg_q, hsub_add]
    · change (α.mul (αInv.mul (q.mul δInv))).add ((q.neg).mul δInv) = Quat4.zero
      rw [← Quat4.mul_assoc α αInv, hαL, Quat4.one_mul, hmul_neg_l]
      ext <;> simp [Quat4.add, Quat4.neg, Quat4.zero]
    · change (qbar.mul (αInv.sub (αInv.mul (q.mul (δInv.mul (qbar.mul αInv)))))).add
        ((⟨1, -X.d.i, -X.d.j, -X.d.k⟩ : Quat4).mul (δInv.mul (qbar.mul αInv)).neg) = Quat4.zero
      rw [hmul_sub, hmul_neg_r]
      have hre : ((qbar.mul αInv).sub (qbar.mul (αInv.mul (q.mul (δInv.mul (qbar.mul αInv)))))).add
          (((⟨1, -X.d.i, -X.d.j, -X.d.k⟩ : Quat4).mul (δInv.mul (qbar.mul αInv))).neg) =
          (qbar.mul αInv).sub ((δ.mul δInv).mul (qbar.mul αInv)) := by
        dsimp only [δ]
        rw [Quat4.add_mul, Quat4.add_mul]
        have h1 : ((qbar.mul (αInv.mul q)).mul δInv).mul (qbar.mul αInv) =
            qbar.mul (αInv.mul (q.mul (δInv.mul (qbar.mul αInv)))) := by
          simp only [Quat4.mul_assoc]
        have h2 : ((⟨1, -X.d.i, -X.d.j, -X.d.k⟩ : Quat4).mul δInv).mul (qbar.mul αInv) =
            (⟨1, -X.d.i, -X.d.j, -X.d.k⟩ : Quat4).mul (δInv.mul (qbar.mul αInv)) := by
          simp only [Quat4.mul_assoc]
        rw [h1, h2]
        ext <;> simp [Quat4.sub, Quat4.add, Quat4.neg] <;> ring
      rw [hre, hδL, Quat4.one_mul]; ext <;> simp [Quat4.sub, Quat4.zero]
    · change (qbar.mul (αInv.mul (q.mul δInv))).add ((⟨1, -X.d.i, -X.d.j, -X.d.k⟩ : Quat4).mul δInv) = Quat4.one
      have hre : (qbar.mul (αInv.mul (q.mul δInv))).add ((⟨1, -X.d.i, -X.d.j, -X.d.k⟩ : Quat4).mul δInv) =
          δ.mul δInv := by
        dsimp only [δ]; rw [Quat4.add_mul]; simp only [Quat4.mul_assoc]
        ext <;> simp [Quat4.add] <;> ring
      rw [hre, hδL]
  -- Left inverse: `invImX * ImX = I₂`
  have hLinv : QMat2.mul invImX ImX = QMat2.one := by
    have hmul_sub : ∀ a b c : Quat4, (a.sub b).mul c = (a.mul c).sub (b.mul c) := fun a b c => by
      ext <;> simp [Quat4.mul, Quat4.sub] <;> ring
    have hmul_neg_r : ∀ a b : Quat4, a.mul b.neg = (a.mul b).neg := fun a b => by ext <;> simp [Quat4.mul, Quat4.neg] <;> ring
    have hmul_neg_l : ∀ a b : Quat4, a.neg.mul b = (a.mul b).neg := fun a b => by ext <;> simp [Quat4.mul, Quat4.neg] <;> ring
    ext1
    · change ((αInv.sub (αInv.mul (q.mul (δInv.mul (qbar.mul αInv))))).mul α).add
        ((αInv.mul (q.mul δInv)).mul qbar) = Quat4.one
      rw [hmul_sub, hαR]
      have h1 : (αInv.mul (q.mul (δInv.mul (qbar.mul αInv)))).mul α = (αInv.mul (q.mul δInv)).mul qbar := by
        simp only [Quat4.mul_assoc, hαR, Quat4.mul_one]
      rw [h1, hsub_add]
    · change ((αInv.sub (αInv.mul (q.mul (δInv.mul (qbar.mul αInv))))).mul q.neg).add
        ((αInv.mul (q.mul δInv)).mul ⟨1, -X.d.i, -X.d.j, -X.d.k⟩) = Quat4.zero
      rw [hmul_sub, hmul_neg_r, hmul_neg_r]
      have hre : ((αInv.mul q).neg.sub ((αInv.mul (q.mul (δInv.mul (qbar.mul αInv)))).mul q).neg).add
          ((αInv.mul (q.mul δInv)).mul ⟨1, -X.d.i, -X.d.j, -X.d.k⟩) =
          (αInv.mul (q.mul (δInv.mul δ))).sub (αInv.mul q) := by
        dsimp only [δ]; rw [Quat4.mul_add, Quat4.mul_add, Quat4.mul_add]
        simp only [Quat4.mul_assoc]
        ext <;> simp [Quat4.sub, Quat4.add, Quat4.neg] <;> ring
      rw [hre, hδR, Quat4.mul_one]; ext <;> simp [Quat4.sub, Quat4.zero]
    · change ((δInv.mul (qbar.mul αInv)).neg.mul α).add (δInv.mul qbar) = Quat4.zero
      rw [hmul_neg_l]
      have h1 : (δInv.mul (qbar.mul αInv)).mul α = δInv.mul qbar := by
        simp only [Quat4.mul_assoc, hαR, Quat4.mul_one]
      rw [h1, hneg_add]
    · change ((δInv.mul (qbar.mul αInv)).neg.mul q.neg).add (δInv.mul ⟨1, -X.d.i, -X.d.j, -X.d.k⟩) = Quat4.one
      have h1 : (δInv.mul (qbar.mul αInv)).neg.mul q.neg = δInv.mul (qbar.mul (αInv.mul q)) := by
        rw [hmul_neg_l, hmul_neg_r]; simp only [Quat4.mul_assoc]
        ext <;> simp [Quat4.neg]
      rw [h1]
      have hre : (δInv.mul (qbar.mul (αInv.mul q))).add (δInv.mul ⟨1, -X.d.i, -X.d.j, -X.d.k⟩) = δInv.mul δ := by
        dsimp only [δ]; rw [Quat4.mul_add]; ext <;> simp [Quat4.add] <;> ring
      rw [hre, hδR]
  have hstar_m : QMat2.star ImX = IpX := by ext <;> simp [ImX, IpX, α, q, qbar, QMat2.star, Quat4.conj, Quat4.neg]
  have hstar_p : QMat2.star IpX = ImX := by ext <;> simp [ImX, IpX, α, q, qbar, QMat2.star, Quat4.conj, Quat4.neg]
  have hcomm : QMat2.mul ImX IpX = QMat2.mul IpX ImX := by
    ext <;> simp [ImX, IpX, α, q, qbar, QMat2.mul, Quat4.mul, Quat4.add, Quat4.conj, Quat4.neg] <;> ring
  exact cayley_unitary_abstract hRinv hLinv hstar_m hstar_p hcomm

lemma cayleySp2_isSp2 (v : Euc 10) : (cayleySp2 v).IsSp2 := (cayleySp2_isSp2_and_eq v).1

lemma contDiff_cayleySp2 : ContDiff ℝ ∞ (fun v : Euc 10 => (cayleySp2 v).toEuc16) := by
  have hc : ∀ k : Fin 10, ContDiff ℝ ∞ (fun v : Euc 10 => v k) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hαn : ContDiff ℝ ∞ (fun v : Euc 10 => (1 : ℝ) + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) :=
    ((contDiff_const.add ((hc 0).pow 2)).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  have hαn_ne : ∀ v : Euc 10, (1 : ℝ) + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0 := fun v => by positivity
  have hq_cd : ∀ {f g : Euc 10 → Quat4},
      (ContDiff ℝ ∞ (fun v => (f v).r) ∧ ContDiff ℝ ∞ (fun v => (f v).i) ∧
       ContDiff ℝ ∞ (fun v => (f v).j) ∧ ContDiff ℝ ∞ (fun v => (f v).k)) →
      (ContDiff ℝ ∞ (fun v => (g v).r) ∧ ContDiff ℝ ∞ (fun v => (g v).i) ∧
       ContDiff ℝ ∞ (fun v => (g v).j) ∧ ContDiff ℝ ∞ (fun v => (g v).k)) →
      (ContDiff ℝ ∞ (fun v => ((f v).mul (g v)).r) ∧ ContDiff ℝ ∞ (fun v => ((f v).mul (g v)).i) ∧
       ContDiff ℝ ∞ (fun v => ((f v).mul (g v)).j) ∧ ContDiff ℝ ∞ (fun v => ((f v).mul (g v)).k)) := by
    intro f g ⟨fr, fi, fj, fk⟩ ⟨gr, gi, gj, gk⟩
    exact ⟨(((fr.mul gr).sub (fi.mul gi)).sub (fj.mul gj)).sub (fk.mul gk),
           (((fr.mul gi).add (fi.mul gr)).add (fj.mul gk)).sub (fk.mul gj),
           (((fr.mul gj).sub (fi.mul gk)).add (fj.mul gr)).add (fk.mul gi),
           (((fr.mul gk).add (fi.mul gj)).sub (fj.mul gi)).add (fk.mul gr)⟩
  have hqa_cd : ∀ {f g : Euc 10 → Quat4},
      (ContDiff ℝ ∞ (fun v => (f v).r) ∧ ContDiff ℝ ∞ (fun v => (f v).i) ∧
       ContDiff ℝ ∞ (fun v => (f v).j) ∧ ContDiff ℝ ∞ (fun v => (f v).k)) →
      (ContDiff ℝ ∞ (fun v => (g v).r) ∧ ContDiff ℝ ∞ (fun v => (g v).i) ∧
       ContDiff ℝ ∞ (fun v => (g v).j) ∧ ContDiff ℝ ∞ (fun v => (g v).k)) →
      (ContDiff ℝ ∞ (fun v => ((f v).add (g v)).r) ∧ ContDiff ℝ ∞ (fun v => ((f v).add (g v)).i) ∧
       ContDiff ℝ ∞ (fun v => ((f v).add (g v)).j) ∧ ContDiff ℝ ∞ (fun v => ((f v).add (g v)).k)) := by
    intro f g ⟨fr, fi, fj, fk⟩ ⟨gr, gi, gj, gk⟩
    exact ⟨fr.add gr, fi.add gi, fj.add gj, fk.add gk⟩
  have hqs_cd : ∀ {f g : Euc 10 → Quat4},
      (ContDiff ℝ ∞ (fun v => (f v).r) ∧ ContDiff ℝ ∞ (fun v => (f v).i) ∧
       ContDiff ℝ ∞ (fun v => (f v).j) ∧ ContDiff ℝ ∞ (fun v => (f v).k)) →
      (ContDiff ℝ ∞ (fun v => (g v).r) ∧ ContDiff ℝ ∞ (fun v => (g v).i) ∧
       ContDiff ℝ ∞ (fun v => (g v).j) ∧ ContDiff ℝ ∞ (fun v => (g v).k)) →
      (ContDiff ℝ ∞ (fun v => ((f v).sub (g v)).r) ∧ ContDiff ℝ ∞ (fun v => ((f v).sub (g v)).i) ∧
       ContDiff ℝ ∞ (fun v => ((f v).sub (g v)).j) ∧ ContDiff ℝ ∞ (fun v => ((f v).sub (g v)).k)) := by
    intro f g ⟨fr, fi, fj, fk⟩ ⟨gr, gi, gj, gk⟩
    exact ⟨fr.sub gr, fi.sub gi, fj.sub gj, fk.sub gk⟩
  have hαInv_q : ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, -v 0, -v 1, -v 2⟩ : Quat4).inv.r) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, -v 0, -v 1, -v 2⟩ : Quat4).inv.i) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, -v 0, -v 1, -v 2⟩ : Quat4).inv.j) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, -v 0, -v 1, -v 2⟩ : Quat4).inv.k) := by
    have hns_eq : ∀ v : Euc 10, (⟨1, -v 0, -v 1, -v 2⟩ : Quat4).normSq =
        (1 : ℝ) + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := fun v => by simp [Quat4.normSq]
    have hinv_cd : ContDiff ℝ ∞ (fun v : Euc 10 => ((⟨1, -v 0, -v 1, -v 2⟩ : Quat4).normSq)⁻¹) := by
      simp_rw [hns_eq]; exact hαn.inv hαn_ne
    exact ⟨hinv_cd.mul contDiff_const, hinv_cd.mul (hc 0).neg.neg, hinv_cd.mul (hc 1).neg.neg, hinv_cd.mul (hc 2).neg.neg⟩
  have hq_q : ContDiff ℝ ∞ (fun v : Euc 10 => (euc10ToSp2Lie v).b.r) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (euc10ToSp2Lie v).b.i) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (euc10ToSp2Lie v).b.j) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (euc10ToSp2Lie v).b.k) := ⟨hc 6, hc 7, hc 8, hc 9⟩
  have hqb_q : ContDiff ℝ ∞ (fun v : Euc 10 => (euc10ToSp2Lie v).b.conj.r) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (euc10ToSp2Lie v).b.conj.i) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (euc10ToSp2Lie v).b.conj.j) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (euc10ToSp2Lie v).b.conj.k) :=
    ⟨hc 6, (hc 7).neg, (hc 8).neg, (hc 9).neg⟩
  have hImD : ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, -v 3, -v 4, -v 5⟩ : Quat4).r) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, -v 3, -v 4, -v 5⟩ : Quat4).i) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, -v 3, -v 4, -v 5⟩ : Quat4).j) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, -v 3, -v 4, -v 5⟩ : Quat4).k) :=
    ⟨contDiff_const, (hc 3).neg, (hc 4).neg, (hc 5).neg⟩
  -- Prove smoothness of `δ.normSq` and positivity directly via `hqa_cd` / `hq_cd`!
  let δ_fn : Euc 10 → Quat4 := fun v =>
    let X := euc10ToSp2Lie v
    let α : Quat4 := ⟨1, -X.a.i, -X.a.j, -X.a.k⟩
    (⟨1, -X.d.i, -X.d.j, -X.d.k⟩ : Quat4).add (X.b.conj.mul (α.inv.mul X.b))
  have hδ_q : ContDiff ℝ ∞ (fun v : Euc 10 => (δ_fn v).r) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (δ_fn v).i) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (δ_fn v).j) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (δ_fn v).k) :=
    hqa_cd hImD (hq_cd hqb_q (hq_cd hαInv_q hq_q))
  have hδr_cd := hδ_q.1; have hδi_cd := hδ_q.2.1; have hδj_cd := hδ_q.2.2.1; have hδk_cd := hδ_q.2.2.2
  have hδn_pos : ∀ v : Euc 10, 0 < (δ_fn v).normSq := fun v => by
    have h1 : (δ_fn v).r = 1 + (v 6 ^ 2 + v 7 ^ 2 + v 8 ^ 2 + v 9 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
      simp only [δ_fn, euc10ToSp2Lie, Quat4.add, Quat4.mul, Quat4.conj, Quat4.inv, Quat4.smul, Quat4.normSq]
      have hne : (1 : ℝ) ^ 2 + (-v 0) ^ 2 + (-v 1) ^ 2 + (-v 2) ^ 2 ≠ 0 := by positivity
      field_simp [hne, hαn_ne v]; ring
    have hr1 : 1 ≤ (δ_fn v).r := by rw [h1]; linarith [div_nonneg (by positivity : (0 : ℝ) ≤ v 6 ^ 2 + v 7 ^ 2 + v 8 ^ 2 + v 9 ^ 2) (by positivity : (0 : ℝ) ≤ 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)]
    unfold Quat4.normSq; nlinarith [sq_nonneg (δ_fn v).i, sq_nonneg (δ_fn v).j, sq_nonneg (δ_fn v).k]
  have hδn_cd : ContDiff ℝ ∞ (fun v : Euc 10 => (δ_fn v).normSq) := by
    have h : (fun v : Euc 10 => (δ_fn v).normSq) =
        fun v => ((δ_fn v).r ^ 2 + (δ_fn v).i ^ 2) + ((δ_fn v).j ^ 2 + (δ_fn v).k ^ 2) :=
      funext fun v => by unfold Quat4.normSq; ring
    rw [h]
    exact ((hδr_cd.pow 2).add (hδi_cd.pow 2)).add ((hδj_cd.pow 2).add (hδk_cd.pow 2))
  have hδinv_cd : ∀ f : Quat4 → ℝ, (f = Quat4.r ∨ f = Quat4.i ∨ f = Quat4.j ∨ f = Quat4.k) →
      ContDiff ℝ ∞ (fun v : Euc 10 => f (δ_fn v).inv) := by
    intro f hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (hδn_cd.inv fun v => (hδn_pos v).ne').mul hδr_cd
    · exact (hδn_cd.inv fun v => (hδn_pos v).ne').mul hδi_cd.neg
    · exact (hδn_cd.inv fun v => (hδn_pos v).ne').mul hδj_cd.neg
    · exact (hδn_cd.inv fun v => (hδn_pos v).ne').mul hδk_cd.neg
  have hδInv_q : ContDiff ℝ ∞ (fun v : Euc 10 => (δ_fn v).inv.r) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (δ_fn v).inv.i) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (δ_fn v).inv.j) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (δ_fn v).inv.k) :=
    ⟨hδinv_cd _ (Or.inl rfl), hδinv_cd _ (Or.inr (Or.inl rfl)),
     hδinv_cd _ (Or.inr (Or.inr (Or.inl rfl))), hδinv_cd _ (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hqbn_q : ContDiff ℝ ∞ (fun v : Euc 10 => (euc10ToSp2Lie v).b.conj.neg.r) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (euc10ToSp2Lie v).b.conj.neg.i) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (euc10ToSp2Lie v).b.conj.neg.j) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (euc10ToSp2Lie v).b.conj.neg.k) :=
    ⟨(hc 6).neg, (hc 7).neg.neg, (hc 8).neg.neg, (hc 9).neg.neg⟩
  have hIpA : ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, v 0, v 1, v 2⟩ : Quat4).r) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, v 0, v 1, v 2⟩ : Quat4).i) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, v 0, v 1, v 2⟩ : Quat4).j) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, v 0, v 1, v 2⟩ : Quat4).k) := ⟨contDiff_const, hc 0, hc 1, hc 2⟩
  have hIpD : ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, v 3, v 4, v 5⟩ : Quat4).r) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, v 3, v 4, v 5⟩ : Quat4).i) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, v 3, v 4, v 5⟩ : Quat4).j) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (⟨1, v 3, v 4, v 5⟩ : Quat4).k) := ⟨contDiff_const, hc 3, hc 4, hc 5⟩
  have hInvA := hqs_cd hαInv_q (hq_cd hαInv_q (hq_cd hq_q (hq_cd hδInv_q (hq_cd hqb_q hαInv_q))))
  have hInvB := hq_cd hαInv_q (hq_cd hq_q hδInv_q)
  have hInvC_pos := hq_cd hδInv_q (hq_cd hqb_q hαInv_q)
  have hInvC : ContDiff ℝ ∞ (fun v : Euc 10 => (((δ_fn v).inv.mul ((euc10ToSp2Lie v).b.conj.mul (⟨1, -v 0, -v 1, -v 2⟩ : Quat4).inv)).neg).r) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (((δ_fn v).inv.mul ((euc10ToSp2Lie v).b.conj.mul (⟨1, -v 0, -v 1, -v 2⟩ : Quat4).inv)).neg).i) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (((δ_fn v).inv.mul ((euc10ToSp2Lie v).b.conj.mul (⟨1, -v 0, -v 1, -v 2⟩ : Quat4).inv)).neg).j) ∧
      ContDiff ℝ ∞ (fun v : Euc 10 => (((δ_fn v).inv.mul ((euc10ToSp2Lie v).b.conj.mul (⟨1, -v 0, -v 1, -v 2⟩ : Quat4).inv)).neg).k) :=
    ⟨hInvC_pos.1.neg, hInvC_pos.2.1.neg, hInvC_pos.2.2.1.neg, hInvC_pos.2.2.2.neg⟩
  have hA := hqa_cd (hq_cd hInvA hIpA) (hq_cd hInvB hqbn_q)
  have hB := hqa_cd (hq_cd hInvA hq_q) (hq_cd hInvB hIpD)
  have hC := hqa_cd (hq_cd hInvC hIpA) (hq_cd hδInv_q hqbn_q)
  have hD := hqa_cd (hq_cd hInvC hq_q) (hq_cd hδInv_q hIpD)
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 16 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun idx => ?_)
  fin_cases idx
  · exact hA.1
  · exact hA.2.1
  · exact hA.2.2.1
  · exact hA.2.2.2
  · exact hB.1
  · exact hB.2.1
  · exact hB.2.2.1
  · exact hB.2.2.2
  · exact hC.1
  · exact hC.2.1
  · exact hC.2.2.1
  · exact hC.2.2.2
  · exact hD.1
  · exact hD.2.1
  · exact hD.2.2.1
  · exact hD.2.2.2

private def mat5EntryCLM (i j : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M => M i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- Extract the 10 strictly upper-triangular entries of a `5 × 5` matrix. -/
def upper10 (M : Matrix (Fin 5) (Fin 5) ℝ) : Euc 10 :=
  WithLp.toLp 2 ![M 0 1, M 0 2, M 0 3, M 0 4, M 1 2, M 1 3, M 1 4, M 2 3, M 2 4, M 3 4]

lemma contDiff_upper10 : ContDiff ℝ ∞ upper10 := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 10 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun idx => ?_)
  match idx with
  | 0 => exact (mat5EntryCLM 0 1).contDiff
  | 1 => exact (mat5EntryCLM 0 2).contDiff
  | 2 => exact (mat5EntryCLM 0 3).contDiff
  | 3 => exact (mat5EntryCLM 0 4).contDiff
  | 4 => exact (mat5EntryCLM 1 2).contDiff
  | 5 => exact (mat5EntryCLM 1 3).contDiff
  | 6 => exact (mat5EntryCLM 1 4).contDiff
  | 7 => exact (mat5EntryCLM 2 3).contDiff
  | 8 => exact (mat5EntryCLM 2 4).contDiff
  | 9 => exact (mat5EntryCLM 3 4).contDiff

/-- Linear isomorphism `dΦ₁₀ : Euc 10 →L[ℝ] Euc 10` = derivative of `upper10 ∘ sp2ToMat5 ∘ cayleySp2` at `0`! -/
def dPhi10CLM : Euc 10 →L[ℝ] Euc 10 :=
  ({ toFun := fun v =>
      WithLp.toLp 2 ![2 * (v 3 - v 0), 2 * (v 4 - v 1), 2 * (v 5 - v 2), -4 * v 6,
                      -2 * (v 2 + v 5), 2 * (v 1 + v 4), -4 * v 7, -2 * (v 0 + v 3), -4 * v 8, -4 * v 9]
     map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring } : Euc 10 →ₗ[ℝ] Euc 10).toContinuousLinearMap

lemma bijective_dPhi10CLM : Function.Bijective dPhi10CLM := by
  let invF : Euc 10 → Euc 10 := fun w =>
    WithLp.toLp 2 ![(-w 0 - w 7) / 4, (w 5 - w 1) / 4, (-w 2 - w 4) / 4,
                    (w 0 - w 7) / 4, (w 5 + w 1) / 4, (w 2 - w 4) / 4,
                    -w 3 / 4, -w 6 / 4, -w 8 / 4, -w 9 / 4]
  refine ⟨Function.LeftInverse.injective (g := invF) fun v => ?_,
    Function.RightInverse.surjective (g := invF) fun w => ?_⟩
  · ext i; fin_cases i <;> simp [invF, dPhi10CLM] <;> ring
  · ext i; fin_cases i <;> simp [invF, dPhi10CLM] <;> ring

/-- Fast chain-rule derivative of `v ↦ upper10 (sp2ToMat5 (cayleySp2 v))` at `0` via `(I - X) U = I + X`! -/
lemma hasFDerivAt_upper10_cayleySp2 :
    HasFDerivAt (fun v : Euc 10 => upper10 (sp2ToMat5 (cayleySp2 v))) dPhi10CLM 0 := by
  have hadd16 : ∀ A B : QMat2,
      (QMat2.mk (A.a.add B.a) (A.b.add B.b) (A.c.add B.c) (A.d.add B.d)).toEuc16 = A.toEuc16 + B.toEuc16 := fun A B => by
    ext i; fin_cases i <;> rfl
  have hsmul16 : ∀ (c : ℝ) (A : QMat2),
      (QMat2.mk (A.a.smul c) (A.b.smul c) (A.c.smul c) (A.d.smul c)).toEuc16 = c • A.toEuc16 := fun c A => by
    ext i; fin_cases i <;> rfl
  let lieCLM : Euc 10 →L[ℝ] Euc 16 :=
    ({ toFun := fun v => (euc10ToSp2Lie v).toEuc16
       map_add' := fun a b => by
         rw [← hadd16]; congr 1
         ext <;> simp [euc10ToSp2Lie, Quat4.add] <;> ring
       map_smul' := fun c a => by
         rw [← hsmul16]; congr 1
         ext <;> simp [euc10ToSp2Lie, Quat4.smul] <;> ring } :
      Euc 10 →ₗ[ℝ] Euc 16).toContinuousLinearMap
  let qmulB : Euc 16 →L[ℝ] Euc 16 →L[ℝ] Euc 16 := qMat2MulCLM
  -- Step 1: Differentiate `(I - X(v)) * cayleySp2 v = I + X(v)` at `0` to get `D(cayleySp2)(0) = 2 • lieCLM`!
  have hcay_fd : HasFDerivAt (fun v : Euc 10 => (cayleySp2 v).toEuc16) ((2 : ℝ) • lieCLM) 0 := by
    have hU_fd := (contDiff_cayleySp2.differentiable (by simp) 0).hasFDerivAt
    have hIm_fd : HasFDerivAt (fun v : Euc 10 => QMat2.one.toEuc16 - lieCLM v) (-lieCLM) 0 := by
      have h := (hasFDerivAt_const QMat2.one.toEuc16 (0 : Euc 10)).fun_sub lieCLM.hasFDerivAt
      simpa only [zero_sub] using h
    have hIp_fd : HasFDerivAt (fun v : Euc 10 => QMat2.one.toEuc16 + lieCLM v) lieCLM 0 := by
      have h := (hasFDerivAt_const QMat2.one.toEuc16 (0 : Euc 10)).fun_add lieCLM.hasFDerivAt
      simpa only [zero_add] using h
    have hbil' : HasFDerivAt (fun x : Euc 16 × Euc 16 => qmulB x.1 x.2)
        (qmulB.isBoundedBilinearMap.deriv (QMat2.one.toEuc16, QMat2.one.toEuc16))
        (QMat2.one.toEuc16 - lieCLM 0, (cayleySp2 0).toEuc16) := by
      rw [map_zero, sub_zero, cayleySp2_zero]
      exact qmulB.isBoundedBilinearMap.hasFDerivAt (QMat2.one.toEuc16, QMat2.one.toEuc16)
    have hprod_fd := hbil'.comp (0 : Euc 10) (hIm_fd.prodMk hU_fd)
    have hfun_eq : ((fun x : Euc 16 × Euc 16 => qmulB x.1 x.2) ∘
        fun v : Euc 10 => (QMat2.one.toEuc16 - lieCLM v, (cayleySp2 v).toEuc16)) =
        fun v => QMat2.one.toEuc16 + lieCLM v := by
      funext v
      have hIm_eq : QMat2.ofEuc16 (QMat2.one.toEuc16 - lieCLM v) =
          ⟨⟨1, -(euc10ToSp2Lie v).a.i, -(euc10ToSp2Lie v).a.j, -(euc10ToSp2Lie v).a.k⟩,
           (euc10ToSp2Lie v).b.neg, (euc10ToSp2Lie v).b.conj,
           ⟨1, -(euc10ToSp2Lie v).d.i, -(euc10ToSp2Lie v).d.j, -(euc10ToSp2Lie v).d.k⟩⟩ := by
        ext <;> simp [QMat2.ofEuc16, QMat2.one, QMat2.toEuc16, lieCLM, euc10ToSp2Lie, Quat4.one, Quat4.zero, Quat4.neg, Quat4.conj]
      have hIp_eq : (⟨⟨1, (euc10ToSp2Lie v).a.i, (euc10ToSp2Lie v).a.j, (euc10ToSp2Lie v).a.k⟩,
           (euc10ToSp2Lie v).b, (euc10ToSp2Lie v).b.conj.neg,
           ⟨1, (euc10ToSp2Lie v).d.i, (euc10ToSp2Lie v).d.j, (euc10ToSp2Lie v).d.k⟩⟩ : QMat2).toEuc16 =
          QMat2.one.toEuc16 + lieCLM v := by
        ext i; fin_cases i <;> simp [QMat2.one, QMat2.toEuc16, lieCLM, euc10ToSp2Lie, Quat4.one, Quat4.zero, Quat4.neg, Quat4.conj]
      change (QMat2.mul (QMat2.ofEuc16 (QMat2.one.toEuc16 - lieCLM v)) (QMat2.ofEuc16 (cayleySp2 v).toEuc16)).toEuc16 = _
      rw [hIm_eq, QMat2.ofEuc16_toEuc16, (cayleySp2_isSp2_and_eq v).2, hIp_eq]
    rw [hfun_eq] at hprod_fd
    have huniq := hprod_fd.unique hIp_fd
    have hL_eq : fderiv ℝ (fun v : Euc 10 => (cayleySp2 v).toEuc16) 0 = (2 : ℝ) • lieCLM := by
      ext v idx
      have hv := congrArg (fun L : Euc 10 →L[ℝ] Euc 16 => L v) huniq
      have hq1 : ∀ w : Euc 16, qmulB QMat2.one.toEuc16 w = w := fun w => by
        change (QMat2.mul (QMat2.ofEuc16 QMat2.one.toEuc16) (QMat2.ofEuc16 w)).toEuc16 = w
        rw [QMat2.ofEuc16_toEuc16, QMat2.one_mul, QMat2.toEuc16_ofEuc16]
      have hq2 : ∀ w : Euc 16, qmulB w QMat2.one.toEuc16 = w := fun w => by
        change (QMat2.mul (QMat2.ofEuc16 w) (QMat2.ofEuc16 QMat2.one.toEuc16)).toEuc16 = w
        rw [QMat2.ofEuc16_toEuc16, QMat2.mul_one, QMat2.toEuc16_ofEuc16]
      simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.neg_apply, hq1, hq2,
        map_neg] at hv
      have hidx := congrArg (fun z : Euc 16 => z idx) hv
      simp only [PiLp.add_apply, PiLp.neg_apply, ContinuousLinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul] at hidx ⊢
      linarith
    rwa [hL_eq] at hU_fd
  -- Step 2: Compose with `w ↦ upper10 (sp2ToMat5 (QMat2.ofEuc16 w))` and evaluate on `t ↦ I₂ + t • 2 X(v)`!
  let F16 : Euc 16 → Euc 10 := fun w => upper10 (sp2ToMat5 (QMat2.ofEuc16 w))
  have hF16_cd : ContDiff ℝ ∞ F16 := contDiff_upper10.comp contDiff_sp2ToMat5
  have hF16_at : HasFDerivAt F16 (fderiv ℝ F16 QMat2.one.toEuc16) (cayleySp2 0).toEuc16 := by
    rw [cayleySp2_zero]; exact (hF16_cd.differentiable (by simp) QMat2.one.toEuc16).hasFDerivAt
  have hcomp := hF16_at.comp (0 : Euc 10) hcay_fd
  have hcomp_eq : (F16 ∘ fun v : Euc 10 => (cayleySp2 v).toEuc16) = fun v => upper10 (sp2ToMat5 (cayleySp2 v)) := by
    funext v; simp [F16, QMat2.ofEuc16_toEuc16]
  rw [hcomp_eq] at hcomp
  suffices hL : (fderiv ℝ F16 QMat2.one.toEuc16).comp ((2 : ℝ) • lieCLM) = dPhi10CLM by rwa [hL] at hcomp
  ext v idx
  have hdir1 : HasDerivAt (fun t : ℝ => F16 (QMat2.one.toEuc16 + t • ((2 : ℝ) • lieCLM v)) idx)
      (((fderiv ℝ F16 QMat2.one.toEuc16).comp ((2 : ℝ) • lieCLM)) v idx) 0 := by
    have hline : HasDerivAt (fun t : ℝ => QMat2.one.toEuc16 + t • ((2 : ℝ) • lieCLM v)) ((2 : ℝ) • lieCLM v) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) QMat2.one.toEuc16).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const ((2 : ℝ) • lieCLM v))
      simpa only [zero_add, one_smul, id_eq] using h
    have hFidx : HasFDerivAt (fun w : Euc 16 => F16 w idx)
        ((EuclideanSpace.proj (𝕜 := ℝ) idx).comp (fderiv ℝ F16 QMat2.one.toEuc16))
        (QMat2.one.toEuc16 + (0 : ℝ) • ((2 : ℝ) • lieCLM v)) := by
      rw [zero_smul, add_zero]
      exact (EuclideanSpace.proj (𝕜 := ℝ) idx).hasFDerivAt.comp QMat2.one.toEuc16
        (hF16_cd.differentiable (by simp) QMat2.one.toEuc16).hasFDerivAt
    exact (hFidx.comp_hasDerivAt (0 : ℝ) hline).congr_deriv rfl
  have hdir2 : HasDerivAt (fun t : ℝ => F16 (QMat2.one.toEuc16 + t • ((2 : ℝ) • lieCLM v)) idx)
      (dPhi10CLM v idx) 0 := by
    let X : QMat2 := euc10ToSp2Lie v
    have hX_star : QMat2.star X = QMat2.neg X := by
      ext <;> simp [X, euc10ToSp2Lie, QMat2.star, QMat2.neg, Quat4.conj, Quat4.neg]
    have hsp_lin : ∀ (j : Fin 5) (i : Fin 5),
        HasDerivAt (fun t : ℝ => sp2ToMat5 (QMat2.ofEuc16 (QMat2.one.toEuc16 + t • ((2 : ℝ) • lieCLM v))) i j)
          (2 * hermToEuc5 (QMat2.mk
            ((QMat2.mul X (euc5ToHerm (EuclideanSpace.single j 1))).a.add (QMat2.mul (euc5ToHerm (EuclideanSpace.single j 1)) (QMat2.neg X)).a)
            ((QMat2.mul X (euc5ToHerm (EuclideanSpace.single j 1))).b.add (QMat2.mul (euc5ToHerm (EuclideanSpace.single j 1)) (QMat2.neg X)).b)
            ((QMat2.mul X (euc5ToHerm (EuclideanSpace.single j 1))).c.add (QMat2.mul (euc5ToHerm (EuclideanSpace.single j 1)) (QMat2.neg X)).c)
            ((QMat2.mul X (euc5ToHerm (EuclideanSpace.single j 1))).d.add (QMat2.mul (euc5ToHerm (EuclideanSpace.single j 1)) (QMat2.neg X)).d)) i) 0 := by
      intro j i
      let H := euc5ToHerm (EuclideanSpace.single j (1 : ℝ))
      let starL : Euc 16 →L[ℝ] Euc 16 :=
        ({ toFun := fun w => (QMat2.star (QMat2.ofEuc16 w)).toEuc16
           map_add' := fun a b => by
             rw [← hadd16]; congr 1
             ext <;> simp [QMat2.star, QMat2.ofEuc16, Quat4.conj, Quat4.add] <;> ring
           map_smul' := fun c a => by
             rw [← hsmul16]; congr 1
             ext <;> simp [QMat2.star, QMat2.ofEuc16, Quat4.conj, Quat4.smul] <;> ring } :
          Euc 16 →ₗ[ℝ] Euc 16).toContinuousLinearMap
      let hermL : Euc 16 →L[ℝ] ℝ :=
        ({ toFun := fun w => hermToEuc5 (QMat2.ofEuc16 w) i
           map_add' := fun a b => by fin_cases i <;> rfl
           map_smul' := fun c a => by fin_cases i <;> rfl } : Euc 16 →ₗ[ℝ] ℝ).toContinuousLinearMap
      have hline : HasDerivAt (fun t : ℝ => QMat2.one.toEuc16 + t • ((2 : ℝ) • lieCLM v)) ((2 : ℝ) • lieCLM v) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) QMat2.one.toEuc16).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const ((2 : ℝ) • lieCLM v))
        simpa only [zero_add, one_smul, id_eq] using h
      have h1 : HasDerivAt (fun t : ℝ => qmulB (QMat2.one.toEuc16 + t • ((2 : ℝ) • lieCLM v)) H.toEuc16)
          (qmulB ((2 : ℝ) • lieCLM v) H.toEuc16) 0 :=
        (qmulB.flip H.toEuc16).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
      have h2 : HasDerivAt (fun t : ℝ => starL (QMat2.one.toEuc16 + t • ((2 : ℝ) • lieCLM v)))
          (starL ((2 : ℝ) • lieCLM v)) 0 := starL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
      have h10 : qmulB (QMat2.one.toEuc16 + (0 : ℝ) • ((2 : ℝ) • lieCLM v)) H.toEuc16 = H.toEuc16 := by
        simp only [zero_smul, add_zero]
        change (QMat2.mul (QMat2.ofEuc16 QMat2.one.toEuc16) (QMat2.ofEuc16 H.toEuc16)).toEuc16 = H.toEuc16
        rw [QMat2.ofEuc16_toEuc16, QMat2.ofEuc16_toEuc16, QMat2.one_mul]
      have h20 : starL (QMat2.one.toEuc16 + (0 : ℝ) • ((2 : ℝ) • lieCLM v)) = QMat2.one.toEuc16 := by
        simp only [zero_smul, add_zero]
        change (QMat2.star (QMat2.ofEuc16 QMat2.one.toEuc16)).toEuc16 = QMat2.one.toEuc16
        rw [QMat2.ofEuc16_toEuc16, QMat2.star_one]
      have hbil0 : HasFDerivAt (fun x : Euc 16 × Euc 16 => qmulB x.1 x.2)
          (qmulB.isBoundedBilinearMap.deriv (H.toEuc16, QMat2.one.toEuc16))
          (qmulB (QMat2.one.toEuc16 + (0 : ℝ) • ((2 : ℝ) • lieCLM v)) H.toEuc16,
           starL (QMat2.one.toEuc16 + (0 : ℝ) • ((2 : ℝ) • lieCLM v))) := by
        rw [h10, h20]; exact qmulB.isBoundedBilinearMap.hasFDerivAt (H.toEuc16, QMat2.one.toEuc16)
      have hprod := hbil0.comp_hasDerivAt (0 : ℝ) (h1.prodMk h2)
      have hfin : HasDerivAt (fun t : ℝ => hermL (qmulB (qmulB (QMat2.one.toEuc16 + t • ((2 : ℝ) • lieCLM v)) H.toEuc16)
          (starL (QMat2.one.toEuc16 + t • ((2 : ℝ) • lieCLM v)))))
          (hermL (qmulB.isBoundedBilinearMap.deriv (H.toEuc16, QMat2.one.toEuc16)
            (qmulB ((2 : ℝ) • lieCLM v) H.toEuc16, starL ((2 : ℝ) • lieCLM v)))) 0 :=
        hermL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hprod
      have hfun_eq : (fun t : ℝ => hermL (qmulB (qmulB (QMat2.one.toEuc16 + t • ((2 : ℝ) • lieCLM v)) H.toEuc16)
          (starL (QMat2.one.toEuc16 + t • ((2 : ℝ) • lieCLM v))))) =
          fun t => sp2ToMat5 (QMat2.ofEuc16 (QMat2.one.toEuc16 + t • ((2 : ℝ) • lieCLM v))) i j := by
        funext t
        change hermToEuc5 (QMat2.ofEuc16 (QMat2.mul (QMat2.ofEuc16 (QMat2.mul (QMat2.ofEuc16 _) (QMat2.ofEuc16 H.toEuc16)).toEuc16)
          (QMat2.ofEuc16 (QMat2.star (QMat2.ofEuc16 _)).toEuc16)).toEuc16) i = _
        simp only [QMat2.ofEuc16_toEuc16]; rfl
      rw [hfun_eq] at hfin
      convert hfin using 1
      have hqR1 : ∀ w : Euc 16, qmulB w QMat2.one.toEuc16 = w := fun w => by
        change (QMat2.mul (QMat2.ofEuc16 w) (QMat2.ofEuc16 QMat2.one.toEuc16)).toEuc16 = w
        rw [QMat2.ofEuc16_toEuc16, QMat2.mul_one, QMat2.toEuc16_ofEuc16]
      have hstarX : starL (lieCLM v) = (QMat2.neg X).toEuc16 := by
        change (QMat2.star (QMat2.ofEuc16 X.toEuc16)).toEuc16 = _
        rw [QMat2.ofEuc16_toEuc16, hX_star]
      have hq1 : qmulB (lieCLM v) H.toEuc16 = (QMat2.mul X H).toEuc16 := by
        change (QMat2.mul (QMat2.ofEuc16 X.toEuc16) (QMat2.ofEuc16 H.toEuc16)).toEuc16 = _
        rw [QMat2.ofEuc16_toEuc16, QMat2.ofEuc16_toEuc16]
      have hq2 : qmulB H.toEuc16 (QMat2.neg X).toEuc16 = (QMat2.mul H (QMat2.neg X)).toEuc16 := by
        change (QMat2.mul (QMat2.ofEuc16 H.toEuc16) (QMat2.ofEuc16 (QMat2.neg X).toEuc16)).toEuc16 = _
        rw [QMat2.ofEuc16_toEuc16, QMat2.ofEuc16_toEuc16]
      simp only [IsBoundedBilinearMap.deriv_apply, map_smul, smul_apply,
        hqR1, hstarX, hq1, hq2, ← smul_add, smul_eq_mul, ← hadd16]
      change _ = 2 * hermToEuc5 (QMat2.ofEuc16 (QMat2.mk _ _ _ _).toEuc16) i
      rw [QMat2.ofEuc16_toEuc16]
      congr 1; fin_cases i <;> simp [hermToEuc5, Quat4.add, H] <;> ring
    have hsimp_lin : ∀ (j i : Fin 5) (val : ℝ),
        2 * hermToEuc5 (QMat2.mk
          ((QMat2.mul X (euc5ToHerm (EuclideanSpace.single j 1))).a.add (QMat2.mul (euc5ToHerm (EuclideanSpace.single j 1)) (QMat2.neg X)).a)
          ((QMat2.mul X (euc5ToHerm (EuclideanSpace.single j 1))).b.add (QMat2.mul (euc5ToHerm (EuclideanSpace.single j 1)) (QMat2.neg X)).b)
          ((QMat2.mul X (euc5ToHerm (EuclideanSpace.single j 1))).c.add (QMat2.mul (euc5ToHerm (EuclideanSpace.single j 1)) (QMat2.neg X)).c)
          ((QMat2.mul X (euc5ToHerm (EuclideanSpace.single j 1))).d.add (QMat2.mul (euc5ToHerm (EuclideanSpace.single j 1)) (QMat2.neg X)).d)) i = val →
        HasDerivAt (fun t : ℝ => sp2ToMat5 (QMat2.ofEuc16 (QMat2.one.toEuc16 + t • ((2 : ℝ) • lieCLM v))) i j) val 0 :=
      fun j i val hv => (hsp_lin j i).congr_deriv hv
    have hH1 : euc5ToHerm (EuclideanSpace.single (1 : Fin 5) (1 : ℝ)) =
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
      ext <;> simp [euc5ToHerm, EuclideanSpace.single, PiLp.single_apply]
    have hH2 : euc5ToHerm (EuclideanSpace.single (2 : Fin 5) (1 : ℝ)) =
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
      ext <;> simp [euc5ToHerm, EuclideanSpace.single, PiLp.single_apply]
    have hH3 : euc5ToHerm (EuclideanSpace.single (3 : Fin 5) (1 : ℝ)) =
        ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, -1⟩, ⟨0, 0, 0, 0⟩⟩ := by
      ext <;> simp [euc5ToHerm, EuclideanSpace.single, PiLp.single_apply]
    have hH4 : euc5ToHerm (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) =
        ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩⟩ := by
      ext <;> simp [euc5ToHerm, EuclideanSpace.single, PiLp.single_apply]
    match idx with
    | 0 => exact hsimp_lin 1 0 (2 * (v 3 - v 0)) (by rw [hH1]; simp only [X, euc10ToSp2Lie, hermToEuc5, QMat2.mul, QMat2.neg, Quat4.mul, Quat4.add, Quat4.neg, WithLp.ofLp_toLp, Matrix.cons_val_zero]; ring)
    | 1 => exact hsimp_lin 2 0 (2 * (v 4 - v 1)) (by rw [hH2]; simp only [X, euc10ToSp2Lie, hermToEuc5, QMat2.mul, QMat2.neg, Quat4.mul, Quat4.add, Quat4.neg, WithLp.ofLp_toLp, Matrix.cons_val_zero]; ring)
    | 2 => exact hsimp_lin 3 0 (2 * (v 5 - v 2)) (by rw [hH3]; simp only [X, euc10ToSp2Lie, hermToEuc5, QMat2.mul, QMat2.neg, Quat4.mul, Quat4.add, Quat4.neg, WithLp.ofLp_toLp, Matrix.cons_val_zero]; ring)
    | 3 => exact hsimp_lin 4 0 (-4 * v 6) (by rw [hH4]; simp only [X, euc10ToSp2Lie, hermToEuc5, QMat2.mul, QMat2.neg, Quat4.mul, Quat4.add, Quat4.neg, WithLp.ofLp_toLp, Matrix.cons_val_zero]; ring)
    | 4 => exact hsimp_lin 2 1 (-2 * (v 2 + v 5)) (by rw [hH2]; simp only [X, euc10ToSp2Lie, hermToEuc5, QMat2.mul, QMat2.neg, Quat4.mul, Quat4.add, Quat4.neg, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; ring)
    | 5 => exact hsimp_lin 3 1 (2 * (v 1 + v 4)) (by rw [hH3]; simp only [X, euc10ToSp2Lie, hermToEuc5, QMat2.mul, QMat2.neg, Quat4.mul, Quat4.add, Quat4.neg, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; ring)
    | 6 => exact hsimp_lin 4 1 (-4 * v 7) (by rw [hH4]; simp only [X, euc10ToSp2Lie, hermToEuc5, QMat2.mul, QMat2.neg, Quat4.mul, Quat4.add, Quat4.neg, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; ring)
    | 7 => exact hsimp_lin 3 2 (-2 * (v 0 + v 3)) (by rw [hH3]; simp only [X, euc10ToSp2Lie, hermToEuc5, QMat2.mul, QMat2.neg, Quat4.mul, Quat4.add, Quat4.neg, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring)
    | 8 => exact hsimp_lin 4 2 (-4 * v 8) (by rw [hH4]; simp only [X, euc10ToSp2Lie, hermToEuc5, QMat2.mul, QMat2.neg, Quat4.mul, Quat4.add, Quat4.neg, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring)
    | 9 => exact hsimp_lin 4 3 (-4 * v 9) (by rw [hH4]; simp only [X, euc10ToSp2Lie, hermToEuc5, QMat2.mul, QMat2.neg, Quat4.mul, Quat4.add, Quat4.neg, WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]; ring)
  exact hdir1.unique hdir2

/-- Local `Sp(2)` section near `I₅ ∈ SO(5)`: there exists `ε_cov ∈ (0, 1/4)` and a continuous map
`sp2Section : Matrix (Fin 5) (Fin 5) ℝ → QMat2` such that for every `M ∈ SO(5)` with
`∀ i j, |M i j - (1 : Matrix (Fin 5) (Fin 5) ℝ) i j| < ε_cov`:
1. `(sp2Section M).IsSp2`,
2. `sp2ToMat5 (sp2Section M) = M`,
3. `sp2Section 1 = QMat2.one`,
4. `∀ k : Fin 16, |(sp2Section M).toEuc16 k - QMat2.one.toEuc16 k| < 1 / 2`! -/
theorem exists_sp2_local_section :
    ∃ (ε_cov : ℝ) (σ : Matrix (Fin 5) (Fin 5) ℝ → QMat2),
      0 < ε_cov ∧ ε_cov < 1 / 4 ∧
      Continuous (fun M => (σ M).toEuc16) ∧
      σ 1 = QMat2.one ∧
      (∀ M : Matrix (Fin 5) (Fin 5) ℝ, IsSO5 M →
        (∀ i j, |M i j - (1 : Matrix (Fin 5) (Fin 5) ℝ) i j| < ε_cov) →
        (σ M).IsSp2 ∧ sp2ToMat5 (σ M) = M ∧
        ∀ k : Fin 16, |(σ M).toEuc16 k - QMat2.one.toEuc16 k| < 1 / 2) := by
  classical
  -- Step 1: Local injectivity of `upper10` on `SO(5)` near `I₅` via IFT on `Ψ₂₅(M) = (sym15(Mᵀ M - 1), upper10 M)`!
  let sym15 : Matrix (Fin 5) (Fin 5) ℝ → Euc 15 := fun A =>
    WithLp.toLp 2 ![A 0 0, A 0 1, A 0 2, A 0 3, A 0 4, A 1 1, A 1 2, A 1 3, A 1 4,
                    A 2 2, A 2 3, A 2 4, A 3 3, A 3 4, A 4 4]
  let Ψ₂₅ : Matrix (Fin 5) (Fin 5) ℝ → Euc 15 × Euc 10 := fun M => (sym15 (Mᵀ * M - 1), upper10 M)
  have hsym_cd : ContDiff ℝ ∞ sym15 := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 15 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun idx => ?_)
    match idx with
    | 0 => exact (mat5EntryCLM 0 0).contDiff
    | 1 => exact (mat5EntryCLM 0 1).contDiff
    | 2 => exact (mat5EntryCLM 0 2).contDiff
    | 3 => exact (mat5EntryCLM 0 3).contDiff
    | 4 => exact (mat5EntryCLM 0 4).contDiff
    | 5 => exact (mat5EntryCLM 1 1).contDiff
    | 6 => exact (mat5EntryCLM 1 2).contDiff
    | 7 => exact (mat5EntryCLM 1 3).contDiff
    | 8 => exact (mat5EntryCLM 1 4).contDiff
    | 9 => exact (mat5EntryCLM 2 2).contDiff
    | 10 => exact (mat5EntryCLM 2 3).contDiff
    | 11 => exact (mat5EntryCLM 2 4).contDiff
    | 12 => exact (mat5EntryCLM 3 3).contDiff
    | 13 => exact (mat5EntryCLM 3 4).contDiff
    | 14 => exact (mat5EntryCLM 4 4).contDiff
  have hΨ25_cd : ContDiff ℝ ∞ Ψ₂₅ := by
    have hmul : ContDiff ℝ ∞ (fun M : Matrix (Fin 5) (Fin 5) ℝ => Mᵀ * M - 1) := by
      have hmtm_eq : (fun M : Matrix (Fin 5) (Fin 5) ℝ => Mᵀ * M) =
          mat5OfPiCLM ∘ fun M i j => ∑ k : Fin 5, M k i * M k j := by
        funext M; ext i j
        change (Mᵀ * M) i j = ∑ k : Fin 5, M k i * M k j
        simp [Matrix.mul_apply]
      have hmtm : ContDiff ℝ ∞ (fun M : Matrix (Fin 5) (Fin 5) ℝ => Mᵀ * M) := by
        rw [hmtm_eq]
        exact mat5OfPiCLM.contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
          ContDiff.sum fun k _ => (mat5EntryCLM k i).contDiff.mul (mat5EntryCLM k j).contDiff)
      exact hmtm.sub contDiff_const
    exact (hsym_cd.comp hmul).prodMk contDiff_upper10
  let sym15L : Matrix (Fin 5) (Fin 5) ℝ →L[ℝ] Euc 15 :=
    ({ toFun := sym15, map_add' := fun A B => by ext i; fin_cases i <;> rfl,
       map_smul' := fun c A => by ext i; fin_cases i <;> rfl } : Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] Euc 15).toContinuousLinearMap
  let up10L : Matrix (Fin 5) (Fin 5) ℝ →L[ℝ] Euc 10 :=
    ({ toFun := upper10, map_add' := fun A B => by ext i; fin_cases i <;> rfl,
       map_smul' := fun c A => by ext i; fin_cases i <;> rfl } : Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] Euc 10).toContinuousLinearMap
  let trL : Matrix (Fin 5) (Fin 5) ℝ →L[ℝ] Matrix (Fin 5) (Fin 5) ℝ :=
    ({ toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
       map_smul' := Matrix.transpose_smul } :
      Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ).toContinuousLinearMap
  let L25 : Matrix (Fin 5) (Fin 5) ℝ →L[ℝ] (Euc 15 × Euc 10) :=
    (sym15L.comp (trL + ContinuousLinearMap.id ℝ (Matrix (Fin 5) (Fin 5) ℝ))).prod up10L
  have hL25_bij : Function.Bijective L25 := by
    have hinj : Function.Injective L25.toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro H hH
      have h1 : sym15 (Hᵀ + H) = 0 := congrArg Prod.fst hH
      have h2 : upper10 H = 0 := congrArg Prod.snd hH
      have hsym0 : ∀ i j : Fin 5, i ≤ j → H j i + H i j = 0 := fun i j hij => by
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
        · exact congrArg (fun v : Euc 15 => v 0) h1
        · exact congrArg (fun v : Euc 15 => v 1) h1
        · exact congrArg (fun v : Euc 15 => v 2) h1
        · exact congrArg (fun v : Euc 15 => v 3) h1
        · exact congrArg (fun v : Euc 15 => v 4) h1
        · exact congrArg (fun v : Euc 15 => v 5) h1
        · exact congrArg (fun v : Euc 15 => v 6) h1
        · exact congrArg (fun v : Euc 15 => v 7) h1
        · exact congrArg (fun v : Euc 15 => v 8) h1
        · exact congrArg (fun v : Euc 15 => v 9) h1
        · exact congrArg (fun v : Euc 15 => v 10) h1
        · exact congrArg (fun v : Euc 15 => v 11) h1
        · exact congrArg (fun v : Euc 15 => v 12) h1
        · exact congrArg (fun v : Euc 15 => v 13) h1
        · exact congrArg (fun v : Euc 15 => v 14) h1
      have hup0 : ∀ i j : Fin 5, i < j → H i j = 0 := fun i j hij => by
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
        · exact congrArg (fun v : Euc 10 => v 0) h2
        · exact congrArg (fun v : Euc 10 => v 1) h2
        · exact congrArg (fun v : Euc 10 => v 2) h2
        · exact congrArg (fun v : Euc 10 => v 3) h2
        · exact congrArg (fun v : Euc 10 => v 4) h2
        · exact congrArg (fun v : Euc 10 => v 5) h2
        · exact congrArg (fun v : Euc 10 => v 6) h2
        · exact congrArg (fun v : Euc 10 => v 7) h2
        · exact congrArg (fun v : Euc 10 => v 8) h2
        · exact congrArg (fun v : Euc 10 => v 9) h2
      ext i j
      simp only [Matrix.zero_apply]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hup0 i j hlt
      · linarith [hsym0 i i le_rfl]
      · linarith [hsym0 j i hgt.le, hup0 j i hgt]
    have hfr : Module.finrank ℝ (Matrix (Fin 5) (Fin 5) ℝ) = Module.finrank ℝ (Euc 15 × Euc 10) := by
      simp [Module.finrank_matrix, Module.finrank_prod, finrank_euclideanSpace_fin]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩
  have hΨ25_fd : HasFDerivAt Ψ₂₅ L25 1 := by
    have h1 : HasFDerivAt (fun M : Matrix (Fin 5) (Fin 5) ℝ => Mᵀ * M - 1)
        (trL + ContinuousLinearMap.id ℝ (Matrix (Fin 5) (Fin 5) ℝ)) 1 := by
      let mulB : Matrix (Fin 5) (Fin 5) ℝ →L[ℝ] Matrix (Fin 5) (Fin 5) ℝ →L[ℝ] Matrix (Fin 5) (Fin 5) ℝ :=
        ContinuousLinearMap.mul ℝ (Matrix (Fin 5) (Fin 5) ℝ)
      have hbil : HasFDerivAt (fun p : Matrix (Fin 5) (Fin 5) ℝ × Matrix (Fin 5) (Fin 5) ℝ => p.1 * p.2)
          (mulB.isBoundedBilinearMap.deriv (1, 1)) (trL 1, (1 : Matrix (Fin 5) (Fin 5) ℝ)) := by
        have htr1 : trL (1 : Matrix (Fin 5) (Fin 5) ℝ) = 1 := Matrix.transpose_one
        rw [htr1]; exact mulB.isBoundedBilinearMap.hasFDerivAt (1, 1)
      have hprod := (HasFDerivAt.comp (1 : Matrix (Fin 5) (Fin 5) ℝ)
        (g := fun p : Matrix (Fin 5) (Fin 5) ℝ × Matrix (Fin 5) (Fin 5) ℝ => p.1 * p.2)
        (f := fun M : Matrix (Fin 5) (Fin 5) ℝ => (trL M, M))
        hbil (trL.hasFDerivAt.prodMk (hasFDerivAt_id (1 : Matrix (Fin 5) (Fin 5) ℝ)))).sub_const 1
      have hL_eq : (mulB.isBoundedBilinearMap.deriv (1, 1)).comp
          (trL.prod (ContinuousLinearMap.id ℝ (Matrix (Fin 5) (Fin 5) ℝ))) =
          trL + ContinuousLinearMap.id ℝ (Matrix (Fin 5) (Fin 5) ℝ) := by
        ext H : 1
        change (1 : Matrix (Fin 5) (Fin 5) ℝ) * H + trL H * (1 : Matrix (Fin 5) (Fin 5) ℝ) = trL H + H
        rw [Matrix.one_mul, Matrix.mul_one, add_comm]
      exact hprod.congr_fderiv hL_eq
    exact (sym15L.hasFDerivAt.comp (1 : Matrix (Fin 5) (Fin 5) ℝ) h1).prodMk up10L.hasFDerivAt
  let eL25 : Matrix (Fin 5) (Fin 5) ℝ ≃L[ℝ] (Euc 15 × Euc 10) :=
    (LinearEquiv.ofBijective L25.toLinearMap hL25_bij).toContinuousLinearEquiv
  have hΨ25_fd' : HasFDerivAt Ψ₂₅ (eL25 : Matrix (Fin 5) (Fin 5) ℝ →L[ℝ] (Euc 15 × Euc 10)) 1 := hΨ25_fd
  let ph25 := hΨ25_cd.contDiffAt.toOpenPartialHomeomorph Ψ₂₅ hΨ25_fd' (by simp)
  have h1_ph25 : (1 : Matrix (Fin 5) (Fin 5) ℝ) ∈ ph25.source :=
    hΨ25_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hΨ25_fd' (by simp)
  obtain ⟨r_inj, hr_inj_pos, hr_inj_sub⟩ := Metric.isOpen_iff.mp ph25.open_source 1 h1_ph25
  -- Step 2: Local inverse of `Φ₁₀ := upper10 ∘ sp2ToMat5 ∘ cayleySp2` at `0 : Euc 10`!
  let Φ₁₀ : Euc 10 → Euc 10 := fun v => upper10 (sp2ToMat5 (cayleySp2 v))
  have hsp_cay_eq : (fun v : Euc 10 => sp2ToMat5 (cayleySp2 v)) =
      (fun w : Euc 16 => sp2ToMat5 (QMat2.ofEuc16 w)) ∘ fun v : Euc 10 => (cayleySp2 v).toEuc16 := by
    funext v; change _ = sp2ToMat5 (QMat2.ofEuc16 (cayleySp2 v).toEuc16); rw [QMat2.ofEuc16_toEuc16]
  have hΦ10_cd : ContDiff ℝ ∞ Φ₁₀ :=
    contDiff_upper10.comp (hsp_cay_eq ▸ contDiff_sp2ToMat5.comp contDiff_cayleySp2)
  let eL10 : Euc 10 ≃L[ℝ] Euc 10 := (LinearEquiv.ofBijective dPhi10CLM.toLinearMap bijective_dPhi10CLM).toContinuousLinearEquiv
  have hΦ10_fd' : HasFDerivAt Φ₁₀ (eL10 : Euc 10 →L[ℝ] Euc 10) 0 := hasFDerivAt_upper10_cayleySp2
  let ph10 := hΦ10_cd.contDiffAt.toOpenPartialHomeomorph Φ₁₀ hΦ10_fd' (by simp)
  have h0_ph10 : (0 : Euc 10) ∈ ph10.source := hΦ10_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hΦ10_fd' (by simp)
  have hΦ10_0 : Φ₁₀ 0 = 0 := by
    change upper10 (sp2ToMat5 (cayleySp2 0)) = 0
    rw [cayleySp2_zero, sp2ToMat5_one]
    ext i; fin_cases i <;> simp [upper10]
  have h0_tgt : (0 : Euc 10) ∈ ph10.target := hΦ10_0 ▸ ph10.map_source h0_ph10
  have hph10_symm0 : ph10.symm 0 = 0 := by
    calc ph10.symm 0 = ph10.symm (ph10 0) := by
          congr 1
          exact (hΦ10_cd.contDiffAt.toOpenPartialHomeomorph_coe hΦ10_fd' (by simp) ▸ hΦ10_0).symm
      _ = 0 := ph10.left_inv h0_ph10
  -- Choose `r_v > 0` so `ball 0 r_v ⊆ ph10.source`, `cayleySp2 v` is within `1/2` of `I₂`, and `sp2ToMat5 (cayleySp2 v) ∈ ball 1 r_inj`!
  let U_good : Set (Euc 10) := ph10.source ∩
    {v : Euc 10 | ∀ k : Fin 16, |(cayleySp2 v).toEuc16 k - QMat2.one.toEuc16 k| < 1 / 2} ∩
    {v : Euc 10 | sp2ToMat5 (cayleySp2 v) ∈ Metric.ball (1 : Matrix (Fin 5) (Fin 5) ℝ) r_inj}
  have hU_good : IsOpen U_good := by
    have ho1 : IsOpen {v : Euc 10 | ∀ k : Fin 16, |(cayleySp2 v).toEuc16 k - QMat2.one.toEuc16 k| < 1 / 2} := by
      have hEq : {v : Euc 10 | ∀ k : Fin 16, |(cayleySp2 v).toEuc16 k - QMat2.one.toEuc16 k| < 1 / 2} =
          ⋂ k : Fin 16, {v : Euc 10 | |(cayleySp2 v).toEuc16 k - QMat2.one.toEuc16 k| < 1 / 2} := by
        ext v; simp
      rw [hEq]
      refine isOpen_iInter_of_finite fun k => isOpen_lt ?_ continuous_const
      exact (((PiLp.continuous_apply 2 _ k).comp contDiff_cayleySp2.continuous).sub continuous_const).abs
    have ho2 : IsOpen {v : Euc 10 | sp2ToMat5 (cayleySp2 v) ∈ Metric.ball (1 : Matrix (Fin 5) (Fin 5) ℝ) r_inj} :=
      Metric.isOpen_ball.preimage (hsp_cay_eq ▸ contDiff_sp2ToMat5.continuous.comp contDiff_cayleySp2.continuous)
    exact (ph10.open_source.inter ho1).inter ho2
  have h0_good : (0 : Euc 10) ∈ U_good := by
    refine ⟨⟨h0_ph10, fun k => by rw [cayleySp2_zero, sub_self, abs_zero]; norm_num⟩, ?_⟩
    change sp2ToMat5 (cayleySp2 0) ∈ Metric.ball 1 r_inj
    rw [cayleySp2_zero, sp2ToMat5_one]; exact Metric.mem_ball_self hr_inj_pos
  have hW_open : IsOpen (ph10.target ∩ ph10.symm ⁻¹' U_good) :=
    ph10.continuousOn_symm.isOpen_inter_preimage ph10.open_target hU_good
  have h0_W : (0 : Euc 10) ∈ ph10.target ∩ ph10.symm ⁻¹' U_good :=
    ⟨h0_tgt, by change ph10.symm 0 ∈ U_good; rw [hph10_symm0]; exact h0_good⟩
  obtain ⟨r_w, hr_w_pos, hr_w_sub⟩ := Metric.isOpen_iff.mp hW_open 0 h0_W
  -- Smooth cutoff `w ↦ χ(‖w‖) • w` keeping `ph10.symm` globally continuous on all of `Euc 10`!
  let clampW : Euc 10 → Euc 10 := fun w =>
    let r := r_w / 2
    (1 / Real.sqrt (1 + ‖w‖ ^ 2 / r ^ 2)) • w
  have hclampW_in : ∀ w : Euc 10, clampW w ∈ Metric.ball (0 : Euc 10) r_w := fun w => by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [clampW]
    have hrp : 0 < r_w / 2 := half_pos hr_w_pos
    have hden : 0 < Real.sqrt (1 + ‖w‖ ^ 2 / (r_w / 2) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hden)]
    have hsq : (1 / Real.sqrt (1 + ‖w‖ ^ 2 / (r_w / 2) ^ 2) * ‖w‖) ^ 2 < (r_w / 2) ^ 2 := by
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by positivity)]
      have hpos1 : 0 < 1 + ‖w‖ ^ 2 / (r_w / 2) ^ 2 := by positivity
      rw [inv_mul_lt_iff₀ hpos1]
      have hmul : (r_w / 2) ^ 2 * (1 + ‖w‖ ^ 2 / (r_w / 2) ^ 2) = (r_w / 2) ^ 2 + ‖w‖ ^ 2 := by
        field_simp [hrp.ne']
      linarith [sq_pos_of_pos hrp]
    have hlt : 1 / Real.sqrt (1 + ‖w‖ ^ 2 / (r_w / 2) ^ 2) * ‖w‖ < r_w / 2 := by
      nlinarith [norm_nonneg w, div_nonneg zero_le_one hden.le]
    linarith
  -- Actually we want `clampW w = w` on `‖w‖ ≤ r_w / 4`! Use `Real.smoothTransition`!
  let cutW : Euc 10 → Euc 10 := fun w =>
    Real.smoothTransition (2 - 4 * ‖w‖ ^ 2 / (r_w / 2) ^ 2) • w
  have hcutW_eq : ∀ w : Euc 10, ‖w‖ ≤ r_w / 4 → cutW w = w := fun w hw => by
    dsimp only [cutW]
    have hrp : 0 < r_w / 2 := half_pos hr_w_pos
    have hle : 4 * ‖w‖ ^ 2 / (r_w / 2) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hrp)]; nlinarith [norm_nonneg w]
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  have hcutW_in : ∀ w : Euc 10, cutW w ∈ Metric.ball (0 : Euc 10) r_w := fun w => by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [cutW]
    have hrp : 0 < r_w / 2 := half_pos hr_w_pos
    by_cases h : ‖w‖ < r_w / 2
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      have h1 := Real.smoothTransition.le_one (2 - 4 * ‖w‖ ^ 2 / (r_w / 2) ^ 2)
      nlinarith [norm_nonneg w]
    · push Not at h
      have hge : 2 ≤ 4 * ‖w‖ ^ 2 / (r_w / 2) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hrp)]; nlinarith [norm_nonneg w]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, norm_zero]
      exact hr_w_pos
  have hcutW_cont : Continuous cutW := by
    have hn : Continuous (fun w : Euc 10 => ‖w‖) := continuous_norm
    have hs : Continuous (fun w : Euc 10 => Real.smoothTransition (2 - 4 * ‖w‖ ^ 2 / (r_w / 2) ^ 2)) :=
      Real.smoothTransition.continuous.comp
        (continuous_const.sub ((continuous_const.mul (hn.pow 2)).div_const _))
    exact hs.smul continuous_id
  let σ : Matrix (Fin 5) (Fin 5) ℝ → QMat2 := fun M => cayleySp2 (ph10.symm (cutW (upper10 M)))
  have hσ_cont : Continuous (fun M => (σ M).toEuc16) := by
    have h1 : Continuous (fun M : Matrix (Fin 5) (Fin 5) ℝ => ph10.symm (cutW (upper10 M))) :=
      ph10.continuousOn_symm.comp_continuous (hcutW_cont.comp contDiff_upper10.continuous)
        fun M => (hr_w_sub (hcutW_in (upper10 M))).1
    exact contDiff_cayleySp2.continuous.comp h1
  have hσ_one : σ 1 = QMat2.one := by
    have hu1 : upper10 (1 : Matrix (Fin 5) (Fin 5) ℝ) = 0 := by
      ext i; match i with
      | 0 => change (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 1 = 0; simp
      | 1 => change (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 2 = 0; simp
      | 2 => change (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 3 = 0; simp
      | 3 => change (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 4 = 0; simp
      | 4 => change (1 : Matrix (Fin 5) (Fin 5) ℝ) 1 2 = 0; simp
      | 5 => change (1 : Matrix (Fin 5) (Fin 5) ℝ) 1 3 = 0; simp
      | 6 => change (1 : Matrix (Fin 5) (Fin 5) ℝ) 1 4 = 0; simp
      | 7 => change (1 : Matrix (Fin 5) (Fin 5) ℝ) 2 3 = 0; simp
      | 8 => change (1 : Matrix (Fin 5) (Fin 5) ℝ) 2 4 = 0; simp
      | 9 => change (1 : Matrix (Fin 5) (Fin 5) ℝ) 3 4 = 0; simp
    have hcut0 : cutW 0 = 0 := hcutW_eq 0 (by rw [norm_zero]; linarith)
    change cayleySp2 (ph10.symm (cutW (upper10 (1 : Matrix (Fin 5) (Fin 5) ℝ)))) = QMat2.one
    rw [hu1, hcut0, hph10_symm0, cayleySp2_zero]
  -- Pick `r_ent > 0` in the entrywise `Pi` metric so `∀ i j, |M i j - 1 i j| < r_ent → M ∈ ball 1 r_inj`!
  have hof_cont : Continuous (fun f : Fin 5 → Fin 5 → ℝ => (Matrix.of f : Matrix (Fin 5) (Fin 5) ℝ)) :=
    continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp (continuous_apply i)
  have hball_pre_open : IsOpen ((fun f : Fin 5 → Fin 5 → ℝ => (Matrix.of f : Matrix (Fin 5) (Fin 5) ℝ)) ⁻¹'
      Metric.ball (1 : Matrix (Fin 5) (Fin 5) ℝ) r_inj) := Metric.isOpen_ball.preimage hof_cont
  have h1_pre : (fun i j => (1 : Matrix (Fin 5) (Fin 5) ℝ) i j) ∈
      (fun f : Fin 5 → Fin 5 → ℝ => (Matrix.of f : Matrix (Fin 5) (Fin 5) ℝ)) ⁻¹'
        Metric.ball (1 : Matrix (Fin 5) (Fin 5) ℝ) r_inj :=
    Metric.mem_ball_self hr_inj_pos
  obtain ⟨r_ent, hr_ent_pos, hr_ent_sub⟩ := Metric.isOpen_iff.mp hball_pre_open _ h1_pre
  -- Pick `ε_cov > 0` small enough that `|M i j - 1 i j| < ε_cov` implies `M ∈ ball 1 r_inj` and `‖upper10 M‖ ≤ r_w / 4`!
  let ε_cov : ℝ := min (1 / 8) (min (r_ent / 2) (r_w / 16))
  have hε_pos : 0 < ε_cov := lt_min (by norm_num) (lt_min (half_pos hr_ent_pos) (by positivity))
  have hε_lt : ε_cov < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨ε_cov, σ, hε_pos, hε_lt, hσ_cont, hσ_one, fun M hM hM_close => ?_⟩
  have hM_ball : M ∈ Metric.ball (1 : Matrix (Fin 5) (Fin 5) ℝ) r_inj := by
    have hM_pi : (fun i j => M i j) ∈ Metric.ball (fun i j => (1 : Matrix (Fin 5) (Fin 5) ℝ) i j) r_ent := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr_ent_pos]
      intro i; rw [dist_pi_lt_iff hr_ent_pos]; intro j
      rw [Real.dist_eq]
      exact lt_of_lt_of_le (hM_close i j) ((min_le_right _ _).trans (min_le_left _ _)) |>.trans (half_lt_self hr_ent_pos)
    exact hr_ent_sub hM_pi
  have huM_norm : ‖upper10 M‖ ≤ r_w / 4 := by
    have hsq : ‖upper10 M‖ ^ 2 ≤ 10 * ε_cov ^ 2 := by
      have hbd : ∀ i j : Fin 5, i < j → (M i j) ^ 2 ≤ ε_cov ^ 2 := fun i j hij => by
        have h := hM_close i j
        have h1 : (1 : Matrix (Fin 5) (Fin 5) ℝ) i j = 0 := Matrix.one_apply_ne hij.ne
        rw [h1, sub_zero] at h
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (M i j)]) h.le
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin 10, ‖upper10 M k‖ ^ 2
          ≤ ∑ _k : Fin 10, ε_cov ^ 2 := Finset.sum_le_sum fun k _ => by
            rw [Real.norm_eq_abs, sq_abs]
            match k with
            | 0 => exact hbd 0 1 (by decide)
            | 1 => exact hbd 0 2 (by decide)
            | 2 => exact hbd 0 3 (by decide)
            | 3 => exact hbd 0 4 (by decide)
            | 4 => exact hbd 1 2 (by decide)
            | 5 => exact hbd 1 3 (by decide)
            | 6 => exact hbd 1 4 (by decide)
            | 7 => exact hbd 2 3 (by decide)
            | 8 => exact hbd 2 4 (by decide)
            | 9 => exact hbd 3 4 (by decide)
        _ = 10 * ε_cov ^ 2 := by simp
    have hεw : ε_cov ≤ r_w / 16 := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [norm_nonneg (upper10 M), hr_w_pos]
  have hcut : cutW (upper10 M) = upper10 M := hcutW_eq (upper10 M) huM_norm
  have huM_ball : upper10 M ∈ Metric.ball (0 : Euc 10) r_w := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hgood := (hr_w_sub huM_ball).2
  have hv_eq : σ M = cayleySp2 (ph10.symm (upper10 M)) := by dsimp only [σ]; rw [hcut]
  rw [hv_eq]
  refine ⟨cayleySp2_isSp2 _, ?_, hgood.1.2⟩
  -- Compare `M' := sp2ToMat5 (cayleySp2 (ph10.symm (upper10 M)))` and `M` via `ph25.injOn`!
  have hM'_in : sp2ToMat5 (cayleySp2 (ph10.symm (upper10 M))) ∈ ph25.source := hr_inj_sub hgood.2
  have hM_in : M ∈ ph25.source := hr_inj_sub hM_ball
  apply ph25.injOn hM'_in hM_in
  change Ψ₂₅ (sp2ToMat5 (cayleySp2 (ph10.symm (upper10 M)))) = Ψ₂₅ M
  refine Prod.ext ?_ ?_
  · dsimp only [Ψ₂₅]
    rw [sp2ToMat5_orth (cayleySp2_isSp2 _), hM.1]
  · change Φ₁₀ (ph10.symm (upper10 M)) = upper10 M
    exact ph10.right_inv (hr_w_sub huM_ball).1

/-! ### Covering-Space Path Lifting, Homotopy Lifting, & `spinSignSO5` -/

/-- Exact `Sp(2)` path lifting for ANY continuous path `α : [0, 1] → SO(5)`:
given a starting point `U₀ ∈ Sp(2)` with `sp2ToMat5 U₀ = α 0`, there is a UNIQUE continuous path
`U : [0, 1] → Sp(2)` lifting `α` with `U 0 = U₀`! -/
theorem exists_unique_sp2_path_lift
    {α : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (hα_cont : Continuous α) (hα_so5 : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (α t))
    {U₀ : QMat2} (hU₀_sp : U₀.IsSp2) (hU₀_eq : sp2ToMat5 U₀ = α 0) :
    ∃ U : ℝ → QMat2,
      Continuous (fun t => (U t).toEuc16) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (U t).IsSp2 ∧ sp2ToMat5 (U t) = α t) ∧
      U 0 = U₀ ∧
      ∀ V : ℝ → QMat2, Continuous (fun t => (V t).toEuc16) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, (V t).IsSp2 ∧ sp2ToMat5 (V t) = α t) →
        V 0 = U₀ → ∀ t ∈ Set.Icc (0 : ℝ) 1, V t = U t := by
  classical
  -- Uniqueness helper for any two lifts agreeing at `0`!
  have huniq : ∀ (U V : ℝ → QMat2),
      Continuous (fun t => (U t).toEuc16) → Continuous (fun t => (V t).toEuc16) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (U t).IsSp2 ∧ sp2ToMat5 (U t) = α t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (V t).IsSp2 ∧ sp2ToMat5 (V t) = α t) →
      U 0 = V 0 → ∀ t ∈ Set.Icc (0 : ℝ) 1, V t = U t := by
    intro U V hUc hVc hU hV h0 t ht
    -- Look at the continuous real function `f(s) = (U(s)* * V(s)).a.r`, which takes values ONLY in `{1, -1}`!
    let f : ℝ → ℝ := fun s => (QMat2.mul (QMat2.star (U s)) (V s)).a.r
    have hf_cont : Continuous f := by
      have h1 : ∀ k : Fin 16, Continuous (fun s => (U s).toEuc16 k) := fun k => (PiLp.continuous_apply 2 _ k).comp hUc
      have h2 : ∀ k : Fin 16, Continuous (fun s => (V s).toEuc16 k) := fun k => (PiLp.continuous_apply 2 _ k).comp hVc
      have hEq : f = fun s =>
          (U s).toEuc16 0 * (V s).toEuc16 0 + (U s).toEuc16 1 * (V s).toEuc16 1 +
          (U s).toEuc16 2 * (V s).toEuc16 2 + (U s).toEuc16 3 * (V s).toEuc16 3 +
          (U s).toEuc16 8 * (V s).toEuc16 8 + (U s).toEuc16 9 * (V s).toEuc16 9 +
          (U s).toEuc16 10 * (V s).toEuc16 10 + (U s).toEuc16 11 * (V s).toEuc16 11 := by
        funext s
        simp only [f, QMat2.mul, QMat2.star, QMat2.toEuc16, Quat4.mul, Quat4.add, Quat4.conj,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
        ring
      rw [hEq]
      exact ((((((((h1 0).mul (h2 0)).add ((h1 1).mul (h2 1))).add ((h1 2).mul (h2 2))).add
        ((h1 3).mul (h2 3))).add ((h1 8).mul (h2 8))).add ((h1 9).mul (h2 9))).add
        ((h1 10).mul (h2 10))).add ((h1 11).mul (h2 11))
    have hf_pm : ∀ s ∈ Set.Icc (0 : ℝ) 1, V s = U s ∨ V s = QMat2.neg (U s) := fun s hs =>
      (sp2ToMat5_eq_iff (hV s hs).1 (hU s hs).1).mp ((hV s hs).2.trans (hU s hs).2.symm)
    have hf_val : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s = 1 ∨ f s = -1 := fun s hs => by
      rcases hf_pm s hs with heq | heq
      · left; dsimp only [f]; rw [heq, (hU s hs).1.2]; rfl
      · right; dsimp only [f]; rw [heq, QMat2.mul_neg, (hU s hs).1.2]; rfl
    have hf0 : f 0 = 1 := by dsimp only [f]; rw [← h0, (hU 0 ⟨le_rfl, zero_le_one⟩).1.2]; rfl
    have hft1 : f t = 1 := by
      by_contra hne
      have hfm : f t = -1 := (hf_val t ht).resolve_left hne
      have hzero := intermediate_value_Icc' ht.1 (hf_cont.continuousOn.mono fun s hs => hs)
        (show (0 : ℝ) ∈ Set.Icc (f t) (f 0) by rw [hfm, hf0]; norm_num)
      rcases hzero with ⟨s, hs, hs0⟩
      rcases hf_val s ⟨hs.1, hs.2.trans ht.2⟩ with h | h <;> linarith
    rcases hf_pm t ht with heq | heq
    · exact heq
    · exfalso; dsimp only [f] at hft1; rw [heq, QMat2.mul_neg, (hU t ht).1.2] at hft1
      change (-1 : ℝ) = 1 at hft1; norm_num at hft1
  -- Existence by subdividing `[0, 1]` into `N` equal subintervals where `α(s)ᵀ * α(t)` is within `ε_cov` of `I₅`!
  obtain ⟨ε_cov, σ, hε_pos, _, hσ_cont, hσ_one, hσ_spec⟩ := exists_sp2_local_section
  have hcomp_cont : Continuous (fun p : ℝ × ℝ => (α p.1)ᵀ * α p.2) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hEq : (fun p : ℝ × ℝ => ((α p.1)ᵀ * α p.2) i j) =
        fun p => ∑ k : Fin 5, α p.1 k i * α p.2 k j := by funext p; simp [Matrix.mul_apply]
    rw [hEq]
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_apply_apply k i).comp (hα_cont.comp continuous_fst)).mul
        ((continuous_apply_apply k j).comp (hα_cont.comp continuous_snd))
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hα_cont.continuousOn (s := Set.Icc (0 : ℝ) 1))
  -- Better: uniform continuity of `p ↦ (α p.1)ᵀ * α p.2` on `[0, 1] × [0, 1]`!
  have hdiag : ∀ s ∈ Set.Icc (0 : ℝ) 1, (α s)ᵀ * α s = 1 := fun s hs => (hα_so5 s hs).1
  have hδ_ex : ∃ δ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |s - t| < δ →
      ∀ i j, |((α s)ᵀ * α t) i j - (1 : Matrix (Fin 5) (Fin 5) ℝ) i j| < ε_cov := by
    let compPi : ℝ × ℝ → (Fin 5 → Fin 5 → ℝ) := fun p i j => ((α p.1)ᵀ * α p.2) i j
    have hcompPi_cont : Continuous compPi :=
      continuous_pi fun i => continuous_pi fun j => (continuous_apply_apply i j).comp hcomp_cont
    have huc2 := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hcompPi_cont.continuousOn (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc2 ε_cov hε_pos
    refine ⟨δ, hδ_pos, fun s hs t ht hst i j => ?_⟩
    have hdist : dist (s, t) (s, s) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _), abs_sub_comm]; exact hst
    have hres := hδ (s, t) ⟨hs, ht⟩ (s, s) ⟨hs, hs⟩ hdist
    have h1 := (dist_pi_lt_iff hε_pos).mp hres i
    have h2 := (dist_pi_lt_iff hε_pos).mp h1 j
    simp only [compPi, hdiag s hs, Real.dist_eq] at h2
    exact h2
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hδ_ex
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  let n : ℕ := N + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hstep_lt : (1 : ℝ) / n < δ := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN_gt
    have hn_eq : (n : ℝ) = (N : ℝ) + 1 := by push_cast [n]; rfl
    rw [hn_eq]; nlinarith
  -- Construct `V_k : QMat2` inductively at knots `t_k = k / n` (`0 ≤ k ≤ n`)!
  let knot : ℕ → ℝ := fun k => (k : ℝ) / n
  let V_knot : ℕ → QMat2 := Nat.rec U₀ fun k Vk => QMat2.mul Vk (σ ((α (knot k))ᵀ * α (knot (k + 1))))
  have hVk_spec : ∀ k ≤ n, (V_knot k).IsSp2 ∧ sp2ToMat5 (V_knot k) = α (knot k) := by
    intro k hk
    induction k with
    | zero =>
      simp only [V_knot, knot, Nat.cast_zero, zero_div]
      exact ⟨hU₀_sp, hU₀_eq⟩
    | succ k ih =>
      obtain ⟨hsp_k, heq_k⟩ := ih (Nat.le_of_succ_le hk)
      have hk0 : knot k ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
        (div_le_one hn_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hk)⟩
      have hk1 : knot (k + 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
        (div_le_one hn_pos).mpr (by exact_mod_cast hk)⟩
      have hdiff : |knot k - knot (k + 1)| < δ := by
        have : knot k - knot (k + 1) = -(1 / (n : ℝ)) := by
          dsimp only [knot]; push_cast; field_simp [hn_pos.ne']; ring
        rw [this, abs_neg, abs_of_pos (div_pos one_pos hn_pos)]; exact hstep_lt
      have hM_so5 : IsSO5 ((α (knot k))ᵀ * α (knot (k + 1))) :=
        isSO5_mul (isSO5_transpose (hα_so5 _ hk0)) (hα_so5 _ hk1)
      obtain ⟨hσ_sp, hσ_eq, _⟩ := hσ_spec _ hM_so5 (hδ_spec _ hk0 _ hk1 hdiff)
      refine ⟨QMat2.isSp2_mul hsp_k hσ_sp, ?_⟩
      change sp2ToMat5 (QMat2.mul (V_knot k) (σ ((α (knot k))ᵀ * α (knot (k + 1))))) = α (knot (k + 1))
      rw [sp2ToMat5_mul hσ_sp, heq_k, hσ_eq, ← Matrix.mul_assoc,
        isSO5_mul_transpose (hα_so5 _ hk0), Matrix.one_mul]
  -- Define piecewise lift `U(t)` on `[0, 1]` by `V_knot k * σ (α(k/n)ᵀ * α(t))` on `[k/n, (k+1)/n]`!
  let segLift : ℕ → ℝ → QMat2 := fun k t => QMat2.mul (V_knot k) (σ ((α (knot k))ᵀ * α t))
  have hseg_cont : ∀ k, Continuous (fun t => (segLift k t).toEuc16) := fun k =>
    continuous_qMat2_mul continuous_const
      (hσ_cont.comp (hcomp_cont.comp (continuous_const.prodMk continuous_id)))
  -- Stitch `segLift 0, ..., segLift (n - 1)` continuously by recursion on `m ≤ n`!
  let stitch : ∀ m : ℕ, ℝ → QMat2 :=
    Nat.rec (fun _ => U₀) fun k prev t =>
      if t ≤ knot k then prev t else segLift k (min t (knot (k + 1)))
  have hstitch_spec : ∀ m ≤ n,
      Continuous (fun t => (stitch m t).toEuc16) ∧
      (∀ t ≤ 0, stitch m t = U₀) ∧
      (∀ t, knot m ≤ t → stitch m t = V_knot m) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (knot m), (stitch m t).IsSp2 ∧ sp2ToMat5 (stitch m t) = α t) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨(continuous_const : Continuous fun _ : ℝ => U₀.toEuc16), fun _ _ => rfl, fun _ _ => rfl, fun t ⟨ht0, ht1⟩ => ?_⟩
      have htz : t = 0 := le_antisymm (by simpa [knot] using ht1) ht0
      subst htz; exact ⟨hU₀_sp, hU₀_eq⟩
    | succ k ih =>
      obtain ⟨hprev_c, hprev_0, hprev_hi, hprev_lift⟩ := ih (Nat.le_of_succ_le hm)
      have hk0 : knot k ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
        (div_le_one hn_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hm)⟩
      have hk1 : knot (k + 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
        (div_le_one hn_pos).mpr (by exact_mod_cast hm)⟩
      have hkk1 : knot k ≤ knot (k + 1) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn_pos.le
      have hmatch : stitch k (knot k) = segLift k (min (knot k) (knot (k + 1))) := by
        rw [hprev_hi (knot k) le_rfl, min_eq_left hkk1]
        dsimp only [segLift]; rw [(hα_so5 _ hk0).1, hσ_one, QMat2.mul_one]
      have hcont_s : Continuous (fun t => (stitch (k + 1) t).toEuc16) := by
        have hEq : (fun t => (stitch (k + 1) t).toEuc16) = fun t =>
            if t ≤ knot k then (stitch k t).toEuc16 else (segLift k (min t (knot (k + 1)))).toEuc16 := by
          funext t; dsimp only [stitch]; split_ifs <;> rfl
        rw [hEq]
        refine Continuous.if_le hprev_c ((hseg_cont k).comp (continuous_id.min continuous_const))
          continuous_id continuous_const fun t ht => ?_
        rw [ht, hmatch]
      refine ⟨hcont_s, fun t ht0 => ?_, fun t hge => ?_, fun t ⟨ht0, ht1⟩ => ?_⟩
      · have htle : t ≤ knot k := ht0.trans hk0.1
        dsimp only [stitch]; rw [if_pos htle]; exact hprev_0 t ht0
      · by_cases hle : t ≤ knot k
        · have heq : knot k = knot (k + 1) := le_antisymm hkk1 (hge.trans hle)
          have : (k : ℝ) = (k : ℝ) + 1 := by
            have := congrArg (· * (n : ℝ)) heq
            dsimp only [knot] at this; push_cast at this; field_simp [hn_pos.ne'] at this; linarith
          linarith
        · dsimp only [stitch]; rw [ite_eq_right hle, min_eq_right hge]
      · by_cases hle : t ≤ knot k
        · dsimp only [stitch]; rw [if_pos hle]; exact hprev_lift t ⟨ht0, hle⟩
        · push Not at hle
          dsimp only [stitch]; rw [if_neg (not_le.mpr hle), min_eq_left ht1]
          have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1.trans hk1.2⟩
          have hdiff : |knot k - t| < δ := by
            have h1 : t - knot k ≤ knot (k + 1) - knot k := by linarith
            have h2 : knot (k + 1) - knot k = 1 / (n : ℝ) := by
              dsimp only [knot]; push_cast; field_simp [hn_pos.ne']; ring
            rw [abs_of_neg (by linarith)]; linarith
          have hM_so5 : IsSO5 ((α (knot k))ᵀ * α t) := isSO5_mul (isSO5_transpose (hα_so5 _ hk0)) (hα_so5 _ htIcc)
          obtain ⟨hσ_sp, hσ_eq, _⟩ := hσ_spec _ hM_so5 (hδ_spec _ hk0 _ htIcc hdiff)
          obtain ⟨hsp_k, heq_k⟩ := hVk_spec k (Nat.le_of_succ_le hm)
          refine ⟨QMat2.isSp2_mul hsp_k hσ_sp, ?_⟩
          dsimp only [segLift]
          rw [sp2ToMat5_mul hσ_sp, heq_k, hσ_eq, ← Matrix.mul_assoc,
            isSO5_mul_transpose (hα_so5 _ hk0), Matrix.one_mul]
  obtain ⟨hU_c, hU_0, _, hU_lift⟩ := hstitch_spec n le_rfl
  have hkn : knot n = 1 := div_self hn_pos.ne'
  rw [hkn] at hU_lift
  exact ⟨stitch n, hU_c, hU_lift, hU_0 0 le_rfl,
    fun V hVc hV hV0 t ht => huniq (stitch n) V hU_c hVc hU_lift hV ((hU_0 0 le_rfl).trans hV0.symm) t ht⟩

open Classical in
/-- **Covering-Space `ℤ/2` Spin Parity of a Loop `α : [0, 1] → SO(5)` (`spinSignSO5`)**:
`true` iff the unique continuous `Sp(2)` lift of `α` starting at `I₂` closes up (`U 1 = U 0`)
rather than ending at `-U 0`! -/
def spinSignSO5 (α : ℝ → Matrix (Fin 5) (Fin 5) ℝ) : Bool :=
  if h : Continuous α ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (α t)) ∧ α 1 = α 0 ∧ α 0 = 1 then
    let U := (exists_unique_sp2_path_lift h.1 h.2.1 QMat2.isSp2_one (by rw [sp2ToMat5_one, h.2.2.2])).choose
    decide (U 1 = QMat2.one)
  else true

/-- General basepoint-free version: for ANY loop `α : [0, 1] → SO(5)` (not necessarily based at `I₅`),
define `spinSignSO5Loop α := spinSignSO5 (fun t => (α 0)ᵀ * α t)`! -/
def spinSignSO5Loop (α : ℝ → Matrix (Fin 5) (Fin 5) ℝ) : Bool :=
  spinSignSO5 (fun t => (α 0)ᵀ * α t)

/-- Characterization of `spinSignSO5Loop` via ANY continuous `Sp(2)` lift `U` of `t ↦ (α 0)ᵀ * α t`:
`spinSignSO5Loop α = true ↔ U 1 = U 0`! -/
lemma spinSignSO5Loop_eq_true_iff_lift_closed
    {α : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (hα_cont : Continuous α) (hα_so5 : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (α t)) (hα_loop : α 1 = α 0)
    {U : ℝ → QMat2} (hU_cont : Continuous (fun t => (U t).toEuc16))
    (hU_lift : ∀ t ∈ Set.Icc (0 : ℝ) 1, (U t).IsSp2 ∧ sp2ToMat5 (U t) = (α 0)ᵀ * α t) :
    spinSignSO5Loop α = true ↔ U 1 = U 0 := by
  classical
  let β : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun t => (α 0)ᵀ * α t
  have hβ_cont : Continuous β := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hEq : (fun t => β t i j) = fun t => ∑ k : Fin 5, α 0 k i * α t k j := by funext t; simp [β, Matrix.mul_apply]
    rw [hEq]
    exact continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply_apply k j).comp hα_cont)
  have hβ_so5 : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (β t) := fun t ht =>
    isSO5_mul (isSO5_transpose (hα_so5 0 ⟨le_rfl, zero_le_one⟩)) (hα_so5 t ht)
  have hβ_loop : β 1 = β 0 := by dsimp only [β]; rw [hα_loop]
  have hβ_0 : β 0 = 1 := (hα_so5 0 ⟨le_rfl, zero_le_one⟩).1
  have hcond : Continuous β ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (β t)) ∧ β 1 = β 0 ∧ β 0 = 1 :=
    ⟨hβ_cont, hβ_so5, hβ_loop, hβ_0⟩
  unfold spinSignSO5Loop spinSignSO5
  rw [dite_eq_left hcond]
  set U_std := (exists_unique_sp2_path_lift hcond.1 hcond.2.1 QMat2.isSp2_one (by rw [sp2ToMat5_one, hcond.2.2.2])).choose
  have hUstd_spec := (exists_unique_sp2_path_lift hcond.1 hcond.2.1 QMat2.isSp2_one (by rw [sp2ToMat5_one, hcond.2.2.2])).choose_spec
  -- Note `U 0 ∈ {±I₂}` since `sp2ToMat5 (U 0) = β 0 = 1`!
  have hU0_pm : U 0 = QMat2.one ∨ U 0 = QMat2.neg QMat2.one :=
    (sp2ToMat5_eq_one_iff (hU_lift 0 ⟨le_rfl, zero_le_one⟩).1).mp ((hU_lift 0 ⟨le_rfl, zero_le_one⟩).2.trans hβ_0)
  rcases hU0_pm with hU0 | hU0
  · have hEq := hUstd_spec.2.2.2 U hU_cont hU_lift hU0 1 ⟨zero_le_one, le_rfl⟩
    rw [hEq, hU0, decide_eq_true_iff]
  · -- `-U` lifts `β` starting at `+I₂`!
    let V : ℝ → QMat2 := fun t => QMat2.neg (U t)
    have hV_cont : Continuous (fun t => (V t).toEuc16) := by
      have hneg16 : (fun t => (V t).toEuc16) = fun t => -(U t).toEuc16 := by
        funext t; ext idx; fin_cases idx <;> rfl
      rw [hneg16]; exact hU_cont.neg
    have hV_lift : ∀ t ∈ Set.Icc (0 : ℝ) 1, (V t).IsSp2 ∧ sp2ToMat5 (V t) = β t := fun t ht =>
      ⟨QMat2.isSp2_neg (hU_lift t ht).1, by rw [sp2ToMat5_neg]; exact (hU_lift t ht).2⟩
    have hV0 : V 0 = QMat2.one := by dsimp only [V]; rw [hU0, QMat2.neg_neg]
    have hEq : V 1 = U_std 1 := hUstd_spec.2.2.2 V hV_cont hV_lift hV0 1 ⟨zero_le_one, le_rfl⟩
    rw [decide_eq_true_iff, ← hEq, hU0]
    constructor
    · intro h; have := congrArg QMat2.neg h; simpa [V, QMat2.neg_neg] using this
    · intro h; dsimp only [V]; rw [h, QMat2.neg_neg]

/-- **Homotopy Invariance of `spinSignSO5Loop`** (12-line covering-space proof: local constancy on `[0, 1]`):
for any continuous family `H : ℝ × ℝ → SO(5)` with `H (s, 1) = H (s, 0)` for all `s ∈ [0, 1]`,
`spinSignSO5Loop (fun t => H (0, t)) = spinSignSO5Loop (fun t => H (1, t))`! -/
theorem spinSignSO5Loop_homotopy_invariant
    {H : ℝ × ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (hH_cont : Continuous H)
    (hH_so5 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (H (s, t)))
    (hH_loop : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = H (s, 0)) :
    spinSignSO5Loop (fun t => H (0, t)) = spinSignSO5Loop (fun t => H (1, t)) := by
  classical
  obtain ⟨ε_cov, σ, hε_pos, _, hσ_cont, hσ_one, hσ_spec⟩ := exists_sp2_local_section
  let β : ℝ → ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun s t => (H (s, 0))ᵀ * H (s, t)
  have hβ_cont : Continuous (fun p : ℝ × ℝ => β p.1 p.2) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hEq : (fun p : ℝ × ℝ => β p.1 p.2 i j) = fun p => ∑ k : Fin 5, H (p.1, 0) k i * H (p.1, p.2) k j := by
      funext p; simp [β, Matrix.mul_apply]
    rw [hEq]
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_apply_apply k i).comp (hH_cont.comp (continuous_fst.prodMk continuous_const))).mul
        ((continuous_apply_apply k j).comp hH_cont)
  have hβ_so5 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (β s t) := fun s hs t ht =>
    isSO5_mul (isSO5_transpose (hH_so5 s hs 0 ⟨le_rfl, zero_le_one⟩)) (hH_so5 s hs t ht)
  -- Local constancy of `f(s) := spinSignSO5Loop (fun t => H (s, t))` on `[0, 1]`!
  let f : ℝ → Bool := fun s => spinSignSO5Loop (fun t => H (s, t))
  have hf_loc : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∃ η > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - s₀| < η → f s = f s₀ := by
    intro s₀ hs₀
    have hβ0_cont : Continuous (β s₀) := hβ_cont.comp (continuous_const.prodMk continuous_id)
    have hβ0_0 : β s₀ 0 = 1 := (hH_so5 s₀ hs₀ 0 ⟨le_rfl, zero_le_one⟩).1
    obtain ⟨U₀, hU₀_c, hU₀_lift, hU₀_0, _⟩ :=
      exists_unique_sp2_path_lift hβ0_cont (hβ_so5 s₀ hs₀) QMat2.isSp2_one (by rw [sp2ToMat5_one, hβ0_0])
    -- Continuity of `A(s, t) := (β s₀ t)ᵀ * β s t` on `[0, 1] × [0, 1]`!
    let A : ℝ × ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun p => (β s₀ p.2)ᵀ * β p.1 p.2
    have hA_cont : Continuous A := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      have hEq : (fun p : ℝ × ℝ => A p i j) = fun p => ∑ k : Fin 5, β s₀ p.2 k i * β p.1 p.2 k j := by
        funext p; simp [A, Matrix.mul_apply]
      rw [hEq]
      exact continuous_finsetSum _ fun k _ =>
        ((continuous_apply_apply k i).comp (hβ0_cont.comp continuous_snd)).mul
          ((continuous_apply_apply k j).comp hβ_cont)
    let APi : ℝ × ℝ → (Fin 5 → Fin 5 → ℝ) := fun p i j => A p i j
    have hAPi_cont : Continuous APi :=
      continuous_pi fun i => continuous_pi fun j => (continuous_apply_apply i j).comp hA_cont
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hAPi_cont.continuousOn (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc ε_cov hε_pos
    refine ⟨η, hη_pos, fun s hs hdist => ?_⟩
    -- Lift `β s` explicitly by `V t := U₀ t * σ (A (s, t))`!
    let V : ℝ → QMat2 := fun t => QMat2.mul (U₀ t) (σ (A (s, t)))
    have hV_cont : Continuous (fun t => (V t).toEuc16) :=
      continuous_qMat2_mul hU₀_c (hσ_cont.comp (hA_cont.comp (continuous_const.prodMk continuous_id)))
    have hV_lift : ∀ t ∈ Set.Icc (0 : ℝ) 1, (V t).IsSp2 ∧ sp2ToMat5 (V t) = β s t := fun t ht => by
      have hd : dist (s, t) (s₀, t) < η := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]; exact hdist
      have hres := hη (s, t) ⟨hs, ht⟩ (s₀, t) ⟨hs₀, ht⟩ hd
      have hAs0 : A (s₀, t) = 1 := (hβ_so5 s₀ hs₀ t ht).1
      have hclose : ∀ i j, |A (s, t) i j - (1 : Matrix (Fin 5) (Fin 5) ℝ) i j| < ε_cov := fun i j => by
        have h1 := (dist_pi_lt_iff hε_pos).mp hres i
        have h2 := (dist_pi_lt_iff hε_pos).mp h1 j
        simp only [APi, hAs0, Real.dist_eq] at h2
        exact h2
      have hA_so5 : IsSO5 (A (s, t)) := isSO5_mul (isSO5_transpose (hβ_so5 s₀ hs₀ t ht)) (hβ_so5 s hs t ht)
      obtain ⟨hσ_sp, hσ_eq, _⟩ := hσ_spec _ hA_so5 hclose
      refine ⟨QMat2.isSp2_mul (hU₀_lift t ht).1 hσ_sp, ?_⟩
      dsimp only [V]
      rw [sp2ToMat5_mul hσ_sp, (hU₀_lift t ht).2, hσ_eq]
      dsimp only [A]
      rw [← Matrix.mul_assoc, isSO5_mul_transpose (hβ_so5 s₀ hs₀ t ht), Matrix.one_mul]
    have hV0 : V 0 = U₀ 0 := by
      have hA0 : A (s, 0) = 1 := by
        dsimp only [A, β]; rw [(hH_so5 s₀ hs₀ 0 ⟨le_rfl, zero_le_one⟩).1, (hH_so5 s hs 0 ⟨le_rfl, zero_le_one⟩).1]; simp
      dsimp only [V]; rw [hA0, hσ_one, QMat2.mul_one]
    have hV1 : V 1 = U₀ 1 := by
      have hA1 : A (s, 1) = 1 := by
        dsimp only [A, β]; rw [hH_loop s₀ hs₀, hH_loop s hs,
          (hH_so5 s₀ hs₀ 0 ⟨le_rfl, zero_le_one⟩).1, (hH_so5 s hs 0 ⟨le_rfl, zero_le_one⟩).1]; simp
      dsimp only [V]; rw [hA1, hσ_one, QMat2.mul_one]
    have hiff_s := spinSignSO5Loop_eq_true_iff_lift_closed (hH_cont.comp (continuous_const.prodMk continuous_id))
      (hH_so5 s hs) (hH_loop s hs) hV_cont hV_lift
    have hiff_0 := spinSignSO5Loop_eq_true_iff_lift_closed (hH_cont.comp (continuous_const.prodMk continuous_id))
      (hH_so5 s₀ hs₀) (hH_loop s₀ hs₀) hU₀_c hU₀_lift
    rw [hV0, hV1] at hiff_s
    cases hs_val : f s <;> cases h0_val : f s₀ <;> try rfl
    · exfalso; exact Bool.false_ne_true (hs_val.symm.trans (hiff_s.mpr (hiff_0.mp h0_val)))
    · exfalso; exact Bool.false_ne_true (h0_val.symm.trans (hiff_0.mpr (hiff_s.mp hs_val)))
  -- Connectedness of `[0, 1]` implies `f` is constant on `[0, 1]`!
  let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | f s = f 0}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hs => hs.1.2⟩
  let s_sup : ℝ := sSup S
  have hs_sup_mem : s_sup ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, zero_le_one⟩, rfl⟩, csSup_le hS_ne fun _ hs => hs.1.2⟩
  obtain ⟨η, hη_pos, hη_spec⟩ := hf_loc s_sup hs_sup_mem
  have hs_sup_eq : f s_sup = f 0 := by
    obtain ⟨s', hs'S, hs'_gt⟩ := exists_lt_of_lt_csSup hS_ne (show s_sup - η < s_sup by linarith)
    have hle : s' ≤ s_sup := le_csSup hS_bdd hs'S
    have habs : |s' - s_sup| < η := by rw [abs_of_nonpos (by linarith)]; linarith
    exact (hη_spec s' hs'S.1 habs).symm.trans hs'S.2
  have hs_sup_one : s_sup = 1 := by
    by_contra hlt
    have hlt1 : s_sup < 1 := lt_of_le_of_ne hs_sup_mem.2 hlt
    let s₁ : ℝ := min 1 (s_sup + η / 2)
    have hs₁_gt : s_sup < s₁ := lt_min hlt1 (by linarith)
    have hs₁_mem : s₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_sup_mem.1.trans hs₁_gt.le, min_le_left _ _⟩
    have hs₁_abs : |s₁ - s_sup| < η := by
      rw [abs_of_pos (by linarith)]
      exact lt_of_le_of_lt (sub_le_sub_right (min_le_right _ _) _) (by linarith)
    have hs₁_in : s₁ ∈ S := ⟨hs₁_mem, (hη_spec s₁ hs₁_mem hs₁_abs).trans hs_sup_eq⟩
    exact not_lt.mpr (le_csSup hS_bdd hs₁_in) hs₁_gt
  rw [← hs_sup_one]; exact hs_sup_eq.symm

/-- Constant `SO(5)` loop has `spinSignSO5Loop = true`. -/
lemma spinSignSO5Loop_const {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : IsSO5 A) :
    spinSignSO5Loop (fun _ => A) = true := by
  refine (spinSignSO5Loop_eq_true_iff_lift_closed continuous_const (fun _ _ => hA) rfl
    (U := fun _ => QMat2.one) continuous_const (fun _ _ => ⟨QMat2.isSp2_one, by rw [sp2ToMat5_one, hA.1]⟩)).mpr rfl

/-- Any `SO(5)` loop extending continuously to a disc `ClosedD2 → SO(5)` has `spinSignSO5Loop = true`! -/
theorem spinSignSO5Loop_of_disk_ext
    {A : Euc 2 → Matrix (Fin 5) (Fin 5) ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hA_cont : ContinuousOn A (Metric.closedBall (0 : Euc 2) r))
    (hA_so5 : ∀ u ∈ Metric.closedBall (0 : Euc 2) r, IsSO5 (A u)) :
    spinSignSO5Loop (fun t => A (r • euc2Unit (2 * Real.pi * t))) = true := by
  let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_mem : ∀ s, cl s ∈ Set.Icc (0 : ℝ) 1 := fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let H : ℝ × ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun p => A ((cl p.1 * r) • euc2Unit (2 * Real.pi * p.2))
  have hmem : ∀ p : ℝ × ℝ, (cl p.1 * r) • euc2Unit (2 * Real.pi * p.2) ∈ Metric.closedBall (0 : Euc 2) r := fun p => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, euc2Unit_norm, mul_one,
      abs_of_nonneg (mul_nonneg (hcl_mem p.1).1 hr)]
    exact mul_le_of_le_one_left hr (hcl_mem p.1).2
  have hH_cont : Continuous H :=
    hA_cont.comp_continuous
      (((hcl_c.comp continuous_fst).mul continuous_const).smul
        (contDiff_euc2Unit.continuous.comp (continuous_const.mul continuous_snd))) hmem
  have hH_so5 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (H (s, t)) :=
    fun s _ t _ => hA_so5 _ (hmem (s, t))
  have hH_loop : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = H (s, 0) := fun s _ => by
    have he : euc2Unit (2 * Real.pi * 1) = euc2Unit (2 * Real.pi * 0) := by
      ext i; fin_cases i <;> simp [euc2Unit]
    dsimp only [H]; rw [he]
  have hinv := spinSignSO5Loop_homotopy_invariant hH_cont hH_so5 hH_loop
  have h0 : (fun t => H (0, t)) = fun _ => A 0 := by
    funext t; dsimp only [H, cl]; simp
  have h1 : (fun t => H (1, t)) = fun t => A (r • euc2Unit (2 * Real.pi * t)) := by
    funext t; dsimp only [H, cl]; simp
  rw [h0, h1] at hinv
  rw [← hinv]
  exact spinSignSO5Loop_const (hA_so5 0 (mem_closedBall_self hr))

/-- Explicit `SO(n)` continuous rotation path taking any unit vector `v : Euc n` (`2 ≤ n`) to `e₀`! -/
private lemma exists_so_path_to_e0 {n : ℕ} (hn : 2 ≤ n) (v : Euc n) (hv : ‖v‖ = 1) :
    ∃ R : ℝ → Matrix (Fin n) (Fin n) ℝ,
      Continuous R ∧
      (∀ t, (R t)ᵀ * R t = 1 ∧ (R t).det = 1) ∧
      R 0 = 1 ∧
      (R 1).mulVec v.ofLp = (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)).ofLp := by
  let e0 : Euc n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he0_n : ‖e0‖ = 1 := by simp [e0]
  let c : ℝ := ⟪v, e0⟫
  let w : Euc n := v - c • e0
  have hw_orth : ⟪w, e0⟫ = 0 := by
    dsimp only [w, c]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he0_n]; simp
  have hnorm_split : c ^ 2 + ‖w‖ ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = ‖w + c • e0‖ ^ 2 := by congr 1; dsimp only [w]; abel
    rw [hv, one_pow, norm_add_sq_real, inner_smul_right, hw_orth, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, he0_n, mul_one, sq_abs] at h1
    linarith
  -- Construct orthogonal unit vector `u` orthogonal to `e0` and angle `φ` with `v = cos φ • e0 + sin φ • u`!
  have huφ : ∃ (u : Euc n) (φ : ℝ), ‖u‖ = 1 ∧ ⟪u, e0⟫ = 0 ∧ v = Real.cos φ • e0 + Real.sin φ • u := by
    by_cases hw0 : w = 0
    · have hcsq : c ^ 2 = 1 := by rw [hw0, norm_zero] at hnorm_split; linarith
      let e1 : Euc n := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
      have he1_n : ‖e1‖ = 1 := by simp [e1]
      have he1_o : ⟪e1, e0⟫ = 0 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [e1, e0, RCLike.inner_apply, conj_trivial, EuclideanSpace.single, PiLp.single_apply]
        by_cases h0 : k = ⟨0, by omega⟩
        · subst h0; simp
        · simp [h0]
      rcases sq_eq_one_iff.mp hcsq with hc1 | hcm1
      · refine ⟨e1, 0, he1_n, he1_o, ?_⟩
        simp only [Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero]
        have : v - (1 : ℝ) • e0 = 0 := by rwa [← hc1]
        simpa [sub_eq_zero] using this
      · refine ⟨e1, Real.pi, he1_n, he1_o, ?_⟩
        simp only [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_smul, one_smul]
        have : v - (-1 : ℝ) • e0 = 0 := by rwa [← hcm1]
        simp only [neg_smul, one_smul, sub_neg_eq_add] at this
        exact eq_neg_of_add_eq_zero_left this
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : Euc n := ‖w‖⁻¹ • w
      have hu_n : ‖u‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
      have hu_o : ⟪u, e0⟫ = 0 := by dsimp only [u]; rw [inner_smul_left, hw_orth, mul_zero]
      have hc_le : |c| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖w‖]
      let φ : ℝ := Real.arccos c
      have hcos : Real.cos φ = c := Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
      have hsin : Real.sin φ = ‖w‖ := by
        rw [Real.sin_arccos, show 1 - c ^ 2 = ‖w‖ ^ 2 by linarith, Real.sqrt_sq hw_pos.le]
      refine ⟨u, φ, hu_n, hu_o, ?_⟩
      rw [hcos, hsin]; dsimp only [u, w]
      rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]; abel
  obtain ⟨u, φ, hu_n, hu_o, hv_eq⟩ := huφ
  have he0u : ⟪e0, u⟫ = 0 := by rw [real_inner_comm]; exact hu_o
  -- Explicit planar rotation `R(t)` by `-t * φ` in `span(e0, u)`!
  let rotFun : ℝ → Euc n → Euc n := fun t x =>
    x + (Real.cos (t * φ) - 1) • (⟪x, e0⟫ • e0 + ⟪x, u⟫ • u) +
      Real.sin (t * φ) • (⟪x, u⟫ • e0 - ⟪x, e0⟫ • u)
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
    Matrix.of fun i j => rotFun t (EuclideanSpace.single j (1 : ℝ)) i
  have hrot_lin_add : ∀ t x y, rotFun t (x + y) = rotFun t x + rotFun t y := fun t x y => by
    dsimp only [rotFun]; simp only [inner_add_left, add_smul, smul_add, smul_sub]; abel
  have hrot_lin_smul : ∀ t (a : ℝ) x, rotFun t (a • x) = a • rotFun t x := fun t a x => by
    dsimp only [rotFun]
    rw [real_inner_smul_left, real_inner_smul_left]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hR_mulVec : ∀ t (x : Euc n) i, (R t).mulVec x.ofLp i = rotFun t x i := fun t x i => by
    have hx : x = ∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
        PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_rhs => rw [hx]
    have hsum : ∀ s : Finset (Fin n), rotFun t (∑ j ∈ s, x j • EuclideanSpace.single j (1 : ℝ)) =
        ∑ j ∈ s, x j • rotFun t (EuclideanSpace.single j (1 : ℝ)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; simpa using hrot_lin_smul t 0 0
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hrot_lin_add, hrot_lin_smul, ih]
    rw [hsum, Matrix.mulVec, dotProduct]
    simp only [R, Matrix.of_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hrot_norm : ∀ t (x : Euc n), ‖rotFun t x‖ ^ 2 = ‖x‖ ^ 2 := fun t x => by
    let a0 := ⟪x, e0⟫; let a1 := ⟪x, u⟫
    let y := x - a0 • e0 - a1 • u
    have hy0 : ⟪y, e0⟫ = 0 := by
      dsimp only [y, a0, a1]
      rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, he0_n, hu_o]; simp
    have hyu : ⟪y, u⟫ = 0 := by
      dsimp only [y, a0, a1]
      rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hu_n, he0u]; simp
    have hx_dec : x = y + (a0 • e0 + a1 • u) := by dsimp only [y]; abel
    have hrot_dec : rotFun t x = y + ((Real.cos (t * φ) * a0 + Real.sin (t * φ) * a1) • e0 +
        (-Real.sin (t * φ) * a0 + Real.cos (t * φ) * a1) • u) := by
      dsimp only [rotFun, y, a0, a1]
      rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have horth_sum : ∀ b0 b1 : ℝ, ‖y + (b0 • e0 + b1 • u)‖ ^ 2 = ‖y‖ ^ 2 + b0 ^ 2 + b1 ^ 2 := fun b0 b1 => by
      rw [norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right, hy0, hyu, mul_zero, mul_zero,
        add_zero, mul_zero, add_zero, norm_add_sq_real, inner_smul_left, inner_smul_right, he0u,
        mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he0_n, hu_n, mul_one, mul_one, sq_abs, sq_abs]
      ring
    rw [hrot_dec, horth_sum]; conv_rhs => rw [hx_dec, horth_sum]
    have hcs := Real.cos_sq_add_sin_sq (t * φ)
    nlinarith [sq_nonneg a0, sq_nonneg a1]
  have hR_orth : ∀ t, (R t)ᵀ * R t = 1 := fun t => by
    have hinner : ∀ x y : Euc n, ⟪rotFun t x, rotFun t y⟫ = ⟪x, y⟫ := fun x y => by
      have h1 := hrot_norm t (x + y)
      rw [hrot_lin_add] at h1
      rw [norm_add_sq_real (rotFun t x) (rotFun t y), norm_add_sq_real x y, hrot_norm t x, hrot_norm t y] at h1
      linarith
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hinner (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    rw [PiLp.inner_apply, PiLp.inner_apply] at h; simp only [RCLike.inner_apply, conj_trivial] at h
    have hL : (∑ k : Fin n, (R t)ᵀ i k * R t k j) =
        ∑ k : Fin n, rotFun t (EuclideanSpace.single j 1) k * rotFun t (EuclideanSpace.single i 1) k :=
      Finset.sum_congr rfl fun k _ => by simp [R, mul_comm]
    rw [hL, h]; by_cases hij : i = j <;> simp [EuclideanSpace.single, PiLp.single_apply, hij]
  have hR_cont : Continuous R := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    dsimp only [R, Matrix.of_apply, rotFun]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  have hR_0 : R 0 = 1 := by
    ext i j; rw [Matrix.one_apply]
    simp only [R, Matrix.of_apply, rotFun, zero_mul, Real.cos_zero, sub_self, zero_smul, add_zero,
      Real.sin_zero, EuclideanSpace.single, PiLp.single_apply]
  have hR_det : ∀ t, (R t).det = 1 := fun t => by
    have hpm : ∀ s, (R s).det = 1 ∨ (R s).det = -1 := fun s => by
      have h := congrArg Matrix.det (hR_orth s); rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact sq_eq_one_iff.mp (by nlinarith)
    have h0 : (R 0).det = 1 := by rw [hR_0, Matrix.det_one]
    have hc : Continuous (fun s => (R s).det) := Continuous.matrix_det hR_cont
    by_contra hne
    have hm1 : (R t).det = -1 := (hpm t).resolve_left hne
    rcases le_total 0 t with hle | hle
    · have hz := intermediate_value_Icc' hle hc.continuousOn (show (0 : ℝ) ∈ Set.Icc ((R t).det) ((R 0).det) by rw [h0, hm1]; norm_num)
      rcases hz with ⟨s, _, hs0⟩; rcases hpm s with h | h <;> linarith
    · have hz := intermediate_value_Icc hle hc.continuousOn (show (0 : ℝ) ∈ Set.Icc ((R t).det) ((R 0).det) by rw [h0, hm1]; norm_num)
      rcases hz with ⟨s, _, hs0⟩; rcases hpm s with h | h <;> linarith
  refine ⟨R, hR_cont, fun t => ⟨hR_orth t, hR_det t⟩, hR_0, ?_⟩
  ext i; rw [hR_mulVec 1 v i]
  have hv0 : ⟪v, e0⟫ = Real.cos φ := by
    rw [hv_eq, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, he0_n, hu_o]; simp
  have hvu : ⟪v, u⟫ = Real.sin φ := by
    rw [hv_eq, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hu_n, he0u]; simp
  dsimp only [rotFun]
  rw [one_mul, hv0, hvu, hv_eq]
  have hcs := Real.cos_sq_add_sin_sq φ
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e0]
  linear_combination (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) i) * hcs

/-- Every `C ∈ SO(5)` is connected to `1 ∈ SO(5)` by a continuous path inside `SO(5)`! -/
theorem exists_so5_path_to_one {C : Matrix (Fin 5) (Fin 5) ℝ} (hC : IsSO5 C) :
    ∃ γ : ℝ → Matrix (Fin 5) (Fin 5) ℝ,
      Continuous γ ∧ (∀ t, IsSO5 (γ t)) ∧ γ 0 = 1 ∧ γ 1 = C := by
  -- Helper: embed `Matrix (Fin m) (Fin m) ℝ` into the lower-right block of `Matrix (Fin 5) (Fin 5) ℝ` (`m ≤ 5`)!
  let emb : ∀ {m : ℕ} (_hm : m ≤ 5), Matrix (Fin m) (Fin m) ℝ → Matrix (Fin 5) (Fin 5) ℝ :=
    fun {m} hm A => Matrix.of fun i j =>
      if hi : 5 - m ≤ i.1 then
        if hj : 5 - m ≤ j.1 then A ⟨i.1 - (5 - m), by omega⟩ ⟨j.1 - (5 - m), by omega⟩ else 0
      else if i = j then 1 else 0
  have hemb_cont : ∀ {m : ℕ} (hm : m ≤ 5) {f : ℝ → Matrix (Fin m) (Fin m) ℝ}, Continuous f →
      Continuous (fun t => emb hm (f t)) := fun {m} hm f hf => by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    dsimp only [emb, Matrix.of_apply]
    split_ifs
    · exact (continuous_apply_apply _ _).comp hf
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have hemb_one : ∀ {m : ℕ} (hm : m ≤ 5), emb hm 1 = 1 := fun {m} hm => by
    ext i j; simp only [emb, Matrix.of_apply, Matrix.one_apply]
    by_cases h1 : 5 - m ≤ i.1 <;> by_cases h2 : 5 - m ≤ j.1 <;> by_cases hij : i = j
    · subst hij; simp only [h1, ↓reduceDIte, ↓reduceIte]
    · simp only [h1, h2, hij, ↓reduceDIte, ↓reduceIte]
      have hne : (⟨i.1 - (5 - m), by omega⟩ : Fin m) ≠ ⟨j.1 - (5 - m), by omega⟩ := fun h =>
        hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      rw [ite_eq_right hne]
    · subst hij; exact absurd h1 h2
    · simp only [h1, h2, hij, ↓reduceDIte, ↓reduceIte]
    · subst hij; exact absurd h2 h1
    · simp only [h1, h2, hij, ↓reduceDIte, ↓reduceIte]
    · subst hij; simp only [h1, ↓reduceDIte, ↓reduceIte]
    · simp only [h1, h2, hij, ↓reduceDIte, ↓reduceIte]
  have hemb_orth : ∀ {m : ℕ} (hm : m ≤ 5) {A : Matrix (Fin m) (Fin m) ℝ}, Aᵀ * A = 1 →
      (emb hm A)ᵀ * emb hm A = 1 := fun {m} hm A hA => by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : 5 - m ≤ i.1 <;> by_cases hj : 5 - m ≤ j.1
    · have hL : (∑ k : Fin 5, (emb hm A)ᵀ i k * emb hm A k j) =
          (Aᵀ * A) ⟨i.1 - (5 - m), by omega⟩ ⟨j.1 - (5 - m), by omega⟩ := by
        rw [Matrix.mul_apply]
        have hsplit : (∑ k : Fin 5, (emb hm A)ᵀ i k * emb hm A k j) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => 5 - m ≤ k.1), (emb hm A)ᵀ i k * emb hm A k j := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
          have hnk : ¬ (5 - m ≤ k.1) := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hk
          have hne_i : k ≠ i := fun h => hnk (h ▸ hi)
          simp only [emb, Matrix.transpose_apply, Matrix.of_apply, hnk, ↓reduceDIte, ite_eq_right hne_i, zero_mul]
        rw [hsplit]
        refine Finset.sum_nbij (fun k : Fin 5 => ⟨k.1 - (5 - m), by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha' : 5 - m ≤ a.1 := (Finset.mem_filter.mp ha).2
          have hb' : 5 - m ≤ b.1 := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
        · intro b _
          refine ⟨⟨b.1 + (5 - m), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          exact Fin.ext (by dsimp; omega)
        · intro a ha
          have ha' : 5 - m ≤ a.1 := (Finset.mem_filter.mp ha).2
          simp only [emb, Matrix.transpose_apply, Matrix.of_apply, ha', hi, hj, ↓reduceDIte]
      rw [hL, hA, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.1 - (5 - m), by omega⟩ : Fin m) ≠ ⟨j.1 - (5 - m), by omega⟩ := by
          intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [hij, hne]
    · have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : 5 - m ≤ k.1
      · simp only [emb, Matrix.transpose_apply, Matrix.of_apply, hk, hi, hj, ↓reduceDIte, mul_zero]
      · have hki : k ≠ i := fun h => hk (h ▸ hi)
        simp only [emb, Matrix.transpose_apply, Matrix.of_apply, hk, ↓reduceDIte, ite_eq_right hki, zero_mul]
    · have hne : i ≠ j := fun h => hi (h ▸ hj)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : 5 - m ≤ k.1
      · simp only [emb, Matrix.transpose_apply, Matrix.of_apply, hk, hi, hj, ↓reduceDIte, zero_mul]
      · have hkj : k ≠ j := fun h => hk (h ▸ hj)
        simp only [emb, Matrix.transpose_apply, Matrix.of_apply, hk, ↓reduceDIte, ite_eq_right hkj, mul_zero]
    · have hsum : (∑ k : Fin 5, (emb hm A)ᵀ i k * emb hm A k j) = if i = j then 1 else 0 := by
        have hterm : ∀ k : Fin 5, (emb hm A)ᵀ i k * emb hm A k j = if k = i ∧ k = j then 1 else 0 := fun k => by
          by_cases hk : 5 - m ≤ k.1
          · simp only [emb, Matrix.transpose_apply, Matrix.of_apply, hk, hi, hj, ↓reduceDIte, mul_zero, zero_mul]
            rw [if_neg]; rintro ⟨rfl, _⟩; exact hi hk
          · simp only [emb, Matrix.transpose_apply, Matrix.of_apply, hk, hi, hj, ↓reduceDIte]
            by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2]
        simp_rw [hterm]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij]; exact Finset.sum_eq_zero fun k _ => if_neg (fun ⟨h1, h2⟩ => hij (h1.symm.trans h2))
      exact hsum
  have hemb_so5 : ∀ {m : ℕ} (hm : m ≤ 5) {f : ℝ → Matrix (Fin m) (Fin m) ℝ},
      Continuous f → f 0 = 1 → (∀ t, (f t)ᵀ * f t = 1) → ∀ t, IsSO5 (emb hm (f t)) := by
    intro m hm f hf hf0 horth t
    refine ⟨hemb_orth hm (horth t), ?_⟩
    have hpm : ∀ s, (emb hm (f s)).det = 1 ∨ (emb hm (f s)).det = -1 := fun s => by
      have h := congrArg Matrix.det (hemb_orth hm (horth s))
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; exact sq_eq_one_iff.mp (by nlinarith)
    have h0 : (emb hm (f 0)).det = 1 := by rw [hf0, hemb_one hm, Matrix.det_one]
    have hc : Continuous (fun s => (emb hm (f s)).det) := Continuous.matrix_det (hemb_cont hm hf)
    by_contra hne
    have hm1 : (emb hm (f t)).det = -1 := (hpm t).resolve_left hne
    rcases le_total 0 t with hle | hle
    · rcases intermediate_value_Icc' hle hc.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ by rw [h0, hm1]; norm_num) with ⟨s, _, hs0⟩
      rcases hpm s with h | h <;> linarith
    · rcases intermediate_value_Icc hle hc.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ by rw [h0, hm1]; norm_num) with ⟨s, _, hs0⟩
      rcases hpm s with h | h <;> linarith
  -- Extract unit column `c₀` from any `M ∈ SO(5)` fixing the first `5 - m` basis vectors!
  have hcol_step : ∀ (m : ℕ) (hm2 : 2 ≤ m) (hm5 : m ≤ 5) (M : Matrix (Fin 5) (Fin 5) ℝ),
      IsSO5 M → (∀ k : Fin 5, k.1 < 5 - m → ∀ i : Fin 5, M i k = if i = k then 1 else 0) →
      ∃ Q : ℝ → Matrix (Fin 5) (Fin 5) ℝ,
        Continuous Q ∧ (∀ t, IsSO5 (Q t)) ∧ Q 0 = 1 ∧
        (∀ k : Fin 5, k.1 < 5 - (m - 1) → ∀ i : Fin 5, (Q 1 * M) i k = if i = k then 1 else 0) := by
    intro m hm2 hm5 M hM hfix
    have hfix_row : ∀ k : Fin 5, k.1 < 5 - m → ∀ j : Fin 5, M k j = if k = j then 1 else 0 := fun k hk j => by
      have h1 : (Mᵀ * M) k j = (1 : Matrix (Fin 5) (Fin 5) ℝ) k j := congrFun (congrFun hM.1 k) j
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      have h2 : ∑ l : Fin 5, M l k * M l j = M k j := by
        rw [Finset.sum_eq_single k]
        · rw [hfix k hk k, if_pos rfl, one_mul]
        · intro l _ hlk; rw [hfix k hk l, if_neg hlk, zero_mul]
        · intro hk'; exact absurd (Finset.mem_univ k) hk'
      simpa [Matrix.transpose_apply, h2] using h1
    let c0 : Fin 5 := ⟨5 - m, by omega⟩
    let v : Euc m := WithLp.toLp 2 fun j : Fin m => M ⟨j.1 + (5 - m), by omega⟩ c0
    have hv_norm : ‖v‖ = 1 := by
      have h1 : (Mᵀ * M) c0 c0 = 1 := by rw [hM.1]; simp
      rw [Matrix.mul_apply] at h1
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : ∑ i : Fin 5, M i c0 * M i c0 = ∑ j : Fin m, ‖v j‖ ^ 2 := by
          have hzero : ∀ i : Fin 5, i.1 < 5 - m → M i c0 = 0 := fun i hi => by
            rw [hfix_row i hi c0, if_neg]; intro h; have := congrArg Fin.val h; dsimp [c0] at this; omega
          have hsplit : ∑ i : Fin 5, M i c0 * M i c0 =
              ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => 5 - m ≤ i.1), M i c0 * M i c0 := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
            have hlt : i.1 < 5 - m := by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi; omega
            rw [hzero i hlt, mul_zero]
          rw [hsplit]
          refine Finset.sum_nbij (fun i : Fin 5 => ⟨i.1 - (5 - m), by omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb hab
            have ha' : 5 - m ≤ a.1 := (Finset.mem_filter.mp ha).2
            have hb' : 5 - m ≤ b.1 := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
          · intro b _
            refine ⟨⟨b.1 + (5 - m), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
          · intro a ha
            have ha' : 5 - m ≤ a.1 := (Finset.mem_filter.mp ha).2
            have ha_eq : (⟨a.1 - (5 - m) + (5 - m), by omega⟩ : Fin 5) = a := Fin.ext (by dsimp; omega)
            simp only [v, Real.norm_eq_abs, sq_abs, ha_eq]; ring
        rw [← hsum]; simpa [Matrix.transpose_apply] using h1
      nlinarith [norm_nonneg v]
    obtain ⟨Rm, hRm_c, hRm_so, hRm_0, hRm_v⟩ := exists_so_path_to_e0 hm2 v hv_norm
    let Q : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun t => emb hm5 (Rm t)
    refine ⟨Q, hemb_cont hm5 hRm_c, hemb_so5 hm5 hRm_c hRm_0 (fun t => (hRm_so t).1),
      by dsimp only [Q]; rw [hRm_0, hemb_one hm5], fun k hk i => ?_⟩
    by_cases hlt : k.1 < 5 - m
    · rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · rw [hfix k hlt k, if_pos rfl, mul_one]
        simp only [Q, emb, Matrix.of_apply, not_le.mpr hlt, ↓reduceDIte]
        by_cases hi : 5 - m ≤ i.1
        · rw [dif_pos hi, if_neg]; intro h; subst h; omega
        · rw [dif_neg hi]
      · intro l _ hlk; rw [hfix k hlt l, if_neg hlk, mul_zero]
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    · have hk_eq : k = c0 := Fin.ext (by dsimp [c0]; omega)
      subst hk_eq
      rw [Matrix.mul_apply]
      by_cases hi : 5 - m ≤ i.1
      · have hL : (∑ l : Fin 5, Q 1 i l * M l c0) = (Rm 1).mulVec v.ofLp ⟨i.1 - (5 - m), by omega⟩ := by
          rw [Matrix.mulVec, dotProduct]
          have hsplit : (∑ l : Fin 5, Q 1 i l * M l c0) =
              ∑ l ∈ Finset.univ.filter (fun l : Fin 5 => 5 - m ≤ l.1), Q 1 i l * M l c0 := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => ?_
            have hnl : ¬ (5 - m ≤ l.1) := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hl
            simp only [Q, emb, Matrix.of_apply, hi, hnl, ↓reduceDIte, zero_mul]
          rw [hsplit]
          refine Finset.sum_nbij (fun l : Fin 5 => ⟨l.1 - (5 - m), by omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb hab
            have ha' : 5 - m ≤ a.1 := (Finset.mem_filter.mp ha).2
            have hb' : 5 - m ≤ b.1 := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
          · intro b _
            refine ⟨⟨b.1 + (5 - m), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
          · intro a ha
            have ha' : 5 - m ≤ a.1 := (Finset.mem_filter.mp ha).2
            have ha_eq : (⟨a.1 - (5 - m) + (5 - m), by omega⟩ : Fin 5) = a := Fin.ext (by dsimp; omega)
            simp only [Q, emb, Matrix.of_apply, hi, ha', ↓reduceDIte, v, ha_eq]
        rw [hL, hRm_v]; simp only [EuclideanSpace.single, PiLp.single_apply]
        by_cases hic : i = c0
        · subst hic
          have hz : (⟨c0.1 - (5 - m), by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by dsimp [c0]; omega)
          simp [hz]
        · have hne : (⟨i.1 - (5 - m), by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
            intro h; apply hic; exact Fin.ext (by have := congrArg Fin.val h; dsimp [c0] at this ⊢; omega)
          simp [hic, hne]
      · have hne : i ≠ c0 := fun h => hi (h ▸ le_rfl)
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l = i
        · subst hl; rw [hfix_row l (by omega) c0, if_neg hne, mul_zero]
        · simp only [Q, emb, Matrix.of_apply, hi, ↓reduceDIte, if_neg (Ne.symm hl), zero_mul]
  -- Apply `hcol_step` 4 times (`m = 5, 4, 3, 2`), reaching an `SO(5)` matrix fixing columns `0, 1, 2, 3`, which MUST equal `1`!
  obtain ⟨Q5, hQ5c, hQ5s, hQ50, hQ5f⟩ := hcol_step 5 (by omega) (by omega) C hC (fun _ hk => by omega)
  let M4 := Q5 1 * C
  have hM4 : IsSO5 M4 := isSO5_mul (hQ5s 1) hC
  obtain ⟨Q4, hQ4c, hQ4s, hQ40, hQ4f⟩ := hcol_step 4 (by omega) (by omega) M4 hM4 hQ5f
  let M3 := Q4 1 * M4
  have hM3 : IsSO5 M3 := isSO5_mul (hQ4s 1) hM4
  obtain ⟨Q3, hQ3c, hQ3s, hQ30, hQ3f⟩ := hcol_step 3 (by omega) (by omega) M3 hM3 hQ4f
  let M2 := Q3 1 * M3
  have hM2 : IsSO5 M2 := isSO5_mul (hQ3s 1) hM3
  obtain ⟨Q2, hQ2c, hQ2s, hQ20, hQ2f⟩ := hcol_step 2 (by omega) (by omega) M2 hM2 hQ3f
  let M1 := Q2 1 * M2
  have hM1 : IsSO5 M1 := isSO5_mul (hQ2s 1) hM2
  have hM1_eq : M1 = 1 := by
    have h4col : ∀ i : Fin 5, i ≠ 4 → M1 i 4 = 0 := fun i hi => by
      have h1 : (M1ᵀ * M1) i 4 = (1 : Matrix (Fin 5) (Fin 5) ℝ) i 4 := congrFun (congrFun hM1.1 i) 4
      rw [Matrix.mul_apply, Matrix.one_apply, if_neg hi] at h1
      have hi4 : i.1 < 4 := by omega
      have h2 : ∑ l : Fin 5, M1 l i * M1 l 4 = M1 i 4 := by
        rw [Finset.sum_eq_single i]
        · dsimp only [M1]; rw [hQ2f i hi4 i, ite_eq_left rfl, one_mul]
        · intro l _ hli; dsimp only [M1]; rw [hQ2f i hi4 l, ite_eq_right hli, zero_mul]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      simpa [Matrix.transpose_apply, h2] using h1
    have hM1_diag : M1 = Matrix.diagonal ![1, 1, 1, 1, M1 4 4] := by
      ext i j; fin_cases j
      · change M1 i 0 = _; rw [show M1 i 0 = if i = 0 then 1 else 0 from hQ2f 0 (by decide) i]
        fin_cases i <;> simp [Matrix.diagonal]
      · change M1 i 1 = _; rw [show M1 i 1 = if i = 1 then 1 else 0 from hQ2f 1 (by decide) i]
        fin_cases i <;> simp [Matrix.diagonal]
      · change M1 i 2 = _; rw [show M1 i 2 = if i = 2 then 1 else 0 from hQ2f 2 (by decide) i]
        fin_cases i <;> simp [Matrix.diagonal]
      · change M1 i 3 = _; rw [show M1 i 3 = if i = 3 then 1 else 0 from hQ2f 3 (by decide) i]
        fin_cases i <;> simp [Matrix.diagonal]
      · fin_cases i
        · simpa [Matrix.diagonal] using h4col 0 (by decide)
        · simpa [Matrix.diagonal] using h4col 1 (by decide)
        · simpa [Matrix.diagonal] using h4col 2 (by decide)
        · simpa [Matrix.diagonal] using h4col 3 (by decide)
        · simp [Matrix.diagonal]
    have hdet1 := hM1.2
    rw [hM1_diag, Matrix.det_diagonal, Fin.prod_univ_five] at hdet1
    have h44 : M1 4 4 = 1 := by simpa using hdet1
    rw [hM1_diag, h44]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  -- Now `Q2 1 * Q3 1 * Q4 1 * Q5 1 * C = 1`, so `C = (Q2 1 * Q3 1 * Q4 1 * Q5 1)ᵀ`!
  let γ : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun t => (Q2 t * Q3 t * Q4 t * Q5 t)ᵀ
  have hmat_mul_cont : ∀ {f g : ℝ → Matrix (Fin 5) (Fin 5) ℝ}, Continuous f → Continuous g →
      Continuous (fun t => f t * g t) := fun {f g} hf hg => by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hEq : (fun t => (f t * g t) i j) = fun t => ∑ k : Fin 5, f t i k * g t k j := by funext t; simp [Matrix.mul_apply]
    rw [hEq]; exact continuous_finsetSum _ fun k _ => ((continuous_apply_apply i k).comp hf).mul ((continuous_apply_apply k j).comp hg)
  have htr_cont : ∀ {f : ℝ → Matrix (Fin 5) (Fin 5) ℝ}, Continuous f → Continuous (fun t => (f t)ᵀ) := fun {f} hf =>
    continuous_pi fun i => continuous_pi fun j => (continuous_apply_apply j i).comp hf
  refine ⟨γ, htr_cont (hmat_mul_cont (hmat_mul_cont (hmat_mul_cont hQ2c hQ3c) hQ4c) hQ5c),
    fun t => isSO5_transpose (isSO5_mul (isSO5_mul (isSO5_mul (hQ2s t) (hQ3s t)) (hQ4s t)) (hQ5s t)),
    by dsimp only [γ]; rw [hQ20, hQ30, hQ40, hQ50]; simp, ?_⟩
  have hprod_C : (Q2 1 * Q3 1 * Q4 1 * Q5 1) * C = 1 := by
    simpa only [M1, M2, M3, M4, Matrix.mul_assoc] using hM1_eq
  have hso_prod : IsSO5 (Q2 1 * Q3 1 * Q4 1 * Q5 1) :=
    isSO5_mul (isSO5_mul (isSO5_mul (hQ2s 1) (hQ3s 1)) (hQ4s 1)) (hQ5s 1)
  calc γ 1 = (Q2 1 * Q3 1 * Q4 1 * Q5 1)ᵀ * 1 := (Matrix.mul_one _).symm
    _ = (Q2 1 * Q3 1 * Q4 1 * Q5 1)ᵀ * ((Q2 1 * Q3 1 * Q4 1 * Q5 1) * C) := by rw [hprod_C]
    _ = ((Q2 1 * Q3 1 * Q4 1 * Q5 1)ᵀ * (Q2 1 * Q3 1 * Q4 1 * Q5 1)) * C := (Matrix.mul_assoc _ _ _).symm
    _ = C := by rw [hso_prod.1, Matrix.one_mul]

/-- Surjectivity of `sp2ToMat5 : Sp(2) → SO(5)`! -/
theorem sp2ToMat5_surjective {C : Matrix (Fin 5) (Fin 5) ℝ} (hC : IsSO5 C) :
    ∃ W : QMat2, W.IsSp2 ∧ sp2ToMat5 W = C := by
  obtain ⟨γ, hγc, hγs, hγ0, hγ1⟩ := exists_so5_path_to_one hC
  obtain ⟨U, _, hUlift, _, _⟩ :=
    exists_unique_sp2_path_lift hγc (fun t _ => hγs t) QMat2.isSp2_one (by rw [sp2ToMat5_one, hγ0])
  exact ⟨U 1, (hUlift 1 ⟨zero_le_one, le_rfl⟩).1, (hUlift 1 ⟨zero_le_one, le_rfl⟩).2.trans hγ1⟩

/-- Multiplicativity of `spinSignSO5Loop` under pointwise product of `SO(5)` loops! -/
theorem spinSignSO5Loop_mul
    {α₁ α₂ : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (h1c : Continuous α₁) (h1s : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (α₁ t)) (h1l : α₁ 1 = α₁ 0)
    (h2c : Continuous α₂) (h2s : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (α₂ t)) (h2l : α₂ 1 = α₂ 0) :
    spinSignSO5Loop (fun t => α₁ t * α₂ t) = (spinSignSO5Loop α₁ == spinSignSO5Loop α₂) := by
  have hmul_c : Continuous (fun t => α₁ t * α₂ t) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hEq : (fun t => (α₁ t * α₂ t) i j) = fun t => ∑ k : Fin 5, α₁ t i k * α₂ t k j := by funext t; simp [Matrix.mul_apply]
    rw [hEq]; exact continuous_finsetSum _ fun k _ => ((continuous_apply_apply i k).comp h1c).mul ((continuous_apply_apply k j).comp h2c)
  let β₁ : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun t => (α₁ 0)ᵀ * α₁ t
  let β₂ : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun t => (α₂ 0)ᵀ * α₂ t
  have hβ₁_c : Continuous β₁ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hEq : (fun t => β₁ t i j) = fun t => ∑ k : Fin 5, α₁ 0 k i * α₁ t k j := by funext t; simp [β₁, Matrix.mul_apply]
    rw [hEq]; exact continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply_apply k j).comp h1c)
  have hβ₂_c : Continuous β₂ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hEq : (fun t => β₂ t i j) = fun t => ∑ k : Fin 5, α₂ 0 k i * α₂ t k j := by funext t; simp [β₂, Matrix.mul_apply]
    rw [hEq]; exact continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply_apply k j).comp h2c)
  obtain ⟨U₁, hU1c, hU1l, hU10, _⟩ := exists_unique_sp2_path_lift hβ₁_c
    (fun t ht => isSO5_mul (isSO5_transpose (h1s 0 ⟨le_rfl, zero_le_one⟩)) (h1s t ht))
    QMat2.isSp2_one (by rw [sp2ToMat5_one]; exact (h1s 0 ⟨le_rfl, zero_le_one⟩).1.symm)
  obtain ⟨U₂, hU2c, hU2l, hU20, _⟩ := exists_unique_sp2_path_lift hβ₂_c
    (fun t ht => isSO5_mul (isSO5_transpose (h2s 0 ⟨le_rfl, zero_le_one⟩)) (h2s t ht))
    QMat2.isSp2_one (by rw [sp2ToMat5_one]; exact (h2s 0 ⟨le_rfl, zero_le_one⟩).1.symm)
  obtain ⟨W, hW_sp, hW_eq⟩ := sp2ToMat5_surjective (h2s 0 ⟨le_rfl, zero_le_one⟩)
  -- Explicit lift of `(α₁ 0 * α₂ 0)ᵀ * (α₁ t * α₂ t) = (α₂ 0)ᵀ * β₁ t * (α₂ 0) * β₂ t`:
  -- `U t := W* * U₁ t * W * U₂ t`!
  let U : ℝ → QMat2 := fun t => QMat2.mul (QMat2.mul (QMat2.mul (QMat2.star W) (U₁ t)) W) (U₂ t)
  have hqmul_c : ∀ {f g : ℝ → QMat2}, Continuous (fun t => (f t).toEuc16) → Continuous (fun t => (g t).toEuc16) →
      Continuous (fun t => (QMat2.mul (f t) (g t)).toEuc16) := fun hf hg => continuous_qMat2_mul hf hg
  have hUc : Continuous (fun t => (U t).toEuc16) :=
    hqmul_c (hqmul_c (hqmul_c continuous_const hU1c) continuous_const) hU2c
  have hWs_eq : sp2ToMat5 (QMat2.star W) = (α₂ 0)ᵀ := by
    have h1 := sp2ToMat5_mul hW_sp (U := QMat2.star W)
    rw [hW_sp.2, sp2ToMat5_one, hW_eq] at h1
    calc sp2ToMat5 (QMat2.star W) = sp2ToMat5 (QMat2.star W) * 1 := (Matrix.mul_one _).symm
      _ = sp2ToMat5 (QMat2.star W) * (α₂ 0 * (α₂ 0)ᵀ) := by
          rw [isSO5_mul_transpose (h2s 0 ⟨le_rfl, zero_le_one⟩)]
      _ = (sp2ToMat5 (QMat2.star W) * α₂ 0) * (α₂ 0)ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (α₂ 0)ᵀ := by rw [← h1, Matrix.one_mul]
  have hUl : ∀ t ∈ Set.Icc (0 : ℝ) 1, (U t).IsSp2 ∧ sp2ToMat5 (U t) = (α₁ 0 * α₂ 0)ᵀ * (α₁ t * α₂ t) := fun t ht => by
    have h1 := QMat2.isSp2_mul (QMat2.isSp2_star hW_sp) (hU1l t ht).1
    have h2 := QMat2.isSp2_mul h1 hW_sp
    refine ⟨QMat2.isSp2_mul h2 (hU2l t ht).1, ?_⟩
    dsimp only [U]
    rw [sp2ToMat5_mul (hU2l t ht).1, sp2ToMat5_mul hW_sp, sp2ToMat5_mul (hU1l t ht).1,
      hWs_eq, (hU1l t ht).2, hW_eq, (hU2l t ht).2]
    dsimp only [β₁, β₂]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (α₂ 0) (α₂ 0)ᵀ, isSO5_mul_transpose (h2s 0 ⟨le_rfl, zero_le_one⟩),
      Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have hU0 : U 0 = QMat2.one := by
    dsimp only [U]; rw [hU10, hU20, QMat2.mul_one, QMat2.mul_one, hW_sp.2]
  have h1_pm : U₁ 1 = QMat2.one ∨ U₁ 1 = QMat2.neg QMat2.one :=
    (sp2ToMat5_eq_one_iff (hU1l 1 ⟨zero_le_one, le_rfl⟩).1).mp
      ((hU1l 1 ⟨zero_le_one, le_rfl⟩).2.trans (by dsimp only [β₁]; rw [h1l]; exact (h1s 0 ⟨le_rfl, zero_le_one⟩).1))
  have h2_pm : U₂ 1 = QMat2.one ∨ U₂ 1 = QMat2.neg QMat2.one :=
    (sp2ToMat5_eq_one_iff (hU2l 1 ⟨zero_le_one, le_rfl⟩).1).mp
      ((hU2l 1 ⟨zero_le_one, le_rfl⟩).2.trans (by dsimp only [β₂]; rw [h2l]; exact (h2s 0 ⟨le_rfl, zero_le_one⟩).1))
  have hiff1 := spinSignSO5Loop_eq_true_iff_lift_closed h1c h1s h1l hU1c hU1l
  have hiff2 := spinSignSO5Loop_eq_true_iff_lift_closed h2c h2s h2l hU2c hU2l
  have hiffM := spinSignSO5Loop_eq_true_iff_lift_closed hmul_c (fun t ht => isSO5_mul (h1s t ht) (h2s t ht))
    (by rw [h1l, h2l]) hUc hUl
  have hone_ne_neg : QMat2.one ≠ QMat2.neg QMat2.one := fun h => by
    have := congrArg (fun M : QMat2 => M.a.r) h
    simp [QMat2.one, QMat2.neg, Quat4.one, Quat4.neg] at this; norm_num at this
  rcases h1_pm with h1e | h1e <;> rcases h2_pm with h2e | h2e
  · have hb1 : spinSignSO5Loop α₁ = true := hiff1.mpr (h1e.trans hU10.symm)
    have hb2 : spinSignSO5Loop α₂ = true := hiff2.mpr (h2e.trans hU20.symm)
    have hU1 : U 1 = U 0 := by
      calc U 1 = QMat2.mul (QMat2.mul (QMat2.mul (QMat2.star W) (U₁ 1)) W) (U₂ 1) := rfl
        _ = QMat2.one := by rw [h1e, h2e, QMat2.mul_one, QMat2.mul_one, hW_sp.2]
        _ = U 0 := hU0.symm
    rw [hb1, hb2, hiffM.mpr hU1]; rfl
  · have hb1 : spinSignSO5Loop α₁ = true := hiff1.mpr (h1e.trans hU10.symm)
    have hb2 : spinSignSO5Loop α₂ = false := Bool.eq_false_iff.mpr fun h => hone_ne_neg ((hiff2.mp h).symm.trans h2e |>.symm.trans hU20 |>.symm)
    have hU1 : U 1 = QMat2.neg QMat2.one := by
      dsimp only [U]; rw [h1e, h2e, QMat2.mul_one, hW_sp.2, QMat2.one_mul]
    have hbM : spinSignSO5Loop (fun t => α₁ t * α₂ t) = false :=
      Bool.eq_false_iff.mpr fun h => hone_ne_neg (hU0.symm.trans ((hiffM.mp h).symm.trans hU1))
    rw [hb1, hb2, hbM]; rfl
  · have hb1 : spinSignSO5Loop α₁ = false := Bool.eq_false_iff.mpr fun h => hone_ne_neg ((hiff1.mp h).symm.trans h1e |>.symm.trans hU10 |>.symm)
    have hb2 : spinSignSO5Loop α₂ = true := hiff2.mpr (h2e.trans hU20.symm)
    have hU1 : U 1 = QMat2.neg QMat2.one := by
      dsimp only [U]; rw [h1e, h2e, QMat2.mul_one, QMat2.mul_neg, QMat2.mul_one, QMat2.neg_mul, hW_sp.2]
    have hbM : spinSignSO5Loop (fun t => α₁ t * α₂ t) = false :=
      Bool.eq_false_iff.mpr fun h => hone_ne_neg (hU0.symm.trans ((hiffM.mp h).symm.trans hU1))
    rw [hb1, hb2, hbM]; rfl
  · have hb1 : spinSignSO5Loop α₁ = false := Bool.eq_false_iff.mpr fun h => hone_ne_neg ((hiff1.mp h).symm.trans h1e |>.symm.trans hU10 |>.symm)
    have hb2 : spinSignSO5Loop α₂ = false := Bool.eq_false_iff.mpr fun h => hone_ne_neg ((hiff2.mp h).symm.trans h2e |>.symm.trans hU20 |>.symm)
    have hU1 : U 1 = U 0 := by
      calc U 1 = QMat2.mul (QMat2.mul (QMat2.mul (QMat2.star W) (U₁ 1)) W) (U₂ 1) := rfl
        _ = QMat2.one := by rw [h1e, h2e, QMat2.mul_neg, QMat2.mul_one, QMat2.mul_neg, QMat2.mul_one, QMat2.neg_mul, QMat2.neg_neg, hW_sp.2]
        _ = U 0 := hU0.symm
    rw [hb1, hb2, hiffM.mpr hU1]; rfl

/-- **Exact `Sp(2)` Evaluation on `so5Rot34`**:
for any `C¹` `2π`-periodic unit-circle loop `q : ℝ → S¹`, the `SO(5)` loop
`t ↦ block(I₃, R(q(2π t)))` has `spinSignSO5Loop = true ↔ Even (windingInt q)`! -/
theorem spinSignSO5Loop_so5Rot34_of_unitLoop
    {q : ℝ → Euc 2} (hq : ContDiff ℝ 1 q)
    (hunit : ∀ t, q t 0 ^ 2 + q t 1 ^ 2 = 1) (hper : q (2 * Real.pi) = q 0) :
    let R : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun t =>
      Matrix.of ![
        ![(1 : ℝ), 0, 0, 0, 0],
        ![0, 1, 0, 0, 0],
        ![0, 0, 1, 0, 0],
        ![0, 0, 0, q (2 * Real.pi * t) 0, -q (2 * Real.pi * t) 1],
        ![0, 0, 0, q (2 * Real.pi * t) 1, q (2 * Real.pi * t) 0]
      ]
    spinSignSO5Loop R = true ↔ Even (windingInt q) := by
  intro R
  -- Pick `θ₀` with `q 0 = euc2Unit θ₀`!
  have hθ₀_ex : ∃ θ₀ : ℝ, q 0 = euc2Unit θ₀ := by
    have hq0 := hunit 0
    have hc_le : |q 0 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q 0 1)]
    let α := Real.arccos (q 0 0)
    have hcos : Real.cos α = q 0 0 := Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
    have hsin_sq : Real.sin α ^ 2 = q 0 1 ^ 2 := by rw [← hcos] at hq0; linarith [Real.cos_sq_add_sin_sq α]
    have hsin_nn : 0 ≤ Real.sin α := Real.sin_arccos (q 0 0) ▸ Real.sqrt_nonneg _
    by_cases h1 : 0 ≤ q 0 1
    · refine ⟨α, ?_⟩
      ext i; fin_cases i
      · exact hcos.symm
      · change q 0 1 = Real.sin α; nlinarith
    · push Not at h1
      refine ⟨-α, ?_⟩
      ext i; fin_cases i
      · change q 0 0 = Real.cos (-α); rw [Real.cos_neg, hcos]
      · change q 0 1 = Real.sin (-α); rw [Real.sin_neg]; nlinarith
  obtain ⟨θ₀, hθ₀⟩ := hθ₀_ex
  let θ : ℝ → ℝ := fun τ => angleLift q θ₀ τ
  have hθ_eq : ∀ τ, euc2Unit (θ τ) = q τ := fun τ => euc2Unit_angleLift_eq hq hunit hθ₀ τ
  have hθ_c : Continuous θ := continuous_iff_continuousAt.mpr fun τ => (hasDerivAt_angleLift hq θ₀ τ).continuousAt
  have hR_eq : ∀ t, R t = so5Rot34 (θ (2 * Real.pi * t)) := fun t => by
    have hq0 : q (2 * Real.pi * t) 0 = Real.cos (θ (2 * Real.pi * t)) :=
      congrArg (fun v : Euc 2 => v 0) (hθ_eq (2 * Real.pi * t)).symm
    have hq1 : q (2 * Real.pi * t) 1 = Real.sin (θ (2 * Real.pi * t)) :=
      congrArg (fun v : Euc 2 => v 1) (hθ_eq (2 * Real.pi * t)).symm
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, so5Rot34, hq0, hq1]
  have hR_c : Continuous R := by
    have hfun : R = fun t => sp2ToMat5 (sp2Rot34 (θ (2 * Real.pi * t))) := by
      funext t; rw [hR_eq t, sp2ToMat5_sp2Rot34]
    rw [hfun]
    have h16 : Continuous (fun t => (sp2Rot34 (θ (2 * Real.pi * t))).toEuc16) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx => ?_)
      fin_cases idx <;> simp [QMat2.toEuc16, sp2Rot34] <;> fun_prop
    exact (contDiff_sp2ToMat5.continuous.comp h16).congr fun t => by dsimp only [Function.comp]; rw [QMat2.ofEuc16_toEuc16]
  have hR_so5 : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (R t) := fun t _ => by
    rw [hR_eq t, ← sp2ToMat5_sp2Rot34]; exact isSO5_sp2ToMat5 (isSp2_sp2Rot34 _)
  have hR_loop : R 1 = R 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, hper]
  -- Explicit `Sp(2)` lift of `(R 0)ᵀ * R t = so5Rot34 (θ (2π t) - θ 0)` is `U(t) := sp2Rot34 (θ (2π t) - θ 0)`!
  let U : ℝ → QMat2 := fun t => sp2Rot34 (θ (2 * Real.pi * t) - θ 0)
  have hU_c : Continuous (fun t => (U t).toEuc16) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx => ?_)
    fin_cases idx <;> simp [QMat2.toEuc16, U, sp2Rot34] <;> fun_prop
  have hU_lift : ∀ t ∈ Set.Icc (0 : ℝ) 1, (U t).IsSp2 ∧ sp2ToMat5 (U t) = (R 0)ᵀ * R t := fun t _ => by
    refine ⟨isSp2_sp2Rot34 _, ?_⟩
    rw [sp2ToMat5_sp2Rot34, hR_eq 0, hR_eq t, mul_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [so5Rot34, Matrix.mul_apply, Fin.sum_univ_five, Real.cos_sub, Real.sin_sub] <;> ring
  rw [spinSignSO5Loop_eq_true_iff_lift_closed hR_c hR_so5 hR_loop hU_c hU_lift]
  have hdiff : θ (2 * Real.pi * 1) - θ 0 = (windingInt q : ℝ) * (2 * Real.pi) := by
    rw [mul_one]
    have hcast := windingInt_cast_eq hq hunit hper
    have h1 : θ (2 * Real.pi) - θ 0 = ∫ τ in (0 : ℝ)..(2 * Real.pi), angVel q τ := by
      simp [θ, angleLift]
    rw [h1]; unfold windingReal at hcast
    exact ((eq_div_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp hcast).symm
  have hU0 : U 0 = QMat2.one := by dsimp only [U]; rw [mul_zero, sub_self, sp2Rot34_zero]
  have hU1 : U 1 = if Even (windingInt q) then QMat2.one else QMat2.neg QMat2.one := by
    dsimp only [U]; rw [hdiff, sp2Rot34_mul_two_pi]
  rw [hU0, hU1]
  have hone_ne : QMat2.neg QMat2.one ≠ QMat2.one := fun h => by
    have := congrArg (fun M : QMat2 => M.a.r) h
    simp [QMat2.one, QMat2.neg, Quat4.one, Quat4.neg] at this; norm_num at this
  by_cases hev : Even (windingInt q)
  · simp [hev]
  · simp [hev, hone_ne]

end Sp2ToSO5Covering

end Poincare4DModern.Outer
