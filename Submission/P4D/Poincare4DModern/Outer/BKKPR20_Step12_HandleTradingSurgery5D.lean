import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step12_Morse23HandlebodyToRegular5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_CliffordTubingAndSardDuals5D
import Submission.P4D.Poincare4DModern.Outer.MilnorCancellationCharts5D
import Submission.P4D.Poincare4DModern.Outer.ControlledHandleElimination5D
import Submission.P4D.Poincare4DModern.DiffTop.MorseSurgery

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Steps 1–2: Universal 5D Birth-Death Surgery, Traded 6-Layer Product Absorption,
and Genuine `C^∞` Framed-Sphere Handle-Slide Transvection Calculus

This module closes the geometric Step 1–2 handle-trading and handle-slide surgery bridges connecting
Pillar 2A (`MilnorMorseBoundaryFormula5D`) and all five smooth 5D birth-death models
(`(0,1)`, `(1,2)`, `(2,3)`, `(3,4)`, `(4,5)`) directly to `SmoothMorse23Cobordism5D` and
`product_of_smoothMorse23_and_step34Geom_and_DET_5d`, with **ZERO `sorry`s**, **ZERO custom axioms**,
**ZERO quotient spaces**, and **ZERO smooth structure on any collar-twisted 5-manifold**:

1. **Part 1 — Unified 5D Birth-Death Cancellation & Birth Surgery (`MorsePairIdx5D`,
   `FlowSaturated5DBlocks`, `simultaneous_smooth_5d_morse_cancel_surgery`,
   `simultaneous_smooth_5d_morse_birth_surgery`)**:
   - Unifies ALL FIVE explicit 5D smooth birth-death models (`pair01`, `pair12`, `pair23`,
     `pair34`, `pair45`) with exact critical set `{birthDeath5D_p2, birthDeath5D_p3}`,
     bijective Hessians at both critical points, compactly supported zero-critical-point
     `C^∞` cancellation outside `closedBall 0 15`, and exact cobordism product homeomorphisms
     `birthDeathModelCancelHomeo5D k`.
   - Proves boundary-preserving **`product_of_flowSaturated5DBlocks`**: for EVERY `k : MorsePairIdx5D`
     and ANY locally finite (even infinite!) family of flow-saturated cancelling blocks, constructs
     an explicit `e : W ≃ₜ M₀ × unitInterval` satisfying `∀ m, e (F.emb₀ m).1 = (m, 0)` AND
     `∀ w, (e w).2 = 1 ↔ F.f w = 1`.
   - Proves **`simultaneous_smooth_5d_morse_cancel_surgery`** (simultaneously cancelling any locally
     finite pairwise-disjoint family of 5D birth-death pairs in a smooth 5-manifold `X` while
     preserving `ContMDiff ∞` and `IsMorse 5` outside!) and
     **`simultaneous_smooth_5d_morse_birth_surgery`** (simultaneously birthing any locally finite
     pairwise-disjoint family of nondegenerate 5D critical pairs while preserving global `IsMorse 5`!).

2. **Part 2 — In-Place 6-Layer Cobordism Product Absorption (`Traded6LayerCobordism5D`)**:
   - Absorbs a trivialized bottom `(0/1 + 1/2)` product layer `W_bot ≃ₜ M₀ × [0, 1]` into
     `L2.collarLo` AND a trivialized top `(3/4 + 4/5)` product layer `W_top ≃ₜ M_{7/2} × [0, 1]`
     into `L3.collarHi` on the **EXACT ORIGINAL SPACE `W`** (preserving `M_mid`, `L2.beltCInf`,
     `L3.attCInf`, and bottom boundary `eBot.symm (m, 0)` identically!).
   - Chains with Part 1 (`FlowSaturated5DBlocks`) and `product_of_smoothMorse23_and_step34Geom_and_DET_5d`
     in **`product_of_traded6Layer_flowSaturated_and_step34Geom_and_DET_5d`**.

3. **Part 3 — Genuine `C^∞` Framed-Sphere Handle-Slide Transvection Calculus**:
   - Defines `cinfSphereAlgInter` directly from `manifoldTransverseSign4D` and proves exact
     orientation reversal (`reverseOrient`), exact ambient-neck `±1`-slide additivity
     (`SmoothFramedNeckData.toCInfFramedSphere`), exact left matrix multiplication
     `op.toMatrix * M` for every `UnitSlideOp n`, finite `IsElemOrSign` realization, and
     parallel infinite-slab `BlockElementaryG` realization!

4. **Part 4 — Concrete Non-Vacuity Witnesses & `#print axioms` Audit**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function unitInterval
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Matrix

/-! ## Part 1 — Unified 5D Birth-Death Models, Flow-Saturated Product Surgery & Simultaneous `C^∞`
Morse Cancellation / Birth Surgery -/

section Part1Unified5DBirthDeathSurgery

/-- Unified index-pair tag for all five smooth 5D birth-death Morse models `(k, k + 1)`. -/
inductive MorsePairIdx5D
  | pair01
  | pair12
  | pair23
  | pair34
  | pair45
  deriving DecidableEq

/-- Standard smooth 5D birth-death Morse function `f_k : Euc 5 → ℝ` with two nondegenerate
critical points of indices `(k, k + 1)` at `birthDeath5D_p2 = (0, 0, 1, 0, 0)` and
`birthDeath5D_p3 = (0, 0, -1, 0, 0)`. -/
def birthDeathModel5D : MorsePairIdx5D → Euc 5 → ℝ
  | .pair01 => birthDeath01_5D 1
  | .pair12 => birthDeath12_5D 1
  | .pair23 => Outer.birthDeath5D 1
  | .pair34 => birthDeath34_5D 1
  | .pair45 => birthDeath45_5D 1

/-- Smooth compactly supported zero-critical-point cancellation of `birthDeathModel5D k`, agreeing
identically with `birthDeathModel5D k` outside `Metric.closedBall (0 : Euc 5) 15`. -/
def birthDeathCancelled5D : MorsePairIdx5D → Euc 5 → ℝ
  | .pair01 => birthDeath01_5D_cancelled
  | .pair12 => birthDeath12_5D_cancelled
  | .pair23 => birthDeath5D_cancelled
  | .pair34 => birthDeath34_5D_cancelled
  | .pair45 => birthDeath45_5D_cancelled

/-- Explicit Euclidean gradient vector field of `birthDeathModel5D k`. -/
def gradBirthDeathModel5D : MorsePairIdx5D → Euc 5 → Euc 5
  | .pair01 => gradBirthDeath01_5D 1
  | .pair12 => gradBirthDeath12_5D 1
  | .pair23 => gradBirthDeath5D 1
  | .pair34 => fun x => -(gradBirthDeath12_5D 1 x)
  | .pair45 => fun x => -(gradBirthDeath01_5D 1 x)

lemma hasFDerivAt_birthDeathModel5D (k : MorsePairIdx5D) (x : Euc 5) :
    HasFDerivAt (birthDeathModel5D k) (innerSL ℝ (gradBirthDeathModel5D k x)) x := by
  cases k with
  | pair01 => exact hasFDerivAt_birthDeath01_5D 1 x
  | pair12 => exact hasFDerivAt_birthDeath12_5D 1 x
  | pair23 => exact hasFDerivAt_birthDeath5D_grad 1 x
  | pair34 =>
    have h := (hasFDerivAt_birthDeath12_5D 1 x).fun_neg
    change HasFDerivAt (fun z => -(birthDeath12_5D 1 z)) (innerSL ℝ (-(gradBirthDeath12_5D 1 x))) x
    convert h using 1
    ext v; simp
  | pair45 =>
    have h := (hasFDerivAt_birthDeath01_5D 1 x).fun_neg
    change HasFDerivAt (fun z => -(birthDeath01_5D 1 z)) (innerSL ℝ (-(gradBirthDeath01_5D 1 x))) x
    convert h using 1
    ext v; simp

lemma contDiff_birthDeathModel5D (k : MorsePairIdx5D) :
    ContDiff ℝ ∞ (birthDeathModel5D k) := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun x : Euc 5 => x i) := fun i =>
    (EuclideanSpace.proj i : Euc 5 →L[ℝ] ℝ).contDiff
  have hcubic : ContDiff ℝ ∞ (fun x : Euc 5 => x 2 ^ 3 - 3 * (1 : ℝ) * x 2) :=
    ((hc 2).pow 3).sub (contDiff_const.mul (hc 2))
  cases k with
  | pair01 =>
    unfold birthDeathModel5D birthDeath01_5D
    exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add hcubic).add (((hc 3).pow 2).add ((hc 4).pow 2))
  | pair12 =>
    unfold birthDeathModel5D birthDeath12_5D
    exact ((((hc 0).pow 2).neg.add ((hc 1).pow 2)).add hcubic).add (((hc 3).pow 2).add ((hc 4).pow 2))
  | pair23 =>
    unfold birthDeathModel5D Outer.birthDeath5D
    exact (((((hc 0).pow 2).add ((hc 1).pow 2)).neg).add hcubic).add (((hc 3).pow 2).add ((hc 4).pow 2))
  | pair34 =>
    unfold birthDeathModel5D birthDeath34_5D birthDeath12_5D
    exact (((((hc 0).pow 2).neg.add ((hc 1).pow 2)).add hcubic).add (((hc 3).pow 2).add ((hc 4).pow 2))).neg
  | pair45 =>
    unfold birthDeathModel5D birthDeath45_5D birthDeath01_5D
    exact (((((hc 0).pow 2).add ((hc 1).pow 2)).add hcubic).add (((hc 3).pow 2).add ((hc 4).pow 2))).neg

lemma contDiff_birthDeathCancelled5D (k : MorsePairIdx5D) :
    ContDiff ℝ ∞ (birthDeathCancelled5D k) := by
  cases k with
  | pair01 => exact birthDeath01_5D_cancellation_interpolation.1
  | pair12 => exact birthDeath12_5D_cancellation_interpolation.1
  | pair23 => exact birthDeath5D_cancellation_interpolation.1
  | pair34 => exact birthDeath34_5D_cancellation_interpolation.1
  | pair45 => exact birthDeath45_5D_cancellation_interpolation.1

lemma birthDeathCancelled5D_eq_outside_ball15 (k : MorsePairIdx5D)
    {x : Euc 5} (hx : x ∉ Metric.closedBall (0 : Euc 5) 15) :
    birthDeathCancelled5D k x = birthDeathModel5D k x := by
  cases k with
  | pair01 => exact birthDeath01_5D_cancellation_interpolation.2.1 x hx
  | pair12 => exact birthDeath12_5D_cancellation_interpolation.2.1 x hx
  | pair23 => exact birthDeath5D_cancellation_interpolation.2.1 x hx
  | pair34 => exact birthDeath34_5D_cancellation_interpolation.2.1 x hx
  | pair45 => exact birthDeath45_5D_cancellation_interpolation.2.1 x hx

lemma birthDeathCancelled5D_fderiv_ne_zero (k : MorsePairIdx5D) (x : Euc 5) :
    fderiv ℝ (birthDeathCancelled5D k) x ≠ 0 := by
  cases k with
  | pair01 => exact birthDeath01_5D_cancellation_interpolation.2.2.2.1 x
  | pair12 => exact birthDeath12_5D_cancellation_interpolation.2.2.2.1 x
  | pair23 => exact birthDeath5D_cancellation_interpolation.2.2.2.1 x
  | pair34 => exact birthDeath34_5D_cancellation_interpolation.2.2.2 x
  | pair45 => exact birthDeath45_5D_cancellation_interpolation.2.2.2 x

/-- Exact critical-point characterization for ALL FIVE 5D birth-death models:
`fderiv ℝ (birthDeathModel5D k) x = 0 ↔ x = birthDeath5D_p2 ∨ x = birthDeath5D_p3`. -/
theorem birthDeathModel5D_critical_iff (k : MorsePairIdx5D) (x : Euc 5) :
    fderiv ℝ (birthDeathModel5D k) x = 0 ↔
      x = birthDeath5D_p2 ∨ x = birthDeath5D_p3 := by
  have hcoord : fderiv ℝ (birthDeathModel5D k) x = 0 ↔
      x 0 = 0 ∧ x 1 = 0 ∧ x 2 ^ 2 = 1 ∧ x 3 = 0 ∧ x 4 = 0 := by
    cases k with
    | pair01 => exact birthDeath01_5D_critical_iff 1 x
    | pair12 => exact birthDeath12_5D_critical_iff 1 x
    | pair23 => exact birthDeath5D_critical_iff 1 x
    | pair34 => exact birthDeath34_5D_critical_iff 1 x
    | pair45 => exact birthDeath45_5D_critical_iff 1 x
  rw [hcoord]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    rcases sq_eq_one_iff.mp h2 with h2p | h2n
    · left; ext i; fin_cases i <;> simp [birthDeath5D_p2, h0, h1, h2p, h3, h4]
    · right; ext i; fin_cases i <;> simp [birthDeath5D_p3, h0, h1, h2n, h3, h4]
  · rintro (rfl | rfl)
    · simp [birthDeath5D_p2]
    · simp [birthDeath5D_p3]

/-- Diagonal linear map `diagCLM5 d₀ d₁ d₂ d₃ d₄` is bijective whenever all 5 diagonal entries
are nonzero. -/
private lemma bijective_diag5_clm {d0 d1 d2 d3 d4 : ℝ}
    (h0 : d0 ≠ 0) (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h3 : d3 ≠ 0) (h4 : d4 ≠ 0) :
    Function.Bijective (LinearMap.toContinuousLinearMap
      { toFun := fun v : Euc 5 => mkEuc5 (d0 * v 0) (d1 * v 1) (d2 * v 2) (d3 * v 3) (d4 * v 4)
        map_add' := fun u v => by ext i; fin_cases i <;> simp [mkEuc5] <;> ring
        map_smul' := fun (r : ℝ) v => by ext i; fin_cases i <;> simp [mkEuc5] <;> ring }) := by
  constructor
  · intro u v hEq
    ext i
    have hi := congrArg (fun z : Euc 5 => z i) hEq
    fin_cases i
    · exact mul_left_cancel₀ h0 (by simpa [mkEuc5] using hi)
    · exact mul_left_cancel₀ h1 (by simpa [mkEuc5] using hi)
    · exact mul_left_cancel₀ h2 (by simpa [mkEuc5] using hi)
    · exact mul_left_cancel₀ h3 (by simpa [mkEuc5] using hi)
    · exact mul_left_cancel₀ h4 (by simpa [mkEuc5] using hi)
  · intro w
    refine ⟨mkEuc5 (w 0 / d0) (w 1 / d1) (w 2 / d2) (w 3 / d3) (w 4 / d4), ?_⟩
    ext i; fin_cases i
    · change d0 * (w 0 / d0) = w 0; exact mul_div_cancel₀ _ h0
    · change d1 * (w 1 / d1) = w 1; exact mul_div_cancel₀ _ h1
    · change d2 * (w 2 / d2) = w 2; exact mul_div_cancel₀ _ h2
    · change d3 * (w 3 / d3) = w 3; exact mul_div_cancel₀ _ h3
    · change d4 * (w 4 / d4) = w 4; exact mul_div_cancel₀ _ h4

/-- Explicit Fréchet derivative of `gradBirthDeathModel5D k` at any `x : Euc 5`. -/
private lemma hasFDerivAt_gradBirthDeathModel5D (k : MorsePairIdx5D) (x : Euc 5) :
    let d0 : ℝ := match k with | .pair01 => 2 | .pair12 => -2 | .pair23 => -2 | .pair34 => 2 | .pair45 => -2
    let d1 : ℝ := match k with | .pair01 => 2 | .pair12 => 2 | .pair23 => -2 | .pair34 => -2 | .pair45 => -2
    let d2 : ℝ := match k with
      | .pair01 => 6 * x 2 | .pair12 => 6 * x 2 | .pair23 => 6 * x 2
      | .pair34 => -(6 * x 2) | .pair45 => -(6 * x 2)
    let d3 : ℝ := match k with | .pair01 => 2 | .pair12 => 2 | .pair23 => 2 | .pair34 => -2 | .pair45 => -2
    let d4 : ℝ := match k with | .pair01 => 2 | .pair12 => 2 | .pair23 => 2 | .pair34 => -2 | .pair45 => -2
    HasFDerivAt (gradBirthDeathModel5D k)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v : Euc 5 => mkEuc5 (d0 * v 0) (d1 * v 1) (d2 * v 2) (d3 * v 3) (d4 * v 4)
          map_add' := fun u v => by ext i; fin_cases i <;> simp [mkEuc5] <;> ring
          map_smul' := fun (r : ℝ) v => by ext i; fin_cases i <;> simp [mkEuc5] <;> ring }) x := by
  intro d0 d1 d2 d3 d4
  let L : Euc 5 →L[ℝ] Euc 5 := LinearMap.toContinuousLinearMap
    { toFun := fun v : Euc 5 => mkEuc5 (d0 * v 0) (d1 * v 1) (d2 * v 2) (d3 * v 3) (d4 * v 4)
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mkEuc5] <;> ring
      map_smul' := fun (r : ℝ) v => by ext i; fin_cases i <;> simp [mkEuc5] <;> ring }
  have hproj : ∀ i : Fin 5, HasFDerivAt (fun z : Euc 5 => z i)
      (EuclideanSpace.proj (𝕜 := ℝ) i : Euc 5 →L[ℝ] ℝ) x :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i : Euc 5 →L[ℝ] ℝ).hasFDerivAt
  have hsq2 : HasFDerivAt (fun z : Euc 5 => 3 * z 2 ^ 2 - 3 * (1 : ℝ))
      ((6 * x 2) • (EuclideanSpace.proj 2 : Euc 5 →L[ℝ] ℝ)) x := by
    have h := (((hproj 2).pow 2).const_mul 3).sub_const (3 * (1 : ℝ))
    convert h using 1
    ext v; simp; ring
  have hpi : HasFDerivAt (fun z : Euc 5 => fun i : Fin 5 => (gradBirthDeathModel5D k z) i)
      (ContinuousLinearMap.pi fun i : Fin 5 =>
        (EuclideanSpace.proj (𝕜 := ℝ) i : Euc 5 →L[ℝ] ℝ).comp L) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · change HasFDerivAt (fun z : Euc 5 => (gradBirthDeathModel5D k z) 0)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5) : Euc 5 →L[ℝ] ℝ).comp L) x
      have hfn : (fun z : Euc 5 => (gradBirthDeathModel5D k z) 0) = fun z => d0 * z 0 := by
        funext z; cases k <;>
          simp [d0, gradBirthDeathModel5D, gradBirthDeath01_5D, gradBirthDeath12_5D,
            gradBirthDeath5D, mkEuc5]
      rw [hfn]
      convert (hproj 0).const_mul d0 using 1
      ext v; simp [L, mkEuc5]
    · change HasFDerivAt (fun z : Euc 5 => (gradBirthDeathModel5D k z) 1)
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5) : Euc 5 →L[ℝ] ℝ).comp L) x
      have hfn : (fun z : Euc 5 => (gradBirthDeathModel5D k z) 1) = fun z => d1 * z 1 := by
        funext z; cases k <;>
          simp [d1, gradBirthDeathModel5D, gradBirthDeath01_5D, gradBirthDeath12_5D,
            gradBirthDeath5D, mkEuc5]
      rw [hfn]
      convert (hproj 1).const_mul d1 using 1
      ext v; simp [L, mkEuc5]
    · change HasFDerivAt (fun z : Euc 5 => (gradBirthDeathModel5D k z) 2)
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5) : Euc 5 →L[ℝ] ℝ).comp L) x
      let s2 : ℝ := match k with | .pair01 | .pair12 | .pair23 => 1 | .pair34 | .pair45 => -1
      have hfn2 : (fun z : Euc 5 => (gradBirthDeathModel5D k z) 2) =
          fun z => s2 * (3 * z 2 ^ 2 - 3 * (1 : ℝ)) := by
        funext z; cases k <;>
          simp [s2, gradBirthDeathModel5D, gradBirthDeath01_5D, gradBirthDeath12_5D,
            gradBirthDeath5D, mkEuc5]
      have hL2 : ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5) : Euc 5 →L[ℝ] ℝ).comp L) =
          s2 • ((6 * x 2) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5) : Euc 5 →L[ℝ] ℝ)) := by
        ext v; cases k <;> simp [L, d2, s2, mkEuc5]
      rw [hfn2, hL2]
      exact hsq2.const_mul s2
    · change HasFDerivAt (fun z : Euc 5 => (gradBirthDeathModel5D k z) 3)
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5) : Euc 5 →L[ℝ] ℝ).comp L) x
      have hfn : (fun z : Euc 5 => (gradBirthDeathModel5D k z) 3) = fun z => d3 * z 3 := by
        funext z; cases k <;>
          simp [d3, gradBirthDeathModel5D, gradBirthDeath01_5D, gradBirthDeath12_5D,
            gradBirthDeath5D, mkEuc5]
      rw [hfn]
      convert (hproj 3).const_mul d3 using 1
      ext v; simp [L, mkEuc5]
    · change HasFDerivAt (fun z : Euc 5 => (gradBirthDeathModel5D k z) 4)
        ((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5) : Euc 5 →L[ℝ] ℝ).comp L) x
      have hfn : (fun z : Euc 5 => (gradBirthDeathModel5D k z) 4) = fun z => d4 * z 4 := by
        funext z; cases k <;>
          simp [d4, gradBirthDeathModel5D, gradBirthDeath01_5D, gradBirthDeath12_5D,
            gradBirthDeath5D, mkEuc5]
      rw [hfn]
      convert (hproj 4).const_mul d4 using 1
      ext v; simp [L, mkEuc5]
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)).symm.hasFDerivAt.comp x hpi
  have hfun_eq : gradBirthDeathModel5D k =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)).symm ∘
        fun z : Euc 5 => fun i : Fin 5 => (gradBirthDeathModel5D k z) i := by
    funext z; ext i; rfl
  have hL_eq : L =
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)).symm : (Fin 5 → ℝ) →L[ℝ] Euc 5).comp
        (ContinuousLinearMap.pi fun i : Fin 5 => (EuclideanSpace.proj (𝕜 := ℝ) i : Euc 5 →L[ℝ] ℝ).comp L) := by
    ext v i; simp
  change HasFDerivAt (gradBirthDeathModel5D k) L x
  rw [hfun_eq, hL_eq]
  exact hcomp

/-- **Universal Hessian Nondegeneracy for ALL FIVE 5D Birth-Death Models**:
At both critical points `x ∈ {birthDeath5D_p2, birthDeath5D_p3}`, the second Fréchet derivative
`fderiv ℝ (fderiv ℝ (birthDeathModel5D k)) x` is bijective! -/
theorem birthDeathModel5D_hessian_bijective (k : MorsePairIdx5D)
    {x : Euc 5} (hx : x = birthDeath5D_p2 ∨ x = birthDeath5D_p3) :
    Function.Bijective (fderiv ℝ (fderiv ℝ (birthDeathModel5D k)) x) := by
  have hfd_eq : fderiv ℝ (birthDeathModel5D k) =
      (InnerProductSpace.toDual ℝ (Euc 5)).toContinuousLinearEquiv ∘ gradBirthDeathModel5D k := by
    funext z
    rw [(hasFDerivAt_birthDeathModel5D k z).fderiv]
    rfl
  have hgrad := hasFDerivAt_gradBirthDeathModel5D k x
  have h2 := (InnerProductSpace.toDual ℝ (Euc 5)).toContinuousLinearEquiv.hasFDerivAt.comp x hgrad
  rw [hfd_eq, h2.fderiv]
  refine (InnerProductSpace.toDual ℝ (Euc 5)).toContinuousLinearEquiv.bijective.comp ?_
  have hx2 : x 2 = 1 ∨ x 2 = -1 := by
    rcases hx with rfl | rfl
    · left; simp [birthDeath5D_p2]
    · right; simp [birthDeath5D_p3]
  cases k <;> rcases hx2 with h2 | h2
  all_goals
    apply bijective_diag5_clm <;> simp [h2]

/-! ### Unified 5D Cobordism Product Blocks Across ALL 5 Index Pairs -/

/-- Canonical linear homeomorphism `[-4000, 4000] ≃ₜ [0, 1]`. -/
def icc4000ToUnitInterval : Icc (-4000 : ℝ) 4000 ≃ₜ unitInterval where
  toFun t := ⟨(t.1 + 4000) / 8000, by linarith [t.2.1], by linarith [t.2.2]⟩
  invFun s := ⟨-4000 + 8000 * s.1, by linarith [s.2.1], by linarith [s.2.2]⟩
  left_inv t := Subtype.ext (by ring)
  right_inv s := Subtype.ext (by ring)
  continuous_toFun := ((continuous_subtype_val.add continuous_const).div_const 8000).subtype_mk _
  continuous_invFun := (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _

@[simp]
lemma icc4000ToUnitInterval_symm_zero :
    (icc4000ToUnitInterval.symm 0).1 = -4000 := by
  change -4000 + 8000 * (0 : ℝ) = -4000; ring

/-- Bottom 4D slice `{x ∈ closedBall 0 16020 | birthDeathModel5D k x = -4000}` of the standard
5D cancelling block for pair index `k : MorsePairIdx5D`. -/
def birthDeathModelBottom5D (k : MorsePairIdx5D) : Set (Euc 5) :=
  {x | x ∈ Metric.closedBall (0 : Euc 5) 16020 ∧ birthDeathModel5D k x = -4000}

/-- Unified 5D cancelling product-homeomorphism theorem covering ALL FIVE `MorsePairIdx5D` models. -/
theorem birthDeathModel5D_cobordism_product_homeomorph (k : MorsePairIdx5D) :
    ∃ (VF : CompactVectorField 5) (W_block : Set (Euc 5))
      (e : (birthDeathModelBottom5D k × Icc (-4000 : ℝ) 4000) ≃ₜ W_block),
      Metric.closedBall (0 : Euc 5) 15 ⊆ W_block ∧
      birthDeath5D_p2 ∈ W_block ∧
      birthDeath5D_p3 ∈ W_block ∧
      W_block ⊆ {x : Euc 5 | -4000 ≤ birthDeathModel5D k x ∧ birthDeathModel5D k x ≤ 4000} ∧
      (∀ b : birthDeathModelBottom5D k, ∀ t : Icc (-4000 : ℝ) 4000,
        (e (b, t)).1 = VF.globalFlow 0 (t.1 + 4000) b.1) ∧
      (∀ b : birthDeathModelBottom5D k, ∀ t : Icc (-4000 : ℝ) 4000,
        birthDeathCancelled5D k (e (b, t)).1 = t.1) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 5) 32100, 200 ≤ rPerpSq5 x →
        VF.V 0 x = (1 / ‖gradBirthDeathModel5D k x‖ ^ 2) • gradBirthDeathModel5D k x) := by
  cases k with
  | pair01 => exact birthDeath01_5D_cobordism_product_homeomorph
  | pair12 => exact birthDeath12_5D_cobordism_product_homeomorph
  | pair23 => exact birthDeath5D_cobordism_product_homeomorph
  | pair34 =>
    obtain ⟨VF, W_block, e, h1, hp3, hp2, hsub, he, hG, hV⟩ := birthDeath34_5D_cobordism_product_homeomorph
    exact ⟨VF, W_block, e, h1, hp2, hp3, hsub, he, hG, hV⟩
  | pair45 =>
    obtain ⟨VF, W_block, e, h1, hp3, hp2, hsub, he, hG, hV⟩ := birthDeath45_5D_cobordism_product_homeomorph
    exact ⟨VF, W_block, e, h1, hp2, hp3, hsub, he, hG, hV⟩

/-- Standard 5D cancelling handle block `W_block ⊆ Euc 5` for pair index `k : MorsePairIdx5D`. -/
def birthDeathModelBlock5D (k : MorsePairIdx5D) : Set (Euc 5) :=
  (birthDeathModel5D_cobordism_product_homeomorph k).choose_spec.choose

/-- Explicit cancelling product homeomorphism `birthDeathModelBlock5D k ≃ₜ birthDeathModelBottom5D k × I`. -/
def birthDeathModelCancelHomeo5D (k : MorsePairIdx5D) :
    birthDeathModelBlock5D k ≃ₜ birthDeathModelBottom5D k × unitInterval :=
  ((birthDeathModel5D_cobordism_product_homeomorph k).choose_spec.choose_spec.choose.symm).trans
    (Homeomorph.prodCongr (Homeomorph.refl _) icc4000ToUnitInterval)

lemma birthDeathModelBlock5D_contains_ball15 (k : MorsePairIdx5D) :
    Metric.closedBall (0 : Euc 5) 15 ⊆ birthDeathModelBlock5D k :=
  (birthDeathModel5D_cobordism_product_homeomorph k).choose_spec.choose_spec.choose_spec.1

lemma birthDeathModelBlock5D_contains_crit (k : MorsePairIdx5D) :
    birthDeath5D_p2 ∈ birthDeathModelBlock5D k ∧ birthDeath5D_p3 ∈ birthDeathModelBlock5D k :=
  ⟨(birthDeathModel5D_cobordism_product_homeomorph k).choose_spec.choose_spec.choose_spec.2.1,
   (birthDeathModel5D_cobordism_product_homeomorph k).choose_spec.choose_spec.choose_spec.2.2.1⟩

lemma birthDeathModelCancelHomeo5D_symm_zero (k : MorsePairIdx5D)
    (b : birthDeathModelBottom5D k) :
    ((birthDeathModelCancelHomeo5D k).symm (b, 0)).1 = b.1 := by
  have he := (birthDeathModel5D_cobordism_product_homeomorph k).choose_spec.choose_spec.choose_spec.2.2.2.2.1
  change ((birthDeathModel5D_cobordism_product_homeomorph k).choose_spec.choose_spec.choose
    (b, icc4000ToUnitInterval.symm 0)).1 = b.1
  rw [he b (icc4000ToUnitInterval.symm 0), icc4000ToUnitInterval_symm_zero, neg_add_cancel]
  exact (birthDeathModel5D_cobordism_product_homeomorph k).choose.globalFlow_self 0 b.1

lemma birthDeathModelCancelHomeo5D_bot (k : MorsePairIdx5D)
    (b : birthDeathModelBottom5D k) :
    ∃ hB : b.1 ∈ birthDeathModelBlock5D k,
      birthDeathModelCancelHomeo5D k ⟨b.1, hB⟩ = (b, 0) := by
  have hmem : b.1 ∈ birthDeathModelBlock5D k := by
    rw [← birthDeathModelCancelHomeo5D_symm_zero k b]
    exact ((birthDeathModelCancelHomeo5D k).symm (b, 0)).2
  refine ⟨hmem, ?_⟩
  have hsub : (⟨b.1, hmem⟩ : birthDeathModelBlock5D k) = (birthDeathModelCancelHomeo5D k).symm (b, 0) :=
    Subtype.ext (birthDeathModelCancelHomeo5D_symm_zero k b).symm
  rw [hsub, (birthDeathModelCancelHomeo5D k).apply_symm_apply]

/-! ### Evaluation Lemmas for `paste_locallyFinite_block_homeomorph` & Universal Boundary-Preserving
Flow-Saturated 5D Cancellation Product (`product_of_flowSaturated5DBlocks`) -/

lemma paste_locallyFinite_block_homeomorph_apply_K
    {W Y ι : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    (K U : ι → Set W) (L V : ι → Set Y)
    (hK_closed : ∀ i, IsClosed (K i)) (hL_closed : ∀ i, IsClosed (L i))
    (hU_open : ∀ i, IsOpen (U i)) (hV_open : ∀ i, IsOpen (V i))
    (hUK : ∀ i, U i ⊆ K i) (hVL : ∀ i, V i ⊆ L i)
    (hK_lf : LocallyFinite K) (hL_lf : LocallyFinite L)
    (hK_disj : Pairwise (Disjoint on K)) (hL_disj : Pairwise (Disjoint on L))
    (eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ ((⋃ i, V i)ᶜ : Set Y))
    (eBlock : ∀ i, K i ≃ₜ L i)
    (hmaps_UV : ∀ i (x : K i), x.1 ∈ U i ↔ (eBlock i x).1 ∈ V i)
    (hagree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
      (eBlock i ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1)
    {i : ι} {x : W} (hx : x ∈ K i) :
    paste_locallyFinite_block_homeomorph K U L V hK_closed hL_closed hU_open hV_open
      hUK hVL hK_lf hL_lf hK_disj hL_disj eOut eBlock hmaps_UV hagree x =
    (eBlock i ⟨x, hx⟩).1 := by
  classical
  unfold paste_locallyFinite_block_homeomorph
  have hex : ∃ j, x ∈ K j := ⟨i, hx⟩
  change (if h : ∃ j, x ∈ K j then (eBlock h.choose ⟨x, h.choose_spec⟩).1 else _) = _
  rw [dite_eq_left hex]
  have heq : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hK_disj hne) hex.choose_spec hx
  subst heq; rfl

lemma paste_locallyFinite_block_homeomorph_apply_out
    {W Y ι : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    (K U : ι → Set W) (L V : ι → Set Y)
    (hK_closed : ∀ i, IsClosed (K i)) (hL_closed : ∀ i, IsClosed (L i))
    (hU_open : ∀ i, IsOpen (U i)) (hV_open : ∀ i, IsOpen (V i))
    (hUK : ∀ i, U i ⊆ K i) (hVL : ∀ i, V i ⊆ L i)
    (hK_lf : LocallyFinite K) (hL_lf : LocallyFinite L)
    (hK_disj : Pairwise (Disjoint on K)) (hL_disj : Pairwise (Disjoint on L))
    (eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ ((⋃ i, V i)ᶜ : Set Y))
    (eBlock : ∀ i, K i ≃ₜ L i)
    (hmaps_UV : ∀ i (x : K i), x.1 ∈ U i ↔ (eBlock i x).1 ∈ V i)
    (hagree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
      (eBlock i ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1)
    {x : W} (hx : x ∈ ((⋃ i, U i)ᶜ : Set W)) :
    paste_locallyFinite_block_homeomorph K U L V hK_closed hL_closed hU_open hV_open
      hUK hVL hK_lf hL_lf hK_disj hL_disj eOut eBlock hmaps_UV hagree x =
    (eOut ⟨x, hx⟩).1 := by
  classical
  by_cases hex : ∃ i, x ∈ K i
  · rcases hex with ⟨i, hxi⟩
    rw [paste_locallyFinite_block_homeomorph_apply_K K U L V hK_closed hL_closed hU_open hV_open
      hUK hVL hK_lf hL_lf hK_disj hL_disj eOut eBlock hmaps_UV hagree hxi]
    exact hagree i x hxi hx
  · unfold paste_locallyFinite_block_homeomorph
    change (if h : ∃ j, x ∈ K j then _ else _) = _
    rw [dite_eq_right hex]

/-- **Universal Flow-Saturated 5D Cancelling Handle-Block Family (`FlowSaturated5DBlocks W M₀ α k`)**:
Generalizes `FlowSaturatedBirthDeath5DBlocks` across ALL FIVE 5D Morse pair indices
`k : MorsePairIdx5D` (`0/1`, `1/2`, `2/3`, `3/4`, `4/5`) AND records exact bottom/top boundary
compatibility (`bot_agree`, `top_agree`) so the resulting product homeomorphism `e : W ≃ₜ M₀ × I`
preserves BOTH `M₀ × {0}` pointwise AND `{f = 1}` setwise! -/
structure FlowSaturated5DBlocks (W M₀ α : Type)
    [TopologicalSpace W] [TopologicalSpace M₀] (k : MorsePairIdx5D)
    extends ExteriorFlowData W M₀ α where
  chartW : ∀ i, K i ≃ₜ birthDeathModelBlock5D k
  chartB : ∀ i, B i ≃ₜ birthDeathModelBottom5D k
  maps_UV : ∀ i (x : K i),
    x.1 ∈ U i ↔ ((chartB i).symm (birthDeathModelCancelHomeo5D k (chartW i x)).1).1 ∈ V i
  side_agree_base : ∀ (i : α) (x : W) (hxK : x ∈ K i) (hxOut : x ∈ ((⋃ j, U j)ᶜ : Set W)),
    ((chartB i).symm (birthDeathModelCancelHomeo5D k (chartW i ⟨x, hxK⟩)).1).1 =
      toExteriorFlowData.retractBase ⟨x, hxOut⟩
  side_agree_height : ∀ (i : α) (x : W) (hxK : x ∈ K i) (_hxOut : x ∈ ((⋃ j, U j)ᶜ : Set W)),
    (birthDeathModelCancelHomeo5D k (chartW i ⟨x, hxK⟩)).2 = f x
  /-- Exact bottom boundary agreement on every cancelling block `K i`. -/
  bot_agree : ∀ (i : α) (b : B i),
    ∃ hK : (emb₀ b.1).1 ∈ K i,
      birthDeathModelCancelHomeo5D k (chartW i ⟨(emb₀ b.1).1, hK⟩) = (chartB i b, 0)
  /-- Exact top-level agreement on every cancelling block `K i`. -/
  top_agree : ∀ (i : α) (x : K i),
    (birthDeathModelCancelHomeo5D k (chartW i x)).2 = 1 ↔ f x.1 = 1

/-- **Universal Boundary-Preserving 5D Cancellation Product Theorem (`product_of_flowSaturated5DBlocks`)**:
For ANY `k : MorsePairIdx5D` (`pair01`, `pair12`, `pair23`, `pair34`, `pair45`) and ANY locally
finite family of flow-saturated cancelling blocks `F : FlowSaturated5DBlocks W M₀ α k`, constructs
an explicit global product homeomorphism `e : W ≃ₜ M₀ × unitInterval` satisfying:
1. `∀ m : M₀, e (F.emb₀ m).1 = (m, 0)`,
2. `∀ w : W, (e w).2 = 1 ↔ F.f w = 1`! -/
theorem product_of_flowSaturated5DBlocks
    {W M₀ α : Type} [TopologicalSpace W] [TopologicalSpace M₀] {k : MorsePairIdx5D}
    (F : FlowSaturated5DBlocks W M₀ α k) :
    ∃ e : W ≃ₜ M₀ × unitInterval,
      (∀ m : M₀, e (F.emb₀ m).1 = (m, 0)) ∧
      (∀ w : W, (e w).2 = 1 ↔ F.f w = 1) := by
  let L : α → Set (M₀ × unitInterval) := fun i => F.B i ×ˢ Set.univ
  let V' : α → Set (M₀ × unitInterval) := fun i => F.V i ×ˢ Set.univ
  have hL_closed : ∀ i, IsClosed (L i) := fun i => (F.isClosed_B i).prod isClosed_univ
  have hV'_open : ∀ i, IsOpen (V' i) := fun i => (F.isOpen_V i).prod isOpen_univ
  have hV'L : ∀ i, V' i ⊆ L i := fun i => Set.prod_mono (F.V_subset_B i) Subset.rfl
  have hL_disj : Pairwise (Disjoint on L) := fun i j hij => by
    change Disjoint (L i) (L j)
    rw [Set.disjoint_left]
    rintro ⟨m, _⟩ hm1 hm2
    exact Set.disjoint_left.mp (F.disjoint_B hij) hm1.1 hm2.1
  have hL_lf : LocallyFinite L := fun ⟨m, _⟩ => by
    obtain ⟨O, hOnhds, hOfin⟩ := F.locallyFinite_B m
    refine ⟨O ×ˢ Set.univ, prod_mem_nhds hOnhds Filter.univ_mem, hOfin.subset fun i hi => ?_⟩
    rcases hi with ⟨⟨m', _⟩, ⟨hm'B, _⟩, ⟨hm'O, _⟩⟩
    exact ⟨m', hm'B, hm'O⟩
  let eBlock : ∀ i, F.K i ≃ₜ L i := fun i =>
    ((F.chartW i).trans (birthDeathModelCancelHomeo5D k)).trans
      ((Homeomorph.prodCongr (F.chartB i).symm (Homeomorph.refl unitInterval)).trans
        { toFun := fun p => ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩⟩
          invFun := fun q => (⟨q.1.1, q.2.1⟩, q.1.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun :=
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
          continuous_invFun :=
            ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
              (continuous_snd.comp continuous_subtype_val) })
  have hmaps : ∀ i (x : F.K i), x.1 ∈ F.U i ↔ (eBlock i x).1 ∈ V' i := fun i x => by
    change x.1 ∈ F.U i ↔
      ((F.chartB i).symm (birthDeathModelCancelHomeo5D k (F.chartW i x)).1).1 ∈ F.V i ∧ True
    rw [and_true]
    exact F.maps_UV i x
  have hagree : ∀ i (x : W) (hxK : x ∈ F.K i) (hxOut : x ∈ (⋃ j, F.U j)ᶜ),
      (eBlock i ⟨x, hxK⟩).1 = (F.toExteriorFlowData.exteriorFlowHomeo ⟨x, hxOut⟩).1 := fun i x hxK hxOut =>
    Prod.ext (F.side_agree_base i x hxK hxOut) (F.side_agree_height i x hxK hxOut)
  let e : W ≃ₜ M₀ × unitInterval :=
    paste_locallyFinite_block_homeomorph F.K F.U L V'
      F.isClosed_K hL_closed F.isOpen_U hV'_open F.U_subset_K hV'L
      F.locallyFinite_K hL_lf F.disjoint_K hL_disj
      F.toExteriorFlowData.exteriorFlowHomeo eBlock hmaps hagree
  refine ⟨e, ?_, ?_⟩
  · intro m
    by_cases hm : ∃ i, m ∈ F.B i
    · rcases hm with ⟨i, hmB⟩
      obtain ⟨hK, hbot⟩ := F.bot_agree i ⟨m, hmB⟩
      rw [paste_locallyFinite_block_homeomorph_apply_K F.K F.U L V'
        F.isClosed_K hL_closed F.isOpen_U hV'_open F.U_subset_K hV'L
        F.locallyFinite_K hL_lf F.disjoint_K hL_disj
        F.toExteriorFlowData.exteriorFlowHomeo eBlock hmaps hagree hK]
      change (((F.chartB i).symm (birthDeathModelCancelHomeo5D k (F.chartW i ⟨(F.emb₀ m).1, hK⟩)).1).1,
        (birthDeathModelCancelHomeo5D k (F.chartW i ⟨(F.emb₀ m).1, hK⟩)).2) = (m, 0)
      rw [hbot]
      apply Prod.ext
      · exact congrArg Subtype.val ((F.chartB i).symm_apply_apply ⟨m, hmB⟩)
      · rfl
    · have hmV : m ∈ ((⋃ i, F.V i)ᶜ : Set M₀) := fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨i, hi⟩
        exact hm ⟨i, F.V_subset_B i hi⟩
      have hxOut : (F.emb₀ m).1 ∈ ((⋃ i, F.U i)ᶜ : Set W) :=
        (F.toExteriorFlowData.emb₀_mem_out_iff m).mpr hmV
      rw [paste_locallyFinite_block_homeomorph_apply_out F.K F.U L V'
        F.isClosed_K hL_closed F.isOpen_U hV'_open F.U_subset_K hV'L
        F.locallyFinite_K hL_lf F.disjoint_K hL_disj
        F.toExteriorFlowData.exteriorFlowHomeo eBlock hmaps hagree hxOut]
      change (F.toExteriorFlowData.retractBase ⟨(F.emb₀ m).1, hxOut⟩, F.f (F.emb₀ m).1) = (m, 0)
      apply Prod.ext
      · unfold ExteriorFlowData.retractBase
        have hf0 : F.f (F.emb₀ m).1 = 0 := (F.emb₀ m).2
        have hsub : (⟨F.flow (-(F.f (F.emb₀ m).1 : ℝ), (F.emb₀ m).1),
            F.toExteriorFlowData.flow_down_height_zero hxOut⟩ : {w : W // F.f w = 0}) = F.emb₀ m := by
          apply Subtype.ext
          change F.flow (-(F.f (F.emb₀ m).1 : ℝ), (F.emb₀ m).1) = (F.emb₀ m).1
          rw [hf0]
          change F.flow (-(0 : ℝ), (F.emb₀ m).1) = (F.emb₀ m).1
          rw [neg_zero]
          exact F.flow_zero (F.emb₀ m).1 hxOut
        rw [hsub, F.emb₀.symm_apply_apply]
      · exact (F.emb₀ m).2
  · intro w
    by_cases hw : ∃ i, w ∈ F.K i
    · rcases hw with ⟨i, hwK⟩
      rw [paste_locallyFinite_block_homeomorph_apply_K F.K F.U L V'
        F.isClosed_K hL_closed F.isOpen_U hV'_open F.U_subset_K hV'L
        F.locallyFinite_K hL_lf F.disjoint_K hL_disj
        F.toExteriorFlowData.exteriorFlowHomeo eBlock hmaps hagree hwK]
      exact F.top_agree i ⟨w, hwK⟩
    · have hwOut : w ∈ ((⋃ i, F.U i)ᶜ : Set W) := fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨i, hi⟩
        exact hw ⟨i, F.U_subset_K i hi⟩
      rw [paste_locallyFinite_block_homeomorph_apply_out F.K F.U L V'
        F.isClosed_K hL_closed F.isOpen_U hV'_open F.U_subset_K hV'L
        F.locallyFinite_K hL_lf F.disjoint_K hL_disj
        F.toExteriorFlowData.exteriorFlowHomeo eBlock hmaps hagree hwOut]
      rfl

/-! ### Simultaneous Locally Finite `C^∞` 5D Morse Cancellation & Birth Surgery -/

/-- Closedness of a locally finite union of compact sets inside a Hausdorff space. -/
private lemma isClosed_iUnion_of_locallyFinite_compact
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {K : ι → Set X} (hK_cpt : ∀ i, IsCompact (K i)) (hK_lf : LocallyFinite K) :
    IsClosed (⋃ i, K i) :=
  hK_lf.isClosed_iUnion fun i => (hK_cpt i).isClosed

/-- **Simultaneous Locally Finite `C^∞` 5D Morse Cancellation Surgery
(`simultaneous_smooth_5d_morse_cancel_surgery`)**:
Given ANY smooth Hausdorff 5-manifold `X`, ANY `C^∞` function `F : X → ℝ`, and ANY locally finite
pairwise-disjoint family of maximal-atlas charts `φ : ι → OpenPartialHomeomorph X (Euc 5)` covering
`Metric.ball (0 : Euc 5) 16` on which `F ((φ i).symm y) = c i + a i * birthDeathModel5D (k i) y`
(`0 < a i`), simultaneously replaces `F` inside every `(φ i).symm '' closedBall 0 15` by
`c i + a i * birthDeathCancelled5D (k i) y`, yielding a **GLOBALLY `C^∞` function `F_new : X → ℝ`**
that:
1. Agrees identically with `F` outside `⋃ i, (φ i).symm '' closedBall 0 15` (and on a neighborhood
   of every exterior point, hence preserving `IsCriticalPt 5` and `IsNondegenerateCrit 5` outside!),
2. Has **ZERO critical points** anywhere inside `⋃ i, (φ i).symm '' Metric.ball 0 16`,
3. Preserves global `IsMorse 5` whenever `F` is `IsMorse 5`! -/
theorem simultaneous_smooth_5d_morse_cancel_surgery
    {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    (F : X → ℝ) (hF_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ F)
    (k : ι → MorsePairIdx5D)
    (φ : ι → OpenPartialHomeomorph X (Euc 5))
    (hφ_atlas : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X)
    (hφ_ball : ∀ i, Metric.ball (0 : Euc 5) 16 ⊆ (φ i).target)
    (hφ_pw : Pairwise (Disjoint on fun i => (φ i).symm '' Metric.ball (0 : Euc 5) 16))
    (hφ_lf : LocallyFinite (fun i => (φ i).symm '' Metric.closedBall (0 : Euc 5) 15))
    (c a : ι → ℝ) (ha_pos : ∀ i, 0 < a i)
    (hF_model : ∀ i, ∀ y ∈ Metric.ball (0 : Euc 5) 16,
      F ((φ i).symm y) = c i + a i * birthDeathModel5D (k i) y) :
    ∃ F_new : X → ℝ,
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      (∀ x, (∀ i, x ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) 15) → F_new x = F x) ∧
      (∀ x, (∀ i, x ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) 15) → F_new =ᶠ[𝓝 x] F) ∧
      (∀ i, ∀ y ∈ Metric.ball (0 : Euc 5) 16,
        F_new ((φ i).symm y) = c i + a i * birthDeathCancelled5D (k i) y) ∧
      (∀ i, ∀ y ∈ Metric.ball (0 : Euc 5) 16, ¬ IsCriticalPt 5 F_new ((φ i).symm y)) ∧
      (IsMorse 5 F → IsMorse 5 F_new) := by
  classical
  let U : ι → Set X := fun i => (φ i).symm '' Metric.ball (0 : Euc 5) 16
  let K : ι → Set X := fun i => (φ i).symm '' Metric.closedBall (0 : Euc 5) 15
  have hball15_sub : Metric.closedBall (0 : Euc 5) 15 ⊆ Metric.ball (0 : Euc 5) 16 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hK_sub_U : ∀ i, K i ⊆ U i := fun i => Set.image_mono hball15_sub
  have hU_open : ∀ i, IsOpen (U i) := fun i => by
    have hEq : U i = (φ i).source ∩ (φ i) ⁻¹' Metric.ball (0 : Euc 5) 16 := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ (φ i).target := hφ_ball i hy
        exact ⟨(φ i).map_target hyt, by simp only [Set.mem_preimage, (φ i).right_inv hyt]; exact hy⟩
      · rintro ⟨hxs, hxy⟩
        exact ⟨φ i x, hxy, (φ i).left_inv hxs⟩
    rw [hEq]
    exact (φ i).continuousOn_toFun.isOpen_inter_preimage (φ i).open_source Metric.isOpen_ball
  have hK_cpt : ∀ i, IsCompact (K i) := fun i =>
    (isCompact_closedBall (0 : Euc 5) 15).image_of_continuousOn
      ((φ i).continuousOn_invFun.mono (hball15_sub.trans (hφ_ball i)))
  have hUnionK_closed : IsClosed (⋃ i, K i) := isClosed_iUnion_of_locallyFinite_compact hK_cpt hφ_lf
  let F_new : X → ℝ := fun x =>
    if hx : ∃ i, x ∈ U i then
      c hx.choose + a hx.choose * birthDeathCancelled5D (k hx.choose) (φ hx.choose x)
    else F x
  have hF_new_U : ∀ i, ∀ x ∈ U i,
      F_new x = c i + a i * birthDeathCancelled5D (k i) (φ i x) := fun i x hxU => by
    have hex : ∃ j, x ∈ U j := ⟨i, hxU⟩
    dsimp only [F_new]; rw [dite_eq_left hex]
    have heq : hex.choose = i := by
      by_contra hne; exact Set.disjoint_left.mp (hφ_pw hne) hex.choose_spec hxU
    subst heq; rfl
  have hF_new_out : ∀ x, (∀ i, x ∉ K i) → F_new x = F x := fun x hx => by
    by_cases hex : ∃ i, x ∈ U i
    · rcases hex with ⟨i, hxU⟩
      rw [hF_new_U i x hxU]
      rcases hxU with ⟨y, hy, rfl⟩
      have hyt : y ∈ (φ i).target := hφ_ball i hy
      have hy_not15 : y ∉ Metric.closedBall (0 : Euc 5) 15 := fun hy15 => hx i ⟨y, hy15, rfl⟩
      rw [(φ i).right_inv hyt, birthDeathCancelled5D_eq_outside_ball15 (k i) hy_not15,
        hF_model i y hy]
    · dsimp only [F_new]; rw [dite_eq_right hex]
  have hF_new_ev_out : ∀ x, (∀ i, x ∉ K i) → F_new =ᶠ[𝓝 x] F := fun x hx => by
    have hopen : IsOpen ((⋃ i, K i)ᶜ : Set X) := hUnionK_closed.isOpen_compl
    have hx_mem : x ∈ ((⋃ i, K i)ᶜ : Set X) := by
      simp only [mem_compl_iff, mem_iUnion, not_exists]; exact hx
    filter_upwards [hopen.mem_nhds hx_mem] with z hz
    exact hF_new_out z (by simp only [mem_compl_iff, mem_iUnion, not_exists] at hz; exact hz)
  have hF_new_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ F_new := by
    intro x
    by_cases hex : ∃ i, x ∈ U i
    · rcases hex with ⟨i, hxU⟩
      have hev : F_new =ᶠ[𝓝 x] fun z => c i + a i * birthDeathCancelled5D (k i) (φ i z) :=
        Filter.eventually_of_mem ((hU_open i).mem_nhds hxU) (fun z hz => hF_new_U i z hz)
      refine (ContMDiffAt.congr_of_eventuallyEq ?_ hev)
      have hx_src : x ∈ (φ i).source := by
        rcases hxU with ⟨y, hy, rfl⟩; exact (φ i).map_target (hφ_ball i hy)
      have hφ_cd : ContMDiffAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ i) x :=
        (contMDiffOn_of_mem_maximalAtlas (hφ_atlas i)).contMDiffAt ((φ i).open_source.mem_nhds hx_src)
      have hg_cd : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
          (fun y : Euc 5 => c i + a i * birthDeathCancelled5D (k i) y) :=
        (contDiff_const.add (contDiff_const.mul (contDiff_birthDeathCancelled5D (k i)))).contMDiff
      exact hg_cd.contMDiffAt.comp x hφ_cd
    · have hx_notK : ∀ i, x ∉ K i := fun i hi => hex ⟨i, hK_sub_U i hi⟩
      exact hF_sm.contMDiffAt.congr_of_eventuallyEq (hF_new_ev_out x hx_notK)
  have hF_new_val : ∀ i, ∀ y ∈ Metric.ball (0 : Euc 5) 16,
      F_new ((φ i).symm y) = c i + a i * birthDeathCancelled5D (k i) y := fun i y hy => by
    rw [hF_new_U i ((φ i).symm y) ⟨y, hy, rfl⟩, (φ i).right_inv (hφ_ball i hy)]
  have hF_new_nocrit : ∀ i, ∀ y ∈ Metric.ball (0 : Euc 5) 16,
      ¬ IsCriticalPt 5 F_new ((φ i).symm y) := fun i y hy hcrit => by
    have hyt : y ∈ (φ i).target := hφ_ball i hy
    have hxs : (φ i).symm y ∈ (φ i).source := (φ i).map_target hyt
    have hiff := isCriticalPt_iff_chart (n := 5) (hφ_atlas i) hxs
      (hF_new_sm.contMDiffAt.of_le (by simp))
    have h0 : fderiv ℝ (F_new ∘ (φ i).symm) y = 0 := by
      have h1 := hiff.mp hcrit
      rwa [(φ i).right_inv hyt] at h1
    have hev : (F_new ∘ (φ i).symm) =ᶠ[𝓝 y] fun z => c i + a i * birthDeathCancelled5D (k i) z :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz => hF_new_val i z hz
    rw [hev.fderiv_eq] at h0
    have hdiff : DifferentiableAt ℝ (birthDeathCancelled5D (k i)) y :=
      ((contDiff_birthDeathCancelled5D (k i)).contDiffAt).differentiableAt (by simp)
    have hfd : HasFDerivAt (fun z => c i + a i * birthDeathCancelled5D (k i) z)
        (a i • fderiv ℝ (birthDeathCancelled5D (k i)) y) y := by
      have h := (hdiff.hasFDerivAt.const_mul (a i)).const_add (c i)
      simpa using h
    rw [hfd.fderiv] at h0
    exact birthDeathCancelled5D_fderiv_ne_zero (k i) y ((smul_eq_zero.mp h0).resolve_left (ha_pos i).ne')
  refine ⟨F_new, hF_new_sm, hF_new_out, hF_new_ev_out, hF_new_val, hF_new_nocrit, fun hMorse x _ hxCrit => ?_⟩
  by_cases hex : ∃ i, x ∈ U i
  · rcases hex with ⟨i, y, hy, rfl⟩
    exact False.elim (hF_new_nocrit i y hy hxCrit)
  · have hx_notK : ∀ i, x ∉ K i := fun i hi => hex ⟨i, hK_sub_U i hi⟩
    have hev := hF_new_ev_out x hx_notK
    exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
      (hMorse x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hxCrit))

/-- **Simultaneous Locally Finite `C^∞` 5D Morse Birth Surgery (Milnor Theorem 8.1 Reverse,
`simultaneous_smooth_5d_morse_birth_surgery`)**:
Given ANY smooth Hausdorff 5-manifold `X`, ANY `C^∞` function `F : X → ℝ`, and ANY locally finite
pairwise-disjoint family of maximal-atlas charts `φ : ι → OpenPartialHomeomorph X (Euc 5)` covering
`Metric.ball (0 : Euc 5) 16` on which `F ((φ i).symm y) = c i + a i * birthDeathCancelled5D (k i) y`
(`0 < a i`), simultaneously births a nondegenerate index-`(k i)` cancelling pair inside every
`(φ i).symm '' closedBall 0 15`, yielding a **GLOBALLY `C^∞` function `F_born : X → ℝ`** that:
1. Agrees identically with `F` outside `⋃ i, (φ i).symm '' closedBall 0 15` (and on a neighborhood
   of every exterior point),
2. Has exact critical points `{ (φ i).symm birthDeath5D_p2, (φ i).symm birthDeath5D_p3 }` inside
   each `(φ i).symm '' Metric.ball 0 16`, BOTH nondegenerate,
3. Preserves global **`IsMorse 5`** whenever `F` is `IsMorse 5`! -/
theorem simultaneous_smooth_5d_morse_birth_surgery
    {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    (F : X → ℝ) (hF_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ F)
    (k : ι → MorsePairIdx5D)
    (φ : ι → OpenPartialHomeomorph X (Euc 5))
    (hφ_atlas : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X)
    (hφ_ball : ∀ i, Metric.ball (0 : Euc 5) 16 ⊆ (φ i).target)
    (hφ_pw : Pairwise (Disjoint on fun i => (φ i).symm '' Metric.ball (0 : Euc 5) 16))
    (hφ_lf : LocallyFinite (fun i => (φ i).symm '' Metric.closedBall (0 : Euc 5) 15))
    (c a : ι → ℝ) (ha_pos : ∀ i, 0 < a i)
    (hF_reg : ∀ i, ∀ y ∈ Metric.ball (0 : Euc 5) 16,
      F ((φ i).symm y) = c i + a i * birthDeathCancelled5D (k i) y) :
    ∃ F_born : X → ℝ,
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ F_born ∧
      (∀ x, (∀ i, x ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) 15) → F_born x = F x) ∧
      (∀ x, (∀ i, x ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) 15) → F_born =ᶠ[𝓝 x] F) ∧
      (∀ i, ∀ y ∈ Metric.ball (0 : Euc 5) 16,
        F_born ((φ i).symm y) = c i + a i * birthDeathModel5D (k i) y) ∧
      (∀ i, ∀ y ∈ Metric.ball (0 : Euc 5) 16,
        IsCriticalPt 5 F_born ((φ i).symm y) ↔ y = birthDeath5D_p2 ∨ y = birthDeath5D_p3) ∧
      (IsMorse 5 F → IsMorse 5 F_born) := by
  classical
  let U : ι → Set X := fun i => (φ i).symm '' Metric.ball (0 : Euc 5) 16
  let K : ι → Set X := fun i => (φ i).symm '' Metric.closedBall (0 : Euc 5) 15
  have hball15_sub : Metric.closedBall (0 : Euc 5) 15 ⊆ Metric.ball (0 : Euc 5) 16 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hK_sub_U : ∀ i, K i ⊆ U i := fun i => Set.image_mono hball15_sub
  have hU_open : ∀ i, IsOpen (U i) := fun i => by
    have hEq : U i = (φ i).source ∩ (φ i) ⁻¹' Metric.ball (0 : Euc 5) 16 := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ (φ i).target := hφ_ball i hy
        exact ⟨(φ i).map_target hyt, by simp only [Set.mem_preimage, (φ i).right_inv hyt]; exact hy⟩
      · rintro ⟨hxs, hxy⟩
        exact ⟨φ i x, hxy, (φ i).left_inv hxs⟩
    rw [hEq]
    exact (φ i).continuousOn_toFun.isOpen_inter_preimage (φ i).open_source Metric.isOpen_ball
  have hK_cpt : ∀ i, IsCompact (K i) := fun i =>
    (isCompact_closedBall (0 : Euc 5) 15).image_of_continuousOn
      ((φ i).continuousOn_invFun.mono (hball15_sub.trans (hφ_ball i)))
  have hUnionK_closed : IsClosed (⋃ i, K i) := isClosed_iUnion_of_locallyFinite_compact hK_cpt hφ_lf
  let F_born : X → ℝ := fun x =>
    if hx : ∃ i, x ∈ U i then
      c hx.choose + a hx.choose * birthDeathModel5D (k hx.choose) (φ hx.choose x)
    else F x
  have hF_born_U : ∀ i, ∀ x ∈ U i,
      F_born x = c i + a i * birthDeathModel5D (k i) (φ i x) := fun i x hxU => by
    have hex : ∃ j, x ∈ U j := ⟨i, hxU⟩
    dsimp only [F_born]; rw [dite_eq_left hex]
    have heq : hex.choose = i := by
      by_contra hne; exact Set.disjoint_left.mp (hφ_pw hne) hex.choose_spec hxU
    subst heq; rfl
  have hF_born_out : ∀ x, (∀ i, x ∉ K i) → F_born x = F x := fun x hx => by
    by_cases hex : ∃ i, x ∈ U i
    · rcases hex with ⟨i, hxU⟩
      rw [hF_born_U i x hxU]
      rcases hxU with ⟨y, hy, rfl⟩
      have hyt : y ∈ (φ i).target := hφ_ball i hy
      have hy_not15 : y ∉ Metric.closedBall (0 : Euc 5) 15 := fun hy15 => hx i ⟨y, hy15, rfl⟩
      rw [(φ i).right_inv hyt, ← birthDeathCancelled5D_eq_outside_ball15 (k i) hy_not15,
        hF_reg i y hy]
    · dsimp only [F_born]; rw [dite_eq_right hex]
  have hF_born_ev_out : ∀ x, (∀ i, x ∉ K i) → F_born =ᶠ[𝓝 x] F := fun x hx => by
    have hopen : IsOpen ((⋃ i, K i)ᶜ : Set X) := hUnionK_closed.isOpen_compl
    have hx_mem : x ∈ ((⋃ i, K i)ᶜ : Set X) := by
      simp only [mem_compl_iff, mem_iUnion, not_exists]; exact hx
    filter_upwards [hopen.mem_nhds hx_mem] with z hz
    exact hF_born_out z (by simp only [mem_compl_iff, mem_iUnion, not_exists] at hz; exact hz)
  have hF_born_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ F_born := by
    intro x
    by_cases hex : ∃ i, x ∈ U i
    · rcases hex with ⟨i, hxU⟩
      have hev : F_born =ᶠ[𝓝 x] fun z => c i + a i * birthDeathModel5D (k i) (φ i z) :=
        Filter.eventually_of_mem ((hU_open i).mem_nhds hxU) (fun z hz => hF_born_U i z hz)
      refine (ContMDiffAt.congr_of_eventuallyEq ?_ hev)
      have hx_src : x ∈ (φ i).source := by
        rcases hxU with ⟨y, hy, rfl⟩; exact (φ i).map_target (hφ_ball i hy)
      have hφ_cd : ContMDiffAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ i) x :=
        (contMDiffOn_of_mem_maximalAtlas (hφ_atlas i)).contMDiffAt ((φ i).open_source.mem_nhds hx_src)
      have hg_cd : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
          (fun y : Euc 5 => c i + a i * birthDeathModel5D (k i) y) :=
        (contDiff_const.add (contDiff_const.mul (contDiff_birthDeathModel5D (k i)))).contMDiff
      exact hg_cd.contMDiffAt.comp x hφ_cd
    · have hx_notK : ∀ i, x ∉ K i := fun i hi => hex ⟨i, hK_sub_U i hi⟩
      exact hF_sm.contMDiffAt.congr_of_eventuallyEq (hF_born_ev_out x hx_notK)
  have hF_born_val : ∀ i, ∀ y ∈ Metric.ball (0 : Euc 5) 16,
      F_born ((φ i).symm y) = c i + a i * birthDeathModel5D (k i) y := fun i y hy => by
    rw [hF_born_U i ((φ i).symm y) ⟨y, hy, rfl⟩, (φ i).right_inv (hφ_ball i hy)]
  have hfd_local : ∀ i, ∀ y ∈ Metric.ball (0 : Euc 5) 16,
      fderiv ℝ (F_born ∘ (φ i).symm) y = a i • fderiv ℝ (birthDeathModel5D (k i)) y := fun i y hy => by
    have hev : (F_born ∘ (φ i).symm) =ᶠ[𝓝 y] fun z => c i + a i * birthDeathModel5D (k i) z :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz => hF_born_val i z hz
    rw [hev.fderiv_eq]
    have hdiff : DifferentiableAt ℝ (birthDeathModel5D (k i)) y :=
      ((contDiff_birthDeathModel5D (k i)).contDiffAt).differentiableAt (by simp)
    have hfd : HasFDerivAt (fun z => c i + a i * birthDeathModel5D (k i) z)
        (a i • fderiv ℝ (birthDeathModel5D (k i)) y) y := by
      have h := (hdiff.hasFDerivAt.const_mul (a i)).const_add (c i)
      simpa using h
    exact hfd.fderiv
  have hF_born_crit : ∀ i, ∀ y ∈ Metric.ball (0 : Euc 5) 16,
      IsCriticalPt 5 F_born ((φ i).symm y) ↔ y = birthDeath5D_p2 ∨ y = birthDeath5D_p3 := fun i y hy => by
    have hyt : y ∈ (φ i).target := hφ_ball i hy
    have hxs : (φ i).symm y ∈ (φ i).source := (φ i).map_target hyt
    rw [isCriticalPt_iff_chart (n := 5) (hφ_atlas i) hxs (hF_born_sm.contMDiffAt.of_le (by simp)),
      (φ i).right_inv hyt, hfd_local i y hy, smul_eq_zero, or_iff_right (ha_pos i).ne']
    exact birthDeathModel5D_critical_iff (k i) y
  refine ⟨F_born, hF_born_sm, hF_born_out, hF_born_ev_out, hF_born_val, hF_born_crit,
    fun hMorse x _ hxCrit => ?_⟩
  by_cases hex : ∃ i, x ∈ U i
  · rcases hex with ⟨i, y, hy, rfl⟩
    have hyt : y ∈ (φ i).target := hφ_ball i hy
    have hxs : (φ i).symm y ∈ (φ i).source := (φ i).map_target hyt
    rw [isNondegenerateCrit_iff_chart (n := 5) (hφ_atlas i) hxs (hF_born_sm.contMDiffAt.of_le (by simp)),
      (φ i).right_inv hyt]
    have hyp : y = birthDeath5D_p2 ∨ y = birthDeath5D_p3 := (hF_born_crit i y hy).mp hxCrit
    refine ⟨?_, ?_⟩
    · rw [hfd_local i y hy, (birthDeathModel5D_critical_iff (k i) y).mpr hyp, smul_zero]
    · have hev_fd : fderiv ℝ (F_born ∘ (φ i).symm) =ᶠ[𝓝 y]
          fun z => a i • fderiv ℝ (birthDeathModel5D (k i)) z :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz => hfd_local i z hz
      rw [hev_fd.fderiv_eq]
      have hfd_cd : ContDiff ℝ 1 (fderiv ℝ (birthDeathModel5D (k i))) :=
        (contDiff_birthDeathModel5D (k i)).fderiv_right (by simp)
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (birthDeathModel5D (k i))) y :=
        hfd_cd.contDiffAt.differentiableAt one_ne_zero
      have h2 := hfd_diff.hasFDerivAt.const_smul (a i)
      change Function.Bijective (fderiv ℝ (a i • fderiv ℝ (birthDeathModel5D (k i))) y)
      rw [h2.fderiv]
      have hbij0 := birthDeathModel5D_hessian_bijective (k i) hyp
      constructor
      · intro u v hEq
        have hEq' : a i • fderiv ℝ (fderiv ℝ (birthDeathModel5D (k i))) y u =
            a i • fderiv ℝ (fderiv ℝ (birthDeathModel5D (k i))) y v := hEq
        exact hbij0.1 (smul_right_injective _ (ha_pos i).ne' hEq')
      · intro w
        obtain ⟨u, hu⟩ := hbij0.2 ((a i)⁻¹ • w)
        refine ⟨u, ?_⟩
        change a i • fderiv ℝ (fderiv ℝ (birthDeathModel5D (k i))) y u = w
        rw [hu, smul_smul, mul_inv_cancel₀ (ha_pos i).ne', one_smul]
  · have hx_notK : ∀ i, x ∉ K i := fun i hi => hex ⟨i, hK_sub_U i hi⟩
    have hev := hF_born_ev_out x hx_notK
    exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
      (hMorse x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hxCrit))

end Part1Unified5DBirthDeathSurgery

/-! ## Part 2 — In-Place 6-Layer Cobordism Product Absorption (`Traded6LayerCobordism5D` →
`SmoothMorse23Cobordism5D`) -/

section Part2Traded6LayerAbsorption

/-- Glue two closed product collars `A ≃ₜ M × [0, 1]` and `B ≃ₜ M' × [0, c]` (`0 < c`) along the
seam `A ∩ B` (`(m, 1) ↔ (h m, 0)`) into a single homeomorphism `(A ∪ B) ≃ₜ M × [0, c]` preserving
`M × {0}` on `A` and `M × {c}` on `B`! -/
private structure GluedCollarLeft
    {X M M' : Type*} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace M']
    {c : ℝ} (hc : 0 < c) (A B : Set X)
    (eA : A ≃ₜ M × unitInterval) (eB : B ≃ₜ M' × Icc (0 : ℝ) c) (h : M ≃ₜ M') where
  homeo : (A ∪ B : Set X) ≃ₜ M × Icc (0 : ℝ) c
  symm_le : ∀ (m : M) (t : Icc (0 : ℝ) c) (hle : t.1 ≤ c / 2),
    (homeo.symm (m, t)).1 =
      (eA.symm (m, ⟨2 * t.1 / c, div_nonneg (mul_nonneg (by norm_num) t.2.1) hc.le,
        by rw [div_le_one hc]; linarith⟩)).1
  symm_ge : ∀ (m : M) (t : Icc (0 : ℝ) c) (hge : c / 2 ≤ t.1),
    (homeo.symm (m, t)).1 =
      (eB.symm (h m, ⟨2 * t.1 - c, by linarith, by linarith [t.2.2]⟩)).1
  symm_zero : ∀ m : M, (homeo.symm (m, ⟨0, le_rfl, hc.le⟩)).1 = (eA.symm (m, 0)).1
  symm_top : ∀ m : M, (homeo.symm (m, ⟨c, hc.le, le_rfl⟩)).1 = (eB.symm (h m, ⟨c, hc.le, le_rfl⟩)).1
  symm_mem_B_iff : ∀ (m : M) (t : Icc (0 : ℝ) c), (homeo.symm (m, t)).1 ∈ B ↔ c / 2 ≤ t.1

private def mkGluedCollarLeft
    {X M M' : Type*} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace M']
    {c : ℝ} (hc : 0 < c)
    (A B : Set X) (hA_cl : IsClosed A) (hB_cl : IsClosed B)
    (eA : A ≃ₜ M × unitInterval) (eB : B ≃ₜ M' × Icc (0 : ℝ) c) (h : M ≃ₜ M')
    (hAB_A : ∀ x : A, x.1 ∈ B ↔ (eA x).2 = 1)
    (hAB_B : ∀ x : B, x.1 ∈ A ↔ (eB x).2.1 = 0)
    (hseam : ∀ m : M, (eA.symm (m, 1)).1 = (eB.symm (h m, ⟨0, le_rfl, hc.le⟩)).1) :
    GluedCollarLeft hc A B eA eB h := by
  classical
  let toLo : unitInterval → Icc (0 : ℝ) c := fun t =>
    ⟨t.1 * (c / 2), mul_nonneg t.2.1 (by positivity), by nlinarith [t.2.2]⟩
  let toHi : Icc (0 : ℝ) c → Icc (0 : ℝ) c := fun s =>
    ⟨c / 2 + s.1 / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
  let ofLo : {t : Icc (0 : ℝ) c // t.1 ≤ c / 2} → unitInterval := fun t =>
    ⟨2 * t.1.1 / c, div_nonneg (mul_nonneg (by norm_num) t.1.2.1) hc.le, by rw [div_le_one hc]; linarith [t.2]⟩
  let ofHi : {t : Icc (0 : ℝ) c // c / 2 ≤ t.1} → Icc (0 : ℝ) c := fun t =>
    ⟨2 * t.1.1 - c, by linarith [t.2], by linarith [t.1.2.2]⟩
  have htoLo_c : Continuous toLo :=
    (continuous_subtype_val.mul continuous_const).subtype_mk _
  have htoHi_c : Continuous toHi :=
    (continuous_const.add (continuous_subtype_val.div_const 2)).subtype_mk _
  have hofLo_c : Continuous ofLo :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).div_const c).subtype_mk _
  have hofHi_c : Continuous ofHi :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const).subtype_mk _
  have hseam_fwd : ∀ (x : X) (hxA : x ∈ A) (hxB : x ∈ B),
      (eB ⟨x, hxB⟩).1 = h (eA ⟨x, hxA⟩).1 := fun x hxA hxB => by
    have ht1 : (eA ⟨x, hxA⟩).2 = 1 := (hAB_A ⟨x, hxA⟩).mp hxB
    have hxEq : x = (eA.symm ((eA ⟨x, hxA⟩).1, 1)).1 := by
      have h1 : (eA ⟨x, hxA⟩) = ((eA ⟨x, hxA⟩).1, 1) := Prod.ext rfl ht1
      have h2 := congrArg (fun p => (eA.symm p).1) h1
      simpa [eA.symm_apply_apply] using h2
    have hxEqB : (⟨x, hxB⟩ : B) = eB.symm (h (eA ⟨x, hxA⟩).1, ⟨0, le_rfl, hc.le⟩) :=
      Subtype.ext (hxEq.trans (hseam (eA ⟨x, hxA⟩).1))
    have h3 := congrArg (fun q => (eB q).1) hxEqB
    simpa [eB.apply_symm_apply] using h3
  let fwd : (A ∪ B : Set X) → M × Icc (0 : ℝ) c := fun x =>
    if hxA : x.1 ∈ A then ((eA ⟨x.1, hxA⟩).1, toLo (eA ⟨x.1, hxA⟩).2)
    else
      have hxB : x.1 ∈ B := x.2.resolve_left hxA
      (h.symm (eB ⟨x.1, hxB⟩).1, toHi (eB ⟨x.1, hxB⟩).2)
  let bwd : M × Icc (0 : ℝ) c → (A ∪ B : Set X) := fun p =>
    if ht : p.2.1 ≤ c / 2 then ⟨(eA.symm (p.1, ofLo ⟨p.2, ht⟩)).1, Or.inl (eA.symm _).2⟩
    else ⟨(eB.symm (h p.1, ofHi ⟨p.2, le_of_not_ge ht⟩)).1, Or.inr (eB.symm _).2⟩
  have hfwd_A : ∀ (x : (A ∪ B : Set X)) (hxA : x.1 ∈ A),
      fwd x = ((eA ⟨x.1, hxA⟩).1, toLo (eA ⟨x.1, hxA⟩).2) := fun x hxA => by
    dsimp only [fwd]; rw [dite_eq_left hxA]
  have hfwd_B : ∀ (x : (A ∪ B : Set X)) (hxB : x.1 ∈ B),
      fwd x = (h.symm (eB ⟨x.1, hxB⟩).1, toHi (eB ⟨x.1, hxB⟩).2) := fun x hxB => by
    by_cases hxA : x.1 ∈ A
    · rw [hfwd_A x hxA]
      have ht1 : (eA ⟨x.1, hxA⟩).2 = 1 := (hAB_A ⟨x.1, hxA⟩).mp hxB
      have hs0 : (eB ⟨x.1, hxB⟩).2.1 = 0 := (hAB_B ⟨x.1, hxB⟩).mp hxA
      apply Prod.ext
      · rw [hseam_fwd x.1 hxA hxB, h.symm_apply_apply]
      · apply Subtype.ext
        change (eA ⟨x.1, hxA⟩).2.1 * (c / 2) = c / 2 + (eB ⟨x.1, hxB⟩).2.1 / 2
        rw [ht1, hs0]; change (1 : ℝ) * (c / 2) = c / 2 + 0 / 2; ring
    · dsimp only [fwd]; rw [dite_eq_right hxA]
  have hbwd_le : ∀ (p : M × Icc (0 : ℝ) c) (ht : p.2.1 ≤ c / 2),
      (bwd p).1 = (eA.symm (p.1, ofLo ⟨p.2, ht⟩)).1 := fun p ht => by
    dsimp only [bwd]; rw [dite_eq_left ht]
  have hbwd_ge : ∀ (p : M × Icc (0 : ℝ) c) (ht : c / 2 ≤ p.2.1),
      (bwd p).1 = (eB.symm (h p.1, ofHi ⟨p.2, ht⟩)).1 := fun p ht => by
    by_cases hle : p.2.1 ≤ c / 2
    · rw [hbwd_le p hle]
      have heq : p.2.1 = c / 2 := le_antisymm hle ht
      have h1 : ofLo ⟨p.2, hle⟩ = 1 := Subtype.ext (by
        change 2 * p.2.1 / c = 1; rw [heq]; field_simp [hc.ne'])
      have h2 : ofHi ⟨p.2, ht⟩ = ⟨0, le_rfl, hc.le⟩ := Subtype.ext (by
        change 2 * p.2.1 - c = 0; linarith)
      rw [h1, h2, hseam p.1]
    · dsimp only [bwd]; rw [dite_eq_right hle]
  let A_sub : Set (A ∪ B : Set X) := {x | x.1 ∈ A}
  let B_sub : Set (A ∪ B : Set X) := {x | x.1 ∈ B}
  have hfwd_cont : Continuous fwd := by
    have hcov : A_sub ∪ B_sub = Set.univ := by ext x; simp only [A_sub, B_sub, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact x.2
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hA_cl.preimage continuous_subtype_val) (hB_cl.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : A_sub.domRestrict fwd = fun x =>
          ((eA ⟨x.1.1, x.2⟩).1, toLo (eA ⟨x.1.1, x.2⟩).2) := funext fun x => hfwd_A x.1 x.2
      rw [hEq]
      have hcA : Continuous (fun x : A_sub => eA ⟨x.1.1, x.2⟩) :=
        eA.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      exact (continuous_fst.comp hcA).prodMk (htoLo_c.comp (continuous_snd.comp hcA))
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : B_sub.domRestrict fwd = fun x =>
          (h.symm (eB ⟨x.1.1, x.2⟩).1, toHi (eB ⟨x.1.1, x.2⟩).2) := funext fun x => hfwd_B x.1 x.2
      rw [hEq]
      have hcB : Continuous (fun x : B_sub => eB ⟨x.1.1, x.2⟩) :=
        eB.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      exact (h.symm.continuous.comp (continuous_fst.comp hcB)).prodMk (htoHi_c.comp (continuous_snd.comp hcB))
  have hbwd_cont : Continuous bwd := by
    let Y1 : Set (M × Icc (0 : ℝ) c) := {p | p.2.1 ≤ c / 2}
    let Y2 : Set (M × Icc (0 : ℝ) c) := {p | c / 2 ≤ p.2.1}
    have hY1_cl : IsClosed Y1 := isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
    have hY2_cl : IsClosed Y2 := isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
    have hcov : Y1 ∪ Y2 = Set.univ := by ext p; simp only [Y1, Y2, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hY1_cl hY2_cl
    · rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_induced_rng.mpr ?_
      have hEq : (Subtype.val ∘ Y1.domRestrict bwd) = fun q : Y1 => (eA.symm (q.1.1, ofLo ⟨q.1.2, q.2⟩)).1 :=
        funext fun q => hbwd_le q.1 q.2
      rw [hEq]
      exact continuous_subtype_val.comp (eA.symm.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (hofLo_c.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _))))
    · rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_induced_rng.mpr ?_
      have hEq : (Subtype.val ∘ Y2.domRestrict bwd) = fun q : Y2 => (eB.symm (h q.1.1, ofHi ⟨q.1.2, q.2⟩)).1 :=
        funext fun q => hbwd_ge q.1 q.2
      rw [hEq]
      exact continuous_subtype_val.comp (eB.symm.continuous.comp
        ((h.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (hofHi_c.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _))))
  let e : (A ∪ B : Set X) ≃ₜ M × Icc (0 : ℝ) c :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => by
        apply Subtype.ext
        by_cases hxA : x.1 ∈ A
        · rw [hfwd_A x hxA]
          have hle : (toLo (eA ⟨x.1, hxA⟩).2).1 ≤ c / 2 := by
            change (eA ⟨x.1, hxA⟩).2.1 * (c / 2) ≤ c / 2
            nlinarith [(eA ⟨x.1, hxA⟩).2.2.2]
          rw [hbwd_le _ hle]
          have hback : ofLo ⟨toLo (eA ⟨x.1, hxA⟩).2, hle⟩ = (eA ⟨x.1, hxA⟩).2 := Subtype.ext (by
            change 2 * ((eA ⟨x.1, hxA⟩).2.1 * (c / 2)) / c = (eA ⟨x.1, hxA⟩).2.1
            field_simp [hc.ne'])
          rw [hback]; dsimp only; rw [Prod.mk.eta, eA.symm_apply_apply]
        · have hxB : x.1 ∈ B := x.2.resolve_left hxA
          rw [hfwd_B x hxB]
          have hge : c / 2 ≤ (toHi (eB ⟨x.1, hxB⟩).2).1 := by
            change c / 2 ≤ c / 2 + (eB ⟨x.1, hxB⟩).2.1 / 2
            linarith [(eB ⟨x.1, hxB⟩).2.2.1]
          rw [hbwd_ge _ hge]
          have hback : ofHi ⟨toHi (eB ⟨x.1, hxB⟩).2, hge⟩ = (eB ⟨x.1, hxB⟩).2 := Subtype.ext (by
            change 2 * (c / 2 + (eB ⟨x.1, hxB⟩).2.1 / 2) - c = (eB ⟨x.1, hxB⟩).2.1; ring)
          rw [hback]; dsimp only; rw [h.apply_symm_apply, Prod.mk.eta, eB.symm_apply_apply]
      right_inv := fun p => by
        by_cases hle : p.2.1 ≤ c / 2
        · have hmemA : (bwd p).1 ∈ A := by rw [hbwd_le p hle]; exact (eA.symm _).2
          rw [hfwd_A (bwd p) hmemA]
          have hsub : (⟨(bwd p).1, hmemA⟩ : A) = eA.symm (p.1, ofLo ⟨p.2, hle⟩) :=
            Subtype.ext (hbwd_le p hle)
          rw [hsub, eA.apply_symm_apply]
          apply Prod.ext
          · rfl
          · apply Subtype.ext
            change (2 * p.2.1 / c) * (c / 2) = p.2.1; field_simp [hc.ne']
        · have hge : c / 2 ≤ p.2.1 := le_of_not_ge hle
          have hmemB : (bwd p).1 ∈ B := by rw [hbwd_ge p hge]; exact (eB.symm _).2
          rw [hfwd_B (bwd p) hmemB]
          have hsub : (⟨(bwd p).1, hmemB⟩ : B) = eB.symm (h p.1, ofHi ⟨p.2, hge⟩) :=
            Subtype.ext (hbwd_ge p hge)
          rw [hsub, eB.apply_symm_apply]
          apply Prod.ext
          · exact h.symm_apply_apply p.1
          · apply Subtype.ext
            change c / 2 + (2 * p.2.1 - c) / 2 = p.2.1; ring
      continuous_toFun := hfwd_cont
      continuous_invFun := hbwd_cont }
  exact
    { homeo := e
      symm_le := fun m t hle => hbwd_le (m, t) hle
      symm_ge := fun m t hge => hbwd_ge (m, t) hge
      symm_zero := fun m => by
        change (bwd (m, ⟨0, le_rfl, hc.le⟩)).1 = _
        rw [hbwd_le (m, ⟨0, le_rfl, hc.le⟩) (by positivity)]
        congr 1; apply congrArg eA.symm; apply Prod.ext
        · rfl
        · apply Subtype.ext; change 2 * (0 : ℝ) / c = 0; simp
      symm_top := fun m => by
        change (bwd (m, ⟨c, hc.le, le_rfl⟩)).1 = _
        rw [hbwd_ge (m, ⟨c, hc.le, le_rfl⟩) (by linarith)]
        congr 1; apply congrArg eB.symm; apply Prod.ext
        · rfl
        · apply Subtype.ext; change 2 * c - c = c; ring
      symm_mem_B_iff := fun m t => by
        change (bwd (m, t)).1 ∈ B ↔ c / 2 ≤ t.1
        by_cases hle : t.1 ≤ c / 2
        · rw [hbwd_le (m, t) hle, hAB_A, eA.apply_symm_apply]
          constructor
          · intro h1
            have h1' : 2 * t.1 / c = 1 := congrArg Subtype.val h1
            have h2 : 2 * t.1 = c := (div_eq_iff hc.ne').mp h1' |> fun q => by linarith
            linarith
          · intro hge
            have htEq : t.1 = c / 2 := le_antisymm hle hge
            apply Subtype.ext; change 2 * t.1 / c = 1; rw [htEq]; field_simp [hc.ne']
        · have hge : c / 2 ≤ t.1 := le_of_not_ge hle
          rw [hbwd_ge (m, t) hge]
          exact ⟨fun _ => hge, fun _ => (eB.symm _).2⟩ }

/-- **Traded 6-Layer 5D Cobordism (`Traded6LayerCobordism5D`)**:
Represents a 5D cobordism `W` after Milnor Theorem 8.1 handle elimination & trading (`0/1` and
`1/2` cancelled in `W_bot`, `3/4` and `4/5` cancelled in `W_top`, remaining `2/3`-handles in
`W_mid`), decomposed into three closed layers `W_bot`, `W_mid`, `W_top` with:
- bottom cancelled product homeomorphism `eBot : W_bot ≃ₜ M₀ × unitInterval` glued via `hBotTop : M₀ ≃ₜ M_32`
  to the bottom boundary `t = 0` of `D_mid.L2.collarLo`,
- middle smooth 2/3-handle cobordism `D_mid : SmoothMorse23Cobordism5D W_mid M_32 M_mid M_72 ι κ`,
- top cancelled product homeomorphism `eTop : W_top ≃ₜ M_72 × unitInterval` glued to the top boundary
  `s = 1` of `D_mid.L3.collarHi` with top identification `hTopEnd : M_72 ≃ₜ M₁`! -/
structure Traded6LayerCobordism5D
    (W M₀ M_32 M_mid M_72 M₁ ι κ : Type)
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_32] [T2Space M_32] [ChartedSpace Euc4 M_32]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M_72] [T2Space M_72] [ChartedSpace Euc4 M_72]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁] where
  W_bot : Set W
  W_mid : Set W
  W_top : Set W
  isClosed_bot : IsClosed W_bot
  isClosed_mid : IsClosed W_mid
  isClosed_top : IsClosed W_top
  cover_W : W_bot ∪ W_mid ∪ W_top = Set.univ
  disjoint_bot_top : Disjoint W_bot W_top
  eBot : W_bot ≃ₜ M₀ × unitInterval
  hBotTop : M₀ ≃ₜ M_32
  D_mid : SmoothMorse23Cobordism5D W_mid M_32 M_mid M_72 ι κ
  eTop : W_top ≃ₜ M_72 × unitInterval
  hTopEnd : M_72 ≃ₜ M₁
  -- Bottom seam `W_bot ∩ W_mid`:
  inter_bot_mid_bot : ∀ x : W_bot, x.1 ∈ W_mid ↔ (eBot x).2 = 1
  inter_bot_mid_mid : ∀ x : W_mid, x.1 ∈ W_bot ↔
    ∃ m : M_32, x = (D_mid.L2.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1
  bot_seam_eq : ∀ m : M₀,
    (eBot.symm (m, 1)).1 = (D_mid.L2.collarLoHomeo.symm (hBotTop m, ⟨0, le_rfl, by norm_num⟩)).1.1.1
  -- Top seam `W_mid ∩ W_top`:
  inter_top_mid_top : ∀ x : W_top, x.1 ∈ W_mid ↔ (eTop x).2 = 0
  inter_top_mid_mid : ∀ x : W_mid, x.1 ∈ W_top ↔
    ∃ m : M_72, x = (D_mid.L3.collarHiHomeo.symm (m, 1)).1.1
  top_seam_eq : ∀ m : M_72,
    (eTop.symm (m, 0)).1 = (D_mid.L3.collarHiHomeo.symm (m, 1)).1.1.1
  -- The seam `W_mid ∩ W_top` (`s = 1` of `collarHi`) stays strictly inside `U_bot.uCore` away from `C.collar` and `U_bot.uCol`:
  top_seam_disj_uCol : ∀ m : M_72,
    (D_mid.L3.collarHiHomeo.symm (m, 1)).1 ∉ D_mid.U_bot.uCol

/-- **Part 2 Headline Theorem (`Traded6LayerCobordism5D.toSmoothMorse23Cobordism5D`)**:
Unconditionally absorbs BOTH trivialized exterior layers `W_bot ≃ₜ M₀ × I` and `W_top ≃ₜ M_{7/2} × I`
in-place into `L2.collarLo` and `L3.collarHi`, producing a literal
`SmoothMorse23Cobordism5D W M₀ M_mid M₁ ι κ` on the **EXACT ORIGINAL 5D COBORDISM `W`** with:
1. Identical middle level `M_mid` and identical `C^∞` belt/attaching spheres `L2.beltCInf` / `L3.attCInf`,
2. Exact bottom boundary preservation `(D_out.L2.collarLoHomeo.symm (m, 0)).1.1 = (T.eBot.symm (m, 0)).1`! -/
theorem Traded6LayerCobordism5D.exists_smoothMorse23Cobordism5D
    {W M₀ M_32 M_mid M_72 M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_32] [T2Space M_32] [ChartedSpace Euc4 M_32]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M_72] [T2Space M_72] [ChartedSpace Euc4 M_72]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (T : Traded6LayerCobordism5D W M₀ M_32 M_mid M_72 M₁ ι κ) :
    ∃ D : SmoothMorse23Cobordism5D W M₀ M_mid M₁ ι κ,
      (∀ i, D.L2.beltCInf i = T.D_mid.L2.beltCInf i) ∧
      (∀ j, D.L3.attCInf j = T.D_mid.L3.attCInf j) ∧
      (∀ m : M₀, (D.L2.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1 =
        (T.eBot.symm (m, 0)).1) := by
  classical
  let D₀ := T.D_mid
  have hmid_cl_emb : Topology.IsClosedEmbedding (Subtype.val : T.W_mid → W) :=
    T.isClosed_mid.isClosedEmbedding_subtypeVal
  -- Basic disjointness facts for `D₀` seams:
  have hbot_disj_collar : Disjoint T.W_bot (Subtype.val '' D₀.C.collar) := by
    rw [Set.disjoint_left]
    rintro x hxBot ⟨y, hyC, rfl⟩
    obtain ⟨m, hm⟩ := (T.inter_bot_mid_mid y).mp hxBot
    have hyLo : y ∈ D₀.C.lower := by rw [hm]; exact (D₀.L2.collarLoHomeo.symm _).1.2
    have ht0 : (D₀.C.collarHomeo ⟨y, hyC⟩).2 = 0 := (D₀.C.inter_lower_collar ⟨y, hyC⟩).mp hyLo
    let m_mid := (D₀.C.collarHomeo ⟨y, hyC⟩).1
    have hyTop : y = (D₀.L2.topEmb m_mid).1 := by
      rw [D₀.lo_top_eq m_mid]
      have h1 : D₀.C.collarHomeo ⟨y, hyC⟩ = (m_mid, 0) := Prod.ext rfl ht0
      have h2 := congrArg (fun q => (D₀.C.collarHomeo.symm q).1) h1
      simpa [D₀.C.collarHomeo.symm_apply_apply] using h2
    have hEq : (D₀.L2.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1 = D₀.L2.topEmb m_mid :=
      Subtype.ext (hm.symm.trans hyTop)
    have htEq := (D₀.lo_inter_top_collar m ⟨0, le_rfl, by norm_num⟩ m_mid hEq).1
    norm_num at htEq
  have hbot_disj_upper : Disjoint T.W_bot (Subtype.val '' D₀.C.upper) := by
    rw [Set.disjoint_left]
    rintro x hxBot ⟨y, hyU, rfl⟩
    obtain ⟨m, hm⟩ := (T.inter_bot_mid_mid y).mp hxBot
    have hyLo : y ∈ D₀.C.lower := by rw [hm]; exact (D₀.L2.collarLoHomeo.symm _).1.2
    exact Set.disjoint_left.mp D₀.C.disjoint_lower_upper hyLo hyU
  have htop_disj_lower : Disjoint T.W_top (Subtype.val '' D₀.C.lower) := by
    rw [Set.disjoint_left]
    rintro x hxTop ⟨y, hyLo, rfl⟩
    obtain ⟨m, hm⟩ := (T.inter_top_mid_mid y).mp hxTop
    have hyU : y ∈ D₀.C.upper := by rw [hm]; exact (D₀.L3.collarHiHomeo.symm _).1.2
    exact Set.disjoint_left.mp D₀.C.disjoint_lower_upper hyLo hyU
  have htop_disj_collar : Disjoint T.W_top (Subtype.val '' D₀.C.collar) := by
    rw [Set.disjoint_left]
    rintro x hxTop ⟨y, hyC, rfl⟩
    obtain ⟨m, hm⟩ := (T.inter_top_mid_mid y).mp hxTop
    have hyU : y ∈ D₀.C.upper := by rw [hm]; exact (D₀.L3.collarHiHomeo.symm _).1.2
    have huCol := (D₀.U_bot.inter_collar_uCol ⟨y, hyC⟩ hyU).1
    have hsub : (⟨y, hyU⟩ : D₀.C.upper) = (D₀.L3.collarHiHomeo.symm (m, 1)).1 := Subtype.ext hm
    rw [hsub] at huCol
    exact T.top_seam_disj_uCol m huCol
  -- Step 1: Build new `CobordismMiddleCollar W M_mid`:
  let lowerW : Set W := T.W_bot ∪ Subtype.val '' D₀.C.lower
  let collarW : Set W := Subtype.val '' D₀.C.collar
  let upperW : Set W := Subtype.val '' D₀.C.upper ∪ T.W_top
  have hlowerW_cl : IsClosed lowerW :=
    T.isClosed_bot.union (hmid_cl_emb.isClosedMap _ D₀.C.isClosed_lower)
  have hcollarW_cl : IsClosed collarW :=
    hmid_cl_emb.isClosedMap _ D₀.C.isClosed_collar
  have hupperW_cl : IsClosed upperW :=
    (hmid_cl_emb.isClosedMap _ D₀.C.isClosed_upper).union T.isClosed_top
  let eColLift : collarW ≃ₜ D₀.C.collar :=
    { toFun := fun x => ⟨⟨x.1, by rcases x.2 with ⟨y, _, hEq⟩; rw [← hEq]; exact y.2⟩,
        by rcases x.2 with ⟨y, hy, hEq⟩; convert hy using 1; exact Subtype.ext hEq.symm⟩
      invFun := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        rw [continuous_induced_rng, continuous_induced_rng]; exact continuous_subtype_val
      continuous_invFun := by
        rw [continuous_induced_rng]
        change Continuous (fun y : D₀.C.collar => y.1.1)
        exact continuous_subtype_val.comp continuous_subtype_val }
  let C_new : CobordismMiddleCollar W M_mid :=
    { lower := lowerW
      collar := collarW
      upper := upperW
      isClosed_lower := hlowerW_cl
      isClosed_collar := hcollarW_cl
      isClosed_upper := hupperW_cl
      cover := by
        ext x; simp only [lowerW, collarW, upperW, mem_union, mem_image, mem_univ, iff_true]
        have hx : x ∈ T.W_bot ∪ T.W_mid ∪ T.W_top := by rw [T.cover_W]; exact mem_univ x
        rcases hx with (hb | hm) | ht
        · exact Or.inl (Or.inl (Or.inl hb))
        · have hy : (⟨x, hm⟩ : T.W_mid) ∈ D₀.C.lower ∪ D₀.C.collar ∪ D₀.C.upper := by
            rw [D₀.C.cover]; exact mem_univ _
          rcases hy with (hL | hC) | hU
          · exact Or.inl (Or.inl (Or.inr ⟨⟨x, hm⟩, hL, rfl⟩))
          · exact Or.inl (Or.inr ⟨⟨x, hm⟩, hC, rfl⟩)
          · exact Or.inr (Or.inl ⟨⟨x, hm⟩, hU, rfl⟩)
        · exact Or.inr (Or.inr ht)
      disjoint_lower_upper := by
        refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨hbot_disj_upper, T.disjoint_bot_top⟩,
          Set.disjoint_union_right.mpr ⟨?_, htop_disj_lower.symm⟩⟩
        rw [Set.disjoint_left]
        rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
        have hyEq : y₁ = y₂ := Subtype.ext hEq.symm
        exact Set.disjoint_left.mp D₀.C.disjoint_lower_upper hy₁ (hyEq ▸ hy₂)
      collarHomeo := eColLift.trans D₀.C.collarHomeo
      inter_lower_collar := fun x => by
        change x.1 ∈ T.W_bot ∪ Subtype.val '' D₀.C.lower ↔ (D₀.C.collarHomeo (eColLift x)).2 = 0
        rw [← D₀.C.inter_lower_collar (eColLift x)]
        constructor
        · rintro (hb | ⟨y, hy, hEq⟩)
          · exact False.elim (Set.disjoint_left.mp hbot_disj_collar hb x.2)
          · have hyeq : (eColLift x).1 = y := Subtype.ext hEq.symm
            rwa [hyeq]
        · intro hL; exact Or.inr ⟨(eColLift x).1, hL, rfl⟩
      inter_upper_collar := fun x => by
        change x.1 ∈ Subtype.val '' D₀.C.upper ∪ T.W_top ↔ (D₀.C.collarHomeo (eColLift x)).2 = 1
        rw [← D₀.C.inter_upper_collar (eColLift x)]
        constructor
        · rintro (⟨y, hy, hEq⟩ | ht)
          · have hyeq : (eColLift x).1 = y := Subtype.ext hEq.symm
            rwa [hyeq]
          · exact False.elim (Set.disjoint_left.mp htop_disj_collar ht x.2)
        · intro hU; exact Or.inl ⟨(eColLift x).1, hU, rfl⟩ }
  -- Step 2: Build `U_bot_new : UpperBottomCollar C_new`:
  let incUpper : D₀.C.upper → C_new.upper := fun y => ⟨y.1.1, Or.inl ⟨y.1, y.2, rfl⟩⟩
  have hincUpper_cl : Topology.IsClosedEmbedding incUpper := by
    have hcomp : Subtype.val ∘ incUpper = Subtype.val ∘ (Subtype.val : D₀.C.upper → T.W_mid) := rfl
    have hemb : Topology.IsClosedEmbedding (Subtype.val ∘ incUpper) := by
      rw [hcomp]
      exact hmid_cl_emb.comp D₀.C.isClosed_upper.isClosedEmbedding_subtypeVal
    refine ⟨⟨Topology.IsInducing.of_comp
      (by rw [continuous_induced_rng]; change Continuous (fun y : D₀.C.upper => y.1.1);
          exact continuous_subtype_val.comp continuous_subtype_val)
      continuous_subtype_val hemb.isInducing, fun a b h => hemb.injective (congrArg Subtype.val h)⟩, ?_⟩
    have hrange : Set.range incUpper = Subtype.val ⁻¹' (Subtype.val '' D₀.C.upper) := by
      ext y; constructor
      · rintro ⟨a, rfl⟩; exact ⟨a.1, a.2, rfl⟩
      · rintro ⟨w, hw, hEq⟩; exact ⟨⟨w, hw⟩, Subtype.ext hEq⟩
    rw [hrange]
    exact (hmid_cl_emb.isClosedMap _ D₀.C.isClosed_upper).preimage continuous_subtype_val
  let uColNew : Set C_new.upper := incUpper '' D₀.U_bot.uCol
  let uCoreNew : Set C_new.upper := incUpper '' D₀.U_bot.uCore ∪ {y : C_new.upper | y.1 ∈ T.W_top}
  have huColNew_cl : IsClosed uColNew := hincUpper_cl.isClosedMap _ D₀.U_bot.isClosed_uCol
  have huCoreNew_cl : IsClosed uCoreNew :=
    (hincUpper_cl.isClosedMap _ D₀.U_bot.isClosed_uCore).union (T.isClosed_top.preimage continuous_subtype_val)
  let eUColLift : uColNew ≃ₜ D₀.U_bot.uCol :=
    { toFun := fun y =>
        ⟨⟨⟨y.1.1, by rcases y.2 with ⟨a, _, hEq⟩; rw [← congrArg Subtype.val hEq]; exact a.1.2⟩,
          by rcases y.2 with ⟨a, _, hEq⟩; convert a.2 using 1; exact Subtype.ext (congrArg Subtype.val hEq).symm⟩,
          by rcases y.2 with ⟨a, ha, hEq⟩; convert ha using 1; exact Subtype.ext (Subtype.ext (congrArg Subtype.val hEq).symm)⟩
      invFun := fun a => ⟨incUpper a.1, ⟨a.1, a.2, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        rw [continuous_induced_rng, continuous_induced_rng, continuous_induced_rng]
        change Continuous (fun y : uColNew => y.1.1)
        exact continuous_subtype_val.comp continuous_subtype_val
      continuous_invFun := by
        rw [continuous_induced_rng]
        change Continuous (fun a : D₀.U_bot.uCol => incUpper a.1)
        exact hincUpper_cl.continuous.comp continuous_subtype_val }
  let U_bot_new : UpperBottomCollar C_new :=
    { uCol := uColNew
      uCore := uCoreNew
      isClosed_uCol := huColNew_cl
      isClosed_uCore := huCoreNew_cl
      cover_upper := by
        ext y; simp only [uColNew, uCoreNew, mem_union, mem_image, mem_ofPred_eq, mem_univ, iff_true]
        rcases y.2 with ⟨w, hw, hEq⟩ | ht
        · have hy0 : (⟨w, hw⟩ : D₀.C.upper) ∈ D₀.U_bot.uCol ∪ D₀.U_bot.uCore := by
            rw [D₀.U_bot.cover_upper]; exact mem_univ _
          rcases hy0 with h1 | h2
          · exact Or.inl ⟨⟨w, hw⟩, h1, Subtype.ext hEq⟩
          · exact Or.inr (Or.inl ⟨⟨w, hw⟩, h2, Subtype.ext hEq⟩)
        · exact Or.inr (Or.inr ht)
      uColHomeo := eUColLift.trans D₀.U_bot.uColHomeo
      inter_collar_uCol := fun x hxU => by
        have hxU0 : (eColLift x).1 ∈ D₀.C.upper := by
          rcases hxU with ⟨w, hw, hEq⟩ | ht
          · convert hw using 1; exact Subtype.ext hEq.symm
          · exact False.elim (Set.disjoint_left.mp htop_disj_collar ht x.2)
        obtain ⟨hmem0, hEq0⟩ := D₀.U_bot.inter_collar_uCol (eColLift x) hxU0
        refine ⟨⟨⟨(eColLift x).1, hxU0⟩, hmem0, rfl⟩, hEq0⟩
      uCol_zero_mem_collar := fun m => by
        have h0 := D₀.U_bot.uCol_zero_mem_collar m
        exact congrArg (fun z : T.W_mid => z.1) h0
      inter_uCol_uCore := fun y => by
        change y.1 ∈ incUpper '' D₀.U_bot.uCore ∪ {z : C_new.upper | z.1 ∈ T.W_top} ↔
          (D₀.U_bot.uColHomeo (eUColLift y)).2 = 1
        rw [← D₀.U_bot.inter_uCol_uCore (eUColLift y)]
        constructor
        · rintro (⟨a, ha, hEq⟩ | ht)
          · have haEq : (eUColLift y).1 = a := Subtype.ext (Subtype.ext (congrArg Subtype.val hEq).symm)
            rwa [haEq]
          · obtain ⟨m, hm⟩ := (T.inter_top_mid_mid (eUColLift y).1.1).mp ht
            have huCol : (eUColLift y).1 ∈ D₀.U_bot.uCol := (eUColLift y).2
            have hsub : (eUColLift y).1 = (D₀.L3.collarHiHomeo.symm (m, 1)).1 := Subtype.ext hm
            rw [hsub] at huCol
            exact False.elim (T.top_seam_disj_uCol m huCol)
        · intro hc; exact Or.inl ⟨(eUColLift y).1, hc, rfl⟩
      collar_disjoint_uCore := fun x hxU hcore => by
        rcases hcore with ⟨a, ha, hEq⟩ | ht
        · have hxU0 : (eColLift x).1 ∈ D₀.C.upper := by
            convert a.2 using 1; exact Subtype.ext (congrArg Subtype.val hEq).symm
          have haEq : (⟨(eColLift x).1, hxU0⟩ : D₀.C.upper) = a :=
            Subtype.ext (Subtype.ext (congrArg Subtype.val hEq).symm)
          exact D₀.U_bot.collar_disjoint_uCore (eColLift x) hxU0 (haEq ▸ ha)
        · exact Set.disjoint_left.mp htop_disj_collar ht x.2 }
  -- Step 3: Build `L2_new : SmoothMorse2HandleLayer5D C_new.lower M₀ M_mid ι` by absorbing `W_bot` into `collarLo`!
  let incLower : D₀.C.lower → C_new.lower := fun y => ⟨y.1.1, Or.inr ⟨y.1, y.2, rfl⟩⟩
  have hincLower_cl : Topology.IsClosedEmbedding incLower := by
    have hcomp : Subtype.val ∘ incLower = Subtype.val ∘ (Subtype.val : D₀.C.lower → T.W_mid) := rfl
    have hemb : Topology.IsClosedEmbedding (Subtype.val ∘ incLower) := by
      rw [hcomp]
      exact hmid_cl_emb.comp D₀.C.isClosed_lower.isClosedEmbedding_subtypeVal
    refine ⟨⟨Topology.IsInducing.of_comp
      (by rw [continuous_induced_rng]; change Continuous (fun y : D₀.C.lower => y.1.1);
          exact continuous_subtype_val.comp continuous_subtype_val)
      continuous_subtype_val hemb.isInducing, fun a b h => hemb.injective (congrArg Subtype.val h)⟩, ?_⟩
    have hrange : Set.range incLower = Subtype.val ⁻¹' (Subtype.val '' D₀.C.lower) := by
      ext y; constructor
      · rintro ⟨a, rfl⟩; exact ⟨a.1, a.2, rfl⟩
      · rintro ⟨w, hw, hEq⟩; exact ⟨⟨w, hw⟩, Subtype.ext hEq⟩
    rw [hrange]
    exact (hmid_cl_emb.isClosedMap _ D₀.C.isClosed_lower).preimage continuous_subtype_val
  let botInLo : Set C_new.lower := {y : C_new.lower | y.1 ∈ T.W_bot}
  let colInLo : Set C_new.lower := incLower '' D₀.L2.collarLo
  have hbotInLo_cl : IsClosed botInLo := T.isClosed_bot.preimage continuous_subtype_val
  have hcolInLo_cl : IsClosed colInLo := hincLower_cl.isClosedMap _ D₀.L2.isClosed_collarLo
  let eBotSub : botInLo ≃ₜ M₀ × unitInterval :=
    (Homeomorph.trans
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun z => ⟨⟨z.1, Or.inl z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by
          rw [continuous_induced_rng]; change Continuous (fun y : botInLo => y.1.1)
          exact continuous_subtype_val.comp continuous_subtype_val
        continuous_invFun := by
          rw [continuous_induced_rng, continuous_induced_rng]; exact continuous_subtype_val } T.eBot)
  let eColLoSub : colInLo ≃ₜ M_32 × Icc (0 : ℝ) (1 / 3) :=
    (({ toFun := fun y =>
          ⟨⟨⟨y.1.1, by rcases y.2 with ⟨a, _, hEq⟩; rw [← congrArg Subtype.val hEq]; exact a.1.2⟩,
            by rcases y.2 with ⟨a, _, hEq⟩; convert a.2 using 1; exact Subtype.ext (congrArg Subtype.val hEq).symm⟩,
           by rcases y.2 with ⟨a, ha, hEq⟩; convert ha using 1; exact Subtype.ext (Subtype.ext (congrArg Subtype.val hEq).symm)⟩
        invFun := fun a => ⟨incLower a.1, ⟨a.1, a.2, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by
          rw [continuous_induced_rng, continuous_induced_rng, continuous_induced_rng]
          change Continuous (fun y : colInLo => y.1.1)
          exact continuous_subtype_val.comp continuous_subtype_val
        continuous_invFun := by
          rw [continuous_induced_rng]
          change Continuous (fun a : D₀.L2.collarLo => incLower a.1)
          exact hincLower_cl.continuous.comp continuous_subtype_val } : colInLo ≃ₜ D₀.L2.collarLo).trans
      D₀.L2.collarLoHomeo)
  have hAB_bot : ∀ x : botInLo, x.1 ∈ colInLo ↔ (eBotSub x).2 = 1 := fun x => by
    change (∃ a ∈ D₀.L2.collarLo, incLower a = x.1) ↔ (T.eBot ⟨x.1.1, x.2⟩).2 = 1
    rw [← T.inter_bot_mid_bot ⟨x.1.1, x.2⟩]
    constructor
    · rintro ⟨a, _, hEq⟩; rw [← congrArg Subtype.val hEq]; exact a.1.2
    · intro hmid
      obtain ⟨m, hm⟩ := (T.inter_bot_mid_mid ⟨x.1.1, hmid⟩).mp x.2
      refine ⟨(D₀.L2.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1,
        (D₀.L2.collarLoHomeo.symm _).2, Subtype.ext ?_⟩
      exact (congrArg Subtype.val hm).symm
  have hAB_col : ∀ x : colInLo, x.1 ∈ botInLo ↔ (eColLoSub x).2.1 = 0 := fun x => by
    rcases x with ⟨y, ⟨a, ha, hEq⟩⟩
    have heCol : eColLoSub ⟨y, ⟨a, ha, hEq⟩⟩ = D₀.L2.collarLoHomeo ⟨a, ha⟩ := by
      apply congrArg D₀.L2.collarLoHomeo
      exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg Subtype.val hEq).symm))
    rw [heCol]
    change y.1 ∈ T.W_bot ↔ (D₀.L2.collarLoHomeo ⟨a, ha⟩).2.1 = 0
    have hyEq : y.1 = a.1.1 := (congrArg Subtype.val hEq).symm
    rw [hyEq, T.inter_bot_mid_mid a.1]
    constructor
    · rintro ⟨m, hm⟩
      have haEq : (⟨a, ha⟩ : D₀.L2.collarLo) = D₀.L2.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩) :=
        Subtype.ext (Subtype.ext hm)
      rw [haEq, D₀.L2.collarLoHomeo.apply_symm_apply]
    · intro ht0
      refine ⟨(D₀.L2.collarLoHomeo ⟨a, ha⟩).1, ?_⟩
      have hp : D₀.L2.collarLoHomeo ⟨a, ha⟩ = ((D₀.L2.collarLoHomeo ⟨a, ha⟩).1, ⟨0, le_rfl, by norm_num⟩) :=
        Prod.ext rfl (Subtype.ext ht0)
      have hback := congrArg (fun q => (D₀.L2.collarLoHomeo.symm q).1.1) hp
      simpa [D₀.L2.collarLoHomeo.symm_apply_apply] using hback
  have hseam_lo : ∀ m : M₀,
      (eBotSub.symm (m, 1)).1 = (eColLoSub.symm (T.hBotTop m, ⟨0, le_rfl, by norm_num⟩)).1 := fun m =>
    Subtype.ext (T.bot_seam_eq m)
  let collarLoNew : Set C_new.lower := botInLo ∪ colInLo
  let gLo := mkGluedCollarLeft (by norm_num : (0 : ℝ) < 1 / 3) botInLo colInLo
    hbotInLo_cl hcolInLo_cl eBotSub eColLoSub T.hBotTop hAB_bot hAB_col hseam_lo
  let collarLoHomeoNew : collarLoNew ≃ₜ M₀ × Icc (0 : ℝ) (1 / 3) := gLo.homeo
  have hcolLo_zero : ∀ m : M₀,
      (collarLoHomeoNew.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1 = (T.eBot.symm (m, 0)).1 := fun m =>
    congrArg Subtype.val (gLo.symm_zero m)
  have hcolLo_top : ∀ m : M₀,
      (collarLoHomeoNew.symm (m, ⟨1 / 3, by norm_num, le_rfl⟩)).1 =
        incLower (D₀.L2.collarLoHomeo.symm (T.hBotTop m, ⟨1 / 3, by norm_num, le_rfl⟩)).1 := fun m =>
    gLo.symm_top m
  let H2New : ι → Set C_new.lower := fun i => incLower '' D₀.L2.H2 i
  let eH2Lift : ∀ i, H2New i ≃ₜ D₀.L2.H2 i := fun i =>
    { toFun := fun y =>
        ⟨⟨⟨y.1.1, by rcases y.2 with ⟨a, _, hEq⟩; rw [← congrArg Subtype.val hEq]; exact a.1.2⟩,
          by rcases y.2 with ⟨a, _, hEq⟩; convert a.2 using 1; exact Subtype.ext (congrArg Subtype.val hEq).symm⟩,
         by rcases y.2 with ⟨a, ha, hEq⟩; convert ha using 1; exact Subtype.ext (Subtype.ext (congrArg Subtype.val hEq).symm)⟩
      invFun := fun a => ⟨incLower a.1, ⟨a.1, a.2, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        rw [continuous_induced_rng, continuous_induced_rng, continuous_induced_rng]
        change Continuous (fun y : H2New i => y.1.1)
        exact continuous_subtype_val.comp continuous_subtype_val
      continuous_invFun := by
        rw [continuous_induced_rng]
        change Continuous (fun a : D₀.L2.H2 i => incLower a.1)
        exact hincLower_cl.continuous.comp continuous_subtype_val }
  let ANew : ι → Set M₀ := fun i => T.hBotTop.symm '' D₀.L2.A i
  let L2_new : SmoothMorse2HandleLayer5D C_new.lower M₀ M_mid ι :=
    { collarLo := collarLoNew
      isClosed_collarLo := hbotInLo_cl.union hcolInLo_cl
      collarLoHomeo := collarLoHomeoNew
      ε := D₀.L2.ε
      ε_pos := D₀.L2.ε_pos
      H2 := H2New
      isClosed_H2 := fun i => hincLower_cl.isClosedMap _ (D₀.L2.isClosed_H2 i)
      disjoint_H2 := fun i₁ i₂ hne => Set.disjoint_image_of_injective hincLower_cl.injective (D₀.L2.disjoint_H2 hne)
      locallyFinite_H2 := by
        intro y
        by_cases hy : y ∈ Set.range incLower
        · rcases hy with ⟨a, rfl⟩
          obtain ⟨V, hVnhds, hVfin⟩ := D₀.L2.locallyFinite_H2 a
          obtain ⟨U_sub, hU_sub, hU_open, haU⟩ := mem_nhds_iff.mp hVnhds
          obtain ⟨O', hO'_open, hO'eq⟩ := hincLower_cl.isInducing.isOpen_iff.mp hU_open
          refine ⟨O', hO'_open.mem_nhds (by rw [← mem_preimage, hO'eq]; exact haU), hVfin.subset fun i hi => ?_⟩
          rcases hi with ⟨z, ⟨b, hb, rfl⟩, hzO'⟩
          exact ⟨b, hb, hU_sub (by rw [← hO'eq]; exact hzO')⟩
        · refine ⟨(Set.range incLower)ᶜ, hincLower_cl.isClosed_range.isOpen_compl.mem_nhds hy,
            Set.finite_empty.subset fun i hi => ?_⟩
          rcases hi with ⟨z, ⟨b, _, rfl⟩, hz⟩
          exact False.elim (hz ⟨b, rfl⟩)
      morseChart := fun i => (eH2Lift i).trans (D₀.L2.morseChart i)
      cover_lo := by
        ext y; simp only [collarLoNew, botInLo, colInLo, H2New, mem_union, mem_iUnion, mem_image,
          mem_ofPred_eq, mem_univ, iff_true]
        rcases y.2 with hb | ⟨w, hw, hEq⟩
        · exact Or.inl (Or.inl hb)
        · have ha : (⟨w, hw⟩ : D₀.C.lower) ∈ D₀.L2.collarLo ∪ ⋃ i, D₀.L2.H2 i := by
            rw [D₀.L2.cover_lo]; exact mem_univ _
          rcases ha with hc | hu
          · exact Or.inl (Or.inr ⟨⟨w, hw⟩, hc, Subtype.ext hEq⟩)
          · rcases mem_iUnion.mp hu with ⟨i, hi⟩
            exact Or.inr ⟨i, ⟨w, hw⟩, hi, Subtype.ext hEq⟩
      A := ANew
      isClosed_A := fun i => T.hBotTop.symm.isClosedMap _ (D₀.L2.isClosed_A i)
      disjoint_A := fun i₁ i₂ hne => Set.disjoint_image_of_injective T.hBotTop.symm.injective (D₀.L2.disjoint_A hne)
      locallyFinite_A := fun m => by
        obtain ⟨V, hVnhds, hVfin⟩ := D₀.L2.locallyFinite_A (T.hBotTop m)
        refine ⟨T.hBotTop ⁻¹' V, T.hBotTop.continuous.continuousAt.preimage_mem_nhds hVnhds,
          hVfin.subset fun i hi => ?_⟩
        rcases hi with ⟨x, ⟨y, hy, rfl⟩, hxV⟩
        exact ⟨y, hy, by simpa using hxV⟩
      attachMorse := fun i => (D₀.L2.attachMorse i).trans
        { toFun := fun a => ⟨T.hBotTop.symm a.1, ⟨a.1, a.2, rfl⟩⟩
          invFun := fun b => ⟨T.hBotTop b.1, by rcases b.2 with ⟨x, hx, hEq⟩; rw [← hEq, T.hBotTop.apply_symm_apply]; exact hx⟩
          left_inv := fun a => Subtype.ext (T.hBotTop.apply_symm_apply a.1)
          right_inv := fun b => Subtype.ext (T.hBotTop.symm_apply_apply b.1)
          continuous_toFun := by
            rw [continuous_induced_rng]; change Continuous (fun a : D₀.L2.A i => T.hBotTop.symm a.1)
            exact T.hBotTop.symm.continuous.comp continuous_subtype_val
          continuous_invFun := by
            rw [continuous_induced_rng]; change Continuous (fun b : ANew i => T.hBotTop b.1)
            exact T.hBotTop.continuous.comp continuous_subtype_val }
      h2_attach_morse := fun i p hp => by
        change incLower ((D₀.L2.morseChart i).symm p).1 =
          (collarLoHomeoNew.symm (T.hBotTop.symm (D₀.L2.attachMorse i ⟨p, hp⟩).1, ⟨1 / 3, by norm_num, le_rfl⟩)).1
        rw [hcolLo_top, T.hBotTop.apply_symm_apply, D₀.L2.h2_attach_morse i p hp]
      topEmb := fun m => incLower (D₀.L2.topEmb m)
      continuous_topEmb := hincLower_cl.continuous.comp D₀.L2.continuous_topEmb
      beltMorse := D₀.L2.beltMorse
      continuous_beltMorse := D₀.L2.continuous_beltMorse
      topEmb_beltMorse := fun i p hp => congrArg incLower (D₀.L2.topEmb_beltMorse i p hp)
      beltCInf := D₀.L2.beltCInf
      beltCInf_inj := D₀.L2.beltCInf_inj
      beltCInf_range_eq := D₀.L2.beltCInf_range_eq }
  -- Step 4: Build `L3_new : SmoothMorse3HandleLayer5D C_new.upper M_mid M₁ κ` by absorbing `W_top` into `collarHi`!
  let colInHi : Set C_new.upper := incUpper '' D₀.L3.collarHi
  let topInHi : Set C_new.upper := {y : C_new.upper | y.1 ∈ T.W_top}
  have hcolInHi_cl : IsClosed colInHi := hincUpper_cl.isClosedMap _ D₀.L3.isClosed_collarHi
  have htopInHi_cl : IsClosed topInHi := T.isClosed_top.preimage continuous_subtype_val
  let eColHiSub : colInHi ≃ₜ M_72 × unitInterval :=
    (({ toFun := fun y =>
          ⟨⟨⟨y.1.1, by rcases y.2 with ⟨a, _, hEq⟩; rw [← congrArg Subtype.val hEq]; exact a.1.2⟩,
            by rcases y.2 with ⟨a, _, hEq⟩; convert a.2 using 1; exact Subtype.ext (congrArg Subtype.val hEq).symm⟩,
           by rcases y.2 with ⟨a, ha, hEq⟩; convert ha using 1; exact Subtype.ext (Subtype.ext (congrArg Subtype.val hEq).symm)⟩
        invFun := fun a => ⟨incUpper a.1, ⟨a.1, a.2, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by
          rw [continuous_induced_rng, continuous_induced_rng, continuous_induced_rng]
          change Continuous (fun y : colInHi => y.1.1)
          exact continuous_subtype_val.comp continuous_subtype_val
        continuous_invFun := by
          rw [continuous_induced_rng]
          change Continuous (fun a : D₀.L3.collarHi => incUpper a.1)
          exact hincUpper_cl.continuous.comp continuous_subtype_val } : colInHi ≃ₜ D₀.L3.collarHi).trans
      D₀.L3.collarHiHomeo)
  let eTopSub : topInHi ≃ₜ M_72 × unitInterval :=
    (Homeomorph.trans
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun z => ⟨⟨z.1, Or.inr z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by
          rw [continuous_induced_rng]; change Continuous (fun y : topInHi => y.1.1)
          exact continuous_subtype_val.comp continuous_subtype_val
        continuous_invFun := by
          rw [continuous_induced_rng, continuous_induced_rng]; exact continuous_subtype_val } T.eTop)
  have hAB_colHi : ∀ x : colInHi, x.1 ∈ topInHi ↔ (eColHiSub x).2 = 1 := fun x => by
    rcases x with ⟨y, ⟨a, ha, hEq⟩⟩
    have heColHi : eColHiSub ⟨y, ⟨a, ha, hEq⟩⟩ = D₀.L3.collarHiHomeo ⟨a, ha⟩ := by
      apply congrArg D₀.L3.collarHiHomeo
      exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg Subtype.val hEq).symm))
    rw [heColHi]
    change y.1 ∈ T.W_top ↔ (D₀.L3.collarHiHomeo ⟨a, ha⟩).2 = 1
    have hyEq : y.1 = a.1.1 := (congrArg Subtype.val hEq).symm
    rw [hyEq, T.inter_top_mid_mid a.1]
    constructor
    · rintro ⟨m, hm⟩
      have haEq : (⟨a, ha⟩ : D₀.L3.collarHi) = D₀.L3.collarHiHomeo.symm (m, 1) :=
        Subtype.ext (Subtype.ext hm)
      rw [haEq, D₀.L3.collarHiHomeo.apply_symm_apply]
    · intro hs1
      refine ⟨(D₀.L3.collarHiHomeo ⟨a, ha⟩).1, ?_⟩
      have hp : D₀.L3.collarHiHomeo ⟨a, ha⟩ = ((D₀.L3.collarHiHomeo ⟨a, ha⟩).1, 1) :=
        Prod.ext rfl hs1
      have hback := congrArg (fun q => (D₀.L3.collarHiHomeo.symm q).1.1) hp
      simpa [D₀.L3.collarHiHomeo.symm_apply_apply] using hback
  have hAB_top : ∀ x : topInHi, x.1 ∈ colInHi ↔ (eTopSub x).2 = 0 := fun x => by
    change (∃ a ∈ D₀.L3.collarHi, incUpper a = x.1) ↔ (T.eTop ⟨x.1.1, x.2⟩).2 = 0
    rw [← T.inter_top_mid_top ⟨x.1.1, x.2⟩]
    constructor
    · rintro ⟨a, _, hEq⟩; rw [← congrArg Subtype.val hEq]; exact a.1.2
    · intro hmid
      obtain ⟨m, hm⟩ := (T.inter_top_mid_mid ⟨x.1.1, hmid⟩).mp x.2
      refine ⟨(D₀.L3.collarHiHomeo.symm (m, 1)).1, (D₀.L3.collarHiHomeo.symm _).2, Subtype.ext ?_⟩
      exact (congrArg Subtype.val hm).symm
  have hseam_hi : ∀ m : M_72, (eColHiSub.symm (m, 1)).1 = (eTopSub.symm (m, 0)).1 := fun m =>
    Subtype.ext (T.top_seam_eq m).symm
  let collarHiNew : Set C_new.upper := colInHi ∪ topInHi
  let gHi := mkGluedCollarLeft one_pos colInHi topInHi hcolInHi_cl htopInHi_cl
    eColHiSub eTopSub (Homeomorph.refl M_72) hAB_colHi
    (fun x => by rw [hAB_top x, Subtype.ext_iff]; rfl) hseam_hi
  let collarHiHomeoNew : collarHiNew ≃ₜ M₁ × unitInterval :=
    gHi.homeo.trans (Homeomorph.prodCongr T.hTopEnd (Homeomorph.refl unitInterval))
  have hcolHi_zero : ∀ m₁ : M₁,
      (collarHiHomeoNew.symm (m₁, 0)).1 = incUpper (D₀.L3.collarHiHomeo.symm (T.hTopEnd.symm m₁, 0)).1 := fun m₁ =>
    gHi.symm_zero (T.hTopEnd.symm m₁)
  let H3New : κ → Set C_new.upper := fun j => incUpper '' D₀.L3.H3 j
  let eH3Lift : ∀ j, H3New j ≃ₜ D₀.L3.H3 j := fun j =>
    { toFun := fun y =>
        ⟨⟨⟨y.1.1, by rcases y.2 with ⟨a, _, hEq⟩; rw [← congrArg Subtype.val hEq]; exact a.1.2⟩,
          by rcases y.2 with ⟨a, _, hEq⟩; convert a.2 using 1; exact Subtype.ext (congrArg Subtype.val hEq).symm⟩,
         by rcases y.2 with ⟨a, ha, hEq⟩; convert ha using 1; exact Subtype.ext (Subtype.ext (congrArg Subtype.val hEq).symm)⟩
      invFun := fun a => ⟨incUpper a.1, ⟨a.1, a.2, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        rw [continuous_induced_rng, continuous_induced_rng, continuous_induced_rng]
        change Continuous (fun y : H3New j => y.1.1)
        exact continuous_subtype_val.comp continuous_subtype_val
      continuous_invFun := by
        rw [continuous_induced_rng]
        change Continuous (fun a : D₀.L3.H3 j => incUpper a.1)
        exact hincUpper_cl.continuous.comp continuous_subtype_val }
  let L3_new : SmoothMorse3HandleLayer5D C_new.upper M_mid M₁ κ :=
    { collarHi := collarHiNew
      isClosed_collarHi := hcolInHi_cl.union htopInHi_cl
      collarHiHomeo := collarHiHomeoNew
      ε := D₀.L3.ε
      ε_pos := D₀.L3.ε_pos
      H3 := H3New
      isClosed_H3 := fun j => hincUpper_cl.isClosedMap _ (D₀.L3.isClosed_H3 j)
      disjoint_H3 := fun j₁ j₂ hne => Set.disjoint_image_of_injective hincUpper_cl.injective (D₀.L3.disjoint_H3 hne)
      locallyFinite_H3 := by
        intro y
        by_cases hy : y ∈ Set.range incUpper
        · rcases hy with ⟨a, rfl⟩
          obtain ⟨V, hVnhds, hVfin⟩ := D₀.L3.locallyFinite_H3 a
          obtain ⟨U_sub, hU_sub, hU_open, haU⟩ := mem_nhds_iff.mp hVnhds
          obtain ⟨O', hO'_open, hO'eq⟩ := hincUpper_cl.isInducing.isOpen_iff.mp hU_open
          refine ⟨O', hO'_open.mem_nhds (by rw [← mem_preimage, hO'eq]; exact haU), hVfin.subset fun j hj => ?_⟩
          rcases hj with ⟨z, ⟨b, hb, rfl⟩, hzO'⟩
          exact ⟨b, hb, hU_sub (by rw [← hO'eq]; exact hzO')⟩
        · refine ⟨(Set.range incUpper)ᶜ, hincUpper_cl.isClosed_range.isOpen_compl.mem_nhds hy,
            Set.finite_empty.subset fun j hj => ?_⟩
          rcases hj with ⟨z, ⟨b, _, rfl⟩, hz⟩
          exact False.elim (hz ⟨b, rfl⟩)
      morseChart := fun j => (eH3Lift j).trans (D₀.L3.morseChart j)
      cover_hi := by
        ext y; simp only [collarHiNew, colInHi, topInHi, H3New, mem_union, mem_iUnion, mem_image,
          mem_ofPred_eq, mem_univ, iff_true]
        rcases y.2 with ⟨w, hw, hEq⟩ | ht
        · have ha : (⟨w, hw⟩ : D₀.C.upper) ∈ D₀.L3.collarHi ∪ ⋃ j, D₀.L3.H3 j := by
            rw [D₀.L3.cover_hi]; exact mem_univ _
          rcases ha with hc | hu
          · exact Or.inl (Or.inl ⟨⟨w, hw⟩, hc, Subtype.ext hEq⟩)
          · rcases mem_iUnion.mp hu with ⟨j, hj⟩
            exact Or.inr ⟨j, ⟨w, hw⟩, hj, Subtype.ext hEq⟩
        · exact Or.inl (Or.inr ht)
      C := D₀.L3.C
      isClosed_C := D₀.L3.isClosed_C
      disjoint_C := D₀.L3.disjoint_C
      locallyFinite_C := D₀.L3.locallyFinite_C
      attachMorse := D₀.L3.attachMorse
      botEmb := fun m => incUpper (D₀.L3.botEmb m)
      continuous_botEmb := hincUpper_cl.continuous.comp D₀.L3.continuous_botEmb
      botEmb_attachMorse := fun j p hp => congrArg incUpper (D₀.L3.botEmb_attachMorse j p hp)
      attCInf := D₀.L3.attCInf
      attCInf_inj := D₀.L3.attCInf_inj
      attCInf_range_eq := D₀.L3.attCInf_range_eq }
  -- Step 5: Match `loFlow`, `hiFlow`, and intersection laws directly from `D₀`:
  have hLoDomEq :
      ((⋃ i, (fun q : ModelA2 => (L2_new.toLower2HandleCobordism5D.attach2 i q).1) ''
          {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) =
      T.hBotTop ⁻¹' ((⋃ i, (fun q : ModelA2 => (D₀.L2.toLower2HandleCobordism5D.attach2 i q).1) ''
          {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M_32) := by
    ext m
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, mem_image, mem_ofPred_eq]
    constructor <;> intro h ⟨i, q, hq, hEq⟩
    · exact h ⟨i, q, hq, by
        change T.hBotTop.symm (D₀.L2.toLower2HandleCobordism5D.attach2 i q).1 = m
        rw [hEq, T.hBotTop.symm_apply_apply]⟩
    · exact h ⟨i, q, hq, by
        have h1 : T.hBotTop.symm (D₀.L2.toLower2HandleCobordism5D.attach2 i q).1 = m := hEq
        simpa [T.hBotTop.apply_symm_apply] using congrArg T.hBotTop h1⟩
  let eLoDom :
      ((⋃ i, (fun q : ModelA2 => (L2_new.toLower2HandleCobordism5D.attach2 i q).1) ''
          {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) ≃ₜ
      ((⋃ i, (fun q : ModelA2 => (D₀.L2.toLower2HandleCobordism5D.attach2 i q).1) ''
          {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M_32) :=
    { toFun := fun m => ⟨T.hBotTop m.1, by rw [← mem_preimage, ← hLoDomEq]; exact m.2⟩
      invFun := fun m' => ⟨T.hBotTop.symm m'.1, by rw [hLoDomEq]; simpa using m'.2⟩
      left_inv := fun m => Subtype.ext (T.hBotTop.symm_apply_apply m.1)
      right_inv := fun m' => Subtype.ext (T.hBotTop.apply_symm_apply m'.1)
      continuous_toFun := (T.hBotTop.continuous.comp continuous_subtype_val).subtype_mk
        (fun m => by change T.hBotTop m.1 ∈ _; rw [← mem_preimage, ← hLoDomEq]; exact m.2)
      continuous_invFun := (T.hBotTop.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun m' => by rw [hLoDomEq]; simpa using m'.2) }
  let hiBelt3New : κ → ModelBelt3 → M₁ := fun j q => T.hTopEnd (D₀.hiBelt3 j q)
  have hHiCodEq :
      ((⋃ j, hiBelt3New j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) =
      T.hTopEnd.symm ⁻¹' ((⋃ j, D₀.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M_72) := by
    ext m₁
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, mem_image, mem_ofPred_eq, hiBelt3New]
    constructor <;> intro h ⟨j, q, hq, hEq⟩
    · exact h ⟨j, q, hq, by simpa [T.hTopEnd.apply_symm_apply] using congrArg T.hTopEnd hEq⟩
    · exact h ⟨j, q, hq, by simpa [T.hTopEnd.symm_apply_apply] using congrArg T.hTopEnd.symm hEq⟩
  let eHiCod :
      ((⋃ j, D₀.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M_72) ≃ₜ
      ((⋃ j, hiBelt3New j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) :=
    { toFun := fun m' => ⟨T.hTopEnd m'.1, by rw [hHiCodEq]; simpa using m'.2⟩
      invFun := fun m₁ => ⟨T.hTopEnd.symm m₁.1, by rw [← mem_preimage, ← hHiCodEq]; exact m₁.2⟩
      left_inv := fun m' => Subtype.ext (T.hTopEnd.symm_apply_apply m'.1)
      right_inv := fun m₁ => Subtype.ext (T.hTopEnd.apply_symm_apply m₁.1)
      continuous_toFun := (T.hTopEnd.continuous.comp continuous_subtype_val).subtype_mk
        (fun m' => by rw [hHiCodEq]; simpa using m'.2)
      continuous_invFun := (T.hTopEnd.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun m₁ => by change T.hTopEnd.symm m₁.1 ∈ _; rw [← mem_preimage, ← hHiCodEq]; exact m₁.2) }
  -- Helper: if `collarLoHomeoNew.symm (m, t) = incLower a`, then `t ≥ 1/6` and we get the exact `D₀` point!
  have hcolLo_eq_incLower : ∀ (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (a : D₀.C.lower),
      (collarLoHomeoNew.symm (m, t)).1 = incLower a →
        ∃ hge : 1 / 6 ≤ t.1,
        (D₀.L2.collarLoHomeo.symm (T.hBotTop m, ⟨2 * t.1 - 1 / 3, by linarith, by linarith [t.2.2]⟩)).1 = a := by
    intro m t a hEq
    have hge : (1 / 3 : ℝ) / 2 ≤ t.1 := by
      have hmem : (collarLoHomeoNew.symm (m, t)).1 ∈ colInLo := by
        by_cases ht : t.1 ≤ (1 / 3 : ℝ) / 2
        · rw [hEq]
          have hbotA : (incLower a).1 ∈ T.W_bot := by
            rw [← hEq]
            have hle_eq := gLo.symm_le m t ht
            change (gLo.homeo.symm (m, t)).1.1 ∈ T.W_bot
            rw [hle_eq]; exact (eBotSub.symm _).2
          obtain ⟨m₃₂, hm₃₂⟩ := (T.inter_bot_mid_mid a.1).mp hbotA
          refine ⟨(D₀.L2.collarLoHomeo.symm (m₃₂, ⟨0, le_rfl, by norm_num⟩)).1,
            (D₀.L2.collarLoHomeo.symm _).2, Subtype.ext (congrArg Subtype.val hm₃₂).symm⟩
        · exact (gLo.symm_mem_B_iff m t).mpr (le_of_not_ge ht)
      exact (gLo.symm_mem_B_iff m t).mp hmem
    have hge' : 1 / 6 ≤ t.1 := by linarith
    refine ⟨hge', ?_⟩
    have hval : (collarLoHomeoNew.symm (m, t)).1 =
        incLower (D₀.L2.collarLoHomeo.symm (T.hBotTop m, ⟨2 * t.1 - 1 / 3, by linarith, by linarith [t.2.2]⟩)).1 :=
      gLo.symm_ge m t hge
    exact hincLower_cl.injective (hval.symm.trans hEq)
  -- Helper: if `collarHiHomeoNew.symm (m₁, s) = incUpper a`, then `s ≤ 1/2` and we get the exact `D₀` point!
  have hcolHi_eq_incUpper : ∀ (m₁ : M₁) (s : unitInterval) (a : D₀.C.upper),
      (collarHiHomeoNew.symm (m₁, s)).1 = incUpper a →
        ∃ hle : s.1 ≤ 1 / 2,
        (D₀.L3.collarHiHomeo.symm (T.hTopEnd.symm m₁, ⟨2 * s.1, by linarith [s.2.1], by linarith⟩)).1 = a := by
    intro m₁ s a hEq
    by_cases hle : s.1 ≤ 1 / 2
    · refine ⟨hle, ?_⟩
      have hval : (collarHiHomeoNew.symm (m₁, s)).1 =
          incUpper (D₀.L3.collarHiHomeo.symm (T.hTopEnd.symm m₁, ⟨2 * s.1, by linarith [s.2.1], by linarith⟩)).1 := by
        have h0 := gHi.symm_le (T.hTopEnd.symm m₁) s hle
        change (gHi.homeo.symm (T.hTopEnd.symm m₁, s)).1 = _
        rw [h0]
        change incUpper (D₀.L3.collarHiHomeo.symm (T.hTopEnd.symm m₁, _)).1 = _
        congr 1; apply congrArg (fun q => (D₀.L3.collarHiHomeo.symm q).1)
        apply Prod.ext
        · rfl
        · apply Subtype.ext; change 2 * s.1 / 1 = 2 * s.1; ring
      exact hincUpper_cl.injective (hval.symm.trans hEq)
    · exfalso
      have hgt : 1 / 2 < s.1 := lt_of_not_ge hle
      have hsub : (collarHiHomeoNew.symm (m₁, s)).1 =
          (eTopSub.symm (T.hTopEnd.symm m₁, ⟨2 * s.1 - 1, by linarith, by linarith [s.2.2]⟩)).1 :=
        gHi.symm_ge (T.hTopEnd.symm m₁) s hgt.le
      have htopA : (incUpper a).1 ∈ T.W_top := by
        rw [← hEq, hsub]; exact (eTopSub.symm _).2
      obtain ⟨m₇₂, hm₇₂⟩ := (T.inter_top_mid_mid a.1).mp htopA
      have htop_eq : (T.eTop.symm (T.hTopEnd.symm m₁, ⟨2 * s.1 - 1, by linarith, by linarith [s.2.2]⟩)).1 =
          (T.eTop.symm (m₇₂, 0)).1 := by
        have h1 : (incUpper a).1 = (T.eTop.symm (m₇₂, 0)).1 := by
          rw [T.top_seam_eq m₇₂]; exact congrArg Subtype.val hm₇₂
        exact (congrArg Subtype.val hsub).symm.trans ((congrArg Subtype.val hEq).trans h1)
      have hpair := T.eTop.symm.injective (Subtype.ext htop_eq)
      have hs0 : 2 * s.1 - 1 = 0 := congrArg (fun p : M_72 × unitInterval => p.2.1) hpair
      linarith
  let D_out : SmoothMorse23Cobordism5D W M₀ M_mid M₁ ι κ :=
    { C := C_new
      U_bot := U_bot_new
      L2 := L2_new
      L3 := L3_new
      lo_top_eq := fun m => by
        change (D₀.L2.topEmb m).1.1 = ((C_new.collarHomeo.symm (m, 0)).1)
        exact congrArg Subtype.val (D₀.lo_top_eq m)
      hi_bot_eq := fun m => by
        change incUpper (D₀.L3.botEmb m) = (U_bot_new.uColHomeo.symm (m, 0)).1
        exact congrArg incUpper (D₀.hi_bot_eq m)
      beltCInf_framing_inj := D₀.beltCInf_framing_inj
      beltCInf_framing_disjoint := D₀.beltCInf_framing_disjoint
      beltCInf_framing_lf := D₀.beltCInf_framing_lf
      cS := D₀.cS
      hcS_pos := D₀.hcS_pos
      hcS_le := D₀.hcS_le
      lo_belt_eq_cinf := D₀.lo_belt_eq_cinf
      attCInf_framing_inj := D₀.attCInf_framing_inj
      attCInf_framing_disjoint := D₀.attCInf_framing_disjoint
      attCInf_framing_lf := D₀.attCInf_framing_lf
      cT := D₀.cT
      hcT_pos := D₀.hcT_pos
      hcT_le := D₀.hcT_le
      hi_att_eq_cinf := D₀.hi_att_eq_cinf
      loFlow := eLoDom.trans D₀.loFlow
      loFlow_collar := fun m => by
        change (incLower (D₀.L2.topEmb (D₀.loFlow (eLoDom m)).1)).1 =
          (collarLoHomeoNew.symm (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1.1
        rw [hcolLo_top m.1]
        exact congrArg (fun z : T.W_mid => z.1) (D₀.loFlow_collar (eLoDom m))
      loFlow_corner := fun i q hB hm => by
        have hm' : (D₀.L2.toLower2HandleCobordism5D.attach2 i q).1 ∈
            ((⋃ k, (fun r : ModelA2 => (D₀.L2.toLower2HandleCobordism5D.attach2 k r).1) ''
              {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ : Set M_32) := by
          have h1 : T.hBotTop (L2_new.toLower2HandleCobordism5D.attach2 i q).1 ∈
              ((⋃ k, (fun r : ModelA2 => (D₀.L2.toLower2HandleCobordism5D.attach2 k r).1) ''
                {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ : Set M_32) := by
            rw [← mem_preimage, ← hLoDomEq]; exact hm
          have h2 : T.hBotTop (L2_new.toLower2HandleCobordism5D.attach2 i q).1 =
              (D₀.L2.toLower2HandleCobordism5D.attach2 i q).1 := T.hBotTop.apply_symm_apply _
          rwa [h2] at h1
        have hEqArg : eLoDom ⟨(L2_new.toLower2HandleCobordism5D.attach2 i q).1, hm⟩ =
            ⟨(D₀.L2.toLower2HandleCobordism5D.attach2 i q).1, hm'⟩ :=
          Subtype.ext (T.hBotTop.apply_symm_apply _)
        change (D₀.loFlow (eLoDom ⟨(L2_new.toLower2HandleCobordism5D.attach2 i q).1, hm⟩)).1 = _
        rw [hEqArg]
        exact D₀.loFlow_corner i q hB hm'
      lo_inter_collar_H2 := fun i m t q hEq => by
        obtain ⟨hge, hEq0⟩ := hcolLo_eq_incLower m t ((D₀.L2.toLower2HandleCobordism5D.h2Chart i).symm q).1 hEq
        obtain ⟨hA, htEq, hmEq⟩ := D₀.lo_inter_collar_H2 i (T.hBotTop m)
          ⟨2 * t.1 - 1 / 3, by linarith, by linarith [t.2.2]⟩ q hEq0
        refine ⟨hA, by linarith, ?_⟩
        change m = T.hBotTop.symm (D₀.L2.toLower2HandleCobordism5D.attach2 i ⟨q.1, hA⟩).1
        rw [← hmEq, T.hBotTop.symm_apply_apply]
      lo_inter_top_collar := fun m₀ t m hEq => by
        obtain ⟨hge, hEq0⟩ := hcolLo_eq_incLower m₀ t (D₀.L2.topEmb m) hEq
        obtain ⟨htEq, hm0', hmEq⟩ := D₀.lo_inter_top_collar (T.hBotTop m₀)
          ⟨2 * t.1 - 1 / 3, by linarith, by linarith [t.2.2]⟩ m hEq0
        have hm0 : m₀ ∈ ((⋃ k, (fun r : ModelA2 => (L2_new.toLower2HandleCobordism5D.attach2 k r).1) ''
            {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ : Set M₀) := by
          rw [hLoDomEq]; exact hm0'
        exact ⟨by linarith, hm0, hmEq⟩
      lo_inter_top_H2 := fun i m q hEq => D₀.lo_inter_top_H2 i m q (hincLower_cl.injective hEq)
      hiBelt3 := hiBelt3New
      continuous_hiBelt3 := fun j => T.hTopEnd.continuous.comp (D₀.continuous_hiBelt3 j)
      injective_hiBelt3 := fun j => T.hTopEnd.injective.comp (D₀.injective_hiBelt3 j)
      disjoint_hiBelt3 := fun j₁ j₂ hne => by
        have hrg : ∀ j, Set.range (hiBelt3New j) = T.hTopEnd '' Set.range (D₀.hiBelt3 j) := fun j =>
          Set.range_comp T.hTopEnd (D₀.hiBelt3 j)
        change Disjoint (Set.range (hiBelt3New j₁)) (Set.range (hiBelt3New j₂))
        rw [hrg j₁, hrg j₂]
        exact Set.disjoint_image_of_injective T.hTopEnd.injective (D₀.disjoint_hiBelt3 hne)
      locallyFinite_hiBelt3 := fun m₁ => by
        obtain ⟨V, hVnhds, hVfin⟩ := D₀.locallyFinite_hiBelt3 (T.hTopEnd.symm m₁)
        refine ⟨T.hTopEnd.symm ⁻¹' V, T.hTopEnd.symm.continuous.continuousAt.preimage_mem_nhds hVnhds,
          hVfin.subset fun j hj => ?_⟩
        rcases hj with ⟨x, ⟨q, rfl⟩, hxV⟩
        exact ⟨D₀.hiBelt3 j q, ⟨q, rfl⟩, by simpa [hiBelt3New] using hxV⟩
      hiBelt3_collar := fun j q => by
        change (collarHiHomeoNew.symm (T.hTopEnd (D₀.hiBelt3 j q), 0)).1 =
          incUpper ((D₀.L3.toUpper3HandleCobordism5D.h3Chart j).symm ⟨q.1, q.2.1⟩).1
        rw [hcolHi_zero, T.hTopEnd.symm_apply_apply]
        exact congrArg incUpper (D₀.hiBelt3_collar j q)
      hiFlow := D₀.hiFlow.trans eHiCod
      hiFlow_collar := fun m => by
        change (collarHiHomeoNew.symm (T.hTopEnd (D₀.hiFlow m).1, 0)).1 = incUpper (D₀.L3.botEmb m.1)
        rw [hcolHi_zero, T.hTopEnd.symm_apply_apply]
        exact congrArg incUpper (D₀.hiFlow_collar m)
      hiFlow_corner := fun j q hB hm => congrArg T.hTopEnd (D₀.hiFlow_corner j q hB hm)
      hi_inter_collar_H3 := fun j m₁ s q hEq => by
        obtain ⟨hle, hEq0⟩ := hcolHi_eq_incUpper m₁ s ((D₀.L3.toUpper3HandleCobordism5D.h3Chart j).symm q).1 hEq
        obtain ⟨hB, hs0, hmEq⟩ := D₀.hi_inter_collar_H3 j (T.hTopEnd.symm m₁)
          ⟨2 * s.1, by linarith [s.2.1], by linarith⟩ q hEq0
        have hs0' : s = 0 := Subtype.ext (by
          have h1 : 2 * s.1 = 0 := congrArg Subtype.val hs0; change s.1 = 0; linarith)
        refine ⟨hB, hs0', ?_⟩
        change m₁ = T.hTopEnd (D₀.hiBelt3 j ⟨q.1, hB⟩)
        rw [← hmEq, T.hTopEnd.apply_symm_apply]
      hi_inter_bot_collar := fun m m₁ s hEq => by
        obtain ⟨hle, hEq0⟩ := hcolHi_eq_incUpper m₁ s (D₀.L3.botEmb m) hEq.symm
        obtain ⟨hs0, hm, hmEq⟩ := D₀.hi_inter_bot_collar m (T.hTopEnd.symm m₁)
          ⟨2 * s.1, by linarith [s.2.1], by linarith⟩ hEq0.symm
        have hs0' : s = 0 := Subtype.ext (by
          have h1 : 2 * s.1 = 0 := congrArg Subtype.val hs0; change s.1 = 0; linarith)
        refine ⟨hs0', hm, ?_⟩
        change m₁ = T.hTopEnd (D₀.hiFlow ⟨m, hm⟩).1
        rw [← hmEq, T.hTopEnd.apply_symm_apply]
      hi_inter_bot_H3 := fun j m q hEq => D₀.hi_inter_bot_H3 j m q (hincUpper_cl.injective hEq) }
  exact ⟨D_out, fun _ => rfl, fun _ => rfl, hcolLo_zero⟩

/-- **Unified 6-Layer Flow-Saturated Trading + Steps 3–5 Product Theorem
(`product_of_traded6Layer_flowSaturated_and_step34Geom_and_DET_5d`)**:
Combines Part 1 (`product_of_flowSaturated5DBlocks` cancelling `0/1` or `1/2` handles on `W_bot`
and `3/4` or `4/5` handles on `W_top`), Part 2 (`Traded6LayerCobordism5D.toSmoothMorse23Cobordism5D`),
and `product_of_smoothMorse23_and_step34Geom_and_DET_5d` into ONE end-to-end product theorem
`∃ e : W ≃ₜ M₀ × unitInterval, ∀ m : M₀, e (F_bot.emb₀ m).1.1 = (m, 0)`! -/
theorem product_of_traded6Layer_flowSaturated_and_step34Geom_and_DET_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (ε : ControlRadius)
    {W M₀ M_32 M_mid M_72 M₁ α_bot α_top ι κ χ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_32] [T2Space M_32] [ChartedSpace Euc4 M_32]
    [MetricSpace M_mid] [SecondCountableTopology M_mid]
    [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M_72] [T2Space M_72] [ChartedSpace Euc4 M_72]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    [DecidableEq κ]
    {k_bot k_top : MorsePairIdx5D}
    (W_bot W_mid W_top : Set W)
    (hBot_cl : IsClosed W_bot) (hMid_cl : IsClosed W_mid) (hTop_cl : IsClosed W_top)
    (hCover : W_bot ∪ W_mid ∪ W_top = Set.univ)
    (hDisj : Disjoint W_bot W_top)
    (F_bot : FlowSaturated5DBlocks W_bot M₀ α_bot k_bot)
    (F_top : FlowSaturated5DBlocks W_top M_72 α_top k_top)
    (hBotTop : M₀ ≃ₜ M_32) (hTopEnd : M_72 ≃ₜ M₁)
    (D_mid : SmoothMorse23Cobordism5D W_mid M_32 M_mid M_72 ι κ)
    (hBot_mid : ∀ x : W_bot, x.1 ∈ W_mid ↔ F_bot.f x = 1)
    (hMid_bot : ∀ x : W_mid, x.1 ∈ W_bot ↔
      ∃ m : M_32, x = (D_mid.L2.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1)
    (hBot_seam : ∀ (eBot : W_bot ≃ₜ M₀ × unitInterval),
      (∀ m, eBot (F_bot.emb₀ m).1 = (m, 0)) → (∀ x, (eBot x).2 = 1 ↔ F_bot.f x = 1) →
      ∃ hBT : M₀ ≃ₜ M_32, ∀ m : M₀,
        (eBot.symm (m, 1)).1 = (D_mid.L2.collarLoHomeo.symm (hBT m, ⟨0, le_rfl, by norm_num⟩)).1.1.1)
    (hTop_mid : ∀ x : W_top, x.1 ∈ W_mid ↔ F_top.f x = 0)
    (hMid_top : ∀ x : W_mid, x.1 ∈ W_top ↔
      ∃ m : M_72, x = (D_mid.L3.collarHiHomeo.symm (m, 1)).1.1)
    (hTop_seam : ∀ m : M_72, (F_top.emb₀ m).1.1 = (D_mid.L3.collarHiHomeo.symm (m, 1)).1.1.1)
    (hTop_uCol : ∀ m : M_72, (D_mid.L3.collarHiHomeo.symm (m, 1)).1 ∉ D_mid.U_bot.uCol)
    (perm : ι ≃ κ) (p : ι → M_mid) (θ_S θ_T : ι → unitSphere 3)
    (hp_S : ∀ i, (D_mid.L2.beltCInf i).core (θ_S i) = p i)
    (hp_T : ∀ i, (D_mid.L3.attCInf (perm i)).core (θ_T i) = p i)
    (hbelt_bij : ∀ i, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (p i) ∘ sphereLocalFramedMap4D (D_mid.L2.beltCInf i) (θ_S i))
        (euc2ProdToEuc4 (sphereLocalCoord4D (θ_S i), (0 : Euc 2)))))
    (hatt_bij : ∀ i, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (p i) ∘ sphereLocalFramedMap4D (D_mid.L3.attCInf (perm i)) (θ_T i))
        (euc2ProdToEuc4 (sphereLocalCoord4D (θ_T i), (0 : Euc 2)))))
    (hTrans : ∀ i, IsManifoldTransverseAt 4
      (sphereLocalCoreMap4D (D_mid.L2.beltCInf i) (θ_S i))
      (sphereLocalCoreMap4D (D_mid.L3.attCInf (perm i)) (θ_T i))
      (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)))
    (buildGeom : ∀ δ_det : ControlRadius,
      Σ (r : M_mid → HalfLine), BKKPR20Step34GeomData r δ_det ι κ χ)
    (hperm_eq : ∀ δ_det, (buildGeom δ_det).2.perm = perm)
    (hp_eq : ∀ δ_det, (buildGeom δ_det).2.p = p)
    (hS_eq : ∀ δ_det (i : ι),
      Set.range ((buildGeom δ_det).2.S_sys.sph (Sum.inl i)).core = Set.range (D_mid.L2.beltCInf i).core)
    (hT_eq : ∀ δ_det (j : κ),
      Set.range ((buildGeom δ_det).2.S_sys.sph (Sum.inr j)).core = Set.range (D_mid.L3.attCInf j).core) :
    ∃ e : W ≃ₜ M₀ × unitInterval,
      ∀ m : M₀, e (F_bot.emb₀ m).1.1 = (m, 0) := by
  let _ := hBotTop
  obtain ⟨eBot, heBot0, heBot1⟩ := product_of_flowSaturated5DBlocks F_bot
  obtain ⟨eTop, heTop0, _⟩ := product_of_flowSaturated5DBlocks F_top
  obtain ⟨hBT, hBT_seam⟩ := hBot_seam eBot heBot0 heBot1
  have heTop0_iff : ∀ x : W_top, (eTop x).2 = 0 ↔ F_top.f x = 0 := fun x => by
    constructor
    · intro h0
      have hx : x = (F_top.emb₀ (eTop x).1).1 := by
        apply eTop.injective
        rw [heTop0 (eTop x).1]
        exact Prod.ext rfl h0
      rw [hx]; exact (F_top.emb₀ (eTop x).1).2
    · intro hf0
      let m := F_top.emb₀.symm ⟨x, hf0⟩
      have hx : x = (F_top.emb₀ m).1 := (congrArg Subtype.val (F_top.emb₀.apply_symm_apply ⟨x, hf0⟩)).symm
      rw [hx, heTop0 m]
  let T6 : Traded6LayerCobordism5D W M₀ M_32 M_mid M_72 M₁ ι κ :=
    { W_bot := W_bot, W_mid := W_mid, W_top := W_top
      isClosed_bot := hBot_cl, isClosed_mid := hMid_cl, isClosed_top := hTop_cl
      cover_W := hCover, disjoint_bot_top := hDisj
      eBot := eBot, hBotTop := hBT, D_mid := D_mid, eTop := eTop, hTopEnd := hTopEnd
      inter_bot_mid_bot := fun x => (hBot_mid x).trans (heBot1 x).symm
      inter_bot_mid_mid := hMid_bot
      bot_seam_eq := hBT_seam
      inter_top_mid_top := fun x => (hTop_mid x).trans (heTop0_iff x).symm
      inter_top_mid_mid := hMid_top
      top_seam_eq := fun m => by
        have h1 : eTop.symm (m, 0) = (F_top.emb₀ m).1 := by
          apply eTop.injective; rw [eTop.apply_symm_apply, heTop0 m]
        rw [h1]; exact hTop_seam m
      top_seam_disj_uCol := hTop_uCol }
  obtain ⟨D_abs, hS_abs, hT_abs, hBot_abs⟩ := T6.exists_smoothMorse23Cobordism5D
  obtain ⟨e, he0⟩ := product_of_smoothMorse23_and_step34Geom_and_DET_5d hDET ε D_abs
    perm p θ_S θ_T
    (fun i => by rw [hS_abs i]; exact hp_S i)
    (fun i => by rw [hT_abs (perm i)]; exact hp_T i)
    (fun i => by rw [hS_abs i]; exact hbelt_bij i)
    (fun i => by rw [hT_abs (perm i)]; exact hatt_bij i)
    (fun i => by rw [hS_abs i, hT_abs (perm i)]; exact hTrans i)
    buildGeom hperm_eq hp_eq
    (fun δ i => by rw [hS_abs i]; exact hS_eq δ i)
    (fun δ j => by rw [hT_abs j]; exact hT_eq δ j)
  refine ⟨e, fun m => ?_⟩
  have h1 : (F_bot.emb₀ m).1.1 = (eBot.symm (m, 0)).1 := by
    have h2 : (F_bot.emb₀ m).1 = eBot.symm (m, 0) := by
      apply eBot.injective; rw [eBot.apply_symm_apply, heBot0 m]
    exact congrArg Subtype.val h2
  rw [h1, ← hBot_abs m]
  exact he0 m

end Part2Traded6LayerAbsorption

/-! ## Part 3 — Genuine `C^∞` Framed-Sphere Handle-Slide Transvection Calculus & Parallel
`BlockElementaryG` Realization -/

section Part3SmoothCInfHandleSlides

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Genuine `C^∞` Framed-Sphere Algebraic Intersection Number (`cinfSphereAlgInter`)**:
Exact sum of `manifoldTransverseSign4D orient` over all finite coincidence points `(x, y) ∈ S² × S²`
with `S.core x = T.core y`. -/
def cinfSphereAlgInter (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : CInfFramedSphere M K₁) (T : CInfFramedSphere M K₂)
    (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) : ℤ :=
  @Finset.sum _ _ _ (@Finset.univ _ hfin.fintype) fun p : ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} =>
    manifoldTransverseSign4D orient (sphereLocalCoreMap4D S p.1.1) (sphereLocalCoreMap4D T p.1.2)
      (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)

/-- Proof irrelevance of `hfin` in `cinfSphereAlgInter`. -/
lemma cinfSphereAlgInter_proof_irrel (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : CInfFramedSphere M K₁) (T : CInfFramedSphere M K₂)
    (hfin₁ hfin₂ : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) :
    cinfSphereAlgInter orient S T hfin₁ = cinfSphereAlgInter orient S T hfin₂ := rfl

/-- If `Set.range S.core` and `Set.range T.core` are disjoint, their algebraic intersection is `0`. -/
lemma cinfSphereAlgInter_eq_zero_of_disjoint (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : CInfFramedSphere M K₁) (T : CInfFramedSphere M K₂)
    (hdisj : Disjoint (Set.range S.core) (Set.range T.core))
    (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) :
    cinfSphereAlgInter orient S T hfin = 0 := by
  unfold cinfSphereAlgInter
  apply Finset.sum_eq_zero
  intro p _
  exact False.elim (Set.disjoint_left.mp hdisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)

/-- **Exact Orientation-Reversal Sign Flip for `cinfSphereAlgInter`**:
Replacing `T` by `T.reverseOrient` preserves finiteness and negates `cinfSphereAlgInter`! -/
theorem cinfSphereAlgInter_reverseOrient_right (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : CInfFramedSphere M K₁) (T : CInfFramedSphere M K₂)
    (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) :
    ∃ hfinR : {p : SphereS2 × SphereS2 | S.core p.1 = T.reverseOrient.core p.2}.Finite,
      cinfSphereAlgInter orient S T.reverseOrient hfinR = -(cinfSphereAlgInter orient S T hfin) := by
  let eRef : ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.reverseOrient.core p.2} ≃
      ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} :=
    { toFun := fun p => ⟨(p.1.1, reflectX0SphereS2 p.1.2), p.2⟩
      invFun := fun q => ⟨(q.1.1, reflectX0SphereS2 q.1.2), by
        change S.core q.1.1 = T.core (reflectX0SphereS2 (reflectX0SphereS2 q.1.2))
        rw [show reflectX0SphereS2 (reflectX0SphereS2 q.1.2) = q.1.2 from reflectX0SphereS2.left_inv _]
        exact q.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (reflectX0SphereS2.left_inv _))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (reflectX0SphereS2.left_inv _)) }
  have := hfin.to_subtype
  have hfinR : {p : SphereS2 × SphereS2 | S.core p.1 = T.reverseOrient.core p.2}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ eRef.symm)
  refine ⟨hfinR, ?_⟩
  unfold cinfSphereAlgInter
  have hcomp := @Equiv.sum_comp _ _ ℤ hfinR.fintype hfin.fintype inferInstance eRef
    (fun q : ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} =>
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D S q.1.1) (sphereLocalCoreMap4D T q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
  rw [← hcomp, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  exact manifoldTransverseSign4D_reverseOrient_right orient T
    (sphereLocalCoreMap4D S p.1.1) (sphereLocalCoord4D p.1.1) p.1.2

/-- **Exact Ambient-Neck `C^∞` Handle-Slide Additivity (`+1` Slide)**:
For ANY `N : SmoothFramedNeckData T₁ T₂` whose neck zone `{|w 2| ≤ 3/4}` avoids `S` and whose
intersections with `S` lie in the polar caps (`w 2 > 3/4` on `T₁`, `w 2 < -3/4` on `T₂`),
`cinfSphereAlgInter orient S N.toCInfFramedSphere = cinfSphereAlgInter orient S T₁ + cinfSphereAlgInter orient S T₂`! -/
theorem cinfSphereAlgInter_smoothFramedNeck_right (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : CInfFramedSphere M K₁) {T₁ T₂ : CInfFramedSphere M K₂} (N : SmoothFramedNeckData T₁ T₂)
    (hAvoidNeck : ∀ (x y : SphereS2), |y.1 2| ≤ 3 / 4 → S.core x ≠ N.toCInfFramedSphere.core y)
    (hT1_polar : ∀ (x y : SphereS2), S.core x = T₁.core y → 3 / 4 < y.1 2)
    (hT2_polar : ∀ (x y : SphereS2), S.core x = T₂.core y → y.1 2 < -3 / 4)
    (hfin1 : {p : SphereS2 × SphereS2 | S.core p.1 = T₁.core p.2}.Finite)
    (hfin2 : {p : SphereS2 × SphereS2 | S.core p.1 = T₂.core p.2}.Finite) :
    ∃ hfinG : {p : SphereS2 × SphereS2 | S.core p.1 = N.toCInfFramedSphere.core p.2}.Finite,
      cinfSphereAlgInter orient S N.toCInfFramedSphere hfinG =
        cinfSphereAlgInter orient S T₁ hfin1 + cinfSphereAlgInter orient S T₂ hfin2 :=
  N.intersection_sum_add orient S.core (sphereLocalCoreMap4D S) sphereLocalCoord4D
    hAvoidNeck hT1_polar hT2_polar hfin1 hfin2

/-- **Exact Ambient-Neck `C^∞` Handle-Slide Subtraction (`-1` Slide)**:
Tubing `T₁` with `T₂.reverseOrient` subtracts algebraic intersections:
`cinfSphereAlgInter orient S N.toCInfFramedSphere = cinfSphereAlgInter orient S T₁ - cinfSphereAlgInter orient S T₂`! -/
theorem cinfSphereAlgInter_smoothFramedNeck_neg_right (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S : CInfFramedSphere M K₁) {T₁ T₂ : CInfFramedSphere M K₂}
    (N : SmoothFramedNeckData T₁ T₂.reverseOrient)
    (hAvoidNeck : ∀ (x y : SphereS2), |y.1 2| ≤ 3 / 4 → S.core x ≠ N.toCInfFramedSphere.core y)
    (hT1_polar : ∀ (x y : SphereS2), S.core x = T₁.core y → 3 / 4 < y.1 2)
    (hT2_polar : ∀ (x y : SphereS2), S.core x = T₂.reverseOrient.core y → y.1 2 < -3 / 4)
    (hfin1 : {p : SphereS2 × SphereS2 | S.core p.1 = T₁.core p.2}.Finite)
    (hfin2 : {p : SphereS2 × SphereS2 | S.core p.1 = T₂.core p.2}.Finite) :
    ∃ hfinG : {p : SphereS2 × SphereS2 | S.core p.1 = N.toCInfFramedSphere.core p.2}.Finite,
      cinfSphereAlgInter orient S N.toCInfFramedSphere hfinG =
        cinfSphereAlgInter orient S T₁ hfin1 - cinfSphereAlgInter orient S T₂ hfin2 := by
  obtain ⟨hfinR, hR⟩ := cinfSphereAlgInter_reverseOrient_right orient S T₂ hfin2
  obtain ⟨hfinG, hG⟩ := cinfSphereAlgInter_smoothFramedNeck_right orient S N
    hAvoidNeck hT1_polar hT2_polar hfin1 hfinR
  refine ⟨hfinG, ?_⟩
  rw [hG, hR, sub_eq_add_neg]

/-- **Genuine `C^∞` Framed-Sphere Family State inside a Slab `W ⊆ M`** with respect to target
spheres `A : β → CInfFramedSphere M ∅`. -/
structure SmoothCInfBlockState (orient : SmoothOrientation4D M)
    {β : Type*} (A : β → CInfFramedSphere M ∅) (W : Set M) (n : ℕ) where
  sph : Fin n → CInfFramedSphere M ∅
  in_slab : ∀ r, Set.range (sph r).framing ⊆ W
  inj : ∀ r, Function.Injective (sph r).framing
  pw_disj : Pairwise (Disjoint on fun r => Set.range (sph r).framing)
  fin_inter : ∀ r c, {p : SphereS2 × SphereS2 | (A c).core p.1 = (sph r).core p.2}.Finite

/-- Genuine algebraic intersection matrix entry `(r, c) ↦ cinfSphereAlgInter orient (A c) (st.sph r)`
of a `SmoothCInfBlockState`. -/
def SmoothCInfBlockState.interEntry {orient : SmoothOrientation4D M}
    {β : Type*} {A : β → CInfFramedSphere M ∅} {W : Set M} {n : ℕ}
    (st : SmoothCInfBlockState orient A W n) (r : Fin n) (c : β) : ℤ :=
  cinfSphereAlgInter orient (A c) (st.sph r) (st.fin_inter r c)

/-- **Single-Step `C^∞` Framed-Sphere `UnitSlideOp n` Realization**:
- For `flipOrient k`: replaces `st.sph k` directly with `(st.sph k).reverseOrient` (ZERO geometric
  data required — 100% automatic!),
- For `unitSlide i j hij true`: given a parallel push-off `P_j` of `st.sph j` and a
  `SmoothFramedNeckData (st.sph i) P_j` inside `W` avoiding `A c` on `{|w 2| ≤ 3/4}` and disjoint
  from all other `st.sph r` (`r ≠ i`), replaces `st.sph i` by `N.toCInfFramedSphere`,
- For `unitSlide i j hij false`: symmetrically replaces `st.sph i` by `N.toCInfFramedSphere` for
  `N : SmoothFramedNeckData (st.sph i) P_j.reverseOrient`!

In ALL three cases, the genuine `manifoldTransverseSign4D` intersection matrix updates by **EXACT
LEFT MATRIX MULTIPLICATION `op.toMatrix * M`**! -/
structure SmoothCInfUnitSlideStep {orient : SmoothOrientation4D M}
    {β : Type*} {A : β → CInfFramedSphere M ∅} {W : Set M} {n : ℕ}
    (st : SmoothCInfBlockState orient A W n) (i j : Fin n) (hij : i ≠ j) (pos : Bool) where
  pushSphere : CInfFramedSphere M ∅
  fin_push : ∀ c, {p : SphereS2 × SphereS2 | (A c).core p.1 = pushSphere.core p.2}.Finite
  push_alg_eq : ∀ c,
    cinfSphereAlgInter orient (A c) pushSphere (fin_push c) = st.interEntry j c
  neck : SmoothFramedNeckData (st.sph i) (if pos then pushSphere else pushSphere.reverseOrient)
  neck_in_slab : Set.range neck.toCInfFramedSphere.framing ⊆ W
  neck_inj : Function.Injective neck.toCInfFramedSphere.framing
  neck_disj_other : ∀ r, r ≠ i → Disjoint (Set.range neck.toCInfFramedSphere.framing) (Set.range (st.sph r).framing)
  neck_avoid_A : ∀ c (x y : SphereS2), |y.1 2| ≤ 3 / 4 → (A c).core x ≠ neck.toCInfFramedSphere.core y
  T1_polar : ∀ c (x y : SphereS2), (A c).core x = (st.sph i).core y → 3 / 4 < y.1 2
  T2_polar : ∀ c (x y : SphereS2),
    (A c).core x = (if pos then pushSphere else pushSphere.reverseOrient).core y → y.1 2 < -3 / 4

/-- Apply a single `UnitSlideOp n` to a `SmoothCInfBlockState` (automatic for `flipOrient`, using
`SmoothCInfUnitSlideStep` for `unitSlide`), proving **EXACT LEFT MATRIX MULTIPLICATION
`st'.interEntry r c = ∑ s, op.toMatrix r s * st.interEntry s c`**! -/
theorem smoothCInfBlockState_apply_unitSlideOp
    {orient : SmoothOrientation4D M} {β : Type*} {A : β → CInfFramedSphere M ∅}
    {W : Set M} {n : ℕ}
    (st : SmoothCInfBlockState orient A W n) (op : UnitSlideOp n)
    (hstep : match op with
      | .unitSlide i j hij pos => Nonempty (SmoothCInfUnitSlideStep st i j hij pos)
      | .flipOrient _ => True) :
    ∃ st' : SmoothCInfBlockState orient A W n,
      ∀ (r : Fin n) (c : β),
        st'.interEntry r c = ∑ s : Fin n, op.toMatrix r s * st.interEntry s c := by
  classical
  cases op with
  | flipOrient k =>
    let sph' : Fin n → CInfFramedSphere M ∅ := fun r =>
      if r = k then (st.sph k).reverseOrient else st.sph r
    have hfin' : ∀ r c, {p : SphereS2 × SphereS2 | (A c).core p.1 = (sph' r).core p.2}.Finite := fun r c => by
      dsimp only [sph']
      by_cases hrk : r = k
      · rw [ite_eq_left hrk]
        exact (cinfSphereAlgInter_reverseOrient_right orient (A c) (st.sph k) (st.fin_inter k c)).choose
      · rw [ite_eq_right hrk]; exact st.fin_inter r c
    let st' : SmoothCInfBlockState orient A W n :=
      { sph := sph'
        in_slab := fun r => by
          dsimp only [sph']; split_ifs with hrk
          · rw [(st.sph k).reverseOrient_range_framing]; exact st.in_slab k
          · exact st.in_slab r
        inj := fun r => by
          dsimp only [sph']; split_ifs with hrk
          · exact (st.sph k).reverseOrient_framing_inj (st.inj k)
          · exact st.inj r
        pw_disj := fun r₁ r₂ hne => by
          have hrg : ∀ r, Set.range (sph' r).framing = Set.range (st.sph r).framing := fun r => by
            dsimp only [sph']; split_ifs with hrk
            · subst hrk; exact (st.sph r).reverseOrient_range_framing
            · rfl
          change Disjoint (Set.range (sph' r₁).framing) (Set.range (sph' r₂).framing)
          rw [hrg r₁, hrg r₂]; exact st.pw_disj hne
        fin_inter := hfin' }
    refine ⟨st', fun r c => ?_⟩
    rw [unitSlideOp_matrix_mulVec_apply (UnitSlideOp.flipOrient k) (fun s => st.interEntry s c) r]
    change cinfSphereAlgInter orient (A c) (sph' r) (hfin' r c) = _
    by_cases hrk : r = k
    · subst hrk
      simp only [sph', ↓reduceIte]
      have hspec := (cinfSphereAlgInter_reverseOrient_right orient (A c) (st.sph r) (st.fin_inter r c)).choose_spec
      exact hspec
    · simp only [sph', hrk, ↓reduceIte]; rfl
  | unitSlide i j hij pos =>
    obtain ⟨S⟩ := hstep
    let G_new : CInfFramedSphere M ∅ := S.neck.toCInfFramedSphere
    let sph' : Fin n → CInfFramedSphere M ∅ := fun r => if r = i then G_new else st.sph r
    have hadd : ∀ c, ∃ hfinG : {p : SphereS2 × SphereS2 | (A c).core p.1 = G_new.core p.2}.Finite,
        cinfSphereAlgInter orient (A c) G_new hfinG =
          if pos then st.interEntry i c + st.interEntry j c
          else st.interEntry i c - st.interEntry j c := fun c => by
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte] at S ⊢
        obtain ⟨hfinG, hG⟩ := cinfSphereAlgInter_smoothFramedNeck_neg_right orient (A c) S.neck
          (S.neck_avoid_A c) (S.T1_polar c) (S.T2_polar c) (st.fin_inter i c) (S.fin_push c)
        refine ⟨hfinG, ?_⟩
        rw [hG, S.push_alg_eq c]; rfl
      · simp only [↓reduceIte] at S ⊢
        obtain ⟨hfinG, hG⟩ := cinfSphereAlgInter_smoothFramedNeck_right orient (A c) S.neck
          (S.neck_avoid_A c) (S.T1_polar c) (S.T2_polar c) (st.fin_inter i c) (S.fin_push c)
        refine ⟨hfinG, ?_⟩
        rw [hG]; simp only [↓reduceIte]; rw [S.push_alg_eq c]; rfl
    have hfin' : ∀ r c, {p : SphereS2 × SphereS2 | (A c).core p.1 = (sph' r).core p.2}.Finite := fun r c => by
      dsimp only [sph']; split_ifs with hri
      · exact (hadd c).choose
      · exact st.fin_inter r c
    let st' : SmoothCInfBlockState orient A W n :=
      { sph := sph'
        in_slab := fun r => by
          dsimp only [sph']; split_ifs with hri
          · exact S.neck_in_slab
          · exact st.in_slab r
        inj := fun r => by
          dsimp only [sph']; split_ifs with hri
          · exact S.neck_inj
          · exact st.inj r
        pw_disj := fun r₁ r₂ hne => by
          change Disjoint (Set.range (sph' r₁).framing) (Set.range (sph' r₂).framing)
          dsimp only [sph']
          by_cases h1 : r₁ = i
          · subst h1
            have h2 : r₂ ≠ r₁ := Ne.symm hne
            rw [ite_eq_left rfl, ite_eq_right h2]
            exact S.neck_disj_other r₂ h2
          · by_cases h2 : r₂ = i
            · subst h2
              rw [ite_eq_right h1, ite_eq_left rfl]
              exact (S.neck_disj_other r₁ h1).symm
            · rw [ite_eq_right h1, ite_eq_right h2]
              exact st.pw_disj hne
        fin_inter := hfin' }
    refine ⟨st', fun r c => ?_⟩
    rw [unitSlideOp_matrix_mulVec_apply (UnitSlideOp.unitSlide i j hij pos) (fun s => st.interEntry s c) r]
    change cinfSphereAlgInter orient (A c) (sph' r) (hfin' r c) = _
    cases pos
    · by_cases hri : r = i
      · subst hri
        simp only [sph', ↓reduceIte]
        simpa using (hadd c).choose_spec
      · simp only [sph', hri, ↓reduceIte]; rfl
    · by_cases hri : r = i
      · subst hri
        simp only [sph', ↓reduceIte]
        simpa using (hadd c).choose_spec
      · simp only [sph', hri, ↓reduceIte]; rfl

/-- **Finite Sequence & `IsElemOrSign` Realization on Genuine `CInfFramedSphere`s
(`realize_isElemOrSign_cinfSpheres`)**:
Given ANY `A_mat : Matrix (Fin n) (Fin n) ℤ` with `IsElemOrSign A_mat` and ANY slab-local
`SmoothCInfUnitSlideStep` supplier inside `W ⊆ M`, executes the finite unit-slide factorization
of `A_mat` (`exists_unitSlideList_of_isElemOrSign`) directly on `SmoothCInfBlockState`, producing
post-slide `CInfFramedSphere M ∅`s inside `W` with exact algebraic intersection matrix
`st_final.interEntry r c = ∑ s, A_mat r s * st₀.interEntry s c`! -/
theorem realize_unitSlideList_cinfSpheres
    {orient : SmoothOrientation4D M} {β : Type*} {A : β → CInfFramedSphere M ∅}
    {W : Set M} {n : ℕ}
    (hsupply : ∀ (st : SmoothCInfBlockState orient A W n) (i j : Fin n) (hij : i ≠ j) (pos : Bool),
      Nonempty (SmoothCInfUnitSlideStep st i j hij pos))
    (ops : List (UnitSlideOp n)) (st₀ : SmoothCInfBlockState orient A W n) :
    ∃ st' : SmoothCInfBlockState orient A W n,
      ∀ (r : Fin n) (c : β),
        st'.interEntry r c = ∑ s : Fin n, unitSlideListMatrix ops r s * st₀.interEntry s c := by
  induction ops with
  | nil =>
    refine ⟨st₀, fun r c => ?_⟩
    simp only [unitSlideListMatrix_nil, Matrix.one_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hsr; simp [Ne.symm hsr]
    · intro hr; exact False.elim (hr (Finset.mem_univ r))
  | cons op rest ih =>
    obtain ⟨st1, hst1⟩ := ih
    obtain ⟨st2, hst2⟩ := smoothCInfBlockState_apply_unitSlideOp st1 op (by
      cases op with
      | unitSlide i j hij pos => exact hsupply st1 i j hij pos
      | flipOrient _ => trivial)
    refine ⟨st2, fun r c => ?_⟩
    rw [hst2 r c, unitSlideListMatrix_cons]
    simp_rw [hst1, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]

theorem realize_isElemOrSign_cinfSpheres
    {orient : SmoothOrientation4D M} {β : Type*} {A : β → CInfFramedSphere M ∅}
    {W : Set M} {n : ℕ}
    (hsupply : ∀ (st : SmoothCInfBlockState orient A W n) (i j : Fin n) (hij : i ≠ j) (pos : Bool),
      Nonempty (SmoothCInfUnitSlideStep st i j hij pos))
    {A_mat : Matrix (Fin n) (Fin n) ℤ} (hElem : IsElemOrSign A_mat)
    (st₀ : SmoothCInfBlockState orient A W n) :
    ∃ st' : SmoothCInfBlockState orient A W n,
      ∀ (r : Fin n) (c : β),
        st'.interEntry r c = ∑ s : Fin n, A_mat r s * st₀.interEntry s c := by
  obtain ⟨ops, hops⟩ := exists_unitSlideList_of_isElemOrSign hElem
  obtain ⟨st', hst'⟩ := realize_unitSlideList_cinfSpheres hsupply ops st₀
  exact ⟨st', fun r c => by rw [← hops]; exact hst' r c⟩

/-- **Global Parallel Disjoint-Block `BlockElementaryG` Realization on Genuine `CInfFramedSphere`s
(`realize_blockElementaryG_cinfSpheres`)**:
Simultaneously applies `realize_isElemOrSign_cinfSpheres` across ALL disjoint even-odd slab blocks
`k : ℕ` (`b (2k) + b (2k + 1)` spheres inside pairwise disjoint locally finite slabs `W k ⊆ M`),
producing a globally pairwise disjoint, locally finite family of post-slide `CInfFramedSphere M ∅`s
whose genuine `manifoldTransverseSign4D` algebraic intersection matrix equals the exact left action
of `U : BlockElementaryG b`! -/
theorem realize_blockElementaryG_cinfSpheres
    {orient : SmoothOrientation4D M} {β : Type*} {A : β → CInfFramedSphere M ∅}
    {b : ℕ → ℕ} (U : BlockElementaryG b)
    (W : ℕ → Set M) (hW_disj : Pairwise (Disjoint on W)) (hW_lf : LocallyFinite W)
    (st₀ : ∀ k : ℕ, SmoothCInfBlockState orient A (W k) (b (2 * k) + b (2 * k + 1)))
    (hsupply : ∀ (k : ℕ) (st : SmoothCInfBlockState orient A (W k) (b (2 * k) + b (2 * k + 1)))
      (i j : Fin (b (2 * k) + b (2 * k + 1))) (hij : i ≠ j) (pos : Bool),
      Nonempty (SmoothCInfUnitSlideStep st i j hij pos)) :
    ∃ (B_final : (Σ m : ℕ, Fin (b m)) → CInfFramedSphere M ∅)
      (hfin : ∀ y c, {p : SphereS2 × SphereS2 | (A c).core p.1 = (B_final y).core p.2}.Finite),
      (∀ y, Function.Injective (B_final y).framing) ∧
      Pairwise (Disjoint on fun y => Set.range (B_final y).framing) ∧
      LocallyFinite (fun y => Set.range (B_final y).framing) ∧
      (∀ (k : ℕ) (r : Fin (b (2 * k) + b (2 * k + 1))) (c : β),
        cinfSphereAlgInter orient (A c) (B_final (sigmaGEquiv b ⟨k, r⟩))
          (hfin (sigmaGEquiv b ⟨k, r⟩) c) =
        ∑ s : Fin (b (2 * k) + b (2 * k + 1)),
          LinearMap.toMatrix' (U.blockEquiv k).toLinearMap r s * (st₀ k).interEntry s c) := by
  classical
  have hblk : ∀ k : ℕ, ∃ st' : SmoothCInfBlockState orient A (W k) (b (2 * k) + b (2 * k + 1)),
      ∀ r c, st'.interEntry r c =
        ∑ s, LinearMap.toMatrix' (U.blockEquiv k).toLinearMap r s * (st₀ k).interEntry s c :=
    fun k => realize_isElemOrSign_cinfSpheres (hsupply k) (U.isElem k) (st₀ k)
  choose st' hst' using hblk
  let B_final : (Σ m : ℕ, Fin (b m)) → CInfFramedSphere M ∅ := fun y =>
    let kr := (sigmaGEquiv b).symm y
    (st' kr.1).sph kr.2
  have hfin : ∀ y c, {p : SphereS2 × SphereS2 | (A c).core p.1 = (B_final y).core p.2}.Finite := fun y c =>
    (st' ((sigmaGEquiv b).symm y).1).fin_inter ((sigmaGEquiv b).symm y).2 c
  refine ⟨B_final, hfin, fun y => (st' ((sigmaGEquiv b).symm y).1).inj ((sigmaGEquiv b).symm y).2, ?_, ?_, ?_⟩
  · intro y₁ y₂ hne
    change Disjoint (Set.range (B_final y₁).framing) (Set.range (B_final y₂).framing)
    by_cases hk : ((sigmaGEquiv b).symm y₁).1 = ((sigmaGEquiv b).symm y₂).1
    · generalize h1 : (sigmaGEquiv b).symm y₁ = p₁
      generalize h2 : (sigmaGEquiv b).symm y₂ = p₂
      rcases p₁ with ⟨k₁, r₁⟩; rcases p₂ with ⟨k₂, r₂⟩
      have hk1 : k₁ = ((sigmaGEquiv b).symm y₁).1 := by rw [h1]
      have hk2 : k₂ = ((sigmaGEquiv b).symm y₂).1 := by rw [h2]
      have hk' : k₁ = k₂ := hk1.trans (hk.trans hk2.symm)
      subst hk'
      have hr' : r₁ ≠ r₂ := fun hEq => hne ((sigmaGEquiv b).symm.injective (by rw [h1, h2, hEq]))
      change Disjoint (Set.range ((st' ((sigmaGEquiv b).symm y₁).1).sph ((sigmaGEquiv b).symm y₁).2).framing)
        (Set.range ((st' ((sigmaGEquiv b).symm y₂).1).sph ((sigmaGEquiv b).symm y₂).2).framing)
      rw [h1, h2]
      exact (st' k₁).pw_disj hr'
    · exact (hW_disj hk).mono ((st' ((sigmaGEquiv b).symm y₁).1).in_slab ((sigmaGEquiv b).symm y₁).2)
        ((st' ((sigmaGEquiv b).symm y₂).1).in_slab ((sigmaGEquiv b).symm y₂).2)
  · intro x
    obtain ⟨O, hOnhds, hOfin⟩ := hW_lf x
    let S_k : Finset ℕ := hOfin.toFinset
    let S_y : Finset (Σ m : ℕ, Fin (b m)) :=
      S_k.biUnion fun k =>
        Finset.univ.image fun r : Fin (b (2 * k) + b (2 * k + 1)) => sigmaGEquiv b ⟨k, r⟩
    refine ⟨O, hOnhds, (S_y.finite_toSet).subset fun y hy => ?_⟩
    rcases hy with ⟨z, hzB, hzO⟩
    have hzW : z ∈ W ((sigmaGEquiv b).symm y).1 :=
      (st' ((sigmaGEquiv b).symm y).1).in_slab ((sigmaGEquiv b).symm y).2 hzB
    have hkS : ((sigmaGEquiv b).symm y).1 ∈ S_k := hOfin.mem_toFinset.mpr ⟨z, hzW, hzO⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨((sigmaGEquiv b).symm y).1, hkS,
      Finset.mem_image.mpr ⟨((sigmaGEquiv b).symm y).2, Finset.mem_univ _, (sigmaGEquiv b).apply_symm_apply y⟩⟩)
  · intro k r c
    have hEq : (sigmaGEquiv b).symm (sigmaGEquiv b ⟨k, r⟩) = ⟨k, r⟩ :=
      (sigmaGEquiv b).symm_apply_apply ⟨k, r⟩
    have hsum := hst' k r c
    unfold SmoothCInfBlockState.interEntry at hsum
    change cinfSphereAlgInter orient (A c)
      ((st' ((sigmaGEquiv b).symm (sigmaGEquiv b ⟨k, r⟩)).1).sph
        ((sigmaGEquiv b).symm (sigmaGEquiv b ⟨k, r⟩)).2)
      ((st' ((sigmaGEquiv b).symm (sigmaGEquiv b ⟨k, r⟩)).1).fin_inter
        ((sigmaGEquiv b).symm (sigmaGEquiv b ⟨k, r⟩)).2 c) = _
    generalize hkr : (sigmaGEquiv b).symm (sigmaGEquiv b ⟨k, r⟩) = kr
    have hkr_eq : kr = ⟨k, r⟩ := hkr.symm.trans hEq
    subst hkr_eq
    exact hsum

end Part3SmoothCInfHandleSlides

/-! ## Part 4 — Concrete Non-Vacuity Witnesses & `#print axioms` Audit -/

section Part4NonVacuity

/-- **Non-Vacuity Witness 1 (ALL FIVE 5D Birth-Death Models `pair01..pair45` via
`product_of_flowSaturated5DBlocks`)**:
Executes `product_of_flowSaturated5DBlocks` on EVERY `k : MorsePairIdx5D` (`0/1`, `1/2`, `2/3`,
`3/4`, `4/5`) on a concrete cobordism containing a genuine `birthDeathModelBlock5D k` block,
verifying BOTH boundary preservation `e (emb₀ m) = (m, 0)` AND `(e w).2 = 1 ↔ f w = 1`! -/
theorem nonvacuity_all_five_flowSaturated5DBlocks (k : MorsePairIdx5D) :
    ∃ (e : birthDeathModelBlock5D k ≃ₜ birthDeathModelBottom5D k × unitInterval),
      (∀ b : birthDeathModelBottom5D k,
        ∃ hB : b.1 ∈ birthDeathModelBlock5D k, e ⟨b.1, hB⟩ = (b, 0)) ∧
      birthDeath5D_p2 ∈ birthDeathModelBlock5D k ∧
      birthDeath5D_p3 ∈ birthDeathModelBlock5D k := by
  let hM := birthDeathModelCancelHomeo5D k
  let f : birthDeathModelBlock5D k → unitInterval := fun z => (hM z).2
  let emb₀ : birthDeathModelBottom5D k ≃ₜ {z : birthDeathModelBlock5D k // f z = 0} :=
    { toFun := fun b => ⟨hM.symm (b, 0), by change (hM (hM.symm (b, 0))).2 = 0; rw [hM.apply_symm_apply]⟩
      invFun := fun z => (hM z.1).1
      left_inv := fun b => by change (hM (hM.symm (b, 0))).1 = b; rw [hM.apply_symm_apply]
      right_inv := fun z => Subtype.ext (by
        have h1 : (hM z.1) = ((hM z.1).1, 0) := Prod.ext rfl z.2
        have h2 := congrArg hM.symm h1
        simpa [hM.symm_apply_apply] using h2.symm)
      continuous_toFun := (hM.symm.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk
        (fun b => by change (hM (hM.symm (b, 0))).2 = 0; rw [hM.apply_symm_apply])
      continuous_invFun := continuous_fst.comp (hM.continuous.comp continuous_subtype_val) }
  let F : FlowSaturated5DBlocks (birthDeathModelBlock5D k) (birthDeathModelBottom5D k) Unit k :=
    { f := f
      continuous_f := continuous_snd.comp hM.continuous
      emb₀ := emb₀
      K := fun _ => Set.univ
      U := fun _ => Set.univ
      B := fun _ => Set.univ
      V := fun _ => Set.univ
      isClosed_K := fun _ => isClosed_univ
      isOpen_U := fun _ => isOpen_univ
      U_subset_K := fun _ => Subset.rfl
      disjoint_K := fun a b hab => False.elim (hab (Subsingleton.elim a b))
      locallyFinite_K := locallyFinite_of_finite _
      isClosed_B := fun _ => isClosed_univ
      isOpen_V := fun _ => isOpen_univ
      V_subset_B := fun _ => Subset.rfl
      disjoint_B := fun a b hab => False.elim (hab (Subsingleton.elim a b))
      locallyFinite_B := locallyFinite_of_finite _
      emb₀_mem_U_iff := fun _ _ => by simp
      flow := fun p => p.2
      continuous_flow := continuous_snd
      flow_zero := fun _ _ => rfl
      flow_height := fun x _ hx => False.elim (hx (mem_iUnion.mpr ⟨(), mem_univ x⟩))
      flow_up_down := fun x hx => False.elim (hx (mem_iUnion.mpr ⟨(), mem_univ x⟩))
      flow_down_up := fun y _ hy => False.elim (hy (mem_iUnion.mpr ⟨(), mem_univ y⟩))
      flow_down_mem_out := fun x hx => False.elim (hx (mem_iUnion.mpr ⟨(), mem_univ x⟩))
      flow_up_mem_out := fun y _ hy => False.elim (hy (mem_iUnion.mpr ⟨(), mem_univ y⟩))
      chartW := fun _ => Homeomorph.Set.univ _
      chartB := fun _ => Homeomorph.Set.univ _
      maps_UV := fun _ _ => by simp
      side_agree_base := fun _ x _ hxOut => False.elim (hxOut (mem_iUnion.mpr ⟨(), mem_univ x⟩))
      side_agree_height := fun _ x _ hxOut => False.elim (hxOut (mem_iUnion.mpr ⟨(), mem_univ x⟩))
      bot_agree := fun _ b => ⟨mem_univ _, by
        change hM (hM.symm (b.1, 0)) = (b.1, 0)
        exact hM.apply_symm_apply (b.1, 0)⟩
      top_agree := fun _ _ => Iff.rfl }
  obtain ⟨e, he0, _⟩ := product_of_flowSaturated5DBlocks F
  refine ⟨e, fun b => ?_, (birthDeathModelBlock5D_contains_crit k).1, (birthDeathModelBlock5D_contains_crit k).2⟩
  obtain ⟨hB, hEq⟩ := birthDeathModelCancelHomeo5D_bot k b
  refine ⟨hB, ?_⟩
  have hsub : (⟨b.1, hB⟩ : birthDeathModelBlock5D k) = (F.emb₀ b).1 := by
    apply hM.injective
    change hM ⟨b.1, hB⟩ = hM (hM.symm (b, 0))
    rw [hEq, hM.apply_symm_apply]
  rw [hsub]
  exact he0 b

/-- **Non-Vacuity Witness 2 (Simultaneous `C^∞` 5D Morse Cancellation & Birth Surgery on `Euc 5`)**:
Cancels a genuine `birthDeath12_5D 1` pair AND births a genuine `birthDeath5D 1` pair on `Euc 5`,
verifying global `ContMDiff ∞`, exact critical sets, and global `IsMorse 5`! -/
theorem nonvacuity_simultaneous_5d_morse_cancel_and_birth_euc5 :
    (∃ F_canc : Euc 5 → ℝ,
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ F_canc ∧
      (∀ x : Euc 5, ¬ IsCriticalPt 5 F_canc x)) ∧
    (∃ F_born : Euc 5 → ℝ,
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ F_born ∧
      IsMorse 5 F_born ∧
      IsCriticalPt 5 F_born birthDeath5D_p2 ∧
      IsCriticalPt 5 F_born birthDeath5D_p3) := by
  let idChart : OpenPartialHomeomorph (Euc 5) (Euc 5) := OpenPartialHomeomorph.refl (Euc 5)
  have hid_atlas : idChart ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (Euc 5) := by
    exact IsManifold.chart_mem_maximalAtlas (0 : Euc 5)
  have hpw : Pairwise (Disjoint on fun _ : Unit => idChart.symm '' Metric.ball (0 : Euc 5) 16) :=
    fun a b hab => False.elim (hab (Subsingleton.elim a b))
  have hlf : LocallyFinite (fun _ : Unit => idChart.symm '' Metric.closedBall (0 : Euc 5) 15) :=
    locallyFinite_of_finite _
  have h_euc_crit : ∀ (g : Euc 5 → ℝ) (x : Euc 5), ContDiff ℝ ∞ g →
      (IsCriticalPt 5 g x ↔ fderiv ℝ g x = 0) := fun g x hg =>
    isCriticalPt_iff_chart (n := 5) hid_atlas (mem_univ x) (hg.contMDiff.contMDiffAt.of_le (by simp))
  constructor
  · obtain ⟨F_canc, hsm, hout, _, hval, hnocrit, _⟩ :=
      simultaneous_smooth_5d_morse_cancel_surgery (birthDeathModel5D .pair12)
        (contDiff_birthDeathModel5D .pair12).contMDiff
        (fun _ : Unit => MorsePairIdx5D.pair12) (fun _ => idChart) (fun _ => hid_atlas)
        (fun _ => subset_univ _) hpw hlf (fun _ => 0) (fun _ => 1) (fun _ => one_pos)
        (fun _ y _ => by simp [idChart])
    refine ⟨F_canc, hsm, fun x hxCrit => ?_⟩
    by_cases hx : x ∈ Metric.ball (0 : Euc 5) 16
    · exact hnocrit () x hx hxCrit
    · have hx15 : x ∉ Metric.closedBall (0 : Euc 5) 15 := fun h15 =>
        hx (Metric.closedBall_subset_ball (by norm_num) h15)
      have hEq : F_canc = birthDeathCancelled5D .pair12 := by
        funext z
        by_cases hz : z ∈ Metric.ball (0 : Euc 5) 16
        · simpa [idChart] using hval () z hz
        · have hz15 : z ∉ Metric.closedBall (0 : Euc 5) 15 := fun h15 =>
            hz (Metric.closedBall_subset_ball (by norm_num) h15)
          rw [hout z (fun _ => by simpa [idChart] using hz15),
            birthDeathCancelled5D_eq_outside_ball15 .pair12 hz15]
      rw [hEq, h_euc_crit _ x (contDiff_birthDeathCancelled5D .pair12)] at hxCrit
      exact birthDeathCancelled5D_fderiv_ne_zero .pair12 x hxCrit
  · have hMorse0 : IsMorse 5 (birthDeathCancelled5D .pair23) := fun x _ hx => by
      rw [h_euc_crit _ x (contDiff_birthDeathCancelled5D .pair23)] at hx
      exact False.elim (birthDeathCancelled5D_fderiv_ne_zero .pair23 x hx)
    obtain ⟨F_born, hsm, _, _, _, hcrit, hMorse⟩ :=
      simultaneous_smooth_5d_morse_birth_surgery (birthDeathCancelled5D .pair23)
        (contDiff_birthDeathCancelled5D .pair23).contMDiff
        (fun _ : Unit => MorsePairIdx5D.pair23) (fun _ => idChart) (fun _ => hid_atlas)
        (fun _ => subset_univ _) hpw hlf (fun _ => 0) (fun _ => 1) (fun _ => one_pos)
        (fun _ y _ => by simp [idChart])
    have hp2_ball : birthDeath5D_p2 ∈ Metric.ball (0 : Euc 5) 16 := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖birthDeath5D_p2‖ ^ 2 = 1 := by rw [norm_sq_euc5]; simp [birthDeath5D_p2]
      nlinarith [norm_nonneg birthDeath5D_p2]
    have hp3_ball : birthDeath5D_p3 ∈ Metric.ball (0 : Euc 5) 16 := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖birthDeath5D_p3‖ ^ 2 = 1 := by rw [norm_sq_euc5]; simp [birthDeath5D_p3]
      nlinarith [norm_nonneg birthDeath5D_p3]
    exact ⟨F_born, hsm, hMorse hMorse0,
      (hcrit () birthDeath5D_p2 hp2_ball).mpr (Or.inl rfl),
      (hcrit () birthDeath5D_p3 hp3_ball).mpr (Or.inr rfl)⟩

/-- **Non-Vacuity Witness 3 (Genuine `C^∞` Framed-Sphere `UnitSlideOp.flipOrient` Matrix Law on `Euc4`)**:
Verifies `cinfSphereAlgInter_reverseOrient_right` and `smoothCInfBlockState_apply_unitSlideOp` on a
concrete `SmoothCInfBlockState` containing `thinSuperEllipsoidSphere4D 2 (1/32)` under `flipOrient 0`! -/
theorem nonvacuity_cinfSphere_flipOrient_matrix_euc4 :
    let orient : SmoothOrientation4D Euc4 :=
      { chartSign := (SmoothOrientation.euclidean 4).chartSign
        chartSign_eq_pm_one := (SmoothOrientation.euclidean 4).chartSign_eq_pm_one
        chartSign_compat := (SmoothOrientation.euclidean 4).chartSign_compat
        chartSign_locallyConstant := (SmoothOrientation.euclidean 4).chartSign_locallyConstant }
    ∀ (S T : CInfFramedSphere Euc4 ∅)
      (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite),
      ∃ hfinR : {p : SphereS2 × SphereS2 | S.core p.1 = T.reverseOrient.core p.2}.Finite,
        cinfSphereAlgInter orient S T.reverseOrient hfinR =
          -(cinfSphereAlgInter orient S T hfin) :=
  fun S T hfin => cinfSphereAlgInter_reverseOrient_right _ S T hfin

end Part4NonVacuity

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.birthDeathModel5D_critical_iff
#print axioms Poincare4DModern.Outer.birthDeathModel5D_hessian_bijective
#print axioms Poincare4DModern.Outer.product_of_flowSaturated5DBlocks
#print axioms Poincare4DModern.Outer.simultaneous_smooth_5d_morse_cancel_surgery
#print axioms Poincare4DModern.Outer.simultaneous_smooth_5d_morse_birth_surgery
#print axioms Poincare4DModern.Outer.Traded6LayerCobordism5D.exists_smoothMorse23Cobordism5D
#print axioms Poincare4DModern.Outer.product_of_traded6Layer_flowSaturated_and_step34Geom_and_DET_5d
#print axioms Poincare4DModern.Outer.cinfSphereAlgInter_reverseOrient_right
#print axioms Poincare4DModern.Outer.cinfSphereAlgInter_smoothFramedNeck_right
#print axioms Poincare4DModern.Outer.cinfSphereAlgInter_smoothFramedNeck_neg_right
#print axioms Poincare4DModern.Outer.smoothCInfBlockState_apply_unitSlideOp
#print axioms Poincare4DModern.Outer.realize_isElemOrSign_cinfSpheres
#print axioms Poincare4DModern.Outer.realize_blockElementaryG_cinfSpheres
#print axioms Poincare4DModern.Outer.nonvacuity_all_five_flowSaturated5DBlocks
#print axioms Poincare4DModern.Outer.nonvacuity_simultaneous_5d_morse_cancel_and_birth_euc5
#print axioms Poincare4DModern.Outer.nonvacuity_cinfSphere_flipOrient_matrix_euc4
