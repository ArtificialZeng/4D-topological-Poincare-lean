import Poincare4DModern.Core.BKKPR15_16_Close2_01B_Psi2AndCollarEmbed4D
import Poincare4DModern.Core.BKKPR15_16Stage4_BoostRelativeExcision4D

/-!
# Close-2 Part 01C: Exact Corner Chart & Exact Relative Collar Excision Homeomorphism

Provides the final pure `ℝ⁴` primitives needed to build `P1AWhitneyCompletionHyp_piece`:
1. **Exact `C^∞` Corner Chart `close2CornerMap` / `close2CornerOpenPartialHomeo`**:
   - Maps `{w | w 0 + w 2 < 1}` diffeomorphically onto `{y | if side then 0 < y 1 else y 1 < 0}`
     with exact polynomial inverse `close2CornerInv`.
   - Maps `0 ↦ (0, ±1, 0, 0)` (exact double point), `PlaneA ↔ Set.range parabSheetF`,
     `PlaneB ↔ Set.range parabSheetG`, `ModelWhitneyQuarter ↔ parabLens4D`.
   - Proves the universal distance lower bound: for `0 < ε_c ≤ 1 / 20` and `z ∈ closedBall 0 5`,
     `dist (close2CornerMap side (ε_c • z)) q ≥ ε_c * max (max |z 1| |z 3|) (|min (z 0) (z 2)| / 2)`
     for every `q ∈ parabLensBdry4D`, automatically separating the entire Clifford torus,
     puncture, and both opposite meridional discs from `Metric.thickening (ε_c / 100) parabLensBdry4D`!
2. **Exact Relative Collar Excision Homeomorphism `close2ExcisionHomeo`**:
   - Explicit homeomorphism `boostAnnulusOpen (1 / 8) ≃ₜ a4CubeOpen (1 + 1 / 8)` sending
     `boostAnnulusBox ↔ a4CubeBox 1` and
     `close2CollarEmbed r_e ⁻¹' (Set.range parabSheetF ∪ Set.range parabSheetG) ↔ boostFlatObstacle 4`.
   - Manifold-level wrapper `close2_relativeCollarExcision` producing `P1ARelativeCollarExcision`
     directly via `p1aRelativeCollarExcision_of_flatTransverseCharts_Boost`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Topology unitInterval Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Global Diffeomorphism Homeomorphism Helper & Exact Corner Chart -/

section CornerChart

/-- Any `C^∞` bijection `f : E → E` on a finite-dimensional real normed space whose `fderiv`
is bijective everywhere is a `Homeomorph E E`. -/
def close2HomeoOfSmoothBijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (f : E → E) (hcd : ContDiff ℝ ∞ f) (hbij : Function.Bijective f)
    (hfderiv : ∀ x, Function.Bijective (fderiv ℝ f x)) : E ≃ₜ E :=
  let e : E ≃ E := Equiv.ofBijective f hbij
  { toEquiv := e
    continuous_toFun := hcd.continuous
    continuous_invFun := by
      rw [continuous_iff_continuousAt]
      intro y
      set x := e.symm y
      have hfx : f x = y := e.apply_symm_apply y
      have hsfd : HasStrictFDerivAt f (fderiv ℝ f x) x :=
        (hcd.contDiffAt (x := x)).hasStrictFDerivAt (by simp)
      have hrange : LinearMap.range (fderiv ℝ f x) = ⊤ :=
        LinearMap.range_eq_top.mpr (f := (fderiv ℝ f x).toLinearMap) (hfderiv x).2
      have hmap : Filter.map f (𝓝 x) = 𝓝 (f x) :=
        hsfd.map_nhds_eq_of_surj hrange
      rw [ContinuousAt, hfx]
      intro U hU
      have hmem_nhds : e.symm ⁻¹' U ∈ 𝓝 (f x) := by
        rw [← hmap]
        have hEq : e.symm ⁻¹' U = f '' U := by
          ext z; constructor
          · intro hz; exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
          · rintro ⟨w, hw, rfl⟩; show e.symm (e w) ∈ U; rwa [e.symm_apply_apply]
        rw [hEq]
        exact Filter.image_mem_map hU
      exact hmem_nhds }

/-- Exact smooth corner map sending `(w₀, w₁, w₂, w₃)` with `w₀ + w₂ < 1` to the double point
`(0, ±1, 0, 0)` of the parabolic Whitney lens, mapping `PlaneA ↔ parabSheetF`,
`PlaneB ↔ parabSheetG`, and `ModelWhitneyQuarter ↔ parabLens4D`! -/
def close2CornerMap (side : Bool) (w : Euc4) : Euc4 :=
  mkEuc4 (w 3) (if side then Real.sqrt (1 - (w 0 + w 2)) else -Real.sqrt (1 - (w 0 + w 2)))
    (w 2 - w 0) (w 1)

/-- Exact polynomial inverse of `close2CornerMap side` on `{y | if side then 0 < y 1 else y 1 < 0}`. -/
def close2CornerInv (y : Euc4) : Euc4 :=
  mkEuc4 ((1 - y 1 ^ 2 - y 2) / 2) (y 3) ((1 - y 1 ^ 2 + y 2) / 2) (y 0)

def close2CornerSource : Set Euc4 :=
  {w : Euc4 | w 0 + w 2 < 1}

def close2CornerTarget (side : Bool) : Set Euc4 :=
  {y : Euc4 | if side then 0 < y 1 else y 1 < 0}

lemma isOpen_close2CornerSource : IsOpen close2CornerSource :=
  isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous)) continuous_const

lemma isOpen_close2CornerTarget (side : Bool) : IsOpen (close2CornerTarget side) := by
  cases side
  · exact isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous) continuous_const
  · exact isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous)

lemma close2CornerMap_mapsTo (side : Bool) {w : Euc4} (hw : w ∈ close2CornerSource) :
    close2CornerMap side w ∈ close2CornerTarget side := by
  have hpos : 0 < Real.sqrt (1 - (w 0 + w 2)) := Real.sqrt_pos.mpr (by linarith [show w 0 + w 2 < 1 from hw])
  cases side <;> simp [close2CornerTarget, close2CornerMap, mkEuc4, hpos]

lemma close2CornerInv_mapsTo (side : Bool) {y : Euc4} (hy : y ∈ close2CornerTarget side) :
    close2CornerInv y ∈ close2CornerSource := by
  have hy1 : 0 < y 1 ^ 2 := by
    cases side
    · have : y 1 < 0 := by simpa [close2CornerTarget] using hy
      exact sq_pos_of_ne_zero this.ne
    · have : 0 < y 1 := by simpa [close2CornerTarget] using hy
      exact sq_pos_of_ne_zero this.ne'
  show (1 - y 1 ^ 2 - y 2) / 2 + (1 - y 1 ^ 2 + y 2) / 2 < 1
  linarith

lemma close2CornerInv_left_inv (side : Bool) {w : Euc4} (hw : w ∈ close2CornerSource) :
    close2CornerInv (close2CornerMap side w) = w := by
  have hnn : 0 ≤ 1 - (w 0 + w 2) := by linarith [show w 0 + w 2 < 1 from hw]
  have hsq : close2CornerMap side w 1 ^ 2 = 1 - (w 0 + w 2) := by
    cases side
    · change (-Real.sqrt (1 - (w 0 + w 2))) ^ 2 = _; rw [neg_sq, Real.sq_sqrt hnn]
    · change (Real.sqrt (1 - (w 0 + w 2))) ^ 2 = _; exact Real.sq_sqrt hnn
  apply euc4_ext
  · change (1 - close2CornerMap side w 1 ^ 2 - (w 2 - w 0)) / 2 = w 0; rw [hsq]; ring
  · rfl
  · change (1 - close2CornerMap side w 1 ^ 2 + (w 2 - w 0)) / 2 = w 2; rw [hsq]; ring
  · rfl

lemma close2CornerMap_right_inv (side : Bool) {y : Euc4} (hy : y ∈ close2CornerTarget side) :
    close2CornerMap side (close2CornerInv y) = y := by
  have hrad : 1 - (close2CornerInv y 0 + close2CornerInv y 2) = y 1 ^ 2 := by
    change 1 - ((1 - y 1 ^ 2 - y 2) / 2 + (1 - y 1 ^ 2 + y 2) / 2) = y 1 ^ 2; ring
  apply euc4_ext
  · rfl
  · cases side
    · have hy1 : y 1 < 0 := by simpa [close2CornerTarget] using hy
      change -Real.sqrt (1 - (close2CornerInv y 0 + close2CornerInv y 2)) = y 1
      rw [hrad, ← neg_sq (y 1), Real.sqrt_sq (by linarith)]; ring
    · have hy1 : 0 < y 1 := by simpa [close2CornerTarget] using hy
      change Real.sqrt (1 - (close2CornerInv y 0 + close2CornerInv y 2)) = y 1
      rw [hrad, Real.sqrt_sq hy1.le]
  · change (1 - y 1 ^ 2 + y 2) / 2 - (1 - y 1 ^ 2 - y 2) / 2 = y 2; ring
  · rfl

lemma contDiffOn_close2CornerMap (side : Bool) :
    ContDiffOn ℝ ∞ (close2CornerMap side) close2CornerSource := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun w : Euc4 => w i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hrad_cd : ContDiff ℝ ∞ (fun w : Euc4 => 1 - (w 0 + w 2)) :=
    contDiff_const.sub ((hp 0).add (hp 2))
  have hsqrt_cd : ContDiffOn ℝ ∞ (fun w : Euc4 => Real.sqrt (1 - (w 0 + w 2))) close2CornerSource := by
    intro w hw
    have hne : 1 - (w 0 + w 2) ≠ 0 := by linarith [show w 0 + w 2 < 1 from hw]
    exact (hrad_cd.contDiffAt.sqrt hne).contDiffWithinAt
  have hcoord1 : ContDiffOn ℝ ∞ (fun w : Euc4 => close2CornerMap side w 1) close2CornerSource := by
    cases side
    · exact hsqrt_cd.neg
    · exact hsqrt_cd
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
  fin_cases i
  · exact (hp 3).contDiffOn
  · exact hcoord1
  · exact ((hp 2).sub (hp 0)).contDiffOn
  · exact (hp 1).contDiffOn

lemma contDiff_close2CornerInv : ContDiff ℝ ∞ close2CornerInv := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun y : Euc4 => y i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_mkEuc4
    (((contDiff_const.sub ((hp 1).pow 2)).sub (hp 2)).div_const 2)
    (hp 3)
    (((contDiff_const.sub ((hp 1).pow 2)).add (hp 2)).div_const 2)
    (hp 0)

/-- Exact `OpenPartialHomeomorph` realizing the smooth corner chart `close2CornerMap side`
with smooth polynomial inverse `close2CornerInv`. -/
def close2CornerOpenPartialHomeo (side : Bool) : OpenPartialHomeomorph Euc4 Euc4 where
  toFun := close2CornerMap side
  invFun := close2CornerInv
  source := close2CornerSource
  target := close2CornerTarget side
  map_source' _ hw := close2CornerMap_mapsTo side hw
  map_target' _ hy := close2CornerInv_mapsTo side hy
  left_inv' _ hw := close2CornerInv_left_inv side hw
  right_inv' _ hy := close2CornerMap_right_inv side hy
  open_source := isOpen_close2CornerSource
  open_target := isOpen_close2CornerTarget side
  continuousOn_toFun := (contDiffOn_close2CornerMap side).continuousOn
  continuousOn_invFun := contDiff_close2CornerInv.continuous.continuousOn

lemma bijective_fderiv_close2CornerMap (side : Bool) {w : Euc4} (hw : w ∈ close2CornerSource) :
    Function.Bijective (fderiv ℝ (close2CornerMap side) w) := by
  have hfd_f := ((contDiffOn_close2CornerMap side).contDiffAt
    (isOpen_close2CornerSource.mem_nhds hw)).differentiableAt (by simp) |>.hasFDerivAt
  have hfd_g := (contDiff_close2CornerInv.differentiable (by simp) (close2CornerMap side w)).hasFDerivAt
  have hcomp := hfd_g.comp w hfd_f
  have hev : (close2CornerInv ∘ close2CornerMap side) =ᶠ[𝓝 w] id :=
    Filter.mem_of_superset (isOpen_close2CornerSource.mem_nhds hw) fun u hu =>
      close2CornerInv_left_inv side hu
  have hid := (hasFDerivAt_id w).congr_of_eventuallyEq hev
  have hL : (fderiv ℝ close2CornerInv (close2CornerMap side w)).comp (fderiv ℝ (close2CornerMap side) w) =
      ContinuousLinearMap.id ℝ Euc4 := hcomp.unique hid
  have hinj : Function.Injective (fderiv ℝ (close2CornerMap side) w) := fun v₁ v₂ hEq => by
    have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hL
    have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hL
    have h1 : fderiv ℝ close2CornerInv (close2CornerMap side w) (fderiv ℝ (close2CornerMap side) w v₁) = v₁ := by
      simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hL
    have h2 : fderiv ℝ close2CornerInv (close2CornerMap side w) (fderiv ℝ (close2CornerMap side) w v₂) = v₂ := by
      simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hL
    rw [← h1, ← h2, hEq]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma close2CornerMap_zero (side : Bool) :
    close2CornerMap side 0 = mkEuc4 0 (if side then 1 else -1) 0 0 := by
  cases side <;> apply euc4_ext <;> simp [close2CornerMap, mkEuc4]

lemma close2CornerMap_mem_parabSheetF_iff (side : Bool) {w : Euc4} (hw : w ∈ close2CornerSource) :
    close2CornerMap side w ∈ Set.range parabSheetF ↔ w ∈ DiffTop.PlaneA := by
  have hnn : 0 ≤ 1 - (w 0 + w 2) := by linarith [show w 0 + w 2 < 1 from hw]
  have hsq : close2CornerMap side w 1 ^ 2 = 1 - (w 0 + w 2) := by
    cases side
    · change (-Real.sqrt (1 - (w 0 + w 2))) ^ 2 = _; rw [neg_sq, Real.sq_sqrt hnn]
    · change (Real.sqrt (1 - (w 0 + w 2))) ^ 2 = _; exact Real.sq_sqrt hnn
  have hF : ∀ y : Euc4, y ∈ Set.range parabSheetF ↔ y 0 = 0 ∧ y 2 = y 1 ^ 2 - 1 := fun y => by
    constructor
    · rintro ⟨p, hp⟩; rw [← hp]; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h2⟩; exact ⟨WithLp.toLp 2 ![y 1, y 3], by ext i; fin_cases i <;> simp [parabSheetF, h0, h2]⟩
  rw [hF, hsq]
  change (w 3 = 0 ∧ w 2 - w 0 = 1 - (w 0 + w 2) - 1) ↔ (w 2 = 0 ∧ w 3 = 0)
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

lemma close2CornerMap_mem_parabSheetG_iff (side : Bool) {w : Euc4} (hw : w ∈ close2CornerSource) :
    close2CornerMap side w ∈ Set.range parabSheetG ↔ w ∈ DiffTop.PlaneB := by
  have hnn : 0 ≤ 1 - (w 0 + w 2) := by linarith [show w 0 + w 2 < 1 from hw]
  have hsq : close2CornerMap side w 1 ^ 2 = 1 - (w 0 + w 2) := by
    cases side
    · change (-Real.sqrt (1 - (w 0 + w 2))) ^ 2 = _; rw [neg_sq, Real.sq_sqrt hnn]
    · change (Real.sqrt (1 - (w 0 + w 2))) ^ 2 = _; exact Real.sq_sqrt hnn
  have hG : ∀ y : Euc4, y ∈ Set.range parabSheetG ↔ y 3 = 0 ∧ y 2 = 1 - y 1 ^ 2 := fun y => by
    constructor
    · rintro ⟨p, hp⟩; rw [← hp]; exact ⟨rfl, rfl⟩
    · rintro ⟨h3, h2⟩; exact ⟨WithLp.toLp 2 ![y 0, y 1], by ext i; fin_cases i <;> simp [parabSheetG, h3, h2]⟩
  rw [hG, hsq]
  change (w 1 = 0 ∧ w 2 - w 0 = 1 - (1 - (w 0 + w 2))) ↔ (w 0 = 0 ∧ w 1 = 0)
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

lemma close2CornerMap_mem_parabLens4D_iff (side : Bool) {w : Euc4} (hw : w ∈ close2CornerSource) :
    close2CornerMap side w ∈ parabLens4D ↔ w ∈ DiffTop.ModelWhitneyQuarter := by
  have hnn : 0 ≤ 1 - (w 0 + w 2) := by linarith [show w 0 + w 2 < 1 from hw]
  have hsq : close2CornerMap side w 1 ^ 2 = 1 - (w 0 + w 2) := by
    cases side
    · change (-Real.sqrt (1 - (w 0 + w 2))) ^ 2 = _; rw [neg_sq, Real.sq_sqrt hnn]
    · change (Real.sqrt (1 - (w 0 + w 2))) ^ 2 = _; exact Real.sq_sqrt hnn
  unfold parabLens4D DiffTop.ModelWhitneyQuarter
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h3, _, hlo, hhi⟩
    rw [hsq] at hlo hhi
    have hw3 : w 3 = 0 := h0
    have hw1 : w 1 = 0 := h3
    have hw2_lo : 1 - (w 0 + w 2) - 1 ≤ w 2 - w 0 := hlo
    have hw2_hi : w 2 - w 0 ≤ 1 - (1 - (w 0 + w 2)) := hhi
    exact ⟨by linarith, hw1, by linarith, hw3⟩
  · rintro ⟨hw0, hw1, hw2, hw3⟩
    refine ⟨hw3, hw1, ?_, ?_, ?_⟩
    · have hab : |close2CornerMap side w 1| ^ 2 ≤ 1 := by rw [sq_abs, hsq]; linarith
      nlinarith only [hab, abs_nonneg (close2CornerMap side w 1)]
    · rw [hsq]; change 1 - (w 0 + w 2) - 1 ≤ w 2 - w 0; linarith
    · rw [hsq]; change w 2 - w 0 ≤ 1 - (1 - (w 0 + w 2)); linarith

/-- **Universal Corner-Chart Distance Bound from `parabLensBdry4D`**:
For any `0 < ε_c ≤ 1 / 20`, any `z ∈ Metric.closedBall 0 5`, and any `q ∈ parabLensBdry4D`:
`dist (close2CornerMap side (ε_c • z)) q ≥ ε_c * max (max |z 1| |z 3|) (|min (z 0) (z 2)| / 2)`.
In particular, EVERY point of `CliffordTorus 1`, `meridionalDiscA_opp 1`, and `meridionalDiscB_opp 1`
avoids `Metric.thickening r_e parabLensBdry4D` whenever `r_e ≤ ε_c / 100`! -/
lemma dist_close2CornerMap_parabLensBdry4D_ge (side : Bool) {ε_c : ℝ}
    (hε0 : 0 < ε_c) (hε20 : ε_c ≤ 1 / 20)
    {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 5)
    {q : Euc4} (hq : q ∈ parabLensBdry4D) :
    ε_c * max (max |z 1| |z 3|) (|min (z 0) (z 2)| / 2) ≤
      dist (close2CornerMap side (ε_c • z)) q := by
  have hz_norm : ‖z‖ ≤ 5 := mem_closedBall_zero_iff.mp hz
  have hcoord_le : ∀ i : Fin 4, |z i| ≤ 5 := fun i =>
    (show |z i| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i).trans hz_norm
  have hsum_abs : |z 0 + z 2| ≤ 10 :=
    (abs_add_le (z 0) (z 2)).trans (by linarith [hcoord_le 0, hcoord_le 2])
  have hrad_lo : 1 / 2 ≤ 1 - ε_c * (z 0 + z 2) := by
    have : ε_c * (z 0 + z 2) ≤ 1 / 2 := by
      have h1 := (abs_le.mp hsum_abs).2
      nlinarith only [h1, hε0, hε20]
    linarith
  have hrad_hi : 1 - ε_c * (z 0 + z 2) ≤ 3 / 2 := by
    have : -(1 / 2 : ℝ) ≤ ε_c * (z 0 + z 2) := by
      have h1 := (abs_le.mp hsum_abs).1
      nlinarith only [h1, hε0, hε20]
    linarith
  set y := close2CornerMap side (ε_c • z)
  have hy0 : y 0 = ε_c * z 3 := rfl
  have hy2 : y 2 = ε_c * (z 2 - z 0) := by change ε_c * z 2 - ε_c * z 0 = _; ring
  have hy3 : y 3 = ε_c * z 1 := rfl
  have hy1_sq : y 1 ^ 2 = 1 - ε_c * (z 0 + z 2) := by
    have hnn : 0 ≤ 1 - (ε_c * z 0 + ε_c * z 2) := by linarith
    cases side
    · change (-Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2))) ^ 2 = _; rw [neg_sq, Real.sq_sqrt hnn]; ring
    · change (Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2))) ^ 2 = _; rw [Real.sq_sqrt hnn]; ring
  have hy1_abs : |y 1| ≤ 2 := by
    have : |y 1| ^ 2 ≤ 2 ^ 2 := by rw [sq_abs, hy1_sq]; linarith
    nlinarith only [this, abs_nonneg (y 1)]
  have hdist_coord : ∀ i : Fin 4, |y i - q i| ≤ dist y q := fun i => by
    rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - q) i
  have h1 : ε_c * |z 1| ≤ dist y q := by
    have h := hdist_coord 3
    rw [hy3, hq.2.1, sub_zero, abs_mul, abs_of_pos hε0] at h; exact h
  have h3 : ε_c * |z 3| ≤ dist y q := by
    have h := hdist_coord 0
    rw [hy0, hq.1, sub_zero, abs_mul, abs_of_pos hε0] at h; exact h
  have hmin : ε_c * (|min (z 0) (z 2)| / 2) ≤ dist y q := by
    have hq_sum : q 1 ^ 2 + |q 2| = 1 := by
      have hq1_sq : q 1 ^ 2 ≤ 1 := by rw [← sq_abs (q 1)]; nlinarith only [hq.2.2.1, abs_nonneg (q 1)]
      rcases hq.2.2.2 with hF | hG
      · rw [hF, abs_of_nonpos (by linarith)]; ring
      · rw [hG, abs_of_nonneg (by linarith)]; ring
    have hy_sum : (y 1 ^ 2 + |y 2|) - 1 = -2 * ε_c * min (z 0) (z 2) := by
      rw [hy1_sq, hy2, abs_mul, abs_of_pos hε0]
      rcases le_total (z 0) (z 2) with hle | hle
      · rw [min_eq_left hle, abs_of_nonneg (by linarith)]; ring
      · rw [min_eq_right hle, abs_of_nonpos (by linarith)]; ring
    have hdiff_eq : |(y 1 ^ 2 + |y 2|) - (q 1 ^ 2 + |q 2|)| = 2 * ε_c * |min (z 0) (z 2)| := by
      rw [hq_sum, hy_sum, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hε0]
    have htri : |(y 1 ^ 2 + |y 2|) - (q 1 ^ 2 + |q 2|)| ≤ |y 1 ^ 2 - q 1 ^ 2| + |(|y 2| - |q 2|)| := by
      rw [show (y 1 ^ 2 + |y 2|) - (q 1 ^ 2 + |q 2|) = (y 1 ^ 2 - q 1 ^ 2) + (|y 2| - |q 2|) by ring]
      exact abs_add_le _ _
    have hsq_bnd : |y 1 ^ 2 - q 1 ^ 2| ≤ 3 * dist y q := by
      rw [show y 1 ^ 2 - q 1 ^ 2 = (y 1 + q 1) * (y 1 - q 1) by ring, abs_mul]
      have hadd : |y 1 + q 1| ≤ 3 := (abs_add_le (y 1) (q 1)).trans (by linarith [hy1_abs, hq.2.2.1])
      have hsub := hdist_coord 1
      nlinarith only [hadd, hsub, abs_nonneg (y 1 - q 1), dist_nonneg (x := y) (y := q)]
    have h2_bnd : |(|y 2| - |q 2|)| ≤ dist y q := (abs_abs_sub_abs_le_abs_sub (y 2) (q 2)).trans (hdist_coord 2)
    linarith only [hdiff_eq, htri, hsq_bnd, h2_bnd]
  rw [mul_max_of_nonneg _ _ hε0.le, mul_max_of_nonneg _ _ hε0.le]
  exact max_le (max_le h1 h3) hmin

lemma close2CornerMap_mem_source_of_closedBall {ε_c : ℝ} (hε0 : 0 < ε_c) (hε20 : ε_c ≤ 1 / 20)
    {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 5) :
    ε_c • z ∈ close2CornerSource := by
  have hz_norm : ‖z‖ ≤ 5 := mem_closedBall_zero_iff.mp hz
  have h0 : |z 0| ≤ 5 := (show |z 0| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0).trans hz_norm
  have h2 : |z 2| ≤ 5 := (show |z 2| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 2).trans hz_norm
  show ε_c * z 0 + ε_c * z 2 < 1
  nlinarith only [(abs_le.mp h0).2, (abs_le.mp h2).2, hε0, hε20]

lemma close2CornerMap_clifford_not_mem_thickening (side : Bool) {ε_c r_e : ℝ}
    (hε0 : 0 < ε_c) (hε20 : ε_c ≤ 1 / 20) (hr : r_e ≤ ε_c / 100)
    {z : Euc4} (hz : z ∈ DiffTop.CliffordTorus 1) :
    close2CornerMap side (ε_c • z) ∉ Metric.thickening r_e parabLensBdry4D := by
  rw [Metric.mem_thickening_iff]
  rintro ⟨q, hq, hlt⟩
  have hz5 : z ∈ Metric.closedBall (0 : Euc4) 5 := by
    rw [mem_closedBall_zero_iff]
    have hnsq : ‖z‖ ^ 2 = 2 := by
      rw [norm_sq_euc4]; linarith [hz.1, hz.2]
    nlinarith only [hnsq, norm_nonneg z]
  have hge := dist_close2CornerMap_parabLensBdry4D_ge side hε0 hε20 hz5 hq
  have hmax : (1 / 4 : ℝ) ≤ max (max |z 1| |z 3|) (|min (z 0) (z 2)| / 2) := by
    by_cases h1 : 1 / 2 ≤ |z 1|
    · exact (by linarith : (1 / 4 : ℝ) ≤ |z 1|).trans ((le_max_left _ _).trans (le_max_left _ _))
    · by_cases h3 : 1 / 2 ≤ |z 3|
      · exact (by linarith : (1 / 4 : ℝ) ≤ |z 3|).trans ((le_max_right _ _).trans (le_max_left _ _))
      · push Not at h1 h3
        have hz0 : 1 / 2 ≤ |z 0| := by
          have h1sq : z 1 ^ 2 < 1 / 4 := by rw [← sq_abs (z 1)]; nlinarith only [h1, abs_nonneg (z 1)]
          have h0sq : 3 / 4 < z 0 ^ 2 := by linarith [hz.1]
          rw [← sq_abs (z 0)] at h0sq; nlinarith only [h0sq, abs_nonneg (z 0)]
        have hz2 : 1 / 2 ≤ |z 2| := by
          have h3sq : z 3 ^ 2 < 1 / 4 := by rw [← sq_abs (z 3)]; nlinarith only [h3, abs_nonneg (z 3)]
          have h2sq : 3 / 4 < z 2 ^ 2 := by linarith [hz.2]
          rw [← sq_abs (z 2)] at h2sq; nlinarith only [h2sq, abs_nonneg (z 2)]
        have hmin : 1 / 2 ≤ |min (z 0) (z 2)| := by
          rcases le_total (z 0) (z 2) with hle | hle
          · rwa [min_eq_left hle]
          · rwa [min_eq_right hle]
        exact (by linarith : (1 / 4 : ℝ) ≤ |min (z 0) (z 2)| / 2).trans (le_max_right _ _)
  nlinarith only [hge, hmax, hlt, hr, hε0]

end CornerChart

/-! ## Section 2: Exact 2D Polar Curve Geometry & Relative Collar Excision Homeomorphism -/

section PolarExcision

/-- Lower bound `close2Rlo` for `‖close2RadU u‖` at `‖u‖ = 15 / 32` (`0 < close2Rlo < 1 / 8`). -/
def close2Rlo : ℝ := (15 / 32 : ℝ) * close2RadUFactor ((15 / 32 : ℝ) ^ 2)

lemma close2Rlo_pos_lt_eighth : 0 < close2Rlo ∧ close2Rlo < 1 / 8 := by
  unfold close2Rlo
  have hpos := (close2RadUFactor_pos_le ((15 / 32 : ℝ) ^ 2)).1
  have hmono : close2RadUFactor ((15 / 32 : ℝ) ^ 2) ≤ close2RadUFactor ((1 / 2 : ℝ) ^ 2) :=
    monotone_close2RadUFactor (by norm_num)
  have hf_half : close2RadUFactor ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by
    rw [close2RadUFactor_eq_exact (by norm_num) (by unfold close2RadUA; norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  exact ⟨by positivity, by nlinarith only [hmono, hf_half]⟩

lemma norm_close2RadU_gt_iff_lo {u : Euc 2} :
    close2Rlo < ‖close2RadU u‖ ↔ 15 / 32 < ‖u‖ := by
  unfold close2Rlo
  rw [norm_close2RadU_eq]
  constructor
  · intro hgt
    by_contra hle; push Not at hle
    have hmono := monotone_close2RadUFactor (show ‖u‖ ^ 2 ≤ (15 / 32 : ℝ) ^ 2 by nlinarith [norm_nonneg u])
    have hpos := (close2RadUFactor_pos_le (‖u‖ ^ 2)).1
    nlinarith [norm_nonneg u]
  · intro hgt
    have hmono := monotone_close2RadUFactor (show (15 / 32 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 by nlinarith [norm_nonneg u])
    have hpos := (close2RadUFactor_pos_le ((15 / 32 : ℝ) ^ 2)).1
    nlinarith [norm_nonneg u]

lemma norm_close2RadU_lt_iff_hi {u : Euc 2} :
    ‖close2RadU u‖ < 165 / 16 ↔ ‖u‖ < 33 / 32 := by
  constructor
  · intro hlt
    by_contra hge; push Not at hge
    rw [close2RadU_eq_ten (by linarith : (1 : ℝ) ≤ ‖u‖), norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hlt
    linarith
  · intro hlt
    rcases le_or_gt 1 ‖u‖ with h1 | h1
    · rw [close2RadU_eq_ten h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      linarith
    · have hle : ‖close2RadU u‖ ≤ 10 := norm_close2RadU_le_iff_one.mpr h1.le
      linarith

lemma surjective_close2RadU : Function.Surjective close2RadU := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by subst hy; simp [close2RadU]⟩
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let g : ℝ → ℝ := fun r => r * close2RadUFactor (r ^ 2)
    have hg_cont : Continuous g :=
      continuous_id.mul (contDiff_close2RadUFactor.continuous.comp (continuous_id.pow 2))
    have hg0 : g 0 = 0 := by simp [g]
    let R : ℝ := max 1 (‖y‖ / 10 + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_ge : ‖y‖ ≤ g R := by
      have hf : close2RadUFactor (R ^ 2) = 10 := by
        have h := congrArg norm (close2RadU_eq_ten (u := WithLp.toLp 2 ![R, 0]) (by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq (by linarith : 0 ≤ R)]; exact hR1))
        rw [norm_close2RadU_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h
        have hnr : ‖(WithLp.toLp 2 ![R, 0] : Euc 2)‖ = R := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq (by linarith : 0 ≤ R)]
        rw [hnr, mul_comm 10 R] at h
        exact mul_left_cancel₀ (by linarith : R ≠ 0) h
      show ‖y‖ ≤ R * close2RadUFactor (R ^ 2)
      rw [hf]
      have : ‖y‖ / 10 + 1 ≤ R := le_max_right _ _
      linarith
    have hmem : ‖y‖ ∈ Set.Icc (g 0) (g R) := ⟨by linarith [hg0], hR_ge⟩
    obtain ⟨r, ⟨hr0, _⟩, hgr⟩ := intermediate_value_Icc (by linarith : 0 ≤ R) hg_cont.continuousOn hmem
    refine ⟨(r / ‖y‖) • y, ?_⟩
    have hnr : ‖(r / ‖y‖) • y‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr0 hyn.le), div_mul_cancel₀ _ hyn.ne']
    unfold close2RadU
    rw [hnr, smul_smul, show close2RadUFactor (r ^ 2) * (r / ‖y‖) = g r / ‖y‖ by dsimp only [g]; ring,
      hgr, div_self hyn.ne', one_smul]

/-- Global homeomorphism `close2RadUHomeo : Euc 2 ≃ₜ Euc 2` with smooth forward map `close2RadU`. -/
def close2RadUHomeo : Euc 2 ≃ₜ Euc 2 :=
  close2HomeoOfSmoothBijective close2RadU contDiff_close2RadU
    ⟨injective_close2RadU, surjective_close2RadU⟩ bijective_fderiv_close2RadU

/-- Global homeomorphism `close2StraightenHomeo : Euc4 ≃ₜ Euc4` for `close2Straighten close2EtaH`. -/
def close2StraightenHomeo : Euc4 ≃ₜ Euc4 :=
  close2HomeoOfSmoothBijective (close2Straighten close2EtaH)
    (contDiff_close2Straighten close2EtaH_pos)
    ⟨injective_close2Straighten close2EtaH_pos (by linarith [close2EtaH_le_const]),
      surjective_close2Straighten close2EtaH_pos (by linarith [close2EtaH_le_const])⟩
    (bijective_fderiv_close2Straighten close2EtaH_pos (by linarith [close2EtaH_le_const]))

/-- Strict open-annulus preservation of `close2Straighten close2EtaH` for `r₁ ≤ 1 / 5` and `9 ≤ r₂`. -/
lemma close2Straighten_maps_open_shell {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁' : r₁ ≤ 1 / 5) (hr₂ : 9 ≤ r₂)
    (y : Euc4) :
    (r₁ ^ 2 < close2Straighten close2EtaH y 1 ^ 2 + close2Straighten close2EtaH y 2 ^ 2 ∧
      close2Straighten close2EtaH y 1 ^ 2 + close2Straighten close2EtaH y 2 ^ 2 < r₂ ^ 2) ↔
    (r₁ ^ 2 < y 1 ^ 2 + y 2 ^ 2 ∧ y 1 ^ 2 + y 2 ^ 2 < r₂ ^ 2) := by
  have hsh := close2Straighten_maps_shell close2EtaH_pos (by linarith [close2EtaH_le_const]) hr₁ hr₁' hr₂ y
  have hbd_lo : close2Straighten close2EtaH y 1 ^ 2 + close2Straighten close2EtaH y 2 ^ 2 = r₁ ^ 2 ↔
      y 1 ^ 2 + y 2 ^ 2 = r₁ ^ 2 := by
    constructor
    · intro hEq
      have hge := (hsh.mp ⟨hEq.ge, by nlinarith⟩).1
      have hle : y 1 ^ 2 + y 2 ^ 2 ≤ r₁ ^ 2 := by
        by_contra hgt; push Not at hgt
        have hfix := close2Straighten_eq_self_of_norm_le (η := close2EtaH)
          (y := close2Straighten close2EtaH y) (by nlinarith)
        have hinj := injective_close2Straighten close2EtaH_pos (by linarith [close2EtaH_le_const]) hfix
        rw [hinj] at hEq; linarith
      linarith
    · intro hEq
      rw [close2Straighten_eq_self_of_norm_le (by nlinarith)]; exact hEq
  have hbd_hi : close2Straighten close2EtaH y 1 ^ 2 + close2Straighten close2EtaH y 2 ^ 2 = r₂ ^ 2 ↔
      y 1 ^ 2 + y 2 ^ 2 = r₂ ^ 2 := by
    constructor
    · intro hEq
      have hle := (hsh.mp ⟨by nlinarith, hEq.le⟩).2
      have hge : r₂ ^ 2 ≤ y 1 ^ 2 + y 2 ^ 2 := by
        by_contra hlt; push Not at hlt
        have hfix := close2Straighten_eq_self_of_norm_ge (η := close2EtaH)
          (y := close2Straighten close2EtaH y) (by nlinarith)
        have hinj := injective_close2Straighten close2EtaH_pos (by linarith [close2EtaH_le_const]) hfix
        rw [hinj] at hEq; linarith
      linarith
    · intro hEq
      rw [close2Straighten_eq_self_of_norm_ge (by nlinarith)]; exact hEq
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h1', h2'⟩ := hsh.mp ⟨h1.le, h2.le⟩
    exact ⟨lt_of_le_of_ne h1' (fun he => ne_of_gt h1 (hbd_lo.mpr he.symm)),
      lt_of_le_of_ne h2' (fun he => ne_of_lt h2 (hbd_hi.mpr he))⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨h1', h2'⟩ := hsh.mpr ⟨h1.le, h2.le⟩
    exact ⟨lt_of_le_of_ne h1' (fun he => ne_of_gt h1 (hbd_lo.mp he.symm)),
      lt_of_le_of_ne h2' (fun he => ne_of_lt h2 (hbd_hi.mp he))⟩

/-! ### Part 2A: Exact Analytic Star-Shapedness of the Lens Top Arc `w₁ = close2G0 w₀` -/

/-- Exact derivative formula for `Real.smoothTransition` on `(0, 1)`. -/
lemma deriv_smoothTransition_eq_on_Ioo {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    deriv Real.smoothTransition u =
      (Real.exp (-u⁻¹) * Real.exp (-(1 - u)⁻¹) / (Real.exp (-u⁻¹) + Real.exp (-(1 - u)⁻¹)) ^ 2) *
        (u⁻¹ ^ 2 + (1 - u)⁻¹ ^ 2) := by
  set a := Real.exp (-u⁻¹)
  set b := Real.exp (-(1 - u)⁻¹)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hev : Real.smoothTransition =ᶠ[𝓝 u]
      fun s => Real.exp (-s⁻¹) / (Real.exp (-s⁻¹) + Real.exp (-(1 - s)⁻¹)) := by
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨h0, h1⟩) fun s hs => ?_
    change Real.smoothTransition s = _
    unfold Real.smoothTransition
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    simp only [expNegInvGlue, not_le.mpr hs.1, not_le.mpr hs1, ↓reduceIte]
  have hda : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹)) (a * u⁻¹ ^ 2) u := by
    have hinv : HasDerivAt (fun s : ℝ => -s⁻¹) (u⁻¹ ^ 2) u := by
      simpa using (hasDerivAt_inv h0.ne').fun_neg
    exact (Real.hasDerivAt_exp (-u⁻¹)).comp u hinv
  have hdb : HasDerivAt (fun s : ℝ => Real.exp (-(1 - s)⁻¹)) (-(b * (1 - u)⁻¹ ^ 2)) u := by
    have h1m : HasDerivAt (fun s : ℝ => 1 - s) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have hinv : HasDerivAt (fun s : ℝ => -(1 - s)⁻¹) (-(1 - u)⁻¹ ^ 2) u := by
      have h := (hasDerivAt_inv (by linarith : 1 - u ≠ 0)).comp u h1m
      have h' : HasDerivAt (fun s : ℝ => (1 - s)⁻¹) ((1 - u)⁻¹ ^ 2) u := by
        rw [show (1 - u)⁻¹ ^ 2 = -((1 - u) ^ 2)⁻¹ * -1 by field_simp [(by linarith : 1 - u ≠ 0)]]
        exact h
      simpa using h'.fun_neg
    rw [show -(b * (1 - u)⁻¹ ^ 2) = Real.exp (-(1 - u)⁻¹) * -(1 - u)⁻¹ ^ 2 by dsimp only [b]; ring]
    exact (Real.hasDerivAt_exp (-(1 - u)⁻¹)).comp u hinv
  have hdq := hda.fun_div (hda.fun_add hdb) (by positivity : a + b ≠ 0)
  rw [hev.deriv_eq, hdq.deriv]
  dsimp only [a, b]
  field_simp [(by positivity : Real.exp (-u⁻¹) + Real.exp (-(1 - u)⁻¹) ≠ 0)]
  ring

/-- Key radial-star-shapedness inequality on `u ∈ [1/2, 1]`:
`2 * smoothTransition u - 3/2 + 4 * (1 - u) * deriv smoothTransition u > 0`! -/
lemma close2_topArc_starShaped_ineq {u : ℝ} (hu_lo : 1 / 2 ≤ u) (hu_hi : u ≤ 1) :
    0 < (2 * Real.smoothTransition u - 3 / 2) + 4 * (1 - u) * deriv Real.smoothTransition u := by
  by_cases hu1 : u = 1
  · subst hu1
    have hst : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
    rw [hst]; norm_num
  have hlt1 : u < 1 := lt_of_le_of_ne hu_hi hu1
  have h0 : 0 < u := by linarith
  have h1u : 0 < 1 - u := by linarith
  have hst_dpos : 0 < deriv Real.smoothTransition u := deriv_smoothTransition_pos h0 hlt1
  by_cases h23 : 2 / 3 ≤ u
  · -- For `u ≥ 2 / 3`, `Real.smoothTransition u > 3 / 4`, so `2 * st u - 3/2 > 0`!
    have hst_gt : 3 / 4 < Real.smoothTransition u := by
      unfold Real.smoothTransition
      simp only [expNegInvGlue, not_le.mpr h0, not_le.mpr h1u, ↓reduceIte]
      have hpos : 0 < Real.exp (-u⁻¹) + Real.exp (-(1 - u)⁻¹) := by positivity
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hpos]
      have hdiff : (3 / 2 : ℝ) ≤ (1 - u)⁻¹ - u⁻¹ := by
        have h1' : (3 : ℝ) ≤ (1 - u)⁻¹ := (le_inv_comm₀ (by norm_num) h1u).mpr (by linarith)
        have h2' : u⁻¹ ≤ 3 / 2 := (inv_le_comm₀ h0 (by norm_num)).mpr (by linarith)
        linarith
      have hexp3 : (3 : ℝ) < Real.exp ((1 - u)⁻¹ - u⁻¹) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 4
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have h3lt : (3 : ℝ) < Real.exp (3 / 2) := by linarith
        exact h3lt.trans_le (Real.exp_le_exp.mpr hdiff)
      have hmul := mul_lt_mul_of_pos_right hexp3 (Real.exp_pos (-(1 - u)⁻¹))
      rw [← Real.exp_add, show (1 - u)⁻¹ - u⁻¹ + -(1 - u)⁻¹ = -u⁻¹ by ring] at hmul
      linarith
    have h4nn : 0 ≤ 4 * (1 - u) * deriv Real.smoothTransition u := by positivity
    linarith
  · push Not at h23
    -- On `1/2 ≤ u < 2/3`: `st u ≥ 1/2`, `4(1 - u) ≥ 4/3`, `u⁻² + (1-u)⁻² ≥ 25/4`, and `a b / (a + b)² > 5/36`!
    have hst_ge : 1 / 2 ≤ Real.smoothTransition u := by
      have hmono := monotone_of_deriv_nonneg
        (fun t => (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t)
        (fun t => by
          by_cases ht0 : t ≤ 0
          · rcases lt_or_eq_of_le ht0 with hlt | rfl
            · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
                Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs => Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
              rw [hev.deriv_eq, deriv_const]
            · have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 0
              have hd_left : HasDerivWithinAt Real.smoothTransition 0 (Set.Iio 0) 0 :=
                (hasDerivWithinAt_const (0 : ℝ) (Set.Iio 0) (0 : ℝ)).congr
                  (fun s hs => Real.smoothTransition.zero_of_nonpos (le_of_lt hs))
                  (Real.smoothTransition.zero_of_nonpos le_rfl)
              have hEq : deriv Real.smoothTransition 0 = 0 :=
                ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iio 0)).derivWithin
                  (uniqueDiffWithinAt_Iio 0)).symm.trans (hd_left.derivWithin (uniqueDiffWithinAt_Iio 0))
              rw [hEq]
          · push Not at ht0
            by_cases ht1 : 1 ≤ t
            · rcases lt_or_eq_of_le ht1 with hgt | rfl
              · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
                  Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs => Real.smoothTransition.one_of_one_le (le_of_lt hs)
                rw [hev.deriv_eq, deriv_const]
              · have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 1
                have hd_right : HasDerivWithinAt Real.smoothTransition 0 (Set.Ioi 1) 1 :=
                  (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi 1) (1 : ℝ)).congr
                    (fun s hs => Real.smoothTransition.one_of_one_le (le_of_lt hs))
                    (Real.smoothTransition.one_of_one_le le_rfl)
                have hEq : deriv Real.smoothTransition 1 = 0 :=
                  ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 1)).derivWithin
                    (uniqueDiffWithinAt_Ioi 1)).symm.trans (hd_right.derivWithin (uniqueDiffWithinAt_Ioi 1))
                rw [hEq]
            · push Not at ht1; exact (deriv_smoothTransition_pos ht0 ht1).le)
      have := hmono hu_lo
      rwa [smoothTransition_half] at this
    rw [deriv_smoothTransition_eq_on_Ioo h0 hlt1]
    set a := Real.exp (-u⁻¹)
    set b := Real.exp (-(1 - u)⁻¹)
    have ha : 0 < a := Real.exp_pos _
    have hb : 0 < b := Real.exp_pos _
    have hu_inv : (3 / 2 : ℝ) ≤ u⁻¹ := (le_inv_comm₀ (by norm_num) h0).mpr (by linarith)
    have h1u_inv_lo : (2 : ℝ) ≤ (1 - u)⁻¹ := (le_inv_comm₀ (by norm_num) h1u).mpr (by linarith)
    have h1u_inv_hi : (1 - u)⁻¹ ≤ 3 := (inv_le_comm₀ h1u (by norm_num)).mpr (by linarith)
    have hsum_sq : (25 / 4 : ℝ) ≤ u⁻¹ ^ 2 + (1 - u)⁻¹ ^ 2 := by nlinarith only [hu_inv, h1u_inv_lo]
    have hba_le1 : b / a ≤ 1 := by
      rw [div_le_one ha]
      dsimp only [a, b]; apply Real.exp_le_exp.mpr
      have : u⁻¹ ≤ (1 - u)⁻¹ := (inv_le_inv₀ h0 h1u).mpr (by linarith)
      linarith
    have hba_ge : (1 / 5 : ℝ) ≤ b / a := by
      have hexp_le5 : Real.exp (3 / 2 : ℝ) ≤ 5 := by
        have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp (3 / 2 : ℝ) ^ 2 < 25 := by
          rw [hsq]
          have h1 : Real.exp 1 ^ 3 < (272 / 100 : ℝ) ^ 3 :=
            pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
          linarith [show (272 / 100 : ℝ) ^ 3 < 25 by norm_num]
        nlinarith only [hlt, Real.exp_pos (3 / 2 : ℝ)]
      have hdiff : -(3 / 2 : ℝ) ≤ -(1 - u)⁻¹ - (-u⁻¹) := by linarith
      have h1 : (1 / 5 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ)) := by
        rw [Real.exp_neg, one_div]
        exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp_le5
      have h2 : Real.exp (-(3 / 2 : ℝ)) ≤ b / a := by
        dsimp only [a, b]; rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr hdiff
      linarith
    have hab_ge : (5 / 36 : ℝ) ≤ a * b / (a + b) ^ 2 := by
      set r := b / a
      have hr_eq : a * b / (a + b) ^ 2 = r / (1 + r) ^ 2 := by
        dsimp only [r]; field_simp [ha.ne', (by positivity : a + b ≠ 0)]
      rw [hr_eq, le_div_iff₀ (by positivity)]
      have hfact : (36 * r - 5 * (1 + r) ^ 2) = (5 * r - 1) * (5 - r) := by ring
      nlinarith only [hfact, hba_ge, hba_le1]
    have hprod : (1 / 2 : ℝ) < 4 * (1 - u) * ((a * b / (a + b) ^ 2) * (u⁻¹ ^ 2 + (1 - u)⁻¹ ^ 2)) := by
      have h4u : (4 / 3 : ℝ) < 4 * (1 - u) := by linarith
      have h1 : (5 / 36 : ℝ) * (25 / 4) ≤ (a * b / (a + b) ^ 2) * (u⁻¹ ^ 2 + (1 - u)⁻¹ ^ 2) :=
        mul_le_mul hab_ge hsum_sq (by norm_num) (by positivity)
      nlinarith only [h4u, h1]
    linarith only [hst_ge, hprod]

/-- Positive radial norm along `C_G`: `√(w₀² + close2G0 w₀²) ≥ 1/4` for all `w₀ : ℝ`! -/
lemma close2G0_rad_ge_quarter (w₀ : ℝ) : (1 / 4 : ℝ) ≤ Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2) := by
  refine (Real.le_sqrt (by norm_num) (by positivity)).mpr ?_
  by_cases hw : 1 / 16 ≤ w₀ ^ 2
  · nlinarith only [hw, sq_nonneg (close2G0 w₀)]
  · push Not at hw
    have hu : 4 / 5 ≤ 1 - w₀ ^ 2 := by linarith
    have hst := smoothTransition_ge_nine_tenths hu
    have hg : (3 / 10 : ℝ) ≤ close2G0 w₀ := by unfold close2G0; linarith
    nlinarith only [hg, sq_nonneg w₀]

/-- Upper bound `√(w₀² + close2G0 w₀²) ≤ √(3/4)` on `|w₀| ≤ √(1/2)`. -/
lemma close2G0_rad_le_on_lens {w₀ : ℝ} (hw : w₀ ^ 2 ≤ 1 / 2) :
    Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2) ≤ Real.sqrt (3 / 4) := by
  apply Real.sqrt_le_sqrt
  have hst_lo : 1 / 2 ≤ Real.smoothTransition (1 - w₀ ^ 2) := by
    have hmono := monotone_of_deriv_nonneg
      (fun t => (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t)
      (fun t => by
        by_cases ht0 : t ≤ 0
        · rcases lt_or_eq_of_le ht0 with hlt | rfl
          · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
              Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs => Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
            rw [hev.deriv_eq, deriv_const]
          · have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 0
            have hd_left : HasDerivWithinAt Real.smoothTransition 0 (Set.Iio 0) 0 :=
              (hasDerivWithinAt_const (0 : ℝ) (Set.Iio 0) (0 : ℝ)).congr
                (fun s hs => Real.smoothTransition.zero_of_nonpos (le_of_lt hs))
                (Real.smoothTransition.zero_of_nonpos le_rfl)
            have hEq : deriv Real.smoothTransition 0 = 0 :=
              ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iio 0)).derivWithin
                (uniqueDiffWithinAt_Iio 0)).symm.trans (hd_left.derivWithin (uniqueDiffWithinAt_Iio 0))
            rw [hEq]
        · push Not at ht0
          by_cases ht1 : 1 ≤ t
          · rcases lt_or_eq_of_le ht1 with hgt | rfl
            · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
                Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs => Real.smoothTransition.one_of_one_le (le_of_lt hs)
              rw [hev.deriv_eq, deriv_const]
            · have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 1
              have hd_right : HasDerivWithinAt Real.smoothTransition 0 (Set.Ioi 1) 1 :=
                (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi 1) (1 : ℝ)).congr
                  (fun s hs => Real.smoothTransition.one_of_one_le (le_of_lt hs))
                  (Real.smoothTransition.one_of_one_le le_rfl)
              have hEq : deriv Real.smoothTransition 1 = 0 :=
                ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 1)).derivWithin
                  (uniqueDiffWithinAt_Ioi 1)).symm.trans (hd_right.derivWithin (uniqueDiffWithinAt_Ioi 1))
              rw [hEq]
          · push Not at ht1; exact (deriv_smoothTransition_pos ht0 ht1).le)
    have := hmono (by linarith : (1 / 2 : ℝ) ≤ 1 - w₀ ^ 2)
    rwa [smoothTransition_half] at this
  have hst_hi := Real.smoothTransition.le_one (1 - w₀ ^ 2)
  have hg_lo : -1 / 2 ≤ close2G0 w₀ := by unfold close2G0; linarith
  have hg_hi : close2G0 w₀ ≤ 1 / 2 := by unfold close2G0; linarith
  nlinarith only [hw, hg_lo, hg_hi]

/-- Polar angle coordinate `s_top(w₀) = close2G0 w₀ / √(w₀² + close2G0 w₀²)` along the top arc of the lens. -/
def close2TopS (w₀ : ℝ) : ℝ :=
  close2G0 w₀ / Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2)

lemma continuous_close2TopS : Continuous close2TopS := by
  refine contDiff_close2G0.continuous.div
    (Real.continuous_sqrt.comp ((continuous_id.pow 2).add (contDiff_close2G0.continuous.pow 2))) ?_
  intro w₀; linarith [close2G0_rad_ge_quarter w₀]

lemma close2TopS_zero : close2TopS 0 = 1 := by
  have hg0 : close2G0 0 = 1 / 2 := by
    unfold close2G0; norm_num [Real.smoothTransition.one_of_one_le le_rfl]
  unfold close2TopS; rw [hg0, zero_pow (by norm_num), zero_add, Real.sqrt_sq (by norm_num)]
  norm_num

lemma close2TopS_corner : close2TopS (Real.sqrt (1 / 2)) = -(Real.sqrt 3)⁻¹ := by
  have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hg : close2G0 (Real.sqrt (1 / 2)) = -1 / 2 := by
    unfold close2G0; rw [hsq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smoothTransition_half]; ring
  unfold close2TopS
  rw [hsq, hg]
  have hrad : Real.sqrt (1 / 2 + (-1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    rw [show (1 / 2 : ℝ) + (-1 / 2) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hrad]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs3]

/-- `close2TopS` is strictly decreasing on `[0, √(1/2)]`! -/
lemma strictAntiOn_close2TopS : StrictAntiOn close2TopS (Set.Icc 0 (Real.sqrt (1 / 2))) := by
  have hderiv_neg : ∀ w₀ ∈ Set.Ioo (0 : ℝ) (Real.sqrt (1 / 2)), deriv close2TopS w₀ < 0 := by
    intro w₀ ⟨h0, h1⟩
    have hw_sq_lt : w₀ ^ 2 < 1 / 2 := by
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith only [h0, h1, this]
    have hrad_pos : 0 < Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2) :=
      lt_of_lt_of_le (by norm_num) (close2G0_rad_ge_quarter w₀)
    have hsum_pos : 0 < w₀ ^ 2 + close2G0 w₀ ^ 2 := by
      have := close2G0_rad_ge_quarter w₀
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ w₀ ^ 2 + close2G0 w₀ ^ 2)
      nlinarith only [this, hsq]
    have hdg : HasDerivAt close2G0 (-4 * w₀ * deriv Real.smoothTransition (1 - w₀ ^ 2)) w₀ := by
      have hst_d := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (1 - w₀ ^ 2)).hasDerivAt
      have harg : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * w₀) w₀ := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * w₀) w₀ := by simpa using hasDerivAt_pow 2 w₀
        rw [show (-2 * w₀ : ℝ) = 0 - 2 * w₀ by ring]
        exact (hasDerivAt_const w₀ (1 : ℝ)).fun_sub hsq
      have hcomp := (hst_d.comp w₀ harg).const_mul 2
      have hsub := hcomp.sub_const (3 / 2 : ℝ)
      rw [show (-4 * w₀ * deriv Real.smoothTransition (1 - w₀ ^ 2) : ℝ) =
          2 * (deriv Real.smoothTransition (1 - w₀ ^ 2) * (-2 * w₀)) by ring]
      exact hsub
    have hdsq : HasDerivAt (fun t : ℝ => t ^ 2 + close2G0 t ^ 2)
        (2 * w₀ + 2 * close2G0 w₀ * (-4 * w₀ * deriv Real.smoothTransition (1 - w₀ ^ 2))) w₀ := by
      have h1' : HasDerivAt (fun t : ℝ => t ^ 2) (2 * w₀) w₀ := by simpa using hasDerivAt_pow 2 w₀
      have h2' : HasDerivAt (fun t : ℝ => close2G0 t ^ 2)
          (2 * close2G0 w₀ ^ 1 * (-4 * w₀ * deriv Real.smoothTransition (1 - w₀ ^ 2))) w₀ :=
        hdg.pow 2
      simpa [pow_one] using h1'.fun_add h2'
    have hdrad := hdsq.sqrt hsum_pos.ne'
    have hdt := hdg.fun_div hdrad hrad_pos.ne'
    rw [show deriv close2TopS w₀ = _ from hdt.deriv]
    have hnum_eq :
        ((-4 * w₀ * deriv Real.smoothTransition (1 - w₀ ^ 2)) * Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2) -
          close2G0 w₀ * ((2 * w₀ + 2 * close2G0 w₀ * (-4 * w₀ * deriv Real.smoothTransition (1 - w₀ ^ 2))) /
            (2 * Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2)))) /
          Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2) ^ 2 =
        -(w₀ * (close2G0 w₀ + 4 * w₀ ^ 2 * deriv Real.smoothTransition (1 - w₀ ^ 2))) /
          ((w₀ ^ 2 + close2G0 w₀ ^ 2) * Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2)) := by
      have hsq : Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2) ^ 2 = w₀ ^ 2 + close2G0 w₀ ^ 2 :=
        Real.sq_sqrt hsum_pos.le
      field_simp [hrad_pos.ne', hsum_pos.ne']
      rw [hsq]; ring
    rw [hnum_eq, neg_div, neg_lt_zero]
    have hstar := close2_topArc_starShaped_ineq (u := 1 - w₀ ^ 2) (by linarith) (by nlinarith [sq_nonneg w₀])
    have hstar' : 0 < close2G0 w₀ + 4 * w₀ ^ 2 * deriv Real.smoothTransition (1 - w₀ ^ 2) := by
      unfold close2G0; linarith
    exact div_pos (mul_pos h0 hstar') (mul_pos hsum_pos hrad_pos)
  exact strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_close2TopS.continuousOn (by
    intro w₀ hw₀; rw [interior_Icc] at hw₀; exact hderiv_neg w₀ hw₀)

/-- Continuous strictly-decreasing inverse `close2TopW0 : [-1/√3, 1] → [0, √(1/2)]` of `close2TopS`. -/
def close2TopW0Homeo : Set.Icc (0 : ℝ) (Real.sqrt (1 / 2)) ≃ₜ Set.Icc (-(Real.sqrt 3)⁻¹) 1 := by
  have himg : close2TopS '' Set.Icc (0 : ℝ) (Real.sqrt (1 / 2)) = Set.Icc (-(Real.sqrt 3)⁻¹) 1 := by
    apply Set.Subset.antisymm
    · rintro s ⟨w₀, ⟨h0, h1⟩, rfl⟩
      exact ⟨(strictAntiOn_close2TopS.antitoneOn ⟨h0, h1⟩ ⟨by positivity, le_rfl⟩ h1).trans_eq' close2TopS_corner,
        (strictAntiOn_close2TopS.antitoneOn ⟨le_rfl, by positivity⟩ ⟨h0, h1⟩ h0).trans_eq close2TopS_zero⟩
    · intro s ⟨hs_lo, hs_hi⟩
      have hmem : s ∈ Set.Icc (close2TopS (Real.sqrt (1 / 2))) (close2TopS 0) := by
        rw [close2TopS_corner, close2TopS_zero]; exact ⟨hs_lo, hs_hi⟩
      exact intermediate_value_Icc' (Real.sqrt_nonneg _) continuous_close2TopS.continuousOn hmem
  have hbij : Set.BijOn close2TopS (Set.Icc (0 : ℝ) (Real.sqrt (1 / 2))) (Set.Icc (-(Real.sqrt 3)⁻¹) 1) :=
    ⟨fun w₀ hw₀ => himg ▸ Set.mem_image_of_mem _ hw₀, strictAntiOn_close2TopS.injOn,
      fun s hs => by rwa [← himg] at hs⟩
  haveI : CompactSpace (Set.Icc (0 : ℝ) (Real.sqrt (1 / 2))) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv close2TopS)
    (Continuous.subtype_mk (continuous_close2TopS.comp continuous_subtype_val) _)

/-- Exact star-shaped lens boundary radius `ρ_lens(s)` on `s ∈ [-1, 1]`:
- equals `-1 / (2 s)` on `s ∈ [-1, -1/√3]` (bottom arc `w₁ = -1/2`),
- equals `√(w₀(s)² + close2G0(w₀(s))²)` on `s ∈ [-1/√3, 1]` (top arc `w₁ = close2G0 w₀`). -/
def close2RhoLens (s : ℝ) : ℝ :=
  if h : s ≤ -(Real.sqrt 3)⁻¹ then -1 / (2 * s)
  else
    let s' := min 1 (max (-(Real.sqrt 3)⁻¹) s)
    let w₀ := (close2TopW0Homeo.symm ⟨s', ⟨le_min (by
      have : (0 : ℝ) < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)); linarith) (le_max_left _ _),
      min_le_left _ _⟩⟩).1
    Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2)

lemma close2RhoLens_eq_bot {s : ℝ} (hs : s ≤ -(Real.sqrt 3)⁻¹) :
    close2RhoLens s = -1 / (2 * s) := dite_eq_left.mpr fun _ => rfl

lemma close2TopW0Homeo_symm_corner :
    (close2TopW0Homeo.symm ⟨-(Real.sqrt 3)⁻¹, ⟨le_rfl, by
      have : (0 : ℝ) < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)); linarith⟩⟩).1 =
    Real.sqrt (1 / 2) := by
  have h : close2TopW0Homeo ⟨Real.sqrt (1 / 2), ⟨Real.sqrt_nonneg _, le_rfl⟩⟩ =
      ⟨-(Real.sqrt 3)⁻¹, ⟨le_rfl, by
        have : (0 : ℝ) < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)); linarith⟩⟩ := by
    apply Subtype.ext; exact close2TopS_corner
  simpa using congrArg Subtype.val (close2TopW0Homeo.symm_apply_eq.mpr h.symm)

lemma close2RhoLens_eq_top {s : ℝ} (hlo : -(Real.sqrt 3)⁻¹ ≤ s) (hhi : s ≤ 1) :
    let w₀ := (close2TopW0Homeo.symm ⟨s, ⟨hlo, hhi⟩⟩).1
    close2RhoLens s = Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2) := by
  intro w₀
  by_cases heq : s = -(Real.sqrt 3)⁻¹
  · subst heq
    rw [close2RhoLens_eq_bot le_rfl]
    have hw0 : w₀ = Real.sqrt (1 / 2) := close2TopW0Homeo_symm_corner
    rw [hw0]
    have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hg : close2G0 (Real.sqrt (1 / 2)) = -1 / 2 := by
      unfold close2G0; rw [hsq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smoothTransition_half]; ring
    rw [hsq, hg, show (1 / 2 : ℝ) + (-1 / 2) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs3]
  · have hgt : ¬ s ≤ -(Real.sqrt 3)⁻¹ := not_le.mpr (lt_of_le_of_ne hlo (Ne.symm heq))
    unfold close2RhoLens; rw [dite_eq_right.mpr (fun h => absurd h hgt)]
    have hs' : min 1 (max (-(Real.sqrt 3)⁻¹) s) = s := by rw [max_eq_right hlo, min_eq_right hhi]
    congr 2; exact congrArg (fun x : Set.Icc (-(Real.sqrt 3)⁻¹) 1 => (close2TopW0Homeo.symm x).1) (Subtype.ext hs')

lemma continuousOn_close2RhoLens : ContinuousOn close2RhoLens (Set.Icc (-1 : ℝ) 1) := by
  set c := -(Real.sqrt 3)⁻¹
  have hc_neg : c < 0 := neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
  have hc_gt : -1 < c := by
    have : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
    linarith
  have h1 : ContinuousOn (fun s : ℝ => -1 / (2 * s)) (Set.Icc (-1 : ℝ) c) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id) (fun s hs => by linarith [hs.2])
  have htop_cont : Continuous (fun s : ℝ =>
      let s' := min 1 (max c s)
      let w₀ := (close2TopW0Homeo.symm ⟨s', ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩⟩).1
      Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2)) := by
    have hs'_cont : Continuous (fun s : ℝ => (⟨min 1 (max c s),
        ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩⟩ : Set.Icc c 1)) :=
      Continuous.subtype_mk (continuous_const.min (continuous_const.max continuous_id)) _
    have hw_cont : Continuous (fun s : ℝ => (close2TopW0Homeo.symm
        ⟨min 1 (max c s), ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩⟩).1) :=
      continuous_subtype_val.comp (close2TopW0Homeo.symm.continuous.comp hs'_cont)
    exact Real.continuous_sqrt.comp ((hw_cont.pow 2).add (contDiff_close2G0.continuous.comp hw_cont |>.pow 2))
  have hU : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) c ∪ Set.Icc c 1 := by
    ext s; simp only [Set.mem_Icc, Set.mem_union]; constructor
    · intro ⟨hlo, hhi⟩; rcases le_or_gt s c with h | h; exact Or.inl ⟨hlo, h⟩; exact Or.inr ⟨h.le, hhi⟩
    · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩) <;> constructor <;> linarith
  rw [hU]
  have hleft : ContinuousOn close2RhoLens (Set.Icc (-1 : ℝ) c) :=
    h1.congr (fun s hs => close2RhoLens_eq_bot hs.2)
  have hright : ContinuousOn close2RhoLens (Set.Icc c 1) :=
    htop_cont.continuousOn.congr (fun s hs => by
      rw [close2RhoLens_eq_top hs.1 hs.2]
      have hs' : min 1 (max c s) = s := by rw [max_eq_right hs.1, min_eq_right hs.2]
      congr 2; exact congrArg (fun x : Set.Icc c 1 => (close2TopW0Homeo.symm x).1) (Subtype.ext hs').symm)
  exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

lemma close2RhoLens_bounds {s : ℝ} (hlo : -1 ≤ s) (hhi : s ≤ 1) :
    (1 / 4 : ℝ) ≤ close2RhoLens s ∧ close2RhoLens s ≤ Real.sqrt (3 / 4) := by
  by_cases hbot : s ≤ -(Real.sqrt 3)⁻¹
  · rw [close2RhoLens_eq_bot hbot]
    have hneg : s < 0 := lt_of_le_of_lt hbot (neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))))
    have h2s_neg : 2 * s < 0 := by linarith
    constructor
    · rw [le_div_iff_of_neg h2s_neg]; linarith
    · rw [div_le_iff_of_neg h2s_neg]
      have hrad : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
        rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [hrad]
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hmul : -1 ≥ Real.sqrt 3 * s := by
        have := mul_le_mul_of_nonneg_left hbot hs3.le
        rwa [mul_neg, mul_inv_cancel₀ hs3.ne'] at this
      linarith
  · push Not at hbot
    rw [close2RhoLens_eq_top hbot.le hhi]
    set w₀ := (close2TopW0Homeo.symm ⟨s, ⟨hbot.le, hhi⟩⟩).1
    have hw_mem := (close2TopW0Homeo.symm ⟨s, ⟨hbot.le, hhi⟩⟩).2
    have hw_sq : w₀ ^ 2 ≤ 1 / 2 := by
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith only [hw_mem.1, hw_mem.2, this]
    exact ⟨close2G0_rad_ge_quarter w₀, close2G0_rad_le_on_lens hw_sq⟩

/-- `close2RhoLens` is strictly decreasing on `[-1/√3, 0]`! -/
lemma close2RhoLens_strictAnti_on_neg :
    StrictAntiOn close2RhoLens (Set.Icc (-(Real.sqrt 3)⁻¹) 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hhi1 : s₁ ≤ 1 := hs₁.2.trans zero_le_one
  have hhi2 : s₂ ≤ 1 := hs₂.2.trans zero_le_one
  rw [close2RhoLens_eq_top hs₁.1 hhi1, close2RhoLens_eq_top hs₂.1 hhi2]
  set w₁ := (close2TopW0Homeo.symm ⟨s₁, ⟨hs₁.1, hhi1⟩⟩).1
  set w₂ := (close2TopW0Homeo.symm ⟨s₂, ⟨hs₂.1, hhi2⟩⟩).1
  have hw1_mem := (close2TopW0Homeo.symm ⟨s₁, ⟨hs₁.1, hhi1⟩⟩).2
  have hw2_mem := (close2TopW0Homeo.symm ⟨s₂, ⟨hs₂.1, hhi2⟩⟩).2
  have hs1_eq : close2TopS w₁ = s₁ := congrArg Subtype.val (close2TopW0Homeo.apply_symm_apply _)
  have hs2_eq : close2TopS w₂ = s₂ := congrArg Subtype.val (close2TopW0Homeo.apply_symm_apply _)
  have hw_lt : w₂ < w₁ := by
    by_contra hle; push Not at hle
    have := strictAntiOn_close2TopS.antitoneOn hw1_mem hw2_mem hle
    rw [hs1_eq, hs2_eq] at this; linarith
  have hg1_np : close2G0 w₁ ≤ 0 := by
    have hrad : 0 < Real.sqrt (w₁ ^ 2 + close2G0 w₁ ^ 2) :=
      lt_of_lt_of_le (by norm_num) (close2G0_rad_ge_quarter w₁)
    have hdiv : close2G0 w₁ / Real.sqrt (w₁ ^ 2 + close2G0 w₁ ^ 2) ≤ 0 := by
      change close2TopS w₁ ≤ 0; rw [hs1_eq]; exact hs₁.2
    by_contra hgt; push Not at hgt; linarith [div_pos hgt hrad]
  have hg2_np : close2G0 w₂ ≤ 0 := by
    have hrad : 0 < Real.sqrt (w₂ ^ 2 + close2G0 w₂ ^ 2) :=
      lt_of_lt_of_le (by norm_num) (close2G0_rad_ge_quarter w₂)
    have hdiv : close2G0 w₂ / Real.sqrt (w₂ ^ 2 + close2G0 w₂ ^ 2) ≤ 0 := by
      change close2TopS w₂ ≤ 0; rw [hs2_eq]; exact hs₂.2
    by_contra hgt; push Not at hgt; linarith [div_pos hgt hrad]
  have hg_le : close2G0 w₁ ≤ close2G0 w₂ := by
    unfold close2G0
    have hmono := monotone_of_deriv_nonneg
      (fun t => (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t)
      (fun t => by
        by_cases ht0 : t ≤ 0
        · rcases lt_or_eq_of_le ht0 with hlt' | rfl
          · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
              Filter.mem_of_superset (Iio_mem_nhds hlt') fun s hs => Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
            rw [hev.deriv_eq, deriv_const]
          · have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 0
            have hd_left : HasDerivWithinAt Real.smoothTransition 0 (Set.Iio 0) 0 :=
              (hasDerivWithinAt_const (0 : ℝ) (Set.Iio 0) (0 : ℝ)).congr
                (fun s hs => Real.smoothTransition.zero_of_nonpos (le_of_lt hs))
                (Real.smoothTransition.zero_of_nonpos le_rfl)
            have hEq : deriv Real.smoothTransition 0 = 0 :=
              ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iio 0)).derivWithin
                (uniqueDiffWithinAt_Iio 0)).symm.trans (hd_left.derivWithin (uniqueDiffWithinAt_Iio 0))
            rw [hEq]
        · push Not at ht0
          by_cases ht1 : 1 ≤ t
          · rcases lt_or_eq_of_le ht1 with hgt' | rfl
            · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
                Filter.mem_of_superset (Ioi_mem_nhds hgt') fun s hs => Real.smoothTransition.one_of_one_le (le_of_lt hs)
              rw [hev.deriv_eq, deriv_const]
            · have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 1
              have hd_right : HasDerivWithinAt Real.smoothTransition 0 (Set.Ioi 1) 1 :=
                (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi 1) (1 : ℝ)).congr
                  (fun s hs => Real.smoothTransition.one_of_one_le (le_of_lt hs))
                  (Real.smoothTransition.one_of_one_le le_rfl)
              have hEq : deriv Real.smoothTransition 1 = 0 :=
                ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 1)).derivWithin
                  (uniqueDiffWithinAt_Ioi 1)).symm.trans (hd_right.derivWithin (uniqueDiffWithinAt_Ioi 1))
              rw [hEq]
          · push Not at ht1; exact (deriv_smoothTransition_pos ht0 ht1).le)
    have hsq_le : 1 - w₁ ^ 2 ≤ 1 - w₂ ^ 2 := by nlinarith only [hw_lt, hw1_mem.1, hw2_mem.1]
    linarith [hmono hsq_le]
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith only [hw_lt, hw1_mem.1, hw2_mem.1, hg1_np, hg2_np, hg_le]

/-! ### Part 2B: Radial Map `close2V1OfRS`, Monotonicity Along Outer Legs, & Angular Map -/

/-- Step 1 piecewise-linear radial map `v₁(r, s) ∈ (-9/8, 9/8)` for `r ∈ (close2Rlo, 165/16)`,
sending `close2Rlo ↦ -9/8`, `1/8 ↦ -1`, `close2RhoLens s ↦ 0`, `10 ↦ +1`, `165/16 ↦ +9/8`. -/
def close2V1OfRS (r s : ℝ) : ℝ :=
  if r ≤ 1 / 8 then -1 - (1 / 8) * ((1 / 8 - r) / (1 / 8 - close2Rlo))
  else if r ≤ close2RhoLens s then -((close2RhoLens s - r) / (close2RhoLens s - 1 / 8))
  else if r ≤ 10 then (r - close2RhoLens s) / (10 - close2RhoLens s)
  else 1 + (1 / 8) * ((r - 10) / (165 / 16 - 10))

/-- Inverse radial map `r(v₁, s)` for `v₁ ∈ (-9/8, 9/8)`. -/
def close2ROfV1S (v₁ s : ℝ) : ℝ :=
  if v₁ ≤ -1 then 1 / 8 + (v₁ + 1) * 8 * (1 / 8 - close2Rlo)
  else if v₁ ≤ 0 then 1 / 8 + (v₁ + 1) * (close2RhoLens s - 1 / 8)
  else if v₁ ≤ 1 then close2RhoLens s + v₁ * (10 - close2RhoLens s)
  else 10 + (v₁ - 1) * 8 * (165 / 16 - 10)

lemma close2V1OfRS_range {r s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1)
    (hr1 : close2Rlo < r) (hr2 : r < 165 / 16) :
    -9 / 8 < close2V1OfRS r s ∧ close2V1OfRS r s < 9 / 8 := by
  obtain ⟨hρ_lo, hρ_hi⟩ := close2RhoLens_bounds hs1 hs2
  have hρ_lt1 : close2RhoLens s < 1 := lt_of_le_of_lt hρ_hi (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hRlo_lt := close2Rlo_pos_lt_eighth.2
  unfold close2V1OfRS
  split_ifs with h1 h2 h3
  · have hpos : 0 < 1 / 8 - close2Rlo := by linarith
    have hdiv_lt : (1 / 8 - r) / (1 / 8 - close2Rlo) < 1 := (div_lt_one hpos).mpr (by linarith)
    have hdiv_nn : 0 ≤ (1 / 8 - r) / (1 / 8 - close2Rlo) := div_nonneg (by linarith) hpos.le
    constructor <;> linarith
  · have hpos : 0 < close2RhoLens s - 1 / 8 := by linarith
    have hdiv_lt : (close2RhoLens s - r) / (close2RhoLens s - 1 / 8) < 1 := (div_lt_one hpos).mpr (by linarith)
    have hdiv_nn : 0 ≤ (close2RhoLens s - r) / (close2RhoLens s - 1 / 8) := div_nonneg (by linarith) hpos.le
    constructor <;> linarith
  · have hpos : 0 < 10 - close2RhoLens s := by linarith
    have hdiv_le : (r - close2RhoLens s) / (10 - close2RhoLens s) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hdiv_pos : 0 < (r - close2RhoLens s) / (10 - close2RhoLens s) := div_pos (by linarith) hpos
    constructor <;> linarith
  · have hpos : 0 < (165 / 16 : ℝ) - 10 := by norm_num
    have hdiv_lt : (r - 10) / (165 / 16 - 10) < 1 := (div_lt_one hpos).mpr (by linarith)
    have hdiv_pos : 0 < (r - 10) / (165 / 16 - 10) := div_pos (by linarith) hpos
    constructor <;> linarith

lemma close2ROfV1S_range {v₁ s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1)
    (hv1 : -9 / 8 < v₁) (hv2 : v₁ < 9 / 8) :
    close2Rlo < close2ROfV1S v₁ s ∧ close2ROfV1S v₁ s < 165 / 16 := by
  obtain ⟨hρ_lo, hρ_hi⟩ := close2RhoLens_bounds hs1 hs2
  have hρ_lt1 : close2RhoLens s < 1 := lt_of_le_of_lt hρ_hi (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hRlo_lt := close2Rlo_pos_lt_eighth.2
  unfold close2ROfV1S
  by_cases h1 : v₁ ≤ -1
  · rw [if_pos h1]; constructor <;> nlinarith only [hv1, h1, hRlo_lt]
  · rw [if_neg h1]; by_cases h2 : v₁ ≤ 0
    · rw [if_pos h2]; constructor <;> nlinarith only [h1, h2, hρ_lo, hρ_lt1, hRlo_lt]
    · rw [if_neg h2]; by_cases h3 : v₁ ≤ 1
      · rw [if_pos h3]; constructor <;> nlinarith only [h2, h3, hρ_lo, hρ_lt1, hRlo_lt]
      · rw [if_neg h3]; constructor <;> nlinarith only [hv2, h3, hRlo_lt]

lemma close2ROfV1S_left_inv {r s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    close2ROfV1S (close2V1OfRS r s) s = r := by
  obtain ⟨hρ_lo, hρ_hi⟩ := close2RhoLens_bounds hs1 hs2
  have hρ_lt1 : close2RhoLens s < 1 := lt_of_le_of_lt hρ_hi (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hRlo_lt := close2Rlo_pos_lt_eighth.2
  unfold close2V1OfRS close2ROfV1S
  by_cases h1 : r ≤ 1 / 8
  · rw [if_pos h1]
    have hdiv : 0 ≤ (1 / 8 - r) / (1 / 8 - close2Rlo) := div_nonneg (by linarith) (by linarith)
    rw [if_pos (by linarith)]; field_simp [(by linarith : 1 / 8 - close2Rlo ≠ 0)]; ring
  · rw [if_neg h1]; by_cases h2 : r ≤ close2RhoLens s
    · rw [if_pos h2]
      have hdiv_lt : (close2RhoLens s - r) / (close2RhoLens s - 1 / 8) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      have hdiv_nn : 0 ≤ (close2RhoLens s - r) / (close2RhoLens s - 1 / 8) :=
        div_nonneg (by linarith) (by linarith)
      rw [if_neg (by linarith), if_pos (by linarith)]
      field_simp [(by linarith : close2RhoLens s - 1 / 8 ≠ 0)]; ring
    · rw [if_neg h2]; by_cases h3 : r ≤ 10
      · rw [if_pos h3]
        have hdiv_pos : 0 < (r - close2RhoLens s) / (10 - close2RhoLens s) := div_pos (by linarith) (by linarith)
        have hdiv_le : (r - close2RhoLens s) / (10 - close2RhoLens s) ≤ 1 :=
          (div_le_one (by linarith)).mpr (by linarith)
        rw [if_neg (by linarith), if_neg (by linarith), if_pos hdiv_le]
        field_simp [(by linarith : 10 - close2RhoLens s ≠ 0)]; ring
      · rw [if_neg h3]
        have hdiv_pos : 0 < (r - 10) / (165 / 16 - 10) := div_pos (by linarith) (by norm_num)
        rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
        field_simp [(by norm_num : (165 / 16 : ℝ) - 10 ≠ 0)]; ring

lemma close2V1OfRS_right_inv {v₁ s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    close2V1OfRS (close2ROfV1S v₁ s) s = v₁ := by
  obtain ⟨hρ_lo, hρ_hi⟩ := close2RhoLens_bounds hs1 hs2
  have hρ_lt1 : close2RhoLens s < 1 := lt_of_le_of_lt hρ_hi (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hRlo_lt := close2Rlo_pos_lt_eighth.2
  unfold close2ROfV1S close2V1OfRS
  by_cases h1 : v₁ ≤ -1
  · rw [if_pos h1, if_pos (by nlinarith only [h1, hRlo_lt])]
    field_simp [(by linarith : 1 / 8 - close2Rlo ≠ 0)]; ring
  · rw [if_neg h1]; by_cases h2 : v₁ ≤ 0
    · rw [if_pos h2, if_neg (by nlinarith only [h1, hρ_lo]), if_pos (by nlinarith only [h2, hρ_lo])]
      field_simp [(by linarith : close2RhoLens s - 1 / 8 ≠ 0)]; ring
    · rw [if_neg h2]; by_cases h3 : v₁ ≤ 1
      · rw [if_pos h3, if_neg (by nlinarith only [h2, hρ_lo, hρ_lt1]),
          if_neg (by nlinarith only [h2, hρ_lt1]), if_pos (by nlinarith only [h3, hρ_lt1])]
        field_simp [(by linarith : 10 - close2RhoLens s ≠ 0)]; ring
      · rw [if_neg h3, if_neg (by nlinarith only [h3]), if_neg (by nlinarith only [h3, hρ_lt1]),
          if_neg (by nlinarith only [h3])]
        field_simp [(by norm_num : (165 / 16 : ℝ) - 10 ≠ 0)]; ring

lemma close2V1OfRS_abs_le_one_iff {r s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    |close2V1OfRS r s| ≤ 1 ↔ 1 / 8 ≤ r ∧ r ≤ 10 := by
  obtain ⟨hρ_lo, hρ_hi⟩ := close2RhoLens_bounds hs1 hs2
  have hρ_lt1 : close2RhoLens s < 1 := lt_of_le_of_lt hρ_hi (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hRlo_lt := close2Rlo_pos_lt_eighth.2
  rw [abs_le]
  unfold close2V1OfRS
  split_ifs with h1 h2 h3
  · constructor
    · rintro ⟨hlo, _⟩
      have hdiv : (1 / 8 - r) / (1 / 8 - close2Rlo) ≤ 0 := by linarith
      have hr_ge : 1 / 8 ≤ r := by
        by_contra hlt; push Not at hlt
        linarith [div_pos (by linarith : 0 < 1 / 8 - r) (by linarith : 0 < 1 / 8 - close2Rlo)]
      exact ⟨hr_ge, by linarith⟩
    · rintro ⟨hlo, _⟩; have hr : r = 1 / 8 := by linarith
      rw [hr]; norm_num
  · constructor
    · intro _; exact ⟨by linarith, by linarith⟩
    · intro _
      have hpos : 0 < close2RhoLens s - 1 / 8 := by linarith
      have hdiv_le : (close2RhoLens s - r) / (close2RhoLens s - 1 / 8) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hdiv_nn : 0 ≤ (close2RhoLens s - r) / (close2RhoLens s - 1 / 8) := div_nonneg (by linarith) hpos.le
      constructor <;> linarith
  · constructor
    · intro _; exact ⟨by linarith, h3⟩
    · intro _
      have hpos : 0 < 10 - close2RhoLens s := by linarith
      have hdiv_le : (r - close2RhoLens s) / (10 - close2RhoLens s) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hdiv_nn : 0 ≤ (r - close2RhoLens s) / (10 - close2RhoLens s) := div_nonneg (by linarith) hpos.le
      constructor <;> linarith
  · constructor
    · rintro ⟨_, hhi⟩
      have : 0 < (r - 10) / (165 / 16 - 10) := div_pos (by linarith) (by norm_num)
      linarith
    · rintro ⟨_, hhi⟩; linarith

lemma close2V1OfRS_zero_iff {r s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    close2V1OfRS r s = 0 ↔ r = close2RhoLens s := by
  constructor
  · intro h0
    have := close2ROfV1S_left_inv (r := r) hs1 hs2
    rw [h0] at this; unfold close2ROfV1S at this
    rw [if_neg (by norm_num), if_pos le_rfl] at this; linarith
  · rintro rfl
    obtain ⟨hρ_lo, hρ_hi⟩ := close2RhoLens_bounds hs1 hs2
    unfold close2V1OfRS
    rw [if_neg (by linarith), if_pos le_rfl]; simp

lemma close2V1OfRS_pos_iff {r s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    0 < close2V1OfRS r s ↔ close2RhoLens s < r := by
  obtain ⟨hρ_lo, hρ_hi⟩ := close2RhoLens_bounds hs1 hs2
  have hρ_lt1 : close2RhoLens s < 1 := lt_of_le_of_lt hρ_hi (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hRlo_lt := close2Rlo_pos_lt_eighth.2
  unfold close2V1OfRS
  split_ifs with h1 h2 h3
  · constructor
    · intro hpos
      have : 0 ≤ (1 / 8 - r) / (1 / 8 - close2Rlo) := div_nonneg (by linarith) (by linarith)
      linarith
    · intro hgt; linarith
  · constructor
    · intro hpos
      have : 0 ≤ (close2RhoLens s - r) / (close2RhoLens s - 1 / 8) := div_nonneg (by linarith) (by linarith)
      linarith
    · intro hgt; linarith
  · constructor
    · intro _; linarith
    · intro _; exact div_pos (by linarith) (by linarith)
  · constructor
    · intro _; linarith
    · intro _; have : 0 < (r - 10) / (165 / 16 - 10) := div_pos (by linarith) (by norm_num); linarith

lemma continuousOn_close2V1OfRS :
    ContinuousOn (fun p : ℝ × ℝ => close2V1OfRS p.1 p.2) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1) := by
  have hRlo_lt := close2Rlo_pos_lt_eighth.2
  have hρ_cont : ContinuousOn (fun p : ℝ × ℝ => close2RhoLens p.2) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1) :=
    continuousOn_close2RhoLens.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  let S1 : Set (ℝ × ℝ) := {p | p.1 ≤ 1 / 8} ∩ (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)
  let S2 : Set (ℝ × ℝ) := {p | 1 / 8 ≤ p.1 ∧ p.1 ≤ close2RhoLens p.2} ∩ (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)
  let S3 : Set (ℝ × ℝ) := {p | close2RhoLens p.2 ≤ p.1 ∧ p.1 ≤ 10} ∩ (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)
  let S4 : Set (ℝ × ℝ) := {p | 10 ≤ p.1} ∩ (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)
  have hdom : Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 = (S1 ∪ S2) ∪ (S3 ∪ S4) := by
    ext ⟨r, s⟩; simp only [S1, S2, S3, S4, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq,
      Set.mem_prod, Set.mem_univ, true_and]
    constructor
    · intro hs
      rcases le_or_gt r (1 / 8) with h1 | h1
      · exact Or.inl (Or.inl ⟨h1, hs⟩)
      · rcases le_or_gt r (close2RhoLens s) with h2 | h2
        · exact Or.inl (Or.inr ⟨⟨h1.le, h2⟩, hs⟩)
        · rcases le_or_gt r 10 with h3 | h3
          · exact Or.inr (Or.inl ⟨⟨h2.le, h3⟩, hs⟩)
          · exact Or.inr (Or.inr ⟨h3.le, hs⟩)
    · rintro ((⟨_, hs⟩ | ⟨_, hs⟩) | (⟨_, hs⟩ | ⟨_, hs⟩)) <;> exact hs
  have hS1_cl : IsClosed S1 := (isClosed_le continuous_fst continuous_const).inter (isClosed_univ.prod isClosed_Icc)
  have hS4_cl : IsClosed S4 := (isClosed_le continuous_const continuous_fst).inter (isClosed_univ.prod isClosed_Icc)
  have hS2_cl : IsClosed S2 := by
    have hcl : IsClosed {p : ℝ × ℝ | p ∈ Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 ∧ p.1 ≤ close2RhoLens p.2} := by
      have hsub : ContinuousOn (fun p : ℝ × ℝ => close2RhoLens p.2 - p.1) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1) :=
        hρ_cont.sub continuous_fst.continuousOn
      have := hsub.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc) (isClosed_Ici (a := (0 : ℝ)))
      simpa [Set.preimage, sub_nonneg, and_comm] using this
    have hEq : S2 = {p : ℝ × ℝ | 1 / 8 ≤ p.1} ∩ {p : ℝ × ℝ | p ∈ Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 ∧ p.1 ≤ close2RhoLens p.2} := by
      ext ⟨r, s⟩; simp [S2]; tauto
    rw [hEq]; exact (isClosed_le continuous_const continuous_fst).inter hcl
  have hS3_cl : IsClosed S3 := by
    have hcl : IsClosed {p : ℝ × ℝ | p ∈ Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 ∧ close2RhoLens p.2 ≤ p.1} := by
      have hsub : ContinuousOn (fun p : ℝ × ℝ => p.1 - close2RhoLens p.2) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1) :=
        continuous_fst.continuousOn.sub hρ_cont
      have := hsub.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc) (isClosed_Ici (a := (0 : ℝ)))
      simpa [Set.preimage, sub_nonneg, and_comm] using this
    have hEq : S3 = {p : ℝ × ℝ | p.1 ≤ 10} ∩ {p : ℝ × ℝ | p ∈ Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 ∧ close2RhoLens p.2 ≤ p.1} := by
      ext ⟨r, s⟩; simp [S3]; tauto
    rw [hEq]; exact (isClosed_le continuous_fst continuous_const).inter hcl
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => close2V1OfRS p.1 p.2) S1 := by
    refine (continuousOn_const.sub (continuousOn_const.mul ((continuousOn_const.sub continuous_fst.continuousOn).div_const _))).congr ?_
    intro ⟨r, s⟩ ⟨hr, _⟩; unfold close2V1OfRS; rw [if_pos hr]
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => close2V1OfRS p.1 p.2) S2 := by
    have hρ2 : ContinuousOn (fun p : ℝ × ℝ => close2RhoLens p.2) S2 := hρ_cont.mono (fun _ hp => hp.2)
    refine (((hρ2.sub continuous_fst.continuousOn).div (hρ2.sub continuousOn_const) (fun p hp => by
      linarith [(close2RhoLens_bounds hp.2.2.1 hp.2.2.2).1])).neg).congr ?_
    intro ⟨r, s⟩ ⟨⟨hr1, hr2⟩, hs⟩
    obtain ⟨hρ_lo, _⟩ := close2RhoLens_bounds hs.2.1 hs.2.2
    unfold close2V1OfRS
    by_cases h1 : r ≤ 1 / 8
    · have hr : r = 1 / 8 := by linarith
      rw [if_pos h1, hr]; field_simp [(by linarith : close2RhoLens s - 1 / 8 ≠ 0)]; ring
    · rw [if_neg h1, if_pos hr2]
  have hc3 : ContinuousOn (fun p : ℝ × ℝ => close2V1OfRS p.1 p.2) S3 := by
    have hρ3 : ContinuousOn (fun p : ℝ × ℝ => close2RhoLens p.2) S3 := hρ_cont.mono (fun _ hp => hp.2)
    refine ((continuous_fst.continuousOn.sub hρ3).div (continuousOn_const.sub hρ3) (fun p hp => by
      have hlt : close2RhoLens p.2 < 1 := lt_of_le_of_lt (close2RhoLens_bounds hp.2.2.1 hp.2.2.2).2 (by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      linarith)).congr ?_
    intro ⟨r, s⟩ ⟨⟨hr1, hr2⟩, hs⟩
    obtain ⟨hρ_lo, _⟩ := close2RhoLens_bounds hs.2.1 hs.2.2
    unfold close2V1OfRS
    rw [if_neg (by linarith)]
    by_cases h2 : r ≤ close2RhoLens s
    · have hr : r = close2RhoLens s := by linarith
      rw [if_pos h2, hr]; simp
    · rw [if_neg h2, if_pos hr2]
  have hc4 : ContinuousOn (fun p : ℝ × ℝ => close2V1OfRS p.1 p.2) S4 := by
    refine (continuousOn_const.add (continuousOn_const.mul ((continuous_fst.continuousOn.sub continuousOn_const).div_const _))).congr ?_
    intro ⟨r, s⟩ ⟨hr, hs⟩
    obtain ⟨_, hρ_hi⟩ := close2RhoLens_bounds hs.2.1 hs.2.2
    have hρ_lt1 : close2RhoLens s < 1 := lt_of_le_of_lt hρ_hi (by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    unfold close2V1OfRS
    rw [if_neg (by linarith), if_neg (by linarith)]
    by_cases h3 : r ≤ 10
    · have hr10 : r = 10 := by linarith
      rw [if_pos h3, hr10, div_self (by linarith : 10 - close2RhoLens s ≠ 0)]; ring
    · rw [if_neg h3]
  rw [hdom]
  exact (hc1.union_of_isClosed hc2 hS1_cl hS2_cl).union_of_isClosed
    (hc3.union_of_isClosed hc4 hS3_cl hS4_cl) (hS1_cl.union hS2_cl) (hS3_cl.union hS4_cl)

lemma continuousOn_close2ROfV1S :
    ContinuousOn (fun p : ℝ × ℝ => close2ROfV1S p.1 p.2) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1) := by
  have hρ_cont : ContinuousOn (fun p : ℝ × ℝ => close2RhoLens p.2) (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1) :=
    continuousOn_close2RhoLens.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  let S1 : Set (ℝ × ℝ) := Set.Iic (-1 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1
  let S2 : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (-1 : ℝ) 1
  let S3 : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  let S4 : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1
  have hdom : Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 = (S1 ∪ S2) ∪ (S3 ∪ S4) := by
    ext ⟨v, s⟩; simp only [S1, S2, S3, S4, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_Iic, Set.mem_Icc, Set.mem_Ici]
    constructor
    · intro hs
      rcases le_or_gt v (-1) with h1 | h1
      · exact Or.inl (Or.inl ⟨h1, hs⟩)
      · rcases le_or_gt v 0 with h2 | h2
        · exact Or.inl (Or.inr ⟨⟨h1.le, h2⟩, hs⟩)
        · rcases le_or_gt v 1 with h3 | h3
          · exact Or.inr (Or.inl ⟨⟨h2.le, h3⟩, hs⟩)
          · exact Or.inr (Or.inr ⟨h3.le, hs⟩)
    · rintro ((⟨_, hs⟩ | ⟨_, hs⟩) | (⟨_, hs⟩ | ⟨_, hs⟩)) <;> exact hs
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => close2ROfV1S p.1 p.2) S1 := by
    refine (Continuous.continuousOn (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (1 / 8 : ℝ) + (p.1 + 1) * 8 * (1 / 8 - close2Rlo))).congr ?_
    intro ⟨v, s⟩ ⟨hv, _⟩; unfold close2ROfV1S; rw [if_pos hv]
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => close2ROfV1S p.1 p.2) S2 := by
    have hρ2 : ContinuousOn (fun p : ℝ × ℝ => close2RhoLens p.2) S2 := hρ_cont.mono (fun _ hp => ⟨trivial, hp.2⟩)
    refine (continuousOn_const.add ((continuous_fst.continuousOn.add continuousOn_const).mul (hρ2.sub continuousOn_const))).congr ?_
    intro ⟨v, s⟩ ⟨⟨hv1, hv2⟩, _⟩
    unfold close2ROfV1S
    by_cases h1 : v ≤ -1
    · have hv : v = -1 := by linarith
      rw [if_pos h1, hv]; ring
    · rw [if_neg h1, if_pos hv2]
  have hc3 : ContinuousOn (fun p : ℝ × ℝ => close2ROfV1S p.1 p.2) S3 := by
    have hρ3 : ContinuousOn (fun p : ℝ × ℝ => close2RhoLens p.2) S3 := hρ_cont.mono (fun _ hp => ⟨trivial, hp.2⟩)
    refine (hρ3.add (continuous_fst.continuousOn.mul (continuousOn_const.sub hρ3))).congr ?_
    intro ⟨v, s⟩ ⟨⟨hv1, hv2⟩, _⟩
    unfold close2ROfV1S
    rw [if_neg (by linarith)]
    by_cases h2 : v ≤ 0
    · have hv : v = 0 := by linarith
      rw [if_pos h2, hv]; ring
    · rw [if_neg h2, if_pos hv2]
  have hc4 : ContinuousOn (fun p : ℝ × ℝ => close2ROfV1S p.1 p.2) S4 := by
    refine (Continuous.continuousOn (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (10 : ℝ) + (p.1 - 1) * 8 * (165 / 16 - 10))).congr ?_
    intro ⟨v, s⟩ ⟨hv, _⟩
    unfold close2ROfV1S
    rw [if_neg (by linarith), if_neg (by linarith)]
    by_cases h3 : v ≤ 1
    · have hv1 : v = 1 := by linarith
      rw [if_pos h3, hv1]; ring
    · rw [if_neg h3]
  rw [hdom]
  have h1 : IsClosed S1 := isClosed_Iic.prod isClosed_Icc
  have h2 : IsClosed S2 := isClosed_Icc.prod isClosed_Icc
  have h3 : IsClosed S3 := isClosed_Icc.prod isClosed_Icc
  have h4 : IsClosed S4 := isClosed_Ici.prod isClosed_Icc
  exact (hc1.union_of_isClosed hc2 h1 h2).union_of_isClosed
    (hc3.union_of_isClosed hc4 h3 h4) (h1.union h2) (h3.union h4)

/-! ### Part 2C: Outer-Leg Parametrizations `close2LegFV1`, `close2LegGV1`, and Strict Separation -/

/-- Radius along outer leg `C_F` (`w₁ = -1/2`) as a function of `w₀ ≥ √(1/2)`. -/
def close2LegFR (w₀ : ℝ) : ℝ := Real.sqrt (w₀ ^ 2 + 1 / 4)
def close2LegFS (w₀ : ℝ) : ℝ := -1 / (2 * close2LegFR w₀)
def close2LegFV1 (w₀ : ℝ) : ℝ := close2V1OfRS (close2LegFR w₀) (close2LegFS w₀)

/-- Radius along outer leg `C_G` (`w₁ = close2G0 w₀`) as a function of `w₀ ≥ √(1/2)`. -/
def close2LegGR (w₀ : ℝ) : ℝ := Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2)
def close2LegGS (w₀ : ℝ) : ℝ := close2G0 w₀ / close2LegGR w₀
def close2LegGV1 (w₀ : ℝ) : ℝ := close2V1OfRS (close2LegGR w₀) (close2LegGS w₀)

lemma close2LegFR_strictMono : StrictMonoOn close2LegFR (Set.Ici (Real.sqrt (1 / 2))) := fun a ha b hb hlt => by
  have ha0 : 0 ≤ a := (Real.sqrt_nonneg _).trans ha
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith only [ha0, hlt])

lemma close2LegFS_mem {w₀ : ℝ} (hw : Real.sqrt (1 / 2) ≤ w₀) :
    -(Real.sqrt 3)⁻¹ ≤ close2LegFS w₀ ∧ close2LegFS w₀ < 0 := by
  have hr_ge : Real.sqrt (3 / 4) ≤ close2LegFR w₀ := by
    unfold close2LegFR
    apply Real.sqrt_le_sqrt
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith only [hw, this, Real.sqrt_nonneg (1 / 2 : ℝ)]
  have hr_pos : 0 < close2LegFR w₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hr_ge
  unfold close2LegFS
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < 2 * close2LegFR w₀)]
    have hrad : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : 1 ≤ (Real.sqrt 3)⁻¹ * (2 * close2LegFR w₀) := by
      rw [hrad] at hr_ge
      have := mul_le_mul_of_nonneg_left hr_ge (inv_pos.mpr hs3).le
      rw [show (Real.sqrt 3)⁻¹ * (Real.sqrt 3 / 2) = 1 / 2 by field_simp [hs3.ne']] at this
      linarith
    linarith
  · exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

lemma close2LegFV1_strictMono : StrictMonoOn close2LegFV1 (Set.Ici (Real.sqrt (1 / 2))) := by
  intro a ha b hb hlt
  have hr_lt : close2LegFR a < close2LegFR b := close2LegFR_strictMono ha hb hlt
  have hs_a := close2LegFS_mem ha
  have hs_b := close2LegFS_mem hb
  have hs_lt : close2LegFS a < close2LegFS b := by
    unfold close2LegFS
    have ha_pos : 0 < close2LegFR a := Real.sqrt_pos.mpr (by positivity)
    have hb_pos : 0 < close2LegFR b := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hρ_lt : close2RhoLens (close2LegFS b) < close2RhoLens (close2LegFS a) :=
    close2RhoLens_strictAnti_on_neg ⟨hs_a.1, hs_a.2.le⟩ ⟨hs_b.1, hs_b.2.le⟩ hs_lt
  have hρa_le : close2RhoLens (close2LegFS a) ≤ close2LegFR a := by
    have ha_le : Real.sqrt (1 / 2) ≤ a := ha
    have h1 := (close2RhoLens_bounds (by linarith [hs_a.1, inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)),
      show (Real.sqrt 3)⁻¹ < 1 from inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))]) (hs_a.2.le.trans zero_le_one)).2
    have h2 : Real.sqrt (3 / 4) ≤ close2LegFR a := by
      unfold close2LegFR; apply Real.sqrt_le_sqrt
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith only [ha_le, this, Real.sqrt_nonneg (1 / 2 : ℝ)]
    linarith
  have hρb_lt : close2RhoLens (close2LegFS b) < close2LegFR b := by linarith
  have hρa_hi : close2RhoLens (close2LegFS a) < 1 := lt_of_le_of_lt
    (close2RhoLens_bounds (by
      have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      linarith [hs_a.1]) (hs_a.2.le.trans zero_le_one)).2
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hρb_hi : close2RhoLens (close2LegFS b) < 1 := lt_of_lt_of_le hρ_lt hρa_hi.le
  unfold close2LegFV1 close2V1OfRS
  have hρa_lo : 1 / 4 ≤ close2RhoLens (close2LegFS a) :=
    (close2RhoLens_bounds (by
      have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      linarith [hs_a.1]) (hs_a.2.le.trans zero_le_one)).1
  have hρb_lo : 1 / 4 ≤ close2RhoLens (close2LegFS b) :=
    (close2RhoLens_bounds (by
      have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      linarith [hs_b.1]) (hs_b.2.le.trans zero_le_one)).1
  rw [if_neg (by linarith : ¬ close2LegFR a ≤ 1 / 8), if_neg (by linarith : ¬ close2LegFR b ≤ 1 / 8),
    if_neg (by linarith : ¬ close2LegFR b ≤ close2RhoLens (close2LegFS b))]
  by_cases ha_eq : close2LegFR a ≤ close2RhoLens (close2LegFS a)
  · have hEq : close2LegFR a = close2RhoLens (close2LegFS a) := le_antisymm ha_eq hρa_le
    rw [if_pos ha_eq, hEq, sub_self, neg_zero, zero_div]
    split_ifs with hb10
    · exact div_pos (by linarith) (by linarith)
    · have : 0 < (close2LegFR b - 10) / (165 / 16 - 10) := div_pos (by linarith) (by norm_num); linarith
  · rw [if_neg ha_eq]
    split_ifs with ha10 hb10
    · -- Both in `(ρ, 10]`: `1 - (10 - r_a)/(10 - ρ_a) < 1 - (10 - r_b)/(10 - ρ_b)`!
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith only [hr_lt, hρ_lt, ha10, hb10, hρa_hi, hρb_hi]
    · have h1 : (close2LegFR a - close2RhoLens (close2LegFS a)) / (10 - close2RhoLens (close2LegFS a)) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      have h2 : 0 < (close2LegFR b - 10) / (165 / 16 - 10) := div_pos (by linarith) (by norm_num)
      linarith
    · exfalso; linarith
    · have hpos : (0 : ℝ) < 165 / 16 - 10 := by norm_num
      have : (close2LegFR a - 10) / (165 / 16 - 10) < (close2LegFR b - 10) / (165 / 16 - 10) :=
        div_lt_div_of_pos_right (by linarith) hpos
      linarith

lemma close2G0_antitone_on_nonneg : AntitoneOn close2G0 (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hle
  unfold close2G0
  have hmono := monotone_of_deriv_nonneg
    (fun t => (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t)
    (fun t => by
      by_cases ht0 : t ≤ 0
      · rcases lt_or_eq_of_le ht0 with hlt | rfl
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
            Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs => Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
          rw [hev.deriv_eq, deriv_const]
        · have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 0
          have hd_left : HasDerivWithinAt Real.smoothTransition 0 (Set.Iio 0) 0 :=
            (hasDerivWithinAt_const (0 : ℝ) (Set.Iio 0) (0 : ℝ)).congr
              (fun s hs => Real.smoothTransition.zero_of_nonpos (le_of_lt hs))
              (Real.smoothTransition.zero_of_nonpos le_rfl)
          have hEq : deriv Real.smoothTransition 0 = 0 :=
            ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iio 0)).derivWithin
              (uniqueDiffWithinAt_Iio 0)).symm.trans (hd_left.derivWithin (uniqueDiffWithinAt_Iio 0))
          rw [hEq]
      · push Not at ht0
        by_cases ht1 : 1 ≤ t
        · rcases lt_or_eq_of_le ht1 with hgt | rfl
          · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
              Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs => Real.smoothTransition.one_of_one_le (le_of_lt hs)
            rw [hev.deriv_eq, deriv_const]
          · have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 1
            have hd_right : HasDerivWithinAt Real.smoothTransition 0 (Set.Ioi 1) 1 :=
              (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi 1) (1 : ℝ)).congr
                (fun s hs => Real.smoothTransition.one_of_one_le (le_of_lt hs))
                (Real.smoothTransition.one_of_one_le le_rfl)
            have hEq : deriv Real.smoothTransition 1 = 0 :=
              ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 1)).derivWithin
                (uniqueDiffWithinAt_Ioi 1)).symm.trans (hd_right.derivWithin (uniqueDiffWithinAt_Ioi 1))
            rw [hEq]
        · push Not at ht1; exact (deriv_smoothTransition_pos ht0 ht1).le)
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have hsq : 1 - b ^ 2 ≤ 1 - a ^ 2 := by nlinarith only [ha0, hb0, hle]
  linarith [hmono hsq]

lemma close2G0_le_neg_half_of_ge {w₀ : ℝ} (hw : Real.sqrt (1 / 2) ≤ w₀) :
    close2G0 w₀ ≤ -1 / 2 := by
  have h1 := close2G0_antitone_on_nonneg (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hw) hw
  have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hg : close2G0 (Real.sqrt (1 / 2)) = -1 / 2 := by
    unfold close2G0; rw [hsq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smoothTransition_half]; ring
  linarith

lemma close2G0_lt_neg_half_of_gt {w₀ : ℝ} (hw : Real.sqrt (1 / 2) < w₀) :
    close2G0 w₀ < -1 / 2 := by
  have hsq : 1 / 2 < w₀ ^ 2 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith only [hw, this, Real.sqrt_nonneg (1 / 2 : ℝ)]
  unfold close2G0
  have hlt : Real.smoothTransition (1 - w₀ ^ 2) < 1 / 2 := by
    by_cases h0 : 1 - w₀ ^ 2 ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos h0]; norm_num
    · push Not at h0
      have hsm : StrictMonoOn Real.smoothTransition (Set.Icc (1 - w₀ ^ 2) (1 / 2)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) (Real.smoothTransition.contDiff (n := 1)).continuous.continuousOn
          (fun t ht => by rw [interior_Icc] at ht; exact deriv_smoothTransition_pos (by linarith [ht.1]) (by linarith [ht.2]))
      have := hsm ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      rwa [smoothTransition_half] at this
  linarith

lemma close2LegGR_strictMono : StrictMonoOn close2LegGR (Set.Ici (Real.sqrt (1 / 2))) := by
  intro a ha b hb hlt
  have ha0 : 0 ≤ a := (Real.sqrt_nonneg _).trans ha
  have hga := close2G0_le_neg_half_of_ge ha
  have hgb := close2G0_le_neg_half_of_ge hb
  have hg_le := close2G0_antitone_on_nonneg ha0 (ha0.trans hlt.le) hlt.le
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith only [ha0, hlt, hga, hgb, hg_le])

lemma close2LegGS_mem {w₀ : ℝ} (hw : Real.sqrt (1 / 2) ≤ w₀) :
    -1 < close2LegGS w₀ ∧ close2LegGS w₀ < 0 := by
  have hw_pos : 0 < w₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hw
  have hg_neg : close2G0 w₀ < 0 := lt_of_le_of_lt (close2G0_le_neg_half_of_ge hw) (by norm_num)
  have hr_pos : 0 < close2LegGR w₀ := Real.sqrt_pos.mpr (by positivity)
  have hlt : -close2G0 w₀ < close2LegGR w₀ := by
    have hsq : (-close2G0 w₀) ^ 2 < w₀ ^ 2 + close2G0 w₀ ^ 2 := by nlinarith [sq_pos_of_pos hw_pos]
    exact Real.lt_sqrt_of_sq_lt hsq
  unfold close2LegGS
  exact ⟨by rw [lt_div_iff₀ hr_pos]; linarith, div_neg_of_neg_of_pos hg_neg hr_pos⟩

/-- Crucial helper: along `C_G` outer leg (`w₀ > √(1/2)`), `close2RhoLens (close2LegGS w₀) < close2LegGR w₀`! -/
lemma close2RhoLens_lt_close2LegGR {w₀ : ℝ} (hw : Real.sqrt (1 / 2) < w₀) :
    close2RhoLens (close2LegGS w₀) < close2LegGR w₀ := by
  have hs := close2LegGS_mem hw.le
  have hg := close2G0_lt_neg_half_of_gt hw
  have hr_pos : 0 < close2LegGR w₀ := lt_of_lt_of_le (by norm_num) (close2G0_rad_ge_quarter w₀)
  by_cases hbot : close2LegGS w₀ ≤ -(Real.sqrt 3)⁻¹
  · rw [close2RhoLens_eq_bot hbot]
    unfold close2LegGS
    have hEq : -1 / (2 * (close2G0 w₀ / close2LegGR w₀)) = close2LegGR w₀ / (-2 * close2G0 w₀) := by
      field_simp [hr_pos.ne', hg.ne]
    rw [hEq, div_lt_iff₀ (by linarith)]
    nlinarith only [hr_pos, hg]
  · push Not at hbot
    have h1 := (close2RhoLens_bounds hs.1.le (hs.2.le.trans zero_le_one)).2
    have h2 : Real.sqrt (3 / 4) < close2LegGR w₀ := by
      have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have hcorner : close2LegGR (Real.sqrt (1 / 2)) = Real.sqrt (3 / 4) := by
        unfold close2LegGR
        have hg0 : close2G0 (Real.sqrt (1 / 2)) = -1 / 2 := by
          unfold close2G0; rw [hsq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smoothTransition_half]; ring
        rw [hsq, hg0]; norm_num
      rw [← hcorner]; exact close2LegGR_strictMono Set.left_mem_Ici hw.le hw
    linarith

/-- Helper: if `w₀ > √(1/2)` and `close2LegGS w₀ > -(√3)⁻¹`, then `1 < w₀` (so `close2G0 w₀ = -3/2`). -/
private lemma close2LegGS_gt_corner_imp_gt_one {w₀ : ℝ} (hw0 : Real.sqrt (1 / 2) < w₀)
    (hsw : -(Real.sqrt 3)⁻¹ < close2LegGS w₀) : 1 < w₀ := by
  by_contra hw_le1; push Not at hw_le1
  have hst_le_id : ∀ u : ℝ, 0 < u → u ≤ 1 / 2 → Real.smoothTransition u ≤ u := fun u hu0 hu2 => by
    have h1u : 0 < 1 - u := by linarith
    unfold Real.smoothTransition
    simp only [expNegInvGlue, not_le.mpr hu0, not_le.mpr h1u, ↓reduceIte]
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 - u) / u ≤ (u⁻¹ - (1 - u)⁻¹) + 1 := by
      have hEq : ((u⁻¹ - (1 - u)⁻¹) + 1) - (1 - u) / u = (1 - 2 * u) / (1 - u) := by
        field_simp [hu0.ne', h1u.ne']; ring
      linarith [div_nonneg (by linarith : 0 ≤ 1 - 2 * u) h1u.le]
    have h2 : (1 - u) / u ≤ Real.exp (u⁻¹ - (1 - u)⁻¹) :=
      h1.trans (Real.add_one_le_exp (u⁻¹ - (1 - u)⁻¹))
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-u⁻¹)).le
    rw [← Real.exp_add, show u⁻¹ - (1 - u)⁻¹ + -u⁻¹ = -(1 - u)⁻¹ by ring] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul hu0.le
    rw [← mul_assoc, mul_div_cancel₀ _ hu0.ne'] at hmul2
    linarith
  have hw_sq_gt : 1 / 2 < w₀ ^ 2 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith only [hw0, this, Real.sqrt_nonneg (1 / 2 : ℝ)]
  have hw_sq_le : w₀ ^ 2 ≤ 1 := by nlinarith only [hw0, hw_le1, Real.sqrt_nonneg (1 / 2 : ℝ)]
  have hgw_le : close2G0 w₀ ≤ -(3 / 2 - 2 * (1 - w₀ ^ 2)) := by
    unfold close2G0
    rcases eq_or_lt_of_le hw_sq_le with h1 | hlt1
    · rw [h1, sub_self, Real.smoothTransition.zero_of_nonpos le_rfl]; norm_num
    · linarith [hst_le_id (1 - w₀ ^ 2) (by linarith) (by linarith)]
  have h2g_sq : w₀ ^ 2 ≤ 2 * close2G0 w₀ ^ 2 := by
    set u := 1 - w₀ ^ 2
    have hpos : 0 ≤ 3 / 2 - 2 * u := by linarith
    have hsq1 : (3 / 2 - 2 * u) ^ 2 ≤ close2G0 w₀ ^ 2 := by nlinarith only [hgw_le, hpos]
    have hpoly : 2 * (3 / 2 - 2 * u) ^ 2 - (1 - u) = (1 - 2 * u) * (7 / 2 - 4 * u) := by ring
    have hnn : 0 ≤ (1 - 2 * u) * (7 / 2 - 4 * u) := mul_nonneg (by linarith) (by linarith)
    linarith only [hsq1, hpoly, hnn, show 1 - u = w₀ ^ 2 by dsimp only [u]; ring]
  have hbot' : close2LegGS w₀ ≤ -(Real.sqrt 3)⁻¹ := by
    unfold close2LegGS close2LegGR
    have hr_pos : 0 < Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2) :=
      lt_of_lt_of_le (by norm_num) (close2G0_rad_ge_quarter w₀)
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_iff₀ hr_pos]
    have hsq : Real.sqrt (w₀ ^ 2 + close2G0 w₀ ^ 2) ≤ -(Real.sqrt 3 * close2G0 w₀) := by
      refine (Real.sqrt_le_left (by nlinarith [close2G0_lt_neg_half_of_gt hw0])).mpr ?_
      rw [neg_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith only [h2g_sq]
    have := mul_le_mul_of_nonneg_left hsq (inv_pos.mpr hs3).le
    rw [show (Real.sqrt 3)⁻¹ * -(Real.sqrt 3 * close2G0 w₀) = -close2G0 w₀ by field_simp [hs3.ne']] at this
    linarith
  linarith

/-- Key monotonicity of `v₁` along the outer leg `C_G` (`w₀ ≥ √(1/2)`):
Proved cleanly using the exact reciprocal identity `1/v₁ = 1 + (10 - r_G) / (r_G * (1 - 1/k))`
where `s_G ≤ -1/√3` and `1 - v₁ = (10 - r_G) / (10 - ρ_lens(s_G))` where `s_G ≥ -1/√3`! -/
lemma close2LegGV1_strictMono : StrictMonoOn close2LegGV1 (Set.Ici (Real.sqrt (1 / 2))) := by
  have hcorner_v1 : close2LegGV1 (Real.sqrt (1 / 2)) = 0 := by
    have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hg0 : close2G0 (Real.sqrt (1 / 2)) = -1 / 2 := by
      unfold close2G0; rw [hsq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smoothTransition_half]; ring
    have hs_eq : close2LegGS (Real.sqrt (1 / 2)) = -(Real.sqrt 3)⁻¹ := close2TopS_corner
    have hr_eq : close2LegGR (Real.sqrt (1 / 2)) = Real.sqrt (3 / 4) := by
      unfold close2LegGR; rw [hsq, hg0]; norm_num
    have hρ_eq : close2RhoLens (-(Real.sqrt 3)⁻¹) = Real.sqrt (3 / 4) := by
      rw [close2RhoLens_eq_bot le_rfl]
      have hrad : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
        rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [hrad]; have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]
    unfold close2LegGV1
    rw [close2V1OfRS_zero_iff (by
      have := close2LegGS_mem le_rfl; linarith) (by have := close2LegGS_mem le_rfl; linarith),
      hs_eq, hr_eq, hρ_eq]
  -- Prove `close2LegGV1 a < close2LegGV1 b` directly for any `√(1/2) ≤ a < b`!
  intro a ha b hb hlt
  have ha0 : 0 ≤ a := (Real.sqrt_nonneg _).trans ha
  have hr_lt : close2LegGR a < close2LegGR b := close2LegGR_strictMono ha hb hlt
  have hsa := close2LegGS_mem ha
  have hsb := close2LegGS_mem hb
  have hρb_lt : close2RhoLens (close2LegGS b) < close2LegGR b :=
    close2RhoLens_lt_close2LegGR (lt_of_le_of_lt ha hlt)
  by_cases ha_eq : a = Real.sqrt (1 / 2)
  · subst ha_eq
    rw [hcorner_v1]
    exact (close2V1OfRS_pos_iff hsb.1.le (hsb.2.le.trans zero_le_one)).mpr hρb_lt
  have ha_gt : Real.sqrt (1 / 2) < a := lt_of_le_of_ne ha (Ne.symm ha_eq)
  have hρa_lt : close2RhoLens (close2LegGS a) < close2LegGR a := close2RhoLens_lt_close2LegGR ha_gt
  have hρa_lo := (close2RhoLens_bounds hsa.1.le (hsa.2.le.trans zero_le_one)).1
  have hρb_lo := (close2RhoLens_bounds hsb.1.le (hsb.2.le.trans zero_le_one)).1
  have hρa_hi : close2RhoLens (close2LegGS a) < 1 := lt_of_le_of_lt
    (close2RhoLens_bounds hsa.1.le (hsa.2.le.trans zero_le_one)).2
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hρb_hi : close2RhoLens (close2LegGS b) < 1 := lt_of_le_of_lt
    (close2RhoLens_bounds hsb.1.le (hsb.2.le.trans zero_le_one)).2
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  unfold close2LegGV1 close2V1OfRS
  rw [if_neg (by linarith : ¬ close2LegGR a ≤ 1 / 8),
    if_neg (by linarith : ¬ close2LegGR a ≤ close2RhoLens (close2LegGS a)),
    if_neg (by linarith : ¬ close2LegGR b ≤ 1 / 8),
    if_neg (by linarith : ¬ close2LegGR b ≤ close2RhoLens (close2LegGS b))]
  split_ifs with ha10 hb10
  · -- Both `r_a, r_b ∈ (ρ, 10]`: prove `(r_a - ρ_a)/(10 - ρ_a) < (r_b - ρ_b)/(10 - ρ_b)`!
    -- Suffices to show: EITHER `ρ_b ≤ ρ_a` OR `r_a / ρ_a < r_b / ρ_b` (since `(10 - r_b)/(r_b - ρ_b) < (10 - r_a)/(r_a - ρ_a)`
    -- whenever `r_b - ρ_b > r_a - ρ_a`, which holds if `r_a / ρ_a ≤ r_b / ρ_b` because `r_b (1 - ρ_b/r_b) > r_a (1 - ρ_a/r_a)`!!)!
    have hkey : close2RhoLens (close2LegGS b) ≤ close2RhoLens (close2LegGS a) ∨
        close2LegGR a * close2RhoLens (close2LegGS b) ≤ close2LegGR b * close2RhoLens (close2LegGS a) := by
      -- Notice: for `c = -(√3)⁻¹`:
      -- - On `s ≤ c`: `ρ(s) = -1/(2 s) = r / (-2 g0)` so `r / ρ(s) = -2 g0`!
      -- - On `s ≥ c`: `ρ(s) ≤ √(3/4)`, and if `s_a ≤ s_b` then `ρ(s_b) ≤ ρ(s_a)`!
      -- Check the 4 cases of `s_a, s_b` vs `-(√3)⁻¹`:
      by_cases hbot_b : close2LegGS b ≤ -(Real.sqrt 3)⁻¹
      · by_cases hbot_a : close2LegGS a ≤ -(Real.sqrt 3)⁻¹
        · -- Both `≤ -1/√3`: `ρ_a = r_a / (-2 g_a)`, `ρ_b = r_b / (-2 g_b)`, and `-2 g_a ≤ -2 g_b`!
          right
          have hga := close2G0_lt_neg_half_of_gt ha_gt
          have hgb := close2G0_lt_neg_half_of_gt (ha_gt.trans hlt)
          have hg_le := close2G0_antitone_on_nonneg ha0 (ha0.trans hlt.le) hlt.le
          rw [close2RhoLens_eq_bot hbot_a, close2RhoLens_eq_bot hbot_b]
          unfold close2LegGS
          have hEqA : -1 / (2 * (close2G0 a / close2LegGR a)) = close2LegGR a / (-2 * close2G0 a) := by
            field_simp [(by linarith : close2LegGR a ≠ 0), hga.ne]
          have hEqB : -1 / (2 * (close2G0 b / close2LegGR b)) = close2LegGR b / (-2 * close2G0 b) := by
            field_simp [(by linarith : close2LegGR b ≠ 0), hgb.ne]
          rw [hEqA, hEqB]
          have h1 : close2LegGR a * (close2LegGR b / (-2 * close2G0 b)) =
              (close2LegGR a * close2LegGR b) / (-2 * close2G0 b) := by ring
          have h2 : close2LegGR b * (close2LegGR a / (-2 * close2G0 a)) =
              (close2LegGR a * close2LegGR b) / (-2 * close2G0 a) := by ring
          rw [h1, h2]
          exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) (by linarith) (by linarith)
        · push Not at hbot_a
          exfalso
          have ha_gt1 : 1 < a := close2LegGS_gt_corner_imp_gt_one ha_gt hbot_a
          have hga_eq : close2G0 a = -3 / 2 := by
            unfold close2G0; rw [Real.smoothTransition.zero_of_nonpos (by nlinarith only [ha_gt1])]; ring
          have hgb_eq : close2G0 b = -3 / 2 := by
            unfold close2G0; rw [Real.smoothTransition.zero_of_nonpos (by nlinarith only [ha_gt1, hlt])]; ring
          have hs_lt : close2LegGS a < close2LegGS b := by
            unfold close2LegGS; rw [hga_eq, hgb_eq]
            rw [div_lt_div_iff₀ (lt_of_lt_of_le (by norm_num) (close2G0_rad_ge_quarter a))
              (lt_of_lt_of_le (by norm_num) (close2G0_rad_ge_quarter b))]
            linarith only [hr_lt]
          linarith only [hs_lt, hbot_a, hbot_b]
      · push Not at hbot_b
        by_cases hbot_a : close2LegGS a ≤ -(Real.sqrt 3)⁻¹
        · right
          have hga := close2G0_lt_neg_half_of_gt ha_gt
          have hga_ge : -3 / 2 ≤ close2G0 a := (close2G0_bounds a).1
          rw [close2RhoLens_eq_bot hbot_a]
          unfold close2LegGS
          have hEqA : -1 / (2 * (close2G0 a / close2LegGR a)) = close2LegGR a / (-2 * close2G0 a) := by
            field_simp [(by linarith : close2LegGR a ≠ 0), hga.ne]
          rw [hEqA]
          have h3a : close2LegGR a ≤ 3 * (close2LegGR a / (-2 * close2G0 a)) := by
            rw [show 3 * (close2LegGR a / (-2 * close2G0 a)) = (3 * close2LegGR a) / (-2 * close2G0 a) by ring,
              le_div_iff₀ (by linarith)]
            nlinarith only [hga_ge, show 0 < close2LegGR a by linarith]
          have h3b : 3 * close2RhoLens (close2LegGS b) ≤ close2LegGR b := by
            have hrb_ge : 3 * Real.sqrt (3 / 4) ≤ close2LegGR b := by
              have hb_gt1 : 1 < b := close2LegGS_gt_corner_imp_gt_one (ha_gt.trans hlt) hbot_b
              have hgb_eq : close2G0 b = -3 / 2 := by
                unfold close2G0; rw [Real.smoothTransition.zero_of_nonpos (by nlinarith only [hb_gt1])]; ring
              have hs_eq : close2LegGS b = (-3 / 2) / close2LegGR b := by unfold close2LegGS; rw [hgb_eq]
              rw [hs_eq, lt_div_iff₀ (by linarith : 0 < close2LegGR b)] at hbot_b
              have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
              have hrad : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
                rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
              rw [hrad]
              have := mul_lt_mul_of_pos_left hbot_b hs3
              rw [show Real.sqrt 3 * (-(Real.sqrt 3)⁻¹ * close2LegGR b) = -close2LegGR b by field_simp [hs3.ne']] at this
              linarith
            have hρb_le := (close2RhoLens_bounds hsb.1.le (hsb.2.le.trans zero_le_one)).2
            linarith
          nlinarith only [h3a, h3b, hρb_lo, show 0 < close2LegGR a / (-2 * close2G0 a) from div_pos (by linarith) (by linarith)]
        · push Not at hbot_a
          left
          have ha1 : 1 < a := close2LegGS_gt_corner_imp_gt_one ha_gt hbot_a
          have hb1 : 1 < b := close2LegGS_gt_corner_imp_gt_one (ha_gt.trans hlt) hbot_b
          have hga_eq : close2G0 a = -3 / 2 := by
            unfold close2G0; rw [Real.smoothTransition.zero_of_nonpos (by nlinarith only [ha1])]; ring
          have hgb_eq : close2G0 b = -3 / 2 := by
            unfold close2G0; rw [Real.smoothTransition.zero_of_nonpos (by nlinarith only [hb1])]; ring
          have hs_lt : close2LegGS a < close2LegGS b := by
            unfold close2LegGS; rw [hga_eq, hgb_eq]
            rw [div_lt_div_iff₀ (lt_of_lt_of_le (by norm_num) (close2G0_rad_ge_quarter a))
              (lt_of_lt_of_le (by norm_num) (close2G0_rad_ge_quarter b))]
            linarith only [hr_lt]
          exact (close2RhoLens_strictAnti_on_neg ⟨hbot_a.le, hsa.2.le⟩ ⟨hbot_b.le, hsb.2.le⟩ hs_lt).le
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    rcases hkey with hρ_le | hrat_le
    · nlinarith only [hr_lt, hρ_le, ha10, hb10, hρa_hi, hρb_hi]
    · -- `r_a * ρ_b ≤ r_b * ρ_a` and `r_a < r_b ≤ 10` ⇒ `(r_a - ρ_a)(10 - ρ_b) < (r_b - ρ_b)(10 - ρ_a)`!
      -- Check: `(r_b - ρ_b)(10 - ρ_a) - (r_a - ρ_a)(10 - ρ_b) = 10(r_b - r_a) - 10(ρ_b - ρ_a) + (r_a ρ_b - r_b ρ_a)`
      -- `= 10 ((r_b - ρ_b) - (r_a - ρ_a)) + ...` — better:
      -- `(r_b - ρ_b)(10 - ρ_a) - (r_a - ρ_a)(10 - ρ_b)`:
      -- Write `ρ_b ≤ (r_b / r_a) ρ_a`:
      -- `r_a * ((r_b - ρ_b)(10 - ρ_a) - (r_a - ρ_a)(10 - ρ_b))`
      -- `= (10 - r_a) * (r_b * ρ_a - r_a * ρ_b) + (r_b - r_a) * (10 - ρ_a) * (r_a - ρ_a) + ...`!
      -- CHECK EXACT POLYNOMIAL IDENTITY:
      -- `r_a * ((r_b - ρ_b)(10 - ρ_a) - (r_a - ρ_a)(10 - ρ_b)) =`
      -- `(10 - r_a) * (r_b * ρ_a - r_a * ρ_b) + (r_b - r_a) * (r_a - ρ_a) * 10`!!
      -- WAIT A SECOND!! EXPAND RHS:
      -- `10 r_b ρ_a - 10 r_a ρ_b - r_a r_b ρ_a + r_a² ρ_b + 10 r_a r_b - 10 r_b ρ_a - 10 r_a² + 10 r_a ρ_a`
      -- `= 10 r_a r_b - 10 r_a² - 10 r_a ρ_b + 10 r_a ρ_a - r_a r_b ρ_a + r_a² ρ_b`
      -- `= r_a * (10 r_b - 10 r_a - 10 ρ_b + 10 ρ_a - r_b ρ_a + r_a ρ_b)`
      -- `= r_a * ((r_b - ρ_b)(10 - ρ_a) - (r_a - ρ_a)(10 - ρ_b))`!!
      -- **EXACT IDENTITY!!**
      have hid : close2LegGR a * ((close2LegGR b - close2RhoLens (close2LegGS b)) * (10 - close2RhoLens (close2LegGS a)) -
            (close2LegGR a - close2RhoLens (close2LegGS a)) * (10 - close2RhoLens (close2LegGS b))) =
          (10 - close2LegGR a) * (close2LegGR b * close2RhoLens (close2LegGS a) - close2LegGR a * close2RhoLens (close2LegGS b)) +
          10 * (close2LegGR b - close2LegGR a) * (close2LegGR a - close2RhoLens (close2LegGS a)) := by ring
      have h1 : 0 ≤ (10 - close2LegGR a) *
          (close2LegGR b * close2RhoLens (close2LegGS a) - close2LegGR a * close2RhoLens (close2LegGS b)) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : 0 < 10 * (close2LegGR b - close2LegGR a) * (close2LegGR a - close2RhoLens (close2LegGS a)) := by
        nlinarith only [hr_lt, hρa_lt]
      have hprod_pos : 0 < close2LegGR a * ((close2LegGR b - close2RhoLens (close2LegGS b)) * (10 - close2RhoLens (close2LegGS a)) -
          (close2LegGR a - close2RhoLens (close2LegGS a)) * (10 - close2RhoLens (close2LegGS b))) := by
        linarith only [hid, h1, h2]
      nlinarith only [hprod_pos, hρa_lo, hρa_lt]
  · have h1 : (close2LegGR a - close2RhoLens (close2LegGS a)) / (10 - close2RhoLens (close2LegGS a)) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    have h2 : 0 < (close2LegGR b - 10) / (165 / 16 - 10) := div_pos (by linarith) (by norm_num)
    linarith
  · exfalso; linarith
  · have : (close2LegGR a - 10) / (165 / 16 - 10) < (close2LegGR b - 10) / (165 / 16 - 10) :=
      div_lt_div_of_pos_right (by linarith) (by norm_num)
    linarith

lemma continuous_close2LegFV1 : ContinuousOn close2LegFV1 (Set.Ici (Real.sqrt (1 / 2))) := by
  have hFR : Continuous close2LegFR := Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)
  have hFS : Continuous close2LegFS :=
    continuous_const.div (continuous_const.mul hFR) (fun w₀ => (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))).ne')
  refine continuousOn_close2V1OfRS.comp (hFR.continuousOn.prodMk hFS.continuousOn) fun w₀ hw₀ => ?_
  have hs := close2LegFS_mem hw₀
  have h1 : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  exact ⟨trivial, by linarith [hs.1], by linarith [hs.2]⟩

lemma continuous_close2LegGV1 : ContinuousOn close2LegGV1 (Set.Ici (Real.sqrt (1 / 2))) := by
  have hGR : Continuous close2LegGR :=
    Real.continuous_sqrt.comp ((continuous_id.pow 2).add (contDiff_close2G0.continuous.pow 2))
  have hGS : Continuous close2LegGS :=
    contDiff_close2G0.continuous.div hGR (fun w₀ => (lt_of_lt_of_le (by norm_num) (close2G0_rad_ge_quarter w₀)).ne')
  refine continuousOn_close2V1OfRS.comp (hGR.continuousOn.prodMk hGS.continuousOn) fun w₀ hw₀ => ?_
  have hs := close2LegGS_mem hw₀
  exact ⟨trivial, hs.1.le, hs.2.le.trans zero_le_one⟩

/-- Upper endpoints `close2LegFWMax` and `close2LegGWMax` where each outer leg crosses `r = 165/16`. -/
def close2LegFWMax : ℝ := Real.sqrt ((165 / 16 : ℝ) ^ 2 - 1 / 4)
def close2LegGWMax : ℝ := Real.sqrt ((165 / 16 : ℝ) ^ 2 - 9 / 4)

lemma close2LegF_homeo :
    Set.Icc (Real.sqrt (1 / 2)) close2LegFWMax ≃ₜ Set.Icc (0 : ℝ) (9 / 8) := by
  have hle : Real.sqrt (1 / 2) ≤ close2LegFWMax :=
    Real.sqrt_le_sqrt (by norm_num)
  have h0 : close2LegFV1 (Real.sqrt (1 / 2)) = 0 := by
    have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hr : close2LegFR (Real.sqrt (1 / 2)) = Real.sqrt (3 / 4) := by unfold close2LegFR; rw [hsq]; norm_num
    have hs : close2LegFS (Real.sqrt (1 / 2)) = -(Real.sqrt 3)⁻¹ := by
      unfold close2LegFS; rw [hr, Real.sqrt_div (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]
    have hρ : close2RhoLens (-(Real.sqrt 3)⁻¹) = Real.sqrt (3 / 4) := by
      rw [close2RhoLens_eq_bot le_rfl, Real.sqrt_div (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]
    unfold close2LegFV1
    rw [close2V1OfRS_zero_iff (by have := close2LegFS_mem le_rfl; have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)); linarith)
      (by have := close2LegFS_mem le_rfl; linarith), hs, hr, hρ]
  have h1 : close2LegFV1 close2LegFWMax = 9 / 8 := by
    have hr : close2LegFR close2LegFWMax = 165 / 16 := by
      unfold close2LegFR close2LegFWMax
      rw [Real.sq_sqrt (by norm_num), show (165 / 16 : ℝ) ^ 2 - 1 / 4 + 1 / 4 = (165 / 16) ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
    have hs := close2LegFS_mem hle
    have hρ_lt1 : close2RhoLens (close2LegFS close2LegFWMax) < 1 := lt_of_le_of_lt
      (close2RhoLens_bounds (by
        have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
        linarith [hs.1]) (hs.2.le.trans zero_le_one)).2
      (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    unfold close2LegFV1 close2V1OfRS
    rw [hr, if_neg (by norm_num), if_neg (by linarith), if_neg (by norm_num)]; norm_num
  have hsm : StrictMonoOn close2LegFV1 (Set.Icc (Real.sqrt (1 / 2)) close2LegFWMax) :=
    close2LegFV1_strictMono.mono (fun _ hx => hx.1)
  have himg : close2LegFV1 '' Set.Icc (Real.sqrt (1 / 2)) close2LegFWMax = Set.Icc (0 : ℝ) (9 / 8) := by
    apply Set.Subset.antisymm
    · rintro v ⟨w₀, hw₀, rfl⟩
      exact ⟨h0 ▸ hsm.monotoneOn ⟨le_rfl, hle⟩ hw₀ hw₀.1, h1 ▸ hsm.monotoneOn hw₀ ⟨hle, le_rfl⟩ hw₀.2⟩
    · intro v hv
      have hmem : v ∈ Set.Icc (close2LegFV1 (Real.sqrt (1 / 2))) (close2LegFV1 close2LegFWMax) := by
        rw [h0, h1]; exact hv
      exact intermediate_value_Icc hle (continuous_close2LegFV1.mono fun _ hx => hx.1) hmem
  have hbij : Set.BijOn close2LegFV1 (Set.Icc (Real.sqrt (1 / 2)) close2LegFWMax) (Set.Icc (0 : ℝ) (9 / 8)) :=
    ⟨fun w₀ hw₀ => himg ▸ Set.mem_image_of_mem _ hw₀, hsm.injOn, fun v hv => by rwa [← himg] at hv⟩
  haveI : CompactSpace (Set.Icc (Real.sqrt (1 / 2)) close2LegFWMax) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv close2LegFV1)
    (Continuous.subtype_mk ((continuous_close2LegFV1.mono fun _ hx => hx.1).comp_continuous
      continuous_subtype_val (fun x => x.2)) _)

lemma close2LegG_homeo :
    Set.Icc (Real.sqrt (1 / 2)) close2LegGWMax ≃ₜ Set.Icc (0 : ℝ) (9 / 8) := by
  have hle : Real.sqrt (1 / 2) ≤ close2LegGWMax := Real.sqrt_le_sqrt (by norm_num)
  have h0 : close2LegGV1 (Real.sqrt (1 / 2)) = 0 := by
    have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hg0 : close2G0 (Real.sqrt (1 / 2)) = -1 / 2 := by
      unfold close2G0; rw [hsq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smoothTransition_half]; ring
    have hr : close2LegGR (Real.sqrt (1 / 2)) = Real.sqrt (3 / 4) := by unfold close2LegGR; rw [hsq, hg0]; norm_num
    have hs : close2LegGS (Real.sqrt (1 / 2)) = -(Real.sqrt 3)⁻¹ := close2TopS_corner
    have hρ : close2RhoLens (-(Real.sqrt 3)⁻¹) = Real.sqrt (3 / 4) := by
      rw [close2RhoLens_eq_bot le_rfl, Real.sqrt_div (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]
    unfold close2LegGV1
    rw [close2V1OfRS_zero_iff (by have := close2LegGS_mem le_rfl; linarith)
      (by have := close2LegGS_mem le_rfl; linarith), hs, hr, hρ]
  have h1 : close2LegGV1 close2LegGWMax = 9 / 8 := by
    have hg : close2G0 close2LegGWMax = -3 / 2 := by
      unfold close2G0 close2LegGWMax
      rw [Real.sq_sqrt (by norm_num), Real.smoothTransition.zero_of_nonpos (by norm_num)]; ring
    have hr : close2LegGR close2LegGWMax = 165 / 16 := by
      unfold close2LegGR; rw [hg]; unfold close2LegGWMax
      rw [Real.sq_sqrt (by norm_num), show (165 / 16 : ℝ) ^ 2 - 9 / 4 + (-3 / 2) ^ 2 = (165 / 16) ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
    have hs := close2LegGS_mem hle
    have hρ_lt1 : close2RhoLens (close2LegGS close2LegGWMax) < 1 := lt_of_le_of_lt
      (close2RhoLens_bounds hs.1.le (hs.2.le.trans zero_le_one)).2
      (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    unfold close2LegGV1 close2V1OfRS
    rw [hr, if_neg (by norm_num), if_neg (by linarith), if_neg (by norm_num)]; norm_num
  have hsm : StrictMonoOn close2LegGV1 (Set.Icc (Real.sqrt (1 / 2)) close2LegGWMax) :=
    close2LegGV1_strictMono.mono (fun _ hx => hx.1)
  have himg : close2LegGV1 '' Set.Icc (Real.sqrt (1 / 2)) close2LegGWMax = Set.Icc (0 : ℝ) (9 / 8) := by
    apply Set.Subset.antisymm
    · rintro v ⟨w₀, hw₀, rfl⟩
      exact ⟨h0 ▸ hsm.monotoneOn ⟨le_rfl, hle⟩ hw₀ hw₀.1, h1 ▸ hsm.monotoneOn hw₀ ⟨hle, le_rfl⟩ hw₀.2⟩
    · intro v hv
      have hmem : v ∈ Set.Icc (close2LegGV1 (Real.sqrt (1 / 2))) (close2LegGV1 close2LegGWMax) := by
        rw [h0, h1]; exact hv
      exact intermediate_value_Icc hle (continuous_close2LegGV1.mono fun _ hx => hx.1) hmem
  have hbij : Set.BijOn close2LegGV1 (Set.Icc (Real.sqrt (1 / 2)) close2LegGWMax) (Set.Icc (0 : ℝ) (9 / 8)) :=
    ⟨fun w₀ hw₀ => himg ▸ Set.mem_image_of_mem _ hw₀, hsm.injOn, fun v hv => by rwa [← himg] at hv⟩
  haveI : CompactSpace (Set.Icc (Real.sqrt (1 / 2)) close2LegGWMax) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv close2LegGV1)
    (Continuous.subtype_mk ((continuous_close2LegGV1.mono fun _ hx => hx.1).comp_continuous
      continuous_subtype_val (fun x => x.2)) _)

/-- Continuous angle curves `close2SFOfV1(v₁)` and `close2SGOfV1(v₁)` on `v₁ ∈ [0, 9/8]`
giving the exact `s`-coordinates where `C_F` and `C_G` cross radial level `v₁`. -/
def close2SFOfV1 (v₁ : ℝ) : ℝ :=
  close2LegFS (close2LegF_homeo.symm ⟨min (9 / 8) (max 0 v₁), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩).1

def close2SGOfV1 (v₁ : ℝ) : ℝ :=
  close2LegGS (close2LegG_homeo.symm ⟨min (9 / 8) (max 0 v₁), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩).1

lemma continuous_close2SFOfV1 : Continuous close2SFOfV1 := by
  have hFR : Continuous close2LegFR := Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)
  have hFS : Continuous close2LegFS :=
    continuous_const.div (continuous_const.mul hFR) (fun w₀ => (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))).ne')
  exact hFS.comp (continuous_subtype_val.comp (close2LegF_homeo.symm.continuous.comp
    (Continuous.subtype_mk (continuous_const.min (continuous_const.max continuous_id)) _)))

lemma continuous_close2SGOfV1 : Continuous close2SGOfV1 := by
  have hGR : Continuous close2LegGR :=
    Real.continuous_sqrt.comp ((continuous_id.pow 2).add (contDiff_close2G0.continuous.pow 2))
  have hGS : Continuous close2LegGS :=
    contDiff_close2G0.continuous.div hGR (fun w₀ => (lt_of_lt_of_le (by norm_num) (close2G0_rad_ge_quarter w₀)).ne')
  exact hGS.comp (continuous_subtype_val.comp (close2LegG_homeo.symm.continuous.comp
    (Continuous.subtype_mk (continuous_const.min (continuous_const.max continuous_id)) _)))

lemma close2SFOfV1_zero : close2SFOfV1 0 = -(Real.sqrt 3)⁻¹ := by
  unfold close2SFOfV1
  have h0 : (close2LegF_homeo.symm ⟨min (9 / 8) (max 0 (0 : ℝ)), _⟩).1 = Real.sqrt (1 / 2) := by
    have hEq : close2LegF_homeo ⟨Real.sqrt (1 / 2), ⟨le_rfl, Real.sqrt_le_sqrt (by norm_num)⟩⟩ =
        ⟨min (9 / 8) (max 0 (0 : ℝ)), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩ := by
      apply Subtype.ext
      have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have hr : close2LegFR (Real.sqrt (1 / 2)) = Real.sqrt (3 / 4) := by unfold close2LegFR; rw [hsq]; norm_num
      have hs : close2LegFS (Real.sqrt (1 / 2)) = -(Real.sqrt 3)⁻¹ := by
        unfold close2LegFS; rw [hr, Real.sqrt_div (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]
      have hρ : close2RhoLens (-(Real.sqrt 3)⁻¹) = Real.sqrt (3 / 4) := by
        rw [close2RhoLens_eq_bot le_rfl, Real.sqrt_div (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]
      change close2LegFV1 (Real.sqrt (1 / 2)) = min (9 / 8) (max 0 0)
      rw [max_self, min_eq_right (by norm_num)]
      unfold close2LegFV1
      rw [close2V1OfRS_zero_iff (by have := close2LegFS_mem le_rfl; have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)); linarith)
        (by have := close2LegFS_mem le_rfl; linarith), hs, hr, hρ]
    simpa using congrArg Subtype.val (close2LegF_homeo.symm_apply_eq.mpr hEq.symm)
  rw [h0]
  have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hr : close2LegFR (Real.sqrt (1 / 2)) = Real.sqrt (3 / 4) := by unfold close2LegFR; rw [hsq]; norm_num
  unfold close2LegFS; rw [hr, Real.sqrt_div (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]

lemma close2SGOfV1_zero : close2SGOfV1 0 = -(Real.sqrt 3)⁻¹ := by
  unfold close2SGOfV1
  have h0 : (close2LegG_homeo.symm ⟨min (9 / 8) (max 0 (0 : ℝ)), _⟩).1 = Real.sqrt (1 / 2) := by
    have hEq : close2LegG_homeo ⟨Real.sqrt (1 / 2), ⟨le_rfl, Real.sqrt_le_sqrt (by norm_num)⟩⟩ =
        ⟨min (9 / 8) (max 0 (0 : ℝ)), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩ := by
      apply Subtype.ext
      have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have hg0 : close2G0 (Real.sqrt (1 / 2)) = -1 / 2 := by
        unfold close2G0; rw [hsq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smoothTransition_half]; ring
      have hr : close2LegGR (Real.sqrt (1 / 2)) = Real.sqrt (3 / 4) := by unfold close2LegGR; rw [hsq, hg0]; norm_num
      have hs : close2LegGS (Real.sqrt (1 / 2)) = -(Real.sqrt 3)⁻¹ := close2TopS_corner
      have hρ : close2RhoLens (-(Real.sqrt 3)⁻¹) = Real.sqrt (3 / 4) := by
        rw [close2RhoLens_eq_bot le_rfl, Real.sqrt_div (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]
      change close2LegGV1 (Real.sqrt (1 / 2)) = min (9 / 8) (max 0 0)
      rw [max_self, min_eq_right (by norm_num)]
      unfold close2LegGV1
      rw [close2V1OfRS_zero_iff (by have := close2LegGS_mem le_rfl; linarith)
        (by have := close2LegGS_mem le_rfl; linarith), hs, hr, hρ]
    simpa using congrArg Subtype.val (close2LegG_homeo.symm_apply_eq.mpr hEq.symm)
  rw [h0]; exact close2TopS_corner

/-- **Strict Outer-Leg Separation**: `-1 < close2SGOfV1 v₁ < close2SFOfV1 v₁ < 0` for all `v₁ ∈ (0, 9/8]`! -/
lemma close2SG_lt_close2SF {v₁ : ℝ} (hv0 : 0 < v₁) (hv1 : v₁ ≤ 9 / 8) :
    -1 < close2SGOfV1 v₁ ∧ close2SGOfV1 v₁ < close2SFOfV1 v₁ ∧ close2SFOfV1 v₁ < 0 := by
  have hv_clamp : min (9 / 8) (max 0 v₁) = v₁ := by rw [max_eq_right hv0.le, min_eq_right hv1]
  set wF := (close2LegF_homeo.symm ⟨min (9 / 8) (max 0 v₁), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩).1
  set wG := (close2LegG_homeo.symm ⟨min (9 / 8) (max 0 v₁), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩).1
  have hwF_mem := (close2LegF_homeo.symm ⟨min (9 / 8) (max 0 v₁), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩).2
  have hwG_mem := (close2LegG_homeo.symm ⟨min (9 / 8) (max 0 v₁), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩).2
  have hvF : close2LegFV1 wF = v₁ := by
    have := congrArg Subtype.val (close2LegF_homeo.apply_symm_apply
      ⟨min (9 / 8) (max 0 v₁), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩)
    simpa [hv_clamp] using this
  have hvG : close2LegGV1 wG = v₁ := by
    have := congrArg Subtype.val (close2LegG_homeo.apply_symm_apply
      ⟨min (9 / 8) (max 0 v₁), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩)
    simpa [hv_clamp] using this
  have hwF_gt : Real.sqrt (1 / 2) < wF := by
    by_contra hle; push Not at hle
    have hEq : wF = Real.sqrt (1 / 2) := le_antisymm hle hwF_mem.1
    rw [hEq] at hvF
    have h0 : close2LegFV1 (Real.sqrt (1 / 2)) = 0 := by
      have := close2SFOfV1_zero; have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have hr : close2LegFR (Real.sqrt (1 / 2)) = Real.sqrt (3 / 4) := by unfold close2LegFR; rw [hsq]; norm_num
      have hs : close2LegFS (Real.sqrt (1 / 2)) = -(Real.sqrt 3)⁻¹ := by
        unfold close2LegFS; rw [hr, Real.sqrt_div (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]
      have hρ : close2RhoLens (-(Real.sqrt 3)⁻¹) = Real.sqrt (3 / 4) := by
        rw [close2RhoLens_eq_bot le_rfl, Real.sqrt_div (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]
      unfold close2LegFV1; rw [close2V1OfRS_zero_iff (by have := close2LegFS_mem le_rfl; have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)); linarith)
        (by have := close2LegFS_mem le_rfl; linarith), hs, hr, hρ]
    linarith
  have hwG_gt : Real.sqrt (1 / 2) < wG := by
    by_contra hle; push Not at hle
    have hEq : wG = Real.sqrt (1 / 2) := le_antisymm hle hwG_mem.1
    rw [hEq] at hvG
    have h0 : close2LegGV1 (Real.sqrt (1 / 2)) = 0 := by
      have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have hg0 : close2G0 (Real.sqrt (1 / 2)) = -1 / 2 := by
        unfold close2G0; rw [hsq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smoothTransition_half]; ring
      have hr : close2LegGR (Real.sqrt (1 / 2)) = Real.sqrt (3 / 4) := by unfold close2LegGR; rw [hsq, hg0]; norm_num
      have hs : close2LegGS (Real.sqrt (1 / 2)) = -(Real.sqrt 3)⁻¹ := close2TopS_corner
      have hρ : close2RhoLens (-(Real.sqrt 3)⁻¹) = Real.sqrt (3 / 4) := by
        rw [close2RhoLens_eq_bot le_rfl, Real.sqrt_div (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]
      unfold close2LegGV1; rw [close2V1OfRS_zero_iff (by have := close2LegGS_mem le_rfl; linarith)
        (by have := close2LegGS_mem le_rfl; linarith), hs, hr, hρ]
    linarith
  have hsF_mem := close2LegFS_mem hwF_mem.1
  have hsG_mem := close2LegGS_mem hwG_mem.1
  refine ⟨hsG_mem.1, ?_, hsF_mem.2⟩
  -- Prove `close2LegGS wG < close2LegFS wF` by contradiction!
  by_contra hge; push Not at hge
  set s := close2LegGS wG
  have hsF_gt_corner : -(Real.sqrt 3)⁻¹ < close2LegFS wF := by
    have hr_gt : Real.sqrt (3 / 4) < close2LegFR wF := by
      have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have h0 : close2LegFR (Real.sqrt (1 / 2)) = Real.sqrt (3 / 4) := by unfold close2LegFR; rw [hsq]; norm_num
      rw [← h0]; exact close2LegFR_strictMono le_rfl hwF_mem.1 hwF_gt
    unfold close2LegFS
    have hrad : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [lt_div_iff₀ (by positivity : 0 < 2 * close2LegFR wF)]
    rw [hrad] at hr_gt
    have := mul_lt_mul_of_pos_left hr_gt (inv_pos.mpr hs3)
    rw [show (Real.sqrt 3)⁻¹ * (Real.sqrt 3 / 2) = 1 / 2 by field_simp [hs3.ne']] at this
    linarith
  have hs_gt : -(Real.sqrt 3)⁻¹ < s := lt_of_lt_of_le hsF_gt_corner hge
  -- On the ray at angle `s ∈ (-1/√3, 0)`, `C_F` hits at `rF' = -1 / (2 s)` while `C_G` hits at `rG = close2LegGR wG = g0(wG) / s`.
  -- Since `g0(wG) < -1/2` and `s < 0`, `rF' < rG`!
  set rF' := -1 / (2 * s)
  have hgG : close2G0 wG < -1 / 2 := close2G0_lt_neg_half_of_gt hwG_gt
  have hrG_eq : close2LegGR wG = close2G0 wG / s := by
    have : s = close2G0 wG / close2LegGR wG := rfl
    have hr_pos : 0 < close2LegGR wG := Real.sqrt_pos.mpr (by positivity)
    rw [this, div_div_cancel₀ hgG.ne]
  have hrF'_lt_rG : rF' < close2LegGR wG := by
    have hs_neg : s < 0 := hsG_mem.2
    have h1 : rF' = (-1 / 2) / s := by dsimp only [rF']; field_simp [hs_neg.ne]
    rw [hrG_eq, h1, ← sub_pos, ← sub_div]
    exact div_pos_of_neg_of_neg (by linarith) hs_neg
  have hrF'_gt : Real.sqrt (3 / 4) < rF' := by
    have hs_neg : s < 0 := hsG_mem.2
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hrad : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hrad]; dsimp only [rF']
    have hmul : -1 < Real.sqrt 3 * s := by
      have := mul_lt_mul_of_pos_left hs_gt hs3
      rwa [mul_neg, mul_inv_cancel₀ hs3.ne'] at this
    rw [show (-1 : ℝ) / (2 * s) = 1 / (-2 * s) by ring, lt_div_iff₀ (by linarith)]
    linarith
  have hrF'_sq : 3 / 4 < rF' ^ 2 := by
    have hpos : 0 < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)
    nlinarith only [hrF'_gt, hpos, hsq]
  set wF' := Real.sqrt (rF' ^ 2 - 1 / 4)
  have hwF'_gt : Real.sqrt (1 / 2) < wF' := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hFR' : close2LegFR wF' = rF' := by
    unfold close2LegFR
    have hrF'_pos : 0 < rF' := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hrF'_gt
    dsimp only [wF']
    rw [Real.sq_sqrt (by linarith), show rF' ^ 2 - 1 / 4 + 1 / 4 = rF' ^ 2 by ring,
      Real.sqrt_sq hrF'_pos.le]
  have hFS' : close2LegFS wF' = s := by
    unfold close2LegFS; rw [hFR']
    have hs_neg : s < 0 := hsG_mem.2
    dsimp only [rF']; field_simp [hs_neg.ne]
  -- `close2V1OfRS · s` is strictly increasing in `r`:
  have hv1_lt : close2V1OfRS rF' s < close2V1OfRS (close2LegGR wG) s := by
    obtain ⟨hρ_lo, hρ_hi⟩ := close2RhoLens_bounds hsG_mem.1.le (hsG_mem.2.le.trans zero_le_one)
    have hρ_lt1 : close2RhoLens s < 1 := lt_of_le_of_lt hρ_hi (by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have hρ_lt_rF' : close2RhoLens s < rF' := lt_of_le_of_lt hρ_hi hrF'_gt
    have hρ_lt_rG : close2RhoLens s < close2LegGR wG := lt_trans hρ_lt_rF' hrF'_lt_rG
    unfold close2V1OfRS
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
    split_ifs with h1 h2
    · exact div_lt_div_of_pos_right (by linarith) (by linarith)
    · have ha : (rF' - close2RhoLens s) / (10 - close2RhoLens s) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hb : 0 < (close2LegGR wG - 10) / (165 / 16 - 10) := div_pos (by linarith) (by norm_num)
      linarith
    · exfalso; linarith
    · have : (rF' - 10) / (165 / 16 - 10) < (close2LegGR wG - 10) / (165 / 16 - 10) :=
        div_lt_div_of_pos_right (by linarith) (by norm_num)
      linarith
  have hFV1_lt : close2LegFV1 wF' < close2LegFV1 wF := by
    have h1 : close2LegFV1 wF' = close2V1OfRS rF' s := by unfold close2LegFV1; rw [hFR', hFS']
    have h2 : close2LegFV1 wF = close2V1OfRS (close2LegGR wG) s := by rw [hvF, ← hvG]; rfl
    rw [h1, h2]; exact hv1_lt
  have hw_lt : wF' < wF := by
    by_contra hle'; push Not at hle'
    have := close2LegFV1_strictMono.monotoneOn hwF_mem.1 hwF'_gt.le hle'
    linarith
  have hFR_lt : close2LegFR wF' < close2LegFR wF := close2LegFR_strictMono hwF'_gt.le hwF_mem.1 hw_lt
  have hFS_lt : close2LegFS wF' < close2LegFS wF := by
    unfold close2LegFS
    have hpos1 : 0 < close2LegFR wF' := Real.sqrt_pos.mpr (by positivity)
    have hpos2 : 0 < close2LegFR wF := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [hFS'] at hFS_lt
  linarith

/-! ### Part 2D: Piecewise-Linear Angular Homeomorphism `(v₁, θ) ↦ (v₁, θ')` on `[-9/8, 9/8] × S¹` -/

/-- Left and right linear angular branches (globally well-defined on `[-9/8, 9/8] × [-1, 1]`). -/
def close2AngSLeft (v₁ s : ℝ) : ℝ :=
  -1 + (1 - max 0 v₁ / 4) * (s + 1) / (close2SGOfV1 v₁ + 1)

def close2AngSRight (v₁ s : ℝ) : ℝ :=
  max 0 v₁ / 4 + (1 - max 0 v₁ / 4) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁)

/-- Piecewise-linear angular homeomorphism `s ↦ s'` on `[-1, 1]` parametrized by `v₁ ∈ [-9/8, 9/8]`:
- for `v₁ ≤ 0`: maps `[-1, -1/√3] ↦ [-1, 0]` and `[-1/√3, 1] ↦ [0, 1]`,
- for `v₁ > 0`: maps `[-1, s_G(v₁)] ↦ [-1, -v₁/4]`, `[s_G(v₁), s_F(v₁)] ↦ [-v₁/4, +v₁/4]`,
  `[s_F(v₁), 1] ↦ [+v₁/4, 1]`. -/
def close2AngS (v₁ s : ℝ) : ℝ :=
  if v₁ ≤ 0 then
    if s ≤ -(Real.sqrt 3)⁻¹ then close2AngSLeft v₁ s else close2AngSRight v₁ s
  else if s ≤ close2SGOfV1 v₁ then close2AngSLeft v₁ s
  else if s ≤ close2SFOfV1 v₁ then
    -(v₁ / 4) + (v₁ / 2) * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁)
  else close2AngSRight v₁ s

/-- Explicit inverse angular map `s' ↦ s` on `[-1, 1]` for `v₁ ∈ [-9/8, 9/8]`. -/
def close2AngSInv (v₁ s' : ℝ) : ℝ :=
  if v₁ ≤ 0 then
    if s' ≤ 0 then -1 + (1 - (Real.sqrt 3)⁻¹) * (s' + 1)
    else -(Real.sqrt 3)⁻¹ + (1 + (Real.sqrt 3)⁻¹) * s'
  else if s' ≤ -(v₁ / 4) then
    -1 + (close2SGOfV1 v₁ + 1) * (s' + 1) / (1 - v₁ / 4)
  else if s' ≤ v₁ / 4 then
    close2SGOfV1 v₁ + (close2SFOfV1 v₁ - close2SGOfV1 v₁) * (s' + v₁ / 4) / (v₁ / 2)
  else
    close2SFOfV1 v₁ + (1 - close2SFOfV1 v₁) * (s' - v₁ / 4) / (1 - v₁ / 4)

lemma close2SGOfV1_bounds (v₁ : ℝ) : -1 < close2SGOfV1 v₁ ∧ close2SGOfV1 v₁ < 0 := by
  unfold close2SGOfV1
  exact close2LegGS_mem (close2LegG_homeo.symm _).2.1

lemma close2SFOfV1_bounds (v₁ : ℝ) : -(Real.sqrt 3)⁻¹ ≤ close2SFOfV1 v₁ ∧ close2SFOfV1 v₁ < 0 := by
  unfold close2SFOfV1
  exact close2LegFS_mem (close2LegF_homeo.symm _).2.1

lemma close2SGOfV1_of_nonpos {v₁ : ℝ} (hv : v₁ ≤ 0) : close2SGOfV1 v₁ = -(Real.sqrt 3)⁻¹ := by
  have hEq : close2SGOfV1 v₁ = close2SGOfV1 0 := by
    unfold close2SGOfV1
    have hm : max (0 : ℝ) v₁ = max 0 0 := by rw [max_eq_left hv, max_self]
    congr 1; apply congrArg Subtype.val; apply congrArg close2LegG_homeo.symm; apply Subtype.ext; rw [hm]
  rw [hEq, close2SGOfV1_zero]

lemma close2SFOfV1_of_nonpos {v₁ : ℝ} (hv : v₁ ≤ 0) : close2SFOfV1 v₁ = -(Real.sqrt 3)⁻¹ := by
  have hEq : close2SFOfV1 v₁ = close2SFOfV1 0 := by
    unfold close2SFOfV1
    have hm : max (0 : ℝ) v₁ = max 0 0 := by rw [max_eq_left hv, max_self]
    congr 1; apply congrArg Subtype.val; apply congrArg close2LegF_homeo.symm; apply Subtype.ext; rw [hm]
  rw [hEq, close2SFOfV1_zero]

lemma continuous_close2AngSLeft : Continuous (fun p : ℝ × ℝ => close2AngSLeft p.1 p.2) := by
  unfold close2AngSLeft
  have h1 : Continuous (fun p : ℝ × ℝ => max (0 : ℝ) p.1 / 4) :=
    (continuous_const.max continuous_fst).div_const 4
  have hSG : Continuous (fun p : ℝ × ℝ => close2SGOfV1 p.1 + 1) :=
    (continuous_close2SGOfV1.comp continuous_fst).add continuous_const
  exact continuous_const.add (((continuous_const.sub h1).mul (continuous_snd.add continuous_const)).div hSG
    (fun p => by linarith [(close2SGOfV1_bounds p.1).1]))

lemma continuous_close2AngSRight : Continuous (fun p : ℝ × ℝ => close2AngSRight p.1 p.2) := by
  unfold close2AngSRight
  have h1 : Continuous (fun p : ℝ × ℝ => max (0 : ℝ) p.1 / 4) :=
    (continuous_const.max continuous_fst).div_const 4
  have hSF : Continuous (fun p : ℝ × ℝ => close2SFOfV1 p.1) :=
    continuous_close2SFOfV1.comp continuous_fst
  exact h1.add (((continuous_const.sub h1).mul (continuous_snd.sub hSF)).div (continuous_const.sub hSF)
    (fun p => by linarith [(close2SFOfV1_bounds p.1).2]))

lemma close2AngS_mem_Icc {v₁ s : ℝ} (hv : v₁ ≤ 9 / 8) (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    -1 ≤ close2AngS v₁ s ∧ close2AngS v₁ s ≤ 1 := by
  have hc_gt : -1 < -(Real.sqrt 3)⁻¹ := by
    have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    linarith
  have hc_lt : -(Real.sqrt 3)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
  unfold close2AngS
  split_ifs with hv0 hs_c hs_G hs_F
  · unfold close2AngSLeft
    rw [max_eq_left hv0, close2SGOfV1_of_nonpos hv0]
    have hdiv_nn : 0 ≤ (s + 1) / (-(Real.sqrt 3)⁻¹ + 1) := div_nonneg (by linarith) (by linarith)
    have hdiv_le : (s + 1) / (-(Real.sqrt 3)⁻¹ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    constructor <;> linarith
  · unfold close2AngSRight
    rw [max_eq_left hv0, close2SFOfV1_of_nonpos hv0]
    have hdiv_nn : 0 ≤ (s - -(Real.sqrt 3)⁻¹) / (1 - -(Real.sqrt 3)⁻¹) := div_nonneg (by linarith) (by linarith)
    have hdiv_le : (s - -(Real.sqrt 3)⁻¹) / (1 - -(Real.sqrt 3)⁻¹) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    constructor <;> linarith
  · push Not at hv0
    obtain ⟨hSG_gt, hSG_lt_SF, _⟩ := close2SG_lt_close2SF hv0 hv
    unfold close2AngSLeft; rw [max_eq_right hv0.le]
    have hdiv_nn : 0 ≤ (s + 1) / (close2SGOfV1 v₁ + 1) := div_nonneg (by linarith) (by linarith)
    have hdiv_le : (s + 1) / (close2SGOfV1 v₁ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hmul_nn : 0 ≤ (1 - v₁ / 4) * (s + 1) / (close2SGOfV1 v₁ + 1) := by
      rw [mul_div_assoc]; exact mul_nonneg (by linarith) hdiv_nn
    have hmul_le : (1 - v₁ / 4) * (s + 1) / (close2SGOfV1 v₁ + 1) ≤ 1 - v₁ / 4 := by
      rw [mul_div_assoc]; nlinarith only [hdiv_le, hv]
    constructor <;> linarith
  · push Not at hv0 hs_G
    obtain ⟨_, hSG_lt_SF, _⟩ := close2SG_lt_close2SF hv0 hv
    have hdiv_nn : 0 ≤ (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) :=
      div_nonneg (by linarith) (by linarith)
    have hdiv_le : (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    have hmul_nn : 0 ≤ (v₁ / 2) * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) := by
      rw [mul_div_assoc]; exact mul_nonneg (by linarith) hdiv_nn
    have hmul_le : (v₁ / 2) * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) ≤ v₁ / 2 := by
      rw [mul_div_assoc]; nlinarith only [hdiv_le, hv0]
    constructor <;> linarith
  · push Not at hv0 hs_G hs_F
    obtain ⟨_, _, hSF_lt⟩ := close2SG_lt_close2SF hv0 hv
    unfold close2AngSRight; rw [max_eq_right hv0.le]
    have hdiv_nn : 0 ≤ (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) := div_nonneg (by linarith) (by linarith)
    have hdiv_le : (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hmul_nn : 0 ≤ (1 - v₁ / 4) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) := by
      rw [mul_div_assoc]; exact mul_nonneg (by linarith) hdiv_nn
    have hmul_le : (1 - v₁ / 4) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) ≤ 1 - v₁ / 4 := by
      rw [mul_div_assoc]; nlinarith only [hdiv_le, hv]
    constructor <;> linarith

lemma close2AngS_eq_neg_one_iff {v₁ s : ℝ} (hv : v₁ ≤ 9 / 8) (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    close2AngS v₁ s = -1 ↔ s = -1 := by
  have hc_gt : -1 < -(Real.sqrt 3)⁻¹ := by
    have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    linarith
  have hc_lt : -(Real.sqrt 3)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
  unfold close2AngS
  split_ifs with hv0 hs_c hs_G hs_F
  · unfold close2AngSLeft; rw [max_eq_left hv0, close2SGOfV1_of_nonpos hv0]
    have hden : 0 < -(Real.sqrt 3)⁻¹ + 1 := by linarith
    constructor
    · intro h
      have h0 : (s + 1) / (-(Real.sqrt 3)⁻¹ + 1) = 0 := by linarith
      have := (div_eq_zero_iff.mp h0).resolve_right hden.ne'
      linarith
    · intro h; rw [h]; ring
  · unfold close2AngSRight; rw [max_eq_left hv0, close2SFOfV1_of_nonpos hv0]
    have hdiv : 0 ≤ (s - -(Real.sqrt 3)⁻¹) / (1 - -(Real.sqrt 3)⁻¹) := div_nonneg (by linarith) (by linarith)
    constructor <;> intro h <;> linarith
  · push Not at hv0
    obtain ⟨hSG_gt, _, _⟩ := close2SG_lt_close2SF hv0 hv
    unfold close2AngSLeft; rw [max_eq_right hv0.le]
    have hden : 0 < close2SGOfV1 v₁ + 1 := by linarith
    have hfac : 0 < 1 - v₁ / 4 := by linarith
    constructor
    · intro h
      have h0 : (1 - v₁ / 4) * (s + 1) / (close2SGOfV1 v₁ + 1) = 0 := by linarith
      have h1 := (div_eq_zero_iff.mp h0).resolve_right hden.ne'
      have h2 := (mul_eq_zero.mp h1).resolve_left hfac.ne'
      linarith
    · intro h; rw [h]; ring
  · push Not at hv0 hs_G
    obtain ⟨hSG_gt, hSG_lt_SF, _⟩ := close2SG_lt_close2SF hv0 hv
    have hdiv : 0 ≤ (v₁ / 2) * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    constructor <;> intro h <;> linarith
  · push Not at hv0 hs_G hs_F
    obtain ⟨hSG_gt, hSG_lt_SF, hSF_lt⟩ := close2SG_lt_close2SF hv0 hv
    unfold close2AngSRight; rw [max_eq_right hv0.le]
    have hdiv : 0 ≤ (1 - v₁ / 4) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    constructor <;> intro h <;> linarith

lemma close2AngS_eq_one_iff {v₁ s : ℝ} (hv : v₁ ≤ 9 / 8) (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    close2AngS v₁ s = 1 ↔ s = 1 := by
  have hc_gt : -1 < -(Real.sqrt 3)⁻¹ := by
    have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    linarith
  have hc_lt : -(Real.sqrt 3)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
  unfold close2AngS
  split_ifs with hv0 hs_c hs_G hs_F
  · unfold close2AngSLeft; rw [max_eq_left hv0, close2SGOfV1_of_nonpos hv0]
    have hdiv : (s + 1) / (-(Real.sqrt 3)⁻¹ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    constructor <;> intro h <;> linarith
  · unfold close2AngSRight; rw [max_eq_left hv0, close2SFOfV1_of_nonpos hv0]
    have hden : 0 < 1 - -(Real.sqrt 3)⁻¹ := by linarith
    constructor
    · intro h
      have h1 : (s - -(Real.sqrt 3)⁻¹) / (1 - -(Real.sqrt 3)⁻¹) = 1 := by linarith
      have := (div_eq_one_iff_eq hden.ne').mp h1
      linarith
    · intro h; rw [h]; field_simp [hden.ne']; ring
  · push Not at hv0
    obtain ⟨hSG_gt, hSG_lt_SF, hSF_lt⟩ := close2SG_lt_close2SF hv0 hv
    unfold close2AngSLeft; rw [max_eq_right hv0.le]
    have hdiv : (s + 1) / (close2SGOfV1 v₁ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hmul : (1 - v₁ / 4) * (s + 1) / (close2SGOfV1 v₁ + 1) ≤ 1 - v₁ / 4 := by
      rw [mul_div_assoc]; nlinarith only [hdiv, hv]
    constructor <;> intro h <;> linarith
  · push Not at hv0 hs_G
    obtain ⟨_, hSG_lt_SF, hSF_lt⟩ := close2SG_lt_close2SF hv0 hv
    have hdiv : (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    have hmul : (v₁ / 2) * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) ≤ v₁ / 2 := by
      rw [mul_div_assoc]; nlinarith only [hdiv, hv0]
    constructor <;> intro h <;> linarith
  · push Not at hv0 hs_G hs_F
    obtain ⟨_, _, hSF_lt⟩ := close2SG_lt_close2SF hv0 hv
    unfold close2AngSRight; rw [max_eq_right hv0.le]
    have hden : 0 < 1 - close2SFOfV1 v₁ := by linarith
    have hfac : 0 < 1 - v₁ / 4 := by linarith
    constructor
    · intro h
      have h1 : (1 - v₁ / 4) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) = 1 - v₁ / 4 := by linarith
      rw [mul_div_assoc] at h1
      have h2 : (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) = 1 :=
        mul_left_cancel₀ hfac.ne' (by linarith)
      have := (div_eq_one_iff_eq hden.ne').mp h2
      linarith
    · intro h; rw [h]; field_simp [hden.ne']; ring

lemma close2AngSInv_left_inv {v₁ s : ℝ} (hv : v₁ ≤ 9 / 8) (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    close2AngSInv v₁ (close2AngS v₁ s) = s := by
  have hc_gt : -1 < -(Real.sqrt 3)⁻¹ := by
    have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    linarith
  have hc_lt : -(Real.sqrt 3)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
  unfold close2AngS close2AngSInv
  by_cases hv0 : v₁ ≤ 0
  · rw [if_pos hv0, if_pos hv0]
    by_cases hs_c : s ≤ -(Real.sqrt 3)⁻¹
    · rw [if_pos hs_c]
      unfold close2AngSLeft; rw [max_eq_left hv0, close2SGOfV1_of_nonpos hv0]
      have hden : 0 < -(Real.sqrt 3)⁻¹ + 1 := by linarith
      have hle0 : -1 + (1 - 0 / 4) * (s + 1) / (-(Real.sqrt 3)⁻¹ + 1) ≤ 0 := by
        have h1 : (s + 1) / (-(Real.sqrt 3)⁻¹ + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
        linarith
      rw [if_pos hle0]; field_simp [hden.ne']; ring
    · rw [if_neg hs_c]
      push Not at hs_c
      unfold close2AngSRight; rw [max_eq_left hv0, close2SFOfV1_of_nonpos hv0]
      have hden : 0 < 1 - -(Real.sqrt 3)⁻¹ := by linarith
      have hgt0 : 0 < 0 / 4 + (1 - 0 / 4) * (s - -(Real.sqrt 3)⁻¹) / (1 - -(Real.sqrt 3)⁻¹) := by
        have : 0 < (s - -(Real.sqrt 3)⁻¹) / (1 - -(Real.sqrt 3)⁻¹) := div_pos (by linarith) hden
        linarith
      rw [if_neg (not_le.mpr hgt0)]; field_simp [hden.ne']; ring
  · rw [if_neg hv0, if_neg hv0]
    push Not at hv0
    obtain ⟨hSG_gt, hSG_lt_SF, hSF_lt⟩ := close2SG_lt_close2SF hv0 hv
    have hfac : 0 < 1 - v₁ / 4 := by linarith
    by_cases hs_G : s ≤ close2SGOfV1 v₁
    · rw [if_pos hs_G]
      unfold close2AngSLeft; rw [max_eq_right hv0.le]
      have hden : 0 < close2SGOfV1 v₁ + 1 := by linarith
      have hle : -1 + (1 - v₁ / 4) * (s + 1) / (close2SGOfV1 v₁ + 1) ≤ -(v₁ / 4) := by
        have h1 : (s + 1) / (close2SGOfV1 v₁ + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
        rw [mul_div_assoc]; nlinarith only [h1, hfac]
      rw [if_pos hle]; field_simp [hden.ne', hfac.ne']; ring
    · rw [if_neg hs_G]; push Not at hs_G
      by_cases hs_F : s ≤ close2SFOfV1 v₁
      · rw [if_pos hs_F]
        have hden : 0 < close2SFOfV1 v₁ - close2SGOfV1 v₁ := by linarith
        have hgt : -(v₁ / 4) < -(v₁ / 4) + (v₁ / 2) * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) := by
          have : 0 < (v₁ / 2) * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) :=
            div_pos (mul_pos (by linarith) (by linarith)) hden
          linarith
        have hle : -(v₁ / 4) + (v₁ / 2) * (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) ≤ v₁ / 4 := by
          have h1 : (s - close2SGOfV1 v₁) / (close2SFOfV1 v₁ - close2SGOfV1 v₁) ≤ 1 := (div_le_one hden).mpr (by linarith)
          rw [mul_div_assoc]; nlinarith only [h1, hv0]
        rw [if_neg (not_le.mpr hgt), if_pos hle]
        field_simp [hden.ne', hv0.ne']; ring
      · rw [if_neg hs_F]; push Not at hs_F
        unfold close2AngSRight; rw [max_eq_right hv0.le]
        have hden : 0 < 1 - close2SFOfV1 v₁ := by linarith
        have hgt : v₁ / 4 < v₁ / 4 + (1 - v₁ / 4) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) := by
          have : 0 < (1 - v₁ / 4) * (s - close2SFOfV1 v₁) / (1 - close2SFOfV1 v₁) :=
            div_pos (mul_pos hfac (by linarith)) hden
          linarith
        rw [if_neg (by linarith), if_neg (not_le.mpr hgt)]
        field_simp [hden.ne', hfac.ne']; ring

lemma close2AngS_right_inv {v₁ s' : ℝ} (hv : v₁ ≤ 9 / 8) (hs1 : -1 ≤ s') (hs2 : s' ≤ 1) :
    close2AngS v₁ (close2AngSInv v₁ s') = s' := by
  have hc_gt : -1 < -(Real.sqrt 3)⁻¹ := by
    have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    linarith
  have hc_lt : -(Real.sqrt 3)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
  unfold close2AngSInv close2AngS
  by_cases hv0 : v₁ ≤ 0
  · rw [if_pos hv0, if_pos hv0]
    by_cases hs0 : s' ≤ 0
    · rw [if_pos hs0]
      have hle : -1 + (1 - (Real.sqrt 3)⁻¹) * (s' + 1) ≤ -(Real.sqrt 3)⁻¹ := by nlinarith only [hc_gt, hs0]
      rw [if_pos hle]; unfold close2AngSLeft; rw [max_eq_left hv0, close2SGOfV1_of_nonpos hv0]
      field_simp [(by linarith : -(Real.sqrt 3)⁻¹ + 1 ≠ 0)]; ring
    · rw [if_neg hs0]; push Not at hs0
      have hgt : -(Real.sqrt 3)⁻¹ < -(Real.sqrt 3)⁻¹ + (1 + (Real.sqrt 3)⁻¹) * s' := by nlinarith only [hc_lt, hs0]
      rw [if_neg (not_le.mpr hgt)]; unfold close2AngSRight; rw [max_eq_left hv0, close2SFOfV1_of_nonpos hv0]
      field_simp [(by linarith : 1 - -(Real.sqrt 3)⁻¹ ≠ 0)]; ring
  · rw [if_neg hv0, if_neg hv0]
    push Not at hv0
    obtain ⟨hSG_gt, hSG_lt_SF, hSF_lt⟩ := close2SG_lt_close2SF hv0 hv
    have hfac : 0 < 1 - v₁ / 4 := by linarith
    by_cases h1 : s' ≤ -(v₁ / 4)
    · rw [if_pos h1]
      have hle : -1 + (close2SGOfV1 v₁ + 1) * (s' + 1) / (1 - v₁ / 4) ≤ close2SGOfV1 v₁ := by
        have hdiv : (s' + 1) / (1 - v₁ / 4) ≤ 1 := (div_le_one hfac).mpr (by linarith)
        rw [mul_div_assoc]; nlinarith only [hdiv, hSG_gt]
      rw [if_pos hle]; unfold close2AngSLeft; rw [max_eq_right hv0.le]
      field_simp [(by linarith : close2SGOfV1 v₁ + 1 ≠ 0), hfac.ne']; ring
    · rw [if_neg h1]; push Not at h1
      by_cases h2 : s' ≤ v₁ / 4
      · rw [if_pos h2]
        have hgt : close2SGOfV1 v₁ < close2SGOfV1 v₁ + (close2SFOfV1 v₁ - close2SGOfV1 v₁) * (s' + v₁ / 4) / (v₁ / 2) := by
          have : 0 < (close2SFOfV1 v₁ - close2SGOfV1 v₁) * (s' + v₁ / 4) / (v₁ / 2) :=
            div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
          linarith
        have hle : close2SGOfV1 v₁ + (close2SFOfV1 v₁ - close2SGOfV1 v₁) * (s' + v₁ / 4) / (v₁ / 2) ≤ close2SFOfV1 v₁ := by
          have hdiv : (s' + v₁ / 4) / (v₁ / 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          rw [mul_div_assoc]; nlinarith only [hdiv, hSG_lt_SF]
        rw [if_neg (not_le.mpr hgt), if_pos hle]
        field_simp [(by linarith : close2SFOfV1 v₁ - close2SGOfV1 v₁ ≠ 0), hv0.ne']; ring
      · rw [if_neg h2]; push Not at h2
        have hgt : close2SFOfV1 v₁ < close2SFOfV1 v₁ + (1 - close2SFOfV1 v₁) * (s' - v₁ / 4) / (1 - v₁ / 4) := by
          have : 0 < (1 - close2SFOfV1 v₁) * (s' - v₁ / 4) / (1 - v₁ / 4) :=
            div_pos (mul_pos (by linarith) (by linarith)) hfac
          linarith
        rw [if_neg (by linarith), if_neg (not_le.mpr hgt)]
        unfold close2AngSRight; rw [max_eq_right hv0.le]
        field_simp [(by linarith : 1 - close2SFOfV1 v₁ ≠ 0), hfac.ne']; ring

lemma close2AngSInv_mem_Icc {v₁ s' : ℝ} (hv : v₁ ≤ 9 / 8) (hs1 : -1 ≤ s') (hs2 : s' ≤ 1) :
    -1 ≤ close2AngSInv v₁ s' ∧ close2AngSInv v₁ s' ≤ 1 := by
  have hc_gt : -1 < -(Real.sqrt 3)⁻¹ := by
    have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    linarith
  have hc_lt : -(Real.sqrt 3)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
  unfold close2AngSInv
  split_ifs with hv0 h1 h2 h3
  · constructor <;> nlinarith only [hc_gt, hc_lt, hs1, h1]
  · push Not at h1; constructor <;> nlinarith only [hc_gt, hc_lt, h1, hs2]
  · push Not at hv0
    obtain ⟨hSG_gt, hSG_lt_SF, hSF_lt⟩ := close2SG_lt_close2SF hv0 hv
    have hfac : 0 < 1 - v₁ / 4 := by linarith
    have hdiv_nn : 0 ≤ (s' + 1) / (1 - v₁ / 4) := div_nonneg (by linarith) hfac.le
    have hdiv_le : (s' + 1) / (1 - v₁ / 4) ≤ 1 := (div_le_one hfac).mpr (by linarith)
    rw [mul_div_assoc]; constructor <;> nlinarith only [hSG_gt, hSG_lt_SF, hSF_lt, hdiv_nn, hdiv_le]
  · push Not at hv0 h2
    obtain ⟨hSG_gt, hSG_lt_SF, hSF_lt⟩ := close2SG_lt_close2SF hv0 hv
    have hdiv_nn : 0 ≤ (s' + v₁ / 4) / (v₁ / 2) := div_nonneg (by linarith) (by linarith)
    have hdiv_le : (s' + v₁ / 4) / (v₁ / 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    rw [mul_div_assoc]; constructor <;> nlinarith only [hSG_gt, hSG_lt_SF, hSF_lt, hdiv_nn, hdiv_le]
  · push Not at hv0 h2 h3
    obtain ⟨hSG_gt, hSG_lt_SF, hSF_lt⟩ := close2SG_lt_close2SF hv0 hv
    have hfac : 0 < 1 - v₁ / 4 := by linarith
    have hdiv_nn : 0 ≤ (s' - v₁ / 4) / (1 - v₁ / 4) := div_nonneg (by linarith) hfac.le
    have hdiv_le : (s' - v₁ / 4) / (1 - v₁ / 4) ≤ 1 := (div_le_one hfac).mpr (by linarith)
    rw [mul_div_assoc]; constructor <;> nlinarith only [hSG_gt, hSG_lt_SF, hSF_lt, hdiv_nn, hdiv_le]

/-- Joint continuity of `close2AngS` on `[-9/8, 9/8] × [-1, 1]` (proved cleanly via a 3-way
sandwich at `(0, -(√3)⁻¹)` and open-region coincidences away from it!). -/
lemma continuousOn_close2AngS :
    ContinuousOn (fun p : ℝ × ℝ => close2AngS p.1 p.2) (Set.Icc (-9 / 8 : ℝ) (9 / 8) ×ˢ Set.Icc (-1 : ℝ) 1) := by
  intro ⟨v₀, s₀⟩ hp₀
  set c := -(Real.sqrt 3)⁻¹
  have hv₀_le : v₀ ≤ 9 / 8 := hp₀.1.2
  by_cases hpos : 0 < v₀
  · -- Open nbhd `{p | 0 < p.1}`: 3 closed pieces with nonzero denominators!
    let U : Set (ℝ × ℝ) := {p | 0 < p.1}
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_fst
    have hU_mem : (v₀, s₀) ∈ U := hpos
    let D := (Set.Icc (-9 / 8 : ℝ) (9 / 8) ×ˢ Set.Icc (-1 : ℝ) 1) ∩ U
    let D1 := D ∩ {p : ℝ × ℝ | p.2 ≤ close2SGOfV1 p.1}
    let D2 := D ∩ {p : ℝ × ℝ | close2SGOfV1 p.1 ≤ p.2 ∧ p.2 ≤ close2SFOfV1 p.1}
    let D3 := D ∩ {p : ℝ × ℝ | close2SFOfV1 p.1 ≤ p.2}
    have hSG_cont : Continuous (fun p : ℝ × ℝ => close2SGOfV1 p.1) := continuous_close2SGOfV1.comp continuous_fst
    have hSF_cont : Continuous (fun p : ℝ × ℝ => close2SFOfV1 p.1) := continuous_close2SFOfV1.comp continuous_fst
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => close2AngS p.1 p.2) D1 := by
      refine (continuous_close2AngSLeft.continuousOn.mono (subset_univ _)).congr ?_
      intro p ⟨⟨_, hpU⟩, hp1⟩
      unfold close2AngS; rw [if_neg (not_le.mpr hpU), if_pos hp1]
    have hc3 : ContinuousOn (fun p : ℝ × ℝ => close2AngS p.1 p.2) D3 := by
      refine (continuous_close2AngSRight.continuousOn.mono (subset_univ _)).congr ?_
      intro p ⟨⟨hpD, hpU⟩, hp3⟩
      obtain ⟨_, hlt, _⟩ := close2SG_lt_close2SF hpU hpD.1.2
      unfold close2AngS; rw [if_neg (not_le.mpr hpU), if_neg (by linarith)]
      by_cases hF : p.2 ≤ close2SFOfV1 p.1
      · have heq : p.2 = close2SFOfV1 p.1 := le_antisymm hF hp3
        rw [if_pos hF, heq]; unfold close2AngSRight; rw [max_eq_right (le_of_lt hpU)]
        field_simp [(by linarith : close2SFOfV1 p.1 - close2SGOfV1 p.1 ≠ 0)]; ring
      · rw [if_neg hF]
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => close2AngS p.1 p.2) D2 := by
      have hmid : ContinuousOn (fun p : ℝ × ℝ =>
          -(p.1 / 4) + (p.1 / 2) * (p.2 - close2SGOfV1 p.1) / (close2SFOfV1 p.1 - close2SGOfV1 p.1)) D2 := by
        refine (continuousOn_const.add ?_).congr (fun _ _ => rfl) |>.mono subset_rfl
        all_goals skip
      -- Direct construction without dummy `congr`:
      have hmid' : ContinuousOn (fun p : ℝ × ℝ =>
          -(p.1 / 4) + (p.1 / 2) * (p.2 - close2SGOfV1 p.1) / (close2SFOfV1 p.1 - close2SGOfV1 p.1)) D2 := by
        exact (continuous_fst.div_const 4).neg.continuousOn.add
          (((continuous_fst.div_const 2).continuousOn.mul (continuous_snd.continuousOn.sub hSG_cont.continuousOn)).div
            (hSF_cont.continuousOn.sub hSG_cont.continuousOn) fun p ⟨⟨hpD, hpU⟩, _⟩ => by
              linarith [(close2SG_lt_close2SF hpU hpD.1.2).2.1])
      refine hmid'.congr ?_
      intro p ⟨⟨hpD, hpU⟩, hp2⟩
      obtain ⟨hSG_gt, hlt, _⟩ := close2SG_lt_close2SF hpU hpD.1.2
      unfold close2AngS; rw [if_neg (not_le.mpr hpU)]
      by_cases hG : p.2 ≤ close2SGOfV1 p.1
      · have heq : p.2 = close2SGOfV1 p.1 := le_antisymm hG hp2.1
        rw [if_pos hG, heq]; unfold close2AngSLeft; rw [max_eq_right (le_of_lt hpU)]
        field_simp [(by linarith : close2SGOfV1 p.1 + 1 ≠ 0)]; ring
      · rw [if_neg hG, if_pos hp2.2]
    -- Show `ContinuousWithinAt` at `(v₀, s₀)` in `D`:
    have hD_eq : D = (D1 ∪ D2) ∪ D3 := by
      ext p; simp only [D1, D2, D3, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hp
        rcases le_or_gt p.2 (close2SGOfV1 p.1) with h1 | h1
        · exact Or.inl (Or.inl ⟨hp, h1⟩)
        · rcases le_or_gt p.2 (close2SFOfV1 p.1) with h2 | h2
          · exact Or.inl (Or.inr ⟨hp, h1.le, h2⟩)
          · exact Or.inr ⟨hp, h2.le⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hD_cont : ContinuousOn (fun p : ℝ × ℝ => close2AngS p.1 p.2) D := by
      -- Pull back along subtype `D` where the 3 sets are closed in `D`!
      have h1_cl : IsClosed {x : D | x.1.2 ≤ close2SGOfV1 x.1.1} :=
        isClosed_le (continuous_snd.comp continuous_subtype_val) (hSG_cont.comp continuous_subtype_val)
      have h2_cl : IsClosed {x : D | close2SGOfV1 x.1.1 ≤ x.1.2 ∧ x.1.2 ≤ close2SFOfV1 x.1.1} :=
        (isClosed_le (hSG_cont.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)).inter
          (isClosed_le (continuous_snd.comp continuous_subtype_val) (hSF_cont.comp continuous_subtype_val))
      have h3_cl : IsClosed {x : D | close2SFOfV1 x.1.1 ≤ x.1.2} :=
        isClosed_le (hSF_cont.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)
      rw [continuousOn_iff_continuous_restrict]
      have huniv : (Set.univ : Set D) =
          ({x : D | x.1.2 ≤ close2SGOfV1 x.1.1} ∪ {x : D | close2SGOfV1 x.1.1 ≤ x.1.2 ∧ x.1.2 ≤ close2SFOfV1 x.1.1}) ∪
          {x : D | close2SFOfV1 x.1.1 ≤ x.1.2} := by
        ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, true_iff]
        rcases le_or_gt x.1.2 (close2SGOfV1 x.1.1) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_or_gt x.1.2 (close2SFOfV1 x.1.1) with h2 | h2
          · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
          · exact Or.inr h2.le
      rw [← continuousOn_univ, huniv]
      have hsub1 : ContinuousOn (fun x : D => close2AngS x.1.1 x.1.2) {x : D | x.1.2 ≤ close2SGOfV1 x.1.1} :=
        hc1.comp_continuous continuous_subtype_val (fun x hx => ⟨x.2, hx⟩)
      have hsub2 : ContinuousOn (fun x : D => close2AngS x.1.1 x.1.2)
          {x : D | close2SGOfV1 x.1.1 ≤ x.1.2 ∧ x.1.2 ≤ close2SFOfV1 x.1.1} :=
        hc2.comp_continuous continuous_subtype_val (fun x hx => ⟨x.2, hx⟩)
      have hsub3 : ContinuousOn (fun x : D => close2AngS x.1.1 x.1.2) {x : D | close2SFOfV1 x.1.1 ≤ x.1.2} :=
        hc3.comp_continuous continuous_subtype_val (fun x hx => ⟨x.2, hx⟩)
      exact (hsub1.union_of_isClosed hsub2 h1_cl h2_cl).union_of_isClosed hsub3 (h1_cl.union h2_cl) h3_cl
    exact (hD_cont (v₀, s₀) ⟨hp₀, hU_mem⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hU_mem)))
  · push Not at hpos
    by_cases hneg : v₀ < 0
    · -- Open nbhd `{p | p.1 < 0}`: 2 closed pieces (`s ≤ c` and `s ≥ c`)!
      let U : Set (ℝ × ℝ) := {p | p.1 < 0}
      have hU_open : IsOpen U := isOpen_lt continuous_fst continuous_const
      let D := (Set.Icc (-9 / 8 : ℝ) (9 / 8) ×ˢ Set.Icc (-1 : ℝ) 1) ∩ U
      have hD_cont : ContinuousOn (fun p : ℝ × ℝ => close2AngS p.1 p.2) D := by
        rw [continuousOn_iff_continuous_restrict]
        have h1_cl : IsClosed {x : D | x.1.2 ≤ c} := isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const
        have h2_cl : IsClosed {x : D | c ≤ x.1.2} := isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)
        have huniv : (Set.univ : Set D) = {x : D | x.1.2 ≤ c} ∪ {x : D | c ≤ x.1.2} := by
          ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, true_iff]; exact le_total _ _
        rw [← continuousOn_univ, huniv]
        have hsub1 : ContinuousOn (fun x : D => close2AngS x.1.1 x.1.2) {x : D | x.1.2 ≤ c} := by
          refine (continuous_close2AngSLeft.comp continuous_subtype_val).continuousOn.congr ?_
          intro x hx; unfold close2AngS; rw [if_pos x.2.2.le, if_pos hx]
        have hsub2 : ContinuousOn (fun x : D => close2AngS x.1.1 x.1.2) {x : D | c ≤ x.1.2} := by
          refine (continuous_close2AngSRight.comp continuous_subtype_val).continuousOn.congr ?_
          intro x hx; unfold close2AngS; rw [if_pos x.2.2.le]
          by_cases hle : x.1.2 ≤ c
          · have heq : x.1.2 = c := le_antisymm hle hx
            rw [if_pos hle, heq]; unfold close2AngSLeft close2AngSRight
            rw [max_eq_left x.2.2.le, close2SGOfV1_of_nonpos x.2.2.le, close2SFOfV1_of_nonpos x.2.2.le]
            have hc_gt : -1 < c := by
              have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
              dsimp only [c]; linarith
            field_simp [(by linarith : c + 1 ≠ 0)]; ring
          · rw [if_neg hle]
        exact hsub1.union_of_isClosed hsub2 h1_cl h2_cl
      exact (hD_cont (v₀, s₀) ⟨hp₀, hneg⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hneg)))
    · -- `v₀ = 0`!
      have hv₀_eq : v₀ = 0 := le_antisymm hpos (le_of_not_gt hneg)
      subst hv₀_eq
      by_cases hs_lt : s₀ < c
      · -- Open nbhd `{p | p.2 < close2SGOfV1 p.1 ∧ p.2 < c}` where `close2AngS = close2AngSLeft`!
        let U : Set (ℝ × ℝ) := {p | p.2 < close2SGOfV1 p.1 ∧ p.2 < c}
        have hU_open : IsOpen U :=
          (isOpen_lt continuous_snd (continuous_close2SGOfV1.comp continuous_fst)).inter
            (isOpen_lt continuous_snd continuous_const)
        have hU_mem : ((0 : ℝ), s₀) ∈ U := ⟨by rw [close2SGOfV1_zero]; exact hs_lt, hs_lt⟩
        have hcongr : ∀ p ∈ U, close2AngS p.1 p.2 = close2AngSLeft p.1 p.2 := fun p hp => by
          unfold close2AngS; split_ifs with hv1 h1 h2
          · rfl
          · exact absurd hp.2.le h1
          · rfl
          · exact absurd hp.1.le h2
          · exact absurd hp.1.le h2
        exact continuous_close2AngSLeft.continuousAt.continuousWithinAt.congr_of_eventuallyEq
          (Filter.mem_of_superset (nhdsWithin_le_nhds (hU_open.mem_nhds hU_mem)) hcongr)
          (hcongr _ hU_mem)
      · push Not at hs_lt
        by_cases hs_gt : c < s₀
        · -- Open nbhd `{p | close2SFOfV1 p.1 < p.2 ∧ c < p.2}` where `close2AngS = close2AngSRight`!
          let U : Set (ℝ × ℝ) := {p | close2SFOfV1 p.1 < p.2 ∧ c < p.2}
          have hU_open : IsOpen U :=
            (isOpen_lt (continuous_close2SFOfV1.comp continuous_fst) continuous_snd).inter
              (isOpen_lt continuous_const continuous_snd)
          have hU_mem : ((0 : ℝ), s₀) ∈ U := ⟨by rw [close2SFOfV1_zero]; exact hs_gt, hs_gt⟩
          have hcongr : ∀ p ∈ U, p.1 ≤ 9 / 8 → close2AngS p.1 p.2 = close2AngSRight p.1 p.2 := fun p hp hp_le => by
            unfold close2AngS; split_ifs with hv1 h1 h2 h3
            · exact absurd h1 (not_le.mpr hp.2)
            · rfl
            · push Not at hv1; linarith [(close2SG_lt_close2SF hv1 hp_le).2.1, hp.1]
            · exact absurd h3 (not_le.mpr hp.1)
            · rfl
          refine continuous_close2AngSRight.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
            (hcongr _ hU_mem (by norm_num))
          exact Filter.mem_of_superset
            (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hU_mem)))
            fun p hp => hcongr p hp.2 hp.1.1.2
        · -- The single corner point `(0, c)`: 3-way continuous squeeze!
          have hs₀_eq : s₀ = c := le_antisymm (le_of_not_gt hs_gt) hs_lt
          subst hs₀_eq
          have hc_gt : -1 < c := by
            have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
            dsimp only [c]; linarith
          have hL0 : close2AngSLeft 0 c = 0 := by
            unfold close2AngSLeft; rw [max_self, close2SGOfV1_zero]; field_simp [(by linarith : c + 1 ≠ 0)]; ring
          have hR0 : close2AngSRight 0 c = 0 := by
            unfold close2AngSRight; rw [max_self, close2SFOfV1_zero]; ring
          have hval0 : close2AngS 0 c = 0 := by
            unfold close2AngS; rw [if_pos le_rfl, if_pos le_rfl, hL0]
          let lo : ℝ × ℝ → ℝ := fun p => min (close2AngSLeft p.1 p.2) (min (close2AngSRight p.1 p.2) (-(max 0 p.1 / 4)))
          let hi : ℝ × ℝ → ℝ := fun p => max (close2AngSLeft p.1 p.2) (max (close2AngSRight p.1 p.2) (max 0 p.1 / 4))
          have hlo_cont : Continuous lo :=
            continuous_close2AngSLeft.min (continuous_close2AngSRight.min
              ((continuous_const.max continuous_fst).div_const 4).neg)
          have hhi_cont : Continuous hi :=
            continuous_close2AngSLeft.max (continuous_close2AngSRight.max
              ((continuous_const.max continuous_fst).div_const 4))
          have hlo0 : lo (0, c) = 0 := by simp [lo, hL0, hR0]
          have hhi0 : hi (0, c) = 0 := by simp [hi, hL0, hR0]
          have hbounds : ∀ p ∈ Set.Icc (-9 / 8 : ℝ) (9 / 8) ×ˢ Set.Icc (-1 : ℝ) 1,
              lo p ≤ close2AngS p.1 p.2 ∧ close2AngS p.1 p.2 ≤ hi p := fun p hp => by
            unfold close2AngS; split_ifs with hv1 h1 h2 h3
            · exact ⟨min_le_left _ _, le_max_left _ _⟩
            · exact ⟨(min_le_left _ _).trans' (min_le_right _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
            · exact ⟨min_le_left _ _, le_max_left _ _⟩
            · push Not at hv1 h2
              obtain ⟨_, hlt, _⟩ := close2SG_lt_close2SF hv1 hp.1.2
              have hdiv_nn : 0 ≤ (p.2 - close2SGOfV1 p.1) / (close2SFOfV1 p.1 - close2SGOfV1 p.1) :=
                div_nonneg (by linarith) (by linarith)
              have hdiv_le : (p.2 - close2SGOfV1 p.1) / (close2SFOfV1 p.1 - close2SGOfV1 p.1) ≤ 1 :=
                (div_le_one (by linarith)).mpr (by linarith)
              have hmul_nn : 0 ≤ (p.1 / 2) * (p.2 - close2SGOfV1 p.1) / (close2SFOfV1 p.1 - close2SGOfV1 p.1) := by
                rw [mul_div_assoc]; exact mul_nonneg (by linarith) hdiv_nn
              have hmul_le : (p.1 / 2) * (p.2 - close2SGOfV1 p.1) / (close2SFOfV1 p.1 - close2SGOfV1 p.1) ≤ p.1 / 2 := by
                rw [mul_div_assoc]; nlinarith only [hdiv_le, hv1]
              have hm : max (0 : ℝ) p.1 = p.1 := max_eq_right hv1.le
              constructor
              · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by rw [hm]; linarith))
              · exact (by rw [hm]; linarith : -(p.1 / 4) + (p.1 / 2) * (p.2 - close2SGOfV1 p.1) /
                  (close2SFOfV1 p.1 - close2SGOfV1 p.1) ≤ max 0 p.1 / 4).trans ((le_max_right _ _).trans (le_max_right _ _))
            · exact ⟨(min_le_left _ _).trans' (min_le_right _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
          change Filter.Tendsto (fun p : ℝ × ℝ => close2AngS p.1 p.2)
            (𝓝[Set.Icc (-9 / 8 : ℝ) (9 / 8) ×ˢ Set.Icc (-1 : ℝ) 1] (0, c)) (𝓝 (close2AngS 0 c))
          rw [hval0]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
            (hlo0 ▸ hlo_cont.continuousAt.continuousWithinAt)
            (hhi0 ▸ hhi_cont.continuousAt.continuousWithinAt)
            (Filter.mem_of_superset self_mem_nhdsWithin fun p hp => (hbounds p hp).1)
            (Filter.mem_of_superset self_mem_nhdsWithin fun p hp => (hbounds p hp).2)

/-- Lift `close2AngS` to `BoundaryS1` preserving the sign of `θ.1 0` (the cosine coordinate). -/
def close2AngS1 (v₁ : ℝ) (θ : BoundaryS1) (hv : v₁ ≤ 9 / 8) : BoundaryS1 :=
  let s' := close2AngS v₁ (θ.1 1)
  let r := Real.sqrt (max 0 (1 - s' ^ 2))
  let c' := if 0 ≤ θ.1 0 then r else -r
  ⟨WithLp.toLp 2 ![c', s'], by
    rw [mem_sphere_zero_iff_norm]
    have hθ_sum : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
      have h1 : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1
    have hs_b : -1 ≤ θ.1 1 ∧ θ.1 1 ≤ 1 := abs_le.mp (by
      have : (θ.1 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (θ.1 0)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (θ.1 1)])
    have hs'_b := close2AngS_mem_Icc hv hs_b.1 hs_b.2
    have h1s : 0 ≤ 1 - s' ^ 2 := by nlinarith only [hs'_b.1, hs'_b.2]
    have hsq : ‖(WithLp.toLp 2 ![c', s'] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcsq : c' ^ 2 = r ^ 2 := by dsimp only [c']; split_ifs <;> ring
      rw [hcsq]; dsimp only [r]; rw [Real.sq_sqrt (le_max_left _ _), max_eq_right h1s]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c', s'] : Euc 2)]⟩

/-- Inverse lift `close2AngS1Inv` on `BoundaryS1`. -/
def close2AngS1Inv (v₁ : ℝ) (θ' : BoundaryS1) (hv : v₁ ≤ 9 / 8) : BoundaryS1 :=
  let s := close2AngSInv v₁ (θ'.1 1)
  let r := Real.sqrt (max 0 (1 - s ^ 2))
  let c := if 0 ≤ θ'.1 0 then r else -r
  ⟨WithLp.toLp 2 ![c, s], by
    rw [mem_sphere_zero_iff_norm]
    have hθ_sum : (θ'.1 0) ^ 2 + (θ'.1 1) ^ 2 = 1 := by
      have h1 : ‖θ'.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ'.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1
    have hs_b : -1 ≤ θ'.1 1 ∧ θ'.1 1 ≤ 1 := abs_le.mp (by
      have : (θ'.1 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (θ'.1 0)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (θ'.1 1)])
    have hs_b' := close2AngSInv_mem_Icc hv hs_b.1 hs_b.2
    have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith only [hs_b'.1, hs_b'.2]
    have hsq : ‖(WithLp.toLp 2 ![c, s] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcsq : c ^ 2 = r ^ 2 := by dsimp only [c]; split_ifs <;> ring
      rw [hcsq]; dsimp only [r]; rw [Real.sq_sqrt (le_max_left _ _), max_eq_right h1s]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c, s] : Euc 2)]⟩

/-- Compact-space homeomorphism `(v₁, θ) ↦ (v₁, close2AngS1 v₁ θ)` on `[-9/8, 9/8] × BoundaryS1`,
automatically giving continuity of `close2AngS1Inv` via `Continuous.homeoOfEquivCompactToT2`! -/
def close2AngS1Homeo :
    (Set.Icc (-9 / 8 : ℝ) (9 / 8) × BoundaryS1) ≃ₜ (Set.Icc (-9 / 8 : ℝ) (9 / 8) × BoundaryS1) := by
  let e : (Set.Icc (-9 / 8 : ℝ) (9 / 8) × BoundaryS1) ≃ (Set.Icc (-9 / 8 : ℝ) (9 / 8) × BoundaryS1) :=
    { toFun := fun p => (p.1, close2AngS1 p.1.1 p.2 p.1.2.2)
      invFun := fun p => (p.1, close2AngS1Inv p.1.1 p.2 p.1.2.2)
      left_inv := fun ⟨v, θ⟩ => by
        ext1; rfl
        apply Subtype.ext; ext i
        have hθ_sum : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
          have h1 : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
          simpa only [Real.norm_eq_abs, sq_abs] using h1
        have hs_b : -1 ≤ θ.1 1 ∧ θ.1 1 ≤ 1 := abs_le.mp (by
          have : (θ.1 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (θ.1 0)]
          rw [← sq_abs] at this; nlinarith [abs_nonneg (θ.1 1)])
        have hs_inv : close2AngSInv v.1 (close2AngS v.1 (θ.1 1)) = θ.1 1 :=
          close2AngSInv_left_inv v.2.2 hs_b.1 hs_b.2
        fin_cases i
        · change (if 0 ≤ (if 0 ≤ θ.1 0 then Real.sqrt (max 0 (1 - close2AngS v.1 (θ.1 1) ^ 2))
            else -Real.sqrt (max 0 (1 - close2AngS v.1 (θ.1 1) ^ 2)))
            then Real.sqrt (max 0 (1 - close2AngSInv v.1 (close2AngS v.1 (θ.1 1)) ^ 2))
            else -Real.sqrt (max 0 (1 - close2AngSInv v.1 (close2AngS v.1 (θ.1 1)) ^ 2))) = θ.1 0
          rw [hs_inv, show 1 - (θ.1 1) ^ 2 = (θ.1 0) ^ 2 by linarith, max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs]
          rcases lt_trichotomy (θ.1 0) 0 with hlt | heq | hgt
          · rw [if_neg (not_le.mpr hlt)]
            have hne1 : θ.1 1 ≠ 1 := fun h => by nlinarith [h, hθ_sum]
            have hne_1 : θ.1 1 ≠ -1 := fun h => by nlinarith [h, hθ_sum]
            have hs'_b := close2AngS_mem_Icc v.2.2 hs_b.1 hs_b.2
            have hs'_ne1 : close2AngS v.1 (θ.1 1) ≠ 1 := mt (close2AngS_eq_one_iff v.2.2 hs_b.1 hs_b.2).mp hne1
            have hs'_ne_1 : close2AngS v.1 (θ.1 1) ≠ -1 := mt (close2AngS_eq_neg_one_iff v.2.2 hs_b.1 hs_b.2).mp hne_1
            have h1s_pos : 0 < 1 - close2AngS v.1 (θ.1 1) ^ 2 := by
              have hlt1 : close2AngS v.1 (θ.1 1) < 1 := lt_of_le_of_ne hs'_b.2 hs'_ne1
              have hgt_1 : -1 < close2AngS v.1 (θ.1 1) := lt_of_le_of_ne hs'_b.1 hs'_ne_1.symm
              nlinarith only [hlt1, hgt_1]
            have hr_pos : 0 < Real.sqrt (max 0 (1 - close2AngS v.1 (θ.1 1) ^ 2)) :=
              Real.sqrt_pos.mpr (lt_of_lt_of_le h1s_pos (le_max_right _ _))
            rw [if_neg (by linarith), abs_of_neg hlt, neg_neg]
          · rw [heq, abs_zero, neg_zero, if_self]
          · rw [if_pos hgt.le, if_pos (Real.sqrt_nonneg _), abs_of_pos hgt]
        · exact hs_inv
      right_inv := fun ⟨v, θ'⟩ => by
        ext1; rfl
        apply Subtype.ext; ext i
        have hθ_sum : (θ'.1 0) ^ 2 + (θ'.1 1) ^ 2 = 1 := by
          have h1 : ‖θ'.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ'.2, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
          simpa only [Real.norm_eq_abs, sq_abs] using h1
        have hs_b : -1 ≤ θ'.1 1 ∧ θ'.1 1 ≤ 1 := abs_le.mp (by
          have : (θ'.1 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (θ'.1 0)]
          rw [← sq_abs] at this; nlinarith [abs_nonneg (θ'.1 1)])
        have hs_inv : close2AngS v.1 (close2AngSInv v.1 (θ'.1 1)) = θ'.1 1 :=
          close2AngS_right_inv v.2.2 hs_b.1 hs_b.2
        have hs_ib := close2AngSInv_mem_Icc v.2.2 hs_b.1 hs_b.2
        fin_cases i
        · change (if 0 ≤ (if 0 ≤ θ'.1 0 then Real.sqrt (max 0 (1 - close2AngSInv v.1 (θ'.1 1) ^ 2))
            else -Real.sqrt (max 0 (1 - close2AngSInv v.1 (θ'.1 1) ^ 2)))
            then Real.sqrt (max 0 (1 - close2AngS v.1 (close2AngSInv v.1 (θ'.1 1)) ^ 2))
            else -Real.sqrt (max 0 (1 - close2AngS v.1 (close2AngSInv v.1 (θ'.1 1)) ^ 2))) = θ'.1 0
          rw [hs_inv, show 1 - (θ'.1 1) ^ 2 = (θ'.1 0) ^ 2 by linarith, max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs]
          rcases lt_trichotomy (θ'.1 0) 0 with hlt | heq | hgt
          · rw [if_neg (not_le.mpr hlt)]
            have hne1 : θ'.1 1 ≠ 1 := fun h => by nlinarith [h, hθ_sum]
            have hne_1 : θ'.1 1 ≠ -1 := fun h => by nlinarith [h, hθ_sum]
            have hs_ne1 : close2AngSInv v.1 (θ'.1 1) ≠ 1 := fun h =>
              hne1 (by rw [← hs_inv, h, (close2AngS_eq_one_iff v.2.2 hs_ib.1 hs_ib.2).mpr rfl])
            have hs_ne_1 : close2AngSInv v.1 (θ'.1 1) ≠ -1 := fun h =>
              hne_1 (by rw [← hs_inv, h, (close2AngS_eq_neg_one_iff v.2.2 hs_ib.1 hs_ib.2).mpr rfl])
            have h1s_pos : 0 < 1 - close2AngSInv v.1 (θ'.1 1) ^ 2 := by
              have hlt1 : close2AngSInv v.1 (θ'.1 1) < 1 := lt_of_le_of_ne hs_ib.2 hs_ne1
              have hgt_1 : -1 < close2AngSInv v.1 (θ'.1 1) := lt_of_le_of_ne hs_ib.1 hs_ne_1.symm
              nlinarith only [hlt1, hgt_1]
            have hr_pos : 0 < Real.sqrt (max 0 (1 - close2AngSInv v.1 (θ'.1 1) ^ 2)) :=
              Real.sqrt_pos.mpr (lt_of_lt_of_le h1s_pos (le_max_right _ _))
            rw [if_neg (by linarith), abs_of_neg hlt, neg_neg]
          · rw [heq, abs_zero, neg_zero, if_self]
          · rw [if_pos hgt.le, if_pos (Real.sqrt_nonneg _), abs_of_pos hgt]
        · exact hs_inv }
  haveI : CompactSpace (Set.Icc (-9 / 8 : ℝ) (9 / 8)) := isCompact_iff_compactSpace.mp isCompact_Icc
  haveI : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hcont_s : Continuous (fun p : Set.Icc (-9 / 8 : ℝ) (9 / 8) × BoundaryS1 => close2AngS p.1.1 (p.2.1 1)) := by
    have hp_cont : Continuous (fun p : Set.Icc (-9 / 8 : ℝ) (9 / 8) × BoundaryS1 => (p.1.1, p.2.1 1)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd))
    refine continuousOn_close2AngS.comp_continuous hp_cont fun p => ⟨p.1.2, ?_⟩
    have hθ_sum : (p.2.1 0) ^ 2 + (p.2.1 1) ^ 2 = 1 := by
      have h1 : ‖p.2.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.2.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1
    exact abs_le.mp (by
      have : (p.2.1 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.2.1 0)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (p.2.1 1)])
  have hcont_r : Continuous (fun p : Set.Icc (-9 / 8 : ℝ) (9 / 8) × BoundaryS1 =>
      Real.sqrt (max 0 (1 - close2AngS p.1.1 (p.2.1 1) ^ 2))) :=
    Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub (hcont_s.pow 2)))
  have hcont_c : Continuous (fun p : Set.Icc (-9 / 8 : ℝ) (9 / 8) × BoundaryS1 =>
      if 0 ≤ p.2.1 0 then Real.sqrt (max 0 (1 - close2AngS p.1.1 (p.2.1 1) ^ 2))
      else -Real.sqrt (max 0 (1 - close2AngS p.1.1 (p.2.1 1) ^ 2))) := by
    have hc_proj : Continuous (fun p : Set.Icc (-9 / 8 : ℝ) (9 / 8) × BoundaryS1 => p.2.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have h1_cl : IsClosed {p : Set.Icc (-9 / 8 : ℝ) (9 / 8) × BoundaryS1 | 0 ≤ p.2.1 0} :=
      isClosed_le continuous_const hc_proj
    have h2_cl : IsClosed {p : Set.Icc (-9 / 8 : ℝ) (9 / 8) × BoundaryS1 | p.2.1 0 ≤ 0} :=
      isClosed_le hc_proj continuous_const
    have huniv : (Set.univ : Set (Set.Icc (-9 / 8 : ℝ) (9 / 8) × BoundaryS1)) =
        {p | 0 ≤ p.2.1 0} ∪ {p | p.2.1 0 ≤ 0} := by
      ext p; simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, true_iff]; exact le_total _ _
    rw [← continuousOn_univ, huniv]
    refine (hcont_r.continuousOn.congr fun p hp => by simp [hp]).union_of_isClosed
      (hcont_r.neg.continuousOn.congr fun p hp => ?_) h1_cl h2_cl
    by_cases h0 : 0 ≤ p.2.1 0
    · have hzero : p.2.1 0 = 0 := le_antisymm hp h0
      have hθ_sum : (p.2.1 0) ^ 2 + (p.2.1 1) ^ 2 = 1 := by
        have h1 : ‖p.2.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.2.2, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
        simpa only [Real.norm_eq_abs, sq_abs] using h1
      have hs_pm : p.2.1 1 = 1 ∨ p.2.1 1 = -1 := by
        have hsq : (p.2.1 1) ^ 2 = 1 := by rw [hzero] at hθ_sum; linarith
        exact sq_eq_one_iff.mp hsq
      have hs'_sq : close2AngS p.1.1 (p.2.1 1) ^ 2 = 1 := by
        rcases hs_pm with h1 | h_1
        · rw [h1, (close2AngS_eq_one_iff p.1.2.2 (by norm_num) le_rfl).mpr rfl]; norm_num
        · rw [h_1, (close2AngS_eq_neg_one_iff p.1.2.2 le_rfl (by norm_num)).mpr rfl]; norm_num
      simp [h0, hs'_sq]
    · simp [h0]
  have hcont_e : Continuous e := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hcont_c
    · exact hcont_s
  exact Continuous.homeoOfEquivCompactToT2 (f := e) hcont_e

/-! ### Part 2E: Composite Excision Homeomorphism `close2ExcisionHomeo` & Manifold Excision -/

/-- Global homeomorphism `close2ToStraightNormHomeo : Euc4 ≃ₜ Euc4` applying `close2ToStraightW`
on `(w₁, w₂)` while keeping the normal coordinates `v = (x 0, x 3)` unchanged! -/
def close2ToStraightNormHomeo : Euc4 ≃ₜ Euc4 where
  toFun x :=
    let v := (euc4ToEuc2Prod x).2
    let w := close2ToStraightW x
    mkEuc4 (v 0) (w 1) (w 2) (v 1)
  invFun z :=
    let v : Euc 2 := WithLp.toLp 2 ![z 0, z 3]
    let y := close2StraightenHomeo.symm (mkEuc4 (close2RadV close2EtaH v 0) (z 1) (z 2) (close2RadV close2EtaH v 1))
    euc2ProdToEuc4 (close2RadUHomeo.symm (WithLp.toLp 2 ![y 1, y 2]), v)
  left_inv x := by
    set u := (euc4ToEuc2Prod x).1
    set v := (euc4ToEuc2Prod x).2
    have hv_eq : (WithLp.toLp 2 ![v 0, v 1] : Euc 2) = v := by ext i; fin_cases i <;> rfl
    have hw_eq : mkEuc4 (close2RadV close2EtaH v 0) (close2ToStraightW x 1) (close2ToStraightW x 2)
        (close2RadV close2EtaH v 1) = close2ToStraightW x := by
      ext i; fin_cases i
      · exact (close2Straighten_x0 (η := close2EtaH) _).symm
      · rfl
      · rfl
      · exact (close2Straighten_x3 (η := close2EtaH) _).symm
    change euc2ProdToEuc4 (close2RadUHomeo.symm (WithLp.toLp 2
      ![(close2StraightenHomeo.symm (mkEuc4 (close2RadV close2EtaH (WithLp.toLp 2 ![v 0, v 1]) 0)
          (close2ToStraightW x 1) (close2ToStraightW x 2)
          (close2RadV close2EtaH (WithLp.toLp 2 ![v 0, v 1]) 1))) 1,
        (close2StraightenHomeo.symm (mkEuc4 (close2RadV close2EtaH (WithLp.toLp 2 ![v 0, v 1]) 0)
          (close2ToStraightW x 1) (close2ToStraightW x 2)
          (close2RadV close2EtaH (WithLp.toLp 2 ![v 0, v 1]) 1))) 2]),
      WithLp.toLp 2 ![v 0, v 1]) = x
    rw [hv_eq, hw_eq]
    have hsym : close2StraightenHomeo.symm (close2ToStraightW x) =
        mkEuc4 (close2RadV close2EtaH v 0) (close2RadU u 0) (close2RadU u 1) (close2RadV close2EtaH v 1) :=
      close2StraightenHomeo.symm_apply_apply _
    rw [hsym]
    have hru : (WithLp.toLp 2 ![close2RadU u 0, close2RadU u 1] : Euc 2) = close2RadUHomeo u := by
      ext i; fin_cases i <;> rfl
    change euc2ProdToEuc4 (close2RadUHomeo.symm (WithLp.toLp 2 ![close2RadU u 0, close2RadU u 1]), v) = x
    rw [hru, close2RadUHomeo.symm_apply_apply]
    exact euc2ProdToEuc4_euc4ToEuc2Prod x
  right_inv z := by
    set v : Euc 2 := WithLp.toLp 2 ![z 0, z 3]
    set y := close2StraightenHomeo.symm (mkEuc4 (close2RadV close2EtaH v 0) (z 1) (z 2) (close2RadV close2EtaH v 1))
    have hy_fwd : close2Straighten close2EtaH y =
        mkEuc4 (close2RadV close2EtaH v 0) (z 1) (z 2) (close2RadV close2EtaH v 1) :=
      close2StraightenHomeo.apply_symm_apply _
    have hy0 : y 0 = close2RadV close2EtaH v 0 := by
      rw [← close2Straighten_x0 (η := close2EtaH) y, hy_fwd]; rfl
    have hy3 : y 3 = close2RadV close2EtaH v 1 := by
      rw [← close2Straighten_x3 (η := close2EtaH) y, hy_fwd]; rfl
    have hru : close2RadU (close2RadUHomeo.symm (WithLp.toLp 2 ![y 1, y 2])) = WithLp.toLp 2 ![y 1, y 2] :=
      close2RadUHomeo.apply_symm_apply _
    have hmk : mkEuc4 (close2RadV close2EtaH v 0)
        (close2RadU (close2RadUHomeo.symm (WithLp.toLp 2 ![y 1, y 2])) 0)
        (close2RadU (close2RadUHomeo.symm (WithLp.toLp 2 ![y 1, y 2])) 1)
        (close2RadV close2EtaH v 1) = y := by
      rw [hru]; ext i; fin_cases i
      · exact hy0.symm
      · rfl
      · rfl
      · exact hy3.symm
    have hW : close2ToStraightW (euc2ProdToEuc4 (close2RadUHomeo.symm (WithLp.toLp 2 ![y 1, y 2]), v)) =
        mkEuc4 (close2RadV close2EtaH v 0) (z 1) (z 2) (close2RadV close2EtaH v 1) := by
      unfold close2ToStraightW
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hmk]
      exact hy_fwd
    ext i; fin_cases i
    · change (euc4ToEuc2Prod (euc2ProdToEuc4 (close2RadUHomeo.symm (WithLp.toLp 2 ![y 1, y 2]), v))).2 0 = z 0
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    · change close2ToStraightW (euc2ProdToEuc4 (close2RadUHomeo.symm (WithLp.toLp 2 ![y 1, y 2]), v)) 1 = z 1
      rw [hW]; rfl
    · change close2ToStraightW (euc2ProdToEuc4 (close2RadUHomeo.symm (WithLp.toLp 2 ![y 1, y 2]), v)) 2 = z 2
      rw [hW]; rfl
    · change (euc4ToEuc2Prod (euc2ProdToEuc4 (close2RadUHomeo.symm (WithLp.toLp 2 ![y 1, y 2]), v))).2 1 = z 3
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  continuous_toFun := by
    have hv : Continuous (fun x : Euc4 => (euc4ToEuc2Prod x).2) := continuous_snd.comp continuous_euc4ToEuc2Prod
    have hw : Continuous close2ToStraightW := by
      unfold close2ToStraightW
      have hu := contDiff_close2RadU.continuous.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)
      have hv' := (contDiff_close2RadV close2EtaH_pos).continuous.comp hv
      refine (contDiff_close2Straighten close2EtaH_pos).continuous.comp ?_
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv'
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hu
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hu
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv'
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.comp hw
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.comp hw
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv
  continuous_invFun := by
    have hz (i : Fin 4) : Continuous (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hv : Continuous (fun z : Euc4 => (WithLp.toLp 2 ![z 0, z 3] : Euc 2)) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i; exact hz 0; exact hz 3
    have hv' := (contDiff_close2RadV close2EtaH_pos).continuous.comp hv
    have hy : Continuous (fun z : Euc4 => close2StraightenHomeo.symm
        (mkEuc4 (close2RadV close2EtaH (WithLp.toLp 2 ![z 0, z 3]) 0) (z 1) (z 2)
          (close2RadV close2EtaH (WithLp.toLp 2 ![z 0, z 3]) 1))) := by
      refine close2StraightenHomeo.symm.continuous.comp ?_
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv'
      · exact hz 1
      · exact hz 2
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv'
    have hy12 : Continuous (fun z : Euc4 => (WithLp.toLp 2
        ![(close2StraightenHomeo.symm (mkEuc4 (close2RadV close2EtaH (WithLp.toLp 2 ![z 0, z 3]) 0)
            (z 1) (z 2) (close2RadV close2EtaH (WithLp.toLp 2 ![z 0, z 3]) 1))) 1,
          (close2StraightenHomeo.symm (mkEuc4 (close2RadV close2EtaH (WithLp.toLp 2 ![z 0, z 3]) 0)
            (z 1) (z 2) (close2RadV close2EtaH (WithLp.toLp 2 ![z 0, z 3]) 1))) 2] : Euc 2)) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.comp hy
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.comp hy
    exact continuous_euc2ProdToEuc4.comp ((close2RadUHomeo.symm.continuous.comp hy12).prodMk hv)

lemma close2ToStraightNorm_shell_open (x : Euc4) :
    (close2Rlo < ‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖ ∧
      ‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖ < 165 / 16) ↔
    (15 / 32 < ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ < 33 / 32) := by
  have hRlo_pos := close2Rlo_pos_lt_eighth.1
  have hRlo_le : close2Rlo ≤ 1 / 5 := by linarith [close2Rlo_pos_lt_eighth.2]
  have hnorm_w : ‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖ ^ 2 =
      close2ToStraightW x 1 ^ 2 + close2ToStraightW x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hnorm_u : ‖close2RadU (euc4ToEuc2Prod x).1‖ ^ 2 =
      close2RadU (euc4ToEuc2Prod x).1 0 ^ 2 + close2RadU (euc4ToEuc2Prod x).1 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hsh := close2Straighten_maps_open_shell hRlo_pos.le hRlo_le (by norm_num : (9 : ℝ) ≤ 165 / 16)
    (mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
      (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
      (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1))
  have h1 : (close2Rlo < ‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖ ∧
      ‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖ < 165 / 16) ↔
      (close2Rlo ^ 2 < close2ToStraightW x 1 ^ 2 + close2ToStraightW x 2 ^ 2 ∧
        close2ToStraightW x 1 ^ 2 + close2ToStraightW x 2 ^ 2 < (165 / 16) ^ 2) := by
    rw [← hnorm_w]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;>
      nlinarith only [a, b, hRlo_pos, norm_nonneg (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)]
  have h2 : (close2Rlo ^ 2 < close2RadU (euc4ToEuc2Prod x).1 0 ^ 2 + close2RadU (euc4ToEuc2Prod x).1 1 ^ 2 ∧
      close2RadU (euc4ToEuc2Prod x).1 0 ^ 2 + close2RadU (euc4ToEuc2Prod x).1 1 ^ 2 < (165 / 16) ^ 2) ↔
      (close2Rlo < ‖close2RadU (euc4ToEuc2Prod x).1‖ ∧ ‖close2RadU (euc4ToEuc2Prod x).1‖ < 165 / 16) := by
    rw [← hnorm_u]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;>
      nlinarith only [a, b, hRlo_pos, norm_nonneg (close2RadU (euc4ToEuc2Prod x).1)]
  rw [h1]
  refine hsh.trans (h2.trans (and_congr norm_close2RadU_gt_iff_lo norm_close2RadU_lt_iff_hi))

lemma close2ToStraightNorm_shell_closed (x : Euc4) :
    (1 / 8 ≤ ‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖ ∧
      ‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖ ≤ 10) ↔
    (1 / 2 ≤ ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ ≤ 1) := by
  have hnorm_w : ‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖ ^ 2 =
      close2ToStraightW x 1 ^ 2 + close2ToStraightW x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hnorm_u : ‖close2RadU (euc4ToEuc2Prod x).1‖ ^ 2 =
      close2RadU (euc4ToEuc2Prod x).1 0 ^ 2 + close2RadU (euc4ToEuc2Prod x).1 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hsh := close2Straighten_maps_shell close2EtaH_pos (by linarith [close2EtaH_le_const])
    (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 5) (by norm_num : (9 : ℝ) ≤ 10)
    (mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
      (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1)
      (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1))
  have h1 : (1 / 8 ≤ ‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖ ∧
      ‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖ ≤ 10) ↔
      ((1 / 8 : ℝ) ^ 2 ≤ close2ToStraightW x 1 ^ 2 + close2ToStraightW x 2 ^ 2 ∧
        close2ToStraightW x 1 ^ 2 + close2ToStraightW x 2 ^ 2 ≤ 10 ^ 2) := by
    rw [← hnorm_w]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;>
      nlinarith only [a, b, norm_nonneg (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)]
  have h2 : ((1 / 8 : ℝ) ^ 2 ≤ close2RadU (euc4ToEuc2Prod x).1 0 ^ 2 + close2RadU (euc4ToEuc2Prod x).1 1 ^ 2 ∧
      close2RadU (euc4ToEuc2Prod x).1 0 ^ 2 + close2RadU (euc4ToEuc2Prod x).1 1 ^ 2 ≤ 10 ^ 2) ↔
      (1 / 8 ≤ ‖close2RadU (euc4ToEuc2Prod x).1‖ ∧ ‖close2RadU (euc4ToEuc2Prod x).1‖ ≤ 10) := by
    rw [← hnorm_u]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;>
      nlinarith only [a, b, norm_nonneg (close2RadU (euc4ToEuc2Prod x).1)]
  have hhalf_ge : 1 / 8 ≤ ‖close2RadU (euc4ToEuc2Prod x).1‖ ↔ 1 / 2 ≤ ‖(euc4ToEuc2Prod x).1‖ := by
    constructor
    · intro hge
      by_contra hlt; push Not at hlt
      have h1' : close2RadUFactor (‖(euc4ToEuc2Prod x).1‖ ^ 2) ≤ 1 / 4 := by
        have hmono := monotone_close2RadUFactor (show ‖(euc4ToEuc2Prod x).1‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 by
          nlinarith [norm_nonneg (euc4ToEuc2Prod x).1])
        have hf : close2RadUFactor ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by
          rw [close2RadUFactor_eq_exact (by norm_num) (by unfold close2RadUA; norm_num),
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
        linarith
      rw [norm_close2RadU_eq] at hge
      nlinarith only [hge, h1', hlt, (close2RadUFactor_pos_le (‖(euc4ToEuc2Prod x).1‖ ^ 2)).1,
        norm_nonneg (euc4ToEuc2Prod x).1]
    · intro hge
      have hmono := monotone_close2RadUFactor (show (1 / 2 : ℝ) ^ 2 ≤ ‖(euc4ToEuc2Prod x).1‖ ^ 2 by
        nlinarith [norm_nonneg (euc4ToEuc2Prod x).1])
      have hf : close2RadUFactor ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by
        rw [close2RadUFactor_eq_exact (by norm_num) (by unfold close2RadUA; norm_num),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
      rw [norm_close2RadU_eq]
      nlinarith only [hmono, hf, hge]
  rw [h1]
  refine hsh.trans (h2.trans (and_congr hhalf_ge norm_close2RadU_le_iff_one))

/-- Forward map `boostAnnulusOpen (1 / 8) → a4CubeOpen (1 + 1 / 8)` of `close2ExcisionHomeo`. -/
def close2ExcisionFun (x : boostAnnulusOpen (1 / 8)) : a4CubeOpen (1 + 1 / 8) := by
  have hx_u : 15 / 32 < ‖(euc4ToEuc2Prod x.1).1‖ ∧ ‖(euc4ToEuc2Prod x.1).1‖ < 33 / 32 :=
    ⟨by linarith [x.2.1], by linarith [x.2.2.1]⟩
  let w2 : Euc 2 := WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2]
  have hw2_sh : close2Rlo < ‖w2‖ ∧ ‖w2‖ < 165 / 16 := (close2ToStraightNorm_shell_open x.1).mpr hx_u
  have hr_pos : 0 < ‖w2‖ := lt_trans close2Rlo_pos_lt_eighth.1 hw2_sh.1
  let θ : BoundaryS1 := ⟨‖w2‖⁻¹ • w2, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
      inv_mul_cancel₀ hr_pos.ne']⟩
  have hs_b : -1 ≤ θ.1 1 ∧ θ.1 1 ≤ 1 := by
    have h1 : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    exact abs_le.mp (by have : (θ.1 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (θ.1 0)]; rw [← sq_abs] at this; nlinarith [abs_nonneg (θ.1 1)])
  let v₁ : ℝ := close2V1OfRS ‖w2‖ (θ.1 1)
  have hv₁_r : -9 / 8 < v₁ ∧ v₁ < 9 / 8 := close2V1OfRS_range hs_b.1 hs_b.2 hw2_sh.1 hw2_sh.2
  let θ' : BoundaryS1 := (close2AngS1Homeo (⟨v₁, ⟨hv₁_r.1.le, hv₁_r.2.le⟩⟩, θ)).2
  let vsq : Euc 2 := boostD2Square (euc4ToEuc2Prod x.1).2
  let v₃ : Euc 3 := WithLp.toLp 2 ![vsq 0, v₁, vsq 1]
  refine ⟨(θ', v₃), ?_⟩
  change a4CubeNorm v₃ < 1 + 1 / 8
  have hvsq_inf : max |vsq 0| |vsq 1| = ‖(euc4ToEuc2Prod x.1).2‖ := boostD2SquareFun_infNorm _
  have hv0 : |v₃ 0| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_left _ _).trans hvsq_inf.le) x.2.2.2
  have hv2 : |v₃ 2| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_right _ _).trans hvsq_inf.le) x.2.2.2
  have hv1 : |v₃ 1| < 1 + 1 / 8 := abs_lt.mpr ⟨by linarith [hv₁_r.1], by linarith [hv₁_r.2]⟩
  exact max_lt (max_lt hv0 hv1) hv2

/-- Inverse map `a4CubeOpen (1 + 1 / 8) → boostAnnulusOpen (1 / 8)` of `close2ExcisionHomeo`. -/
def close2ExcisionInvFun (q : a4CubeOpen (1 + 1 / 8)) : boostAnnulusOpen (1 / 8) := by
  have hv0 : |q.1.2 0| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) q.2
  have hv1 : |q.1.2 1| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2
  have hv2 : |q.1.2 2| < 1 + 1 / 8 := lt_of_le_of_lt (le_max_right _ _) q.2
  have hv1_r : -9 / 8 < q.1.2 1 ∧ q.1.2 1 < 9 / 8 := ⟨by linarith [(abs_lt.mp hv1).1], by linarith [(abs_lt.mp hv1).2]⟩
  let θ : BoundaryS1 := (close2AngS1Homeo.symm (⟨q.1.2 1, ⟨hv1_r.1.le, hv1_r.2.le⟩⟩, q.1.1)).2
  have hs_b : -1 ≤ θ.1 1 ∧ θ.1 1 ≤ 1 := by
    have h1 : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    exact abs_le.mp (by have : (θ.1 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (θ.1 0)]; rw [← sq_abs] at this; nlinarith [abs_nonneg (θ.1 1)])
  let r : ℝ := close2ROfV1S (q.1.2 1) (θ.1 1)
  have hr_sh : close2Rlo < r ∧ r < 165 / 16 := close2ROfV1S_range hs_b.1 hs_b.2 hv1_r.1 hv1_r.2
  have hr_pos : 0 < r := lt_trans close2Rlo_pos_lt_eighth.1 hr_sh.1
  let w2 : Euc 2 := r • θ.1
  let v : Euc 2 := boostD2Square.symm (WithLp.toLp 2 ![q.1.2 0, q.1.2 2])
  let x : Euc4 := close2ToStraightNormHomeo.symm (mkEuc4 (v 0) (w2 0) (w2 1) (v 1))
  have hnorm_fwd : close2ToStraightNormHomeo x = mkEuc4 (v 0) (w2 0) (w2 1) (v 1) :=
    close2ToStraightNormHomeo.apply_symm_apply _
  have hw2_eq : (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2) = w2 := by
    ext i; fin_cases i
    · exact congrArg (fun z : Euc4 => z 1) hnorm_fwd
    · exact congrArg (fun z : Euc4 => z 2) hnorm_fwd
  have hw2_norm : ‖w2‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
  have hu_sh : 15 / 32 < ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ < 33 / 32 :=
    (close2ToStraightNorm_shell_open x).mp (by rw [hw2_eq, hw2_norm]; exact hr_sh)
  have hv_eq : (euc4ToEuc2Prod x).2 = v := by
    ext i; fin_cases i
    · exact congrArg (fun z : Euc4 => z 0) hnorm_fwd
    · exact congrArg (fun z : Euc4 => z 3) hnorm_fwd
  have hv_lt : ‖(euc4ToEuc2Prod x).2‖ < 1 + 1 / 8 := by
    rw [hv_eq]
    change ‖boostD2SquareInvFun (WithLp.toLp 2 ![q.1.2 0, q.1.2 2])‖ < 1 + 1 / 8
    rw [boostD2SquareInvFun_norm]
    exact max_lt hv0 hv2
  exact ⟨x, by linarith [hu_sh.1], by linarith [hu_sh.2], hv_lt⟩

/-- **Explicit Exact Relative-Excision Homeomorphism** `boostAnnulusOpen (1 / 8) ≃ₜ a4CubeOpen (1 + 1 / 8)`
for `close2CollarEmbed r_e`! -/
def close2ExcisionHomeo : boostAnnulusOpen (1 / 8) ≃ₜ a4CubeOpen (1 + 1 / 8) where
  toFun := close2ExcisionFun
  invFun := close2ExcisionInvFun
  left_inv x := by
    apply Subtype.ext
    have hx_u : 15 / 32 < ‖(euc4ToEuc2Prod x.1).1‖ ∧ ‖(euc4ToEuc2Prod x.1).1‖ < 33 / 32 :=
      ⟨by linarith [x.2.1], by linarith [x.2.2.1]⟩
    set w2 : Euc 2 := WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2]
    have hw2_sh : close2Rlo < ‖w2‖ ∧ ‖w2‖ < 165 / 16 := (close2ToStraightNorm_shell_open x.1).mpr hx_u
    have hr_pos : 0 < ‖w2‖ := lt_trans close2Rlo_pos_lt_eighth.1 hw2_sh.1
    set θ : BoundaryS1 := ⟨‖w2‖⁻¹ • w2, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        inv_mul_cancel₀ hr_pos.ne']⟩
    have hs_b : -1 ≤ θ.1 1 ∧ θ.1 1 ≤ 1 := by
      have h1 : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      exact abs_le.mp (by have : (θ.1 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (θ.1 0)]; rw [← sq_abs] at this; nlinarith [abs_nonneg (θ.1 1)])
    set v₁ : ℝ := close2V1OfRS ‖w2‖ (θ.1 1)
    have hv₁_r : -9 / 8 < v₁ ∧ v₁ < 9 / 8 := close2V1OfRS_range hs_b.1 hs_b.2 hw2_sh.1 hw2_sh.2
    have hθ_inv : (close2AngS1Homeo.symm (⟨v₁, ⟨hv₁_r.1.le, hv₁_r.2.le⟩⟩,
        (close2AngS1Homeo (⟨v₁, ⟨hv₁_r.1.le, hv₁_r.2.le⟩⟩, θ)).2)).2 = θ := by
      have hfst : (close2AngS1Homeo (⟨v₁, ⟨hv₁_r.1.le, hv₁_r.2.le⟩⟩, θ)).1 = ⟨v₁, ⟨hv₁_r.1.le, hv₁_r.2.le⟩⟩ := rfl
      have hpair : (⟨v₁, ⟨hv₁_r.1.le, hv₁_r.2.le⟩⟩, (close2AngS1Homeo (⟨v₁, ⟨hv₁_r.1.le, hv₁_r.2.le⟩⟩, θ)).2) =
          close2AngS1Homeo (⟨v₁, ⟨hv₁_r.1.le, hv₁_r.2.le⟩⟩, θ) := Prod.ext hfst.symm rfl
      rw [hpair, close2AngS1Homeo.symm_apply_apply]
    have hr_inv : close2ROfV1S v₁ (θ.1 1) = ‖w2‖ := close2ROfV1S_left_inv hs_b.1 hs_b.2
    have hw2_rec : ‖w2‖ • θ.1 = w2 := by
      change ‖w2‖ • (‖w2‖⁻¹ • w2) = w2
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hv_rec : boostD2Square.symm (WithLp.toLp 2 ![(boostD2Square (euc4ToEuc2Prod x.1).2) 0,
        (boostD2Square (euc4ToEuc2Prod x.1).2) 1]) = (euc4ToEuc2Prod x.1).2 := by
      have h1 : (WithLp.toLp 2 ![(boostD2Square (euc4ToEuc2Prod x.1).2) 0,
          (boostD2Square (euc4ToEuc2Prod x.1).2) 1] : Euc 2) = boostD2Square (euc4ToEuc2Prod x.1).2 := by
        ext i; fin_cases i <;> rfl
      rw [h1, boostD2Square.symm_apply_apply]
    unfold close2ExcisionInvFun close2ExcisionFun
    dsimp only
    rw [hθ_inv, hr_inv, hw2_rec, hv_rec]
    exact close2ToStraightNormHomeo.symm_apply_apply x.1
  right_inv q := by
    apply Subtype.ext
    have hv1 : |q.1.2 1| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2
    have hv1_r : -9 / 8 < q.1.2 1 ∧ q.1.2 1 < 9 / 8 := ⟨by linarith [(abs_lt.mp hv1).1], by linarith [(abs_lt.mp hv1).2]⟩
    set θ : BoundaryS1 := (close2AngS1Homeo.symm (⟨q.1.2 1, ⟨hv1_r.1.le, hv1_r.2.le⟩⟩, q.1.1)).2
    have hs_b : -1 ≤ θ.1 1 ∧ θ.1 1 ≤ 1 := by
      have h1 : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      exact abs_le.mp (by have : (θ.1 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (θ.1 0)]; rw [← sq_abs] at this; nlinarith [abs_nonneg (θ.1 1)])
    set r : ℝ := close2ROfV1S (q.1.2 1) (θ.1 1)
    have hr_sh : close2Rlo < r ∧ r < 165 / 16 := close2ROfV1S_range hs_b.1 hs_b.2 hv1_r.1 hv1_r.2
    have hr_pos : 0 < r := lt_trans close2Rlo_pos_lt_eighth.1 hr_sh.1
    set w2 : Euc 2 := r • θ.1
    set v : Euc 2 := boostD2Square.symm (WithLp.toLp 2 ![q.1.2 0, q.1.2 2])
    set x : Euc4 := close2ToStraightNormHomeo.symm (mkEuc4 (v 0) (w2 0) (w2 1) (v 1))
    have hnorm_fwd : close2ToStraightNormHomeo x = mkEuc4 (v 0) (w2 0) (w2 1) (v 1) :=
      close2ToStraightNormHomeo.apply_symm_apply _
    have hw2_eq : (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2) = w2 := by
      ext i; fin_cases i
      · exact congrArg (fun z : Euc4 => z 1) hnorm_fwd
      · exact congrArg (fun z : Euc4 => z 2) hnorm_fwd
    have hv_eq : (euc4ToEuc2Prod x).2 = v := by
      ext i; fin_cases i
      · exact congrArg (fun z : Euc4 => z 0) hnorm_fwd
      · exact congrArg (fun z : Euc4 => z 3) hnorm_fwd
    have hw2_norm : ‖w2‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    have hθ_rec : (⟨‖w2‖⁻¹ • w2, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by rw [hw2_norm]; exact hr_pos)),
        inv_mul_cancel₀ (by rw [hw2_norm]; exact hr_pos.ne')]⟩ : BoundaryS1) = θ := by
      apply Subtype.ext; dsimp only [w2]; rw [hw2_norm, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    have hv1_rec : close2V1OfRS ‖w2‖ (θ.1 1) = q.1.2 1 := by
      rw [hw2_norm]; exact close2V1OfRS_right_inv hs_b.1 hs_b.2
    have hθ'_rec : (close2AngS1Homeo (⟨q.1.2 1, ⟨hv1_r.1.le, hv1_r.2.le⟩⟩, θ)).2 = q.1.1 := by
      have hfst : (close2AngS1Homeo.symm (⟨q.1.2 1, ⟨hv1_r.1.le, hv1_r.2.le⟩⟩, q.1.1)).1 =
          ⟨q.1.2 1, ⟨hv1_r.1.le, hv1_r.2.le⟩⟩ := by
        have h := congrArg Prod.fst (close2AngS1Homeo.apply_symm_apply (⟨q.1.2 1, ⟨hv1_r.1.le, hv1_r.2.le⟩⟩, q.1.1))
        exact h
      have hpair : (⟨q.1.2 1, ⟨hv1_r.1.le, hv1_r.2.le⟩⟩, θ) =
          close2AngS1Homeo.symm (⟨q.1.2 1, ⟨hv1_r.1.le, hv1_r.2.le⟩⟩, q.1.1) := Prod.ext hfst.symm rfl
      rw [hpair, close2AngS1Homeo.apply_symm_apply]
    unfold close2ExcisionFun close2ExcisionInvFun
    dsimp only
    ext1
    · change (close2AngS1Homeo (⟨close2V1OfRS ‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖
        ((‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖⁻¹ •
          (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)) 1), _⟩,
        ⟨‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖⁻¹ •
          (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2), _⟩)).2 = q.1.1
      have harg : (⟨close2V1OfRS ‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖
          ((‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖⁻¹ •
            (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)) 1), _⟩,
          (⟨‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖⁻¹ •
            (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2), _⟩ : BoundaryS1)) =
          (⟨q.1.2 1, ⟨hv1_r.1.le, hv1_r.2.le⟩⟩, θ) := by
        apply Prod.ext
        · apply Subtype.ext; simp only [hw2_eq]
          have hs_eq : (‖w2‖⁻¹ • w2) 1 = θ.1 1 := congrArg (fun z : BoundaryS1 => z.1 1) hθ_rec
          rw [hs_eq, hv1_rec]
        · apply Subtype.ext; simp only [hw2_eq]; exact congrArg Subtype.val hθ_rec
      rw [harg]; exact hθ'_rec
    · ext i; fin_cases i
      · change (boostD2Square (euc4ToEuc2Prod x).2) 0 = q.1.2 0
        rw [hv_eq, boostD2Square.apply_symm_apply]; rfl
      · change close2V1OfRS ‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖
          ((‖(WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)‖⁻¹ •
            (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2)) 1) = q.1.2 1
        simp only [hw2_eq]
        have hs_eq : (‖w2‖⁻¹ • w2) 1 = θ.1 1 := congrArg (fun z : BoundaryS1 => z.1 1) hθ_rec
        rw [hs_eq, hv1_rec]
      · change (boostD2Square (euc4ToEuc2Prod x).2) 1 = q.1.2 2
        rw [hv_eq, boostD2Square.apply_symm_apply]; rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hw_all : Continuous (fun x : boostAnnulusOpen (1 / 8) => close2ToStraightNormHomeo x.1) :=
      close2ToStraightNormHomeo.continuous.comp continuous_subtype_val
    have hw2 : Continuous (fun x : boostAnnulusOpen (1 / 8) =>
        (WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2] : Euc 2)) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.comp hw_all
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.comp hw_all
    have hnw_ne : ∀ x : boostAnnulusOpen (1 / 8),
        ‖(WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2] : Euc 2)‖ ≠ 0 := fun x =>
      (lt_trans close2Rlo_pos_lt_eighth.1 ((close2ToStraightNorm_shell_open x.1).mpr
        ⟨by linarith [x.2.1], by linarith [x.2.2.1]⟩).1).ne'
    have hθ : Continuous (fun x : boostAnnulusOpen (1 / 8) =>
        (⟨‖(WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2] : Euc 2)‖⁻¹ •
          (WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2] : Euc 2), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
              (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hnw_ne x)))), inv_mul_cancel₀ (hnw_ne x)]⟩ : BoundaryS1)) :=
      Continuous.subtype_mk ((hw2.norm.inv₀ hnw_ne).smul hw2) _
    have hs : Continuous (fun x : boostAnnulusOpen (1 / 8) =>
        (‖(WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2] : Euc 2)‖⁻¹ •
          (WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2] : Euc 2)) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp hθ)
    have hv1 : Continuous (fun x : boostAnnulusOpen (1 / 8) =>
        close2V1OfRS ‖(WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2] : Euc 2)‖
          ((‖(WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2] : Euc 2)‖⁻¹ •
            (WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2] : Euc 2)) 1)) := by
      refine continuousOn_close2V1OfRS.comp_continuous (hw2.norm.prodMk hs) fun x => ⟨trivial, ?_⟩
      have hθx : ‖‖(WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2] : Euc 2)‖⁻¹ •
          (WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2] : Euc 2)‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hnw_ne x)))), inv_mul_cancel₀ (hnw_ne x)]
      have h1 := PiLp.norm_apply_le (‖(WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2] : Euc 2)‖⁻¹ •
        (WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2] : Euc 2)) (1 : Fin 2)
      rw [hθx, Real.norm_eq_abs] at h1
      exact abs_le.mp h1
    have hθ' : Continuous (fun x : boostAnnulusOpen (1 / 8) => (close2ExcisionFun x).1.1) :=
      continuous_snd.comp (close2AngS1Homeo.continuous.comp ((Continuous.subtype_mk hv1 _).prodMk hθ))
    have hvsq : Continuous (fun x : boostAnnulusOpen (1 / 8) => boostD2Square (euc4ToEuc2Prod x.1).2) :=
      boostD2Square.continuous.comp (continuous_snd.comp (continuous_euc4ToEuc2Prod.comp continuous_subtype_val))
    have hv3 : Continuous (fun x : boostAnnulusOpen (1 / 8) => (close2ExcisionFun x).1.2) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hvsq
      · exact hv1
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hvsq
    exact hθ'.prodMk hv3
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hv (i : Fin 3) : Continuous (fun q : a4CubeOpen (1 + 1 / 8) => q.1.2 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp continuous_subtype_val)
    have hθ' : Continuous (fun q : a4CubeOpen (1 + 1 / 8) => q.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hθ : Continuous (fun q : a4CubeOpen (1 + 1 / 8) =>
        (close2AngS1Homeo.symm (⟨q.1.2 1, by
          have h1 : |q.1.2 1| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2
          exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩, q.1.1)).2) :=
      continuous_snd.comp (close2AngS1Homeo.symm.continuous.comp ((Continuous.subtype_mk (hv 1) _).prodMk hθ'))
    have hs : Continuous (fun q : a4CubeOpen (1 + 1 / 8) =>
        ((close2AngS1Homeo.symm (⟨q.1.2 1, by
          have h1 : |q.1.2 1| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2
          exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩, q.1.1)).2).1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp hθ)
    have hr : Continuous (fun q : a4CubeOpen (1 + 1 / 8) =>
        close2ROfV1S (q.1.2 1) (((close2AngS1Homeo.symm (⟨q.1.2 1, by
          have h1 : |q.1.2 1| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2
          exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩, q.1.1)).2).1 1)) := by
      refine continuousOn_close2ROfV1S.comp_continuous ((hv 1).prodMk hs) fun q => ⟨trivial, ?_⟩
      set θq := (close2AngS1Homeo.symm (⟨q.1.2 1, by
        have h1 : |q.1.2 1| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2
        exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩, q.1.1)).2
      have h1 := PiLp.norm_apply_le θq.1 (1 : Fin 2)
      rw [mem_sphere_zero_iff_norm.mp θq.2, Real.norm_eq_abs] at h1
      exact abs_le.mp h1
    have hw2 : Continuous (fun q : a4CubeOpen (1 + 1 / 8) =>
        close2ROfV1S (q.1.2 1) (((close2AngS1Homeo.symm (⟨q.1.2 1, by
          have h1 : |q.1.2 1| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2
          exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩, q.1.1)).2).1 1) •
        ((close2AngS1Homeo.symm (⟨q.1.2 1, by
          have h1 : |q.1.2 1| < 1 + 1 / 8 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2
          exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩, q.1.1)).2).1) :=
      hr.smul (continuous_subtype_val.comp hθ)
    have hv_euc : Continuous (fun q : a4CubeOpen (1 + 1 / 8) =>
        boostD2Square.symm (WithLp.toLp 2 ![q.1.2 0, q.1.2 2])) := by
      refine boostD2Square.symm.continuous.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_))
      fin_cases i; exact hv 0; exact hv 2
    refine close2ToStraightNormHomeo.symm.continuous.comp
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv_euc
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hw2
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hw2
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv_euc

/-- Exact box correspondence: `boostAnnulusBox ↔ a4CubeBox 1` under `close2ExcisionHomeo`. -/
theorem close2ExcisionHomeo_mem_box_iff (x : boostAnnulusOpen (1 / 8)) :
    x.1 ∈ boostAnnulusBox ↔ (close2ExcisionHomeo x).1 ∈ a4CubeBox 1 := by
  set w2 : Euc 2 := WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2]
  have hw2_sh : close2Rlo < ‖w2‖ ∧ ‖w2‖ < 165 / 16 :=
    (close2ToStraightNorm_shell_open x.1).mpr ⟨by linarith [x.2.1], by linarith [x.2.2.1]⟩
  have hr_pos : 0 < ‖w2‖ := lt_trans close2Rlo_pos_lt_eighth.1 hw2_sh.1
  have hs_b : -1 ≤ (‖w2‖⁻¹ • w2) 1 ∧ (‖w2‖⁻¹ • w2) 1 ≤ 1 := by
    have h1 := PiLp.norm_apply_le (‖w2‖⁻¹ • w2) (1 : Fin 2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne',
      Real.norm_eq_abs] at h1
    exact abs_le.mp h1
  set vsq := boostD2Square (euc4ToEuc2Prod x.1).2
  have hvsq_inf : max |vsq 0| |vsq 1| = ‖(euc4ToEuc2Prod x.1).2‖ := boostD2SquareFun_infNorm _
  change (1 / 2 ≤ ‖(euc4ToEuc2Prod x.1).1‖ ∧ ‖(euc4ToEuc2Prod x.1).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod x.1).2‖ ≤ 1) ↔
    a4CubeNorm (WithLp.toLp 2 ![vsq 0, close2V1OfRS ‖w2‖ ((‖w2‖⁻¹ • w2) 1), vsq 1]) ≤ 1
  rw [a4CubeNorm_le_iff]
  change (1 / 2 ≤ ‖(euc4ToEuc2Prod x.1).1‖ ∧ ‖(euc4ToEuc2Prod x.1).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod x.1).2‖ ≤ 1) ↔
    (|vsq 0| ≤ 1 ∧ |close2V1OfRS ‖w2‖ ((‖w2‖⁻¹ • w2) 1)| ≤ 1 ∧ |vsq 1| ≤ 1)
  rw [close2V1OfRS_abs_le_one_iff hs_b.1 hs_b.2, close2ToStraightNorm_shell_closed x.1]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(le_max_left _ _).trans (hvsq_inf.le.trans h3), ⟨h1, h2⟩, (le_max_right _ _).trans (hvsq_inf.le.trans h3)⟩
  · rintro ⟨h0, ⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, hvsq_inf ▸ max_le h0 h3⟩

/-- Exact Sheet F correspondence: `close2CollarEmbed r_e x ∈ parabSheetF ↔ close2ExcisionHomeo x ∈ boostFlatSheet0 4`. -/
theorem close2ExcisionHomeo_mem_sheetF_iff {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    (x : boostAnnulusOpen (1 / 8)) :
    close2CollarEmbed r_e x.1 ∈ Set.range parabSheetF ↔
      (close2ExcisionHomeo x).1 ∈ boostFlatSheet0 4 := by
  rw [close2CollarEmbed_mem_parabSheetF_iff hr hr4]
  set w2 : Euc 2 := WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2]
  have hw2_sh : close2Rlo < ‖w2‖ ∧ ‖w2‖ < 165 / 16 :=
    (close2ToStraightNorm_shell_open x.1).mpr ⟨by linarith [x.2.1], by linarith [x.2.2.1]⟩
  have hr_pos : 0 < ‖w2‖ := lt_trans close2Rlo_pos_lt_eighth.1 hw2_sh.1
  set r := ‖w2‖
  set s := (r⁻¹ • w2) 1
  have hs_eq : s = close2ToStraightW x.1 2 / r := by
    change r⁻¹ * close2ToStraightW x.1 2 = _; rw [div_eq_inv_mul]
  have hs_b : -1 ≤ s ∧ s ≤ 1 := by
    have h1 := PiLp.norm_apply_le (r⁻¹ • w2) (1 : Fin 2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne',
      Real.norm_eq_abs] at h1
    exact abs_le.mp h1
  set v₁ := close2V1OfRS r s
  have hv₁_r : -9 / 8 < v₁ ∧ v₁ < 9 / 8 := close2V1OfRS_range hs_b.1 hs_b.2 hw2_sh.1 hw2_sh.2
  have h0_iff : (euc4ToEuc2Prod x.1).2 0 = 0 ↔ (close2ExcisionHomeo x).1.2 0 = 0 :=
    (boostD2Square_coord_eq_zero_iff (euc4ToEuc2Prod x.1).2 0).symm
  have hs'_eq : (close2ExcisionHomeo x).1.1.1 1 = close2AngS v₁ s := rfl
  have hv1_eq : (close2ExcisionHomeo x).1.2 1 = v₁ := rfl
  change ((euc4ToEuc2Prod x.1).2 0 = 0 ∧ close2ToStraightW x.1 2 = -1 / 2) ↔
    ((close2ExcisionHomeo x).1.2 0 = 0 ∧ (close2ExcisionHomeo x).1.2 1 = max 0 (4 * (close2ExcisionHomeo x).1.1.1 1))
  rw [h0_iff, hs'_eq, hv1_eq]
  refine and_congr Iff.rfl ?_
  have hr_sq : r ^ 2 = close2ToStraightW x.1 1 ^ 2 + close2ToStraightW x.1 2 ^ 2 := by
    dsimp only [r, w2]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  constructor
  · intro hw1
    have hs_val : s = -1 / (2 * r) := by rw [hs_eq, hw1]; ring
    by_cases hw0_le : close2ToStraightW x.1 1 ^ 2 ≤ 1 / 2
    · have hr_le : r ≤ Real.sqrt (3 / 4) := by
        refine (Real.le_sqrt (by norm_num) (by positivity)).mp ?_ |>.symm |> fun _ => ?_
        -- Direct square bound:
        have : r ^ 2 ≤ 3 / 4 := by rw [hr_sq, hw1]; linarith
        exact Real.le_sqrt_of_sq_le this
      have hs_le : s ≤ -(Real.sqrt 3)⁻¹ := by
        rw [hs_val, div_le_iff₀ (by positivity : 0 < 2 * r)]
        have hrad : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
          rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rw [hrad] at hr_le
        have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have := mul_le_mul_of_nonneg_left hr_le (inv_pos.mpr hs3).le
        rw [show (Real.sqrt 3)⁻¹ * (Real.sqrt 3 / 2) = 1 / 2 by field_simp [hs3.ne']] at this
        linarith
      have hρ : close2RhoLens s = r := by
        rw [close2RhoLens_eq_bot hs_le, hs_val]; field_simp [hr_pos.ne']
      have hv0 : v₁ = 0 := (close2V1OfRS_zero_iff hs_b.1 hs_b.2).mpr hρ.symm
      rw [hv0]
      have hs'_np : close2AngS 0 s ≤ 0 := by
        unfold close2AngS; rw [if_pos le_rfl, if_pos hs_le]; unfold close2AngSLeft
        rw [max_self, close2SGOfV1_zero]
        have hc_gt : -1 < -(Real.sqrt 3)⁻¹ := by
          have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
          linarith
        have hdiv : (s + 1) / (-(Real.sqrt 3)⁻¹ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      rw [max_eq_left (by linarith)]
    · push Not at hw0_le
      set a := |close2ToStraightW x.1 1|
      have ha_gt : Real.sqrt (1 / 2) < a := by
        have hsq : (1 / 2 : ℝ) < a ^ 2 := by dsimp only [a]; rw [sq_abs]; exact hw0_le
        exact (Real.sqrt_lt' (by positivity)).mpr hsq
      have ha_le_max : a ≤ close2LegFWMax := by
        unfold close2LegFWMax
        refine Real.le_sqrt_of_sq_le ?_
        have : r ^ 2 < (165 / 16 : ℝ) ^ 2 := by nlinarith only [hw2_sh.2, hr_pos]
        rw [hr_sq, hw1] at this; dsimp only [a]; rw [sq_abs]; linarith
      have hr_eq : r = close2LegFR a := by
        unfold close2LegFR; dsimp only [a]; rw [sq_abs]
        rw [← Real.sqrt_sq hr_pos.le, hr_sq, hw1]; norm_num
      have hs_val' : s = close2LegFS a := by unfold close2LegFS; rw [← hr_eq]; exact hs_val
      have hv_eq : v₁ = close2LegFV1 a := by unfold close2LegFV1; rw [← hr_eq, ← hs_val']
      have hv_pos : 0 < v₁ := by
        have h0 : close2LegFV1 (Real.sqrt (1 / 2)) = 0 := by
          have := congrArg Subtype.val (close2LegF_homeo.apply_symm_apply ⟨0, ⟨le_rfl, by norm_num⟩⟩)
          have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
          have hr0 : close2LegFR (Real.sqrt (1 / 2)) = Real.sqrt (3 / 4) := by unfold close2LegFR; rw [hsq]; norm_num
          have hs0 : close2LegFS (Real.sqrt (1 / 2)) = -(Real.sqrt 3)⁻¹ := by
            unfold close2LegFS; rw [hr0, Real.sqrt_div (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]
          have hρ0 : close2RhoLens (-(Real.sqrt 3)⁻¹) = Real.sqrt (3 / 4) := by
            rw [close2RhoLens_eq_bot le_rfl, Real.sqrt_div (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]
          unfold close2LegFV1
          rw [close2V1OfRS_zero_iff (by have := close2LegFS_mem le_rfl; have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)); linarith)
            (by have := close2LegFS_mem le_rfl; linarith), hs0, hr0, hρ0]
        rw [hv_eq, ← h0]
        exact close2LegFV1_strictMono le_rfl ha_gt.le ha_gt
      have hs_eq_SF : s = close2SFOfV1 v₁ := by
        unfold close2SFOfV1
        have hclamp : min (9 / 8) (max 0 v₁) = v₁ := by rw [max_eq_right hv_pos.le, min_eq_right hv₁_r.2.le]
        have ha_rec : (close2LegF_homeo.symm ⟨min (9 / 8) (max 0 v₁),
            ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩).1 = a := by
          have hEq : close2LegF_homeo ⟨a, ⟨ha_gt.le, ha_le_max⟩⟩ =
              ⟨min (9 / 8) (max 0 v₁), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩ := by
            apply Subtype.ext; change close2LegFV1 a = min (9 / 8) (max 0 v₁); rw [hclamp, hv_eq]
          simpa using congrArg Subtype.val (close2LegF_homeo.symm_apply_eq.mpr hEq.symm)
        rw [ha_rec]; exact hs_val'
      have hs'_val : close2AngS v₁ s = v₁ / 4 := by
        rw [hs_eq_SF]
        obtain ⟨_, hlt, _⟩ := close2SG_lt_close2SF hv_pos hv₁_r.2.le
        unfold close2AngS
        rw [if_neg (not_le.mpr hv_pos), if_neg (not_le.mpr hlt), if_pos le_rfl]
        field_simp [(by linarith : close2SFOfV1 v₁ - close2SGOfV1 v₁ ≠ 0)]; ring
      rw [hs'_val, show 4 * (v₁ / 4) = v₁ by ring, max_eq_right hv_pos.le]
  · intro hv_max
    have hv_nn : 0 ≤ v₁ := hv_max ▸ le_max_left _ _
    rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
    · have hv0' : v₁ = 0 := hv0.symm
      have hr_eq : r = close2RhoLens s := (close2V1OfRS_zero_iff hs_b.1 hs_b.2).mp hv0'
      have hs'_np : close2AngS 0 s ≤ 0 := by
        rw [hv0'] at hv_max
        have : 4 * close2AngS 0 s ≤ 0 := (max_le_iff.mp hv_max.symm.le).2
        linarith
      have hs_le : s ≤ -(Real.sqrt 3)⁻¹ := by
        by_contra hgt; push Not at hgt
        unfold close2AngS at hs'_np
        rw [if_pos le_rfl, if_neg (not_le.mpr hgt)] at hs'_np
        unfold close2AngSRight at hs'_np
        rw [max_self, close2SFOfV1_zero] at hs'_np
        have hc_lt : -(Real.sqrt 3)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
        have : 0 < (s - -(Real.sqrt 3)⁻¹) / (1 - -(Real.sqrt 3)⁻¹) := div_pos (by linarith) (by linarith)
        linarith
      rw [close2RhoLens_eq_bot hs_le] at hr_eq
      have hs_neg : s < 0 := lt_of_le_of_lt hs_le (neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))))
      have hw1 : close2ToStraightW x.1 2 = r * s := by rw [hs_eq, mul_div_cancel₀ _ hr_pos.ne']
      rw [hw1, hr_eq]; field_simp [hs_neg.ne]
    · have hs'_val : close2AngS v₁ s = v₁ / 4 := by
        have hpos : 0 < 4 * close2AngS v₁ s := by
          by_contra hle; push Not at hle
          rw [max_eq_left hle] at hv_max; linarith
        rw [max_eq_right hpos.le] at hv_max; linarith
      have hs_val : s = close2SFOfV1 v₁ := by
        have hinv := close2AngSInv_left_inv hv₁_r.2.le hs_b.1 hs_b.2
        rw [hs'_val] at hinv; rw [← hinv]
        unfold close2AngSInv
        rw [if_neg (not_le.mpr hv_pos), if_neg (by linarith), if_pos le_rfl]
        field_simp [hv_pos.ne']; ring
      have hclamp : min (9 / 8) (max 0 v₁) = v₁ := by rw [max_eq_right hv_pos.le, min_eq_right hv₁_r.2.le]
      set wF := (close2LegF_homeo.symm ⟨min (9 / 8) (max 0 v₁),
        ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩).1
      have hvF : close2LegFV1 wF = v₁ := by
        have := congrArg Subtype.val (close2LegF_homeo.apply_symm_apply
          ⟨min (9 / 8) (max 0 v₁), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩)
        simpa [hclamp] using this
      have hsF : close2LegFS wF = s := hs_val.symm
      have hr_eq : r = close2LegFR wF := by
        have h1 : close2V1OfRS r s = close2V1OfRS (close2LegFR wF) s := by
          change v₁ = _; rw [← hvF]; unfold close2LegFV1; rw [hsF]
        have := congrArg (fun t => close2ROfV1S t s) h1
        rwa [close2ROfV1S_left_inv hs_b.1 hs_b.2, close2ROfV1S_left_inv hs_b.1 hs_b.2] at this
      have hw1 : close2ToStraightW x.1 2 = r * s := by rw [hs_eq, mul_div_cancel₀ _ hr_pos.ne']
      rw [hw1, hr_eq, ← hsF]; unfold close2LegFS
      field_simp [(Real.sqrt_pos.mpr (by positivity) : 0 < close2LegFR wF).ne']

/-- Exact Sheet G correspondence: `close2CollarEmbed r_e x ∈ parabSheetG ↔ close2ExcisionHomeo x ∈ boostFlatSheet1 4`. -/
theorem close2ExcisionHomeo_mem_sheetG_iff {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    (x : boostAnnulusOpen (1 / 8)) :
    close2CollarEmbed r_e x.1 ∈ Set.range parabSheetG ↔
      (close2ExcisionHomeo x).1 ∈ boostFlatSheet1 4 := by
  rw [close2CollarEmbed_mem_parabSheetG_iff hr hr4]
  set w2 : Euc 2 := WithLp.toLp 2 ![close2ToStraightW x.1 1, close2ToStraightW x.1 2]
  have hw2_sh : close2Rlo < ‖w2‖ ∧ ‖w2‖ < 165 / 16 :=
    (close2ToStraightNorm_shell_open x.1).mpr ⟨by linarith [x.2.1], by linarith [x.2.2.1]⟩
  have hr_pos : 0 < ‖w2‖ := lt_trans close2Rlo_pos_lt_eighth.1 hw2_sh.1
  set r := ‖w2‖
  set s := (r⁻¹ • w2) 1
  have hs_eq : s = close2ToStraightW x.1 2 / r := by
    change r⁻¹ * close2ToStraightW x.1 2 = _; rw [div_eq_inv_mul]
  have hs_b : -1 ≤ s ∧ s ≤ 1 := by
    have h1 := PiLp.norm_apply_le (r⁻¹ • w2) (1 : Fin 2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne',
      Real.norm_eq_abs] at h1
    exact abs_le.mp h1
  set v₁ := close2V1OfRS r s
  have hv₁_r : -9 / 8 < v₁ ∧ v₁ < 9 / 8 := close2V1OfRS_range hs_b.1 hs_b.2 hw2_sh.1 hw2_sh.2
  have h2_iff : (euc4ToEuc2Prod x.1).2 1 = 0 ↔ (close2ExcisionHomeo x).1.2 2 = 0 :=
    (boostD2Square_coord_eq_zero_iff (euc4ToEuc2Prod x.1).2 1).symm
  have hs'_eq : (close2ExcisionHomeo x).1.1.1 1 = close2AngS v₁ s := rfl
  have hv1_eq : (close2ExcisionHomeo x).1.2 1 = v₁ := rfl
  change ((euc4ToEuc2Prod x.1).2 1 = 0 ∧ close2ToStraightW x.1 2 = close2G0 (close2ToStraightW x.1 1)) ↔
    ((close2ExcisionHomeo x).1.2 2 = 0 ∧ (close2ExcisionHomeo x).1.2 1 = max 0 (-4 * (close2ExcisionHomeo x).1.1.1 1))
  rw [h2_iff, hs'_eq, hv1_eq]
  refine and_congr Iff.rfl ?_
  have hr_sq : r ^ 2 = close2ToStraightW x.1 1 ^ 2 + close2ToStraightW x.1 2 ^ 2 := by
    dsimp only [r, w2]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hG0_even : ∀ t : ℝ, close2G0 |t| = close2G0 t := fun t => by unfold close2G0; rw [sq_abs]
  constructor
  · intro hw1
    set a := |close2ToStraightW x.1 1|
    have hw1' : close2ToStraightW x.1 2 = close2G0 a := by rw [hw1, hG0_even]
    have hr_eq : r = Real.sqrt (a ^ 2 + close2G0 a ^ 2) := by
      rw [← Real.sqrt_sq hr_pos.le, hr_sq, hw1']; dsimp only [a]; rw [sq_abs]
    by_cases ha_le : a ≤ Real.sqrt (1 / 2)
    · have hs_top : s = close2TopS a := by unfold close2TopS; rw [hs_eq, hw1', hr_eq]
      have hs_mem : -(Real.sqrt 3)⁻¹ ≤ s ∧ s ≤ 1 := by
        rw [hs_top]
        exact ⟨(strictAntiOn_close2TopS.antitoneOn ⟨abs_nonneg _, ha_le⟩ ⟨by positivity, le_rfl⟩ ha_le).trans_eq'
            close2TopS_corner.symm,
          (strictAntiOn_close2TopS.antitoneOn ⟨le_rfl, by positivity⟩ ⟨abs_nonneg _, ha_le⟩ (abs_nonneg _)).trans_eq
            close2TopS_zero⟩
      have ha_rec : (close2TopW0Homeo.symm ⟨s, hs_mem⟩).1 = a := by
        have hEq : close2TopW0Homeo ⟨a, ⟨abs_nonneg _, ha_le⟩⟩ = ⟨s, hs_mem⟩ := by
          apply Subtype.ext; exact hs_top.symm
        simpa using congrArg Subtype.val (close2TopW0Homeo.symm_apply_eq.mpr hEq.symm)
      have hρ : close2RhoLens s = r := by
        rw [close2RhoLens_eq_top hs_mem.1 hs_mem.2, ha_rec, ← hr_eq]
      have hv0 : v₁ = 0 := (close2V1OfRS_zero_iff hs_b.1 hs_b.2).mpr hρ.symm
      rw [hv0]
      have hs'_nn : 0 ≤ close2AngS 0 s := by
        unfold close2AngS; rw [if_pos le_rfl]
        by_cases heq : s ≤ -(Real.sqrt 3)⁻¹
        · have hs_c : s = -(Real.sqrt 3)⁻¹ := le_antisymm heq hs_mem.1
          rw [if_pos heq, hs_c]; unfold close2AngSLeft; rw [max_self, close2SGOfV1_zero]
          have hc_gt : -1 < -(Real.sqrt 3)⁻¹ := by
            have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
            linarith
          field_simp [(by linarith : -(Real.sqrt 3)⁻¹ + 1 ≠ 0)]; ring
        · rw [if_neg heq]; unfold close2AngSRight; rw [max_self, close2SFOfV1_zero]
          have hc_lt : -(Real.sqrt 3)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
          have : 0 ≤ (s - -(Real.sqrt 3)⁻¹) / (1 - -(Real.sqrt 3)⁻¹) := div_nonneg (by linarith) (by linarith)
          linarith
      rw [max_eq_left (by linarith)]
    · push Not at ha_le
      have hr_eq' : r = close2LegGR a := hr_eq
      have hs_val' : s = close2LegGS a := by unfold close2LegGS; rw [hs_eq, hw1', ← hr_eq']
      have hv_eq : v₁ = close2LegGV1 a := by unfold close2LegGV1; rw [← hr_eq', ← hs_val']
      have ha_le_max : a ≤ close2LegGWMax := by
        by_contra hgt; push Not at hgt
        have hle_c : Real.sqrt (1 / 2) ≤ close2LegGWMax := Real.sqrt_le_sqrt (by norm_num)
        have hlt := close2LegGR_strictMono hle_c ha_le.le hgt
        have hmax_r : close2LegGR close2LegGWMax = 165 / 16 := by
          have hg : close2G0 close2LegGWMax = -3 / 2 := by
            unfold close2G0 close2LegGWMax
            rw [Real.sq_sqrt (by norm_num), Real.smoothTransition.zero_of_nonpos (by norm_num)]; ring
          unfold close2LegGR; rw [hg]; unfold close2LegGWMax
          rw [Real.sq_sqrt (by norm_num), show (165 / 16 : ℝ) ^ 2 - 9 / 4 + (-3 / 2) ^ 2 = (165 / 16) ^ 2 by ring,
            Real.sqrt_sq (by norm_num)]
        linarith [hw2_sh.2]
      have hv_pos : 0 < v₁ := by
        have h0 : close2LegGV1 (Real.sqrt (1 / 2)) = 0 := by
          have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
          have hg0 : close2G0 (Real.sqrt (1 / 2)) = -1 / 2 := by
            unfold close2G0; rw [hsq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smoothTransition_half]; ring
          have hr0 : close2LegGR (Real.sqrt (1 / 2)) = Real.sqrt (3 / 4) := by unfold close2LegGR; rw [hsq, hg0]; norm_num
          have hs0 : close2LegGS (Real.sqrt (1 / 2)) = -(Real.sqrt 3)⁻¹ := close2TopS_corner
          have hρ0 : close2RhoLens (-(Real.sqrt 3)⁻¹) = Real.sqrt (3 / 4) := by
            rw [close2RhoLens_eq_bot le_rfl, Real.sqrt_div (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]
          unfold close2LegGV1
          rw [close2V1OfRS_zero_iff (by have := close2LegGS_mem le_rfl; linarith)
            (by have := close2LegGS_mem le_rfl; linarith), hs0, hr0, hρ0]
        rw [hv_eq, ← h0]
        exact close2LegGV1_strictMono le_rfl ha_le.le ha_le
      have hs_eq_SG : s = close2SGOfV1 v₁ := by
        unfold close2SGOfV1
        have hclamp : min (9 / 8) (max 0 v₁) = v₁ := by rw [max_eq_right hv_pos.le, min_eq_right hv₁_r.2.le]
        have ha_rec : (close2LegG_homeo.symm ⟨min (9 / 8) (max 0 v₁),
            ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩).1 = a := by
          have hEq : close2LegG_homeo ⟨a, ⟨ha_le.le, ha_le_max⟩⟩ =
              ⟨min (9 / 8) (max 0 v₁), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩ := by
            apply Subtype.ext; change close2LegGV1 a = min (9 / 8) (max 0 v₁); rw [hclamp, hv_eq]
          simpa using congrArg Subtype.val (close2LegG_homeo.symm_apply_eq.mpr hEq.symm)
        rw [ha_rec]; exact hs_val'
      have hs'_val : close2AngS v₁ s = -(v₁ / 4) := by
        rw [hs_eq_SG]
        obtain ⟨hSG_gt, _, _⟩ := close2SG_lt_close2SF hv_pos hv₁_r.2.le
        unfold close2AngS
        rw [if_neg (not_le.mpr hv_pos), if_pos le_rfl]; unfold close2AngSLeft
        rw [max_eq_right hv_pos.le]
        field_simp [(by linarith : close2SGOfV1 v₁ + 1 ≠ 0)]; ring
      rw [hs'_val, show -4 * -(v₁ / 4) = v₁ by ring, max_eq_right hv_pos.le]
  · intro hv_max
    have hv_nn : 0 ≤ v₁ := hv_max ▸ le_max_left _ _
    rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
    · have hv0' : v₁ = 0 := hv0.symm
      have hr_eq : r = close2RhoLens s := (close2V1OfRS_zero_iff hs_b.1 hs_b.2).mp hv0'
      have hs'_nn : 0 ≤ close2AngS 0 s := by
        rw [hv0'] at hv_max
        have : -4 * close2AngS 0 s ≤ 0 := (max_le_iff.mp hv_max.symm.le).2
        linarith
      have hs_ge : -(Real.sqrt 3)⁻¹ ≤ s := by
        by_contra hlt; push Not at hlt
        unfold close2AngS at hs'_nn
        rw [if_pos le_rfl, if_pos hlt.le] at hs'_nn
        unfold close2AngSLeft at hs'_nn
        rw [max_self, close2SGOfV1_zero] at hs'_nn
        have hc_gt : -1 < -(Real.sqrt 3)⁻¹ := by
          have : (Real.sqrt 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
          linarith
        have : (s + 1) / (-(Real.sqrt 3)⁻¹ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      rw [close2RhoLens_eq_top hs_ge hs_b.2] at hr_eq
      set w0' := (close2TopW0Homeo.symm ⟨s, ⟨hs_ge, hs_b.2⟩⟩).1
      have hs_top : close2TopS w0' = s := congrArg Subtype.val (close2TopW0Homeo.apply_symm_apply _)
      have hw1 : close2ToStraightW x.1 2 = close2G0 w0' := by
        have h1 : close2ToStraightW x.1 2 = r * s := by rw [hs_eq, mul_div_cancel₀ _ hr_pos.ne']
        rw [h1, ← hs_top, hr_eq]; unfold close2TopS
        have hpos : 0 < Real.sqrt (w0' ^ 2 + close2G0 w0' ^ 2) :=
          lt_of_lt_of_le (by norm_num) (close2G0_rad_ge_quarter w0')
        exact mul_div_cancel₀ _ hpos.ne'
      have hw0_sq : close2ToStraightW x.1 1 ^ 2 = w0' ^ 2 := by
        have hr2 : r ^ 2 = w0' ^ 2 + close2G0 w0' ^ 2 := by
          rw [hr_eq, Real.sq_sqrt (by positivity)]
        linarith only [hr_sq, hr2, hw1]
      rw [hw1]; unfold close2G0; rw [hw0_sq]
    · have hs'_val : close2AngS v₁ s = -(v₁ / 4) := by
        have hpos : 0 < -4 * close2AngS v₁ s := by
          by_contra hle; push Not at hle
          rw [max_eq_left hle] at hv_max; linarith
        rw [max_eq_right hpos.le] at hv_max; linarith
      have hs_val : s = close2SGOfV1 v₁ := by
        have hinv := close2AngSInv_left_inv hv₁_r.2.le hs_b.1 hs_b.2
        rw [hs'_val] at hinv; rw [← hinv]
        unfold close2AngSInv
        rw [if_neg (not_le.mpr hv_pos), if_pos le_rfl]
        field_simp [(by linarith : 1 - v₁ / 4 ≠ 0)]; ring
      have hclamp : min (9 / 8) (max 0 v₁) = v₁ := by rw [max_eq_right hv_pos.le, min_eq_right hv₁_r.2.le]
      set wG := (close2LegG_homeo.symm ⟨min (9 / 8) (max 0 v₁),
        ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩).1
      have hvG : close2LegGV1 wG = v₁ := by
        have := congrArg Subtype.val (close2LegG_homeo.apply_symm_apply
          ⟨min (9 / 8) (max 0 v₁), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩)
        simpa [hclamp] using this
      have hsG : close2LegGS wG = s := hs_val.symm
      have hr_eq : r = close2LegGR wG := by
        have h1 : close2V1OfRS r s = close2V1OfRS (close2LegGR wG) s := by
          change v₁ = _; rw [← hvG]; unfold close2LegGV1; rw [hsG]
        have := congrArg (fun t => close2ROfV1S t s) h1
        rwa [close2ROfV1S_left_inv hs_b.1 hs_b.2, close2ROfV1S_left_inv hs_b.1 hs_b.2] at this
      have hw1 : close2ToStraightW x.1 2 = close2G0 wG := by
        have h1 : close2ToStraightW x.1 2 = r * s := by rw [hs_eq, mul_div_cancel₀ _ hr_pos.ne']
        rw [h1, hr_eq, ← hsG]; unfold close2LegGS
        exact mul_div_cancel₀ _ (lt_of_lt_of_le (by norm_num) (close2G0_rad_ge_quarter wG)).ne'
      have hw0_sq : close2ToStraightW x.1 1 ^ 2 = wG ^ 2 := by
        have hr2 : r ^ 2 = wG ^ 2 + close2G0 wG ^ 2 := by
          rw [hr_eq]; unfold close2LegGR; exact Real.sq_sqrt (by positivity)
        linarith only [hr_sq, hr2, hw1]
      rw [hw1]; unfold close2G0; rw [hw0_sq]

/-- Combined sheet correspondence for `close2CollarEmbed r_e` under `close2ExcisionHomeo`. -/
theorem close2ExcisionHomeo_mem_sheets_iff {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    (x : boostAnnulusOpen (1 / 8)) :
    close2CollarEmbed r_e x.1 ∈ Set.range parabSheetF ∪ Set.range parabSheetG ↔
      (close2ExcisionHomeo x).1 ∈ boostFlatObstacle 4 :=
  or_congr (close2ExcisionHomeo_mem_sheetF_iff hr hr4 x) (close2ExcisionHomeo_mem_sheetG_iff hr hr4 x)

/-- **Manifold-Level Relative Collar Excision for `close2CollarEmbed`**:
Any locally finite, pairwise disjoint, `chainControlRadius η_fill 3`-small family of open
embeddings `e_emb k : boostAnnulusOpen (1 / 8) ≃ₜ U k` matching `B k ↔ boostAnnulusBox` and
`A ∩ U k ↔ (close2CollarEmbed (r_e k))⁻¹(parabSheetF ∪ parabSheetG)` yields a complete
unconditional `P1ARelativeCollarExcision B r η_fill A`! -/
def close2_relativeCollarExcision
    {M : Type} [MetricSpace M] {κ : Type}
    {B : κ → Set M} {r : M → HalfLine} {η_fill : ControlRadius} {A : Set M}
    (U : κ → Set M) (U_open : ∀ k, IsOpen (U k))
    (U_lf : LocallyFinite U) (U_pw : Pairwise (Disjoint on U))
    (contains : ∀ k, B k ⊆ U k)
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega)) (U k))
    (r_e : κ → ℝ) (hr_pos : ∀ k, 0 < r_e k) (hr_le : ∀ k, r_e k ≤ 1 / 4)
    (e_emb : ∀ k, boostAnnulusOpen (1 / 8) ≃ₜ U k)
    (heB : ∀ k (x : U k), x.1 ∈ B k ↔ ((e_emb k).symm x).1 ∈ boostAnnulusBox)
    (heA : ∀ k (x : U k), x.1 ∈ A ↔
      close2CollarEmbed (r_e k) ((e_emb k).symm x).1 ∈ Set.range parabSheetF ∪ Set.range parabSheetG) :
    P1ARelativeCollarExcision B r η_fill A :=
  p1aRelativeCollarExcision_of_flatTransverseCharts_Boost U U_open U_lf U_pw contains small
    (fun _ => 4) (fun _ => le_rfl)
    (fun _ => 1 / 8) (fun _ => by norm_num)
    (fun k => (e_emb k).symm.trans close2ExcisionHomeo)
    (fun k x => (heB k x).trans (close2ExcisionHomeo_mem_box_iff ((e_emb k).symm x)))
    (fun k x => (heA k x).trans (close2ExcisionHomeo_mem_sheets_iff (hr_pos k) (hr_le k) ((e_emb k).symm x)))

end PolarExcision

end Poincare4DModern.Core
