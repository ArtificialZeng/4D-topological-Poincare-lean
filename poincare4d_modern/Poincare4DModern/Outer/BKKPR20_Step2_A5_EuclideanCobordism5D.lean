import Poincare4DModern.Outer.BKKPR20_Step2_A5_EuclideanSpheres4D
import Poincare4DModern.Outer.BKKPR20_Step2_CobordismSlide5D

/-!
# W2-A5 — Concrete 5D Euclidean Upper 3-Handle Cobordism (`nvUpperHalf_A5`)

Part 2 of the concrete Euclidean non-vacuity model for `Step2SingleAnnularHandleSlideUpperHalf5D_A5`:
Constructs an explicit, zero-quotient 5D upper 3-handle cobordism embedded in 7D Euclidean space
`((Euc4 × Euc 2) × ℝ)`:
- `nvM1_A5 : Type` (closed/embedded subtype of `Euc4 × Euc 2`, hence `T2Space` automatically),
  carrying an explicit 9-chart topological 4-manifold structure `ChartedSpace Euc4 nvM1_A5`
  (one exterior chart + two rational stereographic charts per handle `j : Fin 4`).
- `nvW_A5 : Type` (subtype of `(Euc4 × Euc 2) × ℝ`, hence `T2Space` automatically), realizing the
  trace of attaching four 3-handles to `Euc4` along the four parallel unknotted framed 2-spheres
  `nvAtt_A5 (j : Fin 4)` at scale `cT j = 1 / 2`.
- `nvUpperHalf_A5 : RegularUpper3Half5D nvW_A5 Euc4 nvM1_A5 (Fin 4)` with
  `nvUpperHalf_A5.hiTube = nvTube_A5`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace

section EuclideanCobordism5DA5

abbrev AmbM1_A5 := Euc4 × Euc 2
abbrev AmbW_A5 := AmbM1_A5 × ℝ

/-- Model 3-handle point in `Euc4 × Euc 2` for handle `j : Fin 4`, `(x, y) ∈ D³ × D²`. -/
def nvHandlePoint_A5 (j : Fin 4) (x : Euc 3) (y : Euc 2) : AmbM1_A5 :=
  (WithLp.toLp 2
      ![nvCenter_A5 j + (1 + (1 / 8 : ℝ) * y 0) * x 0,
        (1 + (1 / 8 : ℝ) * y 0) * x 1,
        (1 + (1 / 8 : ℝ) * y 0) * x 2,
        (1 / 8 : ℝ) * y 1],
   (1 - ‖x‖) • y)

/-- Model 3-handle embedding into `(Euc4 × Euc 2) × ℝ` for handle `j : Fin 4`, `(x, y) ∈ D³ × D²`. -/
def nvHandleEmb_A5 (j : Fin 4) (x : Euc 3) (y : Euc 2) : AmbW_A5 :=
  (nvHandlePoint_A5 j x y, ‖y‖ - 1)

lemma continuous_nvHandlePoint_A5 (j : Fin 4) :
    Continuous (fun p : Euc 3 × Euc 2 => nvHandlePoint_A5 j p.1 p.2) := by
  have hx : ∀ i : Fin 3, Continuous (fun p : Euc 3 × Euc 2 => p.1 i) := fun i =>
    (PiLp.continuous_apply 2 _ i).comp continuous_fst
  have hy : ∀ i : Fin 2, Continuous (fun p : Euc 3 × Euc 2 => p.2 i) := fun i =>
    (PiLp.continuous_apply 2 _ i).comp continuous_snd
  have hs : Continuous (fun p : Euc 3 × Euc 2 => 1 + (1 / 8 : ℝ) * p.2 0) :=
    continuous_const.add (continuous_const.mul (hy 0))
  have h1 : Continuous (fun p : Euc 3 × Euc 2 => (nvHandlePoint_A5 j p.1 p.2).1) := by
    have hpi : Continuous (fun p : Euc 3 × Euc 2 =>
        ![nvCenter_A5 j + (1 + (1 / 8 : ℝ) * p.2 0) * p.1 0,
          (1 + (1 / 8 : ℝ) * p.2 0) * p.1 1,
          (1 + (1 / 8 : ℝ) * p.2 0) * p.1 2,
          (1 / 8 : ℝ) * p.2 1]) :=
      continuous_pi fun i => by
        fin_cases i
        · exact continuous_const.add (hs.mul (hx 0))
        · exact hs.mul (hx 1)
        · exact hs.mul (hx 2)
        · exact continuous_const.mul (hy 1)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp hpi
  have h2 : Continuous (fun p : Euc 3 × Euc 2 => (nvHandlePoint_A5 j p.1 p.2).2) :=
    (continuous_const.sub continuous_fst.norm).smul continuous_snd
  exact h1.prodMk h2

lemma continuous_nvHandleEmb_A5 (j : Fin 4) :
    Continuous (fun p : Euc 3 × Euc 2 => nvHandleEmb_A5 j p.1 p.2) :=
  (continuous_nvHandlePoint_A5 j).prodMk (continuous_snd.norm.sub continuous_const)

lemma nvHandlePoint_on_sphere_A5 (j : Fin 4) (θ : unitSphere 3) (y : unitDisk 2) :
    nvHandlePoint_A5 j θ.1 y.1 =
      (nvTube_A5 j (θ, ⟨y.1, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp y.2).trans (by norm_num))⟩), 0) := by
  apply Prod.ext
  · ext i; fin_cases i
    · change nvCenter_A5 j + (1 + (1 / 8 : ℝ) * y.1 0) * θ.1 0 =
        nvCenter_A5 j + (1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * y.1 0)) * θ.1 0; ring
    · change (1 + (1 / 8 : ℝ) * y.1 0) * θ.1 1 =
        (1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * y.1 0)) * θ.1 1; ring
    · change (1 + (1 / 8 : ℝ) * y.1 0) * θ.1 2 =
        (1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * y.1 0)) * θ.1 2; ring
    · change (1 / 8 : ℝ) * y.1 1 = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * y.1 1); ring
  · change (1 - ‖θ.1‖) • y.1 = 0
    rw [mem_sphere_zero_iff_norm.mp θ.2, sub_self, zero_smul]

lemma nvHandlePoint_x0_bound_A5 (j : Fin 4) {x : Euc 3} {y : Euc 2}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |(nvHandlePoint_A5 j x y).1 0 - nvCenter_A5 j| ≤ 9 / 8 := by
  have hx0 : |x 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x (0 : Fin 3)).trans hx
  have hy0 : |y 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le y (0 : Fin 2)).trans hy
  have hs : |1 + (1 / 8 : ℝ) * y 0| ≤ 9 / 8 := by
    rw [abs_of_pos (by linarith [(abs_le.mp hy0).1])]; linarith [(abs_le.mp hy0).2]
  change |(nvCenter_A5 j + (1 + (1 / 8 : ℝ) * y 0) * x 0) - nvCenter_A5 j| ≤ 9 / 8
  rw [add_sub_cancel_left, abs_mul]
  nlinarith [abs_nonneg (x 0), abs_nonneg (1 + (1 / 8 : ℝ) * y 0)]

lemma nvHandlePoint_normCoord_le_A5 (j : Fin 4) {x : Euc 3} {u : Euc 2}
    (hx : ‖x‖ ≤ 1) (hu : ‖u‖ = 1) :
    ‖nvNormCoord_A5 j (nvHandlePoint_A5 j x u).1‖ ≤ 1 + 9 * ‖(nvHandlePoint_A5 j x u).2‖ := by
  have hu0 : |u 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (0 : Fin 2)).trans (le_of_eq hu)
  have hs_pos : 0 < 1 + (1 / 8 : ℝ) * u 0 := by linarith [(abs_le.mp hu0).1]
  have hvec : nvVec3_A5 j (nvHandlePoint_A5 j x u).1 = (1 + (1 / 8 : ℝ) * u 0) • x := by
    ext i; fin_cases i <;> simp [nvVec3_A5, nvVec3Of_A5, nvHandlePoint_A5, PiLp.smul_apply]
  have hr : ‖nvVec3_A5 j (nvHandlePoint_A5 j x u).1‖ = (1 + (1 / 8 : ℝ) * u 0) * ‖x‖ := by
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
  have h2 : ‖(nvHandlePoint_A5 j x u).2‖ = 1 - ‖x‖ := by
    change ‖(1 - ‖x‖) • u‖ = 1 - ‖x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hu, mul_one]
  have hdiff : nvNormCoord_A5 j (nvHandlePoint_A5 j x u).1 - u =
      WithLp.toLp 2 ![(8 + u 0) * (‖x‖ - 1), 0] := by
    ext i; fin_cases i
    · change 8 * (‖nvVec3_A5 j (nvHandlePoint_A5 j x u).1‖ - 1) - u 0 = (8 + u 0) * (‖x‖ - 1)
      rw [hr]; ring
    · change 8 * ((1 / 8 : ℝ) * u 1) - u 1 = 0; ring
  have hdn : ‖nvNormCoord_A5 j (nvHandlePoint_A5 j x u).1 - u‖ ≤ 9 * (1 - ‖x‖) := by
    have hsq : ‖nvNormCoord_A5 j (nvHandlePoint_A5 j x u).1 - u‖ ^ 2 = ((8 + u 0) * (‖x‖ - 1)) ^ 2 := by
      rw [hdiff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      ring
    have h8u : |8 + u 0| ≤ 9 := by rw [abs_of_pos (by linarith [(abs_le.mp hu0).1])]; linarith [(abs_le.mp hu0).2]
    have h1x : 0 ≤ 1 - ‖x‖ := by linarith
    have h8u_nn : 0 ≤ 8 + u 0 := by linarith [(abs_le.mp hu0).1]
    have h8u_le : 8 + u 0 ≤ 9 := by linarith [(abs_le.mp hu0).2]
    nlinarith [norm_nonneg (nvNormCoord_A5 j (nvHandlePoint_A5 j x u).1 - u),
      mul_le_mul_of_nonneg_right h8u_le h1x, mul_nonneg h8u_nn h1x]
  have htri : ‖nvNormCoord_A5 j (nvHandlePoint_A5 j x u).1‖ ≤
      ‖nvNormCoord_A5 j (nvHandlePoint_A5 j x u).1 - u‖ + ‖u‖ := by
    simpa [sub_add_cancel] using norm_add_le (nvNormCoord_A5 j (nvHandlePoint_A5 j x u).1 - u) u
  rw [hu] at htri
  rw [h2]
  linarith

lemma nvHandleEmb_inj_A5 (j : Fin 4) :
    Function.Injective (fun p : unitDisk 3 × unitDisk 2 => nvHandleEmb_A5 j p.1.1 p.2.1) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
  have h1 := congrArg (fun z : AmbW_A5 => z.1.1) hEq
  have h2 := congrArg (fun z : AmbW_A5 => z.1.2) hEq
  have h3 := congrArg (fun z : AmbW_A5 => z.2) hEq
  have hny : ‖y₁.1‖ = ‖y₂.1‖ := by change ‖y₁.1‖ - 1 = ‖y₂.1‖ - 1 at h3; linarith
  by_cases hy0 : ‖y₁.1‖ = 0
  · have hy10 : y₁.1 = 0 := norm_eq_zero.mp hy0
    have hy20 : y₂.1 = 0 := norm_eq_zero.mp (hny.symm.trans hy0)
    have hx : x₁.1 = x₂.1 := by
      ext i; have hi := congrArg (fun z : Euc4 => z i.castSucc) h1
      fin_cases i
      · change nvCenter_A5 j + (1 + (1 / 8 : ℝ) * y₁.1 0) * x₁.1 0 =
            nvCenter_A5 j + (1 + (1 / 8 : ℝ) * y₂.1 0) * x₂.1 0 at hi
        rw [hy10, hy20] at hi; simp at hi; exact hi
      · change (1 + (1 / 8 : ℝ) * y₁.1 0) * x₁.1 1 = (1 + (1 / 8 : ℝ) * y₂.1 0) * x₂.1 1 at hi
        rw [hy10, hy20] at hi; simp at hi; exact hi
      · change (1 + (1 / 8 : ℝ) * y₁.1 0) * x₁.1 2 = (1 + (1 / 8 : ℝ) * y₂.1 0) * x₂.1 2 at hi
        rw [hy10, hy20] at hi; simp at hi; exact hi
    exact Prod.ext (Subtype.ext hx) (Subtype.ext (hy10.trans hy20.symm))
  · have hy_pos : 0 < ‖y₁.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    have h2n := congrArg norm h2
    change ‖(1 - ‖x₁.1‖) • y₁.1‖ = ‖(1 - ‖x₂.1‖) • y₂.1‖ at h2n
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [mem_closedBall_zero_iff.mp x₁.2]),
      abs_of_nonneg (by linarith [mem_closedBall_zero_iff.mp x₂.2]), ← hny] at h2n
    have hnx : ‖x₁.1‖ = ‖x₂.1‖ := by linarith [mul_right_cancel₀ hy_pos.ne' h2n]
    by_cases hx1 : ‖x₁.1‖ < 1
    · have h1x_pos : 0 < 1 - ‖x₁.1‖ := by linarith
      have hy_eq : y₁.1 = y₂.1 := by
        change (1 - ‖x₁.1‖) • y₁.1 = (1 - ‖x₂.1‖) • y₂.1 at h2
        rw [← hnx] at h2
        exact smul_right_injective (Euc 2) h1x_pos.ne' h2
      have hs_pos : 0 < 1 + (1 / 8 : ℝ) * y₁.1 0 := by
        have := (abs_le.mp (by simpa [Real.norm_eq_abs] using
          (PiLp.norm_apply_le y₁.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp y₁.2))).1
        linarith
      have hx_eq : x₁.1 = x₂.1 := by
        ext i; have hi := congrArg (fun z : Euc4 => z i.castSucc) h1
        fin_cases i
        · change nvCenter_A5 j + (1 + (1 / 8 : ℝ) * y₁.1 0) * x₁.1 0 =
              nvCenter_A5 j + (1 + (1 / 8 : ℝ) * y₂.1 0) * x₂.1 0 at hi
          rw [hy_eq] at hi
          have hi' : (1 + (1 / 8 : ℝ) * y₂.1 0) * x₁.1 0 = (1 + (1 / 8 : ℝ) * y₂.1 0) * x₂.1 0 := by linarith
          exact mul_left_cancel₀ (by rw [← hy_eq]; exact hs_pos.ne') hi'
        · change (1 + (1 / 8 : ℝ) * y₁.1 0) * x₁.1 1 = (1 + (1 / 8 : ℝ) * y₂.1 0) * x₂.1 1 at hi
          rw [hy_eq] at hi
          exact mul_left_cancel₀ (by rw [← hy_eq]; exact hs_pos.ne') hi
        · change (1 + (1 / 8 : ℝ) * y₁.1 0) * x₁.1 2 = (1 + (1 / 8 : ℝ) * y₂.1 0) * x₂.1 2 at hi
          rw [hy_eq] at hi
          exact mul_left_cancel₀ (by rw [← hy_eq]; exact hs_pos.ne') hi
      exact Prod.ext (Subtype.ext hx_eq) (Subtype.ext hy_eq)
    · have hx1_eq : ‖x₁.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x₁.2) (le_of_not_gt hx1)
      have hx2_eq : ‖x₂.1‖ = 1 := hnx.symm.trans hx1_eq
      let θ₁ : unitSphere 3 := ⟨x₁.1, mem_sphere_zero_iff_norm.mpr hx1_eq⟩
      let θ₂ : unitSphere 3 := ⟨x₂.1, mem_sphere_zero_iff_norm.mpr hx2_eq⟩
      let w₁ : Metric.closedBall (0 : Euc 2) 2 :=
        ⟨y₁.1, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp y₁.2).trans (by norm_num))⟩
      let w₂ : Metric.closedBall (0 : Euc 2) 2 :=
        ⟨y₂.1, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp y₂.2).trans (by norm_num))⟩
      have htEq : nvTube_A5 j (θ₁, w₁) = nvTube_A5 j (θ₂, w₂) := by
        have ha := congrArg Prod.fst (nvHandlePoint_on_sphere_A5 j θ₁ y₁)
        have hb := congrArg Prod.fst (nvHandlePoint_on_sphere_A5 j θ₂ y₂)
        exact ha.symm.trans (h1.trans hb)
      have hpair := injective_nvTube_A5 j htEq
      exact Prod.ext (Subtype.ext (congrArg (fun p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => p.1.1) hpair))
        (Subtype.ext (congrArg (fun p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => p.2.1) hpair))

lemma nvHandlePoint_inj_A5 (j : Fin 4) :
    Function.Injective (fun p : unitDisk 3 × unitSphere 2 => nvHandlePoint_A5 j p.1.1 p.2.1) := by
  rintro ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ hEq
  have hu1 : u₁.1 ∈ unitDisk 2 := mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp u₁.2))
  have hu2 : u₂.1 ∈ unitDisk 2 := mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp u₂.2))
  let p₁ : unitDisk 3 × unitDisk 2 := (x₁, ⟨u₁.1, hu1⟩)
  let p₂ : unitDisk 3 × unitDisk 2 := (x₂, ⟨u₂.1, hu2⟩)
  have hEmb : nvHandleEmb_A5 j p₁.1.1 p₁.2.1 = nvHandleEmb_A5 j p₂.1.1 p₂.2.1 :=
    Prod.ext hEq (by
      change ‖u₁.1‖ - 1 = ‖u₂.1‖ - 1
      rw [mem_sphere_zero_iff_norm.mp u₁.2, mem_sphere_zero_iff_norm.mp u₂.2])
  have h : p₁ = p₂ := nvHandleEmb_inj_A5 j hEmb
  exact Prod.ext (congrArg (fun p : unitDisk 3 × unitDisk 2 => p.1) h)
    (Subtype.ext (congrArg (fun p : unitDisk 3 × unitDisk 2 => p.2.1) h))

/-- Top 4-manifold subset `nvM1Set_A5 ⊆ Euc4 × Euc 2` obtained by surgery along all four handles. -/
def nvM1Set_A5 : Set AmbM1_A5 :=
  {q | (q.2 = 0 ∧ ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j q.1‖) ∨
       ∃ (j : Fin 4) (x : unitDisk 3) (u : unitSphere 2), q = nvHandlePoint_A5 j x.1 u.1}

/-- Concrete top 4-manifold `nvM1_A5` (automatically `T2Space` and `MetricSpace`). -/
abbrev nvM1_A5 : Type := nvM1Set_A5

/-- 5D upper cobordism subset `nvWSet_A5 ⊆ (Euc4 × Euc 2) × ℝ`. -/
def nvWSet_A5 : Set AmbW_A5 :=
  {z | (z.1 ∈ nvM1Set_A5 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1) ∨
       ∃ (j : Fin 4) (x : unitDisk 3) (y : unitDisk 2), z = nvHandleEmb_A5 j x.1 y.1}

/-- Concrete 5D upper half-cobordism `nvW_A5` (automatically `T2Space` and `MetricSpace`). -/
abbrev nvW_A5 : Type := nvWSet_A5

/-! ## Section 2: Explicit 9-Chart `ChartedSpace Euc4 nvM1_A5` -/

/-- Exterior open set of `nvM1_A5` (`M_mid \ ⋃ j, C j` embedded at `w = 0`). -/
def nvM1Out_A5 : Set nvM1_A5 :=
  {q : nvM1_A5 | q.1.2 = 0 ∧ ∀ j : Fin 4, 1 < ‖nvNormCoord_A5 j q.1.1‖}

lemma nvM1Out_eq_open_A5 :
    nvM1Out_A5 = {q : nvM1_A5 | ∀ j : Fin 4, 1 + 9 * ‖q.1.2‖ < ‖nvNormCoord_A5 j q.1.1‖} := by
  ext q; constructor
  · rintro ⟨h2, h1⟩ j
    rw [h2, norm_zero, mul_zero, add_zero]; exact h1 j
  · intro h
    rcases q.2 with ⟨h2, _⟩ | ⟨j, x, u, hEq⟩
    · refine ⟨h2, fun j => ?_⟩
      have hj := h j; rw [h2, norm_zero, mul_zero, add_zero] at hj; exact hj
    · exfalso
      have hj := h j
      have hle := nvHandlePoint_normCoord_le_A5 j (mem_closedBall_zero_iff.mp x.2) (mem_sphere_zero_iff_norm.mp u.2)
      rw [← hEq] at hle
      linarith

lemma isOpen_nvM1Out_A5 : IsOpen nvM1Out_A5 := by
  rw [nvM1Out_eq_open_A5]
  have heq : {q : nvM1_A5 | ∀ j : Fin 4, 1 + 9 * ‖q.1.2‖ < ‖nvNormCoord_A5 j q.1.1‖} =
      ⋂ j : Fin 4, {q : nvM1_A5 | 1 + 9 * ‖q.1.2‖ < ‖nvNormCoord_A5 j q.1.1‖} := by
    ext q; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (continuous_const.add (continuous_const.mul (continuous_snd.comp continuous_subtype_val).norm))
      ((continuous_nvNormCoord_A5 j).comp (continuous_fst.comp continuous_subtype_val)).norm

/-- Exterior chart `nvChartOut_A5 : OpenPartialHomeomorph nvM1_A5 Euc4`. -/
def nvChartOut_A5 : OpenPartialHomeomorph nvM1_A5 Euc4 := by
  classical
  let u0 : unitSphere 2 := ⟨WithLp.toLp 2 ![1, 0], by
    change _ ∈ Metric.sphere (0 : Euc 2) 1
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
  let invF : Euc4 → nvM1_A5 := fun m =>
    if hm : ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j m‖ then ⟨(m, 0), Or.inl ⟨rfl, hm⟩⟩
    else ⟨nvHandlePoint_A5 0 0 u0.1,
      Or.inr ⟨0, ⟨0, mem_closedBall_self zero_le_one⟩, u0, rfl⟩⟩
  exact
    { toFun := fun q => q.1.1
      invFun := invF
      source := nvM1Out_A5
      target := {m : Euc4 | ∀ j : Fin 4, 1 < ‖nvNormCoord_A5 j m‖}
      map_source' := fun _ hq => hq.2
      map_target' := fun m hm => by
        have hge : ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j m‖ := fun j => (hm j).le
        dsimp only [invF]; rw [dite_eq_left hge]
        exact ⟨rfl, hm⟩
      left_inv' := fun q hq => by
        have hge : ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j q.1.1‖ := fun j => (hq.2 j).le
        dsimp only [invF]; rw [dite_eq_left hge]
        exact Subtype.ext (Prod.ext rfl hq.1.symm)
      right_inv' := fun m hm => by
        have hge : ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j m‖ := fun j => (hm j).le
        dsimp only [invF]; rw [dite_eq_left hge]
      open_source := isOpen_nvM1Out_A5
      open_target := by
        have heq : {m : Euc4 | ∀ j : Fin 4, 1 < ‖nvNormCoord_A5 j m‖} =
            ⋂ j : Fin 4, {m : Euc4 | 1 < ‖nvNormCoord_A5 j m‖} := by ext m; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_nvNormCoord_A5 j).norm
      continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        have hcont : Continuous (fun m : Euc4 => ((m, (0 : Euc 2)) : AmbM1_A5)) :=
          continuous_id.prodMk continuous_const
        rw [continuousOn_iff_continuous_domRestrict]
        apply Continuous.subtype_mk
        exact (hcont.comp continuous_subtype_val).congr fun m => by
          have hge : ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j m.1‖ := fun j => (m.2 j).le
          change (m.1, (0 : Euc 2)) = (invF m.1).1
          dsimp only [invF]; rw [dite_eq_left hge] }

/-- Unified continuous collar-handle neighborhood map `closedBall 0 (7/4) × S¹ → AmbM1_A5` for handle `j`. -/
def nvNbdMapRaw_A5 (j : Fin 4) (x : Euc 3) (u : unitSphere 2) : AmbM1_A5 :=
  let t : ℝ := max 1 ‖x‖
  (WithLp.toLp 2
      ![nvCenter_A5 j + (1 + (1 / 8 : ℝ) * (t * u.1 0)) * (t⁻¹ * x 0),
        (1 + (1 / 8 : ℝ) * (t * u.1 0)) * (t⁻¹ * x 1),
        (1 + (1 / 8 : ℝ) * (t * u.1 0)) * (t⁻¹ * x 2),
        (1 / 8 : ℝ) * (t * u.1 1)],
   max 0 (1 - ‖x‖) • u.1)

lemma continuous_nvNbdMapRaw_A5 (j : Fin 4) :
    Continuous (fun p : Euc 3 × unitSphere 2 => nvNbdMapRaw_A5 j p.1 p.2) := by
  have ht : Continuous (fun p : Euc 3 × unitSphere 2 => max (1 : ℝ) ‖p.1‖) :=
    continuous_const.max continuous_fst.norm
  have ht_ne : ∀ p : Euc 3 × unitSphere 2, max (1 : ℝ) ‖p.1‖ ≠ 0 := fun p =>
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖p.1‖)).ne'
  have hx : ∀ i : Fin 3, Continuous (fun p : Euc 3 × unitSphere 2 => p.1 i) := fun i =>
    (PiLp.continuous_apply 2 _ i).comp continuous_fst
  have hu : ∀ i : Fin 2, Continuous (fun p : Euc 3 × unitSphere 2 => p.2.1 i) := fun i =>
    (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_snd)
  have hs : Continuous (fun p : Euc 3 × unitSphere 2 => 1 + (1 / 8 : ℝ) * (max 1 ‖p.1‖ * p.2.1 0)) :=
    continuous_const.add (continuous_const.mul (ht.mul (hu 0)))
  have h1 : Continuous (fun p : Euc 3 × unitSphere 2 => (nvNbdMapRaw_A5 j p.1 p.2).1) := by
    have hpi : Continuous (fun p : Euc 3 × unitSphere 2 =>
        ![nvCenter_A5 j + (1 + (1 / 8 : ℝ) * (max 1 ‖p.1‖ * p.2.1 0)) * ((max 1 ‖p.1‖)⁻¹ * p.1 0),
          (1 + (1 / 8 : ℝ) * (max 1 ‖p.1‖ * p.2.1 0)) * ((max 1 ‖p.1‖)⁻¹ * p.1 1),
          (1 + (1 / 8 : ℝ) * (max 1 ‖p.1‖ * p.2.1 0)) * ((max 1 ‖p.1‖)⁻¹ * p.1 2),
          (1 / 8 : ℝ) * (max 1 ‖p.1‖ * p.2.1 1)]) :=
      continuous_pi fun i => by
        fin_cases i
        · exact continuous_const.add (hs.mul ((ht.inv₀ ht_ne).mul (hx 0)))
        · exact hs.mul ((ht.inv₀ ht_ne).mul (hx 1))
        · exact hs.mul ((ht.inv₀ ht_ne).mul (hx 2))
        · exact continuous_const.mul (ht.mul (hu 1))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp hpi
  have h2 : Continuous (fun p : Euc 3 × unitSphere 2 => (nvNbdMapRaw_A5 j p.1 p.2).2) :=
    (continuous_const.max (continuous_const.sub continuous_fst.norm)).smul
      (continuous_subtype_val.comp continuous_snd)
  exact h1.prodMk h2

lemma nvNbdMapRaw_le_one_A5 (j : Fin 4) {x : Euc 3} (hx : ‖x‖ ≤ 1) (u : unitSphere 2) :
    nvNbdMapRaw_A5 j x u = nvHandlePoint_A5 j x u.1 := by
  have ht : max (1 : ℝ) ‖x‖ = 1 := max_eq_left hx
  have hm : max (0 : ℝ) (1 - ‖x‖) = 1 - ‖x‖ := max_eq_right (by linarith)
  apply Prod.ext
  · ext i; fin_cases i <;> simp [nvNbdMapRaw_A5, nvHandlePoint_A5, ht]
  · change max (0 : ℝ) (1 - ‖x‖) • u.1 = (1 - ‖x‖) • u.1; rw [hm]

lemma nvNbdMapRaw_ge_one_A5 (j : Fin 4) {x : Euc 3} (hx1 : 1 ≤ ‖x‖) (hx2 : ‖x‖ ≤ 2) (u : unitSphere 2) :
    nvNbdMapRaw_A5 j x u =
      (nvTube_A5 j (⟨‖x‖⁻¹ • x, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]⟩,
        ⟨‖x‖ • u.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp u.2, mul_one]; exact hx2)⟩),
       0) := by
  have ht : max (1 : ℝ) ‖x‖ = ‖x‖ := max_eq_right hx1
  have hm : max (0 : ℝ) (1 - ‖x‖) = 0 := max_eq_left (by linarith)
  apply Prod.ext
  · ext i; fin_cases i
    · change nvCenter_A5 j + (1 + (1 / 8 : ℝ) * (max 1 ‖x‖ * u.1 0)) * ((max 1 ‖x‖)⁻¹ * x 0) =
        nvCenter_A5 j + (1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (‖x‖ * u.1 0))) * (‖x‖⁻¹ * x 0)
      rw [ht]; ring
    · change (1 + (1 / 8 : ℝ) * (max 1 ‖x‖ * u.1 0)) * ((max 1 ‖x‖)⁻¹ * x 1) =
        (1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (‖x‖ * u.1 0))) * (‖x‖⁻¹ * x 1)
      rw [ht]; ring
    · change (1 + (1 / 8 : ℝ) * (max 1 ‖x‖ * u.1 0)) * ((max 1 ‖x‖)⁻¹ * x 2) =
        (1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (‖x‖ * u.1 0))) * (‖x‖⁻¹ * x 2)
      rw [ht]; ring
    · change (1 / 8 : ℝ) * (max 1 ‖x‖ * u.1 1) = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (‖x‖ * u.1 1))
      rw [ht]; ring
  · change max (0 : ℝ) (1 - ‖x‖) • u.1 = 0; rw [hm, zero_smul]

lemma nvNbdMapRaw_mem_M1_A5 (j : Fin 4) {x : Euc 3} (hx2 : ‖x‖ ≤ 2) (u : unitSphere 2) :
    nvNbdMapRaw_A5 j x u ∈ nvM1Set_A5 := by
  by_cases hx1 : ‖x‖ ≤ 1
  · rw [nvNbdMapRaw_le_one_A5 j hx1 u]
    exact Or.inr ⟨j, ⟨x, mem_closedBall_zero_iff.mpr hx1⟩, u, rfl⟩
  · push Not at hx1
    rw [nvNbdMapRaw_ge_one_A5 j hx1.le hx2 u]
    refine Or.inl ⟨rfl, fun k => ?_⟩
    by_cases hkj : k = j
    · subst hkj
      rw [nvNormCoord_nvTube_A5]
      change 1 ≤ ‖‖x‖ • u.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp u.2, mul_one]
      exact hx1.le
    · let q0 : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 :=
        (⟨‖x‖⁻¹ • x, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]⟩,
         ⟨‖x‖ • u.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp u.2, mul_one]; exact hx2)⟩)
      have hb := nvTube_x0_bound_A5 j q0
      have hgt := nvNormCoord_large_of_ne_A5 (Ne.symm hkj) (by linarith)
      linarith

lemma nvNbdMapRaw_inj_A5 (j : Fin 4) :
    Function.Injective (fun p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 => nvNbdMapRaw_A5 j p.1.1 p.2) := by
  rintro ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ hEq
  dsimp only at hEq
  have hx1_2 : ‖x₁.1‖ ≤ 2 := mem_closedBall_zero_iff.mp x₁.2
  have hx2_2 : ‖x₂.1‖ ≤ 2 := mem_closedBall_zero_iff.mp x₂.2
  have h2 : (nvNbdMapRaw_A5 j x₁.1 u₁).2 = (nvNbdMapRaw_A5 j x₂.1 u₂).2 := congrArg Prod.snd hEq
  by_cases hlt1 : ‖x₁.1‖ < 1
  · have h2_ne : (nvNbdMapRaw_A5 j x₁.1 u₁).2 ≠ 0 := by
      rw [nvNbdMapRaw_le_one_A5 j hlt1.le u₁]
      change (1 - ‖x₁.1‖) • u₁.1 ≠ 0
      intro h0
      have hn := congrArg norm h0
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp u₁.2, mul_one, norm_zero] at hn
      linarith
    have hlt2 : ‖x₂.1‖ < 1 := by
      by_contra hge; push Not at hge
      rw [nvNbdMapRaw_ge_one_A5 j hge hx2_2 u₂] at h2
      exact h2_ne h2
    rw [nvNbdMapRaw_le_one_A5 j hlt1.le u₁, nvNbdMapRaw_le_one_A5 j hlt2.le u₂] at hEq
    let a₁ : unitDisk 3 × unitSphere 2 := (⟨x₁.1, mem_closedBall_zero_iff.mpr hlt1.le⟩, u₁)
    let a₂ : unitDisk 3 × unitSphere 2 := (⟨x₂.1, mem_closedBall_zero_iff.mpr hlt2.le⟩, u₂)
    have h : a₁ = a₂ := nvHandlePoint_inj_A5 j hEq
    exact Prod.ext (Subtype.ext (congrArg (fun p : unitDisk 3 × unitSphere 2 => p.1.1) h))
      (congrArg (fun p : unitDisk 3 × unitSphere 2 => p.2) h)
  · push Not at hlt1
    have h2_0 : (nvNbdMapRaw_A5 j x₁.1 u₁).2 = 0 := by
      rw [nvNbdMapRaw_ge_one_A5 j hlt1 hx1_2 u₁]
    have hge2 : 1 ≤ ‖x₂.1‖ := by
      by_contra hlt2; push Not at hlt2
      rw [nvNbdMapRaw_le_one_A5 j hlt2.le u₂] at h2
      have hn : ‖(0 : Euc 2)‖ = ‖(1 - ‖x₂.1‖) • u₂.1‖ := congrArg norm (h2_0.symm.trans h2)
      rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp u₂.2, mul_one] at hn
      linarith
    rw [nvNbdMapRaw_ge_one_A5 j hlt1 hx1_2 u₁, nvNbdMapRaw_ge_one_A5 j hge2 hx2_2 u₂] at hEq
    have hpair := injective_nvTube_A5 j (congrArg Prod.fst hEq)
    have hθ := congrArg (fun p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => p.1.1) hpair
    have hw := congrArg (fun p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => p.2.1) hpair
    change ‖x₁.1‖⁻¹ • x₁.1 = ‖x₂.1‖⁻¹ • x₂.1 at hθ
    change ‖x₁.1‖ • u₁.1 = ‖x₂.1‖ • u₂.1 at hw
    have hnx : ‖x₁.1‖ = ‖x₂.1‖ := by
      have hn := congrArg norm hw
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith), abs_of_pos (by linarith),
        mem_sphere_zero_iff_norm.mp u₁.2, mem_sphere_zero_iff_norm.mp u₂.2, mul_one, mul_one] at hn
      exact hn
    rw [← hnx] at hθ hw
    have hu : u₁ = u₂ := Subtype.ext (smul_right_injective (Euc 2) (by linarith) hw)
    have hx : x₁ = x₂ := Subtype.ext (smul_right_injective (Euc 3) (inv_ne_zero (by linarith)) hθ)
    exact Prod.ext hx hu

/-- Handle neighborhood map into `nvM1_A5` on the compact domain `closedBall 0 (7/4) × S¹`. -/
def nvNbdMapClosed_A5 (j : Fin 4) (p : Metric.closedBall (0 : Euc 3) (7 / 4) × unitSphere 2) : nvM1_A5 :=
  ⟨nvNbdMapRaw_A5 j p.1.1 p.2, nvNbdMapRaw_mem_M1_A5 j ((mem_closedBall_zero_iff.mp p.1.2).trans (by norm_num)) p.2⟩

/-- Homeomorphism from compact `closedBall 0 (7/4) × S¹` onto its closed image in `nvM1_A5`. -/
def nvNbdHomeoClosed_A5 (j : Fin 4) :
    (Metric.closedBall (0 : Euc 3) (7 / 4) × unitSphere 2) ≃ₜ Set.range (nvNbdMapClosed_A5 j) := by
  haveI : CompactSpace (Metric.closedBall (0 : Euc 3) (7 / 4)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) (7 / 4))
  haveI : CompactSpace (unitSphere 2) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let f : Metric.closedBall (0 : Euc 3) (7 / 4) × unitSphere 2 → Set.range (nvNbdMapClosed_A5 j) :=
    fun p => ⟨nvNbdMapClosed_A5 j p, ⟨p, rfl⟩⟩
  have hcont : Continuous f :=
    Continuous.subtype_mk
      (Continuous.subtype_mk
        ((continuous_nvNbdMapRaw_A5 j).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) _) _
  have hinj : Function.Injective f := fun p₁ p₂ hEq => by
    have hraw : nvNbdMapRaw_A5 j p₁.1.1 p₁.2 = nvNbdMapRaw_A5 j p₂.1.1 p₂.2 :=
      congrArg (fun z : Set.range (nvNbdMapClosed_A5 j) => z.1.1) hEq
    let a₁ : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
      (⟨p₁.1.1, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp p₁.1.2).trans (by norm_num))⟩, p₁.2)
    let a₂ : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
      (⟨p₂.1.1, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp p₂.1.2).trans (by norm_num))⟩, p₂.2)
    have h : a₁ = a₂ := nvNbdMapRaw_inj_A5 j hraw
    exact Prod.ext (Subtype.ext (congrArg (fun q : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 => q.1.1) h))
      (congrArg (fun q : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 => q.2) h)
  have hsurj : Function.Surjective f := by
    rintro ⟨y, p, rfl⟩; exact ⟨p, rfl⟩
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)

/-- Open handle neighborhood `nvM1Nbd32_A5 j ⊆ nvM1_A5` corresponding to `ball 0 (3/2) × S¹`. -/
def nvM1Nbd32_A5 (j : Fin 4) : Set nvM1_A5 :=
  {q : nvM1_A5 | |q.1.1 0 - nvCenter_A5 j| < 3 ∧ (q.1.2 ≠ 0 ∨ ‖nvNormCoord_A5 j q.1.1‖ < 3 / 2)}

lemma isOpen_nvM1Nbd32_A5 (j : Fin 4) : IsOpen (nvM1Nbd32_A5 j) := by
  have h1 : IsOpen {q : nvM1_A5 | |q.1.1 0 - nvCenter_A5 j| < 3} :=
    isOpen_lt (((PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp continuous_subtype_val)).sub continuous_const).abs
      continuous_const
  have h2 : IsOpen {q : nvM1_A5 | q.1.2 ≠ 0} :=
    isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
  have h3 : IsOpen {q : nvM1_A5 | ‖nvNormCoord_A5 j q.1.1‖ < 3 / 2} :=
    isOpen_lt ((continuous_nvNormCoord_A5 j).comp (continuous_fst.comp continuous_subtype_val)).norm continuous_const
  exact h1.inter (h2.union h3)

lemma nvM1Nbd32_eq_image_A5 (j : Fin 4) :
    nvM1Nbd32_A5 j = nvNbdMapClosed_A5 j '' {p | ‖p.1.1‖ < 3 / 2} := by
  ext q; constructor
  · rintro ⟨hx0, hne_or_lt⟩
    rcases q.2 with ⟨h2, hge⟩ | ⟨k, x, u, hEq⟩
    · have hlt : ‖nvNormCoord_A5 j q.1.1‖ < 3 / 2 := hne_or_lt.resolve_left (not_not.mpr h2)
      have hj_ge : 1 ≤ ‖nvNormCoord_A5 j q.1.1‖ := hge j
      obtain ⟨θ, w, hw_le, htube⟩ := (mem_nvTube_iff_normCoord_le_A5 j (by norm_num) (by norm_num) q.1.1).mpr hlt.le
      have hw_eq : w.1 = nvNormCoord_A5 j q.1.1 := by rw [← htube, nvNormCoord_nvTube_A5]
      have hnw_ge : 1 ≤ ‖w.1‖ := by rw [hw_eq]; exact hj_ge
      have hnw_lt : ‖w.1‖ < 3 / 2 := by rw [hw_eq]; exact hlt
      let x : Metric.closedBall (0 : Euc 3) (7 / 4) := ⟨‖w.1‖ • θ.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp θ.2, mul_one]; linarith)⟩
      let u : unitSphere 2 := ⟨‖w.1‖⁻¹ • w.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]⟩
      have hnx : ‖x.1‖ = ‖w.1‖ := by
        change ‖‖w.1‖ • θ.1‖ = ‖w.1‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp θ.2, mul_one]
      refine ⟨(x, u), by change ‖x.1‖ < 3 / 2; rw [hnx]; exact hnw_lt, Subtype.ext ?_⟩
      change nvNbdMapRaw_A5 j x.1 u = q.1
      rw [nvNbdMapRaw_ge_one_A5 j (by rw [hnx]; exact hnw_ge) (by rw [hnx]; linarith) u]
      apply Prod.ext
      · rw [← htube]
        apply congrArg (nvTube_A5 j)
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change ‖x.1‖⁻¹ • (‖w.1‖ • θ.1) = θ.1
          rw [hnx, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
        · change ‖x.1‖ • (‖w.1‖⁻¹ • w.1) = w.1
          rw [hnx, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
      · exact h2.symm
    · have hkj : k = j := by
        by_contra hne
        have hk := nvHandlePoint_x0_bound_A5 k (mem_closedBall_zero_iff.mp x.2)
          (le_of_eq (mem_sphere_zero_iff_norm.mp u.2))
        rw [← hEq] at hk
        have hsep := nvCenter_sep_A5 hne
        have htri : |nvCenter_A5 k - nvCenter_A5 j| ≤ |q.1.1 0 - nvCenter_A5 k| + |q.1.1 0 - nvCenter_A5 j| := by
          have : nvCenter_A5 k - nvCenter_A5 j = (q.1.1 0 - nvCenter_A5 j) - (q.1.1 0 - nvCenter_A5 k) := by ring
          rw [this]; linarith [abs_sub (q.1.1 0 - nvCenter_A5 j) (q.1.1 0 - nvCenter_A5 k)]
        linarith
      subst hkj
      let x' : Metric.closedBall (0 : Euc 3) (7 / 4) :=
        ⟨x.1, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp x.2).trans (by norm_num))⟩
      refine ⟨(x', u), by change ‖x.1‖ < 3 / 2; linarith [mem_closedBall_zero_iff.mp x.2], Subtype.ext ?_⟩
      change nvNbdMapRaw_A5 k x.1 u = q.1
      rw [nvNbdMapRaw_le_one_A5 k (mem_closedBall_zero_iff.mp x.2) u, ← hEq]
  · rintro ⟨⟨x, u⟩, hx_lt, rfl⟩
    change ‖x.1‖ < 3 / 2 at hx_lt
    by_cases hx1 : ‖x.1‖ < 1
    · have hraw := nvNbdMapRaw_le_one_A5 j hx1.le u
      refine ⟨?_, Or.inl ?_⟩
      · change |(nvNbdMapRaw_A5 j x.1 u).1 0 - nvCenter_A5 j| < 3
        rw [hraw]
        linarith [nvHandlePoint_x0_bound_A5 j hx1.le (le_of_eq (mem_sphere_zero_iff_norm.mp u.2))]
      · change (nvNbdMapRaw_A5 j x.1 u).2 ≠ 0
        rw [hraw]
        change (1 - ‖x.1‖) • u.1 ≠ 0
        intro h0
        have hn := congrArg norm h0
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp u.2, mul_one, norm_zero] at hn
        linarith
    · push Not at hx1
      have hraw := nvNbdMapRaw_ge_one_A5 j hx1 (by linarith) u
      refine ⟨?_, Or.inr ?_⟩
      · change |(nvNbdMapRaw_A5 j x.1 u).1 0 - nvCenter_A5 j| < 3
        rw [hraw]
        let q0 : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 :=
          (⟨‖x.1‖⁻¹ • x.1, by
            rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]⟩,
           ⟨‖x.1‖ • u.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp u.2, mul_one]; linarith)⟩)
        linarith [nvTube_x0_bound_A5 j q0]
      · change ‖nvNormCoord_A5 j (nvNbdMapRaw_A5 j x.1 u).1‖ < 3 / 2
        rw [hraw, nvNormCoord_nvTube_A5]
        change ‖‖x.1‖ • u.1‖ < 3 / 2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp u.2, mul_one]
        exact hx_lt

lemma nvM1Nbd32_subset_range_A5 (j : Fin 4) :
    nvM1Nbd32_A5 j ⊆ Set.range (nvNbdMapClosed_A5 j) := by
  rw [nvM1Nbd32_eq_image_A5 j]; exact Set.image_subset_range _ _

/-- Rational stereographic projection on `S¹ \ {(-1, 0)} ≃ₜ ℝ`. -/
def nvS1StereoPos_A5 : {u : unitSphere 2 // u.1 0 ≠ -1} ≃ₜ ℝ where
  toFun := fun u => u.1.1 1 / (1 + u.1.1 0)
  invFun := fun t =>
    ⟨⟨WithLp.toLp 2 ![(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)], by
      have hd : 0 < 1 + t ^ 2 := by positivity
      rw [unitSphere, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hsq : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
        field_simp [hd.ne']; ring
      rw [hsq, Real.sqrt_one]⟩,
     by
      have hd : 0 < 1 + t ^ 2 := by positivity
      change (1 - t ^ 2) / (1 + t ^ 2) ≠ -1
      intro hEq
      have h := (div_eq_iff hd.ne').mp hEq
      nlinarith⟩
  left_inv := fun u => by
    have hsq : u.1.1 0 ^ 2 + u.1.1 1 ^ 2 = 1 := by
      have h := congrArg (fun r : ℝ => r ^ 2) (mem_sphere_zero_iff_norm.mp u.1.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h
    have hne : 1 + u.1.1 0 ≠ 0 := fun h => u.2 (by linarith)
    set t : ℝ := u.1.1 1 / (1 + u.1.1 0)
    have h1t : 1 + t ^ 2 = 2 / (1 + u.1.1 0) := by
      dsimp only [t]; field_simp [hne]; nlinarith
    apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i
    · change (1 - t ^ 2) / (1 + t ^ 2) = u.1.1 0
      rw [h1t]; dsimp only [t]; field_simp [hne]; nlinarith
    · change (2 * t) / (1 + t ^ 2) = u.1.1 1
      rw [h1t]; dsimp only [t]; field_simp [hne]
  right_inv := fun t => by
    have hd : 0 < 1 + t ^ 2 := by positivity
    change (2 * t / (1 + t ^ 2)) / (1 + (1 - t ^ 2) / (1 + t ^ 2)) = t
    field_simp [hd.ne']; ring
  continuous_toFun := by
    have h0 : Continuous (fun u : {u : unitSphere 2 // u.1 0 ≠ -1} => 1 + u.1.1 0) :=
      continuous_const.add ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_subtype_val))
    have h1 : Continuous (fun u : {u : unitSphere 2 // u.1 0 ≠ -1} => u.1.1 1) :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact h1.div h0 fun u => fun h => u.2 (by linarith)
  continuous_invFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    have hd : Continuous (fun t : ℝ => 1 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
    have hne : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
    have hpi : Continuous (fun t : ℝ => ![(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)]) :=
      continuous_pi fun i => by
        fin_cases i
        · exact (continuous_const.sub (continuous_id.pow 2)).div hd hne
        · exact (continuous_const.mul continuous_id).div hd hne
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp hpi

/-- Rational stereographic projection on `S¹ \ {(1, 0)} ≃ₜ ℝ` (antipode of `nvS1StereoPos_A5`). -/
def nvS1StereoNeg_A5 : {u : unitSphere 2 // u.1 0 ≠ 1} ≃ₜ ℝ :=
  ({ toFun := fun u => ⟨⟨-u.1.1, by
         change -u.1.1 ∈ Metric.sphere (0 : Euc 2) 1
         rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp u.1.2⟩,
       fun h => u.2 (by change -(u.1.1 0) = -1 at h; linarith)⟩
     invFun := fun u => ⟨⟨-u.1.1, by
         change -u.1.1 ∈ Metric.sphere (0 : Euc 2) 1
         rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp u.1.2⟩,
       fun h => u.2 (by change -(u.1.1 0) = 1 at h; linarith)⟩
     left_inv := fun u => Subtype.ext (Subtype.ext (neg_neg u.1.1))
     right_inv := fun u => Subtype.ext (Subtype.ext (neg_neg u.1.1))
     continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
       (continuous_subtype_val.comp continuous_subtype_val).neg
       (fun u => by
         change -u.1.1 ∈ Metric.sphere (0 : Euc 2) 1
         rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp u.1.2)) _
     continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
       (continuous_subtype_val.comp continuous_subtype_val).neg
       (fun u => by
         change -u.1.1 ∈ Metric.sphere (0 : Euc 2) 1
         rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp u.1.2)) _ } :
    {u : unitSphere 2 // u.1 0 ≠ 1} ≃ₜ {u : unitSphere 2 // u.1 0 ≠ -1}).trans nvS1StereoPos_A5

/-- Open cylinder `{z : Euc4 | z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 < (3/2)^2}` as `ChartedSpace` target. -/
def nvCylTarget_A5 : Set Euc4 :=
  {z : Euc4 | z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 < (3 / 2 : ℝ) ^ 2}

lemma isOpen_nvCylTarget_A5 : IsOpen nvCylTarget_A5 :=
  isOpen_lt ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
    ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const

private def nvStereoSgn_A5 (neg : Bool) : ℝ := if neg then 1 else -1

private def nvStereoTo_A5 (neg : Bool) (u : unitSphere 2) : ℝ :=
  open Classical in
  if neg then
    if hu : u.1 0 ≠ 1 then nvS1StereoNeg_A5 ⟨u, hu⟩ else 0
  else
    if hu : u.1 0 ≠ -1 then nvS1StereoPos_A5 ⟨u, hu⟩ else 0

private def nvStereoInv_A5 (neg : Bool) (t : ℝ) : unitSphere 2 :=
  if neg then (nvS1StereoNeg_A5.symm t).1 else (nvS1StereoPos_A5.symm t).1

private lemma nvStereoInv_ne_A5 (neg : Bool) (t : ℝ) :
    (nvStereoInv_A5 neg t).1 0 ≠ nvStereoSgn_A5 neg := by
  cases neg
  · exact (nvS1StereoPos_A5.symm t).2
  · exact (nvS1StereoNeg_A5.symm t).2

private lemma nvStereo_left_A5 (neg : Bool) (u : unitSphere 2) (hu : u.1 0 ≠ nvStereoSgn_A5 neg) :
    nvStereoInv_A5 neg (nvStereoTo_A5 neg u) = u := by
  cases neg
  · change (nvS1StereoPos_A5.symm (if h : u.1 0 ≠ -1 then nvS1StereoPos_A5 ⟨u, h⟩ else 0)).1 = u
    have hu' : u.1 0 ≠ -1 := hu
    rw [dite_eq_left hu']
    exact congrArg (fun x : {v : unitSphere 2 // v.1 0 ≠ -1} => x.1) (nvS1StereoPos_A5.symm_apply_apply ⟨u, hu'⟩)
  · change (nvS1StereoNeg_A5.symm (if h : u.1 0 ≠ 1 then nvS1StereoNeg_A5 ⟨u, h⟩ else 0)).1 = u
    have hu' : u.1 0 ≠ 1 := hu
    rw [dite_eq_left hu']
    exact congrArg (fun x : {v : unitSphere 2 // v.1 0 ≠ 1} => x.1) (nvS1StereoNeg_A5.symm_apply_apply ⟨u, hu'⟩)

private lemma nvStereo_right_A5 (neg : Bool) (t : ℝ) :
    nvStereoTo_A5 neg (nvStereoInv_A5 neg t) = t := by
  cases neg
  · change (if h : (nvS1StereoPos_A5.symm t).1.1 0 ≠ -1 then
      nvS1StereoPos_A5 ⟨(nvS1StereoPos_A5.symm t).1, h⟩ else 0) = t
    rw [dite_eq_left (nvS1StereoPos_A5.symm t).2]
    exact nvS1StereoPos_A5.apply_symm_apply t
  · change (if h : (nvS1StereoNeg_A5.symm t).1.1 0 ≠ 1 then
      nvS1StereoNeg_A5 ⟨(nvS1StereoNeg_A5.symm t).1, h⟩ else 0) = t
    rw [dite_eq_left (nvS1StereoNeg_A5.symm t).2]
    exact nvS1StereoNeg_A5.apply_symm_apply t

private lemma continuous_nvStereoInv_A5 (neg : Bool) : Continuous (nvStereoInv_A5 neg) := by
  cases neg
  · exact continuous_subtype_val.comp nvS1StereoPos_A5.symm.continuous
  · exact continuous_subtype_val.comp nvS1StereoNeg_A5.symm.continuous

private def nvChartHandleSrc_A5 (j : Fin 4) (neg : Bool) : Set nvM1_A5 :=
  {q : nvM1_A5 | ∃ h : q ∈ nvM1Nbd32_A5 j,
    ((nvNbdHomeoClosed_A5 j).symm ⟨q, nvM1Nbd32_subset_range_A5 j h⟩).2.1 0 ≠ nvStereoSgn_A5 neg}

private lemma isOpen_nvChartHandleSrc_A5 (j : Fin 4) (neg : Bool) :
    IsOpen (nvChartHandleSrc_A5 j neg) := by
  classical
  let eCl := nvNbdHomeoClosed_A5 j
  let gFun : nvM1_A5 → ℝ := fun q =>
    if h : q ∈ Set.range (nvNbdMapClosed_A5 j) then (eCl.symm ⟨q, h⟩).2.1 0 else 0
  have hcont : ContinuousOn gFun (nvM1Nbd32_A5 j) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (fun q : nvM1Nbd32_A5 j =>
        (eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2⟩).2.1 0) :=
      (PiLp.continuous_apply 2 _ 0).comp
        (continuous_subtype_val.comp (continuous_snd.comp
          (eCl.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))))
    exact h1.congr fun q => by
      change (eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2⟩).2.1 0 = gFun q.1
      dsimp only [gFun]; rw [dite_eq_left (nvM1Nbd32_subset_range_A5 j q.2)]
  have heq : nvChartHandleSrc_A5 j neg = nvM1Nbd32_A5 j ∩ gFun ⁻¹' {nvStereoSgn_A5 neg}ᶜ := by
    ext q; constructor
    · rintro ⟨hq, hne⟩; refine ⟨hq, ?_⟩
      change gFun q ≠ nvStereoSgn_A5 neg; dsimp only [gFun]
      rw [dite_eq_left (nvM1Nbd32_subset_range_A5 j hq)]; exact hne
    · rintro ⟨hq, hne⟩; refine ⟨hq, ?_⟩
      change gFun q ≠ nvStereoSgn_A5 neg at hne; dsimp only [gFun] at hne
      rwa [dite_eq_left (nvM1Nbd32_subset_range_A5 j hq)] at hne
  rw [heq]
  exact hcont.isOpen_inter_preimage (isOpen_nvM1Nbd32_A5 j) isOpen_ne

private def nvChartHandleTo_A5 (j : Fin 4) (neg : Bool) (q : nvM1_A5) : Euc4 :=
  open Classical in
  if h : q ∈ Set.range (nvNbdMapClosed_A5 j) then
    let p := (nvNbdHomeoClosed_A5 j).symm ⟨q, h⟩
    WithLp.toLp 2 ![p.1.1 0, p.1.1 1, p.1.1 2, nvStereoTo_A5 neg p.2]
  else 0

private def nvChartHandleInv_A5 (j : Fin 4) (neg : Bool) (z : Euc4) : nvM1_A5 :=
  open Classical in
  if hz : z ∈ nvCylTarget_A5 then
    let x3 : Euc 3 := WithLp.toLp 2 ![z 0, z 1, z 2]
    have hx3_lt : ‖x3‖ < 3 / 2 := by
      have hsq : ‖x3‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [x3, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg x3, show z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 < (3 / 2 : ℝ) ^ 2 from hz]
    nvNbdMapClosed_A5 j (⟨x3, mem_closedBall_zero_iff.mpr (by linarith)⟩, nvStereoInv_A5 neg (z 3))
  else nvNbdMapClosed_A5 j (⟨0, mem_closedBall_self (by norm_num)⟩, nvStereoInv_A5 neg 0)

/-- Handle chart `nvChartHandle_A5 j neg : OpenPartialHomeomorph nvM1_A5 Euc4` covering
`nvM1Nbd32_A5 j` with `u₀ ≠ -1` (when `neg = false`) or `u₀ ≠ 1` (when `neg = true`). -/
def nvChartHandle_A5 (j : Fin 4) (neg : Bool) : OpenPartialHomeomorph nvM1_A5 Euc4 where
  toFun := nvChartHandleTo_A5 j neg
  invFun := nvChartHandleInv_A5 j neg
  source := nvChartHandleSrc_A5 j neg
  target := nvCylTarget_A5
  map_source' := fun q ⟨hq, _⟩ => by
    unfold nvChartHandleTo_A5
    rw [dite_eq_left (nvM1Nbd32_subset_range_A5 j hq)]
    set eCl := nvNbdHomeoClosed_A5 j
    have hlt : ‖(eCl.symm ⟨q, nvM1Nbd32_subset_range_A5 j hq⟩).1.1‖ < 3 / 2 := by
      have hq' := hq; rw [nvM1Nbd32_eq_image_A5 j] at hq'
      rcases hq' with ⟨p, hp_lt, hp_eq⟩
      have hpeq : eCl.symm ⟨q, nvM1Nbd32_subset_range_A5 j hq⟩ = p := by
        have : (⟨q, nvM1Nbd32_subset_range_A5 j hq⟩ : Set.range (nvNbdMapClosed_A5 j)) = eCl p :=
          Subtype.ext hp_eq.symm
        rw [this, eCl.symm_apply_apply]
      rw [hpeq]; exact hp_lt
    change (eCl.symm ⟨q, nvM1Nbd32_subset_range_A5 j hq⟩).1.1 0 ^ 2 +
        (eCl.symm ⟨q, nvM1Nbd32_subset_range_A5 j hq⟩).1.1 1 ^ 2 +
        (eCl.symm ⟨q, nvM1Nbd32_subset_range_A5 j hq⟩).1.1 2 ^ 2 < (3 / 2 : ℝ) ^ 2
    have hsq : ‖(eCl.symm ⟨q, nvM1Nbd32_subset_range_A5 j hq⟩).1.1‖ ^ 2 =
        (eCl.symm ⟨q, nvM1Nbd32_subset_range_A5 j hq⟩).1.1 0 ^ 2 +
        (eCl.symm ⟨q, nvM1Nbd32_subset_range_A5 j hq⟩).1.1 1 ^ 2 +
        (eCl.symm ⟨q, nvM1Nbd32_subset_range_A5 j hq⟩).1.1 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (eCl.symm ⟨q, nvM1Nbd32_subset_range_A5 j hq⟩).1.1]
  map_target' := fun z hz => by
    unfold nvChartHandleInv_A5
    rw [dite_eq_left hz]
    set x3 : Euc 3 := WithLp.toLp 2 ![z 0, z 1, z 2]
    have hx3_lt : ‖x3‖ < 3 / 2 := by
      have hsq : ‖x3‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [x3, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg x3, show z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 < (3 / 2 : ℝ) ^ 2 from hz]
    set p0 : Metric.closedBall (0 : Euc 3) (7 / 4) × unitSphere 2 :=
      (⟨x3, mem_closedBall_zero_iff.mpr (by linarith)⟩, nvStereoInv_A5 neg (z 3))
    have hmem : nvNbdMapClosed_A5 j p0 ∈ nvM1Nbd32_A5 j := by
      rw [nvM1Nbd32_eq_image_A5 j]; exact ⟨p0, hx3_lt, rfl⟩
    refine ⟨hmem, ?_⟩
    have hinv : (nvNbdHomeoClosed_A5 j).symm ⟨nvNbdMapClosed_A5 j p0, nvM1Nbd32_subset_range_A5 j hmem⟩ = p0 := by
      have : (⟨nvNbdMapClosed_A5 j p0, nvM1Nbd32_subset_range_A5 j hmem⟩ : Set.range (nvNbdMapClosed_A5 j)) =
          nvNbdHomeoClosed_A5 j p0 := rfl
      rw [this, (nvNbdHomeoClosed_A5 j).symm_apply_apply]
    rw [hinv]; exact nvStereoInv_ne_A5 neg (z 3)
  left_inv' := fun q ⟨hq, hne⟩ => by
    unfold nvChartHandleTo_A5 nvChartHandleInv_A5
    rw [dite_eq_left (nvM1Nbd32_subset_range_A5 j hq)]
    set eCl := nvNbdHomeoClosed_A5 j
    set p := eCl.symm ⟨q, nvM1Nbd32_subset_range_A5 j hq⟩
    have hp_lt : ‖p.1.1‖ < 3 / 2 := by
      have hq' := hq; rw [nvM1Nbd32_eq_image_A5 j] at hq'
      rcases hq' with ⟨p', hp'_lt, hp'_eq⟩
      have hpeq : p = p' := by
        have : (⟨q, nvM1Nbd32_subset_range_A5 j hq⟩ : Set.range (nvNbdMapClosed_A5 j)) = eCl p' :=
          Subtype.ext hp'_eq.symm
        dsimp only [p]; rw [this, eCl.symm_apply_apply]
      rw [hpeq]; exact hp'_lt
    have hcyl : WithLp.toLp 2 ![p.1.1 0, p.1.1 1, p.1.1 2, nvStereoTo_A5 neg p.2] ∈ nvCylTarget_A5 := by
      change p.1.1 0 ^ 2 + p.1.1 1 ^ 2 + p.1.1 2 ^ 2 < (3 / 2 : ℝ) ^ 2
      have hsq : ‖p.1.1‖ ^ 2 = p.1.1 0 ^ 2 + p.1.1 1 ^ 2 + p.1.1 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg p.1.1]
    rw [dite_eq_left hcyl]
    have hx_eq : (WithLp.toLp 2 ![p.1.1 0, p.1.1 1, p.1.1 2] : Euc 3) = p.1.1 := by
      ext i; fin_cases i <;> rfl
    have hp_back : (⟨WithLp.toLp 2 ![p.1.1 0, p.1.1 1, p.1.1 2], by
        rw [mem_closedBall_zero_iff, hx_eq]; exact mem_closedBall_zero_iff.mp p.1.2⟩,
        nvStereoInv_A5 neg (nvStereoTo_A5 neg p.2)) = p :=
      Prod.ext (Subtype.ext hx_eq) (nvStereo_left_A5 neg p.2 hne)
    exact (congrArg (nvNbdMapClosed_A5 j) hp_back).trans
      (congrArg Subtype.val (eCl.apply_symm_apply ⟨q, nvM1Nbd32_subset_range_A5 j hq⟩))
  right_inv' := fun z hz => by
    unfold nvChartHandleTo_A5 nvChartHandleInv_A5
    rw [dite_eq_left hz]
    set x3 : Euc 3 := WithLp.toLp 2 ![z 0, z 1, z 2]
    have hx3_lt : ‖x3‖ < 3 / 2 := by
      have hsq : ‖x3‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [x3, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg x3, show z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 < (3 / 2 : ℝ) ^ 2 from hz]
    set p0 : Metric.closedBall (0 : Euc 3) (7 / 4) × unitSphere 2 :=
      (⟨x3, mem_closedBall_zero_iff.mpr (by linarith)⟩, nvStereoInv_A5 neg (z 3))
    rw [dite_eq_left ⟨p0, rfl⟩]
    have hinv : (nvNbdHomeoClosed_A5 j).symm ⟨nvNbdMapClosed_A5 j p0, ⟨p0, rfl⟩⟩ = p0 := by
      have : (⟨nvNbdMapClosed_A5 j p0, ⟨p0, rfl⟩⟩ : Set.range (nvNbdMapClosed_A5 j)) =
          nvNbdHomeoClosed_A5 j p0 := rfl
      rw [this, (nvNbdHomeoClosed_A5 j).symm_apply_apply]
    rw [hinv]
    ext i; fin_cases i
    · rfl
    · rfl
    · rfl
    · exact nvStereo_right_A5 neg (z 3)
  open_source := isOpen_nvChartHandleSrc_A5 j neg
  open_target := isOpen_nvCylTarget_A5
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    set eCl := nvNbdHomeoClosed_A5 j
    have hpair : Continuous (fun q : nvChartHandleSrc_A5 j neg => eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩) :=
      eCl.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
    have hst_c : Continuous (fun q : nvChartHandleSrc_A5 j neg =>
        nvStereoTo_A5 neg (eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).2) := by
      cases neg
      · have h1 : Continuous (fun q : nvChartHandleSrc_A5 j false =>
            nvS1StereoPos_A5 ⟨(eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).2, q.2.2⟩) :=
          nvS1StereoPos_A5.continuous.comp (Continuous.subtype_mk (continuous_snd.comp hpair) _)
        exact h1.congr fun q => by
          have hq' : (eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).2.1 0 ≠ -1 := q.2.2
          change nvS1StereoPos_A5 ⟨(eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).2, hq'⟩ =
            if h : (eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).2.1 0 ≠ -1 then
              nvS1StereoPos_A5 ⟨(eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).2, h⟩ else 0
          rw [dite_eq_left hq']
      · have h1 : Continuous (fun q : nvChartHandleSrc_A5 j true =>
            nvS1StereoNeg_A5 ⟨(eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).2, q.2.2⟩) :=
          nvS1StereoNeg_A5.continuous.comp (Continuous.subtype_mk (continuous_snd.comp hpair) _)
        exact h1.congr fun q => by
          have hq' : (eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).2.1 0 ≠ 1 := q.2.2
          change nvS1StereoNeg_A5 ⟨(eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).2, hq'⟩ =
            if h : (eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).2.1 0 ≠ 1 then
              nvS1StereoNeg_A5 ⟨(eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).2, h⟩ else 0
          rw [dite_eq_left hq']
    have hpi : Continuous (fun q : nvChartHandleSrc_A5 j neg =>
        ![(eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).1.1 0,
          (eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).1.1 1,
          (eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).1.1 2,
          nvStereoTo_A5 neg (eCl.symm ⟨q.1, nvM1Nbd32_subset_range_A5 j q.2.1⟩).2]) :=
      continuous_pi fun i => by
        fin_cases i
        · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp (continuous_fst.comp hpair))
        · exact (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp (continuous_fst.comp hpair))
        · exact (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp (continuous_fst.comp hpair))
        · exact hst_c
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp hpi).congr fun q => by
      change _ = nvChartHandleTo_A5 j neg q.1
      unfold nvChartHandleTo_A5
      rw [dite_eq_left (nvM1Nbd32_subset_range_A5 j q.2.1)]; rfl
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f3 : nvCylTarget_A5 → Euc 3 := fun z => WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2]
    let fu : nvCylTarget_A5 → unitSphere 2 := fun z => nvStereoInv_A5 neg (z.1 3)
    have hx3_c : Continuous f3 := by
      have hpi : Continuous (fun z : nvCylTarget_A5 => ![z.1 0, z.1 1, z.1 2]) :=
        continuous_pi fun i => by
          fin_cases i
          · exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
          · exact (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
          · exact (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi
    have hu_c : Continuous fu :=
      (continuous_nvStereoInv_A5 neg).comp ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val)
    have hbase : Continuous (fun z : nvCylTarget_A5 => nvNbdMapRaw_A5 j (f3 z) (fu z)) :=
      Continuous.comp (f := fun z : nvCylTarget_A5 => (f3 z, fu z))
        (g := fun p : Euc 3 × unitSphere 2 => nvNbdMapRaw_A5 j p.1 p.2)
        (continuous_nvNbdMapRaw_A5 j) (hx3_c.prodMk hu_c)
    have hmem : ∀ z : nvCylTarget_A5, nvNbdMapRaw_A5 j (f3 z) (fu z) ∈ nvM1Set_A5 := fun z =>
      nvNbdMapRaw_mem_M1_A5 j (by
        have hsq : ‖f3 z‖ ^ 2 = z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [f3, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (f3 z),
          show z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 < (3 / 2 : ℝ) ^ 2 from z.2]) _
    exact (Continuous.subtype_mk hbase hmem).congr fun z => by
      apply Subtype.ext
      change nvNbdMapRaw_A5 j (f3 z) (fu z) = (nvChartHandleInv_A5 j neg z.1).1
      unfold nvChartHandleInv_A5
      rw [dite_eq_left z.2]
      rfl

lemma nvM1_covered_by_charts_A5 (q : nvM1_A5) :
    q ∈ nvChartOut_A5.source ∨ ∃ (j : Fin 4) (neg : Bool), q ∈ (nvChartHandle_A5 j neg).source := by
  by_cases hout : q ∈ nvM1Out_A5
  · exact Or.inl hout
  · right
    have hj_ex : ∃ j : Fin 4, q ∈ nvM1Nbd32_A5 j := by
      rcases q.2 with ⟨h2, hge⟩ | ⟨j, x, u, hEq⟩
      · have hnot : ¬ ∀ j : Fin 4, 1 < ‖nvNormCoord_A5 j q.1.1‖ := fun hall => hout ⟨h2, hall⟩
        push Not at hnot
        rcases hnot with ⟨j, hj⟩
        have hb := nvVec3_norm_bounds_of_nvNormCoord_A5 j (by norm_num : (1 : ℝ) ≤ 2) hj
        exact ⟨j, by linarith [hb.2.2.2.2], Or.inr (by linarith)⟩
      · refine ⟨j, ?_⟩
        rw [nvM1Nbd32_eq_image_A5 j]
        refine ⟨(⟨x.1, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp x.2).trans (by norm_num))⟩, u),
          by change ‖x.1‖ < 3 / 2; linarith [mem_closedBall_zero_iff.mp x.2], Subtype.ext ?_⟩
        change nvNbdMapRaw_A5 j x.1 u = q.1
        rw [nvNbdMapRaw_le_one_A5 j (mem_closedBall_zero_iff.mp x.2) u, ← hEq]
    rcases hj_ex with ⟨j, hqj⟩
    by_cases hu : ((nvNbdHomeoClosed_A5 j).symm ⟨q, nvM1Nbd32_subset_range_A5 j hqj⟩).2.1 0 ≠ -1
    · exact ⟨j, false, ⟨hqj, hu⟩⟩
    · push Not at hu
      exact ⟨j, true, ⟨hqj, by rw [hu]; change (-1 : ℝ) ≠ 1; norm_num⟩⟩

/-- Concrete topological 4-manifold structure `ChartedSpace Euc4 nvM1_A5`. -/
instance chartedSpace_nvM1_A5 : ChartedSpace Euc4 nvM1_A5 := by
  classical
  exact
    { atlas := insert nvChartOut_A5 (Set.range fun p : Fin 4 × Bool => nvChartHandle_A5 p.1 p.2)
      chartAt := fun q =>
        if h : q ∈ nvChartOut_A5.source then nvChartOut_A5
        else
          let hEx : ∃ p : Fin 4 × Bool, q ∈ (nvChartHandle_A5 p.1 p.2).source := by
            rcases nvM1_covered_by_charts_A5 q with ho | ⟨j, neg, hmem⟩
            · exact (h ho).elim
            · exact ⟨(j, neg), hmem⟩
          nvChartHandle_A5 hEx.choose.1 hEx.choose.2
      mem_chart_source := fun q => by
        by_cases h : q ∈ nvChartOut_A5.source
        · simp only [dite_eq_left h]; exact h
        · simp only [dite_eq_right h]
          have hEx : ∃ p : Fin 4 × Bool, q ∈ (nvChartHandle_A5 p.1 p.2).source := by
            rcases nvM1_covered_by_charts_A5 q with ho | ⟨j, neg, hmem⟩
            · exact (h ho).elim
            · exact ⟨(j, neg), hmem⟩
          exact hEx.choose_spec
      chart_mem_atlas := fun q => by
        by_cases h : q ∈ nvChartOut_A5.source
        · simp only [dite_eq_left h]; exact Set.mem_insert _ _
        · simp only [dite_eq_right h]; exact Set.mem_insert_of_mem _ ⟨_, rfl⟩ }

/-! ## Section 3: Concrete `RegularUpper3Half5D nvW_A5 Euc4 nvM1_A5 (Fin 4)` -/

/-- Smooth-on-pieces bottom boundary embedding `Euc4 → nvW_A5` (continuous everywhere). -/
def nvBotEmbRaw_A5 (m : Euc4) : AmbW_A5 :=
  ((m, 0), ∑ j : Fin 4, min (0 : ℝ) (‖nvNormCoord_A5 j m‖ - 1))

lemma nvBotEmbRaw_eq_of_normCoord_le_one_A5 {j : Fin 4} {m : Euc4} (hm : ‖nvNormCoord_A5 j m‖ ≤ 1) :
    nvBotEmbRaw_A5 m = ((m, 0), ‖nvNormCoord_A5 j m‖ - 1) := by
  have hx0 := (nvVec3_norm_bounds_of_nvNormCoord_A5 j (by norm_num) hm).2.2.2.2
  have hsum : ∑ k : Fin 4, min (0 : ℝ) (‖nvNormCoord_A5 k m‖ - 1) = ‖nvNormCoord_A5 j m‖ - 1 := by
    rw [Finset.sum_eq_single j]
    · exact min_eq_right (by linarith)
    · intro k _ hkj
      have hgt := nvNormCoord_large_of_ne_A5 (Ne.symm hkj) (by linarith)
      exact min_eq_left (by linarith)
    · intro h; exact (h (Finset.mem_univ j)).elim
  change ((m, 0), _) = _
  rw [hsum]

lemma nvBotEmbRaw_eq_of_all_ge_one_A5 {m : Euc4} (hm : ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j m‖) :
    nvBotEmbRaw_A5 m = ((m, 0), 0) := by
  have hsum : ∑ k : Fin 4, min (0 : ℝ) (‖nvNormCoord_A5 k m‖ - 1) = 0 :=
    Finset.sum_eq_zero fun k _ => min_eq_left (by linarith [hm k])
  change ((m, 0), _) = _
  rw [hsum]

lemma nvBotEmbRaw_mem_W_A5 (m : Euc4) : nvBotEmbRaw_A5 m ∈ nvWSet_A5 := by
  by_cases hall : ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j m‖
  · rw [nvBotEmbRaw_eq_of_all_ge_one_A5 hall]
    exact Or.inl ⟨Or.inl ⟨rfl, hall⟩, left_mem_Icc.mpr zero_le_one⟩
  · push Not at hall
    rcases hall with ⟨j, hj⟩
    obtain ⟨θ, w, hw1, htube⟩ := (mem_nvTube_iff_normCoord_le_A5 j zero_le_one (by norm_num) m).mpr hj.le
    rw [nvBotEmbRaw_eq_of_normCoord_le_one_A5 hj.le, ← htube, nvNormCoord_nvTube_A5]
    refine Or.inr ⟨j, ⟨θ.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp θ.2))⟩,
      ⟨w.1, mem_closedBall_zero_iff.mpr hw1⟩, ?_⟩
    exact Prod.ext (nvHandlePoint_on_sphere_A5 j θ ⟨w.1, mem_closedBall_zero_iff.mpr hw1⟩).symm rfl

def nvBotEmb_A5 (m : Euc4) : nvW_A5 := ⟨nvBotEmbRaw_A5 m, nvBotEmbRaw_mem_W_A5 m⟩

lemma continuous_nvBotEmb_A5 : Continuous nvBotEmb_A5 := by
  apply Continuous.subtype_mk
  exact (continuous_id.prodMk continuous_const).prodMk
    (continuous_finsetSum _ fun j _ => continuous_const.min ((continuous_nvNormCoord_A5 j).norm.sub continuous_const))

/-- Upper collar `{z : nvW_A5 | 0 ≤ z.1.2}` of `nvW_A5`. -/
def nvCollarHi_A5 : Set nvW_A5 := {z : nvW_A5 | 0 ≤ z.1.2}

lemma nvCollarHi_mem_M1_and_Icc_A5 {z : nvW_A5} (hz : z ∈ nvCollarHi_A5) :
    z.1.1 ∈ nvM1Set_A5 ∧ z.1.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases z.2 with hcol | ⟨j, x, y, hEq⟩
  · exact hcol
  · have hy_ge : 0 ≤ ‖y.1‖ - 1 := by
      have h0 : 0 ≤ z.1.2 := hz; rw [hEq] at h0; exact h0
    have hy1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (by linarith)
    refine ⟨?_, by rw [hEq]; change ‖y.1‖ - 1 ∈ Set.Icc (0 : ℝ) 1; rw [hy1]; norm_num⟩
    rw [hEq]
    exact Or.inr ⟨j, x, ⟨y.1, mem_sphere_zero_iff_norm.mpr hy1⟩, rfl⟩

def nvCollarHiHomeo_A5 : nvCollarHi_A5 ≃ₜ (nvM1_A5 × unitInterval) where
  toFun := fun z => (⟨z.1.1.1, (nvCollarHi_mem_M1_and_Icc_A5 z.2).1⟩, ⟨z.1.1.2, (nvCollarHi_mem_M1_and_Icc_A5 z.2).2⟩)
  invFun := fun p => ⟨⟨(p.1.1, p.2.1), Or.inl ⟨p.1.2, p.2.2⟩⟩, p.2.2.1⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun :=
    (Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _).prodMk
      (Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _)
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)) _) _

/-- Closed 3-handle `nvH3_A5 j ⊆ nvW_A5` (`j : Fin 4`). -/
def nvH3_A5 (j : Fin 4) : Set nvW_A5 :=
  {z : nvW_A5 | ∃ (x : unitDisk 3) (y : unitDisk 2), z.1 = nvHandleEmb_A5 j x.1 y.1}

def nvH3DiskHomeo_A5 (j : Fin 4) : (unitDisk 3 × unitDisk 2) ≃ₜ nvH3_A5 j := by
  haveI : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 1)
  haveI : CompactSpace (unitDisk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let f : unitDisk 3 × unitDisk 2 → nvH3_A5 j := fun p =>
    ⟨⟨nvHandleEmb_A5 j p.1.1 p.2.1, Or.inr ⟨j, p.1, p.2, rfl⟩⟩, ⟨p.1, p.2, rfl⟩⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (Continuous.subtype_mk
      ((continuous_nvHandleEmb_A5 j).comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) _) _
  have hf_inj : Function.Injective f := fun p₁ p₂ hEq =>
    nvHandleEmb_inj_A5 j (congrArg (fun z : nvH3_A5 j => z.1.1) hEq)
  have hf_surj : Function.Surjective f := by
    rintro ⟨⟨z, hz⟩, x, y, hEq⟩
    exact ⟨(x, y), Subtype.ext (Subtype.ext hEq.symm)⟩
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)

def nvH3Chart_A5 (j : Fin 4) : nvH3_A5 j ≃ₜ ModelH3 :=
  (nvH3DiskHomeo_A5 j).symm.trans (modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num)).symm

/-- Closed attaching tube `nvC_A5 j ⊆ Euc4`. -/
def nvC_A5 (j : Fin 4) : Set Euc4 := {p : Euc4 | ‖nvNormCoord_A5 j p‖ ≤ 1}

lemma nvC_eq_image_A5 (j : Fin 4) :
    nvC_A5 j = Set.range (fun p : unitSphere 3 × unitDisk 2 =>
      nvTube_A5 j (p.1, ⟨p.2.1, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))⟩)) := by
  ext p; constructor
  · intro hp
    obtain ⟨θ, w, hw1, htube⟩ := (mem_nvTube_iff_normCoord_le_A5 j zero_le_one (by norm_num) p).mpr hp
    exact ⟨(θ, ⟨w.1, mem_closedBall_zero_iff.mpr hw1⟩), htube⟩
  · rintro ⟨⟨θ, y⟩, rfl⟩
    change ‖nvNormCoord_A5 j (nvTube_A5 j _)‖ ≤ 1
    rw [nvNormCoord_nvTube_A5]; exact mem_closedBall_zero_iff.mp y.2

def nvAttach3DiskHomeo_A5 (j : Fin 4) : (unitSphere 3 × unitDisk 2) ≃ₜ nvC_A5 j := by
  haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  haveI : CompactSpace (unitDisk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let f : unitSphere 3 × unitDisk 2 → nvC_A5 j := fun p =>
    ⟨nvTube_A5 j (p.1, ⟨p.2.1, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))⟩),
     by change ‖nvNormCoord_A5 j (nvTube_A5 j _)‖ ≤ 1; rw [nvNormCoord_nvTube_A5]; exact mem_closedBall_zero_iff.mp p.2.2⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk ((continuous_nvTube_A5 j).comp
      (continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _))) _
  have hf_inj : Function.Injective f := fun p₁ p₂ hEq => by
    have h := injective_nvTube_A5 j (congrArg Subtype.val hEq)
    exact Prod.ext (congrArg (fun q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => q.1) h)
      (Subtype.ext (congrArg (fun q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => q.2.1) h))
  have hf_surj : Function.Surjective f := fun ⟨p, hp⟩ => by
    rw [nvC_eq_image_A5 j] at hp; rcases hp with ⟨q, rfl⟩; exact ⟨q, rfl⟩
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)

/-- Canonical `ModelAttach3 ≃ₜ unitSphere 3 × unitDisk 2` via `modelH3ToDiskCap 1`. -/
def nvModelAttach3Equiv_A5 : ModelAttach3 ≃ₜ (unitSphere 3 × unitDisk 2) :=
  let e := modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num)
  { toFun := fun q =>
      (⟨(e ⟨q.1, q.2.1⟩).1.1, (modelH3ToDiskCap_mem_ModelAttach3 (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩).mpr q.2⟩,
       (e ⟨q.1, q.2.1⟩).2)
    invFun := fun p =>
      let q3 := e.symm (⟨p.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.1.2))⟩, p.2)
      ⟨q3.1, (modelH3ToDiskCap_mem_ModelAttach3 (show (0 : ℝ) < 1 by norm_num) q3).mp (by
        dsimp only [q3]; rw [e.apply_symm_apply]; exact p.1.2)⟩
    left_inv := fun q => by
      apply Subtype.ext; dsimp only
      have hsub : (⟨(e ⟨q.1, q.2.1⟩).1.1, _⟩, (e ⟨q.1, q.2.1⟩).2) = e ⟨q.1, q.2.1⟩ :=
        Prod.ext (Subtype.ext rfl) rfl
      rw [hsub]; exact congrArg Subtype.val (e.symm_apply_apply ⟨q.1, q.2.1⟩)
    right_inv := fun p => by
      apply Prod.ext <;> apply Subtype.ext <;>
        (dsimp only; rw [e.apply_symm_apply])
    continuous_toFun :=
      (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp
        (e.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)))) _).prodMk
        (continuous_snd.comp (e.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)))
    continuous_invFun :=
      Continuous.subtype_mk (continuous_subtype_val.comp (e.symm.continuous.comp
        ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk continuous_snd))) _ }

def nvAttach3_A5 (j : Fin 4) : ModelAttach3 ≃ₜ nvC_A5 j :=
  nvModelAttach3Equiv_A5.trans (nvAttach3DiskHomeo_A5 j)

/-- Belt 3-handle embedding `ModelBelt3 → nvM1_A5` via `modelH3ToDiskCap 1`. -/
def nvHiBelt3_A5 (j : Fin 4) (q : ModelBelt3) : nvM1_A5 :=
  let d := modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩
  let u : unitSphere 2 := ⟨d.2.1, (modelH3ToDiskCap_mem_ModelBelt3 (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩).mpr q.2⟩
  ⟨nvHandlePoint_A5 j d.1.1 u.1, Or.inr ⟨j, d.1, u, rfl⟩⟩

def nvUpper3Cobordism_A5_aux :
    Upper3HandleCobordism5D nvW_A5 Euc4 nvM1_A5 (Fin 4) where
  collarHi := nvCollarHi_A5
  isClosed_collarHi := isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)
  collarHiHomeo := nvCollarHiHomeo_A5
  H3 := nvH3_A5
  isClosed_H3 := fun j => by
    have : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 1)
    have : CompactSpace (unitDisk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have heq : nvH3_A5 j = Set.range (fun p : unitDisk 3 × unitDisk 2 => (nvH3DiskHomeo_A5 j p).1) := by
      ext z; constructor
      · rintro ⟨x, y, hEq⟩; exact ⟨(x, y), Subtype.ext hEq.symm⟩
      · rintro ⟨⟨x, y⟩, rfl⟩; exact ⟨x, y, rfl⟩
    rw [heq]
    exact (isCompact_range (continuous_subtype_val.comp (nvH3DiskHomeo_A5 j).continuous)).isClosed
  disjoint_H3 := fun j k hjk => by
    change Disjoint (nvH3_A5 j) (nvH3_A5 k)
    rw [Set.disjoint_left]
    rintro z ⟨x₁, y₁, h1⟩ ⟨x₂, y₂, h2⟩
    have hj := nvHandlePoint_x0_bound_A5 j (mem_closedBall_zero_iff.mp x₁.2) (mem_closedBall_zero_iff.mp y₁.2)
    have hk := nvHandlePoint_x0_bound_A5 k (mem_closedBall_zero_iff.mp x₂.2) (mem_closedBall_zero_iff.mp y₂.2)
    have hEq : (nvHandlePoint_A5 j x₁.1 y₁.1).1 0 = (nvHandlePoint_A5 k x₂.1 y₂.1).1 0 :=
      congrArg (fun w : AmbW_A5 => w.1.1 0) (h1.symm.trans h2)
    have hsep := nvCenter_sep_A5 hjk
    have htri : |nvCenter_A5 j - nvCenter_A5 k| ≤
        |(nvHandlePoint_A5 j x₁.1 y₁.1).1 0 - nvCenter_A5 j| + |(nvHandlePoint_A5 k x₂.1 y₂.1).1 0 - nvCenter_A5 k| := by
      rw [← hEq]
      have : nvCenter_A5 j - nvCenter_A5 k =
          ((nvHandlePoint_A5 j x₁.1 y₁.1).1 0 - nvCenter_A5 k) - ((nvHandlePoint_A5 j x₁.1 y₁.1).1 0 - nvCenter_A5 j) := by ring
      rw [this]; linarith [abs_sub ((nvHandlePoint_A5 j x₁.1 y₁.1).1 0 - nvCenter_A5 k)
        ((nvHandlePoint_A5 j x₁.1 y₁.1).1 0 - nvCenter_A5 j)]
    linarith
  locallyFinite_H3 := locallyFinite_of_finite _
  h3Chart := nvH3Chart_A5
  cover_hi := by
    ext z; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases z.2 with ⟨_, hs⟩ | ⟨j, x, y, hEq⟩
    · exact Or.inl hs.1
    · exact Or.inr ⟨j, x, y, hEq⟩
  C := nvC_A5
  isClosed_C := fun j => isClosed_le (continuous_nvNormCoord_A5 j).norm continuous_const
  disjoint_C := fun j k hjk => by
    change Disjoint (nvC_A5 j) (nvC_A5 k)
    rw [Set.disjoint_left]
    intro p hpj hpk
    have hb := (nvVec3_norm_bounds_of_nvNormCoord_A5 j (by norm_num) hpj).2.2.2.2
    have hgt := nvNormCoord_large_of_ne_A5 hjk (by linarith)
    linarith [show ‖nvNormCoord_A5 k p‖ ≤ 1 from hpk]
  locallyFinite_C := locallyFinite_of_finite _
  attach3 := nvAttach3_A5
  botEmb := nvBotEmb_A5
  continuous_botEmb := continuous_nvBotEmb_A5
  botEmb_attach3 := fun j q => by
    set d := modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩
    have hd1 : d.1.1 ∈ unitSphere 3 := (modelH3ToDiskCap_mem_ModelAttach3 (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩).mpr q.2
    let θ : unitSphere 3 := ⟨d.1.1, hd1⟩
    have hm_le : ‖nvNormCoord_A5 j (nvAttach3_A5 j q).1‖ ≤ 1 := (nvAttach3_A5 j q).2
    apply Subtype.ext
    change nvBotEmbRaw_A5 (nvAttach3_A5 j q).1 = nvHandleEmb_A5 j d.1.1 d.2.1
    rw [nvBotEmbRaw_eq_of_normCoord_le_one_A5 hm_le]
    have htube : (nvAttach3_A5 j q).1 =
        nvTube_A5 j (θ, ⟨d.2.1, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp d.2.2).trans (by norm_num))⟩) := rfl
    rw [htube, nvNormCoord_nvTube_A5]
    exact Prod.ext (nvHandlePoint_on_sphere_A5 j θ d.2).symm rfl

lemma nvFlowDom_eq_A5 :
    ((⋃ j, (fun q : ModelAttach3 => (nvUpper3Cobordism_A5_aux.attach3 j q).1) ''
        {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set Euc4) =
      {m : Euc4 | ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j m‖} := by
  ext m
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_exists, not_and]
  constructor
  · intro h j
    by_contra hlt; push Not at hlt
    obtain ⟨θ, w, hw1, htube⟩ := (mem_nvTube_iff_normCoord_le_A5 j zero_le_one (by norm_num) m).mpr hlt.le
    have hw_lt : ‖w.1‖ < 1 := by rw [← htube, nvNormCoord_nvTube_A5] at hlt; exact hlt
    let q : ModelAttach3 := nvModelAttach3Equiv_A5.symm (θ, ⟨w.1, mem_closedBall_zero_iff.mpr hw1⟩)
    have hnotB : q.1 ∉ ModelBelt3 := by
      intro hB
      have h1 := (modelH3ToDiskCap_mem_ModelBelt3 (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩).mpr hB
      have h2 : (modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩).2.1 = w.1 := by
        have happ := nvModelAttach3Equiv_A5.apply_symm_apply (θ, ⟨w.1, mem_closedBall_zero_iff.mpr hw1⟩)
        exact congrArg (fun p : unitSphere 3 × unitDisk 2 => p.2.1) happ
      rw [h2, unitSphere, mem_sphere_zero_iff_norm] at h1; linarith
    have hEq : (nvAttach3_A5 j q).1 = m := by
      change (nvAttach3DiskHomeo_A5 j (nvModelAttach3Equiv_A5 q)).1 = m
      dsimp only [q]; rw [nvModelAttach3Equiv_A5.apply_symm_apply]; exact htube
    exact h j q hnotB hEq
  · intro hall j q hnotB hEq
    have hnc := hall j
    rw [← hEq] at hnc
    change 1 ≤ ‖nvNormCoord_A5 j (nvTube_A5 j _)‖ at hnc
    rw [nvNormCoord_nvTube_A5] at hnc
    have hle : ‖(modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩).2.2
    have h1 : ‖(modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩).2.1‖ = 1 :=
      le_antisymm hle hnc
    exact hnotB ((modelH3ToDiskCap_mem_ModelBelt3 (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩).mp
      (mem_sphere_zero_iff_norm.mpr h1))

lemma nvFlowCod_eq_A5 :
    ((⋃ j, nvHiBelt3_A5 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set nvM1_A5) =
      {q : nvM1_A5 | q.1.2 = 0 ∧ ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j q.1.1‖} := by
  ext q
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_exists, not_and]
  constructor
  · intro h
    rcases q.2 with h1 | ⟨j, x, u, hEq⟩
    · exact h1
    · by_cases hx1 : ‖x.1‖ = 1
      · let θ : unitSphere 3 := ⟨x.1, mem_sphere_zero_iff_norm.mpr hx1⟩
        have hpt := nvHandlePoint_on_sphere_A5 j θ ⟨u.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp u.2))⟩
        rw [← hEq] at hpt
        refine ⟨congrArg Prod.snd hpt, fun k => ?_⟩
        rw [congrArg Prod.fst hpt]
        by_cases hkj : k = j
        · subst hkj; rw [nvNormCoord_nvTube_A5]; exact le_of_eq (mem_sphere_zero_iff_norm.mp u.2).symm
        · let q0 : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 :=
            (θ, ⟨u.1, mem_closedBall_zero_iff.mpr ((le_of_eq (mem_sphere_zero_iff_norm.mp u.2)).trans (by norm_num))⟩)
          have hb := nvTube_x0_bound_A5 j q0
          linarith [nvNormCoord_large_of_ne_A5 (Ne.symm hkj) (by linarith)]
      · exfalso
        have hxlt : ‖x.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) hx1
        let e := modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num)
        let q3 := e.symm (x, ⟨u.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp u.2))⟩)
        have hB : q3.1 ∈ ModelBelt3 := (modelH3ToDiskCap_mem_ModelBelt3 (show (0 : ℝ) < 1 by norm_num) q3).mp (by
          dsimp only [q3]; rw [e.apply_symm_apply]; exact u.2)
        have hnotA : q3.1 ∉ ModelAttach3 := fun hA => by
          have h1 := (modelH3ToDiskCap_mem_ModelAttach3 (show (0 : ℝ) < 1 by norm_num) q3).mpr hA
          dsimp only [q3] at h1; rw [e.apply_symm_apply] at h1
          rw [unitSphere, mem_sphere_zero_iff_norm] at h1; linarith
        refine h j ⟨q3.1, hB⟩ hnotA (Subtype.ext ?_)
        change nvHandlePoint_A5 j (e q3).1.1 (e q3).2.1 = q.1
        dsimp only [q3]; rw [e.apply_symm_apply]; exact hEq.symm
  · rintro ⟨h2, _⟩ j qB hnotA hEq
    set d := modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num) ⟨qB.1, qB.2.1⟩
    have hd1 : ‖d.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.1.2) fun h1 =>
      hnotA ((modelH3ToDiskCap_mem_ModelAttach3 (show (0 : ℝ) < 1 by norm_num) ⟨qB.1, qB.2.1⟩).mp
        (mem_sphere_zero_iff_norm.mpr h1))
    have hd2 : ‖d.2.1‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelBelt3 (show (0 : ℝ) < 1 by norm_num) ⟨qB.1, qB.2.1⟩).mpr qB.2)
    have h2' : (nvHandlePoint_A5 j d.1.1 d.2.1).2 = 0 := (congrArg (fun z : nvM1_A5 => z.1.2) hEq).trans h2
    have hn := congrArg norm h2'
    rw [norm_zero] at hn
    change ‖(1 - ‖d.1.1‖) • d.2.1‖ = 0 at hn
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hd2, mul_one] at hn
    linarith

/-- Concrete 5D Euclidean upper 3-handle half-cobordism `nvUpperHalf_A5` for `Fin 4` parallel
unknotted framed 2-spheres in `Euc4`. -/
def nvUpperHalf_A5 : RegularUpper3Half5D nvW_A5 Euc4 nvM1_A5 (Fin 4) where
  hi := nvUpper3Cobordism_A5_aux
  hiBelt3 := nvHiBelt3_A5
  continuous_hiBelt3 := fun j =>
    let e := modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num)
    Continuous.subtype_mk ((continuous_nvHandlePoint_A5 j).comp
      ((continuous_subtype_val.comp (continuous_fst.comp (e.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)))).prodMk
       (continuous_subtype_val.comp (continuous_snd.comp (e.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)))))) _
  injective_hiBelt3 := fun j q₁ q₂ hEq => by
    let e := modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num)
    let a₁ : unitDisk 3 × unitSphere 2 :=
      ((e ⟨q₁.1, q₁.2.1⟩).1, ⟨(e ⟨q₁.1, q₁.2.1⟩).2.1,
        (modelH3ToDiskCap_mem_ModelBelt3 (show (0 : ℝ) < 1 by norm_num) ⟨q₁.1, q₁.2.1⟩).mpr q₁.2⟩)
    let a₂ : unitDisk 3 × unitSphere 2 :=
      ((e ⟨q₂.1, q₂.2.1⟩).1, ⟨(e ⟨q₂.1, q₂.2.1⟩).2.1,
        (modelH3ToDiskCap_mem_ModelBelt3 (show (0 : ℝ) < 1 by norm_num) ⟨q₂.1, q₂.2.1⟩).mpr q₂.2⟩)
    have h : a₁ = a₂ := nvHandlePoint_inj_A5 j (congrArg Subtype.val hEq)
    have heq : e ⟨q₁.1, q₁.2.1⟩ = e ⟨q₂.1, q₂.2.1⟩ :=
      Prod.ext (congrArg (fun p : unitDisk 3 × unitSphere 2 => p.1) h)
        (Subtype.ext (congrArg (fun p : unitDisk 3 × unitSphere 2 => p.2.1) h))
    exact Subtype.ext (congrArg (fun q : ModelH3 => q.1) (e.injective heq))
  disjoint_hiBelt3 := fun j k hjk => by
    change Disjoint (Set.range (nvHiBelt3_A5 j)) (Set.range (nvHiBelt3_A5 k))
    rw [Set.disjoint_left]
    rintro _ ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
    let e := modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num)
    have hj : |(nvHiBelt3_A5 j q₁).1.1 0 - nvCenter_A5 j| ≤ 9 / 8 :=
      nvHandlePoint_x0_bound_A5 j (mem_closedBall_zero_iff.mp (e ⟨q₁.1, q₁.2.1⟩).1.2)
        (mem_closedBall_zero_iff.mp (e ⟨q₁.1, q₁.2.1⟩).2.2)
    have hk : |(nvHiBelt3_A5 k q₂).1.1 0 - nvCenter_A5 k| ≤ 9 / 8 :=
      nvHandlePoint_x0_bound_A5 k (mem_closedBall_zero_iff.mp (e ⟨q₂.1, q₂.2.1⟩).1.2)
        (mem_closedBall_zero_iff.mp (e ⟨q₂.1, q₂.2.1⟩).2.2)
    have h0 : (nvHiBelt3_A5 k q₂).1.1 0 = (nvHiBelt3_A5 j q₁).1.1 0 :=
      congrArg (fun z : nvM1_A5 => z.1.1 0) hEq
    have hsep := nvCenter_sep_A5 hjk
    have htri : |nvCenter_A5 j - nvCenter_A5 k| ≤
        |(nvHiBelt3_A5 j q₁).1.1 0 - nvCenter_A5 j| + |(nvHiBelt3_A5 k q₂).1.1 0 - nvCenter_A5 k| := by
      rw [h0]
      have : nvCenter_A5 j - nvCenter_A5 k =
          ((nvHiBelt3_A5 j q₁).1.1 0 - nvCenter_A5 k) - ((nvHiBelt3_A5 j q₁).1.1 0 - nvCenter_A5 j) := by ring
      rw [this]; linarith [abs_sub ((nvHiBelt3_A5 j q₁).1.1 0 - nvCenter_A5 k)
        ((nvHiBelt3_A5 j q₁).1.1 0 - nvCenter_A5 j)]
    linarith
  locallyFinite_hiBelt3 := locallyFinite_of_finite _
  hiBelt3_collar := fun j q => by
    apply Subtype.ext
    set d := modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩
    have hd2 : ‖d.2.1‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelBelt3 (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩).mpr q.2)
    change (nvHandlePoint_A5 j d.1.1 d.2.1, (0 : ℝ)) = nvHandleEmb_A5 j d.1.1 d.2.1
    exact Prod.ext rfl (by change (0 : ℝ) = ‖d.2.1‖ - 1; rw [hd2, sub_self])
  hiFlow :=
    let eMid : ({m : Euc4 | ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j m‖} : Set Euc4) ≃ₜ
        ({q : nvM1_A5 | q.1.2 = 0 ∧ ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j q.1.1‖} : Set nvM1_A5) :=
      { toFun := fun m => ⟨⟨(m.1, 0), Or.inl ⟨rfl, m.2⟩⟩, ⟨rfl, m.2⟩⟩
        invFun := fun q => ⟨q.1.1.1, q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun q => Subtype.ext (Subtype.ext (Prod.ext rfl q.2.1.symm))
        continuous_toFun :=
          Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _) _
        continuous_invFun :=
          Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _ }
    ((Homeomorph.setCongr nvFlowDom_eq_A5).trans eMid).trans (Homeomorph.setCongr nvFlowCod_eq_A5.symm)
  hiFlow_collar := fun m => by
    have hm : ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j m.1‖ := (Set.ext_iff.mp nvFlowDom_eq_A5 m.1).mp m.2
    apply Subtype.ext
    change ((m.1, (0 : Euc 2)), (0 : ℝ)) = nvBotEmbRaw_A5 m.1
    exact (nvBotEmbRaw_eq_of_all_ge_one_A5 hm).symm
  hiFlow_corner := fun j q hB hm => by
    apply Subtype.ext
    set d := modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩
    have hd1 : d.1.1 ∈ unitSphere 3 :=
      (modelH3ToDiskCap_mem_ModelAttach3 (show (0 : ℝ) < 1 by norm_num) ⟨q.1, q.2.1⟩).mpr q.2
    let θ : unitSphere 3 := ⟨d.1.1, hd1⟩
    change ((nvAttach3_A5 j q).1, (0 : Euc 2)) = nvHandlePoint_A5 j d.1.1 d.2.1
    exact (nvHandlePoint_on_sphere_A5 j θ d.2).symm
  hi_inter_collar_H3 := fun j m₁ s q hEq => by
    set d := modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num) q
    have h1 := congrArg (fun z : nvW_A5 => z.1.1) hEq
    have h2 := congrArg (fun z : nvW_A5 => z.1.2) hEq
    change m₁.1 = nvHandlePoint_A5 j d.1.1 d.2.1 at h1
    change s.1 = ‖d.2.1‖ - 1 at h2
    have hs0 : s.1 = 0 := le_antisymm (by linarith [mem_closedBall_zero_iff.mp d.2.2]) s.2.1
    have hd2 : ‖d.2.1‖ = 1 := by linarith
    have hB : q.1 ∈ ModelBelt3 :=
      (modelH3ToDiskCap_mem_ModelBelt3 (show (0 : ℝ) < 1 by norm_num) q).mp (mem_sphere_zero_iff_norm.mpr hd2)
    refine ⟨hB, Subtype.ext hs0, Subtype.ext h1⟩
  hi_inter_bot_collar := fun m m₁ s hEq => by
    have h1 := congrArg (fun z : nvW_A5 => z.1.1) hEq
    have h2 := congrArg (fun z : nvW_A5 => z.1.2) hEq
    change (m, (0 : Euc 2)) = m₁.1 at h1
    change (∑ j : Fin 4, min (0 : ℝ) (‖nvNormCoord_A5 j m‖ - 1)) = s.1 at h2
    have hsum_le : ∑ j : Fin 4, min (0 : ℝ) (‖nvNormCoord_A5 j m‖ - 1) ≤ 0 :=
      Finset.sum_nonpos fun j _ => min_le_left _ _
    have hs0 : s.1 = 0 := le_antisymm (by linarith) s.2.1
    have hall : ∀ j : Fin 4, 1 ≤ ‖nvNormCoord_A5 j m‖ := fun j => by
      by_contra hlt; push Not at hlt
      have hterm : min (0 : ℝ) (‖nvNormCoord_A5 j m‖ - 1) < 0 := by rw [min_eq_right (by linarith)]; linarith
      have hrest : ∑ k ∈ Finset.univ.erase j, min (0 : ℝ) (‖nvNormCoord_A5 k m‖ - 1) ≤ 0 :=
        Finset.sum_nonpos fun k _ => min_le_left _ _
      have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin 4 => min (0 : ℝ) (‖nvNormCoord_A5 k m‖ - 1))
        (Finset.mem_univ j)
      linarith
    have hm_dom : m ∈ ((⋃ j, (fun q : ModelAttach3 => (nvUpper3Cobordism_A5_aux.attach3 j q).1) ''
        {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set Euc4) := by rw [nvFlowDom_eq_A5]; exact hall
    exact ⟨Subtype.ext hs0, hm_dom, Subtype.ext h1.symm⟩
  hi_inter_bot_H3 := fun j m q hEq => by
    set d := modelH3ToDiskCap (show (0 : ℝ) < 1 by norm_num) q
    have h1 := congrArg (fun z : nvW_A5 => z.1.1.1) hEq
    have h2 := congrArg (fun z : nvW_A5 => z.1.1.2) hEq
    have h3 := congrArg (fun z : nvW_A5 => z.1.2) hEq
    change m = (nvHandlePoint_A5 j d.1.1 d.2.1).1 at h1
    change (0 : Euc 2) = (1 - ‖d.1.1‖) • d.2.1 at h2
    have hd1_eq : ‖d.1.1‖ = 1 := by
      by_cases hy0 : ‖d.2.1‖ = 0
      · have hyz : d.2.1 = 0 := norm_eq_zero.mp hy0
        have h3' : (∑ k : Fin 4, min (0 : ℝ) (‖nvNormCoord_A5 k m‖ - 1)) = -1 := by
          change _ = ‖d.2.1‖ - 1 at h3; rw [hy0, zero_sub] at h3; exact h3
        have hm_le : ‖nvNormCoord_A5 j m‖ ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hvec : nvVec3_A5 j m = d.1.1 := by
            rw [h1]; ext i; fin_cases i <;> simp [nvVec3_A5, nvVec3Of_A5, nvHandlePoint_A5, hyz]
          have hx0 : |m 0 - nvCenter_A5 j| ≤ 9 / 8 := by
            rw [h1]; exact nvHandlePoint_x0_bound_A5 j (mem_closedBall_zero_iff.mp d.1.2) (mem_closedBall_zero_iff.mp d.2.2)
          have hall : ∀ k : Fin 4, 1 ≤ ‖nvNormCoord_A5 k m‖ := fun k => by
            by_cases hkj : k = j
            · subst hkj; exact hgt.le
            · linarith [nvNormCoord_large_of_ne_A5 (Ne.symm hkj) (by linarith)]
          have h0 : (∑ k : Fin 4, min (0 : ℝ) (‖nvNormCoord_A5 k m‖ - 1)) = 0 :=
            Finset.sum_eq_zero fun k _ => min_eq_left (by linarith [hall k])
          linarith
        have hEq1 := congrArg Prod.snd (nvBotEmbRaw_eq_of_normCoord_le_one_A5 hm_le)
        change (∑ k : Fin 4, min (0 : ℝ) (‖nvNormCoord_A5 k m‖ - 1)) = ‖nvNormCoord_A5 j m‖ - 1 at hEq1
        have hnc0 : ‖nvNormCoord_A5 j m‖ = 0 := by linarith
        have hvec : nvVec3_A5 j m = d.1.1 := by
          rw [h1]; ext i; fin_cases i <;> simp [nvVec3_A5, nvVec3Of_A5, nvHandlePoint_A5, hyz]
        have h0 := norm_eq_zero.mp hnc0
        have hc0 := congrArg (fun v : Euc 2 => v 0) h0
        change 8 * (‖nvVec3_A5 j m‖ - 1) = 0 at hc0
        rw [hvec] at hc0; linarith
      · have hy_pos : 0 < ‖d.2.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
        have hn := congrArg norm h2.symm
        rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [mem_closedBall_zero_iff.mp d.1.2])] at hn
        nlinarith
    have hA : q.1 ∈ ModelAttach3 :=
      (modelH3ToDiskCap_mem_ModelAttach3 (show (0 : ℝ) < 1 by norm_num) q).mp (mem_sphere_zero_iff_norm.mpr hd1_eq)
    refine ⟨hA, ?_⟩
    rw [h1]
    exact congrArg Prod.fst (nvHandlePoint_on_sphere_A5 j ⟨d.1.1, mem_sphere_zero_iff_norm.mpr hd1_eq⟩ d.2)
  hiTube := nvTube_A5
  continuous_hiTube := continuous_nvTube_A5
  injective_hiTube := injective_nvTube_A5
  disjoint_hiTube := disjoint_nvTube_A5
  locallyFinite_hiTube := locallyFinite_of_finite _
  hi_r₀ := fun _ => 1
  hi_r₀_pos := fun _ => by norm_num
  hiAtt_eq_hiTube := fun _ _ => rfl

end EuclideanCobordism5DA5

#print axioms nvUpperHalf_A5
#print axioms chartedSpace_nvM1_A5

end Poincare4DModern.Outer
