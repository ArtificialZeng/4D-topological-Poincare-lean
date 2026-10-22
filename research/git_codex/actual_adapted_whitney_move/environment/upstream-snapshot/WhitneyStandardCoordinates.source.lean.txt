import WhitneyCayleyCoordinates
import ReferenceWhitneyIsotopy

/-! Explicit coordinates identifying the reference Whitney circle/line model
with the actual parabolic lens, including the correct two normal directions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.WhitneyStandardCoordinates
open Set Metric Topology KinkyPlumbing ReferenceWhitneyIsotopy
open scoped ContDiff

abbrev Standard := Fin 4 → ℝ

def toPairLinear : Standard ≃ₗ[ℝ] Ambient where
  toFun y := (⟨y 0, y 1⟩, ⟨y 3, y 2⟩)
  invFun p := ![p.1.re, p.1.im, p.2.im, p.2.re]
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv p := by apply Prod.ext <;> apply Complex.ext <;> rfl
  map_add' y z := by apply Prod.ext <;> apply Complex.ext <;> rfl
  map_smul' c y := by apply Prod.ext <;> apply Complex.ext <;> simp

def toPair : Standard ≃L[ℝ] Ambient := toPairLinear.toContinuousLinearEquiv

theorem toPair_apply (y : Standard) : toPair y = (⟨y 0, y 1⟩, ⟨y 3, y 2⟩) := rfl

def lensChart {s : ℝ} (hs : 0 < s) : OpenPartialHomeomorph Standard Ambient :=
  toPair.toHomeomorph.toOpenPartialHomeomorph.trans
    ((WhitneyCayleyCoordinates.chart hs).prod (OpenPartialHomeomorph.refl Plane))

theorem lensChart_apply {s : ℝ} (hs : 0 < s) (y : Standard) :
    lensChart hs y =
      (WhitneyCayleyCoordinates.forward s ⟨y 0, y 1⟩, ⟨y 3, y 2⟩) := rfl

theorem mem_lensChart_source {s : ℝ} (hs : 0 < s) (y : Standard) :
    y ∈ (lensChart hs).source ↔ -1 < y 1 := by
  simp [lensChart, WhitneyCayleyCoordinates.chart,
    WhitneyCayleyCoordinates.source, toPair_apply]

theorem lensChart_symm_apply {s : ℝ} (hs : 0 < s) (p : Ambient) :
    (lensChart hs).symm p =
      toPair.symm (WhitneyCayleyCoordinates.backward s p.1, p.2) := rfl

theorem mem_lensChart_target {s : ℝ} (hs : 0 < s) (p : Ambient) :
    p ∈ (lensChart hs).target ↔ p.1 ∈ WhitneyCayleyCoordinates.target s := by
  simp [lensChart, WhitneyCayleyCoordinates.chart]

theorem contDiffOn_lensChart {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ ∞ (lensChart hs) (lensChart hs).source := by
  have hbase : ContDiffOn ℝ ∞ (fun y : Standard =>
      WhitneyCayleyCoordinates.forward s (toPair y).1) (lensChart hs).source :=
    (WhitneyCayleyCoordinates.contDiffOn_forward s).comp
      toPair.contDiff.fst.contDiffOn (fun y hy => (mem_lensChart_source hs y).mp hy)
  exact hbase.prodMk toPair.contDiff.snd.contDiffOn

theorem contDiffOn_lensChart_symm {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ ∞ (lensChart hs).symm (lensChart hs).target := by
  have hbase : ContDiffOn ℝ ∞ (fun p : Ambient =>
      WhitneyCayleyCoordinates.backward s p.1) (lensChart hs).target :=
    (WhitneyCayleyCoordinates.contDiffOn_backward s).comp contDiffOn_fst
      (fun p hp => (mem_lensChart_target hs p).mp hp)
  exact toPair.symm.contDiff.comp_contDiffOn (hbase.prodMk contDiffOn_snd)

theorem reference_domain_subset_source {s η : ℝ} (hs : 0 < s) (hη : η < 1) :
    whitneyDom 4 η ⊆ (lensChart hs).source := by
  intro y hy
  apply (mem_lensChart_source hs y).mpr
  have h := hy.2.1
  simp only [coordN, show 1 < 4 by omega, dite_true] at h
  change -η < y 1 at h
  linarith

theorem reference_A_coordinates {s : ℝ} (hs : 0 < s) {y : Standard}
    (hy : y ∈ whitneyA 4 2) :
    lensChart hs y =
      (⟨s * y 0, (s * y 0) ^ 2 - s ^ 2⟩, ⟨0, y 2⟩) := by
  have h1 : y 1 = 0 := by simpa [whitneyA, coordN] using hy.1
  have h3 : y 3 = 0 := by simpa [coordN] using hy.2 3 (by omega)
  rw [lensChart_apply, h1, h3]
  exact congrArg (fun z : Plane => (z, (⟨0, y 2⟩ : Plane)))
    (WhitneyCayleyCoordinates.line_to_lower_parabola s (y 0))

theorem reference_B_coordinates {s : ℝ} (hs : 0 < s) {y : Standard}
    (hy : y ∈ whitneyB 4 2) (hys : y ∈ (lensChart hs).source) :
    lensChart hs y =
      (⟨s * y 0 / (1 + y 1), 0⟩, ⟨y 3, 0⟩) := by
  have h2 : y 2 = 0 := by simpa [coordN] using hy.2 2 (by omega) (by omega)
  have hc : (y 0) ^ 2 + (y 1) ^ 2 = 1 := by simpa [coordN] using hy.1
  have hb := WhitneyCayleyCoordinates.circle_to_upper_line s
    (z := (⟨y 0, y 1⟩ : Plane)) hc ((mem_lensChart_source hs y).mp hys)
  rw [lensChart_apply, h2]
  apply Prod.ext
  · apply Complex.ext
    · rfl
    · exact hb
  · rfl

theorem reference_normal_small {η : ℝ} {y : Standard}
    (hy : y ∈ whitneyDom 4 η) : ‖(⟨y 3, y 2⟩ : Plane)‖ < 2 * η := by
  have h2 : |y 2| < η := by simpa [coordN] using hy.2.2 2 (by omega)
  have h3 : |y 3| < η := by simpa [coordN] using hy.2.2 3 (by omega)
  calc
    ‖(⟨y 3, y 2⟩ : Plane)‖ ≤ |y 3| + |y 2| := Complex.norm_le_abs_re_add_abs_im _
    _ < 2 * η := by linarith

end Poincare4D.CoreReembedding.WhitneyStandardCoordinates
