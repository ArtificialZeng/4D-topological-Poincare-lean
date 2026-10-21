import RawBoundaryCoreFilling

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open Poincare4D.GlobalSelfPlumbing Poincare4D.ActualRawCorrectedTraceBridge unitInterval
namespace Poincare4D.FiniteRawBoundaryBasePath

/-! A concrete continuous path in the original finite punctured outside base,
from the base of any prescribed signed port to the literal outer rim. -/

def pathX {n : ℕ} (a : FiniteKinkPorts.Label n) : ℝ :=
  FiniteKinkPorts.centerReal a + 1 / 4

def segOne {n : ℕ} (a : FiniteKinkPorts.Label n) (t : I) : Plane :=
  (pathX a : ℂ) + Complex.ofReal (2 * (t : ℝ)) * Complex.I

def segTwo {n : ℕ} (a : FiniteKinkPorts.Label n) (t : I) : Plane :=
  (((1 - (t : ℝ)) * pathX a : ℝ) : ℂ) + 2 * Complex.I

def segThree {n : ℕ} (t : I) : Plane :=
  ((2 + (FiniteKinkPorts.outerRadius n - 2) * (t : ℝ) : ℝ) : ℂ) * Complex.I

theorem norm_pathX_le {n : ℕ} (a : FiniteKinkPorts.Label n) :
    |pathX a| ≤ 4 * (n : ℝ) + 5 / 4 := by
  have hc : |FiniteKinkPorts.centerReal a| ≤ 4 * (n : ℝ) + 1 := by
    have h := FiniteKinkPorts.norm_center_le a
    simpa [FiniteKinkPorts.center, Complex.norm_real] using h
  calc
    |pathX a| = |FiniteKinkPorts.centerReal a + 1 / 4| := rfl
    _ ≤ |FiniteKinkPorts.centerReal a| + |(1 / 4 : ℝ)| := abs_add_le _ _
    _ = |FiniteKinkPorts.centerReal a| + 1 / 4 := by norm_num
    _ ≤ 4 * (n : ℝ) + 5 / 4 := by linarith

theorem abs_x_sub_centerReal {n : ℕ} (a b : FiniteKinkPorts.Label n) :
    1 / 4 ≤ |pathX a - FiniteKinkPorts.centerReal b| := by
  by_cases h : b = a
  · subst b
    simp [pathX]
  · have hsep : 2 ≤ dist (FiniteKinkPorts.center a) (FiniteKinkPorts.center b) :=
      FiniteKinkPorts.center_separation a b (Ne.symm h)
    have hd : 2 ≤ |FiniteKinkPorts.centerReal a - FiniteKinkPorts.centerReal b| := by
      simpa [FiniteKinkPorts.center, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hsep
    have htri : |FiniteKinkPorts.centerReal a - FiniteKinkPorts.centerReal b| ≤
        |pathX a - FiniteKinkPorts.centerReal b| + 1 / 4 := by
      have hle := abs_add_le (pathX a - FiniteKinkPorts.centerReal b) (-(1 / 4) : ℝ)
      have he : (pathX a - FiniteKinkPorts.centerReal b) + (-(1 / 4) : ℝ) =
          FiniteKinkPorts.centerReal a - FiniteKinkPorts.centerReal b := by
        simp [pathX]
        ring
      have ha : |(-(1 / 4) : ℝ)| = (1 / 4 : ℝ) := by norm_num
      rw [he, ha] at hle
      exact hle
    linarith

theorem abs_re_center_le_dist {n : ℕ} (z : Plane) (b : FiniteKinkPorts.Label n) :
    |z.re - (FiniteKinkPorts.center b).re| ≤ dist z (FiniteKinkPorts.center b) := by
  have h := Complex.abs_re_le_norm (z - FiniteKinkPorts.center b)
  simpa [dist_eq_norm, Complex.sub_re] using h

theorem abs_im_center_le_dist {n : ℕ} (z : Plane) (b : FiniteKinkPorts.Label n) :
    |z.im - (FiniteKinkPorts.center b).im| ≤ dist z (FiniteKinkPorts.center b) := by
  have h := Complex.abs_im_le_norm (z - FiniteKinkPorts.center b)
  simpa [dist_eq_norm, Complex.sub_im] using h

theorem segOne_mem {n : ℕ} (a : FiniteKinkPorts.Label n) (t : I) :
    segOne a t ∈ FiniteKinkPorts.outsideBase n := by
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    have h2 : |2 * (t : ℝ)| = 2 * (t : ℝ) := by
      rw [abs_of_nonneg]
      linarith
    calc
      ‖segOne a t‖ ≤ ‖(pathX a : ℂ)‖ +
          ‖Complex.ofReal (2 * (t : ℝ)) * Complex.I‖ := norm_add_le _ _
      _ = |pathX a| + |2 * (t : ℝ)| := by
        simp [Complex.norm_real, Complex.norm_I]
      _ = |pathX a| + 2 * (t : ℝ) := by rw [h2]
      _ ≤ (4 * (n : ℝ) + 5 / 4) + 2 := by linarith [norm_pathX_le a, ht1]
      _ ≤ FiniteKinkPorts.outerRadius n := by
        dsimp [FiniteKinkPorts.outerRadius]
        linarith
  · intro hmem
    obtain ⟨b, hb⟩ := mem_iUnion.mp hmem
    have hre : (1 / 4 : ℝ) ≤ dist (segOne a t) (FiniteKinkPorts.center b) := by
      calc
        (1 / 4 : ℝ) ≤ |(segOne a t).re - (FiniteKinkPorts.center b).re| := by
          simpa [segOne, FiniteKinkPorts.center] using abs_x_sub_centerReal a b
        _ ≤ dist (segOne a t) (FiniteKinkPorts.center b) := abs_re_center_le_dist _ _
    exact not_lt_of_ge hre (mem_ball.mp hb)

theorem norm_segTwo_le {n : ℕ} (a : FiniteKinkPorts.Label n) (t : I) :
    ‖segTwo a t‖ ≤ FiniteKinkPorts.outerRadius n := by
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  have hfac : |1 - (t : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  calc
    ‖segTwo a t‖ ≤ ‖(((1 - (t : ℝ)) * pathX a : ℝ) : ℂ)‖ +
        ‖(2 : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |1 - (t : ℝ)| * |pathX a| + 2 := by
      simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one]
      norm_num
    _ ≤ 1 * |pathX a| + 2 := by
      have hx0 : 0 ≤ |pathX a| := abs_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hfac hx0]
    _ ≤ 4 * (n : ℝ) + 5 / 4 + 2 := by linarith [norm_pathX_le a]
    _ ≤ FiniteKinkPorts.outerRadius n := by
      dsimp [FiniteKinkPorts.outerRadius]
      linarith

theorem segTwo_mem {n : ℕ} (a : FiniteKinkPorts.Label n) (t : I) :
    segTwo a t ∈ FiniteKinkPorts.outsideBase n := by
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact norm_segTwo_le a t
  · intro hmem
    obtain ⟨b, hb⟩ := mem_iUnion.mp hmem
    have him : (2 : ℝ) ≤ |(segTwo a t).im - (FiniteKinkPorts.center b).im| := by
      have h2im : (segTwo a t).im = 2 := by simp [segTwo]
      have hcim : (FiniteKinkPorts.center b).im = 0 := by simp [FiniteKinkPorts.center]
      rw [h2im, hcim]
      norm_num
    have hdist : (2 : ℝ) ≤ dist (segTwo a t) (FiniteKinkPorts.center b) :=
      le_trans him (abs_im_center_le_dist _ _)
    have hquarter : portRadius ≤ dist (segTwo a t) (FiniteKinkPorts.center b) := by
      norm_num [portRadius]
      linarith
    exact not_lt_of_ge hquarter (mem_ball.mp hb)

theorem outerRadius_sub_two_nonneg (n : ℕ) :
    0 ≤ FiniteKinkPorts.outerRadius n - 2 := by
  dsimp [FiniteKinkPorts.outerRadius]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

theorem norm_segThree_le {n : ℕ} (t : I) :
    ‖segThree (n := n) t‖ ≤ FiniteKinkPorts.outerRadius n := by
  have hc0 := outerRadius_sub_two_nonneg n
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  have hcoef0 : 0 ≤ 2 + (FiniteKinkPorts.outerRadius n - 2) * (t : ℝ) := by
    have := mul_nonneg hc0 ht0
    linarith
  have hnorm : ‖segThree (n := n) t‖ =
      2 + (FiniteKinkPorts.outerRadius n - 2) * (t : ℝ) := by
    simp only [segThree, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_nonneg hcoef0]
  rw [hnorm]
  have hmul := mul_le_mul_of_nonneg_left ht1 hc0
  linarith

theorem segThree_mem {n : ℕ} (t : I) :
    segThree (n := n) t ∈ FiniteKinkPorts.outsideBase n := by
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact norm_segThree_le t
  · intro hmem
    obtain ⟨b, hb⟩ := mem_iUnion.mp hmem
    have hc0 := outerRadius_sub_two_nonneg n
    have him : (2 : ℝ) ≤ (segThree (n := n) t).im := by
      simp [segThree]
      have := mul_nonneg hc0 t.property.1
      linarith
    have hcim : (FiniteKinkPorts.center b).im = 0 := by simp [FiniteKinkPorts.center]
    have him' : (2 : ℝ) ≤
        |(segThree (n := n) t).im - (FiniteKinkPorts.center b).im| := by
      rw [hcim, sub_zero]
      exact le_trans him (le_abs_self _)
    have hdist : (2 : ℝ) ≤ dist (segThree (n := n) t) (FiniteKinkPorts.center b) :=
      le_trans him' (abs_im_center_le_dist _ _)
    have hquarter : portRadius ≤ dist (segThree (n := n) t) (FiniteKinkPorts.center b) := by
      norm_num [portRadius]
      linarith
    exact not_lt_of_ge hquarter (mem_ball.mp hb)

theorem continuous_segOne {n : ℕ} (a : FiniteKinkPorts.Label n) :
    Continuous (segOne a) := by
  unfold segOne
  fun_prop

theorem continuous_segTwo {n : ℕ} (a : FiniteKinkPorts.Label n) :
    Continuous (segTwo a) := by
  unfold segTwo
  fun_prop

theorem continuous_segThree {n : ℕ} :
    Continuous (segThree (n := n)) := by
  unfold segThree
  fun_prop

def startPoint {n : ℕ} (a : FiniteKinkPorts.Label n) : FiniteKinkPorts.Base n :=
  ⟨segOne a 0, segOne_mem a 0⟩

def cornerOne {n : ℕ} (a : FiniteKinkPorts.Label n) : FiniteKinkPorts.Base n :=
  ⟨segOne a 1, segOne_mem a 1⟩

def cornerTwo {n : ℕ} (a : FiniteKinkPorts.Label n) : FiniteKinkPorts.Base n :=
  ⟨segTwo a 1, segTwo_mem a 1⟩

def outerPoint (n : ℕ) : FiniteKinkPorts.Base n :=
  ⟨segThree 1, segThree_mem 1⟩

def segOnePath {n : ℕ} (a : FiniteKinkPorts.Label n) :
    Path (startPoint a) (cornerOne a) where
  toFun t := ⟨segOne a t, segOne_mem a t⟩
  continuous_toFun := Continuous.subtype_mk (continuous_segOne a) (segOne_mem a)
  source' := rfl
  target' := rfl

def segTwoPath {n : ℕ} (a : FiniteKinkPorts.Label n) :
    Path (cornerOne a) (cornerTwo a) where
  toFun t := ⟨segTwo a t, segTwo_mem a t⟩
  continuous_toFun := Continuous.subtype_mk (continuous_segTwo a) (segTwo_mem a)
  source' := by
    apply Subtype.ext
    simp [segTwo, segOne, cornerOne]
  target' := rfl

def segThreePath {n : ℕ} (a : FiniteKinkPorts.Label n) :
    Path (cornerTwo a) (outerPoint n) where
  toFun t := ⟨segThree t, segThree_mem t⟩
  continuous_toFun := Continuous.subtype_mk (continuous_segThree) (segThree_mem)
  source' := by
    apply Subtype.ext
    simp [segThree, segTwo, cornerTwo]
  target' := rfl

def basePath {n : ℕ} (a : FiniteKinkPorts.Label n) :
    Path (startPoint a) (outerPoint n) :=
  (segOnePath a).trans ((segTwoPath a).trans (segThreePath a))

theorem startPoint_eq_outsidePort {n : ℕ} (a : FiniteKinkPorts.Label n) :
    startPoint a =
      (FiniteKinkPorts.outsidePort (n := n) ⟨a, (portBase, normalBase)⟩).1 := by
  apply Subtype.ext
  show segOne a 0 = FiniteKinkPorts.center a + (portBase : Plane)
  simp [segOne, pathX, FiniteKinkPorts.center, portBase, portRadius]

theorem norm_outerPoint (n : ℕ) :
    ‖(outerPoint n : Plane)‖ = FiniteKinkPorts.outerRadius n := by
  have hR : 0 ≤ FiniteKinkPorts.outerRadius n :=
    le_of_lt (FiniteKinkPorts.outerRadius_pos n)
  change ‖segThree (n := n) 1‖ = FiniteKinkPorts.outerRadius n
  have hcoef : (2 + (FiniteKinkPorts.outerRadius n - 2) * ((1 : I) : ℝ) : ℝ) =
      FiniteKinkPorts.outerRadius n := by
    norm_num
  rw [segThree, hcoef, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hR]

theorem exists_base_path_to_outer {n : ℕ} (a : FiniteKinkPorts.Label n) :
    ∃ γ : C(I, FiniteKinkPorts.Base n),
      γ 0 = (FiniteKinkPorts.outsidePort ⟨a, (portBase, normalBase)⟩).1 ∧
      ‖(γ 1 : Plane)‖ = FiniteKinkPorts.outerRadius n := by
  let p : Path (startPoint a) (outerPoint n) := basePath a
  refine ⟨p.toContinuousMap, ?_, ?_⟩
  · change p 0 = (FiniteKinkPorts.outsidePort ⟨a, (portBase, normalBase)⟩).1
    rw [Path.source]
    exact startPoint_eq_outsidePort a
  · change ‖(p 1 : Plane)‖ = FiniteKinkPorts.outerRadius n
    rw [Path.target]
    exact norm_outerPoint n

end Poincare4D.FiniteRawBoundaryBasePath
