import H3YModelSpace

/-! # H3YModelSheets — Two-hit embedded 2-spheres `d, a`, tower, shadow, and zero-defect framing (MODEL)
Self-contained geometry on `ModelFour` used ONLY for the T2 B-active MODEL inhabitant
(`bActiveModelPackageR5F`). Exhibits:
- embedded 2-spheres `dStd, aStd : C(Sphere2, Standard)` matching `modelD, modelA` on `U2`
  and intersecting globally in EXACTLY TWO distinct points `(-1, 0, 0, 0)` and `(+1, 0, 0, 0)`;
- clean embedded arcs `dArc, aArc`, tower carrier `modelTowerCarrier`, `modelTargetFrame`,
  clean shadow annulus `modelShadow`, and `modelFramingRead` with `defect = 0` (`sub_self`). -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y
open Poincare4D.CompactTriadInterface (Sphere2)
open Poincare4D.CoreCassonTarget (OpenAttachingRegion)
open Poincare4D.ThreadingContract (OpenCollar)

theorem sphere2_sq (s : Sphere2) :
    (s.val 0) ^ 2 + (s.val 1) ^ 2 + (s.val 2) ^ 2 = 1 := by
  have h1 : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.property
  have h2 : ‖s.val‖ ^ 2 = ∑ i : Fin 3, ‖s.val i‖ ^ 2 := EuclideanSpace.norm_sq_eq s.val
  rw [h1, one_pow, Fin.sum_univ_three] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2.symm

def mkSphere2 (u v w : ℝ) (h : u ^ 2 + v ^ 2 + w ^ 2 = 1) : Sphere2 :=
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![u, v, w], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm ![u, v, w]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa [Real.norm_eq_abs, sq_abs] using h
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![u, v, w])]⟩

theorem mkSphere2_apply (u v w : ℝ) (h : u ^ 2 + v ^ 2 + w ^ 2 = 1) :
    (mkSphere2 u v w h).val 0 = u ∧ (mkSphere2 u v w h).val 1 = v ∧
    (mkSphere2 u v w h).val 2 = w := ⟨rfl, rfl, rfl⟩

def dStdFun (s : Sphere2) : Standard :=
  ![3 * s.val 0, 0, 3 * s.val 1, max 0 (1 - 2 * s.val 2)]

theorem continuous_dStdFun : Continuous dStdFun := by
  refine continuous_pi fun i => ?_
  have hc (k : Fin 3) : Continuous (fun s : Sphere2 => s.val k) :=
    (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
  fin_cases i
  · exact continuous_const.mul (hc 0)
  · exact continuous_const
  · exact continuous_const.mul (hc 1)
  · exact continuous_const.max (continuous_const.sub (continuous_const.mul (hc 2)))

def rhoA (w : ℝ) : ℝ :=
  if |w| ≤ 1 / 2 then 1 / Real.sqrt (1 - w ^ 2) else 2 / Real.sqrt 3

theorem rhoA_pos (w : ℝ) : 0 < rhoA w := by
  unfold rhoA; split_ifs with hw
  · have h1 : w ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2; linarith
    exact div_pos one_pos (Real.sqrt_pos.mpr (by linarith))
  · exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

theorem continuous_rhoA : Continuous rhoA := by
  have h1 : Continuous (fun w : ℝ => 1 / Real.sqrt (max (1 / 4 : ℝ) (1 - w ^ 2))) :=
    continuous_const.div (Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub (continuous_id.pow 2))))
      (fun w => (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).ne')
  have hEq : rhoA = fun w : ℝ =>
      if |w| ≤ 1 / 2 then 1 / Real.sqrt (max (1 / 4 : ℝ) (1 - w ^ 2)) else 2 / Real.sqrt 3 := by
    ext w; unfold rhoA; split_ifs with hw
    · have hsq : w ^ 2 ≤ 1 / 4 := by
        have := sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2; linarith
      rw [max_eq_right (by linarith : (1 / 4 : ℝ) ≤ 1 - w ^ 2)]
    · rfl
  rw [hEq]
  apply Continuous.if_le h1 continuous_const continuous_abs continuous_const
  intro w hw
  have hsq : w ^ 2 = 1 / 4 := by
    have := congrArg (· ^ 2) hw; rw [sq_abs] at this; linarith
  rw [hsq, max_eq_right (by norm_num : (1 / 4 : ℝ) ≤ 1 - 1 / 4)]
  have h34 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num [h34]

def aStdFun (s : Sphere2) : Standard :=
  ![rhoA (s.val 2) * s.val 0, rhoA (s.val 2) * s.val 1, 0, s.val 2]

theorem continuous_aStdFun : Continuous aStdFun := by
  refine continuous_pi fun i => ?_
  have hc (k : Fin 3) : Continuous (fun s : Sphere2 => s.val k) :=
    (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
  fin_cases i
  · exact (continuous_rhoA.comp (hc 2)).mul (hc 0)
  · exact (continuous_rhoA.comp (hc 2)).mul (hc 1)
  · exact continuous_const
  · exact hc 2

def dStd : C(Sphere2, Standard) := ⟨dStdFun, continuous_dStdFun⟩
def aStd : C(Sphere2, Standard) := ⟨aStdFun, continuous_aStdFun⟩

theorem mem_modelD_iff (x : Standard) : x ∈ modelD ↔ x 1 = 0 ∧ x 3 = 0 := by
  simp only [modelD, ReferenceWhitneyIsotopy.whitneyA, ReferenceWhitneyIsotopy.coordN]; constructor
  · rintro ⟨h1, h3⟩; exact ⟨h1, by simpa using h3 3 le_rfl⟩
  · rintro ⟨h1, h3⟩; refine ⟨h1, fun j hj1 => ?_⟩
    split_ifs with h4
    · have hj3 : j = 3 := by omega
      subst hj3; exact h3
    · rfl

theorem mem_modelA_iff (x : Standard) : x ∈ modelA ↔ x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0 := by
  simp only [modelA, ReferenceWhitneyIsotopy.whitneyB, ReferenceWhitneyIsotopy.coordN]; constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa using h2 2 le_rfl le_rfl⟩
  · rintro ⟨h1, h2⟩; refine ⟨h1, fun j hj1 hj2 => ?_⟩
    have hj : j = 2 := by omega
    subst hj; simpa using h2

theorem dStd_mem_U2_iff {x : Standard} (hx : x ∈ U2) :
    x ∈ range dStd ↔ x ∈ modelD := by
  rcases hx with ⟨h0, h1, h2, h3⟩
  rw [mem_modelD_iff]; constructor
  · rintro ⟨s, rfl⟩
    have hs := sphere2_sq s
    have hu : |3 * s.val 0| < 2 := h0
    have hv : |3 * s.val 1| < 3 / 8 := h2
    have hw3 : |max (0 : ℝ) (1 - 2 * s.val 2)| < 3 / 8 := h3
    have hu2 : (s.val 0) ^ 2 < 4 / 9 := by
      have := sq_lt_sq' (abs_lt.mp hu).1 (abs_lt.mp hu).2; nlinarith
    have hv2 : (s.val 1) ^ 2 < 1 / 64 := by
      have := sq_lt_sq' (abs_lt.mp hv).1 (abs_lt.mp hv).2; nlinarith
    have hw2 : (1 / 2 : ℝ) ^ 2 < (s.val 2) ^ 2 := by nlinarith
    have hw_gt : 1 / 2 < s.val 2 := by
      by_contra hle; push_neg at hle
      have hneg : s.val 2 < -1 / 2 := by nlinarith
      have hmx : max (0 : ℝ) (1 - 2 * s.val 2) > 2 := lt_max_of_lt_right (by linarith)
      linarith [(abs_lt.mp hw3).2]
    exact ⟨rfl, max_eq_left (by linarith)⟩
  · rintro ⟨hx1, hx3⟩
    have hu2 : (x 0 / 3) ^ 2 < 4 / 9 := by
      have := sq_lt_sq' (abs_lt.mp h0).1 (abs_lt.mp h0).2; nlinarith
    have hv2 : (x 2 / 3) ^ 2 < 1 / 64 := by
      have := sq_lt_sq' (abs_lt.mp h2).1 (abs_lt.mp h2).2; nlinarith
    have hrem : 1 / 4 < 1 - (x 0 / 3) ^ 2 - (x 2 / 3) ^ 2 := by linarith
    let w := Real.sqrt (1 - (x 0 / 3) ^ 2 - (x 2 / 3) ^ 2)
    have hwsq : w ^ 2 = 1 - (x 0 / 3) ^ 2 - (x 2 / 3) ^ 2 := Real.sq_sqrt (by linarith)
    have hw_gt : 1 / 2 < w := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) hrem
    refine ⟨mkSphere2 (x 0 / 3) (x 2 / 3) w (by linarith), ?_⟩
    ext i; fin_cases i
    · change 3 * (x 0 / 3) = x 0; ring
    · exact hx1.symm
    · change 3 * (x 2 / 3) = x 2; ring
    · change max (0 : ℝ) (1 - 2 * w) = x 3; rw [hx3, max_eq_left (by linarith)]

theorem aStd_mem_U2_iff {x : Standard} (hx : x ∈ U2) :
    x ∈ range aStd ↔ x ∈ modelA := by
  rcases hx with ⟨h0, h1, h2, h3⟩
  rw [mem_modelA_iff]; constructor
  · rintro ⟨s, rfl⟩
    have hs := sphere2_sq s
    have hw : |s.val 2| ≤ 1 / 2 := by change |s.val 2| < 3 / 8 at h3; linarith
    have h1w : 0 < 1 - (s.val 2) ^ 2 := by
      have := sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2; linarith
    have hrho : rhoA (s.val 2) = 1 / Real.sqrt (1 - (s.val 2) ^ 2) := if_pos hw
    refine ⟨?_, rfl⟩
    change (rhoA (s.val 2) * s.val 0) ^ 2 + (rhoA (s.val 2) * s.val 1) ^ 2 = 1
    rw [hrho]
    have hsq := Real.sq_sqrt h1w.le
    field_simp [(Real.sqrt_pos.mpr h1w).ne']
    nlinarith
  · rintro ⟨hcirc, hx2⟩
    have hw : |x 3| ≤ 1 / 2 := by linarith
    have h1w : 0 < 1 - (x 3) ^ 2 := by
      have := sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2; linarith
    let r := Real.sqrt (1 - (x 3) ^ 2)
    have hrsq : r ^ 2 = 1 - (x 3) ^ 2 := Real.sq_sqrt h1w.le
    have hrpos : 0 < r := Real.sqrt_pos.mpr h1w
    refine ⟨mkSphere2 (r * x 0) (r * x 1) (x 3) (by nlinarith), ?_⟩
    have hrho : rhoA (x 3) = 1 / r := if_pos hw
    ext i; fin_cases i
    · change rhoA (x 3) * (r * x 0) = x 0; rw [hrho]; field_simp [hrpos.ne']
    · change rhoA (x 3) * (r * x 1) = x 1; rw [hrho]; field_simp [hrpos.ne']
    · exact hx2.symm
    · rfl

/-! ## Exact global two-hit classification (`(-1, 0, 0, 0)` and `(+1, 0, 0, 0)`) -/

def wHit : ℝ := Real.sqrt (8 / 9)

theorem wHit_sq : wHit ^ 2 = 8 / 9 := Real.sq_sqrt (by norm_num)
theorem wHit_gt_half : 1 / 2 < wHit := by
  rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

def dHit1 : Sphere2 := mkSphere2 (-1 / 3) 0 wHit (by rw [wHit_sq]; norm_num)
def dHit2 : Sphere2 := mkSphere2 (1 / 3) 0 wHit (by rw [wHit_sq]; norm_num)
def aHit1 : Sphere2 := mkSphere2 (-1) 0 0 (by norm_num)
def aHit2 : Sphere2 := mkSphere2 1 0 0 (by norm_num)

theorem dStd_aStd_hit1 : dStd dHit1 = aStd aHit1 := by
  ext i; fin_cases i
  · change 3 * (-1 / 3 : ℝ) = rhoA 0 * (-1); simp [rhoA]; norm_num
  · change (0 : ℝ) = rhoA 0 * 0; simp
  · change 3 * (0 : ℝ) = 0; ring
  · change max (0 : ℝ) (1 - 2 * wHit) = 0; exact max_eq_left (by linarith [wHit_gt_half])

theorem dStd_aStd_hit2 : dStd dHit2 = aStd aHit2 := by
  ext i; fin_cases i
  · change 3 * (1 / 3 : ℝ) = rhoA 0 * 1; simp [rhoA]
  · change (0 : ℝ) = rhoA 0 * 0; simp
  · change 3 * (0 : ℝ) = 0; ring
  · change max (0 : ℝ) (1 - 2 * wHit) = 0; exact max_eq_left (by linarith [wHit_gt_half])

theorem dStd_eq_aStd_iff (s1 s2 : Sphere2) :
    dStd s1 = aStd s2 ↔ (s1 = dHit1 ∧ s2 = aHit1) ∨ (s1 = dHit2 ∧ s2 = aHit2) := by
  constructor
  · intro heq
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    have h2 := congrFun heq 2; have h3 := congrFun heq 3
    change 3 * s1.val 0 = rhoA (s2.val 2) * s2.val 0 at h0
    change (0 : ℝ) = rhoA (s2.val 2) * s2.val 1 at h1
    change 3 * s1.val 1 = 0 at h2
    change max (0 : ℝ) (1 - 2 * s1.val 2) = s2.val 2 at h3
    have hv1 : s1.val 1 = 0 := by linarith
    have hv2 : s2.val 1 = 0 := by
      rcases mul_eq_zero.mp h1.symm with hr | hv
      · exact ((rhoA_pos _).ne' hr).elim
      · exact hv
    have hs1 := sphere2_sq s1; have hs2 := sphere2_sq s2
    have hw2_nn : 0 ≤ s2.val 2 := h3 ▸ le_max_left _ _
    have hw2_zero : s2.val 2 = 0 := by
      by_contra hne
      have hw2_pos : 0 < s2.val 2 := lt_of_le_of_ne hw2_nn (Ne.symm hne)
      have h12 : 1 - 2 * s1.val 2 = s2.val 2 := by
        by_contra hne2
        have hle : 1 - 2 * s1.val 2 ≤ 0 := by
          by_contra hgt; push_neg at hgt; rw [max_eq_right hgt.le] at h3; exact hne2 h3
        rw [max_eq_left hle] at h3; linarith
      have hu1_sq : (3 * s1.val 0) ^ 2 > 1 := by
        have hw1_lt : s1.val 2 < 1 / 2 := by linarith
        have hw1_ge : 0 ≤ s1.val 2 := by
          have : s2.val 2 ≤ 1 := by nlinarith
          linarith
        nlinarith
      by_cases hhalf : |s2.val 2| ≤ 1 / 2
      · have hrho : rhoA (s2.val 2) = 1 / Real.sqrt (1 - (s2.val 2) ^ 2) := if_pos hhalf
        have h1w : 0 < 1 - (s2.val 2) ^ 2 := by
          have := sq_le_sq' (abs_le.mp hhalf).1 (abs_le.mp hhalf).2; linarith
        have hx0_sq : (rhoA (s2.val 2) * s2.val 0) ^ 2 = 1 := by
          rw [hrho]; field_simp [(Real.sqrt_pos.mpr h1w).ne']
          rw [Real.sq_sqrt h1w.le]; nlinarith
        nlinarith [congrArg (· ^ 2) h0]
      · have hrho : rhoA (s2.val 2) = 2 / Real.sqrt 3 := if_neg hhalf
        have hw2_gt : 1 / 2 < s2.val 2 := by rw [abs_of_nonneg hw2_nn] at hhalf; linarith
        have hx0_sq : (rhoA (s2.val 2) * s2.val 0) ^ 2 < 1 := by
          rw [hrho, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          nlinarith
        nlinarith [congrArg (· ^ 2) h0]
    have hrho0 : rhoA (s2.val 2) = 1 := by rw [hw2_zero]; simp [rhoA]
    have hw1_ge : 1 / 2 ≤ s1.val 2 := by
      have : max (0 : ℝ) (1 - 2 * s1.val 2) = 0 := h3.trans hw2_zero
      linarith [le_max_right (0 : ℝ) (1 - 2 * s1.val 2)]
    have hu2_sq : (s2.val 0) ^ 2 = 1 := by nlinarith
    have mkEq : ∀ (a b : Sphere2), a.val 0 = b.val 0 → a.val 1 = b.val 1 → a.val 2 = b.val 2 → a = b :=
      fun a b e0 e1 e2 => Subtype.ext (by ext k; fin_cases k <;> assumption)
    have hfin (u2 : ℝ) (hu2 : s2.val 0 = u2) (hu2sq : u2 ^ 2 = 1) :
        s1.val 0 = u2 / 3 ∧ s1.val 2 = wHit := by
      have hu1 : s1.val 0 = u2 / 3 := by rw [hrho0, hu2] at h0; linarith
      have hw1 : s1.val 2 = wHit := by
        have hsq : (s1.val 2) ^ 2 = wHit ^ 2 := by
          rw [hu1, hv1] at hs1; rw [wHit_sq]; linear_combination hs1 - (1 / 9 : ℝ) * hu2sq
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact h
        · linarith [wHit_gt_half]
      exact ⟨hu1, hw1⟩
    rcases sq_eq_one_iff.mp hu2_sq with hu2 | hu2
    · obtain ⟨hu1, hw1⟩ := hfin 1 hu2 (by norm_num)
      exact Or.inr ⟨mkEq s1 dHit2 hu1 hv1 hw1, mkEq s2 aHit2 hu2 hv2 hw2_zero⟩
    · obtain ⟨hu1, hw1⟩ := hfin (-1) hu2 (by norm_num)
      exact Or.inl ⟨mkEq s1 dHit1 hu1 hv1 hw1, mkEq s2 aHit1 hu2 hv2 hw2_zero⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact dStd_aStd_hit1
    · exact dStd_aStd_hit2

/-! ## Clean embedded arcs `dArc, aArc` (defined in `H3YModelTower`) -/

#print axioms dStd_mem_U2_iff
#print axioms aStd_mem_U2_iff
#print axioms dStd_eq_aStd_iff
end Poincare4D.H3Y.Model
