import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A6_S2xS2CollarModel5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedNeckWitness5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeAlgebra5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapCoordinates5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A6 Non-Vacuity Module 2 — Concrete `Step3PreparedNeckInput5D` on `S² × S²`

Constructs the explicit prepared disc and Clifford sphere family on `(S² × S², collar_A6, S_big_A6)`:
1. `discCInf_A6 : CInfFramedDisc (collar_A6.b_int ())` — embedded inner Whitney disc
   `psiS2xS2_A6 ∘ whitneyInnerParam`, with zero double points and bijective derivative everywhere.
2. `L_base_A6 : AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅` — pure `f₁`-superellipsoid
   Clifford torus inside `psiS2xS2_A6 '' thinBox (1/4096) ⊆ collar_A6.φ () '' whitneyModelBigCollar`,
   avoiding `whitneyModelOuterCollar` and `belt_A6.core`, intersecting `att_A6.core` **EXACTLY** at
   the two poles `w = (0, 0, ±1)` (independent of the normal coordinate `v`), globally injective on
   `SphereS2 × closedBall 0 2`, with bijective derivative everywhere and exact gnomonic formula
   near both poles.
3. For every `δ > 0` and `r_L ∈ (0, 1]`, `L_of_params_A6 hδ hrL hrL_le` (reparametrized by
   `sphereLatStretch δ⁻¹` and frame-scaled by `r_L`) together with its cone nullhomotopy
   `H_L_of_params_A6` builds a complete inhabitant
   `mkPreparedInput_A6 hδ hrL hrL_le : Step3PreparedNeckInput5D orientS2xS2_A6 collar_A6 S_big_A6`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

section PreparedInputA6

private local instance instChartedSpaceS2xS2_A6_Prepared : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
private local instance instIsManifoldS2xS2_A6_Prepared : IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7

/-! ## Section 1 — Embedded Inner Whitney Disc `discCInf_A6` -/

lemma collar_A6_KW_eq :
    collar_A6.K_W =
      (Set.range belt_A6.core ∪ Set.range att_A6.core) ∪
      (psiS2xS2_A6 '' whitneyModelOuterOpen) := by
  ext m
  simp only [SmoothOuterCollarSystem.K_W, mem_union, mem_iUnion]
  constructor
  · rintro (⟨i, hi⟩ | ⟨_, hm⟩)
    · cases i with
      | inl u => exact Or.inl (Or.inl hi)
      | inr u => exact Or.inl (Or.inr hi)
    · exact Or.inr hm
  · rintro ((hB | hA) | hO)
    · exact Or.inl ⟨Sum.inl (), hB⟩
    · exact Or.inl ⟨Sum.inr (), hA⟩
    · exact Or.inr ⟨(), hO⟩

private lemma whitneyInnerParam_sharp_bounds_A6 (p : StandardHandle) :
    |(whitneyInnerParam p) 0| < 2 ∧ |(whitneyInnerParam p) 1| < 4 ∧
      (whitneyInnerParam p) 2 ^ 2 + (whitneyInnerParam p) 3 ^ 2 < 4 := by
  have hu : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have hv : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
  have hu0 : |(p.1.1 : Euc 2) 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p.1.1 (0 : Fin 2)).trans hu
  have hu1 : |(p.1.1 : Euc 2) 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p.1.1 (1 : Fin 2)).trans hu
  have hv_sq : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 ≤ 1 := by
    have h := EuclideanSpace.norm_sq_eq p.2.1
    rw [Fin.sum_univ_two] at h; simp only [Real.norm_eq_abs, sq_abs] at h
    nlinarith [norm_nonneg p.2.1]
  refine ⟨?_, ?_, ?_⟩
  · change |(1 / 8 : ℝ) * p.1.1 0| < 2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  · change |3 / 2 + (1 / 8 : ℝ) * p.1.1 1| < 4
    have h1 := abs_le.mp hu1
    rw [abs_lt]; constructor <;> linarith
  · change p.2.1 0 ^ 2 + p.2.1 1 ^ 2 < 4; linarith

private lemma whitneyInnerParam_disjoint_KW_A6 :
    Disjoint (Set.range (fun p : StandardHandle => psiS2xS2_A6 (whitneyInnerParam p))) collar_A6.K_W := by
  rw [collar_A6_KW_eq, Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ((hB | hA) | ⟨z, hzO, hEq⟩)
  · have h1 := ((psi_mem_belt_A6_iff _).mp hB).1
    change (3 / 2 : ℝ) + (1 / 8 : ℝ) * p.1.1 1 = 1 at h1
    have hu1 : |(p.1.1 : Euc 2) 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p.1.1 (1 : Fin 2)).trans
        (mem_closedBall_zero_iff.mp p.1.2)
    linarith [(abs_le.mp hu1).1]
  · have hb := whitneyInnerParam_sharp_bounds_A6 p
    have h1 := ((psi_mem_att_A6_in_box_iff hb.1 hb.2.1 hb.2.2).mp hA).1
    change (3 / 2 : ℝ) + (1 / 8 : ℝ) * p.1.1 1 = 2 - 2 * ((1 / 8 : ℝ) * p.1.1 0) ^ 2 at h1
    have hu0 : |(p.1.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p.1.1 (0 : Fin 2)).trans
        (mem_closedBall_zero_iff.mp p.1.2)
    have hu1 : |(p.1.1 : Euc 2) 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p.1.1 (1 : Fin 2)).trans
        (mem_closedBall_zero_iff.mp p.1.2)
    have hsq : (p.1.1 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p.1.1 0)]
    linarith [(abs_le.mp hu1).2]
  · have hzEq : z = whitneyInnerParam p := psiS2xS2_A6_injective hEq
    rw [hzEq] at hzO
    have hr := hzO.2
    change (1 / 8 : ℝ) ^ 2 < ((1 / 8 : ℝ) * p.1.1 0) ^ 2 + ((3 / 2 + (1 / 8 : ℝ) * p.1.1 1) - 3 / 2) ^ 2 at hr
    have hu_sq : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 ≤ 1 := by
      have h := EuclideanSpace.norm_sq_eq p.1.1
      rw [Fin.sum_univ_two] at h; simp only [Real.norm_eq_abs, sq_abs] at h
      nlinarith [norm_nonneg p.1.1, mem_closedBall_zero_iff.mp p.1.2]
    nlinarith

/-- Embedded smooth inner Whitney disc `discCInf_A6 : CInfFramedDisc (collar_A6.b_int ())`. -/
def discCInf_A6 : CInfFramedDisc (collar_A6.b_int ()) where
  framing := ⟨fun p => psiS2xS2_A6 (whitneyInnerParam p),
    psiS2xS2_A6_contMDiff.continuous.comp continuous_whitneyInnerParam⟩
  agrees_boundary := fun _ => rfl
  disjoint_K := whitneyInnerParam_disjoint_KW_A6
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    whitneyInnerParam_injective (psiS2xS2_A6_injective h)⟩
  extMap := psiS2xS2_A6 ∘ whitneyInnerExt
  contMDiff_extMap := psiS2xS2_A6_contMDiff.comp contDiff_whitneyInnerExt.contMDiff
  extMap_eq := fun p => congrArg psiS2xS2_A6 (whitneyInnerExt_handle p)

lemma discCInf_A6_framing_inj : Function.Injective discCInf_A6.framing := fun _ _ h =>
  whitneyInnerParam_injective (psiS2xS2_A6_injective h)

lemma discCInf_A6_core_eq (u : ClosedD2) :
    discCInf_A6.core u = psiS2xS2_A6 (whitneyInnerCoreEuc4 u.1) := by
  change psiS2xS2_A6 (whitneyInnerParam (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
  rw [← whitneyInnerExt_handle, ← whitneyInnerExt_core]
  rfl

lemma discCInf_A6_coreMap_eq (u : Euc 2) :
    discCoreMap4D discCInf_A6 u = psiS2xS2_A6 (whitneyInnerCoreEuc4 u) :=
  congrArg psiS2xS2_A6 (whitneyInnerExt_core u)

lemma discCInf_A6_core_inj : Function.Injective discCInf_A6.core := fun _ _ h =>
  (Prod.mk.inj (discCInf_A6_framing_inj h)).1

lemma discCInf_A6_bij (q : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (discCInf_A6.extMap (handleToEuc4 q)) ∘ discCInf_A6.extMap)
        (handleToEuc4 q)) := by
  let z := handleToEuc4 q
  let y := whitneyInnerExt z
  let ec := chartAt Euc4 (psiS2xS2_A6 y)
  have hcomp : ec ∘ discCInf_A6.extMap = (ec ∘ psiS2xS2_A6) ∘ whitneyInnerExt := rfl
  have hd_psi : DifferentiableAt ℝ (ec ∘ psiS2xS2_A6) y := by
    have hec := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (psiS2xS2_A6 y)
    have hmd := ((contMDiffOn_of_mem_maximalAtlas hec).contMDiffAt
      (ec.open_source.mem_nhds (mem_chart_source Euc4 _))).comp y psiS2xS2_A6_contMDiff.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
  have hd_ext : DifferentiableAt ℝ whitneyInnerExt z :=
    contDiff_whitneyInnerExt.differentiable (by simp) z
  change Function.Bijective (fderiv ℝ (ec ∘ discCInf_A6.extMap) z)
  rw [hcomp, fderiv_comp z hd_psi hd_ext]
  exact (psiS2xS2_A6_bijective_fderiv y).comp (bijective_fderiv_whitneyInnerExt z)

lemma discCInf_A6_int_disj :
    Disjoint (discCInf_A6.framing '' handleInterior) (Set.range (collar_A6.b_int ()).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
  have hpq : p = q.1 := whitneyInnerParam_injective (psiS2xS2_A6_injective hq.symm)
  have hlt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp.1
  have heq : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [hpq] at hlt; linarith

lemma discCInf_A6_avoid_big (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 63 / 64) :
    discCInf_A6.core u ∉ S_big_A6.ObsAll := by
  rintro (hSph | hCol)
  · rcases mem_iUnion.mp hSph with ⟨i, hi⟩
    rw [S_big_A6_sph] at hi
    have hK : discCInf_A6.core u ∈ collar_A6.K_W := Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
    exact Set.disjoint_left.mp discCInf_A6.disjoint_K (discCInf_A6.range_core_subset ⟨u, rfl⟩) hK
  · rcases mem_iUnion.mp hCol with ⟨_, hmem⟩
    rw [S_big_A6_colCore] at hmem
    rcases hmem with ⟨x, hxBig, hxEq⟩
    rw [discCInf_A6_core_eq] at hxEq
    have hx_eq : x = whitneyInnerCoreEuc4 u.1 := psiS2xS2_A6_injective hxEq
    rw [hx_eq] at hxBig
    have hrad := hxBig.2
    change (127 / 1024 : ℝ) ^ 2 ≤ ((1 / 8 : ℝ) * u.1 0) ^ 2 + ((3 / 2 + (1 / 8 : ℝ) * u.1 1) - 3 / 2) ^ 2 at hrad
    have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 = ‖(u : Euc 2)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (u : Euc 2)]

/-! ## Section 2 — Pure `f₁`-Superellipsoid Clifford Torus `L_base_A6` -/

def η_L_A6 : ℝ := 1 / 4096

def R_L_A6 : ℝ := 1 + η_L_A6 / 2

def f1_L_A6 (b : ℝ) : ℝ := (11 / 16 + η_L_A6 / 2) * b + (5 / 16) * b ^ 2

def f1Deriv_L_A6 (b : ℝ) : ℝ := (11 / 16 + η_L_A6 / 2) + (5 / 8) * b

lemma η_L_A6_val : η_L_A6 = 1 / 4096 := rfl
lemma R_L_A6_pos : 0 < R_L_A6 := by unfold R_L_A6 η_L_A6; norm_num

lemma hasDerivAt_f1_L_A6 (b : ℝ) : HasDerivAt f1_L_A6 (f1Deriv_L_A6 b) b := by
  have h1 := ((hasDerivAt_id b).const_mul (11 / 16 + η_L_A6 / 2)).add
    ((hasDerivAt_pow 2 b).const_mul (5 / 16 : ℝ))
  have hfn : f1_L_A6 = (fun y => (11 / 16 + η_L_A6 / 2) * id y) + fun y => (5 / 16 : ℝ) * y ^ 2 := by
    funext y; simp [f1_L_A6]
  rw [hfn]
  convert h1 using 1
  unfold f1Deriv_L_A6; ring

lemma f1Deriv_L_A6_pos {b : ℝ} (hb : -1 ≤ b) : 1 / 16 ≤ f1Deriv_L_A6 b := by
  unfold f1Deriv_L_A6 η_L_A6; linarith

lemma f1_L_A6_strictMonoOn : StrictMonoOn f1_L_A6 (Set.Icc (-1 : ℝ) 1) := by
  intro a ha b hb hab
  have hdiff : f1_L_A6 b - f1_L_A6 a = (b - a) * ((11 / 16 + η_L_A6 / 2) + (5 / 16) * (a + b)) := by
    unfold f1_L_A6; ring
  have hfac : 0 < (11 / 16 + η_L_A6 / 2) + (5 / 16) * (a + b) := by
    unfold η_L_A6; linarith [ha.1, hb.1]
  nlinarith

lemma f1_L_A6_mul_self_ge {b : ℝ} (hb : -1 ≤ b) : (3 / 8 : ℝ) * b ^ 2 ≤ b * f1_L_A6 b := by
  have h : b * f1_L_A6 b = b ^ 2 * ((11 / 16 + η_L_A6 / 2) + (5 / 16) * b) := by
    unfold f1_L_A6; ring
  rw [h]
  have hfac : 3 / 8 ≤ (11 / 16 + η_L_A6 / 2) + (5 / 16) * b := by unfold η_L_A6; linarith
  nlinarith [sq_nonneg b]

lemma f1_L_A6_eq_zero_iff {b : ℝ} (hb : -1 ≤ b) : f1_L_A6 b = 0 ↔ b = 0 := by
  constructor
  · intro h0
    have hfac : f1_L_A6 b = b * ((11 / 16 + η_L_A6 / 2) + (5 / 16) * b) := by unfold f1_L_A6; ring
    rw [hfac] at h0
    have hpos : (11 / 16 + η_L_A6 / 2) + (5 / 16) * b ≠ 0 := by unfold η_L_A6; linarith
    exact (mul_eq_zero.mp h0).resolve_right hpos
  · intro h0; rw [h0]; unfold f1_L_A6; ring

private lemma exists_m_L_A6 :
    ∃ m : ℕ, 2 ≤ m ∧ (1 / (1 + (3 / 4 : ℝ) * η_L_A6)) ^ m < η_L_A6 / 8 := by
  have hq0 : (0 : ℝ) ≤ 1 / (1 + (3 / 4 : ℝ) * η_L_A6) := by unfold η_L_A6; norm_num
  have hq1 : 1 / (1 + (3 / 4 : ℝ) * η_L_A6) < 1 := by unfold η_L_A6; norm_num
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < η_L_A6 / 8 by unfold η_L_A6; norm_num) hq1
  refine ⟨max k 2, le_max_right _ _, lt_of_le_of_lt ?_ hk⟩
  exact pow_le_pow_of_le_one hq0 hq1.le (le_max_left _ _)

/-- Superellipsoid exponent `m_L_A6 ≥ 2` giving strict disjointness from `whitneyModelOuterCollar`. -/
def m_L_A6 : ℕ := exists_m_L_A6.choose

lemma m_L_A6_ge_two : 2 ≤ m_L_A6 := exists_m_L_A6.choose_spec.1

lemma m_L_A6_pow_lt : (1 / (1 + (3 / 4 : ℝ) * η_L_A6)) ^ m_L_A6 < η_L_A6 / 8 :=
  exists_m_L_A6.choose_spec.2

/-- Radial superellipsoid gauge `D(w) = ((w₀² + w₂²)^m + (w₁²)^m)^(1/(2m))`. -/
def D_L_A6 (w : Euc 3) : ℝ :=
  ((w 0 ^ 2 + w 2 ^ 2) ^ m_L_A6 + (w 1 ^ 2) ^ m_L_A6) ^ (1 / (2 * (m_L_A6 : ℝ)))

lemma D_L_A6_inner_pos {w : Euc 3} (hw : w ≠ 0) :
    0 < (w 0 ^ 2 + w 2 ^ 2) ^ m_L_A6 + (w 1 ^ 2) ^ m_L_A6 := by
  have hnorm : 0 < w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq w
    rw [Fin.sum_univ_three] at h; simp only [Real.norm_eq_abs, sq_abs] at h
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hw)]
  by_cases h1 : w 1 = 0
  · have h02 : 0 < w 0 ^ 2 + w 2 ^ 2 := by nlinarith
    have hpow : 0 < (w 0 ^ 2 + w 2 ^ 2) ^ m_L_A6 := pow_pos h02 _
    have hnn : 0 ≤ (w 1 ^ 2) ^ m_L_A6 := by positivity
    linarith
  · have hpow : 0 < (w 1 ^ 2) ^ m_L_A6 := pow_pos (sq_pos_of_ne_zero h1) _
    have hnn : 0 ≤ (w 0 ^ 2 + w 2 ^ 2) ^ m_L_A6 := by positivity
    linarith

lemma D_L_A6_pos {w : Euc 3} (hw : w ≠ 0) : 0 < D_L_A6 w :=
  Real.rpow_pos_of_pos (D_L_A6_inner_pos hw) _

lemma D_L_A6_eq_ident {w : Euc 3} (hw : w ≠ 0) :
    ((w 0 / D_L_A6 w) ^ 2 + (w 2 / D_L_A6 w) ^ 2) ^ m_L_A6 +
      ((w 1 / D_L_A6 w) ^ 2) ^ m_L_A6 = 1 := by
  have hD : 0 < D_L_A6 w := D_L_A6_pos hw
  have hI : 0 < (w 0 ^ 2 + w 2 ^ 2) ^ m_L_A6 + (w 1 ^ 2) ^ m_L_A6 := D_L_A6_inner_pos hw
  have hm : (m_L_A6 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := m_L_A6_ge_two; omega)
  have hD2m : (D_L_A6 w ^ 2) ^ m_L_A6 = (w 0 ^ 2 + w 2 ^ 2) ^ m_L_A6 + (w 1 ^ 2) ^ m_L_A6 := by
    rw [← pow_mul, ← Real.rpow_natCast (D_L_A6 w), D_L_A6, ← Real.rpow_mul hI.le]
    have hexp : 1 / (2 * (m_L_A6 : ℝ)) * ((2 * m_L_A6 : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [hm]
    rw [hexp, Real.rpow_one]
  have h1 : (w 0 / D_L_A6 w) ^ 2 + (w 2 / D_L_A6 w) ^ 2 = (w 0 ^ 2 + w 2 ^ 2) / D_L_A6 w ^ 2 := by
    field_simp [hD.ne']
  have h2 : (w 1 / D_L_A6 w) ^ 2 = w 1 ^ 2 / D_L_A6 w ^ 2 := div_pow _ _ 2
  rw [h1, h2, div_pow, div_pow, ← add_div, hD2m, div_self hI.ne']

lemma D_L_A6_ac_sq_le_one {w : Euc 3} (hw : w ≠ 0) :
    (w 0 / D_L_A6 w) ^ 2 + (w 2 / D_L_A6 w) ^ 2 ≤ 1 := by
  have hid := D_L_A6_eq_ident hw
  have hle : ((w 0 / D_L_A6 w) ^ 2 + (w 2 / D_L_A6 w) ^ 2) ^ m_L_A6 ≤ 1 := by
    have hnn : 0 ≤ ((w 1 / D_L_A6 w) ^ 2) ^ m_L_A6 := by positivity
    linarith
  by_contra hgt; push Not at hgt
  have hm1 : 1 ≤ m_L_A6 := by have := m_L_A6_ge_two; omega
  have : 1 < ((w 0 / D_L_A6 w) ^ 2 + (w 2 / D_L_A6 w) ^ 2) ^ m_L_A6 := one_lt_pow₀ hgt (by omega)
  linarith

lemma D_L_A6_abs_b_le_one {w : Euc 3} (hw : w ≠ 0) : |w 1 / D_L_A6 w| ≤ 1 := by
  have hid := D_L_A6_eq_ident hw
  have hle : ((w 1 / D_L_A6 w) ^ 2) ^ m_L_A6 ≤ 1 := by
    have hnn : 0 ≤ ((w 0 / D_L_A6 w) ^ 2 + (w 2 / D_L_A6 w) ^ 2) ^ m_L_A6 := by positivity
    linarith
  have hsq : (w 1 / D_L_A6 w) ^ 2 ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hm1 : 1 ≤ m_L_A6 := by have := m_L_A6_ge_two; omega
    have : 1 < ((w 1 / D_L_A6 w) ^ 2) ^ m_L_A6 := one_lt_pow₀ hgt (by omega)
    linarith
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (w 1 / D_L_A6 w)]

lemma D_L_A6_homog {w : Euc 3} (hw : w ≠ 0) {t : ℝ} (ht : 0 < t) :
    D_L_A6 (t • w) = t * D_L_A6 w := by
  have hI : 0 < (w 0 ^ 2 + w 2 ^ 2) ^ m_L_A6 + (w 1 ^ 2) ^ m_L_A6 := D_L_A6_inner_pos hw
  have hm : (m_L_A6 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := m_L_A6_ge_two; omega)
  unfold D_L_A6
  have hin : ((t • w) 0 ^ 2 + (t • w) 2 ^ 2) ^ m_L_A6 + ((t • w) 1 ^ 2) ^ m_L_A6 =
      t ^ (2 * m_L_A6) * ((w 0 ^ 2 + w 2 ^ 2) ^ m_L_A6 + (w 1 ^ 2) ^ m_L_A6) := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [mul_pow, mul_pow, mul_pow, ← mul_add, mul_pow, mul_pow, ← pow_mul, ← mul_add]
  rw [hin, Real.mul_rpow (by positivity) hI.le, ← Real.rpow_natCast t, ← Real.rpow_mul ht.le]
  have hexp : ((2 * m_L_A6 : ℕ) : ℝ) * (1 / (2 * (m_L_A6 : ℝ))) = 1 := by
    push_cast; field_simp [hm]
  rw [hexp, Real.rpow_one]

lemma D_L_A6_contDiffAt {w : Euc 3} (hw : w ≠ 0) : ContDiffAt ℝ ∞ D_L_A6 w := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hin : ContDiffAt ℝ ∞ (fun x : Euc 3 => (x 0 ^ 2 + x 2 ^ 2) ^ m_L_A6 + (x 1 ^ 2) ^ m_L_A6) w :=
    ((((hc 0).pow 2).add ((hc 2).pow 2)).pow m_L_A6).add (((hc 1).pow 2).pow m_L_A6)
  exact (Real.contDiffAt_rpow_const_of_ne (p := 1 / (2 * (m_L_A6 : ℝ))) (D_L_A6_inner_pos hw).ne').comp w hin

/-- Pure Euclidean `f₁`-superellipsoid framed sphere parametrization `Euc 3 × Euc 2 → Euc4`. -/
def L_base_euc_A6 (p : Euc 3 × Euc 2) : Euc4 :=
  let x₀ := (η_L_A6 / 8) * p.2 0
  let s := 1 + (η_L_A6 / 16) * p.2 1
  let D := D_L_A6 p.1
  let a := p.1 0 / D
  let b := p.1 1 / D
  let c := p.1 2 / D
  WithLp.toLp 2 ![x₀, 2 - 2 * x₀ ^ 2 + f1_L_A6 b * s, R_L_A6 * s * c, -(R_L_A6 * s * a)]

lemma L_base_euc_A6_homog {w : Euc 3} (hw : w ≠ 0) {t : ℝ} (ht : 0 < t) (v : Euc 2) :
    L_base_euc_A6 (t • w, v) = L_base_euc_A6 (w, v) := by
  have hD := D_L_A6_homog hw ht
  have hDpos := D_L_A6_pos hw
  have hdiv : ∀ j : Fin 3, (t • w) j / D_L_A6 (t • w) = w j / D_L_A6 w := fun j => by
    rw [hD, PiLp.smul_apply, smul_eq_mul]; field_simp [ht.ne', hDpos.ne']
  unfold L_base_euc_A6
  simp only [hdiv 0, hdiv 1, hdiv 2]

/-- Exact polar gnomonic formula for `L_base_euc_A6` on `{w 2 ≠ 0}` (used directly in Module 3!). -/
lemma L_base_euc_A6_polar_formula {w : Euc 3} (hw2 : w 2 ≠ 0) (v : Euc 2) :
    L_base_euc_A6 (w, v) =
      L_base_euc_A6 (WithLp.toLp 2 ![w 0 / |w 2|, w 1 / |w 2|, if 0 < w 2 then 1 else -1], v) := by
  have hw_ne : w ≠ 0 := fun h0 => hw2 (by rw [h0]; rfl)
  have habs : 0 < |w 2| := abs_pos.mpr hw2
  have heq : (|w 2|⁻¹ • w) = WithLp.toLp 2 ![w 0 / |w 2|, w 1 / |w 2|, if 0 < w 2 then 1 else -1] := by
    ext i; fin_cases i
    · change |w 2|⁻¹ * w 0 = w 0 / |w 2|; ring
    · change |w 2|⁻¹ * w 1 = w 1 / |w 2|; ring
    · change |w 2|⁻¹ * w 2 = if 0 < w 2 then 1 else -1
      by_cases h : 0 < w 2
      · simp only [h, ↓reduceIte, abs_of_pos h, inv_mul_cancel₀ h.ne']
      · simp only [h, ↓reduceIte]
        have hlt : w 2 < 0 := lt_of_le_of_ne (not_lt.mp h) hw2
        rw [abs_of_neg hlt]; field_simp [hlt.ne']
  rw [← heq, L_base_euc_A6_homog hw_ne (inv_pos.mpr habs)]

lemma L_base_euc_A6_contDiffOn : ContDiffOn ℝ ∞ L_base_euc_A6 annularSphereDomain := by
  intro p hp
  have hw : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => q.1 j) p := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp p contDiffAt_fst
  have hv : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => q.2 j) p := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp p contDiffAt_snd
  have hD : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => D_L_A6 q.1) p :=
    (D_L_A6_contDiffAt hp.1).comp p contDiffAt_fst
  have hDne : D_L_A6 p.1 ≠ 0 := (D_L_A6_pos hp.1).ne'
  have ha : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => q.1 0 / D_L_A6 q.1) p := (hw 0).div hD hDne
  have hb : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => q.1 1 / D_L_A6 q.1) p := (hw 1).div hD hDne
  have hc : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => q.1 2 / D_L_A6 q.1) p := (hw 2).div hD hDne
  have hx0 : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => (η_L_A6 / 8) * q.2 0) p :=
    contDiffAt_const.mul (hv 0)
  have hs : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => 1 + (η_L_A6 / 16) * q.2 1) p :=
    contDiffAt_const.add (contDiffAt_const.mul (hv 1))
  have hf1 : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => f1_L_A6 (q.1 1 / D_L_A6 q.1)) p :=
    (contDiffAt_const.mul hb).add (contDiffAt_const.mul (hb.pow 2))
  have hpi : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => fun i : Fin 4 => L_base_euc_A6 q i) p := by
    refine contDiffAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hx0
    · exact (contDiffAt_const.sub (contDiffAt_const.mul (hx0.pow 2))).add (hf1.mul hs)
    · exact (contDiffAt_const.mul hs).mul hc
    · exact ((contDiffAt_const.mul hs).mul ha).neg
  have hEq : L_base_euc_A6 = fun q => WithLp.toLp 2 (fun i : Fin 4 => L_base_euc_A6 q i) := by
    funext q; ext i; rfl
  rw [hEq]
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp p hpi).contDiffWithinAt

lemma L_base_euc_A6_mem_thinBox {w : Euc 3} (hw : w ≠ 0) {v : Euc 2} (hv : ‖v‖ ≤ 1) :
    |L_base_euc_A6 (w, v) 0| < 1 / 4096 ∧
      13 / 8 - 1 / 4096 < L_base_euc_A6 (w, v) 1 ∧
      L_base_euc_A6 (w, v) 1 < 3 + 1 / 4096 ∧
      L_base_euc_A6 (w, v) 2 ^ 2 + L_base_euc_A6 (w, v) 3 ^ 2 < (1 + 1 / 4096) ^ 2 := by
  have hv0 : |v 0| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (0 : Fin 2)).trans hv
  have hv1 : |v 1| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (1 : Fin 2)).trans hv
  have hab := abs_le.mp (D_L_A6_abs_b_le_one hw)
  have hac := D_L_A6_ac_sq_le_one hw
  set b := w 1 / D_L_A6 w
  set s := 1 + (η_L_A6 / 16) * v 1
  set x₀ := (η_L_A6 / 8) * v 0
  have hs_lo : 1 - η_L_A6 / 16 ≤ s := by have := (abs_le.mp hv1).1; dsimp only [s]; unfold η_L_A6 at *; linarith
  have hs_hi : s ≤ 1 + η_L_A6 / 16 := by have := (abs_le.mp hv1).2; dsimp only [s]; unfold η_L_A6 at *; linarith
  have hx0_abs : |x₀| ≤ η_L_A6 / 8 := by
    rw [abs_mul, abs_of_pos (by unfold η_L_A6; norm_num : (0 : ℝ) < η_L_A6 / 8)]
    unfold η_L_A6 at *; linarith
  have hx0_sq : x₀ ^ 2 ≤ (η_L_A6 / 8) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x₀]
  have hf1_lo : -(3 / 8 + η_L_A6 / 2) ≤ f1_L_A6 b := by
    have hmono := f1_L_A6_strictMonoOn.monotoneOn
    have hle := hmono ⟨le_rfl, by norm_num⟩ hab hab.1
    have hval : f1_L_A6 (-1) = -(3 / 8 + η_L_A6 / 2) := by unfold f1_L_A6; ring
    linarith
  have hf1_hi : f1_L_A6 b ≤ 1 + η_L_A6 / 2 := by
    have hmono := f1_L_A6_strictMonoOn.monotoneOn
    have hle := hmono hab ⟨by norm_num, le_rfl⟩ hab.2
    have hval : f1_L_A6 1 = 1 + η_L_A6 / 2 := by unfold f1_L_A6; ring
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · change |x₀| < 1 / 4096; unfold η_L_A6 at hx0_abs; linarith
  · change 13 / 8 - 1 / 4096 < 2 - 2 * x₀ ^ 2 + f1_L_A6 b * s
    have hprod : -(3 / 8 + η_L_A6 / 2) * (1 + η_L_A6 / 16) ≤ f1_L_A6 b * s := by
      by_cases hneg : f1_L_A6 b ≤ 0
      · nlinarith [show 0 < s by unfold η_L_A6 at hs_lo; linarith]
      · push Not at hneg
        have hpos_s : 0 < s := by unfold η_L_A6 at hs_lo; linarith
        have hnn : 0 ≤ f1_L_A6 b * s := mul_nonneg hneg.le hpos_s.le
        unfold η_L_A6; linarith
    unfold η_L_A6 at *; linarith
  · change 2 - 2 * x₀ ^ 2 + f1_L_A6 b * s < 3 + 1 / 4096
    have hprod : f1_L_A6 b * s ≤ (1 + η_L_A6 / 2) * (1 + η_L_A6 / 16) := by
      have hpos_s : 0 < s := by unfold η_L_A6 at hs_lo; linarith
      have h1 : f1_L_A6 b * s ≤ (1 + η_L_A6 / 2) * s := mul_le_mul_of_nonneg_right hf1_hi hpos_s.le
      have h2 : (1 + η_L_A6 / 2) * s ≤ (1 + η_L_A6 / 2) * (1 + η_L_A6 / 16) :=
        mul_le_mul_of_nonneg_left hs_hi (by unfold η_L_A6; norm_num)
      linarith
    unfold η_L_A6 at *; nlinarith [sq_nonneg x₀]
  · change (R_L_A6 * s * (w 2 / D_L_A6 w)) ^ 2 + (-(R_L_A6 * s * (w 0 / D_L_A6 w))) ^ 2 < (1 + 1 / 4096) ^ 2
    have hsum : (R_L_A6 * s * (w 2 / D_L_A6 w)) ^ 2 + (-(R_L_A6 * s * (w 0 / D_L_A6 w))) ^ 2 =
        (R_L_A6 * s) ^ 2 * ((w 0 / D_L_A6 w) ^ 2 + (w 2 / D_L_A6 w) ^ 2) := by ring
    rw [hsum]
    have hRs : R_L_A6 * s < 1 + 1 / 4096 := by
      unfold R_L_A6 η_L_A6 at *; linarith
    have hRs0 : 0 ≤ R_L_A6 * s := by unfold R_L_A6 η_L_A6 at *; linarith
    have hle : (R_L_A6 * s) ^ 2 * ((w 0 / D_L_A6 w) ^ 2 + (w 2 / D_L_A6 w) ^ 2) ≤ (R_L_A6 * s) ^ 2 := by
      nlinarith [sq_nonneg (R_L_A6 * s)]
    nlinarith

lemma L_base_euc_A6_mem_bigCollar {w : Euc 3} (hw : w ≠ 0) {v : Euc 2} (hv : ‖v‖ ≤ 1) :
    L_base_euc_A6 (w, v) ∈ whitneyModelBigCollar :=
  thinBox_1_4096_subset_bigCollar (L_base_euc_A6_mem_thinBox hw hv)

lemma whitneyModelBigCollar_subset_outerThickOpen_A6 :
    whitneyModelBigCollar ⊆ whitneyModelOuterThickOpen := by
  rw [← whitneyBigCollarTubeParam_image_Q3Closed_one]
  exact (Set.image_mono (Set.prod_mono Subset.rfl fun y hy =>
    lt_of_le_of_lt (show q3Gauge y ≤ 1 from hy) (by norm_num))).trans
    whitneyBigCollarTubeParam_image_open_subset_outerThickOpen

set_option maxHeartbeats 1600000 in
lemma L_base_euc_A6_not_mem_outerCollar {w : Euc 3} (hw : w ≠ 0) {v : Euc 2} (hv : ‖v‖ ≤ 1) :
    L_base_euc_A6 (w, v) ∉ whitneyModelOuterCollar := by
  rintro ⟨⟨_, hx1_abs, hx23_le⟩, hrad⟩
  have hv0 : |v 0| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (0 : Fin 2)).trans hv
  have hv1 : |v 1| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (1 : Fin 2)).trans hv
  set a := w 0 / D_L_A6 w
  set b := w 1 / D_L_A6 w
  set c := w 2 / D_L_A6 w
  set s := 1 + (η_L_A6 / 16) * v 1
  set x₀ := (η_L_A6 / 8) * v 0
  have hs_lo : 1 - η_L_A6 / 16 ≤ s := by have := (abs_le.mp hv1).1; dsimp only [s]; unfold η_L_A6 at *; linarith
  have hs_hi : s ≤ 1 + η_L_A6 / 16 := by have := (abs_le.mp hv1).2; dsimp only [s]; unfold η_L_A6 at *; linarith
  have hx0_sq : x₀ ^ 2 ≤ (η_L_A6 / 8) ^ 2 := by
    have ha0 : |x₀| ≤ η_L_A6 / 8 := by
      rw [abs_mul, abs_of_pos (by unfold η_L_A6; norm_num : (0 : ℝ) < η_L_A6 / 8)]
      unfold η_L_A6 at *; linarith
    rw [← sq_abs]; nlinarith [abs_nonneg x₀]
  have hRs_sq : 1 + (3 / 4 : ℝ) * η_L_A6 ≤ (R_L_A6 * s) ^ 2 := by
    have hRs : 1 + (3 / 8 : ℝ) * η_L_A6 ≤ R_L_A6 * s := by unfold R_L_A6 η_L_A6 at *; nlinarith
    unfold η_L_A6 at *; nlinarith
  have hac_le : a ^ 2 + c ^ 2 ≤ 1 / (1 + (3 / 4 : ℝ) * η_L_A6) := by
    change (R_L_A6 * s * c) ^ 2 + (-(R_L_A6 * s * a)) ^ 2 ≤ 1 at hx23_le
    have hprod : (R_L_A6 * s) ^ 2 * (a ^ 2 + c ^ 2) ≤ 1 := by linarith
    have hpos : 0 < 1 + (3 / 4 : ℝ) * η_L_A6 := by unfold η_L_A6; norm_num
    rw [le_div_iff₀ hpos]
    nlinarith [show 0 ≤ a ^ 2 + c ^ 2 by positivity]
  have hbm : 1 - η_L_A6 / 8 < (b ^ 2) ^ m_L_A6 := by
    have hpow : (a ^ 2 + c ^ 2) ^ m_L_A6 ≤ (1 / (1 + (3 / 4 : ℝ) * η_L_A6)) ^ m_L_A6 :=
      pow_le_pow_left₀ (by positivity) hac_le m_L_A6
    have hid := D_L_A6_eq_ident hw
    linarith [m_L_A6_pow_lt]
  have habs_b : 1 - η_L_A6 / 8 < |b| := by
    have hb1 : |b| ≤ 1 := D_L_A6_abs_b_le_one hw
    have hbm_le : (b ^ 2) ^ m_L_A6 ≤ |b| := by
      have h1 : (b ^ 2) ^ m_L_A6 = |b| ^ (2 * m_L_A6) := by rw [← sq_abs, ← pow_mul]
      rw [h1]
      have hm1 : 1 ≤ 2 * m_L_A6 := by have := m_L_A6_ge_two; omega
      calc |b| ^ (2 * m_L_A6) ≤ |b| ^ 1 := pow_le_pow_of_le_one (abs_nonneg b) hb1 hm1
        _ = |b| := pow_one _
    linarith
  by_cases hb0 : 0 ≤ b
  · rw [abs_of_nonneg hb0] at habs_b
    have hf1_ge : 1 + η_L_A6 / 4 < f1_L_A6 b := by
      have hb_le : b ≤ 1 := (abs_le.mp (D_L_A6_abs_b_le_one hw)).2
      have hdiff : f1_L_A6 1 - f1_L_A6 b = (1 - b) * ((11 / 16 + η_L_A6 / 2) + (5 / 16) * (1 + b)) := by
        unfold f1_L_A6; ring
      have hval1 : f1_L_A6 1 = 1 + η_L_A6 / 2 := by unfold f1_L_A6; ring
      have hfac_le : (11 / 16 + η_L_A6 / 2) + (5 / 16) * (1 + b) ≤ 2 := by unfold η_L_A6; linarith
      have : f1_L_A6 1 - f1_L_A6 b ≤ 2 * (1 - b) := by nlinarith
      linarith
    have hx1_gt : 3 < L_base_euc_A6 (w, v) 1 := by
      change 3 < 2 - 2 * x₀ ^ 2 + f1_L_A6 b * s
      have hpos_s : 0 < s := by unfold η_L_A6 at hs_lo; linarith
      have hmul : (1 + η_L_A6 / 4) * (1 - η_L_A6 / 16) < f1_L_A6 b * s := by nlinarith
      unfold η_L_A6 at *; linarith
    linarith [(abs_le.mp hx1_abs).2]
  · push Not at hb0
    rw [abs_of_neg hb0] at habs_b
    have hf1_le : f1_L_A6 b < -(3 / 8) - η_L_A6 / 4 := by
      have hb_ge : -1 ≤ b := (abs_le.mp (D_L_A6_abs_b_le_one hw)).1
      have hdiff : f1_L_A6 b - f1_L_A6 (-1) = (b + 1) * ((11 / 16 + η_L_A6 / 2) + (5 / 16) * (b - 1)) := by
        unfold f1_L_A6; ring
      have hvalm1 : f1_L_A6 (-1) = -(3 / 8) - η_L_A6 / 2 := by unfold f1_L_A6; ring
      have hfac_le : (11 / 16 + η_L_A6 / 2) + (5 / 16) * (b - 1) ≤ 2 := by unfold η_L_A6; linarith
      have : f1_L_A6 b - f1_L_A6 (-1) ≤ 2 * (b + 1) := by nlinarith
      linarith
    have hx1_lt : L_base_euc_A6 (w, v) 1 < 13 / 8 - η_L_A6 / 8 := by
      change 2 - 2 * x₀ ^ 2 + f1_L_A6 b * s < 13 / 8 - η_L_A6 / 8
      have hpos_s : 0 < s := by unfold η_L_A6 at hs_lo; linarith
      have hmul : f1_L_A6 b * s < (-(3 / 8) - η_L_A6 / 4) * (1 - η_L_A6 / 16) := by nlinarith
      unfold η_L_A6 at *; nlinarith [sq_nonneg x₀]
    have hx1_gt : 3 / 2 < L_base_euc_A6 (w, v) 1 := by
      have htb := (L_base_euc_A6_mem_thinBox hw hv).2.1; linarith
    change (1 / 8 : ℝ) ^ 2 ≤ x₀ ^ 2 + (L_base_euc_A6 (w, v) 1 - 3 / 2) ^ 2 at hrad
    unfold η_L_A6 at *; nlinarith

lemma L_base_euc_A6_abs_x2_le_R {w : Euc 3} (hw : w ≠ 0) :
    |L_base_euc_A6 (w, 0) 2| ≤ R_L_A6 := by
  change |R_L_A6 * (1 + η_L_A6 / 16 * 0) * (w 2 / D_L_A6 w)| ≤ R_L_A6
  rw [mul_zero, add_zero, mul_one, abs_mul, abs_of_pos R_L_A6_pos]
  have hc_sq : (w 2 / D_L_A6 w) ^ 2 ≤ 1 := by linarith [D_L_A6_ac_sq_le_one hw, sq_nonneg (w 0 / D_L_A6 w)]
  have hc_abs : |w 2 / D_L_A6 w| ≤ 1 := by rw [← sq_abs] at hc_sq; nlinarith [abs_nonneg (w 2 / D_L_A6 w)]
  nlinarith [R_L_A6_pos]

/-- Global injectivity of `L_base_euc_A6` on `SphereS2 × closedBall 0 2` (used BOTH for `L_inj`
AND for `hNeck₁_avoid_rest`/`hNeck₂_avoid_rest` on the collar band of Module 3!). -/
lemma L_base_euc_A6_injOn_ball2 :
    Set.InjOn (fun q : SphereS2 × Euc 2 => L_base_euc_A6 (q.1.1, q.2))
      (Set.univ ×ˢ Metric.closedBall (0 : Euc 2) 2) := by
  rintro ⟨w₁, v₁⟩ ⟨_, hv₁⟩ ⟨w₂, v₂⟩ ⟨_, hv₂⟩ hEq
  have hw₁_ne : w₁.1 ≠ 0 := fun h0 => by
    have h := mem_sphere_zero_iff_norm.mp w₁.2; rw [h0, norm_zero] at h; norm_num at h
  have hw₂_ne : w₂.1 ≠ 0 := fun h0 => by
    have h := mem_sphere_zero_iff_norm.mp w₂.2; rw [h0, norm_zero] at h; norm_num at h
  have h0 : v₁ 0 = v₂ 0 := by
    have hc := congrArg (fun z : Euc4 => z 0) hEq
    change (η_L_A6 / 8) * v₁ 0 = (η_L_A6 / 8) * v₂ 0 at hc
    exact mul_left_cancel₀ (by unfold η_L_A6; norm_num) hc
  set s₁ := 1 + (η_L_A6 / 16) * v₁ 1
  set s₂ := 1 + (η_L_A6 / 16) * v₂ 1
  have hs₁ : 0 < s₁ := by
    have h1 : |v₁ 1| ≤ 2 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v₁ (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp hv₁)
    have := (abs_le.mp h1).1; dsimp only [s₁]; unfold η_L_A6 at *; linarith
  have hs₂ : 0 < s₂ := by
    have h1 : |v₂ 1| ≤ 2 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v₂ (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp hv₂)
    have := (abs_le.mp h1).1; dsimp only [s₂]; unfold η_L_A6 at *; linarith
  set a₁ := w₁.1 0 / D_L_A6 w₁.1; set b₁ := w₁.1 1 / D_L_A6 w₁.1; set c₁ := w₁.1 2 / D_L_A6 w₁.1
  set a₂ := w₂.1 0 / D_L_A6 w₂.1; set b₂ := w₂.1 1 / D_L_A6 w₂.1; set c₂ := w₂.1 2 / D_L_A6 w₂.1
  have h1 : f1_L_A6 b₁ * s₁ = f1_L_A6 b₂ * s₂ := by
    have hc := congrArg (fun z : Euc4 => z 1) hEq
    change 2 - 2 * ((η_L_A6 / 8) * v₁ 0) ^ 2 + f1_L_A6 b₁ * s₁ =
      2 - 2 * ((η_L_A6 / 8) * v₂ 0) ^ 2 + f1_L_A6 b₂ * s₂ at hc
    rw [h0] at hc; linarith
  have h2 : s₁ * c₁ = s₂ * c₂ := by
    have hc := congrArg (fun z : Euc4 => z 2) hEq
    change R_L_A6 * s₁ * c₁ = R_L_A6 * s₂ * c₂ at hc
    exact mul_left_cancel₀ R_L_A6_pos.ne' (by linarith)
  have h3 : s₁ * a₁ = s₂ * a₂ := by
    have hc := congrArg (fun z : Euc4 => z 3) hEq
    change -(R_L_A6 * s₁ * a₁) = -(R_L_A6 * s₂ * a₂) at hc
    exact mul_left_cancel₀ R_L_A6_pos.ne' (by linarith)
  have hac_eq : s₁ ^ 2 * (a₁ ^ 2 + c₁ ^ 2) = s₂ ^ 2 * (a₂ ^ 2 + c₂ ^ 2) := by
    nlinarith [congrArg (fun t => t ^ 2) h2, congrArg (fun t => t ^ 2) h3]
  have hb₁_bd := abs_le.mp (D_L_A6_abs_b_le_one hw₁_ne)
  have hb₂_bd := abs_le.mp (D_L_A6_abs_b_le_one hw₂_ne)
  have hcontra : ∀ (r₁ r₂ u₁ u₂ t₁ t₂ : ℝ),
      0 < r₁ → r₁ < r₂ →
      -1 ≤ u₁ → u₁ ≤ 1 → -1 ≤ u₂ → u₂ ≤ 1 →
      0 ≤ t₁ → 0 ≤ t₂ →
      t₁ ^ m_L_A6 + (u₁ ^ 2) ^ m_L_A6 = 1 →
      t₂ ^ m_L_A6 + (u₂ ^ 2) ^ m_L_A6 = 1 →
      r₁ ^ 2 * t₁ = r₂ ^ 2 * t₂ →
      f1_L_A6 u₁ * r₁ = f1_L_A6 u₂ * r₂ → False := by
    intro r₁ r₂ u₁ u₂ t₁ t₂ hr₁ hlt hu₁l hu₁h hu₂l hu₂h ht₁ ht₂ hid₁ hid₂ hteq hfeq
    have hr₂ : 0 < r₂ := lt_trans hr₁ hlt
    have hm1 : 1 ≤ m_L_A6 := by have := m_L_A6_ge_two; omega
    by_cases ht10 : t₁ = 0
    · rw [ht10, mul_zero] at hteq
      have ht20 : t₂ = 0 := (mul_eq_zero.mp hteq.symm).resolve_left (sq_pos_of_pos hr₂).ne'
      rw [ht10, zero_pow (by omega), zero_add] at hid₁
      rw [ht20, zero_pow (by omega), zero_add] at hid₂
      have hu1sq : u₁ ^ 2 = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : (u₁ ^ 2) ^ m_L_A6 < 1 := by
            calc (u₁ ^ 2) ^ m_L_A6 ≤ (u₁ ^ 2) ^ 1 := pow_le_pow_of_le_one (sq_nonneg _) h.le hm1
              _ = u₁ ^ 2 := pow_one _
              _ < 1 := h
          linarith
        · have hle : u₁ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hu₁l, hu₁h⟩)
          exact not_le.mpr h hle
      have hu2sq : u₂ ^ 2 = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : (u₂ ^ 2) ^ m_L_A6 < 1 := by
            calc (u₂ ^ 2) ^ m_L_A6 ≤ (u₂ ^ 2) ^ 1 := pow_le_pow_of_le_one (sq_nonneg _) h.le hm1
              _ = u₂ ^ 2 := pow_one _
              _ < 1 := h
          linarith
        · have hle : u₂ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hu₂l, hu₂h⟩)
          exact not_le.mpr h hle
      rcases sq_eq_one_iff.mp hu1sq with rfl | rfl <;> rcases sq_eq_one_iff.mp hu2sq with rfl | rfl
      · have hpos : 0 < f1_L_A6 1 := by unfold f1_L_A6 η_L_A6; norm_num
        exact ne_of_lt (mul_lt_mul_of_pos_left hlt hpos) hfeq
      · have hpos : 0 < f1_L_A6 1 := by unfold f1_L_A6 η_L_A6; norm_num
        have hneg : f1_L_A6 (-1) < 0 := by unfold f1_L_A6 η_L_A6; norm_num
        have h1 := mul_pos hpos hr₁
        have h2 := mul_neg_of_neg_of_pos hneg hr₂
        linarith
      · have hpos : 0 < f1_L_A6 1 := by unfold f1_L_A6 η_L_A6; norm_num
        have hneg : f1_L_A6 (-1) < 0 := by unfold f1_L_A6 η_L_A6; norm_num
        have h1 := mul_neg_of_neg_of_pos hneg hr₁
        have h2 := mul_pos hpos hr₂
        linarith
      · have hneg : f1_L_A6 (-1) < 0 := by unfold f1_L_A6 η_L_A6; norm_num
        exact ne_of_gt (mul_lt_mul_of_neg_left hlt hneg) hfeq
    · have ht1_pos : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm ht10)
      have hr_sq : r₁ ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ hlt hr₁.le two_ne_zero
      have ht2_lt : t₂ < t₁ := by
        have hprod := mul_lt_mul_of_pos_right hr_sq ht1_pos
        rw [hteq] at hprod
        exact lt_of_mul_lt_mul_left hprod (sq_nonneg r₂)
      have hpow_lt : t₂ ^ m_L_A6 < t₁ ^ m_L_A6 := pow_lt_pow_left₀ ht2_lt ht₂ (by omega)
      have hub_lt : (u₁ ^ 2) ^ m_L_A6 < (u₂ ^ 2) ^ m_L_A6 := by linarith
      have hu_sq_lt : u₁ ^ 2 < u₂ ^ 2 := by
        by_contra hge; push Not at hge
        exact not_le.mpr hub_lt (pow_le_pow_left₀ (sq_nonneg _) hge m_L_A6)
      have habs_lt : |u₁| < |u₂| := sq_lt_sq.mp hu_sq_lt
      by_cases hu2_nn : 0 ≤ u₂
      · have hu2_pos : 0 < u₂ := lt_of_le_of_lt (abs_nonneg u₁) (by rwa [abs_of_nonneg hu2_nn] at habs_lt)
        have hf2_pos : 0 < f1_L_A6 u₂ := by
          have := f1_L_A6_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨hu₂l, hu₂h⟩ hu2_pos
          have hf0 : f1_L_A6 0 = 0 := by unfold f1_L_A6; ring
          linarith
        have hu1_lt : u₁ < u₂ := by rw [abs_of_nonneg hu2_nn] at habs_lt; linarith [le_abs_self u₁]
        have hf1_lt : f1_L_A6 u₁ < f1_L_A6 u₂ := f1_L_A6_strictMonoOn ⟨hu₁l, hu₁h⟩ ⟨hu₂l, hu₂h⟩ hu1_lt
        have h1 : f1_L_A6 u₁ * r₁ < f1_L_A6 u₂ * r₁ := mul_lt_mul_of_pos_right hf1_lt hr₁
        have h2 : f1_L_A6 u₂ * r₁ < f1_L_A6 u₂ * r₂ := mul_lt_mul_of_pos_left hlt hf2_pos
        linarith
      · push Not at hu2_nn
        have hf2_neg : f1_L_A6 u₂ < 0 := by
          have := f1_L_A6_strictMonoOn ⟨hu₂l, hu₂h⟩ ⟨by norm_num, by norm_num⟩ hu2_nn
          have hf0 : f1_L_A6 0 = 0 := by unfold f1_L_A6; ring
          linarith
        have hu2_lt : u₂ < u₁ := by rw [abs_of_neg hu2_nn] at habs_lt; linarith [neg_le_abs u₁]
        have hf2_lt : f1_L_A6 u₂ < f1_L_A6 u₁ := f1_L_A6_strictMonoOn ⟨hu₂l, hu₂h⟩ ⟨hu₁l, hu₁h⟩ hu2_lt
        have h1 : f1_L_A6 u₂ * r₂ < f1_L_A6 u₂ * r₁ := mul_lt_mul_of_neg_left hlt hf2_neg
        have h2 : f1_L_A6 u₂ * r₁ < f1_L_A6 u₁ * r₁ := mul_lt_mul_of_pos_right hf2_lt hr₁
        linarith
  have hs_eq : s₁ = s₂ := by
    rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
    · exact (hcontra s₁ s₂ b₁ b₂ (a₁ ^ 2 + c₁ ^ 2) (a₂ ^ 2 + c₂ ^ 2) hs₁ hlt
        hb₁_bd.1 hb₁_bd.2 hb₂_bd.1 hb₂_bd.2 (by positivity) (by positivity)
        (D_L_A6_eq_ident hw₁_ne) (D_L_A6_eq_ident hw₂_ne) hac_eq h1).elim
    · exact heq
    · exact (hcontra s₂ s₁ b₂ b₁ (a₂ ^ 2 + c₂ ^ 2) (a₁ ^ 2 + c₁ ^ 2) hs₂ hgt
        hb₂_bd.1 hb₂_bd.2 hb₁_bd.1 hb₁_bd.2 (by positivity) (by positivity)
        (D_L_A6_eq_ident hw₂_ne) (D_L_A6_eq_ident hw₁_ne) hac_eq.symm h1.symm).elim
  have hv1_eq : v₁ 1 = v₂ 1 := by
    have hη : (η_L_A6 / 16 : ℝ) ≠ 0 := by unfold η_L_A6; norm_num
    have hsub : (η_L_A6 / 16) * (v₁ 1 - v₂ 1) = 0 := by dsimp only [s₁, s₂] at hs_eq; linarith
    have := (mul_eq_zero.mp hsub).resolve_left hη; linarith
  have hv_eq : v₁ = v₂ := by ext i; fin_cases i; exact h0; exact hv1_eq
  rw [hs_eq] at h1 h2 h3
  have ha_eq : a₁ = a₂ := mul_left_cancel₀ hs₂.ne' h3
  have hc_eq : c₁ = c₂ := mul_left_cancel₀ hs₂.ne' h2
  have hf_eq : f1_L_A6 b₁ = f1_L_A6 b₂ := mul_right_cancel₀ hs₂.ne' h1
  have hb_eq : b₁ = b₂ := f1_L_A6_strictMonoOn.injOn hb₁_bd hb₂_bd hf_eq
  have hD_eq : D_L_A6 w₁.1 = D_L_A6 w₂.1 := by
    have hD1 := D_L_A6_pos hw₁_ne
    have hD2 := D_L_A6_pos hw₂_ne
    have hn1 : w₁.1 0 ^ 2 + w₁.1 1 ^ 2 + w₁.1 2 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w₁.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
    have hn2 : w₂.1 0 ^ 2 + w₂.1 1 ^ 2 + w₂.1 2 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w₂.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
    have hsum1 : a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2 = 1 / D_L_A6 w₁.1 ^ 2 := by
      change (w₁.1 0 / D_L_A6 w₁.1) ^ 2 + (w₁.1 1 / D_L_A6 w₁.1) ^ 2 + (w₁.1 2 / D_L_A6 w₁.1) ^ 2 = _
      field_simp [hD1.ne']; linarith
    have hsum2 : a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2 = 1 / D_L_A6 w₂.1 ^ 2 := by
      change (w₂.1 0 / D_L_A6 w₂.1) ^ 2 + (w₂.1 1 / D_L_A6 w₂.1) ^ 2 + (w₂.1 2 / D_L_A6 w₂.1) ^ 2 = _
      field_simp [hD2.ne']; linarith
    have hinv : 1 / D_L_A6 w₁.1 ^ 2 = 1 / D_L_A6 w₂.1 ^ 2 := by rw [← hsum1, ← hsum2, ha_eq, hb_eq, hc_eq]
    have hsq : D_L_A6 w₁.1 ^ 2 = D_L_A6 w₂.1 ^ 2 := by field_simp [hD1.ne', hD2.ne'] at hinv; linarith
    nlinarith only [hD1, hD2, hsq]
  have hw_eq : w₁ = w₂ := by
    apply Subtype.ext; ext i
    have hD2 := (D_L_A6_pos hw₂_ne).ne'
    fin_cases i
    · change w₁.1 0 / D_L_A6 w₁.1 = w₂.1 0 / D_L_A6 w₂.1 at ha_eq
      rw [hD_eq] at ha_eq; exact (div_left_inj' hD2).mp ha_eq
    · change w₁.1 1 / D_L_A6 w₁.1 = w₂.1 1 / D_L_A6 w₂.1 at hb_eq
      rw [hD_eq] at hb_eq; exact (div_left_inj' hD2).mp hb_eq
    · change w₁.1 2 / D_L_A6 w₁.1 = w₂.1 2 / D_L_A6 w₂.1 at hc_eq
      rw [hD_eq] at hc_eq; exact (div_left_inj' hD2).mp hc_eq
  exact Prod.ext hw_eq hv_eq

private lemma sphereLocalParam4D_fderiv_inj_orth_A6 (w : SphereS2) (h : Euc 2) :
    let ξ := fderiv ℝ (sphereLocalParam4D w) (sphereLocalCoord4D w) h
    (ξ = 0 → h = 0) ∧ w.1 0 * ξ 0 + w.1 1 * ξ 1 + w.1 2 * ξ 2 = 0 := by
  let φ := sphereLocalParam4D w
  let u₀ := sphereLocalCoord4D w
  have hφ_cd : ContDiff ℝ ∞ φ := by
    unfold φ sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinus.comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
          (contDiff_pi.mpr fun i => by
            fin_cases i
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg))
  have hφ_diff : DifferentiableAt ℝ φ u₀ := hφ_cd.differentiable (by simp) u₀
  have hφ_u0 : φ u₀ = w.1 := sphereLocalParam4D_apply_coord w
  let ξ := fderiv ℝ φ u₀ h
  constructor
  · intro hξ0
    -- Left inverse of `φ` on `w.1`:
    let inv : Euc 3 → Euc 2 := fun y =>
      if 0 ≤ w.1 2 then WithLp.toLp 2 ![y 0 / (1 + y 2), y 1 / (1 + y 2)]
      else WithLp.toLp 2 ![y 0 / (1 - y 2), -(y 1 / (1 - y 2))]
    have hinv_diff : DifferentiableAt ℝ inv w.1 := by
      have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun y : Euc 3 => y j) w.1 := fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
      have hcd : ContDiffAt ℝ ∞ inv w.1 := by
        unfold inv; split_ifs with h0
        · have hne : (1 : ℝ) + w.1 2 ≠ 0 := by linarith
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp w.1
            (contDiffAt_pi.mpr fun i => by
              fin_cases i
              · exact (hc 0).div (contDiffAt_const.add (hc 2)) hne
              · exact (hc 1).div (contDiffAt_const.add (hc 2)) hne)
        · have hne : (1 : ℝ) - w.1 2 ≠ 0 := by linarith
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp w.1
            (contDiffAt_pi.mpr fun i => by
              fin_cases i
              · exact (hc 0).div (contDiffAt_const.sub (hc 2)) hne
              · exact ((hc 1).div (contDiffAt_const.sub (hc 2)) hne).neg)
      exact hcd.differentiableAt (by simp)
    have hcomp_id : (inv ∘ φ) = id := by
      funext u
      change inv (φ u) = u
      unfold inv φ sphereLocalParam4D; split_ifs with h0
      · have hd : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
        have h1z : 1 + sphereS2HemispherePlus u 2 = 2 / (1 + u 0 ^ 2 + u 1 ^ 2) := by
          change 1 + (1 - u 0 ^ 2 - u 1 ^ 2) / (1 + u 0 ^ 2 + u 1 ^ 2) = _
          field_simp [hd.ne']; ring
        ext i; fin_cases i
        · change sphereS2HemispherePlus u 0 / (1 + sphereS2HemispherePlus u 2) = u 0
          rw [h1z]; change (2 * u 0 / (1 + u 0 ^ 2 + u 1 ^ 2)) / _ = u 0; field_simp [hd.ne']
        · change sphereS2HemispherePlus u 1 / (1 + sphereS2HemispherePlus u 2) = u 1
          rw [h1z]; change (2 * u 1 / (1 + u 0 ^ 2 + u 1 ^ 2)) / _ = u 1; field_simp [hd.ne']
      · have hd : 0 < 1 + u 0 ^ 2 + (-u 1) ^ 2 := by positivity
        have h1z : 1 - sphereS2HemisphereMinusOriented u 2 = 2 / (1 + u 0 ^ 2 + (-u 1) ^ 2) := by
          change 1 - (u 0 ^ 2 + (-u 1) ^ 2 - 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2) = _
          field_simp [hd.ne']; ring
        ext i; fin_cases i
        · change sphereS2HemisphereMinusOriented u 0 / (1 - sphereS2HemisphereMinusOriented u 2) = u 0
          rw [h1z]; change (2 * u 0 / (1 + u 0 ^ 2 + (-u 1) ^ 2)) / _ = u 0; field_simp [hd.ne']
        · change -(sphereS2HemisphereMinusOriented u 1 / (1 - sphereS2HemisphereMinusOriented u 2)) = u 1
          rw [h1z]; change -((2 * (-u 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2)) / _) = u 1; field_simp [hd.ne']
    have hfd : (fderiv ℝ inv w.1).comp (fderiv ℝ φ u₀) = ContinuousLinearMap.id ℝ (Euc 2) := by
      have hc := ((hφ_u0.symm ▸ hinv_diff).hasFDerivAt.comp u₀ hφ_diff.hasFDerivAt).fderiv
      rw [hcomp_id, fderiv_id] at hc
      rw [← hφ_u0]; exact hc.symm
    have hEq := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L h) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hEq
    change (fderiv ℝ inv w.1) ξ = h at hEq
    change ξ = 0 at hξ0
    rw [hξ0, map_zero] at hEq; exact hEq.symm
  · -- Differentiate `φ u 0 ^ 2 + φ u 1 ^ 2 + φ u 2 ^ 2 = 1`:
    have hcoord_d : ∀ j : Fin 3, HasFDerivAt (fun u : Euc 2 => φ u j)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ φ u₀)) u₀ := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp u₀ hφ_diff.hasFDerivAt
    have hsq_d : ∀ j : Fin 3, HasFDerivAt (fun u : Euc 2 => φ u j ^ 2)
        ((2 * w.1 j) • ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ φ u₀))) u₀ := fun j => by
      have hm := HasFDerivAt.mul (hcoord_d j) (hcoord_d j)
      have hfn : (fun u : Euc 2 => φ u j ^ 2) = fun u => φ u j * φ u j := funext fun u => sq _
      rw [hfn]; convert hm using 1
      ext v; simp [hφ_u0]; ring
    have hsum_d := ((hsq_d 0).add (hsq_d 1)).add (hsq_d 2)
    have hconst : ((fun u : Euc 2 => φ u 0 ^ 2) + (fun u : Euc 2 => φ u 1 ^ 2)) + (fun u : Euc 2 => φ u 2 ^ 2) =
        fun _ => (1 : ℝ) := by
      funext u
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere w u))
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
    rw [hconst] at hsum_d
    have hzero := hsum_d.unique (hasFDerivAt_const (1 : ℝ) u₀)
    have hv := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L h) hzero
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
      smul_eq_mul] at hv
    change 2 * w.1 0 * ξ 0 + 2 * w.1 1 * ξ 1 + 2 * w.1 2 * ξ 2 = 0 at hv
    linarith

lemma L_base_euc_A6_bijective_fderiv (w : SphereS2) {v : Euc 2} (hv : ‖v‖ ≤ 2) :
    Function.Bijective
      (fderiv ℝ (fun z : Euc4 => L_base_euc_A6 (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v))) := by
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D w, v)
  let φ := sphereLocalParam4D w
  let u₀ := sphereLocalCoord4D w
  have hw_ne : w.1 ≠ 0 := fun h0 => by
    have h := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at h; norm_num at h
  have hφ_cd : ContDiff ℝ ∞ φ := by
    unfold φ sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinus.comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
          (contDiff_pi.mpr fun i => by
            fin_cases i
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg))
  have hφ_u0 : φ u₀ = w.1 := sphereLocalParam4D_apply_coord w
  have hG_diff : DifferentiableAt ℝ L_base_euc_A6 (w.1, v) :=
    (L_base_euc_A6_contDiffOn.contDiffAt
      (isOpen_annularSphereDomain.mem_nhds (⟨hw_ne, trivial⟩ : (w.1, v) ∈ annularSphereDomain))).differentiableAt (by simp)
  let gmap : Euc4 → Euc 3 × Euc 2 := fun z => (φ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hgmap_z0 : gmap z₀ = (w.1, v) := by
    dsimp only [gmap, z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hφ_u0]
  have hgmap_diff : DifferentiableAt ℝ gmap z₀ := by
    have hcd : ContDiff ℝ ∞ gmap :=
      (hφ_cd.comp (contDiff_fst.comp euc2ProdCLE_A6.symm.contDiff)).prodMk
        (contDiff_snd.comp euc2ProdCLE_A6.symm.contDiff)
    exact hcd.differentiable (by simp) z₀
  have hinj : Function.Injective (fderiv ℝ (L_base_euc_A6 ∘ gmap) z₀) := by
    refine (injective_iff_map_eq_zero _).mpr fun vtan hvtan => ?_
    let hu := (euc4ToEuc2Prod vtan).1
    let ζ := (euc4ToEuc2Prod vtan).2
    let ξ := fderiv ℝ φ u₀ hu
    have hg_apply : fderiv ℝ gmap z₀ vtan = (ξ, ζ) := by
      let E42 : Euc4 →L[ℝ] Euc 2 × Euc 2 := euc2ProdCLE_A6.symm.toContinuousLinearMap
      have h1 : HasFDerivAt (fun z : Euc4 => φ (euc4ToEuc2Prod z).1)
          ((fderiv ℝ φ u₀).comp ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp E42)) z₀ := by
        have hu_eq : (euc4ToEuc2Prod z₀).1 = u₀ := by dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hφ_at : HasFDerivAt φ (fderiv ℝ φ u₀) ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp E42 z₀) := by
          change HasFDerivAt φ (fderiv ℝ φ u₀) (euc4ToEuc2Prod z₀).1
          rw [hu_eq]; exact (hφ_cd.differentiable (by simp) u₀).hasFDerivAt
        exact hφ_at.comp z₀ ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp E42).hasFDerivAt
      have h2 : HasFDerivAt (fun z : Euc4 => (euc4ToEuc2Prod z).2)
          ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp E42) z₀ :=
        ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp E42).hasFDerivAt
      rw [(h1.prodMk h2).fderiv]; rfl
    have hG_zero : fderiv ℝ L_base_euc_A6 (w.1, v) (ξ, ζ) = 0 := by
      have hc := fderiv_comp z₀ (hgmap_z0.symm ▸ hG_diff) hgmap_diff
      rw [hc] at hvtan
      simp only [ContinuousLinearMap.comp_apply, hgmap_z0, hg_apply] at hvtan
      exact hvtan
    -- Evaluate all 4 coordinate derivatives at `(w.1, v)` along `(ξ, ζ)`!
    have hcoord_zero (i : Fin 4) : fderiv ℝ (fun q : Euc 3 × Euc 2 => L_base_euc_A6 q i) (w.1, v) (ξ, ζ) = 0 := by
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (w.1, v) hG_diff.hasFDerivAt).fderiv
      change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ L_base_euc_A6) (w.1, v) (ξ, ζ) = 0
      rw [hc]; simp [hG_zero]
    let D := D_L_A6 w.1
    have hD : 0 < D := D_L_A6_pos hw_ne
    let a := w.1 0 / D; let b := w.1 1 / D; let c := w.1 2 / D
    let s := 1 + (η_L_A6 / 16) * v 1
    have hs : 0 < s := by
      have h1 : |v 1| ≤ 2 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (1 : Fin 2)).trans hv
      have := (abs_le.mp h1).1; dsimp only [s]; unfold η_L_A6 at *; linarith
    have hD_diff : DifferentiableAt ℝ D_L_A6 w.1 := (D_L_A6_contDiffAt hw_ne).differentiableAt (by simp)
    have hD_p : HasFDerivAt (fun q : Euc 3 × Euc 2 => D_L_A6 q.1)
        ((fderiv ℝ D_L_A6 w.1).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2))) (w.1, v) :=
      HasFDerivAt.comp (f := Prod.fst) (w.1, v) hD_diff.hasFDerivAt
        (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2)).hasFDerivAt
    have hDinv_p : HasFDerivAt (fun q : Euc 3 × Euc 2 => (D_L_A6 q.1)⁻¹)
        ((-(D ^ 2)⁻¹) • ((fderiv ℝ D_L_A6 w.1).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2)))) (w.1, v) :=
      (hasDerivAt_inv hD.ne').comp_hasFDerivAt (w.1, v) hD_p
    let pw (j : Fin 3) : Euc 3 × Euc 2 →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2))
    let pv (j : Fin 2) : Euc 3 × Euc 2 →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.snd ℝ (Euc 3) (Euc 2))
    let α : ℝ := fderiv ℝ D_L_A6 w.1 ξ / D
    have hq_d (j : Fin 3) : HasFDerivAt (fun q : Euc 3 × Euc 2 => q.1 j / D_L_A6 q.1)
        (D⁻¹ • pw j + (-(w.1 j / D ^ 2)) • ((fderiv ℝ D_L_A6 w.1).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2)))) (w.1, v) := by
      have hm := HasFDerivAt.mul (pw j).hasFDerivAt hDinv_p
      have hfn : (fun q : Euc 3 × Euc 2 => q.1 j / D_L_A6 q.1) = (fun q : Euc 3 × Euc 2 => pw j q) * fun q => (D_L_A6 q.1)⁻¹ :=
        funext fun q => div_eq_mul_inv _ _
      have hL : D⁻¹ • pw j + (-(w.1 j / D ^ 2)) • ((fderiv ℝ D_L_A6 w.1).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2))) =
          (pw j) (w.1, v) • (-(D ^ 2)⁻¹) • ((fderiv ℝ D_L_A6 w.1).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2))) +
            (D_L_A6 w.1)⁻¹ • pw j := by
        apply ContinuousLinearMap.ext; intro q
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, pw, D, smul_eq_mul]
        change (D_L_A6 w.1)⁻¹ * q.1 j + -(w.1 j / D_L_A6 w.1 ^ 2) * fderiv ℝ D_L_A6 w.1 q.1 =
          w.1 j * (-(D_L_A6 w.1 ^ 2)⁻¹ * fderiv ℝ D_L_A6 w.1 q.1) + (D_L_A6 w.1)⁻¹ * q.1 j
        ring
      rw [hfn, hL]; exact hm
    let da : ℝ := ξ 0 / D - α * a
    let db : ℝ := ξ 1 / D - α * b
    let dc : ℝ := ξ 2 / D - α * c
    have hq_val (j : Fin 3) :
        D⁻¹ * pw j (ξ, ζ) + -(w.1 j / D ^ 2) * ((fderiv ℝ D_L_A6 w.1).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2))) (ξ, ζ) =
        ξ j / D - α * (w.1 j / D) := by
      simp [pw, α, D]; field_simp [hD.ne']; ring
    -- Coord 0: `ζ 0 = 0`!
    have hζ0 : ζ 0 = 0 := by
      have h0d : HasFDerivAt (fun q : Euc 3 × Euc 2 => L_base_euc_A6 q 0) ((η_L_A6 / 8) • pv 0) (w.1, v) :=
        (pv 0).hasFDerivAt.const_mul (η_L_A6 / 8)
      have hz := hcoord_zero 0
      rw [h0d.fderiv] at hz
      change (η_L_A6 / 8) * ζ 0 = 0 at hz
      exact (mul_eq_zero.mp hz).resolve_left (by unfold η_L_A6; norm_num)
    have hs_d : HasFDerivAt (fun q : Euc 3 × Euc 2 => 1 + (η_L_A6 / 16) * q.2 1) ((η_L_A6 / 16) • pv 1) (w.1, v) := by
      have h := (hasFDerivAt_const (1 : ℝ) (w.1, v)).add ((pv 1).hasFDerivAt.const_mul (η_L_A6 / 16))
      rw [zero_add] at h; exact h
    let σ : ℝ := (η_L_A6 / 16) * ζ 1 / s
    -- Coord 3: `da = -σ * a`!
    have hda : da = -σ * a := by
      have h3d : HasFDerivAt (fun q : Euc 3 × Euc 2 => L_base_euc_A6 q 3)
          (-((R_L_A6 * (1 + (η_L_A6 / 16) * v 1)) • (D⁻¹ • pw 0 + (-(w.1 0 / D ^ 2)) •
              ((fderiv ℝ D_L_A6 w.1).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2)))) +
            (w.1 0 / D_L_A6 w.1) • (R_L_A6 • ((η_L_A6 / 16) • pv 1)))) (w.1, v) :=
        (HasFDerivAt.mul (hs_d.const_mul R_L_A6) (hq_d 0)).neg
      have hz := hcoord_zero 3
      rw [h3d.fderiv] at hz
      simp only [neg_apply, add_apply, smul_apply, smul_eq_mul] at hz
      rw [hq_val 0] at hz
      change -(R_L_A6 * s * da + a * (R_L_A6 * ((η_L_A6 / 16) * ζ 1))) = 0 at hz
      have hR := R_L_A6_pos.ne'
      have hs_ne := hs.ne'
      have hcancel : s * da + a * ((η_L_A6 / 16) * ζ 1) = 0 :=
        mul_left_cancel₀ hR (by linarith)
      dsimp only [σ]; field_simp [hs_ne]; linarith
    -- Coord 2: `dc = -σ * c`!
    have hdc : dc = -σ * c := by
      have h2d : HasFDerivAt (fun q : Euc 3 × Euc 2 => L_base_euc_A6 q 2)
          ((R_L_A6 * (1 + (η_L_A6 / 16) * v 1)) • (D⁻¹ • pw 2 + (-(w.1 2 / D ^ 2)) •
              ((fderiv ℝ D_L_A6 w.1).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2)))) +
            (w.1 2 / D_L_A6 w.1) • (R_L_A6 • ((η_L_A6 / 16) • pv 1))) (w.1, v) :=
        HasFDerivAt.mul (hs_d.const_mul R_L_A6) (hq_d 2)
      have hz := hcoord_zero 2
      rw [h2d.fderiv] at hz
      simp only [add_apply, smul_apply, smul_eq_mul] at hz
      rw [hq_val 2] at hz
      change R_L_A6 * s * dc + c * (R_L_A6 * ((η_L_A6 / 16) * ζ 1)) = 0 at hz
      have hR := R_L_A6_pos.ne'
      have hs_ne := hs.ne'
      have hcancel : s * dc + c * ((η_L_A6 / 16) * ζ 1) = 0 :=
        mul_left_cancel₀ hR (by linarith)
      dsimp only [σ]; field_simp [hs_ne]; linarith
    -- Coord 1: `f1Deriv b * db = -σ * f1 b`!
    have hdb : f1Deriv_L_A6 b * db = -σ * f1_L_A6 b := by
      have hx0_d : HasFDerivAt (fun q : Euc 3 × Euc 2 => (η_L_A6 / 8) * q.2 0) ((η_L_A6 / 8) • pv 0) (w.1, v) :=
        (pv 0).hasFDerivAt.const_mul (η_L_A6 / 8)
      have hx0sq_d : HasFDerivAt (fun q : Euc 3 × Euc 2 => ((η_L_A6 / 8) * q.2 0) ^ 2)
          ((2 * ((η_L_A6 / 8) * v 0)) • ((η_L_A6 / 8) • pv 0)) (w.1, v) := by
        have hm := HasFDerivAt.mul hx0_d hx0_d
        have hfn : (fun q : Euc 3 × Euc 2 => ((η_L_A6 / 8) * q.2 0) ^ 2) =
            (fun q => (η_L_A6 / 8) * q.2 0) * fun q => (η_L_A6 / 8) * q.2 0 := funext fun _ => sq _
        have hL : (2 * ((η_L_A6 / 8) * v 0)) • ((η_L_A6 / 8) • pv 0) =
            ((η_L_A6 / 8) * v 0) • ((η_L_A6 / 8) • pv 0) + ((η_L_A6 / 8) * v 0) • ((η_L_A6 / 8) • pv 0) := by
          apply ContinuousLinearMap.ext; intro q
          simp only [add_apply, smul_apply, smul_eq_mul]; ring
        rw [hfn, hL]; exact hm
      have hf1_d := (hasDerivAt_f1_L_A6 (w.1 1 / D_L_A6 w.1)).comp_hasFDerivAt (w.1, v) (hq_d 1)
      have h1d : HasFDerivAt (fun q : Euc 3 × Euc 2 => L_base_euc_A6 q 1)
          ((0 - (2 : ℝ) • ((2 * ((η_L_A6 / 8) * v 0)) • ((η_L_A6 / 8) • pv 0))) +
            (f1_L_A6 b • ((η_L_A6 / 16) • pv 1) +
              (1 + (η_L_A6 / 16) * v 1) • (f1Deriv_L_A6 b • (D⁻¹ • pw 1 + (-(w.1 1 / D ^ 2)) •
                ((fderiv ℝ D_L_A6 w.1).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2))))))) (w.1, v) :=
        ((hasFDerivAt_const (2 : ℝ) (w.1, v)).sub (hx0sq_d.const_mul 2)).add (HasFDerivAt.mul hf1_d hs_d)
      have hz := hcoord_zero 1
      rw [h1d.fderiv] at hz
      simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul] at hz
      rw [hq_val 1] at hz
      change 0 - 2 * (2 * (η_L_A6 / 8 * v 0) * (η_L_A6 / 8 * ζ 0)) +
        (f1_L_A6 b * ((η_L_A6 / 16) * ζ 1) + s * (f1Deriv_L_A6 b * db)) = 0 at hz
      rw [hζ0] at hz
      have hs_ne := hs.ne'
      dsimp only [σ]; field_simp [hs_ne]; linarith
    -- Differentiate the superellipsoid identity `(a² + c²)^m + (b²)^m = 1`!
    have hpow_zero :
        (m_L_A6 : ℝ) * (a ^ 2 + c ^ 2) ^ (m_L_A6 - 1) * (2 * a * da + 2 * c * dc) +
          (m_L_A6 : ℝ) * (b ^ 2) ^ (m_L_A6 - 1) * (2 * b * db) = 0 := by
      have hsq_d (j : Fin 3) : HasFDerivAt (fun q : Euc 3 × Euc 2 => (q.1 j / D_L_A6 q.1) ^ 2)
          ((2 * (w.1 j / D)) • (D⁻¹ • pw j + (-(w.1 j / D ^ 2)) •
            ((fderiv ℝ D_L_A6 w.1).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2))))) (w.1, v) := by
        have hm := HasFDerivAt.mul (hq_d j) (hq_d j)
        have hfn : (fun q : Euc 3 × Euc 2 => (q.1 j / D_L_A6 q.1) ^ 2) =
            (fun q => q.1 j / D_L_A6 q.1) * fun q => q.1 j / D_L_A6 q.1 := funext fun _ => sq _
        have hL : (2 * (w.1 j / D)) • (D⁻¹ • pw j + (-(w.1 j / D ^ 2)) •
              ((fderiv ℝ D_L_A6 w.1).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2)))) =
            (w.1 j / D_L_A6 w.1) • (D⁻¹ • pw j + (-(w.1 j / D ^ 2)) •
              ((fderiv ℝ D_L_A6 w.1).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2)))) +
            (w.1 j / D_L_A6 w.1) • (D⁻¹ • pw j + (-(w.1 j / D ^ 2)) •
              ((fderiv ℝ D_L_A6 w.1).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2)))) := by
          apply ContinuousLinearMap.ext; intro q
          simp only [add_apply, smul_apply, smul_eq_mul, D]; ring
        rw [hfn, hL]; exact hm
      have hac_d := (hsq_d 0).add (hsq_d 2)
      have hacm_d := HasDerivAt.comp_hasFDerivAt (w.1, v) (hasDerivAt_pow m_L_A6 (a ^ 2 + c ^ 2)) hac_d
      have hbm_d := HasDerivAt.comp_hasFDerivAt (w.1, v) (hasDerivAt_pow m_L_A6 (b ^ 2)) (hsq_d 1)
      have hsum_d := hacm_d.add hbm_d
      have hev : (fun q : Euc 3 × Euc 2 =>
          ((q.1 0 / D_L_A6 q.1) ^ 2 + (q.1 2 / D_L_A6 q.1) ^ 2) ^ m_L_A6 +
            ((q.1 1 / D_L_A6 q.1) ^ 2) ^ m_L_A6) =ᶠ[𝓝 (w.1, v)] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_annularSphereDomain.mem_nhds (⟨hw_ne, trivial⟩ : (w.1, v) ∈ annularSphereDomain)] with q hq
        exact D_L_A6_eq_ident hq.1
      have hconst_d : HasFDerivAt (fun q : Euc 3 × Euc 2 =>
          ((q.1 0 / D_L_A6 q.1) ^ 2 + (q.1 2 / D_L_A6 q.1) ^ 2) ^ m_L_A6 +
            ((q.1 1 / D_L_A6 q.1) ^ 2) ^ m_L_A6) 0 (w.1, v) :=
        (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (w.1, v)).congr_of_eventuallyEq hev
      have hzero := hsum_d.unique hconst_d
      have hv0 := congrArg (fun L : Euc 3 × Euc 2 →L[ℝ] ℝ => L (ξ, ζ)) hzero
      simp only [add_apply, smul_apply, zero_apply, smul_eq_mul] at hv0
      rw [hq_val 0, hq_val 1, hq_val 2] at hv0
      change (m_L_A6 : ℝ) * (a ^ 2 + c ^ 2) ^ (m_L_A6 - 1) * (2 * a * da + 2 * c * dc) +
        (m_L_A6 : ℝ) * (b ^ 2) ^ (m_L_A6 - 1) * (2 * b * db) = 0 at hv0
      exact hv0
    -- Substitute `da = -σ a`, `dc = -σ c`, `f1Deriv b * db = -σ f1 b` → `σ = 0`!
    have hσ0 : σ = 0 := by
      have hm_pos : (0 : ℝ) < m_L_A6 := Nat.cast_pos.mpr (by have := m_L_A6_ge_two; omega)
      have hb_ge : -1 ≤ b := (abs_le.mp (D_L_A6_abs_b_le_one hw_ne)).1
      have hfd_ge : 1 / 16 ≤ f1Deriv_L_A6 b := f1Deriv_L_A6_pos hb_ge
      have hbf_ge : (3 / 8 : ℝ) * b ^ 2 ≤ b * f1_L_A6 b := f1_L_A6_mul_self_ge hb_ge
      have hpow_ac : (a ^ 2 + c ^ 2) ^ (m_L_A6 - 1) * (a ^ 2 + c ^ 2) = (a ^ 2 + c ^ 2) ^ m_L_A6 := by
        rw [← pow_succ, Nat.sub_add_cancel (by have := m_L_A6_ge_two; omega)]
      have hpow_b : (b ^ 2) ^ (m_L_A6 - 1) * b ^ 2 = (b ^ 2) ^ m_L_A6 := by
        rw [← pow_succ, Nat.sub_add_cancel (by have := m_L_A6_ge_two; omega)]
      have hmul : -2 * (m_L_A6 : ℝ) * σ *
          (f1Deriv_L_A6 b * (a ^ 2 + c ^ 2) ^ m_L_A6 + (b ^ 2) ^ (m_L_A6 - 1) * (b * f1_L_A6 b)) = 0 := by
        have hstep : f1Deriv_L_A6 b *
            ((m_L_A6 : ℝ) * (a ^ 2 + c ^ 2) ^ (m_L_A6 - 1) * (2 * a * da + 2 * c * dc) +
              (m_L_A6 : ℝ) * (b ^ 2) ^ (m_L_A6 - 1) * (2 * b * db)) = 0 := by rw [hpow_zero, mul_zero]
        rw [hda, hdc] at hstep
        have hrew : f1Deriv_L_A6 b *
            ((m_L_A6 : ℝ) * (a ^ 2 + c ^ 2) ^ (m_L_A6 - 1) * (2 * a * (-σ * a) + 2 * c * (-σ * c)) +
              (m_L_A6 : ℝ) * (b ^ 2) ^ (m_L_A6 - 1) * (2 * b * db)) =
            -2 * (m_L_A6 : ℝ) * σ * (f1Deriv_L_A6 b * ((a ^ 2 + c ^ 2) ^ (m_L_A6 - 1) * (a ^ 2 + c ^ 2))) +
            2 * (m_L_A6 : ℝ) * (b ^ 2) ^ (m_L_A6 - 1) * (b * (f1Deriv_L_A6 b * db)) := by ring
        rw [hrew, hpow_ac, hdb] at hstep
        linarith
      have hbr_pos : 0 < f1Deriv_L_A6 b * (a ^ 2 + c ^ 2) ^ m_L_A6 +
          (b ^ 2) ^ (m_L_A6 - 1) * (b * f1_L_A6 b) := by
        have h1 : (1 / 16 : ℝ) * (a ^ 2 + c ^ 2) ^ m_L_A6 ≤ f1Deriv_L_A6 b * (a ^ 2 + c ^ 2) ^ m_L_A6 :=
          mul_le_mul_of_nonneg_right hfd_ge (by positivity)
        have h2 : (3 / 8 : ℝ) * (b ^ 2) ^ m_L_A6 ≤ (b ^ 2) ^ (m_L_A6 - 1) * (b * f1_L_A6 b) := by
          have h2' := mul_le_mul_of_nonneg_left hbf_ge (show 0 ≤ (b ^ 2) ^ (m_L_A6 - 1) by positivity)
          have h2eq : (b ^ 2) ^ (m_L_A6 - 1) * ((3 / 8 : ℝ) * b ^ 2) = (3 / 8 : ℝ) * (b ^ 2) ^ m_L_A6 := by
            rw [← hpow_b]; ring
          linarith only [h2', h2eq]
        have hid : (a ^ 2 + c ^ 2) ^ m_L_A6 + (b ^ 2) ^ m_L_A6 = 1 := D_L_A6_eq_ident hw_ne
        have hbm_nn : 0 ≤ (b ^ 2) ^ m_L_A6 := by positivity
        linarith only [h1, h2, hid, hbm_nn]
      have hfac := (mul_eq_zero.mp hmul).resolve_right hbr_pos.ne'
      have h2m : (-2 : ℝ) * m_L_A6 ≠ 0 := by linarith only [hm_pos]
      exact (mul_eq_zero.mp hfac).resolve_left h2m
    have hζ1 : ζ 1 = 0 := by
      dsimp only [σ] at hσ0
      have h0 := (div_eq_zero_iff.mp hσ0).resolve_right hs.ne'
      exact (mul_eq_zero.mp h0).resolve_left (by unfold η_L_A6; norm_num)
    have hda0 : da = 0 := by rw [hda, hσ0]; ring
    have hdc0 : dc = 0 := by rw [hdc, hσ0]; ring
    have hdb0 : db = 0 := by
      have hpos : (0 : ℝ) < f1Deriv_L_A6 b := lt_of_lt_of_le (by norm_num) (f1Deriv_L_A6_pos (abs_le.mp (D_L_A6_abs_b_le_one hw_ne)).1)
      rw [hσ0, neg_zero, zero_mul] at hdb
      exact (mul_eq_zero.mp hdb).resolve_left hpos.ne'
    have hξ_eq : ∀ j : Fin 3, ξ j = α * w.1 j := fun j => by
      fin_cases j
      · have h0 : (ξ 0 - α * w.1 0) / D = 0 := by
          have : (ξ 0 - α * w.1 0) / D = da := by dsimp only [da, a]; ring
          rw [this, hda0]
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hD.ne')
      · have h1 : (ξ 1 - α * w.1 1) / D = 0 := by
          have : (ξ 1 - α * w.1 1) / D = db := by dsimp only [db, b]; ring
          rw [this, hdb0]
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hD.ne')
      · have h2 : (ξ 2 - α * w.1 2) / D = 0 := by
          have : (ξ 2 - α * w.1 2) / D = dc := by dsimp only [dc, c]; ring
          rw [this, hdc0]
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp h2).resolve_right hD.ne')
    have horth := (sphereLocalParam4D_fderiv_inj_orth_A6 w hu).2
    have hα0 : α = 0 := by
      have hn : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
      have hξ0' := hξ_eq 0; have hξ1' := hξ_eq 1; have hξ2' := hξ_eq 2
      change w.1 0 * ξ 0 + w.1 1 * ξ 1 + w.1 2 * ξ 2 = 0 at horth
      rw [hξ0', hξ1', hξ2'] at horth
      have hmul : α * (w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2) = 0 := by linarith only [horth]
      rw [hn, mul_one] at hmul; exact hmul
    have hξ0 : ξ = 0 := by ext j; rw [hξ_eq j, hα0, zero_mul]; rfl
    have hhu0 : hu = 0 := (sphereLocalParam4D_fderiv_inj_orth_A6 w hu).1 hξ0
    ext i; fin_cases i
    · exact congrArg (fun u : Euc 2 => u 0) hhu0
    · exact congrArg (fun u : Euc 2 => u 1) hhu0
    · exact hζ0
    · exact hζ1
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Base `f₁`-superellipsoid Clifford torus `L_base_A6` on `SphereS2 × SphereS2`. -/
def L_base_A6 : AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ where
  framing :=
    { toFun := fun p => psiS2xS2_A6 (L_base_euc_A6 (p.1.1, p.2.1))
      continuous_toFun := psiS2xS2_A6_contMDiff.continuous.comp
        (L_base_euc_A6_contDiffOn.continuousOn.comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
          fun p => ⟨fun h0 => by
            have h := mem_sphere_zero_iff_norm.mp p.1.2
            change p.1.1 = 0 at h0; rw [h0, norm_zero] at h; norm_num at h, trivial⟩) }
  disjoint_K := Set.disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => by
    have hEq := L_base_euc_A6_injOn_ball2
      (x₁ := (a.1, a.2.1)) ⟨trivial, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp a.2.2).trans (by norm_num))⟩
      (x₂ := (b.1, b.2.1)) ⟨trivial, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp b.2.2).trans (by norm_num))⟩
      (psiS2xS2_A6_injective h)
    exact Prod.ext (Prod.mk.inj hEq).1 (Subtype.ext (Prod.mk.inj hEq).2)⟩
  extMap := fun p => psiS2xS2_A6 (L_base_euc_A6 p)
  contMDiffOn_extMap := psiS2xS2_A6_contMDiff.comp_contMDiffOn L_base_euc_A6_contDiffOn.contMDiffOn
  extMap_eq := fun _ _ => rfl

lemma L_base_A6_framing_inj : Function.Injective L_base_A6.framing := fun a b h => by
  have hEq := L_base_euc_A6_injOn_ball2
    (x₁ := (a.1, a.2.1)) ⟨trivial, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp a.2.2).trans (by norm_num))⟩
    (x₂ := (b.1, b.2.1)) ⟨trivial, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp b.2.2).trans (by norm_num))⟩
    (psiS2xS2_A6_injective h)
  exact Prod.ext (Prod.mk.inj hEq).1 (Subtype.ext (Prod.mk.inj hEq).2)

lemma L_base_A6_bijective_fderiv (w : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (L_base_A6.framing (w, v)) ∘ annularSphereLocalFramedMap4D L_base_A6 w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) := by
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)
  let g : Euc4 → Euc4 := fun z => L_base_euc_A6 (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hg_z0 : g z₀ = L_base_euc_A6 (w.1, v.1) := by
    dsimp only [g, z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
  let ec := chartAt Euc4 (psiS2xS2_A6 (g z₀))
  have hcomp : chartAt Euc4 (L_base_A6.framing (w, v)) ∘ annularSphereLocalFramedMap4D L_base_A6 w =
      (ec ∘ psiS2xS2_A6) ∘ g := by
    funext z
    change chartAt Euc4 (psiS2xS2_A6 (L_base_euc_A6 (w.1, v.1))) (psiS2xS2_A6 (g z)) = ec (psiS2xS2_A6 (g z))
    rw [← hg_z0]
  have hd_psi : DifferentiableAt ℝ (ec ∘ psiS2xS2_A6) (g z₀) := by
    have hec := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (psiS2xS2_A6 (g z₀))
    have hmd := ((contMDiffOn_of_mem_maximalAtlas hec).contMDiffAt
      (ec.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (g z₀) psiS2xS2_A6_contMDiff.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
  have hd_g : DifferentiableAt ℝ g z₀ := by
    have hw_ne : w.1 ≠ 0 := fun h0 => by
      have h := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at h; norm_num at h
    have hφ_cd : ContDiff ℝ ∞ (sphereLocalParam4D w) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinus.comp
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
            (contDiff_pi.mpr fun i => by
              fin_cases i
              · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
              · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg))
    let E42 : Euc4 →L[ℝ] Euc 2 × Euc 2 := LinearMap.toContinuousLinearMap
      { toFun := euc4ToEuc2Prod
        map_add' := fun _ _ => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
        map_smul' := fun _ _ => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) }
    have hmap_cd : ContDiff ℝ ∞ (fun z : Euc4 => (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) :=
      (hφ_cd.comp (contDiff_fst.comp E42.contDiff)).prodMk (contDiff_snd.comp E42.contDiff)
    have hG_at : ContDiffAt ℝ ∞ L_base_euc_A6 (sphereLocalParam4D w (euc4ToEuc2Prod z₀).1, (euc4ToEuc2Prod z₀).2) := by
      rw [show (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D w from by dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4],
        sphereLocalParam4D_apply_coord]
      exact L_base_euc_A6_contDiffOn.contDiffAt (isOpen_annularSphereDomain.mem_nhds ⟨hw_ne, trivial⟩)
    exact (hG_at.comp z₀ hmap_cd.contDiffAt).differentiableAt (by simp)
  rw [hcomp, fderiv_comp z₀ hd_psi hd_g]
  exact (psiS2xS2_A6_bijective_fderiv (g z₀)).comp
    (L_base_euc_A6_bijective_fderiv w ((mem_closedBall_zero_iff.mp v.2).trans (by norm_num)))

lemma L_base_A6_not_mem_KW_of_lt_one {w : SphereS2} (hw : |w.1 2| < 1) (v : ClosedD2) :
    L_base_A6.framing (w, v) ∉ collar_A6.K_W := by
  have hw_ne : w.1 ≠ 0 := fun h0 => by
    have h := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at h; norm_num at h
  have hv := mem_closedBall_zero_iff.mp v.2
  have htb := L_base_euc_A6_mem_thinBox hw_ne hv
  rw [collar_A6_KW_eq]
  rintro ((hB | hA) | ⟨z, hzO, hEq⟩)
  · have h1 := ((psi_mem_belt_A6_iff _).mp hB).1; linarith [htb.2.1]
  · have hAeq := (psi_mem_att_A6_in_box_iff (by linarith [htb.1])
      (by rw [abs_lt]; constructor <;> linarith [htb.2.1, htb.2.2.1])
      (by nlinarith [htb.2.2.2])).mp hA
    have hs_pos : 0 < 1 + (η_L_A6 / 16) * v.1 1 := by
      have h1 : |v.1 1| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans hv
      have := (abs_le.mp h1).1; unfold η_L_A6 at *; linarith
    have hD_pos : 0 < D_L_A6 w.1 := D_L_A6_pos hw_ne
    have h0 : w.1 0 = 0 := by
      have h3 := hAeq.2
      change -(R_L_A6 * (1 + (η_L_A6 / 16) * v.1 1) * (w.1 0 / D_L_A6 w.1)) = 0 at h3
      have hdiv : w.1 0 / D_L_A6 w.1 = 0 := by
        have hfac : R_L_A6 * (1 + (η_L_A6 / 16) * v.1 1) ≠ 0 := (mul_pos R_L_A6_pos hs_pos).ne'
        have hzero : R_L_A6 * (1 + (η_L_A6 / 16) * v.1 1) * (w.1 0 / D_L_A6 w.1) = 0 := by linarith
        exact (mul_eq_zero.mp hzero).resolve_left hfac
      exact (div_eq_zero_iff.mp hdiv).resolve_right hD_pos.ne'
    have h1 : w.1 1 = 0 := by
      have hx1 := hAeq.1
      change 2 - 2 * ((η_L_A6 / 8) * v.1 0) ^ 2 + f1_L_A6 (w.1 1 / D_L_A6 w.1) * (1 + (η_L_A6 / 16) * v.1 1) =
        2 - 2 * ((η_L_A6 / 8) * v.1 0) ^ 2 at hx1
      have hf0 : f1_L_A6 (w.1 1 / D_L_A6 w.1) = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hs_pos.ne'
      have hb0 : w.1 1 / D_L_A6 w.1 = 0 := (f1_L_A6_eq_zero_iff (abs_le.mp (D_L_A6_abs_b_le_one hw_ne)).1).mp hf0
      exact (div_eq_zero_iff.mp hb0).resolve_right hD_pos.ne'
    have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
    rw [h0, h1] at hsq
    have : w.1 2 ^ 2 = 1 := by linarith
    rw [← sq_abs] at this
    nlinarith [abs_nonneg (w.1 2)]
  · have hz_eq : z = L_base_euc_A6 (w.1, v.1) := psiS2xS2_A6_injective hEq
    rw [hz_eq] at hzO
    exact L_base_euc_A6_not_mem_outerCollar hw_ne hv ⟨hzO.1, hzO.2.le⟩

/-! ## Section 3 — Parametrized `L_of_params_A6` & `Step3PreparedNeckInput5D` -/

/-- Orientation-preserving latitude stretch `SmoothS2Diffeo` for `sphereLatStretch δ⁻¹`. -/
def latStretchDiffeo_A6 {δ : ℝ} (hδ : 0 < δ) : SmoothS2Diffeo :=
  (exists_sphereLatStretchDiffeo (inv_pos.mpr hδ)).choose

lemma latStretchDiffeo_A6_toFun {δ : ℝ} (hδ : 0 < δ) (w : Euc 3) :
    (latStretchDiffeo_A6 hδ).toFun w = sphereLatStretch δ⁻¹ w :=
  (exists_sphereLatStretchDiffeo (inv_pos.mpr hδ)).choose_spec.1 w

/-- Parametrized Clifford torus `L(δ, r_L) = (L_base_A6.reparamS2 (sphereLatStretch δ⁻¹)).shiftFrame 0 r_L`. -/
def L_of_params_A6 {δ r_L : ℝ} (hδ : 0 < δ) (hrL : 0 < r_L) (hrL_le : r_L ≤ 1) :
    AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ :=
  (L_base_A6.reparamS2 (latStretchDiffeo_A6 hδ)).shiftFrame 0 r_L hrL (by simpa using hrL_le)

lemma L_of_params_A6_core {δ r_L : ℝ} (hδ : 0 < δ) (hrL : 0 < r_L) (hrL_le : r_L ≤ 1) (w : SphereS2) :
    (L_of_params_A6 hδ hrL hrL_le).core w =
      psiS2xS2_A6 (L_base_euc_A6 (sphereLatStretch δ⁻¹ w.1, 0)) := by
  change psiS2xS2_A6 (L_base_euc_A6 ((latStretchDiffeo_A6 hδ).toFun w.1, 0 + r_L • 0)) = _
  rw [latStretchDiffeo_A6_toFun hδ, smul_zero, add_zero]

lemma L_of_params_A6_extMap {δ r_L : ℝ} (hδ : 0 < δ) (hrL : 0 < r_L) (hrL_le : r_L ≤ 1) (p : Euc 3 × Euc 2) :
    (L_of_params_A6 hδ hrL hrL_le).extMap p =
      psiS2xS2_A6 (L_base_euc_A6 (sphereLatStretch δ⁻¹ (unitVec3 p.1), r_L • p.2)) := by
  change psiS2xS2_A6 (L_base_euc_A6 ((latStretchDiffeo_A6 hδ).toFun (unitVec3 p.1), 0 + r_L • p.2)) = _
  rw [latStretchDiffeo_A6_toFun hδ, zero_add]

/-- Concrete nullhomotopy `H_L : closedBall 0 1 → S² × S²` coning `L_of_params_A6` to `0` in `Euc4`. -/
def H_L_of_params_A6 {δ r_L : ℝ} (hδ : 0 < δ) (_hrL : 0 < r_L) (_hrL_le : r_L ≤ 1) :
    C(Metric.closedBall (0 : Euc 3) 1, SphereS2 × SphereS2) :=
  let H_euc : Euc 3 → Euc4 := fun y =>
    if y = 0 then 0 else ‖y‖ • L_base_euc_A6 (sphereLatStretch δ⁻¹ (unitVec3 y), 0)
  have hH_cont : Continuous H_euc := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · subst hy
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / 10, by positivity, fun x hx => ?_⟩
      change dist (H_euc x) (H_euc 0) < ε
      have h0 : H_euc 0 = 0 := by simp [H_euc]
      rw [h0, dist_zero_right]
      by_cases hx0 : x = 0
      · subst hx0; rw [h0, norm_zero]; exact hε
      · have hval : H_euc x = ‖x‖ • L_base_euc_A6 (sphereLatStretch δ⁻¹ (unitVec3 x), 0) := by
          simp [H_euc, hx0]
        rw [hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
        have hu_mem : unitVec3 x ∈ SphereS2 := unitVec3_mem_sphere hx0
        have hs_mem : sphereLatStretch δ⁻¹ (unitVec3 x) ∈ SphereS2 :=
          sphereLatStretch_mem_sphere (inv_pos.mpr hδ) (w := ⟨unitVec3 x, hu_mem⟩)
        have hs_ne : sphereLatStretch δ⁻¹ (unitVec3 x) ≠ 0 := fun h => by
          have h1 := mem_sphere_zero_iff_norm.mp hs_mem; rw [h, norm_zero] at h1; norm_num at h1
        have htb := L_base_euc_A6_mem_thinBox hs_ne (by rw [norm_zero]; norm_num)
        have hbn : ‖L_base_euc_A6 (sphereLatStretch δ⁻¹ (unitVec3 x), 0)‖ ≤ 5 := by
          have hsq : ‖L_base_euc_A6 (sphereLatStretch δ⁻¹ (unitVec3 x), 0)‖ ^ 2 ≤ 25 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp only [Real.norm_eq_abs, sq_abs]
            have h0' : L_base_euc_A6 (sphereLatStretch δ⁻¹ (unitVec3 x), 0) 0 ^ 2 < 1 := by
              rw [← sq_abs]; nlinarith [htb.1, abs_nonneg (L_base_euc_A6 (sphereLatStretch δ⁻¹ (unitVec3 x), 0) 0)]
            have h1' : L_base_euc_A6 (sphereLatStretch δ⁻¹ (unitVec3 x), 0) 1 ^ 2 < 16 := by
              nlinarith [htb.2.1, htb.2.2.1]
            nlinarith [htb.2.2.2]
          nlinarith [norm_nonneg (L_base_euc_A6 (sphereLatStretch δ⁻¹ (unitVec3 x), 0))]
        rw [dist_zero_right] at hx
        nlinarith [norm_nonneg x]
    · have hcont_at : ContinuousAt (fun x : Euc 3 => ‖x‖ • L_base_euc_A6 (sphereLatStretch δ⁻¹ (unitVec3 x), 0)) y := by
        have hu_mem : unitVec3 y ∈ SphereS2 := unitVec3_mem_sphere hy
        have hs_mem : sphereLatStretch δ⁻¹ (unitVec3 y) ∈ SphereS2 :=
          sphereLatStretch_mem_sphere (inv_pos.mpr hδ) (w := ⟨unitVec3 y, hu_mem⟩)
        have hs_ne : sphereLatStretch δ⁻¹ (unitVec3 y) ≠ 0 := fun h => by
          have h1 := mem_sphere_zero_iff_norm.mp hs_mem; rw [h, norm_zero] at h1; norm_num at h1
        have hL_at : ContinuousAt L_base_euc_A6 (sphereLatStretch δ⁻¹ (unitVec3 y), 0) :=
          (L_base_euc_A6_contDiffOn.contDiffAt
            (isOpen_annularSphereDomain.mem_nhds (⟨hs_ne, trivial⟩ : (sphereLatStretch δ⁻¹ (unitVec3 y), (0 : Euc 2)) ∈ annularSphereDomain))).continuousAt
        have hstr_at : ContinuousAt (fun x : Euc 3 => sphereLatStretch δ⁻¹ (unitVec3 x)) y := by
          have h1 : ContDiffAt ℝ ∞ (latStretchDiffeo_A6 hδ).toFun (unitVec3 y) :=
            (latStretchDiffeo_A6 hδ).contDiffAt_toFun ⟨unitVec3 y, hu_mem⟩
          have heq : (fun x : Euc 3 => sphereLatStretch δ⁻¹ (unitVec3 x)) =
              (latStretchDiffeo_A6 hδ).toFun ∘ unitVec3 := funext fun x => (latStretchDiffeo_A6_toFun hδ _).symm
          rw [heq]
          exact h1.continuousAt.comp (contDiffAt_unitVec3 hy).continuousAt
        have hprod_at : ContinuousAt (fun x : Euc 3 => (sphereLatStretch δ⁻¹ (unitVec3 x), (0 : Euc 2))) y :=
          hstr_at.prodMk continuousAt_const
        exact continuous_norm.continuousAt.smul (ContinuousAt.comp (f := fun x : Euc 3 => (sphereLatStretch δ⁻¹ (unitVec3 x), (0 : Euc 2))) hL_at hprod_at)
      have hev : H_euc =ᶠ[𝓝 y] fun x => ‖x‖ • L_base_euc_A6 (sphereLatStretch δ⁻¹ (unitVec3 x), 0) := by
        filter_upwards [isOpen_ne.mem_nhds hy] with x hx
        simp [H_euc, hx]
      exact hcont_at.congr hev.symm
  ⟨fun y => psiS2xS2_A6 (H_euc y.1), psiS2xS2_A6_contMDiff.continuous.comp (hH_cont.comp continuous_subtype_val)⟩

private def u0_disc_A6 : ClosedD2 :=
  ⟨WithLp.toLp 2 ![0, 1 - 4 * η_L_A6], by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_le_one]
    unfold η_L_A6; norm_num⟩

private def w0_L_A6 : SphereS2 :=
  ⟨WithLp.toLp 2 ![0, -1, 0], by
    rw [SphereS2, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp⟩

private lemma sphereLatStretch_w0_A6 (c : ℝ) :
    sphereLatStretch c w0_L_A6.1 = w0_L_A6.1 := by
  ext i; fin_cases i
  · change (0 : ℝ) / Real.sqrt (0 ^ 2 + (-1) ^ 2 + (c * 0) ^ 2) = 0; simp
  · change (-1 : ℝ) / Real.sqrt (0 ^ 2 + (-1) ^ 2 + (c * 0) ^ 2) = -1; simp
  · change (c * 0) / Real.sqrt (0 ^ 2 + (-1) ^ 2 + (c * 0) ^ 2) = 0; simp

private lemma hasFDerivAt_mul_fn_A6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' L : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hL : ∀ v, L v = f x * g' v + g x * f' v) :
    HasFDerivAt (fun u => f u * g u) L x := by
  have hEq : L = f x • g' + g x • f' :=
    ContinuousLinearMap.ext fun v => by simpa [add_apply, smul_apply, smul_eq_mul] using hL v
  rw [hEq]; exact hf.mul hg

private lemma sphereS2HemispherePlus_hasFDerivAt_u0_A6 :
    let u0_w : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), -1]
    HasFDerivAt sphereS2HemispherePlus
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun h : Euc 2 => WithLp.toLp 2 ![h 0, 0, h 1]
           map_add' := fun _ _ => by ext i; fin_cases i <;> simp
           map_smul' := fun _ _ => by ext i; fin_cases i <;> simp } : Euc 2 →ₗ[ℝ] Euc 3)) u0_w := by
  let u0_w : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), -1]
  let e0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let e1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have he0 : HasFDerivAt (fun u : Euc 2 => u 0) e0 u0_w := e0.hasFDerivAt
  have he1 : HasFDerivAt (fun u : Euc 2 => u 1) e1 u0_w := e1.hasFDerivAt
  have hu00 : u0_w 0 = 0 := rfl
  have hu01 : u0_w 1 = -1 := rfl
  have h0s : HasFDerivAt (fun u : Euc 2 => u 0 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) u0_w := by
    have hfn : (fun u : Euc 2 => u 0 ^ 2) = fun u => u 0 * u 0 := funext fun _ => sq _
    rw [hfn]; exact hasFDerivAt_mul_fn_A6 he0 he0 fun v => by simp [hu00]
  have h1s : HasFDerivAt (fun u : Euc 2 => u 1 ^ 2) ((-2 : ℝ) • e1) u0_w := by
    have hfn : (fun u : Euc 2 => u 1 ^ 2) = fun u => u 1 * u 1 := funext fun _ => sq _
    rw [hfn]; exact hasFDerivAt_mul_fn_A6 he1 he1 fun v => by simp [hu01]; ring
  have hden_d : HasFDerivAt stereoDenom ((-2 : ℝ) • e1) u0_w := by
    have hsum : HasFDerivAt (fun u : Euc 2 => 1 + u 0 ^ 2 + u 1 ^ 2) (0 + 0 + (-2 : ℝ) • e1) u0_w :=
      ((hasFDerivAt_const (1 : ℝ) u0_w).add h0s).add h1s
    rw [zero_add, zero_add] at hsum; exact hsum
  have hden_val : stereoDenom u0_w = 2 := by unfold stereoDenom u0_w; norm_num
  have hden_inv : HasFDerivAt (fun u : Euc 2 => (stereoDenom u)⁻¹) ((1 / 2 : ℝ) • e1) u0_w := by
    have h := HasDerivAt.comp_hasFDerivAt u0_w (hasDerivAt_inv (show stereoDenom u0_w ≠ 0 by rw [hden_val]; norm_num)) hden_d
    have hL : (1 / 2 : ℝ) • e1 = (-(stereoDenom u0_w ^ 2)⁻¹) • ((-2 : ℝ) • e1) :=
      ContinuousLinearMap.ext fun v => by simp [hden_val]; ring
    rw [hL]; exact h
  have hc0 : HasFDerivAt (fun u : Euc 2 => sphereS2HemispherePlus u 0) e0 u0_w := by
    have hfn : (fun u : Euc 2 => sphereS2HemispherePlus u 0) = fun u => (2 * u 0) * (stereoDenom u)⁻¹ :=
      funext fun u => div_eq_mul_inv _ _
    rw [hfn]; exact hasFDerivAt_mul_fn_A6 (he0.const_mul 2) hden_inv fun v => by simp [hu00, hden_val]
  have hc1 : HasFDerivAt (fun u : Euc 2 => sphereS2HemispherePlus u 1) (0 : Euc 2 →L[ℝ] ℝ) u0_w := by
    have hfn : (fun u : Euc 2 => sphereS2HemispherePlus u 1) = fun u => (2 * u 1) * (stereoDenom u)⁻¹ :=
      funext fun u => div_eq_mul_inv _ _
    rw [hfn]; exact hasFDerivAt_mul_fn_A6 (he1.const_mul 2) hden_inv fun v => by simp [hu01, hden_val]
  have hc2 : HasFDerivAt (fun u : Euc 2 => sphereS2HemispherePlus u 2) e1 u0_w := by
    have hnum : HasFDerivAt (fun u : Euc 2 => 1 - u 0 ^ 2 - u 1 ^ 2) (0 - 0 - (-2 : ℝ) • e1) u0_w :=
      ((hasFDerivAt_const (1 : ℝ) u0_w).sub h0s).sub h1s
    have hnum' : HasFDerivAt (fun u : Euc 2 => 1 - u 0 ^ 2 - u 1 ^ 2) ((2 : ℝ) • e1) u0_w := by
      have hL : (2 : ℝ) • e1 = 0 - 0 - (-2 : ℝ) • e1 :=
        ContinuousLinearMap.ext fun v => by simp
      rw [hL]; exact hnum
    have hfn : (fun u : Euc 2 => sphereS2HemispherePlus u 2) = fun u => (1 - u 0 ^ 2 - u 1 ^ 2) * (stereoDenom u)⁻¹ :=
      funext fun u => div_eq_mul_inv _ _
    rw [hfn]; exact hasFDerivAt_mul_fn_A6 hnum' hden_inv fun v => by simp [hu00, hu01, hden_val]
  have hpi : HasFDerivAt (fun u : Euc 2 => fun i : Fin 3 => sphereS2HemispherePlus u i)
      (ContinuousLinearMap.pi fun i : Fin 3 => match i with | 0 => e0 | 1 => 0 | 2 => e1) u0_w :=
    hasFDerivAt_pi.mpr fun i => by fin_cases i; exact hc0; exact hc1; exact hc2
  have htot := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp u0_w hpi
  have hL : LinearMap.toContinuousLinearMap
      ({ toFun := fun h : Euc 2 => WithLp.toLp 2 ![h 0, 0, h 1]
         map_add' := fun _ _ => by ext i; fin_cases i <;> simp
         map_smul' := fun _ _ => by ext i; fin_cases i <;> simp } : Euc 2 →ₗ[ℝ] Euc 3) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 => match i with | 0 => e0 | 1 => 0 | 2 => e1) :=
    ContinuousLinearMap.ext fun h => by ext i; fin_cases i <;> rfl
  rw [hL]; exact htot

private lemma sphereLatStretch_hemi_hasFDerivAt_u0_A6 (δ : ℝ) :
    let u0_w : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), -1]
    HasFDerivAt (fun u : Euc 2 => sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun h : Euc 2 => WithLp.toLp 2 ![h 0, 0, δ⁻¹ * h 1]
           map_add' := fun _ _ => by ext i; fin_cases i <;> (simp; try ring)
           map_smul' := fun _ _ => by ext i; fin_cases i <;> (simp; try ring) } : Euc 2 →ₗ[ℝ] Euc 3)) u0_w := by
  let u0_w : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), -1]
  have hsp_u0 : sphereS2HemispherePlus u0_w = w0_L_A6.1 := by
    ext i; fin_cases i <;> (simp [sphereS2HemispherePlus, stereoDenom, u0_w, w0_L_A6]; try norm_num)
  have hsp0 : sphereS2HemispherePlus u0_w 0 = 0 := by rw [hsp_u0]; rfl
  have hsp1 : sphereS2HemispherePlus u0_w 1 = -1 := by rw [hsp_u0]; rfl
  have hsp2 : sphereS2HemispherePlus u0_w 2 = 0 := by rw [hsp_u0]; rfl
  have hrad_val : sphereS2HemispherePlus u0_w 0 ^ 2 + sphereS2HemispherePlus u0_w 1 ^ 2 +
      (δ⁻¹ * sphereS2HemispherePlus u0_w 2) ^ 2 = 1 := by rw [hsp0, hsp1, hsp2]; norm_num
  let Lsp : Euc 2 →L[ℝ] Euc 3 := LinearMap.toContinuousLinearMap
    ({ toFun := fun h : Euc 2 => WithLp.toLp 2 ![h 0, 0, h 1]
       map_add' := fun _ _ => by ext i; fin_cases i <;> simp
       map_smul' := fun _ _ => by ext i; fin_cases i <;> simp } : Euc 2 →ₗ[ℝ] Euc 3)
  have hsp_d : HasFDerivAt sphereS2HemispherePlus Lsp u0_w := sphereS2HemispherePlus_hasFDerivAt_u0_A6
  have hc0 : HasFDerivAt (fun u : Euc 2 => sphereS2HemispherePlus u 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u0_w := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp u0_w hsp_d
    have hL : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp Lsp :=
      ContinuousLinearMap.ext fun v => rfl
    rw [hL]; exact h
  have hc1 : HasFDerivAt (fun u : Euc 2 => sphereS2HemispherePlus u 1) (0 : Euc 2 →L[ℝ] ℝ) u0_w := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp u0_w hsp_d
    have hL : (0 : Euc 2 →L[ℝ] ℝ) = (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp Lsp :=
      ContinuousLinearMap.ext fun v => rfl
    rw [hL]; exact h
  have hc2 : HasFDerivAt (fun u : Euc 2 => sphereS2HemispherePlus u 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u0_w := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp u0_w hsp_d
    have hL : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) =
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp Lsp :=
      ContinuousLinearMap.ext fun v => rfl
    rw [hL]; exact h
  have hsq0 : HasFDerivAt (fun u : Euc 2 => sphereS2HemispherePlus u 0 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) u0_w := by
    have hfn : (fun u : Euc 2 => sphereS2HemispherePlus u 0 ^ 2) =
        fun u => sphereS2HemispherePlus u 0 * sphereS2HemispherePlus u 0 := funext fun _ => sq _
    rw [hfn]; exact hasFDerivAt_mul_fn_A6 hc0 hc0 fun v => by simp [hsp0]
  have hsq1 : HasFDerivAt (fun u : Euc 2 => sphereS2HemispherePlus u 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) u0_w := by
    have hfn : (fun u : Euc 2 => sphereS2HemispherePlus u 1 ^ 2) =
        fun u => sphereS2HemispherePlus u 1 * sphereS2HemispherePlus u 1 := funext fun _ => sq _
    rw [hfn]; exact hasFDerivAt_mul_fn_A6 hc1 hc1 fun v => by simp
  have hsq2 : HasFDerivAt (fun u : Euc 2 => (δ⁻¹ * sphereS2HemispherePlus u 2) ^ 2) (0 : Euc 2 →L[ℝ] ℝ) u0_w := by
    have hfn : (fun u : Euc 2 => (δ⁻¹ * sphereS2HemispherePlus u 2) ^ 2) =
        fun u => (δ⁻¹ * sphereS2HemispherePlus u 2) * (δ⁻¹ * sphereS2HemispherePlus u 2) := funext fun _ => sq _
    rw [hfn]; exact hasFDerivAt_mul_fn_A6 (hc2.const_mul δ⁻¹) (hc2.const_mul δ⁻¹) fun v => by simp [hsp2]
  have hrad_d : HasFDerivAt (fun u : Euc 2 =>
      Real.sqrt (sphereS2HemispherePlus u 0 ^ 2 + sphereS2HemispherePlus u 1 ^ 2 +
        (δ⁻¹ * sphereS2HemispherePlus u 2) ^ 2)) (0 : Euc 2 →L[ℝ] ℝ) u0_w := by
    have hsum : HasFDerivAt (fun u : Euc 2 => sphereS2HemispherePlus u 0 ^ 2 + sphereS2HemispherePlus u 1 ^ 2 +
        (δ⁻¹ * sphereS2HemispherePlus u 2) ^ 2) (0 + 0 + 0) u0_w := (hsq0.add hsq1).add hsq2
    rw [add_zero, add_zero] at hsum
    have hsq := HasDerivAt.comp_hasFDerivAt u0_w (Real.hasDerivAt_sqrt (by rw [hrad_val]; norm_num)) hsum
    rw [smul_zero] at hsq; exact hsq
  have hrad_inv : HasFDerivAt (fun u : Euc 2 =>
      (Real.sqrt (sphereS2HemispherePlus u 0 ^ 2 + sphereS2HemispherePlus u 1 ^ 2 +
        (δ⁻¹ * sphereS2HemispherePlus u 2) ^ 2))⁻¹) (0 : Euc 2 →L[ℝ] ℝ) u0_w := by
    have h := HasDerivAt.comp_hasFDerivAt u0_w (hasDerivAt_inv (by rw [hrad_val, Real.sqrt_one]; norm_num)) hrad_d
    rw [smul_zero] at h; exact h
  have hsc0 : HasFDerivAt (fun u : Euc 2 => sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u) 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u0_w := by
    have hfn : (fun u : Euc 2 => sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u) 0) =
        fun u => sphereS2HemispherePlus u 0 *
          (Real.sqrt (sphereS2HemispherePlus u 0 ^ 2 + sphereS2HemispherePlus u 1 ^ 2 +
            (δ⁻¹ * sphereS2HemispherePlus u 2) ^ 2))⁻¹ := funext fun u => div_eq_mul_inv _ _
    rw [hfn]; exact hasFDerivAt_mul_fn_A6 hc0 hrad_inv fun v => by simp [hrad_val]
  have hsc1 : HasFDerivAt (fun u : Euc 2 => sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u) 1)
      (0 : Euc 2 →L[ℝ] ℝ) u0_w := by
    have hfn : (fun u : Euc 2 => sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u) 1) =
        fun u => sphereS2HemispherePlus u 1 *
          (Real.sqrt (sphereS2HemispherePlus u 0 ^ 2 + sphereS2HemispherePlus u 1 ^ 2 +
            (δ⁻¹ * sphereS2HemispherePlus u 2) ^ 2))⁻¹ := funext fun u => div_eq_mul_inv _ _
    rw [hfn]; exact hasFDerivAt_mul_fn_A6 hc1 hrad_inv fun v => by simp
  have hsc2 : HasFDerivAt (fun u : Euc 2 => sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u) 2)
      (δ⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u0_w := by
    have hfn : (fun u : Euc 2 => sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u) 2) =
        fun u => (δ⁻¹ * sphereS2HemispherePlus u 2) *
          (Real.sqrt (sphereS2HemispherePlus u 0 ^ 2 + sphereS2HemispherePlus u 1 ^ 2 +
            (δ⁻¹ * sphereS2HemispherePlus u 2) ^ 2))⁻¹ := funext fun u => div_eq_mul_inv _ _
    rw [hfn]; exact hasFDerivAt_mul_fn_A6 (hc2.const_mul δ⁻¹) hrad_inv fun v => by simp [hrad_val]
  have hpi : HasFDerivAt (fun u : Euc 2 => fun i : Fin 3 => sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u) i)
      (ContinuousLinearMap.pi fun i : Fin 3 => match i with
        | 0 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | 1 => (0 : Euc 2 →L[ℝ] ℝ)
        | 2 => δ⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u0_w :=
    hasFDerivAt_pi.mpr fun i => by fin_cases i; exact hsc0; exact hsc1; exact hsc2
  have htot := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp u0_w hpi
  have hL : LinearMap.toContinuousLinearMap
      ({ toFun := fun h : Euc 2 => WithLp.toLp 2 ![h 0, 0, δ⁻¹ * h 1]
         map_add' := fun _ _ => by ext i; fin_cases i <;> (simp; try ring)
         map_smul' := fun _ _ => by ext i; fin_cases i <;> (simp; try ring) } : Euc 2 →ₗ[ℝ] Euc 3) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 => match i with
          | 0 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          | 1 => (0 : Euc 2 →L[ℝ] ℝ)
          | 2 => δ⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
    ContinuousLinearMap.ext fun h => by ext i; fin_cases i <;> rfl
  rw [hL]; exact htot

private lemma L_disc_diag_A6 {δ r_L : ℝ} (hδ : 0 < δ) (hrL : 0 < r_L) (hrL_le : r_L ≤ 1) :
    ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
      |w₀.1 2| < 3 / 4 ∧
      (∀ (u : ClosedD2) (w : SphereS2), discCInf_A6.core u = (L_of_params_A6 hδ hrL hrL_le).core w ↔ u = u₀ ∧ w = w₀) ∧
      manifoldTransverseSign4D orientS2xS2_A6 (discCoreMap4D discCInf_A6)
        (annularSphereLocalCoreMap4D (L_of_params_A6 hδ hrL hrL_le) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0 := by
  refine ⟨u0_disc_A6, w0_L_A6, by change |(0 : ℝ)| < 3 / 4; norm_num, ?_, ?_⟩
  · intro u w
    constructor
    · intro hEq
      rw [discCInf_A6_core_eq, L_of_params_A6_core hδ hrL hrL_le] at hEq
      have hE := psiS2xS2_A6_injective hEq
      let s := sphereLatStretch δ⁻¹ w.1
      have hs_mem : s ∈ SphereS2 := sphereLatStretch_mem_sphere (inv_pos.mpr hδ) (w := w)
      have hs_ne : s ≠ 0 := fun h0 => by
        have h := mem_sphere_zero_iff_norm.mp hs_mem; rw [h0, norm_zero] at h; norm_num at h
      have hD : 0 < D_L_A6 s := D_L_A6_pos hs_ne
      have hu0 : u.1 0 = 0 := by
        have h := congrArg (fun z : Euc4 => z 0) hE
        change (1 / 8 : ℝ) * u.1 0 = (η_L_A6 / 8) * 0 at h; linarith
      have hs2 : s 2 = 0 := by
        have h := congrArg (fun z : Euc4 => z 2) hE
        change 0 = R_L_A6 * (1 + (η_L_A6 / 16) * 0) * (s 2 / D_L_A6 s) at h
        rw [mul_zero, add_zero, mul_one] at h
        have hdiv : s 2 / D_L_A6 s = 0 := (mul_eq_zero.mp h.symm).resolve_left R_L_A6_pos.ne'
        exact (div_eq_zero_iff.mp hdiv).resolve_right hD.ne'
      have hs0 : s 0 = 0 := by
        have h := congrArg (fun z : Euc4 => z 3) hE
        change 0 = -(R_L_A6 * (1 + (η_L_A6 / 16) * 0) * (s 0 / D_L_A6 s)) at h
        rw [mul_zero, add_zero, mul_one] at h
        have hdiv : s 0 / D_L_A6 s = 0 := (mul_eq_zero.mp (by linarith)).resolve_left R_L_A6_pos.ne'
        exact (div_eq_zero_iff.mp hdiv).resolve_right hD.ne'
      have hs_sq : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hs_mem)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
      rw [hs0, hs2] at hs_sq
      have hs1_pm : s 1 = 1 ∨ s 1 = -1 := sq_eq_one_iff.mp (by linarith)
      have hD1 : D_L_A6 s = 1 := by
        unfold D_L_A6; rw [hs0, hs2]
        have : s 1 ^ 2 = 1 := by linarith
        rw [this, zero_pow two_ne_zero, add_zero, zero_pow (by have := m_L_A6_ge_two; omega), zero_add,
          one_pow, Real.one_rpow]
      have hx1 := congrArg (fun z : Euc4 => z 1) hE
      change 3 / 2 + (1 / 8 : ℝ) * u.1 1 = 2 - 2 * ((η_L_A6 / 8) * 0) ^ 2 + f1_L_A6 (s 1 / D_L_A6 s) * (1 + (η_L_A6 / 16) * 0) at hx1
      rw [hD1, div_one] at hx1
      have hs1 : s 1 = -1 := by
        rcases hs1_pm with h1 | hm1
        · rw [h1] at hx1
          have hval : f1_L_A6 1 = 1 + η_L_A6 / 2 := by unfold f1_L_A6; ring
          have hu1_le : u.1 1 ≤ 1 := (abs_le.mp (by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u.1 (1 : Fin 2)).trans
              (mem_closedBall_zero_iff.mp u.2))).2
          unfold η_L_A6 at *; linarith
        · exact hm1
      have hu1 : u.1 1 = 1 - 4 * η_L_A6 := by
        rw [hs1] at hx1
        have hval : f1_L_A6 (-1) = -(3 / 8) - η_L_A6 / 2 := by unfold f1_L_A6; ring
        linarith
      have hu_eq : u = u0_disc_A6 := Subtype.ext (by ext i; fin_cases i; exact hu0; exact hu1)
      have hs_eq : (⟨s, hs_mem⟩ : SphereS2) = w0_L_A6 := Subtype.ext (by
        ext i; fin_cases i; exact hs0; exact hs1; exact hs2)
      have hw_eq : w = w0_L_A6 := by
        have h1 : (latStretchDiffeo_A6 hδ).toHomeomorph w = (latStretchDiffeo_A6 hδ).toHomeomorph w0_L_A6 := by
          apply Subtype.ext
          change (latStretchDiffeo_A6 hδ).toFun w.1 = (latStretchDiffeo_A6 hδ).toFun w0_L_A6.1
          rw [latStretchDiffeo_A6_toFun hδ, latStretchDiffeo_A6_toFun hδ, sphereLatStretch_w0_A6]
          exact congrArg Subtype.val hs_eq
        exact (latStretchDiffeo_A6 hδ).toHomeomorph.injective h1
      exact ⟨hu_eq, hw_eq⟩
    · rintro ⟨rfl, rfl⟩
      rw [discCInf_A6_core_eq, L_of_params_A6_core hδ hrL hrL_le, sphereLatStretch_w0_A6]
      congr 1
      have hD1 : D_L_A6 w0_L_A6.1 = 1 := by
        unfold D_L_A6 w0_L_A6
        simp [zero_pow (by have := m_L_A6_ge_two; omega : m_L_A6 ≠ 0)]
      ext i; fin_cases i
      · change (1 / 8 : ℝ) * 0 = (η_L_A6 / 8) * 0; ring
      · change 3 / 2 + (1 / 8 : ℝ) * (1 - 4 * η_L_A6) =
          2 - 2 * ((η_L_A6 / 8) * 0) ^ 2 + f1_L_A6 (-1 / D_L_A6 w0_L_A6.1) * (1 + (η_L_A6 / 16) * 0)
        rw [hD1]; unfold f1_L_A6; ring
      · change (0 : ℝ) = R_L_A6 * (1 + (η_L_A6 / 16) * 0) * (0 / D_L_A6 w0_L_A6.1); ring
      · change (0 : ℝ) = -(R_L_A6 * (1 + (η_L_A6 / 16) * 0) * (0 / D_L_A6 w0_L_A6.1)); ring
  · -- Transversality at `(u0_disc_A6, w0_L_A6)` in chart `s2xS2OrientChart_A6 true true`!
    let α := discCoreMap4D discCInf_A6
    let β := annularSphereLocalCoreMap4D (L_of_params_A6 hδ hrL hrL_le) w0_L_A6
    have hEq_pt : α u0_disc_A6.1 = β (sphereLocalCoord4D w0_L_A6) := by
      have h1 : α u0_disc_A6.1 = discCInf_A6.core u0_disc_A6 := by
        dsimp only [α, discCoreMap4D]; exact discCInf_A6.extMap_eq (u0_disc_A6, ⟨0, mem_closedBall_self zero_le_one⟩)
      have h2 : β (sphereLocalCoord4D w0_L_A6) = (L_of_params_A6 hδ hrL hrL_le).core w0_L_A6 := by
        dsimp only [β, annularSphereLocalCoreMap4D, annularLocalCoreMap4D]
        rw [sphereLocalParam4D_apply_coord]; exact (L_of_params_A6 hδ hrL hrL_le).extMap_eq w0_L_A6 ⟨0, mem_closedBall_self zero_le_one⟩
      rw [h1, h2, discCInf_A6_core_eq, L_of_params_A6_core hδ hrL hrL_le, sphereLatStretch_w0_A6]
      congr 1
      have hD1 : D_L_A6 w0_L_A6.1 = 1 := by
        unfold D_L_A6 w0_L_A6
        simp [zero_pow (by have := m_L_A6_ge_two; omega : m_L_A6 ≠ 0)]
      ext i; fin_cases i
      · change (1 / 8 : ℝ) * 0 = (η_L_A6 / 8) * 0; ring
      · change 3 / 2 + (1 / 8 : ℝ) * (1 - 4 * η_L_A6) =
          2 - 2 * ((η_L_A6 / 8) * 0) ^ 2 + f1_L_A6 (-1 / D_L_A6 w0_L_A6.1) * (1 + (η_L_A6 / 16) * 0)
        rw [hD1]; unfold f1_L_A6; ring
      · change (0 : ℝ) = R_L_A6 * (1 + (η_L_A6 / 16) * 0) * (0 / D_L_A6 w0_L_A6.1); ring
      · change (0 : ℝ) = -(R_L_A6 * (1 + (η_L_A6 / 16) * 0) * (0 / D_L_A6 w0_L_A6.1)); ring
    rw [manifoldTransverseSign4D_ne_zero_iff_transverse orientS2xS2_A6 hEq_pt]
    let e := s2xS2OrientChart_A6 true true
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) :=
      s2xS2OrientChart_A6_mem_maximalAtlas true true
    have hα_md : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α u0_disc_A6.1 := by
      have hα_eq : α = psiS2xS2_A6 ∘ whitneyInnerCoreEuc4 := funext discCInf_A6_coreMap_eq
      rw [hα_eq]; exact (psiS2xS2_A6_contMDiff.comp contDiff_whitneyInnerCoreEuc4.contMDiff).contMDiffAt
    have hβ_md : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β (sphereLocalCoord4D w0_L_A6) := by
      have h1 := contMDiff_annularSphereLocalFramedMap4D (L_of_params_A6 hδ hrL hrL_le) w0_L_A6
      let emb : Euc 2 →L[ℝ] Euc4 := LinearMap.toContinuousLinearMap
        { toFun := fun u => euc2ProdToEuc4 (u, 0)
          map_add' := fun _ _ => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          map_smul' := fun _ _ => by ext i; fin_cases i <;> simp [euc2ProdToEuc4] }
      have hβ_eq : β = annularSphereLocalFramedMap4D (L_of_params_A6 hδ hrL hrL_le) w0_L_A6 ∘ emb := by
        funext u
        change (L_of_params_A6 hδ hrL hrL_le).extMap (sphereLocalParam4D w0_L_A6 u, 0) =
          (L_of_params_A6 hδ hrL hrL_le).extMap (sphereLocalParam4D w0_L_A6 (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1,
            (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2)
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hβ_eq]
      exact (h1.comp emb.contDiff.contMDiff).contMDiffAt
    have hsrc1 : α u0_disc_A6.1 ∈ e.source := by
      change psiS2xS2_A6 _ ∈ e.source; exact e.map_target (by trivial)
    have hsrc2 : β (sphereLocalCoord4D w0_L_A6) ∈ e.source := hEq_pt ▸ hsrc1
    refine (isManifoldTransverseAt_iff_chart hα_md hβ_md he hsrc1 hsrc2).mpr ?_
    intro _
    -- Transfer through `swap : Euc4 ≃L[ℝ] Euc4` where `e ∘ psiS2xS2_A6 = swap`!
    let swap : Euc4 ≃L[ℝ] Euc4 :=
      ({ toFun := fun x => WithLp.toLp 2 ![x 0, x 3, x 1, x 2]
         invFun := fun y => WithLp.toLp 2 ![y 0, y 2, y 3, y 1]
         left_inv := fun x => by ext i; fin_cases i <;> rfl
         right_inv := fun y => by ext i; fin_cases i <;> rfl
         map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
         map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } : Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv
    have he_psi : ∀ x : Euc4, e (psiS2xS2_A6 x) = swap x := fun x => e.right_inv (by trivial)
    let fα : Euc 2 → Euc4 := whitneyInnerCoreEuc4
    let fβ : Euc 2 → Euc4 := fun u => L_base_euc_A6 (sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u), 0)
    have heα : (e ∘ α) = swap ∘ fα := funext fun u => by
      change e (discCoreMap4D discCInf_A6 u) = swap (whitneyInnerCoreEuc4 u)
      rw [discCInf_A6_coreMap_eq, he_psi]
    have heβ : (e ∘ β) = swap ∘ fβ := funext fun u => by
      change e ((L_of_params_A6 hδ hrL hrL_le).extMap (sphereLocalParam4D w0_L_A6 u, 0)) = _
      rw [L_of_params_A6_extMap hδ hrL hrL_le, smul_zero, he_psi]
      have hsp : sphereLocalParam4D w0_L_A6 u = sphereS2HemispherePlus u := by
        unfold sphereLocalParam4D w0_L_A6; simp
      rw [hsp, unitVec3_of_mem_sphere (sphereS2HemispherePlus_mem_sphere u)]; rfl
    have hu0_w : sphereLocalCoord4D w0_L_A6 = WithLp.toLp 2 ![(0 : ℝ), -1] := by
      unfold sphereLocalCoord4D w0_L_A6; ext i; fin_cases i <;> simp
    let Lα : Euc 2 →L[ℝ] Euc4 := LinearMap.toContinuousLinearMap
      ({ toFun := fun h : Euc 2 => WithLp.toLp 2 ![(1 / 8 : ℝ) * h 0, (1 / 8 : ℝ) * h 1, 0, 0]
         map_add' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring
         map_smul' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring } : Euc 2 →ₗ[ℝ] Euc4)
    have hfα_d : HasFDerivAt fα Lα u0_disc_A6.1 := by
      have haff : fα = fun u => Lα u + WithLp.toLp 2 ![(0 : ℝ), 3 / 2, 0, 0] := by
        funext u; ext i; fin_cases i <;> (simp [fα, whitneyInnerCoreEuc4, Lα]; try ring)
      rw [haff]
      have h := Lα.hasFDerivAt.add (hasFDerivAt_const (WithLp.toLp 2 ![(0 : ℝ), 3 / 2, 0, 0]) u0_disc_A6.1)
      rw [add_zero] at h; exact h
    -- Compute coords 2 and 3 of `fderiv ℝ fβ u0_w`!
    let u0_w : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), -1]
    have hsp_u0 : sphereS2HemispherePlus u0_w = w0_L_A6.1 := by
      ext i; fin_cases i <;> (simp [sphereS2HemispherePlus, stereoDenom, u0_w, w0_L_A6]; try norm_num)
    have hstr_d := sphereLatStretch_hemi_hasFDerivAt_u0_A6 δ
    -- Differentiability of `fβ` at `u0_w`, and exact coords 2 & 3 of `fderiv ℝ fβ u0_w`:
    have hfβ_diff : DifferentiableAt ℝ fβ u0_w := by
      have hw0_ne : w0_L_A6.1 ≠ 0 := by intro h0; have := congrArg (fun z : Euc 3 => z 1) h0; simp [w0_L_A6] at this
      have hval : sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u0_w) = w0_L_A6.1 := by
        rw [hsp_u0, sphereLatStretch_w0_A6 δ⁻¹]
      have hL := (L_base_euc_A6_contDiffOn.contDiffAt
        (isOpen_annularSphereDomain.mem_nhds (⟨hw0_ne, trivial⟩ : (w0_L_A6.1, (0 : Euc 2)) ∈ annularSphereDomain))).differentiableAt (by simp)
      have hL' : DifferentiableAt ℝ L_base_euc_A6 (sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u0_w), (0 : Euc 2)) := by
        rw [hval]; exact hL
      exact DifferentiableAt.comp
        (f := fun u : Euc 2 => (sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u), (0 : Euc 2)))
        u0_w hL' (hstr_d.differentiableAt.prodMk (differentiableAt_const (0 : Euc 2)))
    have hD_at_w0 : D_L_A6 (sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u0_w)) = 1 := by
      rw [hsp_u0, sphereLatStretch_w0_A6 δ⁻¹]
      unfold D_L_A6 w0_L_A6
      simp [zero_pow (by have := m_L_A6_ge_two; omega : m_L_A6 ≠ 0)]
    have hD_diff_u0 : DifferentiableAt ℝ (fun u : Euc 2 => D_L_A6 (sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u))) u0_w := by
      have hw0_ne : w0_L_A6.1 ≠ 0 := by intro h0; have := congrArg (fun z : Euc 3 => z 1) h0; simp [w0_L_A6] at this
      have hval : sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u0_w) = w0_L_A6.1 := by
        rw [hsp_u0, sphereLatStretch_w0_A6 δ⁻¹]
      have hD_at : DifferentiableAt ℝ D_L_A6 (sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u0_w)) := by
        rw [hval]; exact (D_L_A6_contDiffAt hw0_ne).differentiableAt (by simp)
      exact hD_at.comp u0_w hstr_d.differentiableAt
    have hDinv_diff_u0 : DifferentiableAt ℝ (fun u : Euc 2 => (D_L_A6 (sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u)))⁻¹) u0_w :=
      (HasDerivAt.comp_hasFDerivAt u0_w (hasDerivAt_inv (by rw [hD_at_w0]; norm_num)) hD_diff_u0.hasFDerivAt).differentiableAt
    have hfβ_c2 : ∀ h : Euc 2, (fderiv ℝ fβ u0_w h) 2 = R_L_A6 * δ⁻¹ * h 1 := fun h => by
      have hstr2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp u0_w hstr_d
      have hz2 : sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u0_w) 2 = 0 := by
        rw [hsp_u0, sphereLatStretch_w0_A6 δ⁻¹]; rfl
      have hprod_d : HasFDerivAt (fun u : Euc 2 => sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u) 2 *
          (D_L_A6 (sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u)))⁻¹)
          (δ⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u0_w :=
        hasFDerivAt_mul_fn_A6 hstr2 hDinv_diff_u0.hasFDerivAt fun v => by
          change δ⁻¹ * v 1 = _
          simp only [ContinuousLinearMap.comp_apply, hz2, zero_mul, zero_add, hD_at_w0, inv_one, one_mul]
          rfl
      have hfn : (fun u : Euc 2 => fβ u 2) =
          fun u => R_L_A6 * (sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u) 2 *
            (D_L_A6 (sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u)))⁻¹) := funext fun u => by
        change R_L_A6 * (1 + (η_L_A6 / 16) * 0) * (_ / _) = _; rw [mul_zero, add_zero, mul_one, div_eq_mul_inv]
      have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp u0_w hfβ_diff.hasFDerivAt).fderiv
      change fderiv ℝ (fun u : Euc 2 => fβ u 2) u0_w = _ at hproj
      have hEq_fd : fderiv ℝ (fun u : Euc 2 => fβ u 2) u0_w = R_L_A6 • (δ⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
        rw [hfn]; exact (hprod_d.const_mul R_L_A6).fderiv
      have hv := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L h) (hproj.symm.trans hEq_fd)
      change (fderiv ℝ fβ u0_w h) 2 = R_L_A6 * (δ⁻¹ * h 1) at hv
      rw [hv]; ring
    have hfβ_c3 : ∀ h : Euc 2, (fderiv ℝ fβ u0_w h) 3 = -R_L_A6 * h 0 := fun h => by
      have hstr0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp u0_w hstr_d
      have hz0 : sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u0_w) 0 = 0 := by
        rw [hsp_u0, sphereLatStretch_w0_A6 δ⁻¹]; rfl
      have hprod_d : HasFDerivAt (fun u : Euc 2 => sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u) 0 *
          (D_L_A6 (sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u)))⁻¹)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u0_w :=
        hasFDerivAt_mul_fn_A6 hstr0 hDinv_diff_u0.hasFDerivAt fun v => by
          change v 0 = _
          simp only [ContinuousLinearMap.comp_apply, hz0, zero_mul, zero_add, hD_at_w0, inv_one, one_mul]
          rfl
      have hfn : (fun u : Euc 2 => fβ u 3) =
          fun u => -(R_L_A6 * (sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u) 0 *
            (D_L_A6 (sphereLatStretch δ⁻¹ (sphereS2HemispherePlus u)))⁻¹)) := funext fun u => by
        change -(R_L_A6 * (1 + (η_L_A6 / 16) * 0) * (_ / _)) = _; rw [mul_zero, add_zero, mul_one, div_eq_mul_inv]
      have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp u0_w hfβ_diff.hasFDerivAt).fderiv
      change fderiv ℝ (fun u : Euc 2 => fβ u 3) u0_w = _ at hproj
      have hEq_fd : fderiv ℝ (fun u : Euc 2 => fβ u 3) u0_w = -(R_L_A6 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := by
        rw [hfn]; exact ((hprod_d.const_mul R_L_A6).neg).fderiv
      have hv := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L h) (hproj.symm.trans hEq_fd)
      change (fderiv ℝ fβ u0_w h) 3 = -(R_L_A6 * h 0) at hv
      rw [hv]; ring
    rw [heα, heβ, hu0_w,
      fderiv_comp u0_disc_A6.1 swap.differentiableAt hfα_d.differentiableAt,
      fderiv_comp u0_w swap.differentiableAt hfβ_diff,
      swap.hasFDerivAt.fderiv, swap.hasFDerivAt.fderiv, eq_top_iff]
    intro z _
    let w := swap.symm z
    let hβ : Euc 2 := WithLp.toLp 2 ![-w 3 / R_L_A6, δ * w 2 / R_L_A6]
    let yβ : Euc4 := fderiv ℝ fβ u0_w hβ
    let hα : Euc 2 := WithLp.toLp 2 ![8 * (w 0 - yβ 0), 8 * (w 1 - yβ 1)]
    have hsum_w : fderiv ℝ fα u0_disc_A6.1 hα + yβ = w := by
      rw [hfα_d.fderiv]
      have hc2 := hfβ_c2 hβ
      have hc3 := hfβ_c3 hβ
      ext i; fin_cases i
      · change (1 / 8 : ℝ) * (8 * (w 0 - yβ 0)) + yβ 0 = w 0; ring
      · change (1 / 8 : ℝ) * (8 * (w 1 - yβ 1)) + yβ 1 = w 1; ring
      · change 0 + yβ 2 = w 2; rw [zero_add]; dsimp only [yβ]; rw [hc2]
        change R_L_A6 * δ⁻¹ * (δ * w 2 / R_L_A6) = w 2; field_simp [R_L_A6_pos.ne', hδ.ne']
      · change 0 + yβ 3 = w 3; rw [zero_add]; dsimp only [yβ]; rw [hc3]
        change -R_L_A6 * (-w 3 / R_L_A6) = w 3; field_simp [R_L_A6_pos.ne']
    have hsum_z : swap (fderiv ℝ fα u0_disc_A6.1 hα) + swap (fderiv ℝ fβ u0_w hβ) = z := by
      rw [← swap.map_add, hsum_w, swap.apply_symm_apply]
    rw [← hsum_z]
    exact Submodule.add_mem_sup ⟨hα, rfl⟩ ⟨hβ, rfl⟩

/-- **Parametrized Prepared Step 3 Input (`mkPreparedInput_A6`)** on `(S² × S², orientS2xS2_A6, collar_A6, S_big_A6)`:
works for EVERY `δ > 0` and EVERY `r_L ∈ (0, 1]`, allowing Module 3 to pick `(δ, r_L)` freely after
the Euclidean neck blend chooses `ε` and `δ`! -/
def mkPreparedInput_A6 {δ r_L : ℝ} (hδ : 0 < δ) (hrL : 0 < r_L) (hrL_le : r_L ≤ 1) :
    Step3PreparedNeckInput5D orientS2xS2_A6 collar_A6 S_big_A6 where
  discCInf := fun _ => discCInf_A6
  L := fun _ => L_of_params_A6 hδ hrL hrL_le
  H_L := fun _ => H_L_of_params_A6 hδ hrL hrL_le
  disc_small := fun _ => hasControlDiameter_r_A6 _ _
  disc_bij := fun _ q => discCInf_A6_bij q
  disc_dp_open := fun _ x y hne hEq => (hne (discCInf_A6_core_inj hEq)).elim
  disc_fin_dp := fun _ => Set.finite_empty.subset fun q hq => (hq.1 (discCInf_A6_core_inj hq.2)).elim
  disc_disj_ne := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
  disc_int_disj := fun _ => discCInf_A6_int_disj
  disc_core_ext := fun _ => ⟨2, by norm_num, fun u _ _ => discCInf_A6_coreMap_eq u⟩
  disc_core_col := fun _ u _ => discCInf_A6_core_eq u
  disc_avoid_big := fun _ u hu => discCInf_A6_avoid_big u hu
  L_sub_big := fun _ => by
    rintro m ⟨⟨w, v⟩, rfl⟩
    have hmem : (L_of_params_A6 hδ hrL hrL_le).framing (w, v) ∈ Set.range L_base_A6.framing := by
      have h1 := (L_base_A6.reparamS2 (latStretchDiffeo_A6 hδ)).shiftFrame_range_subset 0 r_L hrL
        (by simpa using hrL_le) ⟨(w, v), rfl⟩
      rwa [L_base_A6.reparamS2_range_framing] at h1
    rcases hmem with ⟨⟨w', v'⟩, hEq⟩
    rw [← hEq]
    have hw'_ne : w'.1 ≠ 0 := fun h0 => by
      have h := mem_sphere_zero_iff_norm.mp w'.2; rw [h0, norm_zero] at h; norm_num at h
    exact ⟨L_base_euc_A6 (w'.1, v'.1), L_base_euc_A6_mem_bigCollar hw'_ne (mem_closedBall_zero_iff.mp v'.2), rfl⟩
  L_sub_thick := fun _ => by
    rintro m ⟨⟨w, v⟩, rfl⟩
    have hmem : (L_of_params_A6 hδ hrL hrL_le).framing (w, v) ∈ Set.range L_base_A6.framing := by
      have h1 := (L_base_A6.reparamS2 (latStretchDiffeo_A6 hδ)).shiftFrame_range_subset 0 r_L hrL
        (by simpa using hrL_le) ⟨(w, v), rfl⟩
      rwa [L_base_A6.reparamS2_range_framing] at h1
    rcases hmem with ⟨⟨w', v'⟩, hEq⟩
    rw [← hEq]
    have hw'_ne : w'.1 ≠ 0 := fun h0 => by
      have h := mem_sphere_zero_iff_norm.mp w'.2; rw [h0, norm_zero] at h; norm_num at h
    exact ⟨L_base_euc_A6 (w'.1, v'.1),
      whitneyModelBigCollar_subset_outerThickOpen_A6
        (L_base_euc_A6_mem_bigCollar hw'_ne (mem_closedBall_zero_iff.mp v'.2)), rfl⟩
  L_small := fun _ => hasControlDiameter_r_A6 _ _
  L_inj := fun _ => by
    have hrep_inj : Function.Injective (L_base_A6.reparamS2 (latStretchDiffeo_A6 hδ)).framing := by
      rintro ⟨w₁, v₁⟩ ⟨w₂, v₂⟩ hEq
      have h := L_base_A6_framing_inj hEq
      exact Prod.ext ((latStretchDiffeo_A6 hδ).toHomeomorph.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
    exact (L_base_A6.reparamS2 (latStretchDiffeo_A6 hδ)).shiftFrame_framing_inj hrep_inj 0 r_L hrL
      (by simpa using hrL_le)
  L_bij := fun _ w v =>
    (L_base_A6.reparamS2 (latStretchDiffeo_A6 hδ)).shiftFrame_bijective_fderiv
      (L_base_A6.reparamS2_bijective_fderiv (latStretchDiffeo_A6 hδ) L_base_A6_bijective_fderiv)
      0 r_L hrL (by simpa using hrL_le) w v
  L_mid_KW := fun _ w v hw => by
    -- `sphereLatStretch δ⁻¹` preserves `{|w 2| < 1}`!
    let w' : SphereS2 := (latStretchDiffeo_A6 hδ).toHomeomorph w
    let v' : ClosedD2 := ⟨0 + r_L • v.1, by
      rw [zero_add, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hrL]
      have := mem_closedBall_zero_iff.mp v.2; nlinarith⟩
    have hw'_lt : |w'.1 2| < 1 := by
      have hw'_eq : w'.1 = sphereLatStretch δ⁻¹ w.1 := latStretchDiffeo_A6_toFun hδ w.1
      have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
      have h01 : 0 < w.1 0 ^ 2 + w.1 1 ^ 2 := by
        have h2sq : w.1 2 ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w.1 2)]
        linarith
      have hrad_pos : 0 < Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2 + (δ⁻¹ * w.1 2) ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      rw [hw'_eq]
      change |(δ⁻¹ * w.1 2) / Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2 + (δ⁻¹ * w.1 2) ^ 2)| < 1
      rw [abs_div, abs_of_pos hrad_pos, div_lt_one hrad_pos]
      have hlt_sq : |δ⁻¹ * w.1 2| ^ 2 < Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2 + (δ⁻¹ * w.1 2) ^ 2) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
      nlinarith [abs_nonneg (δ⁻¹ * w.1 2)]
    exact L_base_A6_not_mem_KW_of_lt_one hw'_lt v'
  L_disj_bdy := fun _ _ => by
    rw [Set.disjoint_left]
    rintro m ⟨⟨w, v⟩, rfl⟩ ⟨q, hq⟩
    have hmem : (L_of_params_A6 hδ hrL hrL_le).framing (w, v) ∈ Set.range L_base_A6.framing := by
      have h1 := (L_base_A6.reparamS2 (latStretchDiffeo_A6 hδ)).shiftFrame_range_subset 0 r_L hrL
        (by simpa using hrL_le) ⟨(w, v), rfl⟩
      rwa [L_base_A6.reparamS2_range_framing] at h1
    rcases hmem with ⟨⟨w', v'⟩, hEq⟩
    have hxEq : whitneyInnerParam q.1 = L_base_euc_A6 (w'.1, v'.1) :=
      psiS2xS2_A6_injective (hq.trans hEq.symm)
    have hw'_ne : w'.1 ≠ 0 := fun h0 => by
      have h := mem_sphere_zero_iff_norm.mp w'.2; rw [h0, norm_zero] at h; norm_num at h
    exact L_base_euc_A6_not_mem_outerCollar hw'_ne (mem_closedBall_zero_iff.mp v'.2)
      (hxEq ▸ whitneyInnerParam_mem_outerCollar_of_attaching q)
  L_pw := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
  L_disc_diag := fun _ => L_disc_diag_A6 hδ hrL hrL_le
  L_disc_off := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
  HL_bdy := fun _ w => by
    have hw_ne : w.1 ≠ 0 := fun h0 => by
      have h := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at h; norm_num at h
    rw [L_of_params_A6_core hδ hrL hrL_le]
    dsimp only [H_L_of_params_A6, ContinuousMap.coe_mk]
    simp only [hw_ne, ↓reduceIte, mem_sphere_zero_iff_norm.mp w.2, one_smul, unitVec3_of_mem_sphere w.2]

end PreparedInputA6

#print axioms discCInf_A6
#print axioms L_base_A6
#print axioms mkPreparedInput_A6

end Poincare4DModern.Outer
