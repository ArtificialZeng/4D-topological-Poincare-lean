import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1A_SymContractionModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 13 (Part 1B) — Parabolic-Tube Gluing & Manifold Symmetric Contraction Sphere

Lifts the globally `C^∞`, globally embedded symmetric contraction model `symModel` (Part 1A)
through any `SmoothChart4D M K` (`4 * C.scale < C.radius`) and arbitrary regular framed meridian
discs `M_A`, `M_B` matching the flat model collars on `{1/2 ≤ ‖u‖ ≤ 1}`.

Using two globally disjoint curved parabolic cap tubes (`symRadSqB ≤ 1/32` and `symRadSqA ≤ 1/32`
around `symAxisB z = (1/4)(1 - symB2 z)` and `symAxisA y = -(1/4)(1 - symB2 y)`), the glued
extension `symLiftExt : Euc 3 × Euc 2 → M` is globally `C^∞` on ALL of `Euc 3 × Euc 2`, agrees
with `C.scaledEmbed ∘ symModel` outside the cap tubes, agrees with `M_A, M_B` inside the cap
tubes, and yields an everywhere-regular `CInfFramedSphere M K` (`SwarmW13SymContractionSphere`)
with exact hit, containment, and push-off certificates.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section SymManifoldLift

/-- Smooth odd transition equal to `+1` on `t ≥ 1/2` and `-1` on `t ≤ -1/2`, with values in `[-1, 1]`. -/
def symSignSmooth (t : ℝ) : ℝ :=
  2 * Real.smoothTransition (t + 1 / 2) - 1

lemma contDiff_symSignSmooth : ContDiff ℝ ∞ symSignSmooth :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).sub contDiff_const

lemma symSignSmooth_abs_le_one (t : ℝ) : |symSignSmooth t| ≤ 1 := by
  unfold symSignSmooth
  rw [abs_le]
  have h0 := Real.smoothTransition.nonneg (t + 1 / 2)
  have h1 := Real.smoothTransition.le_one (t + 1 / 2)
  constructor <;> linarith

lemma symSignSmooth_eq_symSign {t : ℝ} (ht : 1 / 2 ≤ |t|) : symSignSmooth t = symSign t := by
  unfold symSignSmooth symSign
  rcases le_or_gt 0 t with hpos | hneg
  · rw [abs_of_nonneg hpos] at ht
    simp only [hpos, ↓reduceIte]
    rw [Real.smoothTransition.one_of_one_le (by linarith)]; norm_num
  · rw [abs_of_neg hneg] at ht
    simp only [not_le_of_gt hneg, ↓reduceIte]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num

/-- Parabolic curved axis shift for Cap B: `0` on `|z| ≥ 7/8`, `+1/4` on `|z| ≤ 13/16`. -/
def symAxisB (z : ℝ) : ℝ := (1 / 4 : ℝ) * (1 - symB2 z)

/-- Parabolic curved axis shift for Cap A: `0` on `|y| ≥ 7/8`, `-1/4` on `|y| ≤ 13/16`. -/
def symAxisA (y : ℝ) : ℝ := -(1 / 4 : ℝ) * (1 - symB2 y)

lemma contDiff_symAxisB : ContDiff ℝ ∞ symAxisB :=
  contDiff_const.mul (contDiff_const.sub contDiff_symB2)

lemma contDiff_symAxisA : ContDiff ℝ ∞ symAxisA :=
  contDiff_const.mul (contDiff_const.sub contDiff_symB2)

lemma symAxisB_bounds (z : ℝ) : 0 ≤ symAxisB z ∧ symAxisB z ≤ 1 / 4 := by
  unfold symAxisB; have hb := symB2_bounds z; constructor <;> linarith

lemma symAxisA_bounds (y : ℝ) : -(1 / 4 : ℝ) ≤ symAxisA y ∧ symAxisA y ≤ 0 := by
  unfold symAxisA; have hb := symB2_bounds y; constructor <;> linarith

/-- Squared radial distance to the curved Cap B axis in `Euc 3`. -/
def symRadSqB (q : Euc 3) : ℝ := (q 0 - symAxisB (q 2)) ^ 2 + q 1 ^ 2

/-- Squared radial distance to the curved Cap A axis in `Euc 3`. -/
def symRadSqA (q : Euc 3) : ℝ := (q 0 - symAxisA (q 1)) ^ 2 + q 2 ^ 2

lemma contDiff_symRadSqB : ContDiff ℝ ∞ symRadSqB :=
  (((contDiff_euc3_coord 0).sub (contDiff_symAxisB.comp (contDiff_euc3_coord 2))).pow 2).add
    ((contDiff_euc3_coord 1).pow 2)

lemma contDiff_symRadSqA : ContDiff ℝ ∞ symRadSqA :=
  (((contDiff_euc3_coord 0).sub (contDiff_symAxisA.comp (contDiff_euc3_coord 1))).pow 2).add
    ((contDiff_euc3_coord 2).pow 2)

/-- The two infinite curved cap tubes `{symRadSqB ≤ 1/32}` and `{symRadSqA ≤ 1/32}` are globally
disjoint on ALL of `Euc 3`! -/
lemma symRadSq_disjoint (q : Euc 3) (hB : symRadSqB q ≤ 1 / 32) (hA : symRadSqA q ≤ 1 / 32) :
    False := by
  have hy_sq : q 1 ^ 2 ≤ 1 / 32 := by
    have := sq_nonneg (q 0 - symAxisB (q 2)); unfold symRadSqB at hB; linarith
  have hz_sq : q 2 ^ 2 ≤ 1 / 32 := by
    have := sq_nonneg (q 0 - symAxisA (q 1)); unfold symRadSqA at hA; linarith
  have hy_abs : |q 1| ≤ 13 / 16 := abs_le_of_sq_le (by norm_num) (by linarith)
  have hz_abs : |q 2| ≤ 13 / 16 := abs_le_of_sq_le (by norm_num) (by linarith)
  have haxB : symAxisB (q 2) = 1 / 4 := by simp [symAxisB, symB2_eq_zero hz_abs]
  have haxA : symAxisA (q 1) = -(1 / 4) := by simp [symAxisA, symB2_eq_zero hy_abs]
  have hxB : (q 0 - 1 / 4) ^ 2 ≤ 1 / 32 := by
    unfold symRadSqB at hB; rw [haxB] at hB; nlinarith [sq_nonneg (q 1)]
  have hxA : (q 0 + 1 / 4) ^ 2 ≤ 1 / 32 := by
    unfold symRadSqA at hA; rw [haxA] at hA; nlinarith [sq_nonneg (q 2)]
  nlinarith

/-- On `SphereS2`, `symRadSqB q ≤ 1/32` forces `|q.1 2| > 7/8` (and hence `symAxisB (q.1 2) = 0`,
`symRadSqB q = q.1 0 ^ 2 + q.1 1 ^ 2`). -/
lemma sphereS2_of_symRadSqB_le {q : SphereS2} (hB : symRadSqB q.1 ≤ 1 / 32) :
    7 / 8 < |q.1 2| ∧ symAxisB (q.1 2) = 0 ∧ symRadSqB q.1 = q.1 0 ^ 2 + q.1 1 ^ 2 := by
  have hsq := sphereS2_coord_sq_sum q
  have hax := symAxisB_bounds (q.1 2)
  have hd_sq : (q.1 0 - symAxisB (q.1 2)) ^ 2 ≤ 1 / 32 := by
    unfold symRadSqB at hB; nlinarith [sq_nonneg (q.1 1)]
  have hy_sq : q.1 1 ^ 2 ≤ 1 / 32 := by
    unfold symRadSqB at hB; nlinarith [sq_nonneg (q.1 0 - symAxisB (q.1 2))]
  have hd_abs : |q.1 0 - symAxisB (q.1 2)| < 3 / 16 := abs_lt_of_sq_lt (by norm_num) (by linarith)
  have hx_abs : |q.1 0| < 7 / 16 := by
    rw [abs_lt] at hd_abs ⊢; constructor <;> linarith
  have hx_sq : q.1 0 ^ 2 < (7 / 16 : ℝ) ^ 2 := by
    rw [← sq_abs (q.1 0)]; nlinarith [abs_nonneg (q.1 0)]
  have hz_sq : (7 / 8 : ℝ) ^ 2 < q.1 2 ^ 2 := by linarith
  have hz_gt : 7 / 8 < |q.1 2| := by
    rw [← sq_abs (q.1 2)] at hz_sq; nlinarith [abs_nonneg (q.1 2)]
  have hax0 : symAxisB (q.1 2) = 0 := by simp [symAxisB, symB2_eq_one hz_gt.le]
  exact ⟨hz_gt, hax0, by simp [symRadSqB, hax0]⟩

/-- On `SphereS2`, `symRadSqA q ≤ 1/32` forces `|q.1 1| > 7/8` (and hence `symAxisA (q.1 1) = 0`,
`symRadSqA q = q.1 0 ^ 2 + q.1 2 ^ 2`). -/
lemma sphereS2_of_symRadSqA_le {q : SphereS2} (hA : symRadSqA q.1 ≤ 1 / 32) :
    7 / 8 < |q.1 1| ∧ symAxisA (q.1 1) = 0 ∧ symRadSqA q.1 = q.1 0 ^ 2 + q.1 2 ^ 2 := by
  have hsq := sphereS2_coord_sq_sum q
  have hax := symAxisA_bounds (q.1 1)
  have hd_sq : (q.1 0 - symAxisA (q.1 1)) ^ 2 ≤ 1 / 32 := by
    unfold symRadSqA at hA; nlinarith [sq_nonneg (q.1 2)]
  have hz_sq : q.1 2 ^ 2 ≤ 1 / 32 := by
    unfold symRadSqA at hA; nlinarith [sq_nonneg (q.1 0 - symAxisA (q.1 1))]
  have hd_abs : |q.1 0 - symAxisA (q.1 1)| < 3 / 16 := abs_lt_of_sq_lt (by norm_num) (by linarith)
  have hx_abs : |q.1 0| < 7 / 16 := by
    rw [abs_lt] at hd_abs ⊢; constructor <;> linarith
  have hx_sq : q.1 0 ^ 2 < (7 / 16 : ℝ) ^ 2 := by
    rw [← sq_abs (q.1 0)]; nlinarith [abs_nonneg (q.1 0)]
  have hy_sq : (7 / 8 : ℝ) ^ 2 < q.1 1 ^ 2 := by linarith
  have hy_gt : 7 / 8 < |q.1 1| := by
    rw [← sq_abs (q.1 1)] at hy_sq; nlinarith [abs_nonneg (q.1 1)]
  have hax0 : symAxisA (q.1 1) = 0 := by simp [symAxisA, symB2_eq_one hy_gt.le]
  exact ⟨hy_gt, hax0, by simp [symRadSqA, hax0]⟩

/-- Flat Cap B model extension defined globally on `Euc 3 × Euc 2`. -/
def symFlatB (ε η : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  let wc := swarmClamp2D p.2
  WithLp.toLp 2 ![
    -1 + η * wc 0,
    symSignSmooth (p.1 2) * (ε + η * wc 1),
    p.1 0 - symAxisB (p.1 2),
    p.1 1
  ]

/-- Flat Cap A model extension defined globally on `Euc 3 × Euc 2`. -/
def symFlatA (ε η : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  let wc := swarmClamp2D p.2
  WithLp.toLp 2 ![
    p.1 0 - symAxisA (p.1 1),
    p.1 2,
    -1 - η * wc 0,
    symSignSmooth (p.1 1) * (ε + η * wc 1)
  ]

/-- Blending cutoff equal to `1` on `r² ≤ 1/64` and `0` on `r² ≥ 1/32`. -/
def symTubeChi (r2 : ℝ) : ℝ :=
  Real.smoothTransition ((1 / 32 - r2) / (1 / 64))

lemma contDiff_symTubeChi : ContDiff ℝ ∞ symTubeChi :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

lemma symTubeChi_eq_one {r2 : ℝ} (hr : r2 ≤ 1 / 64) : symTubeChi r2 = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma symTubeChi_eq_zero {r2 : ℝ} (hr : 1 / 32 ≤ r2) : symTubeChi r2 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Globally `C^∞` blended Euclidean model agreeing IDENTICALLY with `symModel ε η` on ALL of
`SphereS2 × ClosedD2`, with `symFlatB ε η` on `{symRadSqB ≤ 1/64} × Euc 2`, and with
`symFlatA ε η` on `{symRadSqA ≤ 1/64} × Euc 2`! -/
def symBlendModel (ε η : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  let cB := symTubeChi (symRadSqB p.1)
  let cA := symTubeChi (symRadSqA p.1)
  (1 - cB - cA) • symModel ε η (p.1, swarmClamp2D p.2) +
    cB • symFlatB ε η p + cA • symFlatA ε η p

lemma contDiff_symFlatB (ε η : ℝ) : ContDiff ℝ ∞ (symFlatB ε η) := by
  have heq : symFlatB ε η = fun p : Euc 3 × Euc 2 =>
      WithLp.toLp 2 (fun i : Fin 4 =>
        ![fun p : Euc 3 × Euc 2 => -1 + η * (swarmClamp2D p.2) 0,
          fun p : Euc 3 × Euc 2 => symSignSmooth (p.1 2) * (ε + η * (swarmClamp2D p.2) 1),
          fun p : Euc 3 × Euc 2 => p.1 0 - symAxisB (p.1 2),
          fun p : Euc 3 × Euc 2 => p.1 1] i p) := by
    funext p; ext i; fin_cases i <;> rfl
  rw [heq]
  have hc0 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_swarmClamp2D.comp contDiff_snd)
  have hc1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_swarmClamp2D.comp contDiff_snd)
  refine contDiff_toLp4 fun i => ?_
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul hc0)
  · exact (contDiff_symSignSmooth.comp ((contDiff_euc3_coord 2).comp contDiff_fst)).mul
      (contDiff_const.add (contDiff_const.mul hc1))
  · exact ((contDiff_euc3_coord 0).comp contDiff_fst).sub
      (contDiff_symAxisB.comp ((contDiff_euc3_coord 2).comp contDiff_fst))
  · exact (contDiff_euc3_coord 1).comp contDiff_fst

lemma contDiff_symFlatA (ε η : ℝ) : ContDiff ℝ ∞ (symFlatA ε η) := by
  have heq : symFlatA ε η = fun p : Euc 3 × Euc 2 =>
      WithLp.toLp 2 (fun i : Fin 4 =>
        ![fun p : Euc 3 × Euc 2 => p.1 0 - symAxisA (p.1 1),
          fun p : Euc 3 × Euc 2 => p.1 2,
          fun p : Euc 3 × Euc 2 => -1 - η * (swarmClamp2D p.2) 0,
          fun p : Euc 3 × Euc 2 => symSignSmooth (p.1 1) * (ε + η * (swarmClamp2D p.2) 1)] i p) := by
    funext p; ext i; fin_cases i <;> rfl
  rw [heq]
  have hc0 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_swarmClamp2D.comp contDiff_snd)
  have hc1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_swarmClamp2D.comp contDiff_snd)
  refine contDiff_toLp4 fun i => ?_
  fin_cases i
  · exact ((contDiff_euc3_coord 0).comp contDiff_fst).sub
      (contDiff_symAxisA.comp ((contDiff_euc3_coord 1).comp contDiff_fst))
  · exact (contDiff_euc3_coord 2).comp contDiff_fst
  · exact contDiff_const.sub (contDiff_const.mul hc0)
  · exact (contDiff_symSignSmooth.comp ((contDiff_euc3_coord 1).comp contDiff_fst)).mul
      (contDiff_const.add (contDiff_const.mul hc1))

lemma contDiff_symBlendModel (ε η : ℝ) : ContDiff ℝ ∞ (symBlendModel ε η) := by
  unfold symBlendModel
  have hcB : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => symTubeChi (symRadSqB p.1)) :=
    contDiff_symTubeChi.comp (contDiff_symRadSqB.comp contDiff_fst)
  have hcA : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => symTubeChi (symRadSqA p.1)) :=
    contDiff_symTubeChi.comp (contDiff_symRadSqA.comp contDiff_fst)
  have hM : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => symModel ε η (p.1, swarmClamp2D p.2)) :=
    (contDiff_symModel ε η).comp (contDiff_fst.prodMk (contDiff_swarmClamp2D.comp contDiff_snd))
  exact (((contDiff_const.sub hcB).sub hcA).smul hM).add (hcB.smul (contDiff_symFlatB ε η)) |>.add
    (hcA.smul (contDiff_symFlatA ε η))

lemma symBlendModel_eq_symModel_on_sphere (ε η : ℝ) (q : SphereS2) (w : Euc 2) :
    symBlendModel ε η (q.1, w) = symModel ε η (q.1, swarmClamp2D w) := by
  unfold symBlendModel; dsimp only
  by_cases hB : symRadSqB q.1 ≤ 1 / 32
  · have hA : ¬ symRadSqA q.1 ≤ 1 / 32 := fun h => symRadSq_disjoint q.1 hB h
    have hcA : symTubeChi (symRadSqA q.1) = 0 := symTubeChi_eq_zero (le_of_not_ge hA)
    obtain ⟨hz, hax0, _⟩ := sphereS2_of_symRadSqB_le hB
    have hss : symSignSmooth (q.1 2) = symSign (q.1 2) := symSignSmooth_eq_symSign (by linarith)
    have hflat : symFlatB ε η (q.1, w) = symModel ε η (q.1, swarmClamp2D w) := by
      rw [symModel_eq_capB q (swarmClamp2D w) hz.le]
      ext i; fin_cases i <;> simp [symFlatB, hax0, hss]
    rw [hcA, hflat, zero_smul, add_zero, sub_zero, ← add_smul, sub_add_cancel, one_smul]
  · push Not at hB
    have hcB : symTubeChi (symRadSqB q.1) = 0 := symTubeChi_eq_zero hB.le
    by_cases hA : symRadSqA q.1 ≤ 1 / 32
    · obtain ⟨hy, hax0, _⟩ := sphereS2_of_symRadSqA_le hA
      have hss : symSignSmooth (q.1 1) = symSign (q.1 1) := symSignSmooth_eq_symSign (by linarith)
      have hflat : symFlatA ε η (q.1, w) = symModel ε η (q.1, swarmClamp2D w) := by
        rw [symModel_eq_capA q (swarmClamp2D w) hy.le]
        ext i; fin_cases i <;> simp [symFlatA, hax0, hss]
      rw [hcB, hflat, zero_smul, add_zero, sub_zero, ← add_smul, sub_add_cancel, one_smul]
    · push Not at hA
      have hcA : symTubeChi (symRadSqA q.1) = 0 := symTubeChi_eq_zero hA.le
      simp [hcB, hcA]

lemma symBlendModel_eq_flatB {ε η : ℝ} {p : Euc 3 × Euc 2} (hB : symRadSqB p.1 ≤ 1 / 64) :
    symBlendModel ε η p = symFlatB ε η p := by
  have hA : ¬ symRadSqA p.1 ≤ 1 / 32 := fun h => symRadSq_disjoint p.1 (hB.trans (by norm_num)) h
  simp [symBlendModel, symTubeChi_eq_one hB, symTubeChi_eq_zero (le_of_not_ge hA)]

lemma symBlendModel_eq_flatA {ε η : ℝ} {p : Euc 3 × Euc 2} (hA : symRadSqA p.1 ≤ 1 / 64) :
    symBlendModel ε η p = symFlatA ε η p := by
  have hB : ¬ symRadSqB p.1 ≤ 1 / 32 := fun h => symRadSq_disjoint p.1 h (hA.trans (by norm_num))
  simp [symBlendModel, symTubeChi_eq_one hA, symTubeChi_eq_zero (le_of_not_ge hB)]

/-- Cap B disc argument map into `Euc4` (for `M_B` of radius `1/8`, framing scale `η_M`). -/
def symCapArgB (ε η η_M : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  let wc := swarmClamp2D p.2
  euc2ProdToEuc4
    (WithLp.toLp 2 ![8 * (p.1 0 - symAxisB (p.1 2)), 8 * p.1 1],
     WithLp.toLp 2 ![(η / η_M) * wc 0, symSignSmooth (p.1 2) * ((ε + η * wc 1) / η_M)])

/-- Cap A disc argument map into `Euc4` (for `M_A` of radius `1/8`, framing scale `η_M`). -/
def symCapArgA (ε η η_M : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  let wc := swarmClamp2D p.2
  euc2ProdToEuc4
    (WithLp.toLp 2 ![8 * (p.1 0 - symAxisA (p.1 1)), 8 * p.1 2],
     WithLp.toLp 2 ![-(η / η_M) * wc 0, symSignSmooth (p.1 1) * ((ε + η * wc 1) / η_M)])

lemma contDiff_symCapArgB (ε η η_M : ℝ) : ContDiff ℝ ∞ (symCapArgB ε η η_M) := by
  have hc0 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_swarmClamp2D.comp contDiff_snd)
  have hc1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_swarmClamp2D.comp contDiff_snd)
  have h1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      (WithLp.toLp 2 ![8 * (p.1 0 - symAxisB (p.1 2)), 8 * p.1 1] : Euc 2)) := by
    have heq : (fun p : Euc 3 × Euc 2 =>
        (WithLp.toLp 2 ![8 * (p.1 0 - symAxisB (p.1 2)), 8 * p.1 1] : Euc 2)) =
        fun p => WithLp.toLp 2 (fun i : Fin 2 =>
          ![fun p : Euc 3 × Euc 2 => 8 * (p.1 0 - symAxisB (p.1 2)),
            fun p : Euc 3 × Euc 2 => 8 * p.1 1] i p) := by
      funext p; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.mul (((contDiff_euc3_coord 0).comp contDiff_fst).sub
          (contDiff_symAxisB.comp ((contDiff_euc3_coord 2).comp contDiff_fst)))
      · exact contDiff_const.mul ((contDiff_euc3_coord 1).comp contDiff_fst))
  have h2 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      (WithLp.toLp 2 ![(η / η_M) * (swarmClamp2D p.2) 0,
        symSignSmooth (p.1 2) * ((ε + η * (swarmClamp2D p.2) 1) / η_M)] : Euc 2)) := by
    have heq : (fun p : Euc 3 × Euc 2 =>
        (WithLp.toLp 2 ![(η / η_M) * (swarmClamp2D p.2) 0,
          symSignSmooth (p.1 2) * ((ε + η * (swarmClamp2D p.2) 1) / η_M)] : Euc 2)) =
        fun p => WithLp.toLp 2 (fun i : Fin 2 =>
          ![fun p : Euc 3 × Euc 2 => (η / η_M) * (swarmClamp2D p.2) 0,
            fun p : Euc 3 × Euc 2 => symSignSmooth (p.1 2) * ((ε + η * (swarmClamp2D p.2) 1) / η_M)] i p) := by
      funext p; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.mul hc0
      · exact (contDiff_symSignSmooth.comp ((contDiff_euc3_coord 2).comp contDiff_fst)).mul
          ((contDiff_const.add (contDiff_const.mul hc1)).div_const _))
  exact euc2ProdToEuc4CLM.contDiff.comp (h1.prodMk h2)

lemma contDiff_symCapArgA (ε η η_M : ℝ) : ContDiff ℝ ∞ (symCapArgA ε η η_M) := by
  have hc0 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_swarmClamp2D.comp contDiff_snd)
  have hc1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_swarmClamp2D.comp contDiff_snd)
  have h1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      (WithLp.toLp 2 ![8 * (p.1 0 - symAxisA (p.1 1)), 8 * p.1 2] : Euc 2)) := by
    have heq : (fun p : Euc 3 × Euc 2 =>
        (WithLp.toLp 2 ![8 * (p.1 0 - symAxisA (p.1 1)), 8 * p.1 2] : Euc 2)) =
        fun p => WithLp.toLp 2 (fun i : Fin 2 =>
          ![fun p : Euc 3 × Euc 2 => 8 * (p.1 0 - symAxisA (p.1 1)),
            fun p : Euc 3 × Euc 2 => 8 * p.1 2] i p) := by
      funext p; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.mul (((contDiff_euc3_coord 0).comp contDiff_fst).sub
          (contDiff_symAxisA.comp ((contDiff_euc3_coord 1).comp contDiff_fst)))
      · exact contDiff_const.mul ((contDiff_euc3_coord 2).comp contDiff_fst))
  have h2 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      (WithLp.toLp 2 ![-(η / η_M) * (swarmClamp2D p.2) 0,
        symSignSmooth (p.1 1) * ((ε + η * (swarmClamp2D p.2) 1) / η_M)] : Euc 2)) := by
    have heq : (fun p : Euc 3 × Euc 2 =>
        (WithLp.toLp 2 ![-(η / η_M) * (swarmClamp2D p.2) 0,
          symSignSmooth (p.1 1) * ((ε + η * (swarmClamp2D p.2) 1) / η_M)] : Euc 2)) =
        fun p => WithLp.toLp 2 (fun i : Fin 2 =>
          ![fun p : Euc 3 × Euc 2 => -(η / η_M) * (swarmClamp2D p.2) 0,
            fun p : Euc 3 × Euc 2 => symSignSmooth (p.1 1) * ((ε + η * (swarmClamp2D p.2) 1) / η_M)] i p) := by
      funext p; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.mul hc0
      · exact (contDiff_symSignSmooth.comp ((contDiff_euc3_coord 1).comp contDiff_fst)).mul
          ((contDiff_const.add (contDiff_const.mul hc1)).div_const _))
  exact euc2ProdToEuc4CLM.contDiff.comp (h1.prodMk h2)

/-- Flat model meridian B framing on `StandardHandle` matching `symFlatB` on `1/2 ≤ ‖p.1‖`. -/
def symFlatMeridianB (η_M : ℝ) (p : StandardHandle) : Euc4 :=
  WithLp.toLp 2 ![-1 + η_M * p.2.1 0, η_M * p.2.1 1, (1 / 8 : ℝ) * p.1.1 0, (1 / 8 : ℝ) * p.1.1 1]

/-- Flat model meridian A framing on `StandardHandle` matching `symFlatA` on `1/2 ≤ ‖p.1‖`. -/
def symFlatMeridianA (η_M : ℝ) (p : StandardHandle) : Euc4 :=
  WithLp.toLp 2 ![(1 / 8 : ℝ) * p.1.1 0, (1 / 8 : ℝ) * p.1.1 1, -1 + η_M * p.2.1 0, η_M * p.2.1 1]

/-- Glued global `C^∞` extension `Euc 3 × Euc 2 → M` for the manifold symmetric contraction sphere. -/
def symLiftExt
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K)
    (M_A_ext M_B_ext : Euc4 → M) (ε η η_M : ℝ) (p : Euc 3 × Euc 2) : M :=
  if symRadSqB p.1 ≤ 1 / 128 then
    M_B_ext (symCapArgB ε η η_M p)
  else if symRadSqA p.1 ≤ 1 / 128 then
    M_A_ext (symCapArgA ε η η_M p)
  else
    C.scaledEmbed (a4BallClamp (symBlendModel ε η p))

private lemma symCapArg_v_norm_le_one {ε η η_M : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hηM : 0 < η_M)
    (hη_leM : 2 * η ≤ 1 / 4 * η_M) (hε_le : ε + 2 * η ≤ 3 / 4 * η_M) (t : ℝ) (w : Euc 2) :
    ‖(WithLp.toLp 2 ![(η / η_M) * (swarmClamp2D w) 0,
        symSignSmooth t * ((ε + η * (swarmClamp2D w) 1) / η_M)] : Euc 2)‖ ≤ 1 ∧
    ‖(WithLp.toLp 2 ![-(η / η_M) * (swarmClamp2D w) 0,
        symSignSmooth t * ((ε + η * (swarmClamp2D w) 1) / η_M)] : Euc 2)‖ ≤ 1 := by
  have hw := swarmClamp2D_norm_lt_two w
  have hw0 : |(swarmClamp2D w) 0| ≤ 2 := (PiLp.norm_apply_le _ (0 : Fin 2)).trans hw.le
  have hw1 : |(swarmClamp2D w) 1| ≤ 2 := (PiLp.norm_apply_le _ (1 : Fin 2)).trans hw.le
  have hs := symSignSmooth_abs_le_one t
  have ha0 : |(η / η_M) * (swarmClamp2D w) 0| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (div_pos hη0 hηM)]
    have hdiv : η / η_M * 2 ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hηM]; linarith
    nlinarith [div_nonneg hη0.le hηM.le]
  have ha1 : |symSignSmooth t * ((ε + η * (swarmClamp2D w) 1) / η_M)| ≤ 3 / 4 := by
    rw [abs_mul, abs_div, abs_of_pos hηM]
    have hnum : |ε + η * (swarmClamp2D w) 1| ≤ 3 / 4 * η_M := by
      calc |ε + η * (swarmClamp2D w) 1|
          ≤ |ε| + |η * (swarmClamp2D w) 1| := abs_add_le _ _
        _ = ε + η * |(swarmClamp2D w) 1| := by rw [abs_of_pos hε0, abs_mul, abs_of_pos hη0]
        _ ≤ ε + 2 * η := by nlinarith
        _ ≤ 3 / 4 * η_M := hε_le
    have hdiv : |ε + η * (swarmClamp2D w) 1| / η_M ≤ 3 / 4 := (div_le_iff₀ hηM).mpr hnum
    nlinarith [abs_nonneg (symSignSmooth t), div_nonneg (abs_nonneg (ε + η * (swarmClamp2D w) 1)) hηM.le]
  have hsq : ∀ (c : ℝ), |c| ≤ 1 / 4 →
      ‖(WithLp.toLp 2 ![c, symSignSmooth t * ((ε + η * (swarmClamp2D w) 1) / η_M)] : Euc 2)‖ ≤ 1 := by
    intro c hc
    have hnsq : ‖(WithLp.toLp 2 ![c, symSignSmooth t * ((ε + η * (swarmClamp2D w) 1) / η_M)] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [norm_sq_toLp2]
      have h1 : c ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := sq_le_sq_of_abs_le hc
      have h2 : (symSignSmooth t * ((ε + η * (swarmClamp2D w) 1) / η_M)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 :=
        sq_le_sq_of_abs_le ha1
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c, symSignSmooth t * ((ε + η * (swarmClamp2D w) 1) / η_M)] : Euc 2)]
  exact ⟨hsq _ ha0, hsq _ (by rw [neg_mul, abs_neg]; exact ha0)⟩

private lemma symCapArgB_mem_handle {ε η η_M : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hηM : 0 < η_M)
    (hη_leM : 2 * η ≤ 1 / 4 * η_M) (hε_le : ε + 2 * η ≤ 3 / 4 * η_M)
    {p : Euc 3 × Euc 2} (hB : symRadSqB p.1 ≤ 1 / 64) :
    ∃ h : StandardHandle,
      symCapArgB ε η η_M p = handleToEuc4 h ∧
      (1 / 256 ≤ symRadSqB p.1 → 1 / 2 ≤ ‖(h.1 : Euc 2)‖) ∧
      symFlatMeridianB η_M h = symFlatB ε η p := by
  let u : Euc 2 := WithLp.toLp 2 ![8 * (p.1 0 - symAxisB (p.1 2)), 8 * p.1 1]
  let v : Euc 2 := WithLp.toLp 2 ![(η / η_M) * (swarmClamp2D p.2) 0,
    symSignSmooth (p.1 2) * ((ε + η * (swarmClamp2D p.2) 1) / η_M)]
  have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqB p.1 := by
    rw [norm_sq_toLp2]; unfold symRadSqB; ring
  have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
  have hv_le : ‖v‖ ≤ 1 := (symCapArg_v_norm_le_one hε0 hη0 hηM hη_leM hε_le (p.1 2) p.2).1
  refine ⟨(⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩),
    rfl, fun hlo => by nlinarith [norm_nonneg u], ?_⟩
  ext i; fin_cases i
  all_goals simp [symFlatMeridianB, symFlatB, u, v]; try field_simp [hηM.ne']

private lemma symCapArgA_mem_handle {ε η η_M : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hηM : 0 < η_M)
    (hη_leM : 2 * η ≤ 1 / 4 * η_M) (hε_le : ε + 2 * η ≤ 3 / 4 * η_M)
    {p : Euc 3 × Euc 2} (hA : symRadSqA p.1 ≤ 1 / 64) :
    ∃ h : StandardHandle,
      symCapArgA ε η η_M p = handleToEuc4 h ∧
      (1 / 256 ≤ symRadSqA p.1 → 1 / 2 ≤ ‖(h.1 : Euc 2)‖) ∧
      symFlatMeridianA η_M h = symFlatA ε η p := by
  let u : Euc 2 := WithLp.toLp 2 ![8 * (p.1 0 - symAxisA (p.1 1)), 8 * p.1 2]
  let v : Euc 2 := WithLp.toLp 2 ![-(η / η_M) * (swarmClamp2D p.2) 0,
    symSignSmooth (p.1 1) * ((ε + η * (swarmClamp2D p.2) 1) / η_M)]
  have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqA p.1 := by
    rw [norm_sq_toLp2]; unfold symRadSqA; ring
  have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
  have hv_le : ‖v‖ ≤ 1 := (symCapArg_v_norm_le_one hε0 hη0 hηM hη_leM hε_le (p.1 1) p.2).2
  refine ⟨(⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩),
    rfl, fun hlo => by nlinarith [norm_nonneg u], ?_⟩
  ext i; fin_cases i
  all_goals simp [symFlatMeridianA, symFlatA, u, v]; try (field_simp [hηM.ne']; try ring)

private lemma symFlatB_mem_closedBall2 {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hη0 : 0 < η) (hη : η ≤ 1 / 32) {p : Euc 3 × Euc 2} (hB : symRadSqB p.1 ≤ 1 / 64) :
    symFlatB ε η p ∈ Metric.closedBall (0 : Euc4) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hw := swarmClamp2D_norm_lt_two p.2
  have hw0 : |(swarmClamp2D p.2) 0| ≤ 2 := (PiLp.norm_apply_le _ (0 : Fin 2)).trans hw.le
  have hw1 : |(swarmClamp2D p.2) 1| ≤ 2 := (PiLp.norm_apply_le _ (1 : Fin 2)).trans hw.le
  have hs := symSignSmooth_abs_le_one (p.1 2)
  have hsq : ‖symFlatB ε η p‖ ^ 2 ≤ 4 := by
    unfold symFlatB; dsimp only; rw [norm_sq_toLp4]
    have h0 : (-1 + η * (swarmClamp2D p.2) 0) ^ 2 ≤ 2 := by
      have ha : |-1 + η * (swarmClamp2D p.2) 0| ≤ 5 / 4 := by
        calc |-1 + η * (swarmClamp2D p.2) 0|
            ≤ |-1| + |η * (swarmClamp2D p.2) 0| := abs_add_le _ _
          _ = 1 + η * |(swarmClamp2D p.2) 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hη0]
          _ ≤ 5 / 4 := by nlinarith
      have := sq_le_sq_of_abs_le ha; linarith
    have h1 : (symSignSmooth (p.1 2) * (ε + η * (swarmClamp2D p.2) 1)) ^ 2 ≤ 1 := by
      have ha : |symSignSmooth (p.1 2) * (ε + η * (swarmClamp2D p.2) 1)| ≤ 1 := by
        rw [abs_mul]
        have hb : |ε + η * (swarmClamp2D p.2) 1| ≤ 1 := by
          calc |ε + η * (swarmClamp2D p.2) 1|
              ≤ |ε| + |η * (swarmClamp2D p.2) 1| := abs_add_le _ _
            _ = ε + η * |(swarmClamp2D p.2) 1| := by rw [abs_of_pos hε0, abs_mul, abs_of_pos hη0]
            _ ≤ 1 := by nlinarith
        nlinarith [abs_nonneg (symSignSmooth (p.1 2)), abs_nonneg (ε + η * (swarmClamp2D p.2) 1)]
      simpa using sq_le_sq_of_abs_le ha
    unfold symRadSqB at hB; linarith
  nlinarith [norm_nonneg (symFlatB ε η p)]

private lemma symFlatA_mem_closedBall2 {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hη0 : 0 < η) (hη : η ≤ 1 / 32) {p : Euc 3 × Euc 2} (hA : symRadSqA p.1 ≤ 1 / 64) :
    symFlatA ε η p ∈ Metric.closedBall (0 : Euc4) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hw := swarmClamp2D_norm_lt_two p.2
  have hw0 : |(swarmClamp2D p.2) 0| ≤ 2 := (PiLp.norm_apply_le _ (0 : Fin 2)).trans hw.le
  have hw1 : |(swarmClamp2D p.2) 1| ≤ 2 := (PiLp.norm_apply_le _ (1 : Fin 2)).trans hw.le
  have hs := symSignSmooth_abs_le_one (p.1 1)
  have hsq : ‖symFlatA ε η p‖ ^ 2 ≤ 4 := by
    unfold symFlatA; dsimp only; rw [norm_sq_toLp4]
    have h2 : (-1 - η * (swarmClamp2D p.2) 0) ^ 2 ≤ 2 := by
      have ha : |-1 - η * (swarmClamp2D p.2) 0| ≤ 5 / 4 := by
        calc |-1 - η * (swarmClamp2D p.2) 0|
            ≤ |-1| + |η * (swarmClamp2D p.2) 0| := abs_sub _ _
          _ = 1 + η * |(swarmClamp2D p.2) 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hη0]
          _ ≤ 5 / 4 := by nlinarith
      have := sq_le_sq_of_abs_le ha; linarith
    have h3 : (symSignSmooth (p.1 1) * (ε + η * (swarmClamp2D p.2) 1)) ^ 2 ≤ 1 := by
      have ha : |symSignSmooth (p.1 1) * (ε + η * (swarmClamp2D p.2) 1)| ≤ 1 := by
        rw [abs_mul]
        have hb : |ε + η * (swarmClamp2D p.2) 1| ≤ 1 := by
          calc |ε + η * (swarmClamp2D p.2) 1|
              ≤ |ε| + |η * (swarmClamp2D p.2) 1| := abs_add_le _ _
            _ = ε + η * |(swarmClamp2D p.2) 1| := by rw [abs_of_pos hε0, abs_mul, abs_of_pos hη0]
            _ ≤ 1 := by nlinarith
        nlinarith [abs_nonneg (symSignSmooth (p.1 1)), abs_nonneg (ε + η * (swarmClamp2D p.2) 1)]
      simpa using sq_le_sq_of_abs_le ha
    unfold symRadSqA at hA; linarith
  nlinarith [norm_nonneg (symFlatA ε η p)]

/-- **Global `C^∞` Smoothness of `symLiftExt`** on ALL of `Euc 3 × Euc 2`! -/
theorem symLiftExt_contMDiff
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {b_A b_B : FramedDiskBoundary M K}
    (M_A : CInfFramedDisc b_A) (M_B : CInfFramedDisc b_B)
    {ε η η_M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hη0 : 0 < η) (hη : η ≤ 1 / 32)
    (hηM : 0 < η_M) (hη_leM : 2 * η ≤ 1 / 4 * η_M) (hε_le : ε + 2 * η ≤ 3 / 4 * η_M)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p)) :
    ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (symLiftExt C M_A.extMap M_B.extMap ε η η_M) := by
  have hChart_clamp_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (C.scaledEmbed ∘ a4BallClamp) := by
    have hC_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
      (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on
    exact hC_sm.comp_contMDiff contDiff_a4BallClamp.contMDiff fun z =>
      Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 z)
  have hOvB : ∀ p : Euc 3 × Euc 2, 1 / 256 ≤ symRadSqB p.1 → symRadSqB p.1 ≤ 1 / 64 →
      M_B.extMap (symCapArgB ε η η_M p) = C.scaledEmbed (a4BallClamp (symBlendModel ε η p)) := by
    intro p hlo hhi
    obtain ⟨h, hEq, hge, hfl⟩ := symCapArgB_mem_handle hε0 hη0 hηM hη_leM hε_le hhi
    rw [hEq, M_B.extMap_eq h, hMB_col h (hge hlo), hfl, symBlendModel_eq_flatB hhi,
      a4BallClamp_eq_self (symFlatB_mem_closedBall2 hε0 hε1 hη0 hη hhi)]
  have hOvA : ∀ p : Euc 3 × Euc 2, 1 / 256 ≤ symRadSqA p.1 → symRadSqA p.1 ≤ 1 / 64 →
      M_A.extMap (symCapArgA ε η η_M p) = C.scaledEmbed (a4BallClamp (symBlendModel ε η p)) := by
    intro p hlo hhi
    obtain ⟨h, hEq, hge, hfl⟩ := symCapArgA_mem_handle hε0 hη0 hηM hη_leM hε_le hhi
    rw [hEq, M_A.extMap_eq h, hMA_col h (hge hlo), hfl, symBlendModel_eq_flatA hhi,
      a4BallClamp_eq_self (symFlatA_mem_closedBall2 hε0 hε1 hη0 hη hhi)]
  intro p
  by_cases hB : symRadSqB p.1 < 1 / 64
  · have hopen : IsOpen {q : Euc 3 × Euc 2 | symRadSqB q.1 < 1 / 64} :=
      isOpen_lt (contDiff_symRadSqB.continuous.comp continuous_fst) continuous_const
    refine (M_B.contMDiff_extMap.comp (contDiff_symCapArgB ε η η_M).contMDiff).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hB] with q hq
    have hnotA : ¬ symRadSqA q.1 ≤ 1 / 128 := fun h =>
      symRadSq_disjoint q.1 (hq.le.trans (by norm_num)) (h.trans (by norm_num))
    dsimp only [symLiftExt, Function.comp_apply]
    by_cases h1 : symRadSqB q.1 ≤ 1 / 128
    · simp only [h1, ↓reduceIte]
    · simp only [h1, hnotA, ↓reduceIte]
      exact (hOvB q (by linarith) hq.le).symm
  · push Not at hB
    by_cases hA : symRadSqA p.1 < 1 / 64
    · have hopen : IsOpen {q : Euc 3 × Euc 2 | symRadSqA q.1 < 1 / 64} :=
        isOpen_lt (contDiff_symRadSqA.continuous.comp continuous_fst) continuous_const
      refine (M_A.contMDiff_extMap.comp (contDiff_symCapArgA ε η η_M).contMDiff).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hA] with q hq
      have hnotB : ¬ symRadSqB q.1 ≤ 1 / 128 := fun h =>
        symRadSq_disjoint q.1 (h.trans (by norm_num)) (hq.le.trans (by norm_num))
      dsimp only [symLiftExt, Function.comp_apply]
      by_cases h2 : symRadSqA q.1 ≤ 1 / 128
      · simp only [hnotB, h2, ↓reduceIte]
      · simp only [hnotB, h2, ↓reduceIte]
        exact (hOvA q (by linarith) hq.le).symm
    · push Not at hA
      have hopen : IsOpen {q : Euc 3 × Euc 2 | 1 / 128 < symRadSqB q.1 ∧ 1 / 128 < symRadSqA q.1} :=
        (isOpen_lt continuous_const (contDiff_symRadSqB.continuous.comp continuous_fst)).inter
          (isOpen_lt continuous_const (contDiff_symRadSqA.continuous.comp continuous_fst))
      have hmem : p ∈ {q : Euc 3 × Euc 2 | 1 / 128 < symRadSqB q.1 ∧ 1 / 128 < symRadSqA q.1} :=
        ⟨by linarith, by linarith⟩
      refine (hChart_clamp_sm.comp (contDiff_symBlendModel ε η).contMDiff).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with q ⟨hqB, hqA⟩
      dsimp only [symLiftExt, Function.comp_apply]
      simp only [not_le_of_gt hqB, not_le_of_gt hqA, ↓reduceIte]

/-- Shared regularity lemma for `argB_loc` / `argA_loc`: linear coordinate projection onto
`(0, k_tan)` of `S²` plus invertible scaling of `w` is bijective whenever `x k_norm ≠ 0`. -/
private lemma symCapArg_loc_bijective (x : SphereS2) (v : ClosedD2)
    {k₁ k₂ k_n : Fin 3} (hdistinct : k₁ ≠ k₂ ∧ k₁ ≠ k_n ∧ k₂ ≠ k_n)
    (hkn_ne : x.1 k_n ≠ 0) {c₀ c₁ c_add : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    Function.Bijective (fderiv ℝ
      (fun z : Euc4 =>
        euc2ProdToEuc4
          (WithLp.toLp 2 ![8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 k₁,
            8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 k₂],
           WithLp.toLp 2 ![c₀ * (euc4ToEuc2Prod z).2 0,
            c_add + c₁ * (euc4ToEuc2Prod z).2 1]))
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  set z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  set F : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4
      (WithLp.toLp 2 ![8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 k₁,
        8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 k₂],
       WithLp.toLp 2 ![c₀ * (euc4ToEuc2Prod z).2 0,
        c_add + c₁ * (euc4ToEuc2Prod z).2 1])
  suffices hinj : Function.Injective (fderiv ℝ F z₀).toLinearMap by
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro d hd
  set du := (euc4ToEuc2Prod d).1
  set dw := (euc4ToEuc2Prod d).2
  set dq := fderiv ℝ (sphereLocalParam4D x) (sphereLocalCoord4D x) du
  have hp_diff : DifferentiableAt ℝ (sphereLocalParam4D x) (sphereLocalCoord4D x) :=
    (contDiff_sphereLocalParam4D_local x).differentiable (by simp) _
  have h1_fd : HasFDerivAt (fun z : Euc4 => sphereLocalParam4D x (euc4ToEuc2Prod z).1)
      ((fderiv ℝ (sphereLocalParam4D x) (sphereLocalCoord4D x)).comp euc4FstCLM) z₀ := by
    have hP_at : HasFDerivAt (sphereLocalParam4D x)
        (fderiv ℝ (sphereLocalParam4D x) (sphereLocalCoord4D x)) (euc4FstCLM z₀) := by
      rw [show euc4FstCLM z₀ = sphereLocalCoord4D x by simp [z₀, euc4FstCLM]]
      exact hp_diff.hasFDerivAt
    exact hP_at.comp z₀ euc4FstCLM.hasFDerivAt
  have hF_cd : ContDiff ℝ ∞ F := by
    have hq_cd : ContDiff ℝ ∞ (fun z : Euc4 => sphereLocalParam4D x (euc4ToEuc2Prod z).1) :=
      (contDiff_sphereLocalParam4D_local x).comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)
    have hp1 : ContDiff ℝ ∞ (fun z : Euc4 =>
        (WithLp.toLp 2 ![8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 k₁,
          8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 k₂] : Euc 2)) := by
      have heq : (fun z : Euc4 =>
          (WithLp.toLp 2 ![8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 k₁,
            8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 k₂] : Euc 2)) =
          fun z : Euc4 => WithLp.toLp 2 (fun i : Fin 2 =>
          ![fun z : Euc4 => 8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 k₁,
            fun z : Euc4 => 8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 k₂] i z) := by
        funext z; ext i; fin_cases i <;> rfl
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_const.mul ((contDiff_euc3_coord k₁).comp hq_cd)
        · exact contDiff_const.mul ((contDiff_euc3_coord k₂).comp hq_cd))
    have hp2 : ContDiff ℝ ∞ (fun z : Euc4 =>
        (WithLp.toLp 2 ![c₀ * (euc4ToEuc2Prod z).2 0,
          c_add + c₁ * (euc4ToEuc2Prod z).2 1] : Euc 2)) := by
      have heq : (fun z : Euc4 =>
          (WithLp.toLp 2 ![c₀ * (euc4ToEuc2Prod z).2 0,
            c_add + c₁ * (euc4ToEuc2Prod z).2 1] : Euc 2)) =
          fun z : Euc4 => WithLp.toLp 2 (fun i : Fin 2 =>
          ![fun z : Euc4 => c₀ * (euc4ToEuc2Prod z).2 0,
            fun z : Euc4 => c_add + c₁ * (euc4ToEuc2Prod z).2 1] i z) := by
        funext z; ext i; fin_cases i <;> rfl
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_snd.comp euc4ToEuc2Prod_contDiff))
        · exact contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_snd.comp euc4ToEuc2Prod_contDiff))))
    exact euc2ProdToEuc4CLM.contDiff.comp (hp1.prodMk hp2)
  have hF_fd := (hF_cd.differentiable (by simp) z₀).hasFDerivAt
  have hfd_c (i : Fin 4) : (fderiv ℝ F z₀ d) i = 0 := by simpa using congrArg (fun z : Euc4 => z i) hd
  have hfd0 : HasFDerivAt (fun z : Euc4 => F z 0)
      ((8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) k₁).comp
        ((fderiv ℝ (sphereLocalParam4D x) (sphereLocalCoord4D x)).comp euc4FstCLM))) z₀ := by
    simpa [F, euc2ProdToEuc4] using ((EuclideanSpace.proj (𝕜 := ℝ) k₁).hasFDerivAt.comp z₀ h1_fd).const_mul 8
  have hfd1 : HasFDerivAt (fun z : Euc4 => F z 1)
      ((8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) k₂).comp
        ((fderiv ℝ (sphereLocalParam4D x) (sphereLocalCoord4D x)).comp euc4FstCLM))) z₀ := by
    simpa [F, euc2ProdToEuc4] using ((EuclideanSpace.proj (𝕜 := ℝ) k₂).hasFDerivAt.comp z₀ h1_fd).const_mul 8
  have hfd2 : HasFDerivAt (fun z : Euc4 => F z 2)
      (c₀ • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) z₀ := by
    simpa [F, euc2ProdToEuc4, euc4SndCLM] using
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).hasFDerivAt).const_mul c₀
  have hfd3 : HasFDerivAt (fun z : Euc4 => F z 3)
      (c₁ • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) z₀ := by
    simpa [F, euc2ProdToEuc4, euc4SndCLM] using
      ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).hasFDerivAt).const_mul c₁).const_add c_add
  have hc0 : 8 * dq k₁ = 0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp z₀ hF_fd
    simpa [dq, du, euc4FstCLM, hfd_c 0] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L d) (h.unique hfd0)).symm
  have hc1 : 8 * dq k₂ = 0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp z₀ hF_fd
    simpa [dq, du, euc4FstCLM, hfd_c 1] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L d) (h.unique hfd1)).symm
  have hc2 : c₀ * dw 0 = 0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp z₀ hF_fd
    simpa [dw, euc4SndCLM, hfd_c 2] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L d) (h.unique hfd2)).symm
  have hc3 : c₁ * dw 1 = 0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp z₀ hF_fd
    simpa [dw, euc4SndCLM, hfd_c 3] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L d) (h.unique hfd3)).symm
  have hdq1 : dq k₁ = 0 := by linarith
  have hdq2 : dq k₂ = 0 := by linarith
  have hdq_orth : x.1 0 * dq 0 + x.1 1 * dq 1 + x.1 2 * dq 2 = 0 := by
    have h := sphereS2_tangent_orth (contDiff_sphereLocalParam4D_local x)
      (sphereLocalParam4D_mem_sphere_local x) (sphereLocalCoord4D x) du
    rwa [sphereLocalParam4D_sphereLocalCoord4D] at h
  have hdqn : dq k_n = 0 := by
    fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k_n <;> simp_all
  have hdq_z : dq = 0 := by
    ext i
    fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k_n <;> fin_cases i <;> simp_all
  have hdu : du = 0 := by
    dsimp only [dq] at hdq_z
    unfold sphereLocalParam4D at hdq_z
    split_ifs at hdq_z
    · exact sphereS2HemispherePlus_fderiv_inj _ (by simpa using hdq_z)
    · exact sphereS2HemisphereMinusOriented_fderiv_inj _ (by simpa using hdq_z)
  have hdw0 : dw 0 = 0 := (mul_eq_zero.mp hc2).resolve_left hc₀
  have hdw1 : dw 1 = 0 := (mul_eq_zero.mp hc3).resolve_left hc₁
  have hdw : dw = 0 := by ext i; fin_cases i <;> assumption
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod d]; change euc2ProdToEuc4 (du, dw) = 0
  rw [hdu, hdw]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]

/-- Complete packaged manifold symmetric contraction sphere built from `C`, `M_A`, `M_B`. -/
structure SwarmW13SymContractionSphere
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K)
    {b_A b_B : FramedDiskBoundary M K}
    (M_A : CInfFramedDisc b_A) (M_B : CInfFramedDisc b_B)
    (ε η_M : ℝ) where
  η : ℝ
  η_pos : 0 < η
  η_le : η ≤ min (ε / 2) (1 / 64)
  η_leM : 2 * η ≤ 1 / 4 * η_M
  ε_bound : ε + 2 * η ≤ 3 / 4 * η_M
  sphere : CInfFramedSphere M K
  extMap_eq_symLift : sphere.extMap = symLiftExt C M_A.extMap M_B.extMap ε η η_M
  regular : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 (sphere.framing (x, v)) ∘ sphereLocalFramedMap4D sphere x)
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  framing_subset : Set.range sphere.framing ⊆
    Set.range M_A.framing ∪ Set.range M_B.framing ∪
      C.scaledEmbed '' Metric.ball (0 : Euc4) 2
  capB_agree : ∀ (q : SphereS2) (w : ClosedD2), symRadSqB q.1 ≤ 1 / 64 →
    sphere.framing (q, w) = M_B.extMap (symCapArgB ε η η_M (q.1, w.1))
  capA_agree : ∀ (q : SphereS2) (w : ClosedD2), symRadSqA q.1 ≤ 1 / 64 →
    sphere.framing (q, w) = M_A.extMap (symCapArgA ε η η_M (q.1, w.1))
  model_agree : ∀ (q : SphereS2) (w : ClosedD2),
    1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
    sphere.framing (q, w) = C.scaledEmbed (symModel ε η (q.1, w.1))
  hit_eq : sphere.core symHitPole = C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))

set_option maxHeartbeats 800000 in
/-- **Universal Manifold Symmetric Contraction Builder (`swarmW13_build_symContractionSphere`)**:
Given ANY `C : SmoothChart4D M K` (`4 * C.scale < C.radius`), `0 < ε ≤ 1/4`, `0 < η_M` with
`ε ≤ η_M / 2`, and ANY regular framed discs `M_A`, `M_B` matching `symFlatMeridian{A,B} η_M`
on `{1/2 ≤ ‖p.1‖}`, unconditionally produces a globally `C^∞`, everywhere-regular
`SwarmW13SymContractionSphere C M_A M_B ε η_M`! -/
theorem swarmW13_build_symContractionSphere
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {b_A b_B : FramedDiskBoundary M K}
    (M_A : CInfFramedDisc b_A) (M_B : CInfFramedDisc b_B)
    (hMA_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (M_A.extMap (handleToEuc4 p)) ∘ M_A.extMap) (handleToEuc4 p)))
    (hMB_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (M_B.extMap (handleToEuc4 p)) ∘ M_B.extMap) (handleToEuc4 p)))
    {ε η_M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p)) :
    Nonempty (SwarmW13SymContractionSphere C M_A M_B ε η_M) := by
  classical
  obtain ⟨η₀, hη₀_pos, hη₀_le, hη_props⟩ := exists_symModel_regular_eta hε0 hε1
  let η : ℝ := min η₀ (η_M / 8)
  have hη_pos : 0 < η := lt_min hη₀_pos (by positivity)
  have hη_le0 : η ≤ η₀ := min_le_left _ _
  have hη_leε : η ≤ min (ε / 2) (1 / 64) := hη_le0.trans hη₀_le
  have hη_le32 : η ≤ 1 / 32 := (hη_leε.trans (min_le_right _ _)).trans (by norm_num)
  have hη_leM : 2 * η ≤ 1 / 4 * η_M := by have := min_le_right η₀ (η_M / 8); linarith
  have hε_le : ε + 2 * η ≤ 3 / 4 * η_M := by linarith
  obtain ⟨hBall2, hMod_bij⟩ := hη_props hη_pos hη_le0
  let extM := symLiftExt C M_A.extMap M_B.extMap ε η η_M
  have hExt_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM :=
    symLiftExt_contMDiff C hR M_A M_B hε0 hε1 hη_pos hη_le32 hηM hη_leM hε_le hMA_col hMB_col
  have hCapB_eq : ∀ (q : SphereS2) (w : ClosedD2), symRadSqB q.1 ≤ 1 / 64 →
      extM (q.1, w.1) = M_B.extMap (symCapArgB ε η η_M (q.1, w.1)) := by
    intro q w hB
    have hnotA : ¬ symRadSqA q.1 ≤ 1 / 128 := fun h =>
      symRadSq_disjoint q.1 (hB.trans (by norm_num)) (h.trans (by norm_num))
    dsimp only [extM, symLiftExt]
    by_cases h1 : symRadSqB q.1 ≤ 1 / 128
    · simp only [h1, ↓reduceIte]
    · simp only [h1, hnotA, ↓reduceIte]
      obtain ⟨h, hEq, hge, hfl⟩ := symCapArgB_mem_handle (p := (q.1, w.1)) hε0 hη_pos hηM hη_leM hε_le hB
      rw [hEq, M_B.extMap_eq h, hMB_col h (hge (by linarith)), hfl, symBlendModel_eq_flatB hB,
        a4BallClamp_eq_self (symFlatB_mem_closedBall2 hε0 hε1 hη_pos hη_le32 hB)]
  have hCapA_eq : ∀ (q : SphereS2) (w : ClosedD2), symRadSqA q.1 ≤ 1 / 64 →
      extM (q.1, w.1) = M_A.extMap (symCapArgA ε η η_M (q.1, w.1)) := by
    intro q w hA
    have hnotB : ¬ symRadSqB q.1 ≤ 1 / 128 := fun h =>
      symRadSq_disjoint q.1 (h.trans (by norm_num)) (hA.trans (by norm_num))
    dsimp only [extM, symLiftExt]
    by_cases h2 : symRadSqA q.1 ≤ 1 / 128
    · simp only [hnotB, h2, ↓reduceIte]
    · simp only [hnotB, h2, ↓reduceIte]
      obtain ⟨h, hEq, hge, hfl⟩ := symCapArgA_mem_handle (p := (q.1, w.1)) hε0 hη_pos hηM hη_leM hε_le hA
      rw [hEq, M_A.extMap_eq h, hMA_col h (hge (by linarith)), hfl, symBlendModel_eq_flatA hA,
        a4BallClamp_eq_self (symFlatA_mem_closedBall2 hε0 hε1 hη_pos hη_le32 hA)]
  have hMod_eq : ∀ (q : SphereS2) (w : ClosedD2),
      1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
      extM (q.1, w.1) = C.scaledEmbed (symModel ε η (q.1, w.1)) := by
    intro q w hB hA
    dsimp only [extM, symLiftExt]
    simp only [not_le_of_gt hB, not_le_of_gt hA, ↓reduceIte]
    rw [symBlendModel_eq_symModel_on_sphere ε η q w.1,
      swarmClamp2D_eq_self (mem_closedBall_zero_iff.mp w.2),
      a4BallClamp_eq_self (Metric.ball_subset_closedBall
        (hBall2 q (by linarith [mem_closedBall_zero_iff.mp w.2])))]
  have hSub : Set.range (fun p : SphereS2 × ClosedD2 => extM (p.1.1, p.2.1)) ⊆
      Set.range M_A.framing ∪ Set.range M_B.framing ∪ C.scaledEmbed '' Metric.ball (0 : Euc4) 2 := by
    rintro _ ⟨⟨q, w⟩, rfl⟩
    dsimp only
    by_cases hB : symRadSqB q.1 ≤ 1 / 128
    · left; right
      rw [hCapB_eq q w (hB.trans (by norm_num))]
      obtain ⟨h, hEq, _, _⟩ := symCapArgB_mem_handle (p := (q.1, w.1)) hε0 hη_pos hηM hη_leM hε_le (hB.trans (by norm_num))
      rw [hEq, M_B.extMap_eq h]; exact ⟨h, rfl⟩
    · push Not at hB
      by_cases hA : symRadSqA q.1 ≤ 1 / 128
      · left; left
        rw [hCapA_eq q w (hA.trans (by norm_num))]
        obtain ⟨h, hEq, _, _⟩ := symCapArgA_mem_handle (p := (q.1, w.1)) hε0 hη_pos hηM hη_leM hε_le (hA.trans (by norm_num))
        rw [hEq, M_A.extMap_eq h]; exact ⟨h, rfl⟩
      · push Not at hA
        right
        rw [hMod_eq q w hB hA]
        exact ⟨_, hBall2 q (by linarith [mem_closedBall_zero_iff.mp w.2]), rfl⟩
  have hDisj_K : Disjoint (Set.range fun p : SphereS2 × ClosedD2 => extM (p.1.1, p.2.1)) K := by
    refine Disjoint.mono_left hSub ?_
    refine (M_A.disjoint_K.union_left M_B.disjoint_K).union_left ?_
    exact C.imgBall_disjoint_K.mono_left
      ((Set.image_mono Metric.ball_subset_closedBall).trans
        (C.scaledEmbed_subset_imgBall (by linarith [C.scale_pos] : 2 * C.scale ≤ C.radius)))
  have hReg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extM (x.1, v.1)) ∘
        fun z : Euc4 => extM (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    intro x v
    set z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    have hq_z0 : sphereLocalParam4D x (euc4ToEuc2Prod z₀).1 = x.1 := by
      simp [z₀, sphereLocalParam4D_sphereLocalCoord4D]
    have hv_z0 : (euc4ToEuc2Prod z₀).2 = v.1 := by simp [z₀]
    have hq_cont : Continuous (fun z : Euc4 => sphereLocalParam4D x (euc4ToEuc2Prod z).1) :=
      (contDiff_sphereLocalParam4D_local x).continuous.comp (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous)
    by_cases hB : symRadSqB x.1 < 1 / 64
    · obtain ⟨hz_gt, _, _⟩ := sphereS2_of_symRadSqB_le (hB.le.trans (by norm_num))
      obtain ⟨h_std, h_eq, _, _⟩ := symCapArgB_mem_handle (p := (x.1, v.1)) hε0 hη_pos hηM hη_leM hε_le hB.le
      have hopen : IsOpen {z : Euc4 | symRadSqB (sphereLocalParam4D x (euc4ToEuc2Prod z).1) < 1 / 64 ∧
          7 / 8 < |sphereLocalParam4D x (euc4ToEuc2Prod z).1 2| ∧ ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} :=
        (isOpen_lt (contDiff_symRadSqB.continuous.comp hq_cont) continuous_const).inter
          ((isOpen_lt continuous_const (((contDiff_euc3_coord 2).continuous.comp hq_cont).abs)).inter
            (isOpen_lt ((continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous).norm.pow 2) continuous_const))
      have hz0_in : z₀ ∈ {z : Euc4 | symRadSqB (sphereLocalParam4D x (euc4ToEuc2Prod z).1) < 1 / 64 ∧
          7 / 8 < |sphereLocalParam4D x (euc4ToEuc2Prod z).1 2| ∧ ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} := by
        refine ⟨by rw [hq_z0]; exact hB, by rw [hq_z0]; exact hz_gt, ?_⟩
        rw [hv_z0]; have hv := mem_closedBall_zero_iff.mp v.2; nlinarith [norm_nonneg v.1]
      let argB : Euc4 → Euc4 := fun z =>
        symCapArgB ε η η_M (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
      have hev : (fun z : Euc4 => extM (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
          =ᶠ[𝓝 z₀] M_B.extMap ∘ argB := by
        filter_upwards [hopen.mem_nhds hz0_in] with z ⟨hzB, _, _⟩
        have hnotA : ¬ symRadSqA (sphereLocalParam4D x (euc4ToEuc2Prod z).1) ≤ 1 / 128 := fun h =>
          symRadSq_disjoint _ (hzB.le.trans (by norm_num)) (h.trans (by norm_num))
        dsimp only [extM, symLiftExt, Function.comp_apply, argB]
        by_cases h1 : symRadSqB (sphereLocalParam4D x (euc4ToEuc2Prod z).1) ≤ 1 / 128
        · simp only [h1, ↓reduceIte]
        · simp only [h1, hnotA, ↓reduceIte]
          obtain ⟨h', hEq', hge', hfl'⟩ := symCapArgB_mem_handle
            (p := (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
            hε0 hη_pos hηM hη_leM hε_le hzB.le
          rw [hEq', M_B.extMap_eq h', hMB_col h' (hge' (by linarith)), hfl',
            symBlendModel_eq_flatB hzB.le,
            a4BallClamp_eq_self (symFlatB_mem_closedBall2 hε0 hε1 hη_pos hη_le32 hzB.le)]
      have hargB_z0 : argB z₀ = handleToEuc4 h_std := by simp only [argB, hq_z0, hv_z0]; exact h_eq
      have hExt_z0 : extM (x.1, v.1) = M_B.extMap (handleToEuc4 h_std) := by rw [hCapB_eq x v hB.le, h_eq]
      rw [hExt_z0, (hev.fun_comp (chartAt Euc4 (M_B.extMap (handleToEuc4 h_std)))).fderiv_eq]
      have hargB_cd : ContDiff ℝ ∞ argB :=
        (contDiff_symCapArgB ε η η_M).comp
          (((contDiff_sphereLocalParam4D_local x).comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
            (contDiff_snd.comp euc4ToEuc2Prod_contDiff))
      have hMB_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (M_B.extMap (handleToEuc4 h_std)) ∘ M_B.extMap)
          (handleToEuc4 h_std) :=
        contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp _
            M_B.contMDiff_extMap.contMDiffAt)
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (M_B.extMap (handleToEuc4 h_std)) ∘ M_B.extMap) ∘ argB) z₀)
      rw [fderiv_comp z₀ (hargB_z0.symm ▸ hMB_cd.differentiableAt (by simp))
        (hargB_cd.differentiable (by simp) z₀), hargB_z0]
      refine (hMB_bij h_std).comp ?_
      have hx2_ne : x.1 2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hz_gt; norm_num at hz_gt
      have harg_ev : argB =ᶠ[𝓝 z₀] fun z : Euc4 =>
          euc2ProdToEuc4
            (WithLp.toLp 2 ![8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 0,
              8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 1],
             WithLp.toLp 2 ![(η / η_M) * (euc4ToEuc2Prod z).2 0,
              symSign (x.1 2) * (ε / η_M) + (symSign (x.1 2) * (η / η_M)) * (euc4ToEuc2Prod z).2 1]) := by
        have hsign_open : IsOpen {z : Euc4 | 0 < x.1 2 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 2} :=
          isOpen_lt continuous_const (continuous_const.mul ((contDiff_euc3_coord 2).continuous.comp hq_cont))
        have hz0_sign : z₀ ∈ {z : Euc4 | 0 < x.1 2 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 2} := by
          change 0 < x.1 2 * sphereLocalParam4D x (euc4ToEuc2Prod z₀).1 2
          rw [hq_z0]; exact mul_self_pos.mpr hx2_ne
        filter_upwards [Filter.inter_mem (hopen.mem_nhds hz0_in) (hsign_open.mem_nhds hz0_sign)] with z ⟨⟨_, hz78, hw2⟩, hsame⟩
        change 7 / 8 < |sphereLocalParam4D x (euc4ToEuc2Prod z).1 2| at hz78
        change ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2 at hw2
        change 0 < x.1 2 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 2 at hsame
        have hax : symAxisB (sphereLocalParam4D x (euc4ToEuc2Prod z).1 2) = 0 := by
          simp [symAxisB, symB2_eq_one hz78.le]
        have hcl : swarmClamp2D (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod z).2 :=
          swarmClamp2D_eq_self_of_sq_le hw2.le
        have hss : symSignSmooth (sphereLocalParam4D x (euc4ToEuc2Prod z).1 2) = symSign (x.1 2) := by
          rw [symSignSmooth_eq_symSign (by linarith)]
          rcases lt_or_gt_of_ne hx2_ne with hneg | hpos
          · rw [symSign_neg (by nlinarith), symSign_neg hneg]
          · rw [symSign_pos (by nlinarith), symSign_pos hpos]
        ext i; fin_cases i
        all_goals simp [argB, symCapArgB, euc2ProdToEuc4, hax, hcl, hss]; try ring
      rw [harg_ev.fderiv_eq]
      have hsne : symSign (x.1 2) ≠ 0 := by intro h0; have := symSign_sq (x.1 2); rw [h0] at this; norm_num at this
      exact symCapArg_loc_bijective x v (k₁ := 0) (k₂ := 1) (k_n := 2) (by decide) hx2_ne
        (div_pos hη_pos hηM).ne' (mul_ne_zero hsne (div_pos hη_pos hηM).ne')
    · push Not at hB
      by_cases hA : symRadSqA x.1 < 1 / 64
      · obtain ⟨hy_gt, _, _⟩ := sphereS2_of_symRadSqA_le (hA.le.trans (by norm_num))
        obtain ⟨h_std, h_eq, _, _⟩ := symCapArgA_mem_handle (p := (x.1, v.1)) hε0 hη_pos hηM hη_leM hε_le hA.le
        have hopen : IsOpen {z : Euc4 | symRadSqA (sphereLocalParam4D x (euc4ToEuc2Prod z).1) < 1 / 64 ∧
            7 / 8 < |sphereLocalParam4D x (euc4ToEuc2Prod z).1 1| ∧ ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} :=
          (isOpen_lt (contDiff_symRadSqA.continuous.comp hq_cont) continuous_const).inter
            ((isOpen_lt continuous_const (((contDiff_euc3_coord 1).continuous.comp hq_cont).abs)).inter
              (isOpen_lt ((continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous).norm.pow 2) continuous_const))
        have hz0_in : z₀ ∈ {z : Euc4 | symRadSqA (sphereLocalParam4D x (euc4ToEuc2Prod z).1) < 1 / 64 ∧
            7 / 8 < |sphereLocalParam4D x (euc4ToEuc2Prod z).1 1| ∧ ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} := by
          refine ⟨by rw [hq_z0]; exact hA, by rw [hq_z0]; exact hy_gt, ?_⟩
          rw [hv_z0]; have hv := mem_closedBall_zero_iff.mp v.2; nlinarith [norm_nonneg v.1]
        let argA : Euc4 → Euc4 := fun z =>
          symCapArgA ε η η_M (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
        have hev : (fun z : Euc4 => extM (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
            =ᶠ[𝓝 z₀] M_A.extMap ∘ argA := by
          filter_upwards [hopen.mem_nhds hz0_in] with z ⟨hzA, _, _⟩
          have hnotB : ¬ symRadSqB (sphereLocalParam4D x (euc4ToEuc2Prod z).1) ≤ 1 / 128 := fun h =>
            symRadSq_disjoint _ (h.trans (by norm_num)) (hzA.le.trans (by norm_num))
          dsimp only [extM, symLiftExt, Function.comp_apply, argA]
          by_cases h2 : symRadSqA (sphereLocalParam4D x (euc4ToEuc2Prod z).1) ≤ 1 / 128
          · simp only [hnotB, h2, ↓reduceIte]
          · simp only [hnotB, h2, ↓reduceIte]
            obtain ⟨h', hEq', hge', hfl'⟩ := symCapArgA_mem_handle
              (p := (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
              hε0 hη_pos hηM hη_leM hε_le hzA.le
            rw [hEq', M_A.extMap_eq h', hMA_col h' (hge' (by linarith)), hfl',
              symBlendModel_eq_flatA hzA.le,
              a4BallClamp_eq_self (symFlatA_mem_closedBall2 hε0 hε1 hη_pos hη_le32 hzA.le)]
        have hargA_z0 : argA z₀ = handleToEuc4 h_std := by simp only [argA, hq_z0, hv_z0]; exact h_eq
        have hExt_z0 : extM (x.1, v.1) = M_A.extMap (handleToEuc4 h_std) := by rw [hCapA_eq x v hA.le, h_eq]
        rw [hExt_z0, (hev.fun_comp (chartAt Euc4 (M_A.extMap (handleToEuc4 h_std)))).fderiv_eq]
        have hargA_cd : ContDiff ℝ ∞ argA :=
          (contDiff_symCapArgA ε η η_M).comp
            (((contDiff_sphereLocalParam4D_local x).comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
              (contDiff_snd.comp euc4ToEuc2Prod_contDiff))
        have hMA_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (M_A.extMap (handleToEuc4 h_std)) ∘ M_A.extMap)
            (handleToEuc4 h_std) :=
          contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp _
              M_A.contMDiff_extMap.contMDiffAt)
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (M_A.extMap (handleToEuc4 h_std)) ∘ M_A.extMap) ∘ argA) z₀)
        rw [fderiv_comp z₀ (hargA_z0.symm ▸ hMA_cd.differentiableAt (by simp))
          (hargA_cd.differentiable (by simp) z₀), hargA_z0]
        refine (hMA_bij h_std).comp ?_
        have hx1_ne : x.1 1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hy_gt; norm_num at hy_gt
        have harg_ev : argA =ᶠ[𝓝 z₀] fun z : Euc4 =>
            euc2ProdToEuc4
              (WithLp.toLp 2 ![8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 0,
                8 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 2],
               WithLp.toLp 2 ![-(η / η_M) * (euc4ToEuc2Prod z).2 0,
                symSign (x.1 1) * (ε / η_M) + (symSign (x.1 1) * (η / η_M)) * (euc4ToEuc2Prod z).2 1]) := by
          have hsign_open : IsOpen {z : Euc4 | 0 < x.1 1 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 1} :=
            isOpen_lt continuous_const (continuous_const.mul ((contDiff_euc3_coord 1).continuous.comp hq_cont))
          have hz0_sign : z₀ ∈ {z : Euc4 | 0 < x.1 1 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 1} := by
            change 0 < x.1 1 * sphereLocalParam4D x (euc4ToEuc2Prod z₀).1 1
            rw [hq_z0]; exact mul_self_pos.mpr hx1_ne
          filter_upwards [Filter.inter_mem (hopen.mem_nhds hz0_in) (hsign_open.mem_nhds hz0_sign)] with z ⟨⟨_, hy78, hw2⟩, hsame⟩
          change 7 / 8 < |sphereLocalParam4D x (euc4ToEuc2Prod z).1 1| at hy78
          change ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2 at hw2
          change 0 < x.1 1 * sphereLocalParam4D x (euc4ToEuc2Prod z).1 1 at hsame
          have hax : symAxisA (sphereLocalParam4D x (euc4ToEuc2Prod z).1 1) = 0 := by
            simp [symAxisA, symB2_eq_one hy78.le]
          have hcl : swarmClamp2D (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod z).2 :=
            swarmClamp2D_eq_self_of_sq_le hw2.le
          have hss : symSignSmooth (sphereLocalParam4D x (euc4ToEuc2Prod z).1 1) = symSign (x.1 1) := by
            rw [symSignSmooth_eq_symSign (by linarith)]
            rcases lt_or_gt_of_ne hx1_ne with hneg | hpos
            · rw [symSign_neg (by nlinarith), symSign_neg hneg]
            · rw [symSign_pos (by nlinarith), symSign_pos hpos]
          ext i; fin_cases i
          all_goals simp [argA, symCapArgA, euc2ProdToEuc4, hax, hcl, hss]; try ring
        rw [harg_ev.fderiv_eq]
        have hsne : symSign (x.1 1) ≠ 0 := by intro h0; have := symSign_sq (x.1 1); rw [h0] at this; norm_num at this
        exact symCapArg_loc_bijective x v (k₁ := 0) (k₂ := 2) (k_n := 1) (by decide) hx1_ne
          (neg_ne_zero.mpr (div_pos hη_pos hηM).ne') (mul_ne_zero hsne (div_pos hη_pos hηM).ne')
      · push Not at hA
        have hopen : IsOpen {z : Euc4 | 1 / 128 < symRadSqB (sphereLocalParam4D x (euc4ToEuc2Prod z).1) ∧
            1 / 128 < symRadSqA (sphereLocalParam4D x (euc4ToEuc2Prod z).1) ∧ ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} :=
          (isOpen_lt continuous_const (contDiff_symRadSqB.continuous.comp hq_cont)).inter
            ((isOpen_lt continuous_const (contDiff_symRadSqA.continuous.comp hq_cont)).inter
              (isOpen_lt ((continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous).norm.pow 2) continuous_const))
        have hz0_in : z₀ ∈ {z : Euc4 | 1 / 128 < symRadSqB (sphereLocalParam4D x (euc4ToEuc2Prod z).1) ∧
            1 / 128 < symRadSqA (sphereLocalParam4D x (euc4ToEuc2Prod z).1) ∧ ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} := by
          refine ⟨by rw [hq_z0]; linarith, by rw [hq_z0]; linarith, ?_⟩
          rw [hv_z0]; have hv := mem_closedBall_zero_iff.mp v.2; nlinarith [norm_nonneg v.1]
        let modF : Euc4 → Euc4 := fun z =>
          symModel ε η (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
        have hev : (fun z : Euc4 => extM (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
            =ᶠ[𝓝 z₀] C.scaledEmbed ∘ modF := by
          filter_upwards [hopen.mem_nhds hz0_in] with z ⟨hzB, hzA, hw2⟩
          let qz : SphereS2 := ⟨sphereLocalParam4D x (euc4ToEuc2Prod z).1, sphereLocalParam4D_mem_sphere_local x _⟩
          have hw_le2 : ‖(euc4ToEuc2Prod z).2‖ ≤ 2 := by nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]
          dsimp only [extM, symLiftExt, Function.comp_apply, modF]
          simp only [not_le_of_gt hzB, not_le_of_gt hzA, ↓reduceIte]
          rw [symBlendModel_eq_symModel_on_sphere ε η qz _,
            swarmClamp2D_eq_self_of_sq_le hw2.le,
            a4BallClamp_eq_self (Metric.ball_subset_closedBall (hBall2 qz hw_le2))]
        have hExt_z0 : extM (x.1, v.1) = C.scaledEmbed (symModel ε η (x.1, v.1)) :=
          hMod_eq x v (by linarith) (by linarith)
        have hmod_z0 : modF z₀ = symModel ε η (x.1, v.1) := by simp [modF, hq_z0, hv_z0]
        rw [hExt_z0, (hev.fun_comp (chartAt Euc4 (C.scaledEmbed (symModel ε η (x.1, v.1))))).fderiv_eq]
        have hmod_cd : ContDiff ℝ ∞ modF :=
          (contDiff_symModel ε η).comp
            (((contDiff_sphereLocalParam4D_local x).comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
              (contDiff_snd.comp euc4ToEuc2Prod_contDiff))
        have hC_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (C.scaledEmbed (symModel ε η (x.1, v.1))) ∘ C.scaledEmbed)
            (symModel ε η (x.1, v.1)) :=
          contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp _
            ((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.contMDiffAt
              (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (hBall2 x (by linarith [mem_closedBall_zero_iff.mp v.2]))))))
        have hC_bij : Function.Bijective (fderiv ℝ
            (chartAt Euc4 (C.scaledEmbed (symModel ε η (x.1, v.1))) ∘ C.scaledEmbed)
            (symModel ε η (x.1, v.1))) :=
          (OpenChart4D_A4.ofSmoothChart4D C hR).regular _
            (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (hBall2 x (by linarith [mem_closedBall_zero_iff.mp v.2])))
        change Function.Bijective (fderiv ℝ
          ((chartAt Euc4 (C.scaledEmbed (symModel ε η (x.1, v.1))) ∘ C.scaledEmbed) ∘ modF) z₀)
        rw [fderiv_comp z₀ (hmod_z0.symm ▸ hC_cd.differentiableAt (by simp))
          (hmod_cd.differentiable (by simp) z₀), hmod_z0]
        exact hC_bij.comp (hMod_bij x v)
  have hLocInj : ∀ p : SphereS2 × ClosedD2, ∃ U ∈ 𝓝 p,
      Set.InjOn (fun q : SphereS2 × ClosedD2 => extM (q.1.1, q.2.1)) U := by
    rintro ⟨x, v⟩
    set z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    let e := chartAt Euc4 (extM (x.1, v.1))
    let F : Euc4 → Euc4 := e ∘ fun z : Euc4 =>
      extM (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    have hF_cd : ContDiffAt ℝ ∞ F z₀ := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (fun z : Euc4 => extM (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) z₀ :=
        hExt_sm.contMDiffAt.comp z₀ (((contDiff_sphereLocalParam4D_local x).comp
          (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
          (contDiff_snd.comp euc4ToEuc2Prod_contDiff)).contMDiff.contMDiffAt
      have hsrc : extM (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1, (euc4ToEuc2Prod z₀).2) ∈ e.source := by
        simp only [z₀, euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
        exact mem_chart_source Euc4 _
      exact contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hsrc).comp z₀ h1)
    have hF_bij : Function.Bijective (fderiv ℝ F z₀) := hReg x v
    let L : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective (fderiv ℝ F z₀).toLinearMap hF_bij).toContinuousLinearEquiv
    have hfd : HasFDerivAt F (L : Euc4 →L[ℝ] Euc4) z₀ :=
      (hF_cd.differentiableAt (by simp)).hasFDerivAt
    let ph := hF_cd.toOpenPartialHomeomorph F hfd (by simp)
    have hz0_ph : z₀ ∈ ph.source := hF_cd.mem_toOpenPartialHomeomorph_source hfd (by simp)
    let invChart : SphereS2 → Euc 2 := fun q =>
      if 0 ≤ x.1 2 then WithLp.toLp 2 ![q.1 0 / (1 + q.1 2), q.1 1 / (1 + q.1 2)]
      else WithLp.toLp 2 ![q.1 0 / (1 - q.1 2), -(q.1 1 / (1 - q.1 2))]
    have hinv_cont : ContinuousAt invChart x := by
      unfold invChart
      split_ifs with h
      · have heq : (fun q : SphereS2 => (WithLp.toLp 2 ![q.1 0 / (1 + q.1 2), q.1 1 / (1 + q.1 2)] : Euc 2)) =
            fun q => WithLp.toLp 2 (fun i : Fin 2 => ![fun q : SphereS2 => q.1 0 / (1 + q.1 2),
              fun q : SphereS2 => q.1 1 / (1 + q.1 2)] i q) := by funext q; ext i; fin_cases i <;> rfl
        rw [heq]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp (continuousAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact ((contDiff_euc3_coord 0).continuous.comp continuous_subtype_val).continuousAt.div
            (continuousAt_const.add ((contDiff_euc3_coord 2).continuous.comp continuous_subtype_val).continuousAt)
            (by change (1 : ℝ) + x.1 2 ≠ 0; linarith)
        · exact ((contDiff_euc3_coord 1).continuous.comp continuous_subtype_val).continuousAt.div
            (continuousAt_const.add ((contDiff_euc3_coord 2).continuous.comp continuous_subtype_val).continuousAt)
            (by change (1 : ℝ) + x.1 2 ≠ 0; linarith)
      · push Not at h
        have heq : (fun q : SphereS2 => (WithLp.toLp 2 ![q.1 0 / (1 - q.1 2), -(q.1 1 / (1 - q.1 2))] : Euc 2)) =
            fun q => WithLp.toLp 2 (fun i : Fin 2 => ![fun q : SphereS2 => q.1 0 / (1 - q.1 2),
              fun q : SphereS2 => -(q.1 1 / (1 - q.1 2))] i q) := by funext q; ext i; fin_cases i <;> rfl
        rw [heq]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp (continuousAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact ((contDiff_euc3_coord 0).continuous.comp continuous_subtype_val).continuousAt.div
            (continuousAt_const.sub ((contDiff_euc3_coord 2).continuous.comp continuous_subtype_val).continuousAt)
            (by change (1 : ℝ) - x.1 2 ≠ 0; linarith)
        · exact (((contDiff_euc3_coord 1).continuous.comp continuous_subtype_val).continuousAt.div
            (continuousAt_const.sub ((contDiff_euc3_coord 2).continuous.comp continuous_subtype_val).continuousAt)
            (by change (1 : ℝ) - x.1 2 ≠ 0; linarith)).neg
    have hinv_x : invChart x = sphereLocalCoord4D x := by unfold invChart sphereLocalCoord4D; split_ifs <;> rfl
    let toZ : SphereS2 × ClosedD2 → Euc4 := fun p => euc2ProdToEuc4 (invChart p.1, p.2.1)
    have htoZ_cont : ContinuousAt toZ (x, v) :=
      ContinuousAt.comp (f := fun p : SphereS2 × ClosedD2 => (invChart p.1, p.2.1))
        (g := euc2ProdToEuc4) euc2ProdToEuc4CLM.continuous.continuousAt
        ((ContinuousAt.comp (f := Prod.fst) (g := invChart) hinv_cont continuous_fst.continuousAt).prodMk
          (continuous_subtype_val.comp continuous_snd).continuousAt)
    have htoZ_x : toZ (x, v) = z₀ := by simp [toZ, hinv_x, z₀]
    have hopen_den : {p : SphereS2 × ClosedD2 |
        (if 0 ≤ x.1 2 then 0 < 1 + p.1.1 2 else 0 < 1 - p.1.1 2)} ∈ 𝓝 (x, v) := by
      split_ifs with h
      · exact (isOpen_lt continuous_const (continuous_const.add
          ((contDiff_euc3_coord 2).continuous.comp (continuous_subtype_val.comp continuous_fst)))).mem_nhds
          (by change (0 : ℝ) < 1 + x.1 2; linarith)
      · exact (isOpen_lt continuous_const (continuous_const.sub
          ((contDiff_euc3_coord 2).continuous.comp (continuous_subtype_val.comp continuous_fst)))).mem_nhds
          (by change (0 : ℝ) < 1 - x.1 2; linarith)
    have hU_mem : (toZ ⁻¹' ph.source) ∩ {p : SphereS2 × ClosedD2 |
        (if 0 ≤ x.1 2 then 0 < 1 + p.1.1 2 else 0 < 1 - p.1.1 2)} ∈ 𝓝 (x, v) :=
      Filter.inter_mem (htoZ_cont.preimage_mem_nhds (ph.open_source.mem_nhds (htoZ_x.symm ▸ hz0_ph))) hopen_den
    refine ⟨_, hU_mem, fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
    have hrec : ∀ p : SphereS2 × ClosedD2,
        (if 0 ≤ x.1 2 then 0 < 1 + p.1.1 2 else 0 < 1 - p.1.1 2) →
        sphereLocalParam4D x (invChart p.1) = p.1.1 := by
      intro p hpos
      have hsq := sphereS2_coord_sq_sum p.1
      unfold sphereLocalParam4D invChart
      split_ifs with h
      · simp only [h, ↓reduceIte] at hpos
        have hsd : stereoDenom (WithLp.toLp 2 ![p.1.1 0 / (1 + p.1.1 2), p.1.1 1 / (1 + p.1.1 2)]) =
            2 / (1 + p.1.1 2) := by
          unfold stereoDenom; simp; field_simp [hpos.ne']; nlinarith
        ext i; fin_cases i
        · simp [sphereS2HemispherePlus, hsd]; field_simp [hpos.ne']
        · simp [sphereS2HemispherePlus, hsd]; field_simp [hpos.ne']
        · simp [sphereS2HemispherePlus, hsd]; field_simp [hpos.ne']; nlinarith
      · simp only [h, ↓reduceIte] at hpos
        have hsd : stereoDenom (WithLp.toLp 2 ![p.1.1 0 / (1 - p.1.1 2), p.1.1 1 / (1 - p.1.1 2)]) =
            2 / (1 - p.1.1 2) := by
          unfold stereoDenom; simp; field_simp [hpos.ne']; nlinarith
        ext i; fin_cases i
        · simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, hsd]; field_simp [hpos.ne']
        · simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, hsd]; field_simp [hpos.ne']
        · simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, hsd]; field_simp [hpos.ne']; nlinarith
    have hF_eq : F (toZ p₁) = F (toZ p₂) := by
      dsimp only [F, Function.comp_apply, toZ]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
        hrec p₁ hp₁.2, hrec p₂ hp₂.2]
      dsimp only
      exact congrArg e hEq
    have hZ_eq : toZ p₁ = toZ p₂ := ph.injOn hp₁.1 hp₂.1 hF_eq
    have h1 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hZ_eq
    have h2 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hZ_eq
    simp only [toZ, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have hq_eq : p₁.1 = p₂.1 := Subtype.ext (by rw [← hrec p₁ hp₁.2, ← hrec p₂ hp₂.2, h1])
    exact Prod.ext hq_eq (Subtype.ext h2)
  let S_sph : CInfFramedSphere M K := {
    framing := ⟨fun p : SphereS2 × ClosedD2 => extM (p.1.1, p.2.1),
      hExt_sm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
    disjoint_K := hDisj_K
    locally_injective := hLocInj
    extMap := extM
    contMDiff_extMap := hExt_sm
    extMap_eq := fun _ _ => rfl }
  have hHit : S_sph.core symHitPole = C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) := by
    have hB_gt : 1 / 128 < symRadSqB symHitPole.1 := by
      simp [symRadSqB, symHitPole, symAxisB, symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; norm_num
    have hA_gt : 1 / 128 < symRadSqA symHitPole.1 := by
      simp [symRadSqA, symHitPole, symAxisA, symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; norm_num
    change extM (symHitPole.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) = _
    rw [hMod_eq symHitPole ⟨0, mem_closedBall_self zero_le_one⟩ hB_gt hA_gt,
      symModel_zero, symCore_at_hitPole]
  exact ⟨{
    η := η
    η_pos := hη_pos
    η_le := hη_leε
    η_leM := hη_leM
    ε_bound := hε_le
    sphere := S_sph
    extMap_eq_symLift := rfl
    regular := hReg
    framing_subset := hSub
    capB_agree := hCapB_eq
    capA_agree := hCapA_eq
    model_agree := hMod_eq
    hit_eq := hHit }⟩

end SymManifoldLift

end Poincare4DModern.Core
