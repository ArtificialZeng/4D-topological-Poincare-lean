import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIBasisCoreTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOffCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Smooth full-width basis transport in a model torus. Unlike a polar
normal map, the rectangle map is nonsingular at zero normal radius.
The full annular source includes the entire longitude circle, its radial
direction, and both framing coordinates. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Signed Cartesian normal rectangle, exactly polar at either outer edge. -/
def basisNormalRect (t w : ℝ) : Euc2 :=
  WithLp.toLp 2 ![t * Real.cos (w / 8), Real.sin (w / 8)]

def basisNormalRectMap (z : Euc2) : Euc2 :=
  basisNormalRect (z 0) (z 1)

def basisNormalRectInverse (v : Euc2) : Euc2 :=
  WithLp.toLp 2 ![v 0 / Real.cos (Real.arcsin (v 1)), 8 * Real.arcsin (v 1)]

private lemma basisNormalRect_angle_bounds {w : ℝ} (hw : |w| < 2) :
    w / 8 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  exact ⟨by linarith [(abs_lt.mp hw).1, Real.two_le_pi],
    by linarith [(abs_lt.mp hw).2, Real.two_le_pi]⟩

lemma basisNormalRect_cos_pos {w : ℝ} (hw : |w| < 2) :
    0 < Real.cos (w / 8) :=
  Real.cos_pos_of_mem_Ioo (basisNormalRect_angle_bounds hw)

lemma basisNormalRect_sin_abs_lt_one {w : ℝ} (hw : |w| < 2) :
    |Real.sin (w / 8)| < 1 := by
  have hc := basisNormalRect_cos_pos hw
  have hsq : Real.sin (w / 8) ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (w / 8)]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

theorem basisNormalRect_norm_sq (t w : ℝ) :
    ‖basisNormalRect t w‖ ^ 2 =
      t ^ 2 * Real.cos (w / 8) ^ 2 + Real.sin (w / 8) ^ 2 := by
  rw [euc2_norm_sq_expand]
  simp [basisNormalRect, mul_pow]

theorem basisNormalRect_norm_le_one {t : ℝ} (ht : |t| ≤ 1) (w : ℝ) :
    ‖basisNormalRect t w‖ ≤ 1 := by
  have ht2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hmul := mul_le_mul_of_nonneg_right ht2 (sq_nonneg (Real.cos (w / 8)))
  have hsq := basisNormalRect_norm_sq t w
  nlinarith [Real.cos_sq_add_sin_sq (w / 8), norm_nonneg (basisNormalRect t w)]

theorem basisNormalRect_norm_lt_two {t : ℝ} (ht : |t| < 5 / 4) (w : ℝ) :
    ‖basisNormalRect t w‖ < 2 := by
  have ht2 : t ^ 2 < (5 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hc : Real.cos (w / 8) ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq (w / 8)]
  have hs : Real.sin (w / 8) ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq (w / 8)]
  have hmul := mul_le_of_le_one_right (sq_nonneg t) hc
  have hsq := basisNormalRect_norm_sq t w
  nlinarith [norm_nonneg (basisNormalRect t w)]

theorem basisNormalRect_at_one (w : ℝ) :
    basisNormalRect 1 w = rotAngle2D (w / 8) torusBaseE0 := by
  rw [rotAngle2D_torusBaseE0]
  simp [basisNormalRect]

/-- The B-edge uses the opposite sign on the transverse normal coordinate. -/
theorem basisNormalRect_at_neg_one_neg (w : ℝ) :
    basisNormalRect (-1) (-w) = rotAngle2D (w / 8) torusAntiE0 := by
  rw [rotAngle2D_torusAntiE0]
  ext i; fin_cases i <;> simp [basisNormalRect, neg_div]

theorem basisNormalRect_at_zero_width (t : ℝ) :
    basisNormalRect t 0 = t • torusBaseE0 := by
  ext i; fin_cases i <;> simp [basisNormalRect, torusBaseE0]

theorem basisNormalRect_inverse_left (t w : ℝ) (hw : |w| < 2) :
    basisNormalRectInverse (basisNormalRect t w) = WithLp.toLp 2 ![t, w] := by
  have ha := basisNormalRect_angle_bounds hw
  have hsin : Real.arcsin (Real.sin (w / 8)) = w / 8 :=
    Real.arcsin_sin (by linarith [ha.1]) ha.2.le
  ext i; fin_cases i
  · simp [basisNormalRectInverse, basisNormalRect, hsin, (basisNormalRect_cos_pos hw).ne']
  · simp [basisNormalRectInverse, basisNormalRect, hsin]; ring

theorem basisNormalRect_contDiff :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => basisNormalRect x.1 x.2) := by
  unfold basisNormalRect
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_fst.mul (Real.contDiff_cos.comp (contDiff_snd.div_const 8))
  · exact Real.contDiff_sin.comp (contDiff_snd.div_const 8)

theorem basisNormalRectMap_contDiff : ContDiff ℝ ∞ basisNormalRectMap :=
  basisNormalRect_contDiff.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))

theorem basisNormalRectInverse_contDiffAt {v : Euc2} (hv : |v 1| < 1) :
    ContDiffAt ℝ ∞ basisNormalRectInverse v := by
  have hv' := abs_lt.mp hv
  have harc : ContDiffAt ℝ ∞ (Real.arcsin : ℝ → ℝ) (v 1) :=
    Real.contDiffAt_arcsin (ne_of_gt hv'.1) (ne_of_lt hv'.2)
  have hproj : ContDiffAt ℝ ∞ (fun u : Euc2 => u 1) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun u : Euc2 => Real.arcsin (u 1)) v :=
    ContDiffAt.comp (g := (Real.arcsin : ℝ → ℝ)) (f := fun u : Euc2 => u 1) v harc hproj
  have hc : Real.cos (Real.arcsin (v 1)) ≠ 0 := by
    rw [Real.cos_arcsin]
    exact (Real.sqrt_pos.mpr (by nlinarith [hv'.1, hv'.2])).ne'
  unfold basisNormalRectInverse
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp v
    (contDiffAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt).div
      (Real.contDiff_cos.contDiffAt.comp v ha) hc
  · exact contDiffAt_const.mul ha

private lemma basisTransport_bijective_fderiv_of_leftInv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F G : E → E} {z : E} (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G (F z))
    (hLeft : G ∘ F =ᶠ[𝓝 z] id) :
    Function.Bijective (fderiv ℝ F z) := by
  have h := hLeft.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hG hF, fderiv_id] at h
  have hi : Function.Injective (fderiv ℝ F z) := fun u v huv => by
    have ha (x : E) : fderiv ℝ G (F z) (fderiv ℝ F z x) = x :=
      congrArg (fun L : E →L[ℝ] E => L x) h
    rw [← ha u, ← ha v, huv]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

theorem basisNormalRectMap_injOn :
    InjOn basisNormalRectMap {z : Euc2 | |z 1| < 2} := by
  have hh (z : Euc2) (hz : |z 1| < 2) :
      basisNormalRectInverse (basisNormalRectMap z) = z := by
    rw [basisNormalRectMap, basisNormalRect_inverse_left _ _ hz]
    ext i; fin_cases i <;> rfl
  intro x hx y hy h
  rw [← hh x hx, ← hh y hy, h]

theorem basisNormalRectMap_bijective_fderiv {z : Euc2} (hz : |z 1| < 2) :
    Function.Bijective (fderiv ℝ basisNormalRectMap z) := by
  have hi : |(basisNormalRectMap z) 1| < 1 := basisNormalRect_sin_abs_lt_one hz
  apply basisTransport_bijective_fderiv_of_leftInv
    (basisNormalRectMap_contDiff.differentiable (by simp) z)
    ((basisNormalRectInverse_contDiffAt hi).differentiableAt (by simp))
  have hopen : IsOpen {v : Euc2 | |v 1| < 2} :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const
  filter_upwards [hopen.mem_nhds hz] with v hv
  change basisNormalRectInverse (basisNormalRectMap v) = v
  rw [basisNormalRectMap, basisNormalRect_inverse_left _ _ hv]
  ext i; fin_cases i <;> rfl

/-! ## Full 4D annular germ with native longitude and framing -/

/-- Radial transport parameter: radius 1 is the zero section, radius
3/4 is the native push-off seam, with room on both sides. -/
def basisFramedT (z : Euc4) : ℝ :=
  4 * (1 - ‖(euc4ToEuc2Prod z).1‖)

def basisFramedDirection (z : Euc4) : Euc2 :=
  ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1

def basisFramedCrossAngle (z : Euc4) : Euc2 :=
  rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0

def basisFramedSign (side : Bool) : ℝ := if side then -1 else 1

lemma basisFramedSign_abs (side : Bool) : |basisFramedSign side| = 1 := by
  cases side <;> simp [basisFramedSign]

lemma basisFramedSign_twice (side : Bool) (v : Euc2) :
    basisFramedSign side • (basisFramedSign side • v) = v := by
  cases side <;> simp [basisFramedSign]

def basisFramedV (side : Bool) (z : Euc4) : Euc2 :=
  basisFramedSign side • basisNormalRect (basisFramedT z) ((euc4ToEuc2Prod z).2 1)

def basisFramedTheta (side : Bool) (z : Euc4) : Euc2 :=
  if side then basisFramedCrossAngle z else basisFramedDirection z

def basisFramedPhi (side : Bool) (z : Euc4) : Euc2 :=
  if side then basisFramedDirection z else basisFramedCrossAngle z

def basisFramedTransport4D (side : Bool) (z : Euc4) : Euc4 :=
  torusThickMap (basisFramedTheta side z) (basisFramedPhi side z) (basisFramedV side z)

/-- The entire annulus, including the two seams and an open extension
past each one; no longitude angle cut. -/
def basisFramedTransportDom : Set Euc4 :=
  {z | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
    |basisFramedT z| < 5 / 4 ∧ |(euc4ToEuc2Prod z).2 0| < 2 ∧
      |(euc4ToEuc2Prod z).2 1| < 2}

theorem basisFramedTransportDom_open : IsOpen basisFramedTransportDom := by
  have ht : Continuous basisFramedT :=
    continuous_const.mul (continuous_const.sub euc4FstCLM.continuous.norm)
  have h (i : Fin 2) : Continuous (fun z : Euc4 => (euc4ToEuc2Prod z).2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp euc4SndCLM.continuous
  exact (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt ht.abs continuous_const).inter
      ((isOpen_lt (h 0).abs continuous_const).inter (isOpen_lt (h 1).abs continuous_const)))

lemma basisFramedDirection_norm {z : Euc4} (hz : z ∈ basisFramedTransportDom) :
    ‖basisFramedDirection z‖ = 1 := by
  have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  unfold basisFramedDirection
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

lemma basisFramedCrossAngle_norm (z : Euc4) : ‖basisFramedCrossAngle z‖ = 1 := by
  rw [basisFramedCrossAngle, norm_rotAngle2D, norm_torusAntiE0]

lemma basisFramedCrossAngle_coord0_lt_zero {z : Euc4} (hz : z ∈ basisFramedTransportDom) :
    basisFramedCrossAngle z 0 < 0 := by
  rw [basisFramedCrossAngle, rotAngle2D_torusAntiE0]
  change -Real.cos ((euc4ToEuc2Prod z).2 0 / 8) < 0
  linarith [basisNormalRect_cos_pos hz.2.2.1]

lemma basisFramedV_norm_le_one (side : Bool) {z : Euc4} (ht : |basisFramedT z| ≤ 1) :
    ‖basisFramedV side z‖ ≤ 1 := by
  rw [basisFramedV, norm_smul, Real.norm_eq_abs, basisFramedSign_abs, one_mul]
  exact basisNormalRect_norm_le_one ht _

lemma basisFramedV_norm_lt_two (side : Bool) {z : Euc4} (hz : z ∈ basisFramedTransportDom) :
    ‖basisFramedV side z‖ < 2 := by
  rw [basisFramedV, norm_smul, Real.norm_eq_abs, basisFramedSign_abs, one_mul]
  exact basisNormalRect_norm_lt_two hz.2.1 _

/-- Wide torus inverse lemma, allowing the signed normal transport to
extend beyond either closed seam. -/
private lemma basisFramed_wide_torus_inv {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 2) :
    torusThickMap θ φ v ∈ torusThickOpenDom ∧
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0, hθ, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc1, hφ, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ < 3 / 2 ∧
      1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ < 3 / 2
    rw [hn1, hn2]
    exact ⟨by linarith [(abs_lt.mp hv0).1], by linarith [(abs_lt.mp hv0).2],
      by linarith [(abs_lt.mp hv1).1], by linarith [(abs_lt.mp hv1).2]⟩
  · unfold torusThickInvTheta
    rw [hn1]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi
    rw [hn2]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc1.ne', one_smul]
  · unfold torusThickInvV
    rw [hn1, hn2]
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

theorem basisFramedTransport_inverseCoords (side : Bool) {z : Euc4}
    (hz : z ∈ basisFramedTransportDom) :
    basisFramedTransport4D side z ∈ torusThickOpenDom ∧
    torusThickInvTheta (basisFramedTransport4D side z) = basisFramedTheta side z ∧
    torusThickInvPhi (basisFramedTransport4D side z) = basisFramedPhi side z ∧
    torusThickInvV (basisFramedTransport4D side z) = basisFramedV side z := by
  apply basisFramed_wide_torus_inv
  · cases side
    · exact basisFramedDirection_norm hz
    · exact basisFramedCrossAngle_norm z
  · cases side
    · exact basisFramedCrossAngle_norm z
    · exact basisFramedDirection_norm hz
  · exact basisFramedV_norm_lt_two side hz

theorem basisFramedTransport4D_contDiffAt (side : Bool) {z : Euc4}
    (hz : z ∈ basisFramedTransportDom) :
    ContDiffAt ℝ ∞ (basisFramedTransport4D side) z := by
  have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hn : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) z :=
    (contDiffAt_norm ℝ (norm_ne_zero_iff.mp hpos.ne')).comp z euc4FstCLM.contDiff.contDiffAt
  have hd : ContDiffAt ℝ ∞ basisFramedDirection z :=
    (hn.inv hpos.ne').smul euc4FstCLM.contDiff.contDiffAt
  have ht : ContDiffAt ℝ ∞ basisFramedT z :=
    contDiffAt_const.mul (contDiffAt_const.sub hn)
  have hw (i : Fin 2) : ContDiff ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4SndCLM.contDiff
  have ha : ContDiff ℝ ∞ (fun u : ℝ => rotAngle2D u torusAntiE0) := by
    simp_rw [rotAngle2D_torusAntiE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.neg
    · exact Real.contDiff_sin.neg
  have hcross : ContDiffAt ℝ ∞ basisFramedCrossAngle z :=
    (ha.comp ((hw 0).div_const 8)).contDiffAt
  have hv : ContDiffAt ℝ ∞ (basisFramedV side) z :=
    (basisNormalRect_contDiff.contDiffAt.comp z (ht.prodMk (hw 1).contDiffAt)).const_smul _
  have hθ : ContDiffAt ℝ ∞ (basisFramedTheta side) z := by
    cases side
    · exact hd
    · exact hcross
  have hφ : ContDiffAt ℝ ∞ (basisFramedPhi side) z := by
    cases side
    · exact hcross
    · exact hd
  have hv0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z hv
  have hv1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hv
  exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
    (((contDiffAt_const.add (contDiffAt_const.mul hv0)).smul hθ).prodMk
      ((contDiffAt_const.add (contDiffAt_const.mul hv1)).smul hφ))

theorem basisFramedTransport4D_contDiffOn (side : Bool) :
    ContDiffOn ℝ ∞ (basisFramedTransport4D side) basisFramedTransportDom :=
  fun _ hz => (basisFramedTransport4D_contDiffAt side hz).contDiffWithinAt

def basisFramedInverseDirection (side : Bool) (y : Euc4) : Euc2 :=
  if side then torusThickInvPhi y else torusThickInvTheta y

def basisFramedInverseCross (side : Bool) (y : Euc4) : Euc2 :=
  if side then torusThickInvTheta y else torusThickInvPhi y

def basisFramedInverseNormal (side : Bool) (y : Euc4) : Euc2 :=
  basisNormalRectInverse (basisFramedSign side • torusThickInvV y)

/-- The full inverse, including both components of the framing. -/
def basisFramedInverse4D (side : Bool) (y : Euc4) : Euc4 :=
  euc2ProdToEuc4
    ((1 - basisFramedInverseNormal side y 0 / 4) • basisFramedInverseDirection side y,
      WithLp.toLp 2 ![8 * torusUnitAngle (basisFramedInverseCross side y),
        basisFramedInverseNormal side y 1])

theorem basisFramedInverse_direction (side : Bool) {z : Euc4}
    (hz : z ∈ basisFramedTransportDom) :
    basisFramedInverseDirection side (basisFramedTransport4D side z) = basisFramedDirection z := by
  have hi := basisFramedTransport_inverseCoords side hz
  cases side
  · exact hi.2.1
  · exact hi.2.2.1

theorem basisFramedInverse_cross (side : Bool) {z : Euc4}
    (hz : z ∈ basisFramedTransportDom) :
    basisFramedInverseCross side (basisFramedTransport4D side z) = basisFramedCrossAngle z := by
  have hi := basisFramedTransport_inverseCoords side hz
  cases side
  · exact hi.2.2.1
  · exact hi.2.1

theorem basisFramedInverse_normal (side : Bool) {z : Euc4}
    (hz : z ∈ basisFramedTransportDom) :
    basisFramedInverseNormal side (basisFramedTransport4D side z) =
      WithLp.toLp 2 ![basisFramedT z, (euc4ToEuc2Prod z).2 1] := by
  have hi := basisFramedTransport_inverseCoords side hz
  rw [basisFramedInverseNormal, hi.2.2.2, basisFramedV, basisFramedSign_twice]
  exact basisNormalRect_inverse_left _ _ hz.2.2.2

theorem basisFramedInverse4D_left (side : Bool) {z : Euc4}
    (hz : z ∈ basisFramedTransportDom) :
    basisFramedInverse4D side (basisFramedTransport4D side z) = z := by
  have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have ha : |(euc4ToEuc2Prod z).2 0 / 8| < Real.pi := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [hz.2.2.1, Real.two_le_pi]
  rw [basisFramedInverse4D, basisFramedInverse_normal side hz, basisFramedInverse_direction side hz,
    basisFramedInverse_cross side hz, basisFramedCrossAngle, torusUnitAngle_rotAngle2D ha]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have ht : 1 - basisFramedT z / 4 = ‖(euc4ToEuc2Prod z).1‖ := by
    unfold basisFramedT
    ring
  have hu : (1 - basisFramedT z / 4) • basisFramedDirection z = (euc4ToEuc2Prod z).1 := by
    rw [ht, basisFramedDirection, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hv : (WithLp.toLp 2 ![8 * ((euc4ToEuc2Prod z).2 0 / 8),
      (euc4ToEuc2Prod z).2 1] : Euc2) = (euc4ToEuc2Prod z).2 := by
    ext i; fin_cases i <;> simp <;> ring
  rw [hu, hv, euc2ProdToEuc4_euc4ToEuc2Prod]

theorem basisFramedInverse4D_contDiffAt_image (side : Bool) {z : Euc4}
    (hz : z ∈ basisFramedTransportDom) :
    ContDiffAt ℝ ∞ (basisFramedInverse4D side) (basisFramedTransport4D side z) := by
  let y := basisFramedTransport4D side z
  have hi := basisFramedTransport_inverseCoords side hz
  have hy : y ∈ torusThickOpenDom := hi.1
  have hv : ContDiffAt ℝ ∞ torusThickInvV y :=
    (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hy))
  have hs : ContDiffAt ℝ ∞ (fun q : Euc4 => basisFramedSign side • torusThickInvV q) y :=
    hv.const_smul _
  have hsign : basisFramedSign side • torusThickInvV y =
      basisNormalRect (basisFramedT z) ((euc4ToEuc2Prod z).2 1) := by
    change basisFramedSign side • torusThickInvV (basisFramedTransport4D side z) = _
    rw [hi.2.2.2, basisFramedV, basisFramedSign_twice]
  have hsin : |(basisFramedSign side • torusThickInvV y) 1| < 1 := by
    rw [hsign]
    exact basisNormalRect_sin_abs_lt_one hz.2.2.2
  have hn : ContDiffAt ℝ ∞ (basisFramedInverseNormal side) y :=
    (basisNormalRectInverse_contDiffAt hsin).comp y hs
  have hθ : ContDiffAt ℝ ∞ torusThickInvTheta y :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hy)
  have hφ : ContDiffAt ℝ ∞ torusThickInvPhi y :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hy)
  have hd : ContDiffAt ℝ ∞ (basisFramedInverseDirection side) y := by
    cases side
    · exact hθ
    · exact hφ
  have hc : ContDiffAt ℝ ∞ (basisFramedInverseCross side) y := by
    cases side
    · exact hφ
    · exact hθ
  have hc0 : basisFramedInverseCross side y 0 < 1 := by
    change basisFramedInverseCross side (basisFramedTransport4D side z) 0 < 1
    rw [basisFramedInverse_cross side hz]
    linarith [basisFramedCrossAngle_coord0_lt_zero hz]
  have hOpen : IsOpen {q : Euc2 | q 0 < 1} :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const
  have ha : ContDiffAt ℝ ∞ (fun q : Euc4 => torusUnitAngle (basisFramedInverseCross side q)) y :=
    (contDiffOn_torusUnitAngle.contDiffAt (hOpen.mem_nhds hc0)).comp y hc
  have hn0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp y hn
  have hn1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hn
  have h2 : ContDiffAt ℝ ∞ (fun q : Euc4 =>
      (WithLp.toLp 2 ![8 * torusUnitAngle (basisFramedInverseCross side q),
        basisFramedInverseNormal side q 1] : Euc2)) y := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y
      (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiffAt_const.mul ha
    · exact hn1
  exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp y
    (((contDiffAt_const.sub (hn0.div_const 4)).smul hd).prodMk h2)

theorem basisFramedTransport4D_injOn (side : Bool) :
    InjOn (basisFramedTransport4D side) basisFramedTransportDom := by
  intro x hx y hy h
  rw [← basisFramedInverse4D_left side hx, ← basisFramedInverse4D_left side hy, h]

theorem basisFramedTransport4D_bijective_fderiv (side : Bool) {z : Euc4}
    (hz : z ∈ basisFramedTransportDom) :
    Function.Bijective (fderiv ℝ (basisFramedTransport4D side) z) := by
  apply basisTransport_bijective_fderiv_of_leftInv
    ((basisFramedTransport4D_contDiffAt side hz).differentiableAt (by simp))
    ((basisFramedInverse4D_contDiffAt_image side hz).differentiableAt (by simp))
  filter_upwards [basisFramedTransportDom_open.mem_nhds hz] with q hq
  exact basisFramedInverse4D_left side hq

/-- On the closed inward radial interval and nearby framing coordinates,
the full thickening stays inside the native punctured torus. -/
theorem basisFramedTransport4D_mem_torus (side : Bool) {z : Euc4}
    (hz : z ∈ basisFramedTransportDom) (ht : |basisFramedT z| ≤ 1) :
    basisFramedTransport4D side z ∈ modelPuncturedTorus4D := by
  have hθ : ‖basisFramedTheta side z‖ = 1 := by
    cases side
    · exact basisFramedDirection_norm hz
    · exact basisFramedCrossAngle_norm z
  have hφ : ‖basisFramedPhi side z‖ = 1 := by
    cases side
    · exact basisFramedCrossAngle_norm z
    · exact basisFramedDirection_norm hz
  have hp : 1 ≤ ‖basisFramedCrossAngle z - torusBaseE0‖ := by
    have h := PiLp.norm_apply_le (basisFramedCrossAngle z - torusBaseE0) (0 : Fin 2)
    rw [Real.norm_eq_abs] at h
    have hcoord : (basisFramedCrossAngle z - torusBaseE0) 0 < -1 := by
      simp [torusBaseE0]; linarith [basisFramedCrossAngle_coord0_lt_zero hz]
    exact (show 1 ≤ |(basisFramedCrossAngle z - torusBaseE0) 0| from by
      rw [abs_of_neg (by linarith : (basisFramedCrossAngle z - torusBaseE0) 0 < 0)]
      linarith).trans h
  have hdist : (1 / 16 : ℝ) ≤ ‖basisFramedTheta side z - torusBaseE0‖ ^ 2 +
      ‖basisFramedPhi side z - torusBaseE0‖ ^ 2 := by
    cases side
    · change _ ≤ ‖basisFramedDirection z - torusBaseE0‖ ^ 2 +
        ‖basisFramedCrossAngle z - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖basisFramedDirection z - torusBaseE0‖]
    · change _ ≤ ‖basisFramedCrossAngle z - torusBaseE0‖ ^ 2 +
        ‖basisFramedDirection z - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖basisFramedDirection z - torusBaseE0‖]
  exact ⟨((⟨basisFramedTheta side z, mem_sphere_zero_iff_norm.mpr hθ⟩,
      ⟨basisFramedPhi side z, mem_sphere_zero_iff_norm.mpr hφ⟩),
    ⟨basisFramedV side z, mem_closedBall_zero_iff.mpr (basisFramedV_norm_le_one side ht)⟩),
      ⟨hdist, mem_univ _⟩, rfl⟩

/-! ## Exact endpoint and zero-section equations -/

def basisFramedTransportEndpoint (p : attachingRegion) : Euc4 :=
  euc2ProdToEuc4 ((3 / 4 : ℝ) • p.1.1.1, p.1.2.1)

private theorem basisFramedTransportEndpoint_data (p : attachingRegion) :
    basisFramedTransportEndpoint p ∈ basisFramedTransportDom ∧
    basisFramedT (basisFramedTransportEndpoint p) = 1 ∧
    basisFramedDirection (basisFramedTransportEndpoint p) = p.1.1.1 ∧
    (euc4ToEuc2Prod (basisFramedTransportEndpoint p)).2 = p.1.2.1 := by
  have hn : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hw (i : Fin 2) : |p.1.2.1 i| ≤ 1 := by
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 i).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
  have hu : ‖(euc4ToEuc2Prod (basisFramedTransportEndpoint p)).1‖ = 3 / 4 := by
    rw [basisFramedTransportEndpoint, euc4ToEuc2Prod_euc2ProdToEuc4,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), hn, mul_one]
  have ht : basisFramedT (basisFramedTransportEndpoint p) = 1 := by
    rw [basisFramedT, hu]; norm_num
  have hv : (euc4ToEuc2Prod (basisFramedTransportEndpoint p)).2 = p.1.2.1 := by
    rw [basisFramedTransportEndpoint, euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨?_, ht, ?_, hv⟩
  · unfold basisFramedTransportDom
    rw [mem_ofPred_eq, hu, ht, hv, abs_one]
    exact ⟨by norm_num, by norm_num, (hw 0).trans_lt (by norm_num), (hw 1).trans_lt (by norm_num)⟩
  · rw [basisFramedDirection, hu, basisFramedTransportEndpoint, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    norm_num

theorem basisFramedTransport_A_at_offset (p : attachingRegion) :
    basisFramedTransport4D false (basisFramedTransportEndpoint p) = torusBasisAMap p := by
  obtain ⟨_, ht, hd, hv⟩ := basisFramedTransportEndpoint_data p
  unfold basisFramedTransport4D
  simp only [basisFramedTheta, basisFramedPhi, Bool.false_eq_true, ↓reduceIte,
    hd, basisFramedCrossAngle, basisFramedV, basisFramedSign, one_smul, ht, hv,
    basisNormalRect_at_one, torusBasisAMap]
  congr 1 <;> congr 2 <;> ring

theorem basisFramedTransport_B_at_offset (p : attachingRegion) :
    basisFramedTransport4D true (basisFramedTransportEndpoint p) = torusBasisBMap p := by
  obtain ⟨_, ht, hd, hv⟩ := basisFramedTransportEndpoint_data p
  have hn (w : ℝ) : (-1 : ℝ) • basisNormalRect 1 w = rotAngle2D (w / 8) torusAntiE0 := by
    rw [rotAngle2D_torusAntiE0]
    ext i; fin_cases i <;> simp [basisNormalRect]
  unfold basisFramedTransport4D
  simp only [basisFramedTheta, basisFramedPhi, ↓reduceIte,
    hd, basisFramedCrossAngle, basisFramedV, basisFramedSign, ht, hv,
    hn, torusBasisBMap]
  congr 1 <;> congr 2 <;> ring

/-- A radial slice of the smooth 4D chart is exactly the previously
constructed core normal transport, for all parameters. -/
theorem basisFramedTransport_at_core (side : Bool) (p : BasisCoreAnnulus) :
    basisFramedTransport4D side
      (euc2ProdToEuc4 ((1 - (p.2 : ℝ) / 4) • p.1.1, 0)) =
    basisCoreModelPoint side p := by
  let z := euc2ProdToEuc4 ((1 - (p.2 : ℝ) / 4) • p.1.1, 0)
  have hp : 0 < 1 - (p.2 : ℝ) / 4 := by linarith [p.2.2.2]
  have hn : ‖(euc4ToEuc2Prod z).1‖ = 1 - (p.2 : ℝ) / 4 := by
    dsimp only [z]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hp, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
  have ht : basisFramedT z = (p.2 : ℝ) := by
    rw [basisFramedT, hn]; ring
  have hd : basisFramedDirection z = p.1.1 := by
    rw [basisFramedDirection, hn]
    dsimp only [z]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  have hw : (euc4ToEuc2Prod z).2 = 0 := by
    dsimp only [z]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hcross : basisFramedCrossAngle z = torusAntiE0 := by
    rw [basisFramedCrossAngle, hw]; simp [rotAngle2D_zero]
  have hv : basisFramedV side z = (p.2 : ℝ) • basisCoreNormal side := by
    rw [basisFramedV, ht, hw]
    simp only [PiLp.zero_apply, basisNormalRect_at_zero_width]
    cases side
    · simp [basisFramedSign, basisCoreNormal]
    · simp only [basisFramedSign, basisCoreNormal, ↓reduceIte]
      have hanti : torusAntiE0 = -torusBaseE0 := by
        ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
      rw [hanti, neg_one_smul, smul_neg]
  change basisFramedTransport4D side z = basisCoreModelPoint side p
  unfold basisFramedTransport4D basisCoreModelPoint
  rw [hv]
  cases side <;> simp [basisFramedTheta, basisFramedPhi, basisCoreAngles,
    basisCoreAntipode, hd, hcross]

#print axioms basisNormalRectMap_bijective_fderiv
#print axioms basisFramedTransport4D_injOn
#print axioms basisFramedTransport4D_bijective_fderiv
#print axioms basisFramedTransport4D_mem_torus
#print axioms basisFramedTransport_A_at_offset
#print axioms basisFramedTransport_B_at_offset
#print axioms basisFramedTransport_at_core

end Poincare4DModern.Core
