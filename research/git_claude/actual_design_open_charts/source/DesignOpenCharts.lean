import DesignOpenChartsTarget

/-!
# CL-ACTUAL-DESIGN-OPEN-CHARTS: proofs (standardness lane, leaf S4d)

* `rotH u`: rotation of the angle by a continuous `u : ℂ → Circle`, a homeomorphism of `S¹ × ℂ`. The angle is read
  through `AddCircle.homeomorphCircle' : Real.Angle ≃ₜ Circle`.
* `affH a c`: the affine map `z ↦ a + c • z` on the disk factor.
* `childHomeo sign k = rotH (φ ∘ clamp) ≫ affH`, where `φ = innerPhaseExtension sign k`. It equals the S4b child
  chart on coface parameters: the coface normal is rotated by the phase, `targetBlock` is affine with
  `innerBase k z = blockCenter k + (7/32)·z`, and `cofaceInv` reads the angle and rescales.
* `stepChart sign k = gauge ≫ twist ≫ tubeChart ≫ mirror^s ≫ childHomeo`. It equals `stdPattern sign k` on coface
  parameters, and its source contains `{‖z‖ ≤ 2}`, since `tubeChart`'s source contains `‖z‖ < 3`.
* `openStage T d w` is built by `Nat.rec` along the original tree. Its source contains `{‖z‖ ≤ 2}` and it agrees with
  `stdPath T d w`, both by induction, using `stdPattern_interior`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignOpenCharts

open Set Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.CassonDesignRealization.ArbitraryFinite
open Poincare4D.ActualMultiChildFramed
open Poincare4D.ActualDepthDesign
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- `Real.Angle ≃ₜ Circle`. -/
abbrev angleH : Real.Angle ≃ₜ Circle := AddCircle.homeomorphCircle'

theorem angleH_apply (θ : Real.Angle) : angleH θ = θ.toCircle := AddCircle.homeomorphCircle'_apply θ

theorem angleH_symm_apply (u : Circle) : angleH.symm u = (((u : ℂ)).arg : Real.Angle) :=
  AddCircle.homeomorphCircle'_symm_apply u

/-! ### Homeomorphisms of `S¹ × ℂ` -/

/-- Rotation of the angle by a continuous circle-valued function of the disk coordinate. -/
def rotH (u : ℂ → Circle) (hu : Continuous u) : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) where
  toFun p := (angleH.symm (u p.2 * angleH p.1), p.2)
  invFun p := (angleH.symm ((u p.2)⁻¹ * angleH p.1), p.2)
  left_inv p := by
    obtain ⟨θ, z⟩ := p
    simp only [Homeomorph.apply_symm_apply, inv_mul_cancel_left, Homeomorph.symm_apply_apply]
  right_inv p := by
    obtain ⟨θ, z⟩ := p
    simp only [Homeomorph.apply_symm_apply, mul_inv_cancel_left, Homeomorph.symm_apply_apply]
  continuous_toFun := (angleH.symm.continuous.comp ((hu.comp continuous_snd).mul (angleH.continuous.comp continuous_fst))).prodMk
    continuous_snd
  continuous_invFun := (angleH.symm.continuous.comp (((hu.comp continuous_snd).inv).mul
    (angleH.continuous.comp continuous_fst))).prodMk continuous_snd

/-- The affine map `z ↦ a + c • z` on the disk factor. -/
def affH (a : ℂ) (c : ℝ) (hc : c ≠ 0) : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) where
  toFun p := (p.1, a + c • p.2)
  invFun p := (p.1, c⁻¹ • (p.2 - a))
  left_inv p := by
    obtain ⟨θ, z⟩ := p
    simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]
  right_inv p := by
    obtain ⟨θ, z⟩ := p
    simp only [smul_smul, mul_inv_cancel₀ hc, one_smul, add_sub_cancel]
  continuous_toFun := continuous_fst.prodMk (continuous_const.add (continuous_snd.const_smul c))
  continuous_invFun := continuous_fst.prodMk ((continuous_snd.sub continuous_const).const_smul c⁻¹)

/-- A self-inverse map of the disk factor and the angle: negation and/or conjugation. -/
def gaugeH (rN : Bool) : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) where
  toFun p := (-p.1, if rN then (starRingEnd ℂ) p.2 else p.2)
  invFun p := (-p.1, if rN then (starRingEnd ℂ) p.2 else p.2)
  left_inv p := by obtain ⟨θ, z⟩ := p; cases rN <;> simp
  right_inv p := by obtain ⟨θ, z⟩ := p; cases rN <;> simp
  continuous_toFun := continuous_fst.neg.prodMk (by cases rN <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first | exact Complex.continuous_conj.comp continuous_snd | exact continuous_snd)
  continuous_invFun := continuous_fst.neg.prodMk (by cases rN <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first | exact Complex.continuous_conj.comp continuous_snd | exact continuous_snd)

/-- The mirror (conjugation of the disk factor) when `s`. -/
def conjH (s : Bool) : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) where
  toFun p := (p.1, if s then (starRingEnd ℂ) p.2 else p.2)
  invFun p := (p.1, if s then (starRingEnd ℂ) p.2 else p.2)
  left_inv p := by obtain ⟨θ, z⟩ := p; cases s <;> simp
  right_inv p := by obtain ⟨θ, z⟩ := p; cases s <;> simp
  continuous_toFun := continuous_fst.prodMk (by cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first | exact Complex.continuous_conj.comp continuous_snd | exact continuous_snd)
  continuous_invFun := continuous_fst.prodMk (by cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first | exact Complex.continuous_conj.comp continuous_snd | exact continuous_snd)

/-- The zero-framing twist `z ↦ θ² · z`. -/
def twistH : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) where
  toFun p := (p.1, ((angleH p.1 ^ 2 : Circle) : ℂ) * p.2)
  invFun p := (p.1, (((angleH p.1 ^ 2)⁻¹ : Circle) : ℂ) * p.2)
  left_inv p := by
    obtain ⟨θ, z⟩ := p
    simp only [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  right_inv p := by
    obtain ⟨θ, z⟩ := p
    simp only [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  continuous_toFun := continuous_fst.prodMk ((continuous_subtype_val.comp
    ((angleH.continuous.comp continuous_fst).pow 2)).mul continuous_snd)
  continuous_invFun := by
    have h1 : Continuous fun p : Real.Angle × ℂ => (angleH p.1 ^ 2)⁻¹ :=
      ((angleH.continuous.comp continuous_fst).pow 2).inv
    exact continuous_fst.prodMk ((continuous_subtype_val.comp h1).mul continuous_snd)

/-! ### The child chart as a global homeomorphism -/

/-- Clamp into the closed ball of radius `R`. -/
def clampB (R : ℝ) (hR : 0 < R) (z : ℂ) : Metric.closedBall (0 : ℂ) R :=
  ⟨(R / max R ‖z‖) • z, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le (hR.le.trans (le_max_left _ _)))]
    rw [div_mul_eq_mul_div, div_le_iff₀ (hR.trans_le (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le⟩

theorem continuous_clampB (R : ℝ) (hR : 0 < R) : Continuous (clampB R hR) :=
  ((continuous_const.div (continuous_const.max continuous_norm)
    (fun _ => (hR.trans_le (le_max_left _ _)).ne')).smul continuous_id).subtype_mk _

theorem clampB_of_le (R : ℝ) (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) : (clampB R hR z : ℂ) = z := by
  change (R / max R ‖z‖) • z = z
  rw [max_eq_left hz, div_self hR.ne', one_smul]

variable {n : ℕ} (sign : Fin n → Bool)

theorem outerRadius_one_pos : 0 < FiniteKinkPorts.outerRadius 1 := FiniteKinkPorts.outerRadius_pos 1

/-- The phase factor of child `k`, as a continuous function of the disk coordinate. -/
def childPhase (k : Fin n) (z : ℂ) : Circle :=
  innerPhaseExtension sign k (clampB _ outerRadius_one_pos ((FiniteKinkPorts.outerRadius 1 / 2) • z))

theorem continuous_childPhase (k : Fin n) : Continuous (childPhase sign k) :=
  (innerPhaseExtension sign k).continuous.comp ((continuous_clampB _ _).comp (continuous_const_smul (FiniteKinkPorts.outerRadius 1 / 2)))

/-- The affine constants of child `k`. -/
def childA (k : Fin n) : ℂ := (2 / FiniteKinkPorts.outerRadius n) • FiniteKinkGeneratorTubes.blockCenter k
def childC : ℝ := 2 / FiniteKinkPorts.outerRadius n * (7 / 32) * (FiniteKinkPorts.outerRadius 1 / 2)

theorem childC_ne : childC (n := n) ≠ 0 := by
  unfold childC
  have h1 := FiniteKinkPorts.outerRadius_pos n
  have h2 := FiniteKinkPorts.outerRadius_pos 1
  positivity

/-- **The child chart as a global homeomorphism of `S¹ × ℂ`.** -/
def childHomeo (k : Fin n) : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) :=
  (rotH (childPhase sign k) (continuous_childPhase sign k)).trans (affH (childA k) (childC (n := n)) (childC_ne (n := n)))

theorem childHomeo_toPair (k : Fin n) (b : Parameters) :
    childHomeo sign k (toPair b) = toPair (ActualDesignDatum.childChart sign k b) := by
  have hb : ‖(FiniteKinkPorts.outerRadius 1 / 2) • (b.2 : ℂ)‖ ≤ FiniteKinkPorts.outerRadius 1 := by
    have h2 := mem_closedBall_zero_iff.1 b.2.2
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg outerRadius_one_pos.le two_pos.le)]
    nlinarith [outerRadius_one_pos]
  have hph : childPhase sign k (b.2 : ℂ) = innerPhaseExtension sign k (cofaceParam 1 b).1 := by
    unfold childPhase
    congr 1
    exact Subtype.ext (clampB_of_le _ _ hb)
  unfold ActualDesignDatum.childChart toPair
  rw [cofaceHomeomorph_symm_apply]
  refine Prod.ext ?_ ?_
  · change angleH.symm (childPhase sign k (b.2 : ℂ) * angleH b.1) = _
    rw [hph, angleH_symm_apply, angleH_apply]
    change _ = ((((innerPhaseExtension sign k (cofaceParam 1 b).1 : Circle) : ℂ) *
      ((cofaceParam 1 b).2 : ℂ)).arg : Real.Angle)
    change _ = ((((innerPhaseExtension sign k (cofaceParam 1 b).1 : Circle) : ℂ) *
      (GlobalSelfPlumbing.normalRadius • ((b.1.toCircle : Circle) : ℂ))).arg : Real.Angle)
    rw [Circle.coe_mul, mul_smul_comm, Complex.real_smul,
      Complex.arg_real_mul _ (by norm_num [GlobalSelfPlumbing.normalRadius] : (0 : ℝ) < GlobalSelfPlumbing.normalRadius)]
  · change childA k + childC • (b.2 : ℂ) = (2 / FiniteKinkPorts.outerRadius n) •
      (FiniteKinkGeneratorTubes.blockCenter k + (7 / 32 : ℝ) • ((FiniteKinkPorts.outerRadius 1 / 2) • (b.2 : ℂ)))
    unfold childA childC
    rw [smul_add, smul_smul, smul_smul]

/-- **Every child chart is the restriction of a global homeomorphism of `S¹ × ℂ`.** -/
theorem childOpenChart_holds : childOpenChartTarget := fun sign k => ⟨childHomeo sign k, childHomeo_toPair sign k⟩

/-! ### The one-step chart and the stage charts -/

/-- **The one-step chart** of child `k`. -/
def stepChart (k : Fin n) : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) :=
  (gaugeH (sign k)).toOpenPartialHomeomorph.trans (twistH.toOpenPartialHomeomorph.trans
    (Poincare4D.BingShrinking.Whitehead.tubeChart.trans ((conjH (sign k ^^ true)).toOpenPartialHomeomorph.trans
      (childHomeo sign k).toOpenPartialHomeomorph)))

theorem toPair_parameterGauge (rN : Bool) (a : Parameters) :
    toPair (parameterGauge true rN a) = gaugeH rN (toPair a) := by
  obtain ⟨θ, z⟩ := a
  cases rN <;> rfl

theorem twistH_toPair (b : Parameters) :
    twistH (toPair b) = (b.1, ((b.1.toCircle : Circle) : ℂ) ^ 2 * (b.2 : ℂ)) := by
  change (b.1, ((angleH b.1 ^ 2 : Circle) : ℂ) * (b.2 : ℂ)) = _
  rw [Circle.coe_pow, angleH_apply]

theorem toPair_signedTube (s : Bool) (b : Parameters) :
    toPair (signedTubeParam₀ s b) =
      conjH s (Poincare4D.BingShrinking.Whitehead.tubeChart (b.1, ((b.1.toCircle : Circle) : ℂ) ^ 2 * (b.2 : ℂ))) := by
  cases s <;> rfl

theorem stepChart_toPair (k : Fin n) (a : Parameters) :
    stepChart sign k (toPair a) = toPair (stdPattern sign k a) := by
  rw [ActualDesignDatum.stdPattern_eq_chart, ← childHomeo_toPair, toPair_signedTube, ← twistH_toPair,
    toPair_parameterGauge]
  simp only [stepChart, OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply, comp_apply]

theorem toPair_mk (x : Real.Angle × ℂ) (hx : ‖x.2‖ ≤ 2) :
    toPair (x.1, ⟨x.2, mem_closedBall_zero_iff.2 hx⟩) = x := rfl

theorem stepChart_source (k : Fin n) (x : Real.Angle × ℂ) (hx : ‖x.2‖ ≤ 2) : x ∈ (stepChart sign k).source := by
  simp only [stepChart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    Homeomorph.toOpenPartialHomeomorph_apply, preimage_univ, inter_univ, univ_inter, mem_preimage]
  apply Poincare4D.BingShrinking.Whitehead.mem_tubeChart_source
  have hg : ‖(gaugeH (sign k) x).2‖ = ‖x.2‖ := by
    cases sign k <;> simp [gaugeH]
  change ‖((angleH (gaugeH (sign k) x).1 ^ 2 : Circle) : ℂ) * (gaugeH (sign k) x).2‖ < Poincare4D.BingShrinking.Whitehead.wtR
  rw [norm_mul, Circle.norm_coe, one_mul, hg]
  unfold Poincare4D.BingShrinking.Whitehead.wtR
  linarith

theorem stepChart_maps (k : Fin n) (x : Real.Angle × ℂ) (hx : ‖x.2‖ ≤ 2) : ‖(stepChart sign k x).2‖ ≤ 2 := by
  rw [← toPair_mk x hx, stepChart_toPair]
  exact (stdPattern_interior sign k _).le

end Poincare4D.ActualDesignOpenCharts

namespace Poincare4D.ActualDesignOpenCharts

open Set Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualDepthDesign
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- **The open stage chart** along the original tree. -/
noncomputable def openStage (T : LevelTree) (d : ℕ) : Vertex T d → OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) :=
  Nat.rec (motive := fun d => Vertex T d → OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ))
    (fun _ => OpenPartialHomeomorph.refl _)
    (fun d ih w => (stepChart (T.sign d (T.children d w).1) (T.children d w).2).trans (ih (T.children d w).1)) d

theorem openStage_succ (T : LevelTree) (d : ℕ) (w : Vertex T (d + 1)) :
    openStage T (d + 1) w =
      (stepChart (T.sign d (T.children d w).1) (T.children d w).2).trans (openStage T d (T.children d w).1) := rfl

theorem openStage_props (T : LevelTree) : ∀ (d : ℕ) (w : Vertex T d),
    (∀ x : Real.Angle × ℂ, ‖x.2‖ ≤ 2 → x ∈ (openStage T d w).source) ∧
      ∀ a : Parameters, openStage T d w (toPair a) = toPair (stdPath T d w a)
  | 0, w => ⟨fun _ _ => mem_univ _, fun _ => rfl⟩
  | d + 1, w => by
    obtain ⟨hs, ha⟩ := openStage_props T d (T.children d w).1
    refine ⟨fun x hx => ?_, fun a => ?_⟩
    · rw [openStage_succ, OpenPartialHomeomorph.trans_source]
      exact ⟨stepChart_source _ _ x hx, hs _ (stepChart_maps _ _ x hx)⟩
    · rw [openStage_succ, OpenPartialHomeomorph.coe_trans, comp_apply, stepChart_toPair, ha]
      rfl

/-- **Every standard stage parametrization is the restriction of an open partial homeomorphism of `S¹ × ℂ`.** -/
theorem openStageChart_holds : openStageChartTarget := by
  intro T D w
  obtain ⟨hs, ha⟩ := openStage_props T D w
  refine ⟨openStage T D w, fun x hx => hs x hx, ha, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← toPair_mk x hx, ha]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨toPair a, ?_, ha a⟩
    exact mem_closedBall_zero_iff.1 a.2.2

#print axioms childOpenChart_holds
#print axioms openStageChart_holds

end Poincare4D.ActualDesignOpenCharts
