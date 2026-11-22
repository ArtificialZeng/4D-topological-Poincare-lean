import B2SNativeBornRegularCylinder

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E5)
local notation "IC" => (ModelWithCorners.prod IR (𝓡 1))

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph IE nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}

local notation "p" => e (axis B.localBirth.r)

theorem bornMorseNorm_sq_le_pi (y : E5) : morseNorm 5 y ^ 2 ≤ 5 * ‖y‖ ^ 2 := by
  unfold morseNorm
  rw [EuclideanSpace.norm_sq_eq]
  calc
    (∑ i : Fin 5, ‖((WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 5)) i)‖ ^ 2)
        ≤ ∑ _ : Fin 5, ‖y‖ ^ 2 := by
          exact Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) 2
    _ = 5 * ‖y‖ ^ 2 := by simp

omit [T2Space P] in
theorem bornCore_le_lt_chart (F : NativeBirthField B O) {y : E5} (hy : ‖y‖ ≤ F.low.r₀) :
    morseNorm 5 y < F.low.R := by
  have h := (bornMorseNorm_sq_le_pi y).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (by norm_num))
  have hr : 0 < F.low.r₀ := F.low.hr₀
  have hm : morseNorm 5 y < 4 * F.low.r₀ := by
    by_contra! hn
    have hsq := pow_le_pow_left₀ (show 0 ≤ 4 * F.low.r₀ by positivity) hn 2
    nlinarith [sq_pos_of_pos hr]
  exact hm.trans F.low.hr₀R

def bornExitDirection (F : NativeBirthField B O) (z : Circle) : E5 :=
  bornAttachingCoordinates F (1/2) z.val

omit [T2Space P] in
theorem bornAttachingCoordinates_eq_exitDirection (F : NativeBirthField B O) (s : ℝ) (z : Circle) :
    bornAttachingCoordinates F s z.val = √(2*s) • bornExitDirection F z := by
  rw [bornExitDirection, bornAttachingCoordinates_apply, bornAttachingCoordinates_apply,
    show Real.sqrt (2 * (1/2 : ℝ)) = 1 by norm_num, one_smul]
  let A := bornNegativeCoordinates F.low.k F.low_index z.val
  let M := ModelField.recombineL F.low.hk
  let r := Real.sqrt (2 * s)
  rw [← ModelField.recombineL_apply, ← ModelField.recombineL_apply]
  change M (r • A, 0) = r • M (A, 0)
  rw [← M.map_smul, Prod.smul_mk, smul_zero]

omit [T2Space P] in
theorem bornExitDirection_norm_sq_bounds (F : NativeBirthField B O) (z : Circle) :
    0 < ‖bornExitDirection F z‖ ∧ ‖bornExitDirection F z‖ ≤ 1 ∧
      1 ≤ 5 * ‖bornExitDirection F z‖ ^ 2 := by
  let u := bornExitDirection F z
  have hu := F.low.morseNorm_sq_of_mem_leftModelSphere
    (bornAttachingCoordinates_mem F (1/2) (by norm_num) z)
  have hs : morseNorm 5 u ^ 2 = 1 := by
    change morseNorm 5 (bornAttachingCoordinates F (1/2) z.val) ^ 2 = 1
    nlinarith
  have hb := bornMorseNorm_sq_le_pi u
  rw [hs] at hb
  have hpos : 0 < ‖u‖ := by
    by_contra! hn
    have hz : ‖u‖ = 0 := le_antisymm hn (norm_nonneg _)
    rw [hz] at hb
    norm_num at hb
  have hm : morseNorm 5 u ≤ 1 := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ))
      (by decide : 2 ≠ 0)).1
    simp [hs]
  exact ⟨hpos, (morseNorm_piNorm_le u).trans hm, hb⟩

/-- Exact first upper-face drop for the original phase in the closed coordinate cube. -/
def bornExitDrop (F : NativeBirthField B O) (z : Circle) : ℝ :=
  (F.low.r₀ / ‖bornExitDirection F z‖) ^ 2 / 2

omit [T2Space P] in
theorem bornExitDrop_bounds (F : NativeBirthField B O) (z : Circle) :
    F.low.r₀ ^ 2 / 2 ≤ bornExitDrop F z ∧ bornExitDrop F z ≤ 5 * F.low.r₀ ^ 2 / 2 := by
  obtain ⟨hpos,hle,hb⟩ := bornExitDirection_norm_sq_bounds F z
  have hr : 0 < F.low.r₀ := F.low.hr₀
  unfold bornExitDrop
  rw [div_pow]
  constructor
  · have hh : ‖bornExitDirection F z‖ ^ 2 ≤ 1 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
    apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).2
    apply (le_div_iff₀ (sq_pos_of_pos hpos)).2
    exact mul_le_of_le_one_right (sq_nonneg _) hh
  · apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).2
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).2
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg F.low.r₀)]

omit [T2Space P] in
theorem bornExitDrop_norm (F : NativeBirthField B O) {s : ℝ} (z : Circle) :
    (‖bornAttachingCoordinates F s z.val‖ ≤ F.low.r₀ ↔ s ≤ bornExitDrop F z) ∧
    (‖bornAttachingCoordinates F s z.val‖ < F.low.r₀ ↔ s < bornExitDrop F z) := by
  have hpos := (bornExitDirection_norm_sq_bounds F z).1
  have hr : 0 < F.low.r₀ / ‖bornExitDirection F z‖ := div_pos F.low.hr₀ hpos
  rw [bornAttachingCoordinates_eq_exitDirection, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  constructor
  · rw [← le_div_iff₀ hpos, Real.sqrt_le_iff]
    unfold bornExitDrop
    constructor
    · rintro ⟨_,h⟩
      linarith
    · intro h
      exact ⟨hr.le, by linarith⟩
  · rw [← lt_div_iff₀ hpos, Real.sqrt_lt' hr]
    unfold bornExitDrop
    constructor <;> intro h <;> linarith

omit [T2Space P] in
theorem bornExitDrop_face (F : NativeBirthField B O) (z : Circle) :
    ‖bornAttachingCoordinates F (bornExitDrop F z) z.val‖ = F.low.r₀ := by
  have h := bornExitDrop_norm (s := bornExitDrop F z) F z
  exact le_antisymm (h.1.mpr le_rfl) (le_of_not_gt fun ht => (lt_irrefl _ (h.2.mp ht)))

omit [T2Space P] in
theorem bornAttaching_level_of_sup_le (F : NativeBirthField B O) {s : ℝ}
    (hs : 0 ≤ s) (z : Circle)
    (hy : ‖bornAttachingCoordinates F s z.val‖ ≤ F.low.r₀) :
    B.f (bornAttachingCircle F s z) = B.f p - s := by
  have hmem := bornAttachingCoordinates_mem F s hs z
  have hm := bornCore_le_lt_chart F hy
  exact F.low.f_chart_of_mem_leftModelSphere
    (by rw [← F.low.morseNorm_sq_of_mem_leftModelSphere hmem]
        exact pow_le_pow_left₀ (norm_nonneg _) hm.le 2) hmem

omit [T2Space P] in
private theorem bornField_push_of_sup_lt (F : NativeBirthField B O) {y : E5}
    (hy : ‖y‖ < F.low.r₀) :
    F.V (F.low.χ y) = F.low.push (ModelField.modelField F.low.k F.low.r₀) (F.low.χ y) := by
  have hm := bornCore_le_lt_chart F hy.le
  have hb : y ∈ ball (0:E5) F.low.R' := mem_ball_of_morseNorm_lt (hm.trans F.low.hRR')
  have hx : F.low.χ y ∈ F.low.χ '' ball (0:E5) F.low.R' := mem_image_of_mem _ hb
  have hinv : (F.low.χ ∘ F.low.χ.symm) =ᶠ[𝓝 (F.low.χ y)] id :=
    eventuallyEq_of_mem (F.low.isOpen_image_ball.mem_nhds hx) fun _ hz => F.low.symm_image_eq hz
  have hd := hinv.mfderiv_eq (I := fiveModel) (I' := fiveModel)
  rw [mfderiv_id, mfderiv_comp (F.low.χ y)
    (F.low.mdifferentiableAt_chart (F.low.symm_mem_ball hx))
    (F.low.mdifferentiableAt_symm hx), F.low.χ.left_inv (F.low.hball hb)] at hd
  rw [F.low.push_apply_chart _ hb, ← F.low_model y hy]
  exact (DFunLike.congr_fun hd (F.V (F.low.χ y))).symm

omit [T2Space P] in
theorem bornAttaching_descent_of_sup_lt (F : NativeBirthField B O) {s : ℝ}
    (hs : 0 < s) (z : Circle)
    (hy : ‖bornAttachingCoordinates F s z.val‖ < F.low.r₀) :
    dfV fiveModel B.f F.V (bornAttachingCircle F s z) =
      -(ModelField.theta F.low.r₀ (bornAttachingCoordinates F s z.val) * (2 * s)) := by
  let y := bornAttachingCoordinates F s z.val
  have hsphere : y ∈ F.low.leftModelSphere s := bornAttachingCoordinates_mem F s hs.le z
  have hm := bornCore_le_lt_chart F hy.le
  have hfive : ContMDiff fiveModel IR ∞ B.f := B.smooth.comp (modelChange U).symm.contMDiff
  change dfV fiveModel B.f F.V (F.low.χ y) = _
  unfold dfV
  rw [bornField_push_of_sup_lt F hy, F.low.df_push_chart_nf hfive _ hm, ModelField.fderiv_nf_modelField,
    F.low.morseNorm_sq_of_mem_leftModelSphere hsphere]

omit [T2Space P] in
theorem bornAttaching_integral_of_sup_lt (F : NativeBirthField B O) {s : ℝ}
    (hs : 0 < s) (z : Circle)
    (hy : ‖bornAttachingCoordinates F s z.val‖ < F.low.r₀) :
    HasMFDerivAt IR fiveModel (fun a => bornAttachingCircle F a z) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (bornUnitField F (bornAttachingCircle F s z))) := by
  let y := bornAttachingCoordinates F s z.val
  let u := bornExitDirection F z
  let ρ := Real.sqrt (2 * s)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρsq : ρ ^ 2 = 2 * s := Real.sq_sqrt (by positivity)
  have hsphere : y ∈ F.low.leftModelSphere s := bornAttachingCoordinates_mem F s hs.le z
  have hb : y ∈ ball (0:E5) F.low.R' :=
    mem_ball_of_morseNorm_lt ((bornCore_le_lt_chart F hy.le).trans F.low.hRR')
  have hu (v : ℝ) : bornAttachingCoordinates F v z.val = Real.sqrt (2 * v) • u :=
    bornAttachingCoordinates_eq_exitDirection F v z
  have hsqrt : HasDerivAt (fun v : ℝ => Real.sqrt (2 * v)) ρ⁻¹ s := by
    have hm : HasDerivAt (fun v : ℝ => 2 * v) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    convert hm.sqrt (by positivity : (2 * s) ≠ 0) using 1
    change ρ⁻¹ = 2 / (2 * ρ)
    field_simp
  have hcoord : HasDerivAt (fun v => bornAttachingCoordinates F v z.val) (ρ⁻¹ • u) s := by
    simpa only [hu] using hsqrt.smul_const u
  have hχ := (F.low.mdifferentiableAt_chart hb).hasMFDerivAt
  have hpath := hχ.comp s hcoord.hasFDerivAt.hasMFDerivAt
  have hpush : F.V (F.low.χ y) =
      mfderiv IE fiveModel F.low.χ y (ModelField.theta F.low.r₀ y • y) := by
    rw [bornField_push_of_sup_lt F hy, F.low.push_apply_chart _ hb,
      ← F.low_model y hy, bornNegativePlane_model_descent F hy hsphere.1]
  let θ := ModelField.theta F.low.r₀ y
  have hθ : 0 < θ := ModelField.theta_pos F.low.hr₀ y
  have hscaled : (θ * (2 * s))⁻¹ • (θ • y) = ρ⁻¹ • u := by
    have hfactor : (θ * ρ ^ 2)⁻¹ * θ * ρ = ρ⁻¹ := by field_simp
    rw [show y = ρ • u from hu s, ← hρsq, smul_smul, smul_smul, hfactor]
  have hV : bornUnitField F (bornAttachingCircle F s z) =
      (θ * (2 * s))⁻¹ • F.V (F.low.χ y) := by
    unfold bornUnitField
    rw [bornAttaching_descent_of_sup_lt F hs z hy, neg_neg]
    rfl
  apply hpath.congr_mfderiv
  rw [hV]
  apply ContinuousLinearMap.ext_ring
  change mfderiv IE fiveModel F.low.χ y ((1 : ℝ) • (ρ⁻¹ • u)) =
    (1 : ℝ) • ((θ * (2 * s))⁻¹ • F.V (F.low.χ y))
  simp only [one_smul]
  rw [hpush, ← (mfderiv IE fiveModel F.low.χ y).map_smul ((θ * (2 * s))⁻¹)
    (ModelField.theta F.low.r₀ y • y)]
  exact congrArg (mfderiv IE fiveModel F.low.χ y) hscaled.symm

omit [T2Space P] in
theorem bornCylinder_integral_of_sup_lt (F : NativeBirthField B O) (ε t : ℝ) (z : Circle)
    (ht : 0 < ε+t) (hy : ‖bornAttachingCoordinates F (ε+t) z.val‖ < F.low.r₀) :
    HasMFDerivAt IR fiveModel (fun s => bornCylinder F ε (s,z)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (bornUnitField F (bornCylinder F ε (t,z)))) := by
  have h := bornAttaching_integral_of_sup_lt F ht z hy
  have ha : HasDerivAt (fun s : ℝ => ε + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add ε
  have ha' : HasMFDerivAt IR IR (fun s : ℝ => ε+s) t (1 : ℝ →L[ℝ] ℝ) := by
    apply ha.hasFDerivAt.hasMFDerivAt.congr_mfderiv
    apply ContinuousLinearMap.ext_ring
    simp
  apply (h.comp t ha').congr_mfderiv
  change _ ∘L (ContinuousLinearMap.id ℝ ℝ) = _
  rw [ContinuousLinearMap.comp_id]
  rfl

omit [T2Space P] in
theorem bornCylinder_smoothAt_of_sup_le (F : NativeBirthField B O) (ε : ℝ) (q : ℝ × Circle)
    (ht : 0 < ε+q.1) (hy : ‖bornAttachingCoordinates F (ε+q.1) q.2.val‖ ≤ F.low.r₀) :
    ContMDiffAt IC nativeModel ∞ (bornCylinder F ε) q := by
  have hb := mem_ball_of_morseNorm_lt ((bornCore_le_lt_chart F hy).trans F.low.hRR')
  exact ((modelChange U).symm.contMDiff _).comp q
    ((F.low.contMDiffAt_chart hb).comp q (bornCylinder_coord_smoothAt F ε q ht))

end Poincare4D.B2S
