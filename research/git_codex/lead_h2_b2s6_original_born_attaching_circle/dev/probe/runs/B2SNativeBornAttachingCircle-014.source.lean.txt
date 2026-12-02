import B2SNativeBirthField
import DifferentialGeometry.Topology.Morse.Rearrangement.Transversality
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.B2S

attribute [local instance] finrank_real_complex_fact'

local notation "I₁" => (𝓡 1)
local notation "Iℂ" => 𝓘(ℝ,ℂ)
local notation "IE" => 𝓘(ℝ,E5)

/-- Real coordinate first and imaginary coordinate second in the actual negative block. -/
def bornNegativeCoordinates (k : ℕ) (hk : k = 2) :
    ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin k) := by
  subst k
  exact (Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm).trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm

theorem bornNegativeCoordinates_norm (k : ℕ) (hk : k = 2) (z : ℂ) :
    ‖bornNegativeCoordinates k hk z‖ = ‖z‖ := by
  subst k
  have h : ‖bornNegativeCoordinates 2 rfl z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
    change ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 = z.re * z.re + z.im * z.im
    simp [Real.norm_eq_abs, pow_two]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp h

theorem bornNegativeCoordinates_order (k : ℕ) (hk : k = 2) (z : ℂ) :
    (bornNegativeCoordinates k hk z) (Fin.cast hk.symm 0) = z.re ∧
    (bornNegativeCoordinates k hk z) (Fin.cast hk.symm 1) = z.im := by
  subst k
  exact ⟨rfl, rfl⟩

section Native

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph IE nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}

variable (F : NativeBirthField B O)

local notation "p" => e (axis B.localBirth.r)

def bornAttachingCoordinates (ε : ℝ) : ℂ →L[ℝ] E5 :=
  (ModelField.recombineL F.low.hk).comp
    ((Real.sqrt (2 * ε) • (bornNegativeCoordinates F.low.k F.low_index).toContinuousLinearMap).prod 0)

omit [T2Space P] in
theorem bornAttachingCoordinates_apply (ε : ℝ) (z : ℂ) :
    bornAttachingCoordinates F ε z =
      recombine F.low.hk (Real.sqrt (2 * ε) • bornNegativeCoordinates F.low.k F.low_index z) 0 :=
  ModelField.recombineL_apply _ _ _

def bornAttachingCircle (ε : ℝ) (z : Circle) : W U :=
  F.low.χ (bornAttachingCoordinates F ε z.val)

omit [T2Space P] in
theorem bornAttachingCoordinates_eq_sphereParam (ε : ℝ) (z : Circle) :
    bornAttachingCoordinates F ε z.val = F.low.sphereParam ε
      ((EuclideanSpace.equiv (Fin F.low.k) ℝ) (bornNegativeCoordinates F.low.k F.low_index z.val)) := by
  rw [bornAttachingCoordinates_apply, MorseNormalChart.sphereParam, MorseNormalChart.toE,
    ContinuousLinearEquiv.symm_apply_apply, bornNegativeCoordinates_norm,
    mem_sphere_zero_iff_norm.mp z.property, div_one]

omit [T2Space P] in
theorem bornAttachingCoordinates_mem (ε : ℝ) (hε : 0 ≤ ε) (z : Circle) :
    bornAttachingCoordinates F ε z.val ∈ F.low.leftModelSphere ε := by
  rw [bornAttachingCoordinates_eq_sphereParam]
  apply F.low.sphereParam_mem_leftModelSphere hε
  apply (EuclideanSpace.equiv (Fin F.low.k) ℝ).map_ne_zero_iff.mpr
  apply (bornNegativeCoordinates F.low.k F.low_index).map_ne_zero_iff.mpr
  exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z.property]; exact one_ne_zero)

omit [T2Space P] in
theorem range_bornAttachingCoordinates {ε : ℝ} (hε : 0 < ε) :
    range (fun z : Circle => bornAttachingCoordinates F ε z.val) = F.low.leftModelSphere ε := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact bornAttachingCoordinates_mem F ε hε.le z
  · intro hy
    let ρ := Real.sqrt (2 * ε)
    have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
    have hnorm : ‖negPart F.low.hk y‖ = ρ := by
      rw [show ρ = Real.sqrt (2 * ε) from rfl, ← hy.2, Real.sqrt_sq (norm_nonneg _)]
    let A := bornNegativeCoordinates F.low.k F.low_index
    let z := A.symm (ρ⁻¹ • negPart F.low.hk y)
    have hz : ‖z‖ = 1 := by
      rw [← bornNegativeCoordinates_norm F.low.k F.low_index z]
      change ‖A (A.symm (ρ⁻¹ • negPart F.low.hk y))‖ = 1
      rw [A.apply_symm_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ),
        hnorm, inv_mul_cancel₀ hρ.ne']
    refine ⟨⟨z, mem_sphere_zero_iff_norm.mpr hz⟩, ?_⟩
    change bornAttachingCoordinates F ε z = y
    rw [bornAttachingCoordinates_apply]
    change recombine F.low.hk (ρ • A (A.symm (ρ⁻¹ • negPart F.low.hk y))) 0 = y
    rw [A.apply_symm_apply, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, ← hy.1,
      recombine_decompose]

omit [T2Space P] in
theorem range_bornAttachingCircle {ε : ℝ} (hε : 0 < ε) :
    range (bornAttachingCircle F ε) = F.low.χ '' F.low.leftModelSphere ε := by
  rw [← range_bornAttachingCoordinates F hε]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, mem_range_self z, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact mem_range_self z

omit [T2Space P] in
private theorem bornAttachingCoordinates_injective {ε : ℝ} (hε : 0 < ε) :
    Injective (bornAttachingCoordinates F ε) := by
  intro z w h
  have hn := congrArg (negPart F.low.hk) h
  rw [bornAttachingCoordinates_apply, bornAttachingCoordinates_apply,
    ModelField.negPart_recombine, ModelField.negPart_recombine] at hn
  have hρ : Real.sqrt (2 * ε) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  have hcancel := congrArg (fun y : EuclideanSpace ℝ (Fin F.low.k) => (Real.sqrt (2 * ε))⁻¹ • y) hn
  apply (bornNegativeCoordinates F.low.k F.low_index).injective
  simpa only [smul_smul, inv_mul_cancel₀ hρ, one_smul] using hcancel

omit [T2Space P] in
private theorem bornAttaching_core {ε : ℝ} (hsmall : Real.sqrt (2 * ε) < F.low.r₀)
    {y : E5} (hy : y ∈ F.low.leftModelSphere ε) :
    morseNorm 5 y < F.low.R ∧ ‖y‖ < F.low.r₀ ∧ y ∈ ball (0 : E5) F.low.R' := by
  have hR : F.low.r₀ < F.low.R := by linarith [F.low.hr₀R, F.low.hr₀]
  have hm := lt_of_le_of_lt (F.low.leftModelSphere_subset ε hy) hsmall
  exact ⟨hm.trans hR, lt_of_le_of_lt (morseNorm_piNorm_le _) hm,
    mem_ball_of_morseNorm_lt (hm.trans (hR.trans F.low.hRR'))⟩

omit [T2Space P] in
theorem bornAttachingCircle_level {ε : ℝ} (hε : 0 < ε)
    (hsmall : Real.sqrt (2 * ε) < F.low.r₀) (z : Circle) :
    B.f (bornAttachingCircle F ε z) = B.f p - ε := by
  have hR : F.low.r₀ < F.low.R := by linarith [F.low.hr₀R, F.low.hr₀]
  have hs := Real.sq_sqrt (show 0 ≤ 2 * ε by positivity)
  apply F.low.f_chart_of_mem_leftModelSphere
  · rw [← hs]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsmall.trans hR).le 2
  · exact bornAttachingCoordinates_mem F ε hε.le z

omit [T2Space P] in
theorem bornAttachingCircle_support {ε : ℝ} (hε : 0 < ε)
    (hsmall : Real.sqrt (2 * ε) < F.low.r₀) :
    range (bornAttachingCircle F ε) ⊆ F.K :=
  range_subset_iff.mpr fun z =>
    F.low_in ⟨_, (bornAttaching_core F hsmall (bornAttachingCoordinates_mem F ε hε.le z)).2.2, rfl⟩

omit [T2Space P] in
theorem bornAttachingCircle_chart_inverse {ε : ℝ} (hε : 0 < ε)
    (hsmall : Real.sqrt (2 * ε) < F.low.r₀) (z : Circle) :
    F.low.χ.symm (bornAttachingCircle F ε z) = bornAttachingCoordinates F ε z.val :=
  F.low.χ.left_inv (F.low.hball (bornAttaching_core F hsmall
    (bornAttachingCoordinates_mem F ε hε.le z)).2.2)

omit [T2Space P] in
theorem bornAttachingCircle_smooth {ε : ℝ} (hε : 0 < ε)
    (hsmall : Real.sqrt (2 * ε) < F.low.r₀) :
    ContMDiff I₁ nativeModel ∞ (bornAttachingCircle F ε) := by
  have hc : ContMDiff I₁ Iℂ ∞ (Subtype.val : Circle → ℂ) := contMDiff_coe_sphere
  have hA := (bornAttachingCoordinates F ε).contDiff.contMDiff.comp hc
  have hfive : ContMDiff I₁ fiveModel ∞ (bornAttachingCircle F ε) := fun z =>
    (F.low.contMDiffAt_chart (bornAttaching_core F hsmall
      (bornAttachingCoordinates_mem F ε hε.le z)).2.2).comp z (hA z)
  exact (modelChange U).symm.contMDiff.comp hfive

theorem bornAttachingCircle_embedding {ε : ℝ} (hε : 0 < ε)
    (hsmall : Real.sqrt (2 * ε) < F.low.r₀) :
    IsEmbedding (bornAttachingCircle F ε) := by
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  refine ((bornAttachingCircle_smooth F hε hsmall).continuous.isClosedEmbedding ?_).isEmbedding
  intro z w h
  apply Subtype.ext
  apply bornAttachingCoordinates_injective F hε
  simpa only [bornAttachingCircle_chart_inverse F hε hsmall] using congrArg F.low.χ.symm h

omit [T2Space P] in
/-- The native manifold derivative has rank one at every original circle parameter. -/
theorem bornAttachingCircle_rank {ε : ℝ} (hε : 0 < ε)
    (hsmall : Real.sqrt (2 * ε) < F.low.r₀) (z : Circle) :
    Injective (mfderiv I₁ nativeModel (bornAttachingCircle F ε) z) := by
  let A := bornAttachingCoordinates F ε
  let c : Circle → ℂ := Subtype.val
  let γ := bornAttachingCircle F ε
  have hc : ContMDiff I₁ Iℂ ∞ c := contMDiff_coe_sphere
  have hcInj : Injective (mfderiv I₁ Iℂ c z) := by
    have h := injective_mvfderiv_subtypeVal_sphere (n := 1) z
    intro u v huv
    apply h
    exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c z)) huv
  have hA : ContMDiff Iℂ IE ∞ A := A.contDiff.contMDiff
  have hγ := bornAttachingCircle_smooth F hε hsmall
  have hχFive : MDifferentiableAt fiveModel IE F.low.χ.symm (γ z) :=
    F.low.mdifferentiableAt_symm (mem_image_of_mem _ (bornAttaching_core F hsmall
      (bornAttachingCoordinates_mem F ε hε.le z)).2.2)
  have hχ : MDifferentiableAt nativeModel IE (F.low.χ.symm ∘ modelChange U) (γ z) :=
    hχFive.comp (γ z) (((modelChange U).contMDiff (γ z)).mdifferentiableAt (by simp))
  have hinv : (F.low.χ.symm ∘ modelChange U) ∘ γ = A ∘ c :=
    funext (bornAttachingCircle_chart_inverse F hε hsmall)
  have hcomp := mfderiv_comp z hχ ((hγ z).mdifferentiableAt (by simp))
  rw [hinv, mfderiv_comp z ((hA (c z)).mdifferentiableAt (by simp))
    ((hc z).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, A.fderiv] at hcomp
  intro u v huv
  apply hcInj
  apply bornAttachingCoordinates_injective F hε
  have hu := DFunLike.congr_fun hcomp u
  have hv := DFunLike.congr_fun hcomp v
  exact hu.trans ((congrArg (mfderiv nativeModel IE (F.low.χ.symm ∘ modelChange U) (γ z))
    huv).trans hv.symm)

omit [T2Space P] in
/-- The actual field in the inverse chart points radially outward along the negative plane. -/
theorem bornNegativePlane_model_descent {y : E5} (hy : ‖y‖ < F.low.r₀)
    (hneg : posPart F.low.hk y = 0) :
    mfderiv fiveModel IE F.low.χ.symm (F.low.χ y) (F.V (F.low.χ y)) =
      ModelField.theta F.low.r₀ y • y := by
  rw [F.low_model y hy, ModelField.modelField]
  congr 1
  rw [← recombine_decompose F.low.hk (ModelField.modelDesc F.low.k y),
    ModelField.negPart_modelDesc, ModelField.posPart_modelDesc, hneg, neg_zero,
    ← hneg, recombine_decompose]

omit [T2Space P] in
private theorem bornField_eq_push {y : E5} (hcore : ‖y‖ < F.low.r₀)
    (hy : y ∈ ball (0 : E5) F.low.R') :
    F.V (F.low.χ y) = F.low.push (ModelField.modelField F.low.k F.low.r₀) (F.low.χ y) := by
  let x := F.low.χ y
  have hx : x ∈ F.low.χ '' ball (0 : E5) F.low.R' := mem_image_of_mem _ hy
  have heq : (F.low.χ ∘ F.low.χ.symm) =ᶠ[𝓝 x] id :=
    eventuallyEq_of_mem (F.low.isOpen_image_ball.mem_nhds hx)
      fun _ hz => F.low.symm_image_eq hz
  have hinv := heq.mfderiv_eq (I := fiveModel) (I' := fiveModel)
  rw [mfderiv_id, mfderiv_comp x
    (F.low.mdifferentiableAt_chart (F.low.symm_mem_ball hx))
    (F.low.mdifferentiableAt_symm hx), F.low.χ.left_inv (F.low.hball hy)] at hinv
  rw [F.low.push_apply_chart _ hy, ← F.low_model y hcore]
  exact (DFunLike.congr_fun hinv (F.V x)).symm

omit [T2Space P] in
theorem bornAttachingCircle_descent {ε : ℝ} (hε : 0 < ε)
    (hsmall : Real.sqrt (2 * ε) < F.low.r₀) (z : Circle) :
    dfV fiveModel B.f F.V (bornAttachingCircle F ε z) =
      -(ModelField.theta F.low.r₀ (bornAttachingCoordinates F ε z.val) * (2 * ε)) := by
  let y := bornAttachingCoordinates F ε z.val
  have hsphere : y ∈ F.low.leftModelSphere ε := bornAttachingCoordinates_mem F ε hε.le z
  have hcore := bornAttaching_core F hsmall hsphere
  have hfive : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ B.f :=
    B.smooth.comp (modelChange U).symm.contMDiff
  change dfV fiveModel B.f F.V (F.low.χ y) = _
  unfold dfV
  rw [bornField_eq_push F hcore.2.1 hcore.2.2, F.low.df_push_chart_nf hfive _ hcore.1,
    ModelField.fderiv_nf_modelField, F.low.morseNorm_sq_of_mem_leftModelSphere hsphere]

omit [T2Space P] in
theorem bornAttachingCircle_regular {ε : ℝ} (hε : 0 < ε)
    (hsmall : Real.sqrt (2 * ε) < F.low.r₀) (z : Circle) :
    ¬ IsCriticalPointAt nativeModel B.f (bornAttachingCircle F ε z) := by
  intro hc
  have hfive : IsCriticalPointAt fiveModel B.f (bornAttachingCircle F ε z) :=
    (isCriticalPointAt_transContinuousLinearEquiv_iff nativeModel fiveCoordinates B.f _).mpr hc
  have h := bornAttachingCircle_descent F hε hsmall z
  unfold dfV IsCriticalPointAt at *
  rw [hfive, zero_apply, map_zero] at h
  have hpositive : 0 < ModelField.theta F.low.r₀ (bornAttachingCoordinates F ε z.val) * (2 * ε) :=
    mul_pos (ModelField.theta_pos F.low.hr₀ _) (by positivity)
  linarith

omit [T2Space P] in
/-- With height drop as parameter, following the fixed complex point yields the
actual modeled trajectory with its velocity divided by the positive descent rate. -/
theorem bornAttachingCircle_heightParameter_derivative {ε : ℝ} (hε : 0 < ε)
    (hsmall : Real.sqrt (2 * ε) < F.low.r₀) (z : Circle) :
    HasMFDerivAt 𝓘(ℝ,ℝ) fiveModel (fun s => bornAttachingCircle F s z) ε
      ((ContinuousLinearMap.id ℝ ℝ).smulRight
        ((ModelField.theta F.low.r₀ (bornAttachingCoordinates F ε z.val) * (2 * ε))⁻¹ •
          F.V (bornAttachingCircle F ε z))) := by
  let y := bornAttachingCoordinates F ε z.val
  let u := recombine F.low.hk (bornNegativeCoordinates F.low.k F.low_index z.val) 0
  let ρ := Real.sqrt (2 * ε)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρsq : ρ ^ 2 = 2 * ε := Real.sq_sqrt (by positivity)
  have hsphere : y ∈ F.low.leftModelSphere ε := bornAttachingCoordinates_mem F ε hε.le z
  have hy := bornAttaching_core F hsmall hsphere
  have hu (s : ℝ) : bornAttachingCoordinates F s z.val = Real.sqrt (2 * s) • u := by
    rw [bornAttachingCoordinates_apply]
    change recombine F.low.hk _ 0 = _ • recombine F.low.hk _ 0
    let A := bornNegativeCoordinates F.low.k F.low_index z.val
    let M := ModelField.recombineL F.low.hk
    let r := Real.sqrt (2 * s)
    rw [← ModelField.recombineL_apply, ← ModelField.recombineL_apply]
    change M (r • A, 0) = r • M (A, 0)
    rw [← M.map_smul, Prod.smul_mk, smul_zero]
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (2 * s)) ρ⁻¹ ε := by
    have hm : HasDerivAt (fun s : ℝ => 2 * s) 2 ε := by
      simpa using (hasDerivAt_id ε).const_mul (2 : ℝ)
    convert hm.sqrt (by positivity : (2 * ε) ≠ 0) using 1
    change ρ⁻¹ = 2 / (2 * ρ)
    field_simp
  have hs : HasDerivAt (fun s => bornAttachingCoordinates F s z.val) (ρ⁻¹ • u) ε := by
    simpa only [hu] using hsqrt.smul_const u
  have hχ := (F.low.mdifferentiableAt_chart hy.2.2).hasMFDerivAt
  have hpath := hχ.comp ε hs.hasFDerivAt.hasMFDerivAt
  apply hpath.congr_mfderiv
  apply ContinuousLinearMap.ext_ring
  have hpush : F.V (F.low.χ y) =
      mfderiv IE fiveModel F.low.χ y (ModelField.theta F.low.r₀ y • y) := by
    rw [bornField_eq_push F hy.2.1 hy.2.2, F.low.push_apply_chart _ hy.2.2,
      ← F.low_model y hy.2.1, bornNegativePlane_model_descent F hy.2.1 hsphere.1]
  let θ := ModelField.theta F.low.r₀ y
  have hθ : 0 < θ := ModelField.theta_pos F.low.hr₀ y
  have hscaled : (θ * (2 * ε))⁻¹ • (θ • y) = ρ⁻¹ • u := by
    have hfactor : (θ * ρ ^ 2)⁻¹ * θ * ρ = ρ⁻¹ := by
      field_simp
    rw [show y = ρ • u from hu ε, ← hρsq, smul_smul, smul_smul, hfactor]
  change mfderiv IE fiveModel F.low.χ y ((1 : ℝ) • (ρ⁻¹ • u)) =
    (1 : ℝ) • ((θ * (2 * ε))⁻¹ • F.V (F.low.χ y))
  simp only [one_smul]
  rw [hpush]
  rw [← (mfderiv IE fiveModel F.low.χ y).map_smul ((θ * (2 * ε))⁻¹)
    (ModelField.theta F.low.r₀ y • y)]
  exact congrArg (mfderiv IE fiveModel F.low.χ y) hscaled.symm

/-- The curve lands in, and is an embedding into, the same literal native level. -/
theorem bornAttachingCircle_levelEmbedding {ε : ℝ} (hε : 0 < ε)
    (hsmall : Real.sqrt (2 * ε) < F.low.r₀) :
    IsEmbedding (fun z : Circle =>
      (⟨bornAttachingCircle F ε z, bornAttachingCircle_level F hε hsmall z⟩ :
        {x : W U // B.f x = B.f p - ε})) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp (bornAttachingCircle_embedding F hε hsmall)

omit [T2Space P] in
theorem exists_bornAttachingCircle_radius (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < η ∧ Real.sqrt (2 * ε) < F.low.r₀ ∧
      B.f p - ε ∈ Ioo a b ∧
      (∀ x ∈ Z.carrier, B.f x = B.f p - ε → ¬ IsCriticalPointAt nativeModel B.f x) := by
  have hp : B.f p ∈ Ioo a b := by
    rcases B.low_in_support with ⟨y, hy, he⟩
    rw [← he]
    exact B.new_band y (B.localBirth.inside hy)
  let δ := min (η / 2) (min ((B.f p - a) / 2) (F.low.r₀ ^ 2 / 8))
  have hδ : 0 < δ := lt_min (by linarith)
    (lt_min (by linarith [hp.1]) (by positivity [F.low.hr₀]))
  let critical := {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel B.f x}
  have hfinite : critical.Finite := by
    change {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel B.f x}.Finite
    rw [B.critical_exact]
    exact S.critical.union ((finite_singleton _).insert _)
  obtain ⟨ε, hε, havoid⟩ := (Ioo_infinite hδ).exists_notMem_finite
    (hfinite.image (fun x => B.f p - B.f x))
  have hη' : ε < η / 2 := hε.2.trans_le (min_le_left _ _)
  have ha : ε < (B.f p - a) / 2 := hε.2.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hr : ε < F.low.r₀ ^ 2 / 8 := hε.2.trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, hε.1, by linarith, ?_, ⟨by linarith [hp.1], by linarith [hp.2, hε.1]⟩, ?_⟩
  · exact (Real.sqrt_lt' F.low.hr₀).mpr (by nlinarith [sq_pos_of_pos F.low.hr₀])
  · intro x hx hxlevel hxc
    apply havoid
    refine ⟨x, ⟨hx, hxc⟩, ?_⟩
    change B.f p - B.f x = ε
    rw [hxlevel]
    ring

/-- A regular attaching circle at any prescribed small height drop, on the original native chunk. -/
theorem exists_native_born_attaching_circle (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < η ∧ Real.sqrt (2 * ε) < F.low.r₀ ∧ B.f p - ε ∈ Ioo a b ∧
      (∀ x ∈ Z.carrier, B.f x = B.f p - ε → ¬ IsCriticalPointAt nativeModel B.f x) ∧
      ContMDiff I₁ nativeModel ∞ (bornAttachingCircle F ε) ∧
      IsEmbedding (bornAttachingCircle F ε) ∧
      (∀ z, Injective (mfderiv I₁ nativeModel (bornAttachingCircle F ε) z)) ∧
      range (bornAttachingCircle F ε) = F.low.χ '' F.low.leftModelSphere ε ∧
      range (bornAttachingCircle F ε) ⊆ F.K ∧ IsCompact F.K ∧
      F.K ⊆ interior Z.carrier \ closure D.N ∧
      (∀ z, B.f (bornAttachingCircle F ε z) = B.f p - ε ∧
        ¬ IsCriticalPointAt nativeModel B.f (bornAttachingCircle F ε z) ∧
        dfV fiveModel B.f F.V (bornAttachingCircle F ε z) =
          -(ModelField.theta F.low.r₀ (bornAttachingCoordinates F ε z.val) * (2 * ε))) := by
  obtain ⟨ε, hε, hη', hsmall, hband, hregular⟩ := exists_bornAttachingCircle_radius F η hη
  exact ⟨ε, hε, hη', hsmall, hband, hregular, bornAttachingCircle_smooth F hε hsmall,
    bornAttachingCircle_embedding F hε hsmall, bornAttachingCircle_rank F hε hsmall,
    range_bornAttachingCircle F hε, bornAttachingCircle_support F hε hsmall, F.compact, F.interior_support,
    fun z => ⟨bornAttachingCircle_level F hε hsmall z,
      bornAttachingCircle_regular F hε hsmall z, bornAttachingCircle_descent F hε hsmall z⟩⟩

end Native

end Poincare4D.B2S
