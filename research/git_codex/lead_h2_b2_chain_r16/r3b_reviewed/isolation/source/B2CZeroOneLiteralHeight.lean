import B2CZeroOneLiteralProduct
import B2CZeroOneHessian
import B2SLiteralLocalBirth

noncomputable section
set_option autoImplicit false
open Set Filter Function Metric Topology
open scoped ContDiff Manifold Topology
namespace Poincare4D.B2S.ZeroOne
open Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

def blend (bump : E5 → ℝ) (s : ℝ) (x : E5) : ℝ :=
  x 0 + bump x * (birth s x - x 0)

theorem blend_eq_outside {K : Set E5} {bump : E5 → ℝ} (h : EqOn bump 0 Kᶜ) (s : ℝ) :
    EqOn (blend bump s) (fun x => x 0) Kᶜ := by
  intro x hx
  simp [blend,h hx]

theorem literalCoordinates_defect (r : ℝ) (x : E5) :
    literalDefect r (literalCoordinates x) = birth (3*r^2) x-x 0 := by
  change x 0^3-(1+3*r^2)*x 0+(x 1^2+x 2^2+x 3^2+x 4^2) = _
  unfold birth
  ring


theorem literalHeight_eq_product (a R r : ℝ) :
    blend (literalBump a R) (3*r^2) = literalProductHeight a R r ∘ literalCoordinates := by
  funext x
  simp [blend,literalProductHeight,literalBump,literalCoordinates_defect]

theorem literalHeight_critical_iff (a R r : ℝ) (x : E5) :
    fderiv ℝ (blend (literalBump a R) (3*r^2)) x = 0 ↔
      fderiv ℝ (literalProductHeight a R r) (literalCoordinates x) = 0 := by
  have hd := hasFDerivAt_literalProductHeight a R r (literalCoordinates x)
  have hc := hd.comp x literalCoordinates.toContinuousLinearMap.hasFDerivAt
  rw [literalHeight_eq_product, hc.fderiv, hd.fderiv]
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro p
    obtain ⟨z,rfl⟩ := literalCoordinates.surjective p
    exact congrArg (fun L : E5 →L[ℝ] ℝ => L z) h
  · intro h
    rw [h, ContinuousLinearMap.zero_comp]

/-- All supported-height fields of the frozen LocalBirth in its original coordinates. -/
structure LiteralSupportedHeight (V : Set E5) where
  r : ℝ
  positive : 0 < r
  bump : E5 → ℝ
  bump_smooth : ContDiff ℝ ∞ bump
  bump_range : ∀ x, bump x ∈ Icc 0 1
  K : Set E5
  compact : IsCompact K
  inside : K ⊆ V
  support : EqOn bump 0 Kᶜ
  core : ∃ O : Set E5, IsOpen O ∧ axis '' Icc (-r) r ⊆ O ∧ EqOn bump 1 O
  h : E5 → ℝ
  formula : ∀ x, h x = x 0+bump x*(birth (3*r^2) x-x 0)
  smooth : ContDiff ℝ ∞ h
  outside : EqOn h (fun x => x 0) Kᶜ
  critical_exact : ∀ x, fderiv ℝ h x = 0 ↔ x = axis r ∨ x = axis (-r)

/-- A literal supported birth height in each open neighbourhood of the origin. -/
theorem literal_supported_height (V : Set E5) (hV : IsOpen V) (h0 : (0 : E5) ∈ V) :
    Nonempty (LiteralSupportedHeight V) := by
  have hpre := hV.preimage literalCoordinates.symm.continuous
  have hz : (0 : BirthSpace) ∈ literalCoordinates.symm ⁻¹' V := by simpa using h0
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hpre (0 : BirthSpace) hz
  let a := min (δ/4) (1/4)
  let R := a/4
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha' : a ≤ 1/4 := min_le_right _ _
  have haδ : a ≤ δ/4 := min_le_left _ _
  have hR : 0 < R := by dsimp [R]; positivity
  have hsmall : 4*R^2 < a/4 := by
    dsimp [R]
    nlinarith [mul_pos ha (show 0 < 1-a by linarith)]
  obtain ⟨r,hr,hra,hcrit⟩ := exists_literalProduct_radius ha ha' hR hsmall
  let K := literalCoordinates.symm '' productSupport a R
  have hKmem : ∀ x : E5, x ∈ K ↔ literalCoordinates x ∈ productSupport a R := by
    intro x
    constructor
    · rintro ⟨p,hp,rfl⟩
      simpa using hp
    · intro hx
      exact ⟨literalCoordinates x,hx,literalCoordinates.symm_apply_apply x⟩
  have hkV : K ⊆ V := by
    rintro x ⟨p,hp,rfl⟩
    apply hball
    have ht : |p.1| ≤ 2*a := abs_le.mpr ⟨by linarith [hp.1.1],hp.1.2⟩
    have hy : ‖p.2‖ ≤ 2*R := by
      simpa [Metric.mem_closedBall,dist_zero_right] using hp.2
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
    exact ⟨by linarith, by dsimp [R] at hy; linarith⟩
  have hsupport : EqOn (literalBump a R) 0 Kᶜ := by
    intro x hx
    let p := literalCoordinates x
    by_cases ht : 2*a ≤ |p.1|
    · change literalU a p.1 * literalV R p.2 = 0
      rw [literalU_outer ha ht, zero_mul]
    · have hy : 2*R ≤ ‖p.2‖ := by
        by_contra! h
        apply hx
        apply (hKmem x).mpr
        have ht' := abs_lt.mp (lt_of_not_ge ht)
        exact ⟨⟨by linarith [ht'.1],ht'.2.le⟩,
          by simpa [Metric.mem_closedBall,dist_zero_right] using h.le⟩
      simp [literalBump,show literalV R (literalCoordinates x).2 = 0 from literalV_outer hR hy]
  have hcore : ∃ O : Set E5, IsOpen O ∧ axis '' Icc (-r) r ⊆ O ∧
      EqOn (literalBump a R) 1 O := by
    let O := literalCoordinates ⁻¹' (Ioo (-a) a ×ˢ Metric.ball (0 : BirthTrans) R)
    refine ⟨O,(isOpen_Ioo.prod Metric.isOpen_ball).preimage literalCoordinates.continuous,?_,?_⟩
    · rintro x ⟨t,ht,rfl⟩
      change literalCoordinates (axis t) ∈ Ioo (-a) a ×ˢ Metric.ball 0 R
      rw [literalCoordinates_axis]
      exact ⟨⟨by linarith [ht.1],ht.2.trans_lt hra⟩,Metric.mem_ball_self hR⟩
    · intro x hx
      change literalCoordinates x ∈ Ioo (-a) a ×ˢ Metric.ball 0 R at hx
      have ht := (abs_lt.mpr hx.1).le
      have hy : ‖(literalCoordinates x).2‖ ≤ R := by
        have hdist := Metric.mem_ball.mp hx.2
        simpa [dist_zero_right] using hdist.le
      change literalU a (literalCoordinates x).1 * literalV R (literalCoordinates x).2 = 1
      rw [literalU_core ha ht,literalV_core hR hy,one_mul]
  refine ⟨{
    r := r
    positive := hr
    bump := literalBump a R
    bump_smooth := literalBump_smooth a R
    bump_range := literalBump_range a R
    K := K
    compact := (productSupport_compact a R).image literalCoordinates.symm.continuous
    inside := hkV
    support := hsupport
    core := hcore
    h := blend (literalBump a R) (3*r^2)
    formula := fun _ => rfl
    smooth := ?_
    outside := blend_eq_outside hsupport _
    critical_exact := ?_ }⟩
  · have hb := literalBump_smooth a R
    have hh := birth_smooth (3*r^2)
    unfold blend
    fun_prop
  · intro x
    rw [literalHeight_critical_iff, hcrit, ← literalCoordinates_axis, ← literalCoordinates_axis]
    exact or_congr literalCoordinates.injective.eq_iff literalCoordinates.injective.eq_iff


theorem LiteralSupportedHeight.eq_birth_near_axis {V : Set E5}
    (D : LiteralSupportedHeight V) {t : ℝ} (ht : t ∈ Icc (-D.r) D.r) :
    D.h =ᶠ[𝓝 (axis t)] birth (3*D.r^2) := by
  obtain ⟨O,hO,hseg,hb⟩ := D.core
  exact Filter.mem_of_superset (hO.mem_nhds (hseg ⟨t,ht,rfl⟩)) fun x hx => by
    change D.h x = birth (3*D.r^2) x
    rw [D.formula, show D.bump x = 1 from hb hx]
    ring

theorem LiteralSupportedHeight.hessian_on_segment {V : Set E5}
    (D : LiteralSupportedHeight V) {t : ℝ} (ht : t ∈ Icc (-D.r) D.r) :
    hessianAt 𝓘(ℝ,E5) D.h (axis t) = hessianAt 𝓘(ℝ,E5) (birth (3*D.r^2)) (axis t) := by
  unfold hessianAt
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
  exact MorseExistence.chartHessianAt_congr (D.eq_birth_near_axis ht)

private theorem birth_hessian_separating (s t : ℝ) (ht : t ≠ 0) :
    (QuadraticMap.associated (R := ℝ) (chartHessianAt (birth s) (axis t))).SeparatingLeft := by
  have hc : ContDiffAt ℝ 2 (birth s) (axis t) :=
    ((birth_smooth s).of_le (by simp)).contDiffAt
  rw [MorseExistence.separatingLeft_assoc_iff hc]
  intro v hv
  funext i
  have hh := hv (Pi.single i 1)
  rw [birth_second] at hh
  fin_cases i <;> simp [axis] at hh ⊢
  · exact hh.resolve_left ht
  all_goals linarith

theorem LiteralSupportedHeight.nondegenerate {V : Set E5} (D : LiteralSupportedHeight V)
    {x : E5} (hx : fderiv ℝ D.h x = 0) :
    IsNondegenerateCriticalPointAt 𝓘(ℝ,E5) D.h x := by
  have hd : IsCriticalPointAt 𝓘(ℝ,E5) D.h x := by
    rw [IsCriticalPointAt,mfderiv_eq_fderiv,hx]
    simp
  obtain ⟨t,ht,hne,rfl⟩ : ∃ t ∈ Icc (-D.r) D.r, t ≠ 0 ∧ x = axis t := by
    rcases (D.critical_exact x).mp hx with h | h
    · exact ⟨D.r,⟨by linarith [D.positive],le_rfl⟩,D.positive.ne',h⟩
    · exact ⟨-D.r,⟨le_rfl,by linarith [D.positive]⟩,neg_ne_zero.mpr D.positive.ne',h⟩
  refine ⟨hd,?_⟩
  change (QuadraticMap.associated (R := ℝ) (hessianAt 𝓘(ℝ,E5) D.h (axis t))).SeparatingLeft
  rw [D.hessian_on_segment ht]
  unfold hessianAt
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    using birth_hessian_separating (3*D.r^2) t hne

theorem LiteralSupportedHeight.index_zero {V : Set E5} (D : LiteralSupportedHeight V) :
    morseIndex 𝓘(ℝ,E5) D.h (axis D.r) = 0 := by
  unfold morseIndex
  rw [D.hessian_on_segment ⟨by linarith [D.positive],le_rfl⟩]
  exact birth_index_zero D.positive

theorem LiteralSupportedHeight.index_one {V : Set E5} (D : LiteralSupportedHeight V) :
    morseIndex 𝓘(ℝ,E5) D.h (axis (-D.r)) = 1 := by
  unfold morseIndex
  rw [D.hessian_on_segment ⟨le_rfl,by linarith [D.positive]⟩]
  exact birth_index_one D.positive

end Poincare4D.B2S.ZeroOne
