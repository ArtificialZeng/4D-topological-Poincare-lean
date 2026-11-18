import B2SLiteralProduct
import B2SBirthPatch

noncomputable section
open Set Function Filter
open scoped ContDiff Topology
namespace Poincare4D.B2S

private def splitCoordinates : E5 ≃ₗ[ℝ] BirthSpace where
  toFun x := (x 0, WithLp.toLp 2 fun i : Fin 4 => x i.succ)
  invFun p := Fin.cases p.1 (fun i : Fin 4 => p.2 i)
  left_inv x := by
    funext i
    cases i using Fin.cases <;> rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · ext i
      rfl
  map_add' x z := by
    apply Prod.ext
    · rfl
    · ext i
      rfl
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · ext i
      rfl

/-- Only the coordinate splitting and the transverse Euclidean norm are used here. -/
def literalCoordinates : E5 ≃L[ℝ] BirthSpace := splitCoordinates.toContinuousLinearEquiv

@[simp] theorem literalCoordinates_fst (x : E5) : (literalCoordinates x).1 = x 0 := rfl

@[simp] theorem literalCoordinates_axis (t : ℝ) : literalCoordinates (axis t) = (t,0) := by
  apply Prod.ext
  · simp [axis]
  · ext i
    change (if i.succ = 0 then t else 0) = 0
    simp

theorem literalCoordinates_defect (r : ℝ) (x : E5) :
    literalDefect r (literalCoordinates x) = birth (3*r^2) x-x 0 := by
  change x 0^3-(1+3*r^2)*x 0+(-x 1^2-x 2^2+x 3^2+x 4^2) = _
  unfold birth
  ring

def literalBump (a R : ℝ) (x : E5) : ℝ :=
  literalU a (literalCoordinates x).1 * literalV R (literalCoordinates x).2

theorem literalBump_smooth (a R : ℝ) : ContDiff ℝ ∞ (literalBump a R) := by
  have he : ContDiff ℝ ∞ literalCoordinates := literalCoordinates.contDiff
  exact ((literalU_smooth a).comp he.fst).mul ((literalV_smooth R).comp he.snd)

theorem literalBump_range (a R : ℝ) (x : E5) : literalBump a R x ∈ Icc 0 1 := by
  have hu := literalU_range a (literalCoordinates x).1
  have hv := literalV_range R (literalCoordinates x).2
  refine ⟨mul_nonneg hu.1 hv.1, ?_⟩
  unfold literalBump
  calc
    _ ≤ 1*literalV R (literalCoordinates x).2 := mul_le_mul_of_nonneg_right hu.2 hv.1
    _ ≤ 1 := by simpa using hv.2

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

end Poincare4D.B2S
