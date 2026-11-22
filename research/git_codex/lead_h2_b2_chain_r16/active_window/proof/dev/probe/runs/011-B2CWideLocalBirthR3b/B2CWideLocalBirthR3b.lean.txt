import B2CSmallBirthRadiusR3b
import B2SLiteralLocalBirth
noncomputable section
open Set Function Filter
open scoped ContDiff Topology
namespace Poincare4D.B2S

/-- A literal supported birth with axial and transverse room beyond the centers. -/
theorem exists_wide_literalBirthR3b (V : Set E5) (hV : IsOpen V) (h0 : (0 : E5) ∈ V) :
    ∃ (D : LiteralSupportedHeight V) (a R : ℝ), 0 < R ∧ 3*D.r < a ∧ 256*D.r^3 < R^2 ∧
      (literalCoordinates ⁻¹' (Ioo (-a) a ×ˢ Metric.ball (0 : BirthTrans) R)) ⊆ V ∧
      EqOn D.bump 1 (literalCoordinates ⁻¹' (Ioo (-a) a ×ˢ Metric.ball (0 : BirthTrans) R)) := by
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
  have hε : 0 < min (a/4) (R^2/256) :=
    lt_min (by positivity) (by positivity)
  obtain ⟨r,hr,hra,hrsmall,hcrit⟩ :=
    exists_small_literalProduct_radiusR3b ha ha' hR hsmall hε
  have hax : 3*r < a := by
    have := hrsmall.trans_le (min_le_left (a/4) (R^2/256))
    linarith
  have htr : 256*r^3 < R^2 := by
    have hr1 : r < 1 := by linarith
    have hc : r^3 ≤ r := by
      calc
        r^3 ≤ 1^2*r := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hr1.le) hr.le
        _ = r := by ring
    have := hrsmall.trans_le (min_le_right (a/4) (R^2/256))
    linarith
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
  let L : LiteralSupportedHeight V := {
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
    smooth := by
      have hb := literalBump_smooth a R
      have hh := birth_smooth (3*r^2)
      unfold blend
      fun_prop
    outside := blend_eq_outside hsupport _
    critical_exact := by
      intro x
      rw [literalHeight_critical_iff, hcrit, ← literalCoordinates_axis, ← literalCoordinates_axis]
      exact or_congr literalCoordinates.injective.eq_iff literalCoordinates.injective.eq_iff }
  refine ⟨L,a,R,hR,hax,htr,?_,?_⟩
  · intro x hx
    change literalCoordinates x ∈ Ioo (-a) a ×ˢ Metric.ball 0 R at hx
    apply hkV
    apply (hKmem x).mpr
    refine ⟨⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩,?_⟩
    have hh := Metric.mem_ball.mp hx.2
    apply Metric.mem_closedBall.mpr
    linarith
  · intro x hx
    change literalCoordinates x ∈ Ioo (-a) a ×ˢ Metric.ball 0 R at hx
    change literalU a (literalCoordinates x).1 * literalV R (literalCoordinates x).2 = 1
    rw [literalU_core ha (abs_lt.mpr hx.1).le]
    rw [literalV_core hR (by simpa [dist_zero_right] using (Metric.mem_ball.mp hx.2).le),one_mul]

end Poincare4D.B2S
