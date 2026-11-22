import H1I3FiniteDeformation

noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.H1.Handle.I3DiskSource

open Section10Skeleton OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology

abbrev Square := unitInterval × unitInterval
abbrev ClosedDisk := ↥(Metric.closedBall (0 : ℂ) 1)

private def abscissa (t : unitInterval) : ℝ := 2 * (t : ℝ) - 1
private def height (t : unitInterval) : ℝ := Real.sqrt (1 - abscissa t ^ 2)

private theorem abscissa_injective : Injective abscissa := by
  intro t t' h
  apply Subtype.ext
  unfold abscissa at h
  linarith

private theorem abscissa_sq_le (t : unitInterval) : abscissa t ^ 2 ≤ 1 := by
  calc
    abscissa t ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [sq_le_sq, abs_one, abs_le]
      unfold abscissa
      exact ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
    _ = 1 := one_pow 2

private theorem height_nonneg (t : unitInterval) : 0 ≤ height t :=
  Real.sqrt_nonneg _

private theorem height_sq (t : unitInterval) : height t ^ 2 = 1 - abscissa t ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (abscissa_sq_le t))

private theorem height_eq_zero_iff (t : unitInterval) :
    height t = 0 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    have hsq := height_sq t
    rw [h] at hsq
    have hprod : (t : ℝ) * (1 - (t : ℝ)) = 0 := by
      unfold abscissa at hsq
      nlinarith only [hsq]
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext (by change (t : ℝ) = 1; linarith))
  · rintro (rfl | rfl) <;> norm_num [height, abscissa]

private theorem complex_norm_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]

private theorem squarePoint_mem (z : Square) :
    (⟨abscissa z.2, abscissa z.1 * height z.2⟩ : ℂ) ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  apply le_of_sq_le_sq _ zero_le_one
  rw [complex_norm_sq, one_pow]
  change abscissa z.2 ^ 2 + (abscissa z.1 * height z.2) ^ 2 ≤ 1
  rw [mul_pow]
  have hmul := mul_le_mul_of_nonneg_right (abscissa_sq_le z.1) (sq_nonneg (height z.2))
  linarith only [hmul, height_sq z.2]

/-- The disk source obtained by collapsing the two endpoint edges of the path square. -/
def diskQuotient : C(Square, ClosedDisk) where
  toFun z := ⟨⟨abscissa z.2, abscissa z.1 * height z.2⟩, squarePoint_mem z⟩
  continuous_toFun := by
    have hx : Continuous abscissa :=
      (continuous_const.mul continuous_subtype_val).sub continuous_const
    have hh : Continuous height :=
      Real.continuous_sqrt.comp (continuous_const.sub (hx.pow 2))
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      ((hx.comp continuous_snd).prodMk
        ((hx.comp continuous_fst).mul (hh.comp continuous_snd)))).subtype_mk squarePoint_mem

theorem diskQuotient_coe (z : Square) :
    (diskQuotient z : ℂ) =
      ⟨2 * (z.2 : ℝ) - 1, (2 * (z.1 : ℝ) - 1) * Real.sqrt (1 - (2 * (z.2 : ℝ) - 1) ^ 2)⟩ :=
  rfl

private theorem disk_coord_sq_le (w : ClosedDisk) :
    (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 ≤ 1 := by
  have hn : ‖(w : ℂ)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using w.property
  have hsq := (sq_le_sq₀ (norm_nonneg (w : ℂ)) zero_le_one).2 hn
  simpa only [complex_norm_sq, one_pow] using hsq

private theorem exists_abscissa (w : ClosedDisk) :
    ∃ t : unitInterval, abscissa t = (w : ℂ).re := by
  have hrSq : (w : ℂ).re ^ 2 ≤ (1 : ℝ) ^ 2 := by
    nlinarith only [disk_coord_sq_le w, sq_nonneg (w : ℂ).im]
  have hr := abs_le.mp (by simpa only [abs_one] using sq_le_sq.mp hrSq)
  change -(1 : ℝ) ≤ (w : ℂ).re ∧ (w : ℂ).re ≤ 1 at hr
  let t : unitInterval := ⟨((w : ℂ).re + 1) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
  refine ⟨t, ?_⟩
  change 2 * (((w : ℂ).re + 1) / 2) - 1 = (w : ℂ).re
  ring

theorem diskQuotient_surjective : Surjective diskQuotient := by
  intro w
  obtain ⟨t, ht⟩ := exists_abscissa w
  have himSq : (w : ℂ).im ^ 2 ≤ height t ^ 2 := by
    rw [height_sq, ht]
    linarith only [disk_coord_sq_le w]
  have himAbs : |(w : ℂ).im| ≤ height t := by
    simpa only [abs_of_nonneg (height_nonneg t)] using sq_le_sq.mp himSq
  obtain ⟨himLo, himHi⟩ := abs_le.mp himAbs
  by_cases h0 : height t = 0
  · have him : (w : ℂ).im = 0 := by linarith
    refine ⟨(0, t), Subtype.ext (Complex.ext ht ?_)⟩
    change abscissa 0 * height t = (w : ℂ).im
    rw [h0, mul_zero, him]
  · have hpos : 0 < height t := lt_of_le_of_ne (height_nonneg t) (Ne.symm h0)
    have hlo : -1 ≤ (w : ℂ).im / height t :=
      (le_div_iff₀ hpos).2 (by simpa only [neg_mul, one_mul] using himLo)
    have hhi : (w : ℂ).im / height t ≤ 1 :=
      (div_le_iff₀ hpos).2 (by simpa only [one_mul] using himHi)
    let u : unitInterval :=
      ⟨(1 + (w : ℂ).im / height t) / 2, ⟨by linarith, by linarith⟩⟩
    have hu : abscissa u = (w : ℂ).im / height t := by
      change 2 * ((1 + (w : ℂ).im / height t) / 2) - 1 = (w : ℂ).im / height t
      ring
    refine ⟨(u, t), Subtype.ext (Complex.ext ht ?_)⟩
    change abscissa u * height t = (w : ℂ).im
    rw [hu, div_mul_cancel₀ _ h0]

theorem diskQuotient_eq_iff (z z' : Square) :
    diskQuotient z = diskQuotient z' ↔
      z.2 = z'.2 ∧ (z.1 = z'.1 ∨ z.2 = 0 ∨ z.2 = 1) := by
  constructor
  · intro h
    have ht : z.2 = z'.2 :=
      abscissa_injective (congrArg (fun w : ClosedDisk => (w : ℂ).re) h)
    refine ⟨ht, ?_⟩
    by_cases h0 : height z.2 = 0
    · exact Or.inr ((height_eq_zero_iff _).mp h0)
    · have hy : abscissa z.1 * height z.2 = abscissa z'.1 * height z'.2 :=
        congrArg (fun w : ClosedDisk => (w : ℂ).im) h
      rw [← ht] at hy
      exact Or.inl (abscissa_injective (mul_right_cancel₀ h0 hy))
  · rintro ⟨ht, hu⟩
    apply Subtype.ext
    refine Complex.ext (congrArg abscissa ht) ?_
    change abscissa z.1 * height z.2 = abscissa z'.1 * height z'.2
    rw [← ht]
    rcases hu with hu | hEdge
    · rw [hu]
    · simp only [(height_eq_zero_iff _).2 hEdge, mul_zero]

theorem diskQuotient_isQuotientMap : IsQuotientMap diskQuotient :=
  diskQuotient.continuous.isClosedMap.isQuotientMap
    diskQuotient.continuous diskQuotient_surjective

/-- The lower semicircle, parametrized from real coordinate `-1` to `1`. -/
def lowerSemicircle : C(unitInterval, ClosedDisk) where
  toFun t := diskQuotient (0, t)
  continuous_toFun := diskQuotient.continuous.comp (continuous_const.prodMk continuous_id)

/-- The upper semicircle, with the same orientation in the real coordinate. -/
def upperSemicircle : C(unitInterval, ClosedDisk) where
  toFun t := diskQuotient (1, t)
  continuous_toFun := diskQuotient.continuous.comp (continuous_const.prodMk continuous_id)

theorem lowerSemicircle_coe (t : unitInterval) :
    (lowerSemicircle t : ℂ) =
      ⟨2 * (t : ℝ) - 1, -Real.sqrt (1 - (2 * (t : ℝ) - 1) ^ 2)⟩ := by
  refine Complex.ext rfl ?_
  change abscissa 0 * height t = -height t
  norm_num [abscissa]

theorem upperSemicircle_coe (t : unitInterval) :
    (upperSemicircle t : ℂ) =
      ⟨2 * (t : ℝ) - 1, Real.sqrt (1 - (2 * (t : ℝ) - 1) ^ 2)⟩ := by
  refine Complex.ext rfl ?_
  change abscissa 1 * height t = height t
  norm_num [abscissa]

private theorem norm_abscissa_height (t : unitInterval) {y : ℝ} (hy : y ^ 2 = height t ^ 2) :
    ‖(⟨abscissa t, y⟩ : ℂ)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [complex_norm_sq, one_pow]
  change abscissa t ^ 2 + y ^ 2 = 1
  rw [hy, height_sq]
  ring

private theorem circle_im_sq {w : ClosedDisk} {t : unitInterval}
    (ht : abscissa t = (w : ℂ).re) (hn : ‖(w : ℂ)‖ = 1) :
    (w : ℂ).im ^ 2 = height t ^ 2 := by
  rw [height_sq, ht]
  have h := complex_norm_sq (w : ℂ)
  rw [hn, one_pow] at h
  linarith only [h]

theorem range_lowerSemicircle :
    range lowerSemicircle = {w : ClosedDisk | ‖(w : ℂ)‖ = 1 ∧ (w : ℂ).im ≤ 0} := by
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    change ‖(lowerSemicircle t : ℂ)‖ = 1 ∧ (lowerSemicircle t : ℂ).im ≤ 0
    rw [lowerSemicircle_coe]
    exact ⟨norm_abscissa_height t (neg_sq (height t)), neg_nonpos.mpr (height_nonneg t)⟩
  · rintro ⟨hn, hy⟩
    obtain ⟨t, ht⟩ := exists_abscissa w
    refine ⟨t, Subtype.ext ?_⟩
    rw [lowerSemicircle_coe]
    refine Complex.ext ht ?_
    have h := (sq_eq_sq₀ (neg_nonneg.mpr hy) (height_nonneg t)).mp
      (by simpa only [neg_sq] using circle_im_sq ht hn)
    change -height t = (w : ℂ).im
    linarith only [h]

theorem range_upperSemicircle :
    range upperSemicircle = {w : ClosedDisk | ‖(w : ℂ)‖ = 1 ∧ 0 ≤ (w : ℂ).im} := by
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    change ‖(upperSemicircle t : ℂ)‖ = 1 ∧ 0 ≤ (upperSemicircle t : ℂ).im
    rw [upperSemicircle_coe]
    exact ⟨norm_abscissa_height t rfl, height_nonneg t⟩
  · rintro ⟨hn, hy⟩
    obtain ⟨t, ht⟩ := exists_abscissa w
    refine ⟨t, Subtype.ext ?_⟩
    rw [upperSemicircle_coe]
    exact Complex.ext ht ((sq_eq_sq₀ hy (height_nonneg t)).mp (circle_im_sq ht hn)).symm

section Descend

variable {X : Type*} [TopologicalSpace X] {p q : X} {γ δ : Path p q}

private theorem homotopy_eq_on_fiber (Δ : γ.Homotopy δ) {z z' : Square}
    (h : diskQuotient z = diskQuotient z') : Δ z = Δ z' := by
  obtain ⟨u, t⟩ := z
  obtain ⟨u', t'⟩ := z'
  obtain ⟨ht, hu⟩ := (diskQuotient_eq_iff (u, t) (u', t')).mp h
  change t = t' at ht
  subst t'
  change u = u' ∨ t = 0 ∨ t = 1 at hu
  rcases hu with rfl | rfl | rfl
  · rfl
  · exact (Δ.source u).trans (Δ.source u').symm
  · exact (Δ.target u).trans (Δ.target u').symm

private theorem homotopy_surjInv_comp (Δ : γ.Homotopy δ) (z : Square) :
    Δ (surjInv diskQuotient_surjective (diskQuotient z)) = Δ z :=
  homotopy_eq_on_fiber Δ (rightInverse_surjInv diskQuotient_surjective (diskQuotient z))

/-- The continuous disk map with the given homotopy as its pullback to the square. -/
def diskDescend (Δ : γ.Homotopy δ) : C(ClosedDisk, X) where
  toFun w := Δ (surjInv diskQuotient_surjective w)
  continuous_toFun := by
    apply diskQuotient_isQuotientMap.continuous_iff.mpr
    have hf : (fun w => Δ (surjInv diskQuotient_surjective w)) ∘ diskQuotient = ⇑Δ :=
      funext (homotopy_surjInv_comp Δ)
    rw [hf]
    exact Δ.continuous

theorem diskDescend_apply (Δ : γ.Homotopy δ) (z : Square) :
    diskDescend Δ (diskQuotient z) = Δ z :=
  homotopy_surjInv_comp Δ z

theorem diskDescend_lower (Δ : γ.Homotopy δ) (t : unitInterval) :
    diskDescend Δ (lowerSemicircle t) = γ t :=
  (diskDescend_apply Δ (0, t)).trans (Δ.apply_zero t)

theorem diskDescend_upper (Δ : γ.Homotopy δ) (t : unitInterval) :
    diskDescend Δ (upperSemicircle t) = δ t :=
  (diskDescend_apply Δ (1, t)).trans (Δ.apply_one t)

theorem range_diskDescend (Δ : γ.Homotopy δ) : range (diskDescend Δ) = range Δ := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨z, rfl⟩ := diskQuotient_surjective v
    exact ⟨z, (diskDescend_apply Δ z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨diskQuotient z, diskDescend_apply Δ z⟩

end Descend

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The original finite side homotopies, on the closed disk source and in the same strict band. -/
theorem finite_original_side_disks_in_band
    (R : OriginalRealization U) (m h : ℕ) {ι : Type*} [Finite ι]
    (s : ι → Side) (p q : ι → W U) (γ : ∀ i, Path (p i) (q i))
    (hp : ∀ i, p i ∈ sideSet U (s i)) (hq : ∀ i, q i ∈ sideSet U (s i))
    (hγ : ∀ i t, R.inputs.level (m + 1) < R.function (γ i t)) :
    ∃ b : ℕ, h ≤ b ∧
      ∃ δ : ∀ i, Path (p i) (q i), ∃ Δ : ∀ i, (γ i).Homotopy (δ i),
        ∃ D : ι → C(ClosedDisk, W U),
          (∀ i t, δ i t ∈ sideSet U (s i)) ∧
          (∀ i w, D i w ∈ H1.band R m b) ∧
          (∀ i z, D i (diskQuotient z) = Δ i z) ∧
          (∀ i z, Δ i z = match s i with
            | .bottom => R.bottom_deformation (z.1, γ i z.2)
            | .top => R.top_deformation (z.1, γ i z.2)) ∧
          (∀ i t, D i (lowerSemicircle t) = γ i t) ∧
          (∀ i t, D i (upperSemicircle t) = δ i t) ∧
          (∀ i, range (D i) = range (Δ i)) := by
  obtain ⟨b, hb, δ, Δ, hδ, hband, hΔ⟩ :=
    finite_original_side_homotopies_in_band R m h s p q γ hp hq hγ
  refine ⟨b, hb, δ, Δ, fun i => diskDescend (Δ i), hδ, ?_,
    fun i => diskDescend_apply (Δ i), hΔ, fun i => diskDescend_lower (Δ i),
    fun i => diskDescend_upper (Δ i), fun i => range_diskDescend (Δ i)⟩
  intro i w
  obtain ⟨z, rfl⟩ := diskQuotient_surjective w
  rw [diskDescend_apply]
  exact hband i z

end Poincare4D.H1.Handle.I3DiskSource
