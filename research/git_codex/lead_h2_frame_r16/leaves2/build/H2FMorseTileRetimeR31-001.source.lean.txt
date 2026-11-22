import H2FMorseTileFacesR31

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.H2F

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def D (c p : ℝ) := Real.sqrt (c^2 + 8*p^2)
private def negRad (c p : ℝ) := Real.sqrt ((D c p - c)/2)
private def posRad (c p : ℝ) := Real.sqrt ((D c p + c)/4)

private theorem disc_bounds (c : ℝ) {p : ℝ} (hp : 0 < p) : -D c p < c ∧ c < D c p := by
  have hn : 0 ≤ D c p := Real.sqrt_nonneg _
  have he : (D c p)^2 = c^2 + 8*p^2 := Real.sq_sqrt (by positivity)
  constructor
  · by_contra h
    have hl : 0 ≤ -c := by linarith [le_of_not_gt h]
    have hh : D c p ≤ -c := by linarith [le_of_not_gt h]
    have hq := sq_le_sq' (by linarith : -(-c) ≤ D c p) hh
    nlinarith [sq_pos_of_pos hp]
  · by_contra h
    have hh : D c p ≤ c := le_of_not_gt h
    have hq := sq_le_sq' (by linarith : -c ≤ D c p) hh
    nlinarith [sq_pos_of_pos hp]

private theorem negRad_pos (c : ℝ) {p : ℝ} (hp : 0 < p) : 0 < negRad c p := by
  exact Real.sqrt_pos.2 (by linarith [(disc_bounds c hp).2])
private theorem posRad_pos (c : ℝ) {p : ℝ} (hp : 0 < p) : 0 < posRad c p := by
  exact Real.sqrt_pos.2 (by linarith [(disc_bounds c hp).1])

private theorem negRad_sq (c : ℝ) {p : ℝ} (hp : 0 < p) : (negRad c p)^2 = (D c p-c)/2 :=
  Real.sq_sqrt (by linarith [(disc_bounds c hp).2])
private theorem posRad_sq (c : ℝ) {p : ℝ} (hp : 0 < p) : (posRad c p)^2 = (D c p+c)/4 :=
  Real.sq_sqrt (by linarith [(disc_bounds c hp).1])

private theorem radii_unique (x : E×F) (h : 0 < tileProductR31 x) :
    negRad (tileHeightR31 x) (tileProductR31 x) = ‖x.1‖ ∧
    posRad (tileHeightR31 x) (tileProductR31 x) = ‖x.2‖ := by
  have hd : D (tileHeightR31 x) (tileProductR31 x) = 2*‖x.2‖^2 + ‖x.1‖^2 := by
    unfold D tileHeightR31 tileProductR31
    rw [show (2*‖x.2‖^2-‖x.1‖^2)^2 + 8*(‖x.1‖*‖x.2‖)^2 =
      (2*‖x.2‖^2+‖x.1‖^2)^2 by ring,Real.sqrt_sq (by positivity)]
  have hn := negRad_sq (tileHeightR31 x) h
  have hp := posRad_sq (tileHeightR31 x) h
  rw [hd] at hn hp
  constructor
  · have he : (negRad (tileHeightR31 x) (tileProductR31 x))^2 = ‖x.1‖^2 := by
      change (negRad (tileHeightR31 x) (tileProductR31 x))^2 =
        (2*‖x.2‖^2+‖x.1‖^2-(2*‖x.2‖^2-‖x.1‖^2))/2 at hn
      linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (by linarith [negRad_pos (tileHeightR31 x) h,norm_nonneg x.1])
  · have he : (posRad (tileHeightR31 x) (tileProductR31 x))^2 = ‖x.2‖^2 := by
      change (posRad (tileHeightR31 x) (tileProductR31 x))^2 =
        (2*‖x.2‖^2+‖x.1‖^2+(2*‖x.2‖^2-‖x.1‖^2))/4 at hp
      linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (by linarith [posRad_pos (tileHeightR31 x) h,norm_nonneg x.2])

/-- Transport on a fixed positive-product orbit in the quadratic chart.
It makes height, rather than exponential flow time, the parameter. -/
def tileRetimeR31 (c : ℝ) (x : E×F) : E×F :=
  ((negRad c (tileProductR31 x) / ‖x.1‖) • x.1,
    (posRad c (tileProductR31 x) / ‖x.2‖) • x.2)

private theorem norm_fst_pos_of_product {x : E×F} (h : 0 < tileProductR31 x) : 0 < ‖x.1‖ := by
  by_contra hn
  have hz : ‖x.1‖ = 0 := le_antisymm (le_of_not_gt hn) (norm_nonneg _)
  simp [tileProductR31,hz] at h

private theorem norm_snd_pos_of_product {x : E×F} (h : 0 < tileProductR31 x) : 0 < ‖x.2‖ := by
  by_contra hn
  have hz : ‖x.2‖ = 0 := le_antisymm (le_of_not_gt hn) (norm_nonneg _)
  simp [tileProductR31,hz] at h

private theorem retimed_radii (c : ℝ) {x : E×F} (hx : 0 < tileProductR31 x) :
    ‖(tileRetimeR31 c x).1‖ = negRad c (tileProductR31 x) ∧
    ‖(tileRetimeR31 c x).2‖ = posRad c (tileProductR31 x) := by
  constructor
  · change ‖(negRad c (tileProductR31 x) / ‖x.1‖) • x.1‖ = _
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg (negRad_pos c hx).le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_fst_pos_of_product hx).ne']
  · change ‖(posRad c (tileProductR31 x) / ‖x.2‖) • x.2‖ = _
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg (posRad_pos c hx).le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_snd_pos_of_product hx).ne']

theorem tileRetime_height_R31 (c : ℝ) {x : E×F} (hx : 0 < tileProductR31 x) :
    tileHeightR31 (tileRetimeR31 c x) = c := by
  obtain ⟨ha,hb⟩ := retimed_radii c hx
  unfold tileHeightR31
  rw [ha,hb,negRad_sq c hx,posRad_sq c hx]
  ring

theorem tileRetime_product_R31 (c : ℝ) {x : E×F} (hx : 0 < tileProductR31 x) :
    tileProductR31 (tileRetimeR31 c x) = tileProductR31 x := by
  obtain ⟨ha,hb⟩ := retimed_radii c hx
  change ‖(tileRetimeR31 c x).1‖*‖(tileRetimeR31 c x).2‖ = _
  rw [ha,hb]
  let p := tileProductR31 x
  have hs : (D c p)^2 = c^2+8*p^2 := Real.sq_sqrt (by positivity)
  have he : (negRad c p * posRad c p)^2 = p^2 := by
    rw [mul_pow,negRad_sq c hx,posRad_sq c hx]
    nlinarith
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (by
    linarith [mul_pos (negRad_pos c hx) (posRad_pos c hx)])

theorem tileRetime_initial_R31 {x : E×F} (hx : 0 < tileProductR31 x) :
    tileRetimeR31 (tileHeightR31 x) x = x := by
  obtain ⟨ha,hb⟩ := radii_unique x hx
  unfold tileRetimeR31
  rw [ha,hb,div_self (norm_fst_pos_of_product hx).ne',div_self (norm_snd_pos_of_product hx).ne']
  simp

theorem tileRetime_comp_R31 (a b : ℝ) {x : E×F} (hx : 0 < tileProductR31 x) :
    tileRetimeR31 b (tileRetimeR31 a x) = tileRetimeR31 b x := by
  let y := tileRetimeR31 a x
  have hy : tileProductR31 y = tileProductR31 x := tileRetime_product_R31 a hx
  obtain ⟨hN,hP⟩ := retimed_radii a hx
  apply Prod.ext
  · change (negRad b (tileProductR31 y) / ‖y.1‖) •
      ((negRad a (tileProductR31 x) / ‖x.1‖) • x.1) = _
    rw [hy,hN,smul_smul]
    congr 1
    field_simp [(negRad_pos a hx).ne',(norm_fst_pos_of_product hx).ne']
  · change (posRad b (tileProductR31 y) / ‖y.2‖) •
      ((posRad a (tileProductR31 x) / ‖x.2‖) • x.2) = _
    rw [hy,hP,smul_smul]
    congr 1
    field_simp [(posRad_pos a hx).ne',(norm_snd_pos_of_product hx).ne']

/-- Positive orbits reparameterize continuously by their actual level. -/
theorem tileRetime_continuousOn_R31 : ContinuousOn
    (fun q : ℝ × (E×F) => tileRetimeR31 q.1 q.2) {q | 0 < tileProductR31 q.2} := by
  have hN : Continuous (fun q : ℝ × (E×F) => negRad q.1 (tileProductR31 q.2)) := by
    unfold negRad D tileProductR31
    fun_prop
  have hP : Continuous (fun q : ℝ × (E×F) => posRad q.1 (tileProductR31 q.2)) := by
    unfold posRad D tileProductR31
    fun_prop
  exact ((hN.continuousOn.div (continuous_fst.comp continuous_snd).norm.continuousOn
    (fun _ h => (norm_fst_pos_of_product h).ne')).smul (continuous_fst.comp continuous_snd).continuousOn).prodMk
    ((hP.continuousOn.div (continuous_snd.comp continuous_snd).norm.continuousOn
      (fun _ h => (norm_snd_pos_of_product h).ne')).smul (continuous_snd.comp continuous_snd).continuousOn)


end Poincare4D.H2F
