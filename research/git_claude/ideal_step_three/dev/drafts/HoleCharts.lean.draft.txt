import IdealHoleCone
import IdealStageShrink

/-!
# Step 3 for a path design, (C′): the level charts over the faces of a hole (draft)
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Filter
open Poincare4D.BingShrinking.Whitehead (stageT Ambient solidTorus levelProd levelProd_apply levelTube levelSet
  levelProj)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth gapHalfWidth_pos)

/-! ### A piecewise linear homeomorphism of the line through four points -/

/-- The middle clamp. -/
def plMid (t : ℝ) : ℝ := max (-(1 / 2)) (min t (1 / 2))

/-- The lower excess. -/
def plLow (t : ℝ) : ℝ := min (t + 1 / 2) 0

/-- The upper excess. -/
def plHigh (t : ℝ) : ℝ := max (t - 1 / 2) 0

theorem pl_sum (t : ℝ) : plMid t + plLow t + plHigh t = t := by
  unfold plMid plLow plHigh
  rcases le_total t (-(1 / 2)) with h | h
  · rw [min_eq_left (by linarith), max_eq_left h, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rcases le_total t (1 / 2) with h' | h'
    · rw [min_eq_left h', max_eq_right h, min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h', max_eq_right (by norm_num), min_eq_right (by linarith), max_eq_left (by linarith)]
      ring

theorem plMid_mono : Monotone plMid := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem plLow_mono : Monotone plLow := fun _ _ h => min_le_min (by linarith) le_rfl

theorem plHigh_mono : Monotone plHigh := fun _ _ h => max_le_max (by linarith) le_rfl

/-- The piecewise linear map through `(-1, a₀)`, `(-1/2, a₁)`, `(1/2, a₂)`, `(1, a₃)`. -/
def plFun (a₀ a₁ a₂ a₃ : ℝ) (t : ℝ) : ℝ :=
  a₁ + (a₂ - a₁) * (plMid t + 1 / 2) + 2 * (a₁ - a₀) * plLow t + 2 * (a₃ - a₂) * plHigh t

theorem continuous_plFun (a₀ a₁ a₂ a₃ : ℝ) : Continuous (plFun a₀ a₁ a₂ a₃) := by
  unfold plFun plMid plLow plHigh
  fun_prop

section

variable {a₀ a₁ a₂ a₃ : ℝ}

theorem plFun_of_mid {t : ℝ} (h1 : -(1 / 2) ≤ t) (h2 : t ≤ 1 / 2) :
    plFun a₀ a₁ a₂ a₃ t = a₁ + (a₂ - a₁) * (t + 1 / 2) := by
  unfold plFun plMid plLow plHigh
  rw [min_eq_left h2, max_eq_right h1, min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem plFun_of_low {t : ℝ} (h : t ≤ -(1 / 2)) : plFun a₀ a₁ a₂ a₃ t = a₁ + 2 * (a₁ - a₀) * (t + 1 / 2) := by
  unfold plFun plMid plLow plHigh
  rw [min_eq_left (by linarith), max_eq_left h, min_eq_left (by linarith), max_eq_right (by linarith)]
  ring

theorem plFun_of_high {t : ℝ} (h : 1 / 2 ≤ t) : plFun a₀ a₁ a₂ a₃ t = a₂ + 2 * (a₃ - a₂) * (t - 1 / 2) := by
  unfold plFun plMid plLow plHigh
  rw [min_eq_right h, max_eq_right (by norm_num), min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

/-- The increments are bounded below by the smallest slope and above by the largest slope. -/
theorem plFun_sub_ge {μ : ℝ} (h1 : μ ≤ a₂ - a₁) (h0 : μ ≤ 2 * (a₁ - a₀)) (h2 : μ ≤ 2 * (a₃ - a₂)) {t t' : ℝ}
    (htt : t ≤ t') : μ * (t' - t) ≤ plFun a₀ a₁ a₂ a₃ t' - plFun a₀ a₁ a₂ a₃ t := by
  have hm := plMid_mono htt
  have hl := plLow_mono htt
  have hh := plHigh_mono htt
  have hs := pl_sum t
  have hs' := pl_sum t'
  have e1 : t' - t = (plMid t' - plMid t) + (plLow t' - plLow t) + (plHigh t' - plHigh t) := by linarith
  unfold plFun
  rw [e1]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hm), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 hl),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hh)]

theorem plFun_sub_le {L : ℝ} (h1 : a₂ - a₁ ≤ L) (h0 : 2 * (a₁ - a₀) ≤ L) (h2 : 2 * (a₃ - a₂) ≤ L) {t t' : ℝ}
    (htt : t ≤ t') : plFun a₀ a₁ a₂ a₃ t' - plFun a₀ a₁ a₂ a₃ t ≤ L * (t' - t) := by
  have hm := plMid_mono htt
  have hl := plLow_mono htt
  have hh := plHigh_mono htt
  have hs := pl_sum t
  have hs' := pl_sum t'
  have e1 : t' - t = (plMid t' - plMid t) + (plLow t' - plLow t) + (plHigh t' - plHigh t) := by linarith
  unfold plFun
  rw [e1]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hm), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 hl),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hh)]

theorem plFun_strictMono (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) : StrictMono (plFun a₀ a₁ a₂ a₃) := by
  intro t t' htt
  set μ := min (a₂ - a₁) (min (2 * (a₁ - a₀)) (2 * (a₃ - a₂))) with hμ
  have hμpos : 0 < μ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have h := plFun_sub_ge (μ := μ) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) htt.le
  have : 0 < μ * (t' - t) := mul_pos hμpos (by linarith)
  linarith

theorem plFun_surjective (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) :
    Function.Surjective (plFun a₀ a₁ a₂ a₃) := by
  set μ := min (a₂ - a₁) (min (2 * (a₁ - a₀)) (2 * (a₃ - a₂))) with hμ
  have hμpos : 0 < μ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hge : ∀ {t t' : ℝ}, t ≤ t' → μ * (t' - t) ≤ plFun a₀ a₁ a₂ a₃ t' - plFun a₀ a₁ a₂ a₃ t := fun htt =>
    plFun_sub_ge (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) htt
  refine (continuous_plFun a₀ a₁ a₂ a₃).surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop (plFun a₀ a₁ a₂ a₃ 0)
      (tendsto_id.const_mul_atTop hμpos))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have := hge ht
    simp only [id]
    linarith
  · refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_left atBot (plFun a₀ a₁ a₂ a₃ 0)
      (tendsto_id.const_mul_atBot hμpos))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have := hge ht
    simp only [id]
    linarith

/-- The piecewise linear homeomorphism of the line. -/
def plH (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) : ℝ ≃ₜ ℝ :=
  ((plFun_strictMono h01 h12 h23).orderIsoOfSurjective _ (plFun_surjective h01 h12 h23)).toHomeomorph

theorem plH_apply (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) (t : ℝ) :
    plH h01 h12 h23 t = plFun a₀ a₁ a₂ a₃ t := rfl

/-- On the model range `[-1, 1]` the values lie in `[a₀, a₃]`. -/
theorem plFun_mem (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) {t : ℝ} (ht : |t| ≤ 1) :
    a₀ ≤ plFun a₀ a₁ a₂ a₃ t ∧ plFun a₀ a₁ a₂ a₃ t ≤ a₃ := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have hmono := (plFun_strictMono h01 h12 h23).monotone
  have e0 : plFun a₀ a₁ a₂ a₃ (-1) = a₀ := by rw [plFun_of_low (by norm_num)]; ring
  have e3 : plFun a₀ a₁ a₂ a₃ 1 = a₃ := by rw [plFun_of_high (by norm_num)]; ring
  constructor
  · calc a₀ = plFun a₀ a₁ a₂ a₃ (-1) := e0.symm
      _ ≤ plFun a₀ a₁ a₂ a₃ t := hmono h1
  · calc plFun a₀ a₁ a₂ a₃ t ≤ plFun a₀ a₁ a₂ a₃ 1 := hmono h2
      _ = a₃ := e3

end

/-! ### The cone over a face as a chart -/

/-- The cone map of the level `c`: the model level becomes the ratio of the homothety. -/
def coneFun (s : Bool) (m c : ℝ) (X : Ambient) : Ambient := holeHom s m X.2.1 (X.1, c, X.2.2)

theorem coneFun_apply (s : Bool) (m c : ℝ) (X : Ambient) :
    coneFun s m c X = (X.1, m + X.2.1 * (c - m), lonW s X.1 + (X.2.1 : ℂ) * (X.2.2 - lonW s X.1)) := rfl

/-- The inverse of the cone map. -/
def coneInv (s : Bool) (m c : ℝ) (Y : Ambient) : Ambient :=
  (Y.1, (Y.2.1 - m) / (c - m),
    lonW s Y.1 + ((((Y.2.1 - m) / (c - m) : ℝ) : ℂ))⁻¹ * (Y.2.2 - lonW s Y.1))

theorem continuous_coneFun (s : Bool) (m c : ℝ) : Continuous (coneFun s m c) := by
  have h := continuous_holeHom s m
  exact h.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd))))

/-- The cone over the face at the level `c` as an open partial homeomorphism of `Ambient`. -/
def coneChart (s : Bool) (m c : ℝ) (hc : c ≠ m) : OpenPartialHomeomorph Ambient Ambient where
  toFun := coneFun s m c
  invFun := coneInv s m c
  source := {X | 0 < X.2.1}
  target := {Y | 0 < (Y.2.1 - m) / (c - m)}
  map_source' := by
    intro X hX
    have hcm : c - m ≠ 0 := sub_ne_zero.2 hc
    show 0 < (m + X.2.1 * (c - m) - m) / (c - m)
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hcm]
    exact hX
  map_target' := fun Y hY => hY
  left_inv' := by
    intro X hX
    have hcm : c - m ≠ 0 := sub_ne_zero.2 hc
    have hX' : (0 : ℝ) < X.2.1 := hX
    have hτ : ((X.2.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hX'.ne'
    obtain ⟨φ, t, w⟩ := X
    have e1 : (m + t * (c - m) - m) / (c - m) = t := by
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hcm]
    show (φ, (m + t * (c - m) - m) / (c - m),
      lonW s φ + ((((m + t * (c - m) - m) / (c - m) : ℝ) : ℂ))⁻¹ *
        (lonW s φ + (t : ℂ) * (w - lonW s φ) - lonW s φ)) = (φ, t, w)
    rw [e1, add_sub_cancel_left, inv_mul_cancel_left₀ hτ, add_sub_cancel]
  right_inv' := by
    intro Y hY
    have hcm : c - m ≠ 0 := sub_ne_zero.2 hc
    have hY' : (0 : ℝ) < (Y.2.1 - m) / (c - m) := hY
    have hτ : ((((Y.2.1 - m) / (c - m) : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY'.ne'
    obtain ⟨φ, t, w⟩ := Y
    show (φ, m + (t - m) / (c - m) * (c - m),
      lonW s φ + ((((t - m) / (c - m) : ℝ)) : ℂ) *
        (lonW s φ + ((((t - m) / (c - m) : ℝ)) : ℂ)⁻¹ * (w - lonW s φ) - lonW s φ)) = (φ, t, w)
    rw [div_mul_cancel₀ _ hcm, add_sub_cancel, add_sub_cancel_left, mul_inv_cancel_left₀ hτ, add_sub_cancel]
  open_source := isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  open_target := isOpen_lt continuous_const
    (((continuous_fst.comp continuous_snd).sub continuous_const).div_const _)
  continuousOn_toFun := (continuous_coneFun s m c).continuousOn
  continuousOn_invFun := by
    have hφ : Continuous fun Y : Ambient => Y.1 := continuous_fst
    have hτ : Continuous fun Y : Ambient => (Y.2.1 - m) / (c - m) :=
      ((continuous_fst.comp continuous_snd).sub continuous_const).div_const _
    have hL : Continuous fun Y : Ambient => lonW s Y.1 := (continuous_lonW s).comp hφ
    have hw : Continuous fun Y : Ambient => Y.2.2 := continuous_snd.comp continuous_snd
    have hτc : Continuous fun Y : Ambient => ((((Y.2.1 - m) / (c - m) : ℝ)) : ℂ) :=
      Complex.continuous_ofReal.comp hτ
    have hinv : ContinuousOn (fun Y : Ambient => ((((Y.2.1 - m) / (c - m) : ℝ)) : ℂ)⁻¹)
        {Y | 0 < (Y.2.1 - m) / (c - m)} :=
      hτc.continuousOn.inv₀ fun Y hY => Complex.ofReal_ne_zero.2 (ne_of_gt hY)
    exact hφ.continuousOn.prodMk (hτ.continuousOn.prodMk
      (hL.continuousOn.add (hinv.mul (hw.sub hL).continuousOn)))

theorem coneChart_apply (s : Bool) (m c : ℝ) (hc : c ≠ m) (X : Ambient) :
    coneChart s m c hc X = holeHom s m X.2.1 (X.1, c, X.2.2) := rfl

/-- Strictly inside the tube: a point at norm `≤ r₀ < 2` at a positive ratio below `1 + (2 − r₀)/4`. -/
theorem norm_holeHom_lt (s : Bool) (m : ℝ) {r₀ lam : ℝ} (hr : r₀ < 2) (h0 : 0 < lam)
    (hlam : lam < 1 + (2 - r₀) / 4) {X : Ambient} (hX : ‖X.2.2‖ ≤ r₀) : ‖(holeHom s m lam X).2.2‖ < 2 := by
  have h3 : 0 ≤ r₀ := (norm_nonneg _).trans hX
  rcases le_or_gt lam 1 with h1 | h1
  · have he : (holeHom s m lam X).2.2 = ((1 - lam : ℝ) : ℂ) * lonW s X.1 + (lam : ℂ) * X.2.2 := by
      show lonW s X.1 + (lam : ℂ) * (X.2.2 - lonW s X.1) = _
      push_cast
      ring
    rw [he]
    calc ‖((1 - lam : ℝ) : ℂ) * lonW s X.1 + (lam : ℂ) * X.2.2‖
        ≤ ‖((1 - lam : ℝ) : ℂ) * lonW s X.1‖ + ‖(lam : ℂ) * X.2.2‖ := norm_add_le _ _
      _ = (1 - lam) * 2 + lam * ‖X.2.2‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg h0.le, norm_lonW]
      _ < 2 := by nlinarith
  · have he : (holeHom s m lam X).2.2 = X.2.2 + ((lam - 1 : ℝ) : ℂ) * (X.2.2 - lonW s X.1) := by
      show lonW s X.1 + (lam : ℂ) * (X.2.2 - lonW s X.1) = _
      push_cast
      ring
    rw [he]
    have h2 : ‖X.2.2 - lonW s X.1‖ ≤ r₀ + 2 := by
      calc ‖X.2.2 - lonW s X.1‖ ≤ ‖X.2.2‖ + ‖lonW s X.1‖ := norm_sub_le _ _
        _ ≤ r₀ + 2 := by rw [norm_lonW]; linarith
    calc ‖X.2.2 + ((lam - 1 : ℝ) : ℂ) * (X.2.2 - lonW s X.1)‖
        ≤ ‖X.2.2‖ + ‖((lam - 1 : ℝ) : ℂ) * (X.2.2 - lonW s X.1)‖ := norm_add_le _ _
      _ = ‖X.2.2‖ + (lam - 1) * ‖X.2.2 - lonW s X.1‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ r₀ + (lam - 1) * (r₀ + 2) := by nlinarith
      _ < 2 := by nlinarith

/-! ### The level chart of a tube below `p` over a face -/

/-- The chart: the Step 1 chart of the first step `st` below the relative path `r`, in the coordinates of the tube
`p`, times a level map `h`; then the cone over the face at the level `c`; then the product chart of `p`. -/
def holeChart (e : List Bool) (p r : List Step) (st : Step) (c : ℝ) (hc : c ≠ gapCentre e) (h : ℝ ≃ₜ ℝ) :
    OpenPartialHomeomorph Ambient Ambient :=
  (levelProd (placeChart r st) h).trans
    ((coneChart (lastSign p) (gapCentre e) c hc).trans (levelProd (pathChart p) (Homeomorph.refl ℝ)))

/-- The model coordinates of the face point over a point of the charted torus. -/
def chartFace (r : List Step) (st : Step) (c : ℝ) (q : Ambient) : Ambient :=
  ((pathMap r (outer st (q.1, q.2.2))).1, c, (pathMap r (outer st (q.1, q.2.2))).2)

theorem holeChart_apply (e : List Bool) (p r : List Step) (st : Step) (c : ℝ) (hc : c ≠ gapCentre e) (h : ℝ ≃ₜ ℝ)
    (q : Ambient) : holeChart e p r st c hc h q = holeRay e p (h q.2.1) (chartFace r st c q) := by
  unfold holeChart
  rw [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans, Function.comp_apply, Function.comp_apply,
    levelProd_apply, coneChart_apply, levelProd_apply, placeChart_apply, pathChart_apply]
  rfl

theorem holeChart_source (e : List Bool) (p r : List Step) (st : Step) (c : ℝ) (hc : c ≠ gapCentre e)
    (h : ℝ ≃ₜ ℝ) {r₀ : ℝ} (hr₀ : r₀ < 2) (hmargin : ∀ x ∈ stageT, ‖(pathMap r x).2‖ ≤ r₀)
    (hpos : ∀ t : ℝ, |t| ≤ 1 → 0 < h t ∧ h t < 1 + (2 - r₀) / 4) :
    solidTorus 1 ⊆ (holeChart e p r st c hc h).source := by
  intro q hq
  have h1 : ‖q.2.2‖ ≤ 1 := (norm_snd_le q.2).trans hq
  have h2 : |q.2.1| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le q.2).trans hq
  have hout : outer st (q.1, q.2.2) ∈ openT := outer_unit_mem_openT st (x := (q.1, q.2.2)) h1
  unfold holeChart
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  refine ⟨mem_placeChart_source hout, (hpos q.2.1 h2).1, ?_⟩
  show (((coneChart (lastSign p) (gapCentre e) c hc) (levelProd (placeChart r st) h q)).1,
    ((coneChart (lastSign p) (gapCentre e) c hc) (levelProd (placeChart r st) h q)).2.2) ∈ (pathChart p).source
  apply openT_subset_pathChart_source p
  refine ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩
  rw [coneChart_apply, levelProd_apply, placeChart_apply]
  show ‖(holeHom (lastSign p) (gapCentre e) (h q.2.1)
    ((pathMap r (outer st (q.1, q.2.2))).1, c, (pathMap r (outer st (q.1, q.2.2))).2)).2.2‖ < 2
  exact norm_holeHom_lt (lastSign p) (gapCentre e) hr₀ (hpos q.2.1 h2).1 (hpos q.2.1 h2).2
    (hmargin _ (openT_subset_stageT hout))

end Poincare4D.IdealDesign
