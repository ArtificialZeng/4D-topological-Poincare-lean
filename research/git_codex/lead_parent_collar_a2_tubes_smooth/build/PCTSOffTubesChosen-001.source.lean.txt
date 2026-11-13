import PCTSOffTubesComponent

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (normalRadius portRadius)

/-- Sharpen the existing compact-control proof to the common corridor width.
The scalar setup is adapted from PCA2.cone_polar_bounds, read-only A2 source. -/
theorem cone_base_small {negative : Bool} {δ ρ ε₀ η₁ : ℝ}
    (P : SmallPreparation negative δ ρ ε₀ η₁)
    (hscale : P.data.η ≤ controlRadius negative / 2) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide δ P.data.ε)
    (hlo : 0 ≤ jSide j * (q.1.re - jTau j))
    (hhi : jSide j * (q.1.re - jTau j) < P.data.η) :
    (jPolarR2 negative j P.data.lam P.data.η q).1.re < 3/8 := by
  let η := P.data.η
  let κ := P.data.κ
  let lam := P.data.lam
  let D := -q.1.im
  have hη : 0 < η := P.data.η_pos
  have hD : 0 ≤ D := neg_nonneg.mpr hq.2
  have hDε : D < P.data.ε := (neg_le_abs _).trans_lt hq.1.1
  have hκ : κ < η / 16 := by
    have h := (div_lt_iff₀ hη).mp P.kappa_bound
    change P.data.κ < P.data.η / 16
    nlinarith [h]
  have hell : 0 ≤ lam ‖q.2‖ := profile_nonneg P.data.profile _
  have hellκ : lam ‖q.2‖ ≤ κ := P.data.profile.2.2.2.2 _
  have hx : |q.1.re - jTau j| < η := by
    cases j with
    | false =>
      simp only [jSide, Bool.false_eq_true, ↓reduceIte, one_mul] at hlo hhi
      rw [abs_of_nonneg hlo]
      exact hhi
    | true =>
      simp only [jSide, ↓reduceIte, neg_one_mul] at hlo hhi
      rw [abs_of_nonpos (by linarith)]
      exact hhi
  have hp : ‖((D, lam ‖q.2‖, q.1.re - jTau j) : RadialParam)‖ < controlRadius negative := by
    have hpη : ‖((D, lam ‖q.2‖, q.1.re - jTau j) : RadialParam)‖ < η := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
      exact ⟨by rw [abs_of_nonneg hD]; linarith [P.epsilon_bound],
        by rw [abs_of_nonneg hell]; linarith, hx⟩
    exact hpη.trans_le (hscale.trans (by linarith [controlRadius_pos negative]))
  have hζ : ‖q.2‖ ≤ 1 / 16 := hq.1.2.1.le.trans P.data.ε_small
  obtain ⟨hl, ho⟩ := controlRadius_spec negative j _ q.2 hp hζ
  rw [localBaseParam_actual] at hl
  rw [outsideBaseParam_actual negative j lam q] at ho
  obtain ⟨hll, hlu⟩ := abs_lt.mp hl
  obtain ⟨hol, hou⟩ := abs_lt.mp ho
  have hdiff0 : 0 ≤ regDepth lam D q.2 - D := by
    have hd : D ≤ regDepth lam D q.2 := by
      calc D = Real.sqrt (D ^ 2) := (Real.sqrt_sq hD).symm
           _ ≤ Real.sqrt (D ^ 2 + lam ‖q.2‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (lam ‖q.2‖)])
    linarith
  have hdiffκ : regDepth lam D q.2 - D ≤ κ := by linarith [regDepth_le_add P.data.profile hD q.2]
  have hc0 := Real.smoothTransition.nonneg (2 - 2 * |q.1.re - jTau j| / η)
  have hc1 := Real.smoothTransition.le_one (2 - 2 * |q.1.re - jTau j| / η)
  have hcut : 0 ≤ jCut η (q.1.re - jTau j) * (regDepth lam D q.2 - D) ∧
      jCut η (q.1.re - jTau j) * (regDepth lam D q.2 - D) ≤ κ := by
    exact ⟨mul_nonneg hc0 hdiff0,
      (mul_le_mul_of_nonneg_right hc1 hdiff0).trans (by simpa using hdiffκ)⟩
  have hLu : (jLocalR2 negative j lam η q).1.re < 3/8 := by
    change (jLocalR negative j lam q).1.re - _ < 3/8
    norm_num [portRadius] at hlu
    linarith [hcut.1]
  have hOu : (jOut negative j q).1.re < 3/8 := by
    norm_num [portRadius] at hou
    linarith
  obtain ⟨hw0, hw1⟩ := jWeightR_bounds j lam q
  have he : (jPolarR2 negative j lam η q).1.re =
      (1 - jWeightR j lam q) * (jLocalR2 negative j lam η q).1.re +
        jWeightR j lam q * (jOut negative j q).1.re := by
    simp [jPolarR2]
    ring
  rw [he]
  exact comb_lt hLu hOu hw0 hw1

theorem chosen_cone_hasLabel {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hlo : 0 ≤ jSide j * (q.1.re - jTau j))
    (hhi : jSide j * (q.1.re - jTau j) < T.coordinates.η) :
    HasLabel sign k (cdisk sign (k,j) ⟨_, T.coordinates.cone_mem j q hq hlo hhi⟩) := by
  apply cdisk_hasLabel
  have hb := cone_base_small T.small T.small.eta_bound j q hq hlo hhi
  change (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.re < 3/8 at hb
  have hl := (cone_polar_bounds T.small T.small.eta_bound j q hq hlo hhi).1
  have hp : 0 ≤ (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.re :=
    (by norm_num [normalRadius] : (0 : ℝ) ≤ normalRadius).trans hl.le
  simpa only [jDisk, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    norm_expI, mul_one, abs_of_nonneg hp] using hb

theorem chosen_raw_hasLabel {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (ht : 0 ≤ q.1.re ∧ q.1.re < 1) :
    HasLabel sign k (rawPoint T.coordinates N q hq ht) := by
  unfold rawPoint
  split_ifs with hcore hleft hlocal hright
  · exact attach_hasLabel sign (fun _ => N) k _
  · exact chosen_cone_hasLabel T false q hq
      (by simpa [jSide, jTau] using ht.1) (by simpa [jSide, jTau] using hleft)
  · exact local_hasLabel sign k _
  · exact chosen_cone_hasLabel T true q hq
      (by simp only [jSide, jTau, ↓reduceIte, neg_one_mul]; linarith)
      (by simp only [jSide, jTau, ↓reduceIte, neg_one_mul]; linarith)
  · apply outside_hasLabel sign k
    have he := congrArg (fun p : ℂ × ℂ => p.1) (Classical.choose_spec
      (outside_mem sign k q (show q.1.re ∈ Icc (1/2 : ℝ) 1 from ⟨by linarith, ht.2.le⟩)
        ((Complex.abs_re_le_norm _).trans_lt (hq.1.2.1.trans_le T.coordinates.outside_width))
        ((Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small))
        (by
          have hd := (neg_le_abs q.1.im).trans_lt hq.1.1
          have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
          norm_num [normalRadius]
          linarith [T.coordinates.small]) hq.2))
    dsimp only at he
    rw [he]
    have hτ : 2 - 2 * q.1.re ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith⟩
    have hz : |q.2.re| ≤ 1/16 := (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small)
    have hc := gamma_mem_corridor hτ hz
    change (FiniteKinkGeneratorTubes.translation k).symm
      (FiniteKinkGeneratorTubes.blockCenter k + BoundaryPeriodicOutside.gamma _ _) ∈ _
    change (FiniteKinkGeneratorTubes.translation k).symm
      (FiniteKinkGeneratorTubes.translation k (BoundaryPeriodicOutside.gamma _ _)) ∈ _
    rw [Homeomorph.symm_apply_apply]
    exact hc

theorem produced_hasLabel (hJ : junctionSmallTarget) {n : ℕ} (sign : Fin n → Bool)
    (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k)
      (chosenTube hJ sign k ε₀ hε₀).coordinates.ε) :
    HasLabel sign k (producedMap hJ sign k N ε₀ hε₀ q) := by
  unfold producedMap pieceMap
  rw [dite_eq_left ((phaseReduce_parent q).mpr hq)]
  exact chosen_raw_hasLabel _ N _ ((phaseReduce_parent q).mpr hq) _

theorem produced_attach_label (hJ : junctionSmallTarget) {n : ℕ} (sign : Fin n → Bool)
    (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k)
      (chosenTube hJ sign k ε₀ hε₀).coordinates.ε)
    (count : Fin n → ℕ) (k' : Fin n) (a : FiniteKinkPorts.OuterTorus (count k'))
    (he : producedMap hJ sign k N ε₀ hε₀ q = CoreFramedTubeBridge.explicitAttachMap sign count k' a) :
    k' = k :=
  (eq_label sign (produced_hasLabel hJ sign k N ε₀ hε₀ q hq)
    (attach_hasLabel sign count k' a) he).symm

end PCTS
end Poincare4D.ParentCollarLead
