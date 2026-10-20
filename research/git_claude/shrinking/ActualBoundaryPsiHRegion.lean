import ActualBoundaryPsiOChart

/-!
# E2.7k: the Hopf region of the source chart

Same task (CL-ACTUAL-BOUNDARY-PSI), source chart `A'`.

* `localStrip_sigma_true`: for the negative sign the library local strip stays at height `≤ max (sigA t, x/2)`.
  Hence at heights `≥ ρ` the strip is still before its bend.
* **`annulus_kept_iff`**: a Hopf annulus point is kept iff its meridian angle avoids the open strip arc
  `π/2 + (-ρ/2, ρ/2)`. This holds at every height for `s = false`, and at heights `≥ ρ` for `s = true`
  (library `annulus_mem_openTube_iff`).
* **`HRegion s`**: what the pasting needs from the Hopf part of the chart on `[-1/4, 1/4] × [0, 1/2]`:
  * continuity and injectivity;
  * image exactly the kept Hopf page points;
  * the two port edges, both meeting the outside chart (receipt 73);
  * the two kept strip edges;
  * port points only on the port edges.
* **`hRegFalse : HRegion false`**: the explicit Hopf chart of receipt 70 is such a region.

Not claimed: the negative-sign region (its lower part is a separate cell), the pasted chart, `Λ_n`, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open GeneratorCompressionDisk GeneratorAnnulusCut GeneratorSeifertSurface
open Poincare4D.BoundaryPeriodicLocal

variable (s : Bool)

/-! ### The local strip of the negative sign stays low after its bend -/

theorem localStrip_sigma_true (t : unitInterval) (x : closedBall (0 : ℝ) (rho true)) :
    ((localStrip true (rho_protected true) (t, x)).1 : ℝ) ≤ max (sigA true t) ((x : ℝ) / 2) := by
  have hpi := Real.pi_pos
  have h := (localCoordinates_zero true (longitudinal true t, (x : ℝ))).1
  have he : ((localStrip true (rho_protected true) (t, x)).1 : ℝ) =
      (localCoordinates true (longitudinal true t, (x : ℝ), 0)).1 := rfl
  rw [he, h]
  change (BoundaryPeriodicLocal.negativeBaseMap (longitudinal true t, (x : ℝ))).1 ≤ _
  unfold BoundaryPeriodicLocal.negativeBaseMap BoundaryLocalFlowbox.graph
  rw [longitudinal_eq]
  unfold sigA leftParameter rightParameter
  simp only [↓reduceIte]
  set v := Real.pi / 2 - gap + (t : ℝ) * (3 * Real.pi / 2 + gap - (Real.pi / 2 - gap)) + (x : ℝ) / 2 with hv
  rcases le_total v (Real.pi / 2) with h1 | h1
  · rw [max_eq_right (by linarith : v - Real.pi / 2 ≤ 0), max_eq_right (by linarith : v - 3 * Real.pi / 2 ≤ 0)]
    apply le_max_of_le_left; linarith
  · rcases le_total v (3 * Real.pi / 2) with h2 | h2
    · rw [max_eq_left (by linarith : 0 ≤ v - Real.pi / 2), max_eq_right (by linarith : v - 3 * Real.pi / 2 ≤ 0)]
      apply le_max_of_le_right; linarith
    · rw [max_eq_left (by linarith : 0 ≤ v - Real.pi / 2), max_eq_left (by linarith : 0 ≤ v - 3 * Real.pi / 2)]
      apply le_max_of_le_right; linarith

/-! ### Kept Hopf annulus points -/

theorem two_ellH_mem (a : Icc (-gap) gap) : 2 * ellH s a ∈ unitInterval := by
  have h1 := a.2.1; have h2 := a.2.2; have hg := gap_pos; have hp := Real.pi_pos
  unfold ellH
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · have : (a : ℝ) / gap ≤ 1 := (div_le_one hg).mpr h2
      linarith
    · have : -1 ≤ (a : ℝ) / gap := by rw [le_div_iff₀ hg]; linarith
      linarith
  · simp only [↓reduceIte]
    constructor
    · apply mul_nonneg (by norm_num); apply div_nonneg (by linarith); positivity
    · rw [show 2 * ((gap - (a : ℝ)) / (2 * (Real.pi + 2 * gap))) = (gap - a) / (Real.pi + 2 * gap) by
        field_simp]
      rw [div_le_one (by positivity)]; linarith

/-- **A Hopf annulus point is kept iff its meridian angle avoids the open strip arc**: at every height for `s = false`,
at heights `≥ ρ` for `s = true`. -/
theorem annulus_kept_iff (a : Annulus) (ha : s = true → rho s ≤ (a.1 : ℝ)) :
    annulusPage s a ∈ keptPage s ↔ ¬ ∃ u : ℝ, |u| < rho s ∧ a.2 = Circle.exp (Real.pi / 2 + u / 2) := by
  rw [mem_keptPage_iff]
  change ¬ (annulusInclusion s a ∈ range (GeneratorCompression.openTube s (rho_protected s))) ↔ _
  rw [annulus_mem_openTube_iff s (rho_protected s) (rho_le_ribbon s) a]
  have hr := rho_pos s
  constructor
  · rintro hno ⟨u, hu, hau⟩
    apply hno
    let t : unitInterval := ⟨2 * ellH s a.1, two_ellH_mem s a.1⟩
    have ht : sigA s t = a.1 := sigA_two_ellH s a.1
    have hb : s = true → u / 2 ≤ sigA s t := by
      intro hs; rw [ht]; have := ha hs; have := (abs_lt.mp hu).2; linarith
    have hc := localStrip_coords s t ⟨u, mem_closedBall_rho s hu.le⟩ hb
    exact ⟨(t, ⟨u, mem_closedBall_rho s hu.le⟩), hu, Prod.ext (Subtype.ext (hc.1.trans ht)) (hc.2.trans hau.symm)⟩
  · rintro hno ⟨q, hq, hqa⟩
    apply hno
    refine ⟨q.2, hq, ?_⟩
    have hb : s = true → (q.2 : ℝ) / 2 ≤ sigA s q.1 := by
      intro hs
      subst hs
      by_contra hlt
      have hlt' := not_le.mp hlt
      have h1 := localStrip_sigma_true q.1 q.2
      rw [max_eq_right hlt'.le, hqa] at h1
      have := ha rfl
      have := (abs_lt.mp hq).2
      linarith
    have hc := localStrip_coords s q.1 q.2 hb
    rw [← hqa]; exact hc.2

/-! ### Angles of the kept meridian arc -/

/-- A kept meridian phase has an angle in the kept arc `[π/2 + ρ/2, 5π/2 - ρ/2]`. -/
theorem exists_kept_angle (c : Circle)
    (hc : ¬ ∃ u : ℝ, |u| < rho s ∧ c = Circle.exp (Real.pi / 2 + u / 2)) :
    ∃ α ∈ Icc (Real.pi / 2 + rho s / 2) (5 * Real.pi / 2 - rho s / 2), c = Circle.exp α := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨β, rfl⟩ := Circle.exp_surjective c
  set a := Real.pi / 2 - rho s / 2 with ha
  set α := toIcoMod hp a β with hα
  have hmem := toIcoMod_mem_Ico hp a β
  have hexp : Circle.exp β = Circle.exp α := by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, β = α + n • (2 * Real.pi) := by
      refine ⟨toIcoDiv hp a β, ?_⟩
      rw [hα, toIcoMod]; abel
    rw [hn, zsmul_eq_mul, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hr := rho_pos s
  have hrpi := rho_lt_pi_chart s
  by_cases h1 : α = a
  · refine ⟨α + 2 * Real.pi, ⟨by rw [h1, ha]; linarith, by rw [h1, ha]; linarith⟩, ?_⟩
    rw [hexp, Circle.exp_add_two_pi]
  · by_cases h2 : α < Real.pi / 2 + rho s / 2
    · exfalso
      apply hc
      refine ⟨2 * (α - Real.pi / 2), ?_, ?_⟩
      · rw [abs_lt]; constructor
        · have := lt_of_le_of_ne hmem.1 (Ne.symm h1); rw [ha] at this; linarith
        · linarith
      · rw [hexp]; congr 1; ring
    · refine ⟨α, ⟨not_lt.mp h2, ?_⟩, hexp⟩
      have := hmem.2; rw [ha] at this; linarith

theorem kHinv_surj {α : ℝ} (h : α ∈ Icc (Real.pi / 2 + rho s / 2) (5 * Real.pi / 2 - rho s / 2)) :
    ∃ X ∈ Icc (-1 / 4 : ℝ) (1 / 4), kHinv s X = α := by
  have hc : ContinuousOn (kHinv s) (Icc (-1 / 4 : ℝ) (1 / 4)) := (continuous_kHinv s).continuousOn
  have := intermediate_value_Icc (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4) hc
  rw [kHinv_left, kHinv_right] at this
  exact this h

/-- A kept-arc angle is not on the open strip arc. -/
theorem kept_angle_not_strip {X : ℝ} (hX : X ∈ Icc (-1 / 4 : ℝ) (1 / 4)) :
    ¬ ∃ u : ℝ, |u| < rho s ∧ Circle.exp (kHinv s X) = Circle.exp (Real.pi / 2 + u / 2) := by
  rintro ⟨u, hu, he⟩
  have hk := kHinv_mem s hX
  have hr := rho_pos s
  have hrpi := rho_lt_pi_chart s
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp he
  have hu' := abs_lt.mp hu
  have h1 : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by nlinarith [hk.1, hk.2]
  have h2 : 0 < (n : ℝ) * (2 * Real.pi) := by nlinarith [hk.1, hk.2]
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn1 : (n : ℝ) < 1 := by nlinarith
  have hn0 : (0 : ℝ) < n := by nlinarith
  have : n < 1 := by exact_mod_cast hn1
  have : 0 < n := by exact_mod_cast hn0
  omega

/-! ### What the pasting needs from the Hopf part -/

/-- The Hopf rectangle of the torus model. -/
def Hrect : Set ℂ := {w | -1 / 4 ≤ w.re ∧ w.re ≤ 1 / 4 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2}

/-- The kept Hopf page points. -/
def keptHopf : Set (Page s) := {p | p ∈ keptPage s ∧ ∃ a : Annulus, p = annulusPage s a}

/-- **The Hopf part of the chart**, with the data the pasting with the outside chart needs. -/
structure HRegion where
  f : ℂ → Page s
  cont : ContinuousOn f Hrect
  inj : InjOn f Hrect
  image : f '' Hrect = keptHopf s
  top : ∀ {X : ℝ}, -1 / 4 ≤ X → X ≤ 1 / 4 →
    f ⟨X, 0⟩ = annulusPage s (GeneratorAnnulusCut.portSigma false, Circle.exp (kHinv s X))
  bot : ∀ {X : ℝ}, -1 / 4 ≤ X → X ≤ 1 / 4 →
    f ⟨X, 1 / 2⟩ = annulusPage s (GeneratorAnnulusCut.portSigma true, Circle.exp (kHinv s X + botShift s))
  right : ∀ {Y : ℝ}, 0 ≤ Y → Y ≤ 1 / 2 → f ⟨1 / 4, Y⟩ = pageChart s (((Y : ℝ) : loopCircle), leftEdge s)
  left : ∀ {Y : ℝ}, 0 ≤ Y → Y ≤ 1 / 2 → f ⟨-1 / 4, Y⟩ = pageChart s (((Y : ℝ) : loopCircle), rightEdge s)
  port_edge : ∀ w ∈ Hrect, ((f w : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) ∈
    range (GlobalSelfPlumbing.outsideInclusion s) → w.im = 0 ∨ w.im = 1 / 2

/-! ### The positive sign: the explicit Hopf chart is the whole Hopf region -/

theorem validY_false {Y : ℝ} (h0 : 0 ≤ Y) (h1 : Y ≤ 1 / 2) : validY false Y := by
  have hg := gap_pos
  unfold validY sigA; simp only [Bool.false_eq_true, ↓reduceIte]
  constructor <;> nlinarith

theorem sigY_false {Y : ℝ} (h0 : 0 ≤ Y) (h1 : Y ≤ 1 / 2) :
    ((sigY false Y : Icc (-gap) gap) : ℝ) = gap * (1 - 2 * (2 * Y)) := by
  rw [sigY_val false (validY_false h0 h1)]; unfold sigA; simp

/-- The explicit Hopf chart, read on the complex torus model. -/
def hFalse (w : ℂ) : Page false := hChartInv false (w.re, w.im)

theorem hFalse_image : hFalse '' Hrect = keptHopf false := by
  ext p; constructor
  · rintro ⟨w, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨?_, _, rfl⟩
    exact (annulus_kept_iff false _ (fun h => absurd h Bool.false_ne_true)).mpr
      (kept_angle_not_strip false ⟨h1, h2⟩)
  · rintro ⟨hk, a, rfl⟩
    have hk' := (annulus_kept_iff false a (fun h => absurd h Bool.false_ne_true)).mp hk
    obtain ⟨α, hα, hαe⟩ := exists_kept_angle false a.2 hk'
    obtain ⟨X, hX, hXe⟩ := kHinv_surj false hα
    have hY := two_ellH_mem false a.1
    refine ⟨⟨X, ellH false a.1⟩, ⟨hX.1, hX.2, by linarith [hY.1], by linarith [hY.2]⟩, ?_⟩
    unfold hFalse hChartInv
    congr 1
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ((sigY false (ellH false a.1) : Icc (-gap) gap) : ℝ) = a.1
      rw [sigY_val false (by rw [sigA_two_ellH]; exact a.1.2), sigA_two_ellH]
    · show Circle.exp (kHinv false X) = a.2
      rw [hXe, hαe]

/-- **`hRegFalse`: the explicit Hopf chart is the Hopf region of the positive sign.** -/
def hRegFalse : HRegion false where
  f := hFalse
  cont := ((continuous_hChartInv false).comp (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn
  inj := by
    intro w hw w' hw' h
    have := hChartInv_injOn false (p := (w.re, w.im)) (q := (w'.re, w'.im)) ⟨hw.1, hw.2.1⟩ ⟨hw'.1, hw'.2.1⟩
      (validY_false hw.2.2.1 hw.2.2.2) (validY_false hw'.2.2.1 hw'.2.2.2) h
    exact Complex.ext (congrArg Prod.fst this) (congrArg Prod.snd this)
  image := hFalse_image
  top := by
    intro X _ _
    unfold hFalse hChartInv
    congr 2
    apply Subtype.ext
    show ((sigY false 0 : Icc (-gap) gap) : ℝ) = gap
    rw [sigY_false le_rfl (by norm_num)]; ring
  bot := by
    intro X _ _
    unfold hFalse hChartInv botShift
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    congr 2
    apply Subtype.ext
    show ((sigY false (1 / 2) : Icc (-gap) gap) : ℝ) = -gap
    rw [sigY_false (by norm_num) le_rfl]; ring
  right := by
    intro Y h0 h1
    exact hChartInv_left_edge false h0 h1 (validY_false h0 h1) (fun h => absurd h Bool.false_ne_true)
  left := by
    intro Y h0 h1
    exact hChartInv_right_edge false h0 h1 (validY_false h0 h1) (fun h => absurd h Bool.false_ne_true)
  port_edge := by
    intro w hw hout
    have hcase := GeneratorOutsideCutSource.annulus_in_outside_end false _ hout
    have hs := sigY_false hw.2.2.1 hw.2.2.2
    have hg := gap_pos
    change ((sigY false w.im : Icc (-gap) gap) : ℝ) = gap ∨ ((sigY false w.im : Icc (-gap) gap) : ℝ) = -gap at hcase
    rw [hs] at hcase
    rcases hcase with h | h
    · left
      have : gap * (4 * w.im) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith
    · right
      have : gap * (4 * w.im - 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith

end Poincare4D.ActualBoundaryPsi
