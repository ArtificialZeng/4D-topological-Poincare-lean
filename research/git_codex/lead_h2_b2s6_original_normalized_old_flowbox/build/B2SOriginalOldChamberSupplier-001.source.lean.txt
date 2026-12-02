import B2SOriginalOldFlowbox

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IE" => 𝓘(ℝ,E5)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : W U}

private def enlargeLocalBirth {V Ω : Set E5} (L : LocalBirth V) (h : V ⊆ Ω) :
    LocalBirth Ω := { L with inside := L.inside.trans h }

private theorem axis_mem_ball_of_pos {u R : ℝ} (hu : 0 < u) (h : u < R) :
    axis u ∈ ball (0 : E5) R := by
  rw [mem_ball,dist_zero_right,pi_norm_lt_iff (hu.trans h)]
  intro j
  by_cases hj : j = 0
  · subst j
    simpa [axis,Real.norm_eq_abs,abs_of_pos hu] using h
  · simp [axis,hj,hu.trans h]

private theorem coordinate_abs_lt {R : ℝ} {y : E5} (hy : y ∈ ball (0:E5) R)
    (j : Fin 5) : |y j| < R := by
  rw [mem_ball,dist_zero_right] at hy
  exact (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y j : |y j| ≤ ‖y‖).trans_lt hy

/-- Keep the same actual birth and height from the smaller band, while
recording their equations on a larger cleared ball of the same chart. -/
private def widenNativeBirth (Q : OriginalOldFlowbox S p) {a a' b' b R : ℝ}
    (B : NativeBirthHeight S Q.chart a' (S.f p) b') (hR : 0 < R)
    (hsrc : ball (0:E5) R ⊆ Q.chart.source)
    (hreg : Disjoint (Q.chart '' ball (0:E5) R) (Crit S))
    (hδ : B.δ ≤ R) (haa : a ≤ a') (hbb : b' ≤ b)
    (hold : ∀ y ∈ ball (0:E5) R, S.f (Q.chart y) ∈ Ioo a b) :
    NativeBirthHeight S Q.chart a (S.f p) b := by
  let e := Q.chart
  have hPhysical (x : W U) (hx : x ∈ e '' ball (0:E5) R) :
      x ∈ interior Z.carrier \ closure D.N := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact (Q.motion.region_in (Q.target_in (e.map_source (hsrc hy)))).2.1.1
  have hOff (y : E5) (hy : y ∈ ball (0:E5) R) (hsmall : y ∉ ball (0:E5) B.δ) :
      B.f (e y) = S.f (e y) := by
    apply (B.germ_off _ ?_).eq_of_nhds
    rintro ⟨w,hw,hwy⟩
    have hwy' : w = y := e.injOn (B.ball_source (B.localBirth.inside hw)) (hsrc hy) hwy
    exact hsmall (hwy' ▸ B.localBirth.inside hw)
  have hnew (y : E5) (hy : y ∈ ball (0:E5) R) : B.f (e y) ∈ Ioo a b := by
    by_cases hs : y ∈ ball (0:E5) B.δ
    · exact ⟨haa.trans_lt (B.new_band y hs).1, (B.new_band y hs).2.trans_le hbb⟩
    · rw [hOff y hy hs]
      exact hold y hy
  refine {
    δ := R
    δ_pos := hR
    ball_source := hsrc
    ball_inside := hPhysical
    ball_regular := hreg
    localBirth := enlargeLocalBirth B.localBirth (ball_subset_ball hδ)
    f := B.f
    smooth := B.smooth
    on_chart := ?_
    germ_off := B.germ_off
    fixed := B.fixed
    support := B.support
    support_from_base := B.support_from_base
    old_band := hold
    new_band := hnew
    band_preimage := ?_
    range := B.range
    low_in_support := B.low_in_support
    high_in_support := B.high_in_support
    low_value := B.low_value
    high_value := B.high_value
    distinct := B.distinct
    critical_exact := B.critical_exact
    nondegenerate := B.nondegenerate
    low_index := B.low_index
    high_index := B.high_index
    old_index := B.old_index }
  · intro y hy
    change B.f (e y) = S.f p + B.localBirth.h y
    by_cases hs : y ∈ ball (0:E5) B.δ
    · exact B.on_chart y hs
    · rw [hOff y hy hs,Q.height y (hsrc hy), B.localBirth.outside (fun h => hs (B.localBirth.inside h))]
  · ext x
    change B.f x ∈ Icc a b ↔ S.f x ∈ Icc a b
    by_cases hx : x ∈ e '' ball (0:E5) R
    · obtain ⟨y,hy,rfl⟩ := hx
      exact iff_of_true (Ioo_subset_Icc_self (hnew y hy)) (Ioo_subset_Icc_self (hold y hy))
    · rw [(B.germ_off x (fun h => hx (image_mono (B.localBirth.inside.trans (ball_subset_ball hδ)) h))).eq_of_nhds]

/-- Select the birth on the already constructed old flowbox. A smaller
height band controls the birth support, and a still smaller field region
than the chamber gives the two strict chamber clearances. -/
theorem OriginalOldFlowbox.exists_birth_chamber (Q : OriginalOldFlowbox S p)
    (hpreg : ¬ IsCriticalPointAt nativeModel S.f p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : S.f p ∈ Ioo a b) (hb : b ≤ 1) :
    ∃ (R : ℝ) (B : NativeBirthHeight S Q.chart a (S.f p) b),
      0 < R ∧ B.δ = R ∧
      ∃ F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4)),
        NativeBornOldChamber F (-R/2) (R/2) (R/2) := by
  let h₀ := S.f p
  let e := Q.chart
  let good := e.source ∩ e ⁻¹' (Crit S)ᶜ
  have hgood : IsOpen good :=
    e.toOpenPartialHomeomorph.isOpen_inter_preimage S.critical.isClosed.isOpen_compl
  have h0 : (0:E5) ∈ good := ⟨Q.source_zero,by
    change e 0 ∉ Crit S
    rw [Q.center]
    exact fun h => hpreg h.2⟩
  obtain ⟨η,hη,hηgood⟩ := Metric.isOpen_iff.mp hgood 0 h0
  let R := min η (min (h₀-a) (b-h₀) / 2)
  have hR : 0 < R := lt_min hη (div_pos
    (lt_min (sub_pos.mpr hab.1) (sub_pos.mpr hab.2)) (by norm_num))
  have hRa : R < h₀-a := by
    have h := (min_le_right η (min (h₀-a) (b-h₀) / 2)).trans
      (div_le_div_of_nonneg_right (min_le_left (h₀-a) (b-h₀)) (by norm_num : 0 ≤ (2:ℝ)))
    linarith [hab.1]
  have hRb : R < b-h₀ := by
    have h := (min_le_right η (min (h₀-a) (b-h₀) / 2)).trans
      (div_le_div_of_nonneg_right (min_le_right (h₀-a) (b-h₀)) (by norm_num : 0 ≤ (2:ℝ)))
    linarith [hab.2]
  have hRgood : ball (0:E5) R ⊆ good :=
    (ball_subset_ball (min_le_left _ _)).trans hηgood
  have hsrc : ball (0:E5) R ⊆ e.source := hRgood.trans inter_subset_left
  have hreg : Disjoint (e '' ball (0:E5) R) (Crit S) := by
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ hc
    exact (hRgood hy).2 hc
  have hold (y : E5) (hy : y ∈ ball (0:E5) R) : S.f (e y) ∈ Ioo a b := by
    have hy0 := abs_lt.mp (coordinate_abs_lt hy 0)
    rw [Q.height y (hsrc hy)]
    change a < h₀+y 0 ∧ h₀+y 0 < b
    constructor <;> linarith [hy0.1,hy0.2]
  let l := R/8
  have hl : 0 < l := by dsimp [l]; positivity
  have hlR : l < R := by dsimp [l]; linarith
  have haa : a ≤ h₀-l := by linarith
  have hbb : h₀+l ≤ b := by linarith
  have hclear : e 0 ∈ interior Z.carrier \ closure D.N :=
    (Q.motion.region_in (Q.target_in (e.map_source Q.source_zero))).2.1.1
  have hregular : ¬ IsCriticalPointAt nativeModel S.f (e 0) := by
    rw [Q.center]
    exact hpreg
  obtain ⟨I⟩ := exists_native_birth_height S e Q.source_zero hclear hregular
    (ha.trans haa) (show h₀-l < h₀ by linarith) (show h₀ < h₀+l by linarith) (hbb.trans hb) Q.height
  have hδ : I.δ ≤ l := by
    by_contra! h
    have hy := axis_mem_ball_of_pos hl h
    have hu := (I.old_band (axis l) hy).2
    rw [Q.height _ (I.ball_source hy)] at hu
    simp [h₀,axis] at hu
  let B := widenNativeBirth Q I hR hsrc hreg (hδ.trans hlR.le) haa hbb hold
  have hBδ : B.δ = R := rfl
  let O := e '' ball (0:E5) (R/4)
  have hsmallR : R/4 ≤ R := by linarith
  have hO : IsOpen O :=
    e.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball hsmallR).trans hsrc)
  have hOl : l ≤ R/4 := by dsimp [l]; linarith
  have hK : e '' B.localBirth.K ⊆ O :=
    image_mono (I.localBirth.inside.trans (ball_subset_ball (hδ.trans hOl)))
  have hOB : O ⊆ e '' ball (0:E5) B.δ := by rw [hBδ]; exact image_mono (ball_subset_ball hsmallR)
  obtain ⟨F⟩ := exists_native_birth_field_in B O hO hK hOB
  refine ⟨R,B,hR,hBδ,F,?_⟩
  refine ⟨?_,?_,?_,Q.height,?_⟩
  · intro y hy
    rw [hBδ,mem_ball,dist_zero_right,pi_norm_lt_iff hR]
    intro j
    rw [Real.norm_eq_abs]
    by_cases hj : j = 0
    · subst j
      have hh : |y 0| ≤ R/2 := abs_le.mpr ⟨by linarith [hy.2.1],hy.2.2⟩
      exact hh.trans_lt (by linarith)
    · exact (hy.1 j hj).trans_lt (by linarith)
  · refine F.support_in.trans (image_mono ?_)
    intro y hy
    have hh := abs_lt.mp (coordinate_abs_lt hy 0)
    exact ⟨fun j _ => (coordinate_abs_lt hy j).trans (by linarith),
      by linarith [hh.1],by linarith [hh.2]⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := F.support_in hx
    change h₀ + (-R/2) < I.f (e y)
    by_cases hs : y ∈ ball (0:E5) I.δ
    · have hh := (I.new_band y hs).1
      dsimp [l] at hh
      linarith
    · have hys := hsrc (ball_subset_ball hsmallR hy)
      have hphys : e y ∉ e '' I.localBirth.K := by
        rintro ⟨w,hw,hwy⟩
        have heq : w = y := e.injOn (I.ball_source (I.localBirth.inside hw)) hys hwy
        exact hs (heq ▸ I.localBirth.inside hw)
      rw [(I.germ_off _ hphys).eq_of_nhds,Q.height y hys]
      have hh := (abs_lt.mp (coordinate_abs_lt hy 0)).1
      change h₀ + (-R/2) < h₀+y 0
      linarith
  · intro y hy _
    exact Q.vertical (B.ball_source hy)

/-- At the chosen original point, build the old flowbox before selecting a
new birth and obtain its actual admitted old chamber. -/
theorem exists_originalOldFlowbox_birth_chamber (S : MorseState D) (p : W U)
    (hint : nativeModel.IsInteriorPoint p)
    (hclear : p ∈ (interior Z.carrier \ closure D.N) \ oldMorseChartRegions S)
    (hreg : ¬ IsCriticalPointAt nativeModel S.f p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : S.f p ∈ Ioo a b) (hb : b ≤ 1) :
    ∃ (Q : OriginalOldFlowbox S p) (R : ℝ) (B : NativeBirthHeight S Q.chart a (S.f p) b),
      0 < R ∧ B.δ = R ∧
      ∃ F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4)),
        NativeBornOldChamber F (-R/2) (R/2) (R/2) := by
  obtain ⟨Q⟩ := exists_originalOldFlowbox S p hint hclear hreg
  obtain ⟨R,B,hR,hδ,F,H⟩ := Q.exists_birth_chamber hreg ha hab hb
  exact ⟨Q,R,B,hR,hδ,F,H⟩

end Poincare4D.B2S
