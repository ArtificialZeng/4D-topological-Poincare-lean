import B2CZeroOneLiteralHeight
import B2SNativeBirthHeight
noncomputable section
set_option autoImplicit false
open Set Metric Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
namespace Poincare4D.B2S.ZeroOne
open Poincare4D.B2S
private theorem LiteralSupportedHeight.axis_mem_support {V : Set E5} (L : LiteralSupportedHeight V) {t : ℝ}
    (ht : t ∈ Icc (-L.r) L.r) : axis t ∈ L.K := by
  obtain ⟨O, _, hO, hb⟩ := L.core
  by_contra h
  have hzero : L.bump (axis t) = 0 := L.support h
  have hone : L.bump (axis t) = 1 := hb (hO (mem_image_of_mem axis ht))
  exact zero_ne_one (hzero.symm.trans hone)
private theorem LiteralSupportedHeight.axis_height {V : Set E5} (L : LiteralSupportedHeight V) {t : ℝ}
    (ht : t ∈ Icc (-L.r) L.r) : L.h (axis t) = t^3 - 3 * L.r^2 * t := by
  obtain ⟨O, _, hO, hb⟩ := L.core
  have hone : L.bump (axis t) = 1 := hb (hO (mem_image_of_mem axis ht))
  rw [L.formula, hone, one_mul]
  norm_num [birth, axis]
/-- On the small ball the two terms of the given convex blend have controlled size. -/
private theorem LiteralSupportedHeight.height_bound {δ : ℝ} (L : LiteralSupportedHeight (ball (0 : E5) δ))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x : E5} (hx : x ∈ ball (0 : E5) δ) :
    |L.h x| ≤ 8 * δ := by
  have hx' : ‖x‖ < δ := by simpa only [mem_ball, dist_zero_right] using hx
  have hcoord (i : Fin 5) : |x i| ≤ δ :=
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans hx'.le
  have haxis : ‖axis L.r‖ < δ := by
    simpa only [mem_ball, dist_zero_right] using
      L.inside (L.axis_mem_support ⟨by linarith [L.positive], le_rfl⟩)
  have hr : L.r ≤ δ := by
    have h := norm_le_pi_norm (axis L.r) (0 : Fin 5)
    simpa [axis, Real.norm_eq_abs, abs_of_pos L.positive] using h.trans haxis.le
  have hsquare (i : Fin 5) : (x i)^2 ≤ δ := by
    calc
      (x i)^2 = |x i| * |x i| := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]; ring
      _ ≤ 1 * δ := mul_le_mul ((hcoord i).trans hδ1) (hcoord i) (abs_nonneg _) zero_le_one
      _ = δ := one_mul _
  have hcubic : |x 0 ^ 3| ≤ δ := by
    rw [pow_succ, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      x 0 ^ 2 * |x 0| ≤ δ * 1 :=
        mul_le_mul (hsquare 0) ((hcoord 0).trans hδ1) (abs_nonneg _) hδ.le
      _ = δ := mul_one _
  have hrsq : L.r^2 ≤ δ := by
    simpa only [pow_two, one_mul] using mul_le_mul (hr.trans hδ1) hr L.positive.le zero_le_one
  have hlinear : |3 * L.r^2 * x 0| ≤ 3 * δ := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * L.r^2)]
    calc
      3 * L.r^2 * |x 0| ≤ 3 * δ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrsq (by norm_num)) ((hcoord 0).trans hδ1)
          (abs_nonneg _) (by positivity)
      _ = 3 * δ := mul_one _
  have hb : |birth (3 * L.r^2) x| ≤ 8 * δ := by
    rw [abs_le, birth]
    obtain ⟨hc₁, hc₂⟩ := abs_le.mp hcubic
    obtain ⟨hl₁, hl₂⟩ := abs_le.mp hlinear
    constructor <;> linarith [hsquare 1, hsquare 2, hsquare 3, hsquare 4,
      sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]
  have hbump := L.bump_range x
  have hβ : 0 ≤ L.bump x := hbump.1
  have hβ' : 0 ≤ 1 - L.bump x := sub_nonneg.mpr hbump.2
  rw [L.formula, show x 0 + L.bump x * (birth (3 * L.r^2) x - x 0) =
    (1 - L.bump x) * x 0 + L.bump x * birth (3 * L.r^2) x by ring]
  calc
    _ ≤ |(1 - L.bump x) * x 0| + |L.bump x * birth (3 * L.r^2) x| := abs_add_le _ _
    _ = (1 - L.bump x) * |x 0| + L.bump x * |birth (3 * L.r^2) x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hβ', abs_of_nonneg hβ]
    _ ≤ (1 - L.bump x) * (8 * δ) + L.bump x * (8 * δ) :=
      add_le_add (mul_le_mul_of_nonneg_left ((hcoord 0).trans (by linarith)) hβ')
        (mul_le_mul_of_nonneg_left hb hβ)
    _ = 8 * δ := by ring
section Native
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} {D : BoundaryData Z}
/-- The born height, with the actual local birth and its physical chart retained. -/
structure NativeBirthHeight (S : MorseState D)
    (e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞) (a h₀ b : ℝ) where
  δ : ℝ
  δ_pos : 0 < δ
  ball_source : ball (0 : E5) δ ⊆ e.source
  ball_inside : e '' ball (0 : E5) δ ⊆ interior Z.carrier \ closure D.N
  ball_regular : Disjoint (e '' ball (0 : E5) δ) (Crit S)
  localBirth : LiteralSupportedHeight (ball (0 : E5) δ)
  f : W U → ℝ
  smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f
  on_chart : ∀ y ∈ ball (0 : E5) δ, f (e y) = h₀ + localBirth.h y
  germ_off : ∀ x ∉ e '' localBirth.K, f =ᶠ[𝓝 x] S.f
  fixed : EqOn f D.base D.N
  support : InteriorSupport Z D (e '' localBirth.K)
  support_from_base : ∃ K, InteriorSupport Z D K ∧ EqOn f D.base Kᶜ
  old_band : ∀ y ∈ ball (0 : E5) δ, S.f (e y) ∈ Ioo a b
  new_band : ∀ y ∈ ball (0 : E5) δ, f (e y) ∈ Ioo a b
  band_preimage : f ⁻¹' Icc a b = S.f ⁻¹' Icc a b
  range : ∀ x ∈ Z.carrier, f x ∈ Icc 0 1
  low_in_support : e (axis localBirth.r) ∈ e '' localBirth.K
  high_in_support : e (axis (-localBirth.r)) ∈ e '' localBirth.K
  low_value : f (e (axis localBirth.r)) = h₀ - 2 * localBirth.r^3
  high_value : f (e (axis (-localBirth.r))) = h₀ + 2 * localBirth.r^3
  distinct : e (axis localBirth.r) ≠ e (axis (-localBirth.r))
  critical_exact : {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel f x} =
    Crit S ∪ {e (axis localBirth.r), e (axis (-localBirth.r))}
  nondegenerate : ∀ x ∈ Z.carrier, IsCriticalPointAt nativeModel f x →
    IsNondegenerateCriticalPointAt nativeModel f x
  low_index : morseIndex nativeModel f (e (axis localBirth.r)) = 0
  high_index : morseIndex nativeModel f (e (axis (-localBirth.r))) = 1
  old_index : ∀ x ∈ Crit S, morseIndex nativeModel f x = Index S x
/-- Insert the literal B2S4 height into the original regular band in a chosen
native height-product chart. The proof retains both the chart and the birth. -/
theorem exists_native_birth_height (S : MorseState D)
    (e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞)
    (hzero : (0 : E5) ∈ e.source) (hwhere : e 0 ∈ interior Z.carrier \ closure D.N)
    (hregular : ¬ IsCriticalPointAt nativeModel S.f (e 0))
    {a h₀ b : ℝ} (ha : 0 ≤ a) (hah : a < h₀) (hhb : h₀ < b) (hb : b ≤ 1)
    (hheight : ∀ y ∈ e.source, S.f (e y) = h₀ + y 0) :
    Nonempty (NativeBirthHeight S e a h₀ b) := by
  classical
  let good := (interior Z.carrier \ closure D.N) \ Crit S
  have hgood : IsOpen good := (isOpen_interior.sdiff isClosed_closure).sdiff S.critical.isClosed
  have h0good : e 0 ∈ good := ⟨hwhere, fun h => hregular h.2⟩
  have hopen : IsOpen (e.source ∩ e ⁻¹' good) :=
    e.toOpenPartialHomeomorph.isOpen_inter_preimage hgood
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hopen 0 ⟨hzero, h0good⟩
  let δ := min η (min 1 (min (h₀ - a) (b - h₀) / 16))
  have hδ : 0 < δ := lt_min hη (lt_min zero_lt_one
    (div_pos (lt_min (sub_pos.mpr hah) (sub_pos.mpr hhb)) (by norm_num)))
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hmargin : 8 * δ < h₀ - a ∧ 8 * δ < b - h₀ := by
    have hd := (min_le_right η _).trans (min_le_right (1 : ℝ) (min (h₀ - a) (b - h₀) / 16))
    have hm := min_le_left (h₀-a) (b-h₀)
    have hm' := min_le_right (h₀-a) (b-h₀)
    have hdiv : 16 * δ ≤ min (h₀-a) (b-h₀) := by linarith
    exact ⟨by linarith, by linarith⟩
  let V := ball (0 : E5) δ
  have hv : V ⊆ e.source ∩ e ⁻¹' good := (ball_subset_ball (min_le_left _ _)).trans hball
  have hs : V ⊆ e.source := hv.trans inter_subset_left
  let Ω := e '' V
  have hΩ : IsOpen Ω := e.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball hs
  have hΩt : Ω ⊆ e.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_source (hs hy)
  have hΩgood : Ω ⊆ good := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hv hy).2
  have hΩc : Ω ⊆ Z.carrier := fun _ hx => interior_subset (hΩgood hx).1.1
  obtain ⟨L⟩ := literal_supported_height V isOpen_ball (mem_ball_self hδ)
  let K := e '' L.K
  have hK : IsCompact K := L.compact.image_of_continuousOn
    (e.contMDiffOn.continuousOn.mono (L.inside.trans hs))
  have hKΩ : K ⊆ Ω := image_mono L.inside
  have hKgood : K ⊆ interior Z.carrier \ D.N :=
    fun x hx => ⟨(hΩgood (hKΩ hx)).1.1, fun hn => (hΩgood (hKΩ hx)).1.2 (subset_closure hn)⟩
  let g : W U → ℝ := Ω.piecewise (fun x => L.h (e.symm x) + h₀) S.f
  have hread (y : E5) (hy : y ∈ V) : g (e y) = L.h y + h₀ := by
    calc
      g (e y) = L.h (e.symm (e y)) + h₀ := piecewise_eq_of_mem Ω _ _ (mem_image_of_mem e hy)
      _ = L.h y + h₀ := congrArg (fun z : E5 => L.h z + h₀) (e.left_inv (hs hy))
  have hoff : EqOn g S.f Kᶜ := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨y, hy, rfl⟩ := hxΩ
      rw [hread y hy, L.outside (show y ∉ L.K from fun h => hx (mem_image_of_mem e h)),
        hheight y (hs hy), add_comm]
    · exact piecewise_eq_of_notMem Ω _ _ hxΩ
  have hgerm (x : W U) (hx : x ∉ K) : g =ᶠ[𝓝 x] S.f :=
    Filter.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) hoff
  have hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g := by
    intro x
    by_cases hx : x ∈ Ω
    · have hlocal := (L.smooth.contMDiff.contMDiffAt.comp x
          (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds (hΩt hx)))).add
          (contMDiffAt_const (c := h₀))
      apply hlocal.congr_of_eventuallyEq
      filter_upwards [hΩ.mem_nhds hx] with z hz
      exact piecewise_eq_of_mem Ω _ _ hz
    · exact (S.smooth x).congr_of_eventuallyEq (hgerm x (fun h => hx (hKΩ h)))
  have holdband (y : E5) (hy : y ∈ V) : S.f (e y) ∈ Ioo a b := by
    have hyn : ‖y‖ < δ := by simpa only [V, mem_ball, dist_zero_right] using hy
    have hy0 : |y 0| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y 0
    rw [hheight y (hs hy)]
    obtain ⟨hl, hu⟩ := abs_le.mp hy0
    exact ⟨by linarith [hmargin.1], by linarith [hmargin.2]⟩
  have hnewband (y : E5) (hy : y ∈ V) : g (e y) ∈ Ioo a b := by
    obtain ⟨hl, hu⟩ := abs_le.mp (L.height_bound hδ hδ1 hy)
    rw [hread y hy]
    exact ⟨by linarith [hmargin.1], by linarith [hmargin.2]⟩
  have hpK : axis L.r ∈ L.K := L.axis_mem_support ⟨by linarith [L.positive], le_rfl⟩
  have hqK : axis (-L.r) ∈ L.K := L.axis_mem_support ⟨le_rfl, by linarith [L.positive]⟩
  have hpV := L.inside hpK
  have hqV := L.inside hqK
  have heq (y : E5) (hy : y ∈ V) :
      g ∘ e =ᶠ[𝓝 y] (fun z => L.h z + h₀) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hread
  have hcrit (y : E5) (hy : y ∈ V) :
      IsCriticalPointAt nativeModel g (e y) ↔ fderiv ℝ L.h y = 0 := by
    rw [(nativeBirthChart_critical_data e hg (hs hy)).1, (heq y hy).fderiv_eq, fderiv_add_const]
  have hnew (y : E5) (hy : y ∈ V) (hc : fderiv ℝ L.h y = 0) :
      IsNondegenerateCriticalPointAt nativeModel g (e y) ∧
      morseIndex nativeModel g (e y) = morseIndex 𝓘(ℝ,E5) L.h y := by
    have ht := (nativeBirthChart_critical_data e hg (hs hy)).2 ((hcrit y hy).2 hc)
    refine ⟨ht.1.mpr ?_, ht.2.trans ?_⟩
    · exact (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds (heq y hy)).mpr
        ((DistinctValues.isNondegenerateCriticalPointAt_add_const_iff L.smooth.contMDiff h₀ y).mpr
          (L.nondegenerate hc))
    · exact (MonotoneShift.morseIndex_congr_nhds (heq y hy)).trans
        (DistinctValues.morseIndex_add_const L.h h₀ y)
  have hpData := hnew _ hpV ((L.critical_exact _).2 (Or.inl rfl))
  have hqData := hnew _ hqV ((L.critical_exact _).2 (Or.inr rfl))
  have hpImg : e (axis L.r) ∈ K := mem_image_of_mem e hpK
  have hqImg : e (axis (-L.r)) ∈ K := mem_image_of_mem e hqK
  have hdisj : Disjoint Ω (Crit S) :=
    Set.disjoint_left.mpr fun _ hx hc => (hΩgood hx).2 hc
  refine ⟨{
    δ := δ
    δ_pos := hδ
    ball_source := hs
    ball_inside := fun _ hx => (hΩgood hx).1
    ball_regular := hdisj
    localBirth := L
    f := g
    smooth := hg
    on_chart := fun y hy => (hread y hy).trans (add_comm _ _)
    germ_off := hgerm
    fixed := fun x hx => (hoff (fun hk => (hKgood hk).2 hx)).trans (S.fixed hx)
    support := ⟨hK, hKgood⟩
    support_from_base := ?_
    old_band := holdband
    new_band := hnewband
    band_preimage := ?_
    range := ?_
    low_in_support := hpImg
    high_in_support := hqImg
    low_value := ?_
    high_value := ?_
    distinct := ?_
    critical_exact := ?_
    nondegenerate := ?_
    low_index := hpData.2.trans L.index_zero
    high_index := hqData.2.trans L.index_one
    old_index := ?_ }⟩
  · obtain ⟨K₀, hK₀, hbase⟩ := S.support
    refine ⟨K ∪ K₀, ⟨hK.union hK₀.1, union_subset hKgood hK₀.2⟩, ?_⟩
    intro x hx
    exact (hoff (fun hk => hx (Or.inl hk))).trans (hbase (fun hk => hx (Or.inr hk)))
  · ext x
    change g x ∈ Icc a b ↔ S.f x ∈ Icc a b
    by_cases h : x ∈ Ω
    · obtain ⟨y, hy, rfl⟩ := h
      exact iff_of_true (Ioo_subset_Icc_self (hnewband y hy)) (Ioo_subset_Icc_self (holdband y hy))
    · rw [hoff (show x ∉ K from fun hk => h (hKΩ hk))]
  · intro x hx
    by_cases h : x ∈ Ω
    · obtain ⟨y, hy, rfl⟩ := h
      exact ⟨ha.trans (hnewband y hy).1.le, (hnewband y hy).2.le.trans hb⟩
    · rw [hoff (show x ∉ K from fun hk => h (hKΩ hk))]
      exact S.range x hx
  · rw [hread _ hpV, L.axis_height ⟨by linarith [L.positive], le_rfl⟩]
    ring
  · rw [hread _ hqV, L.axis_height ⟨le_rfl, by linarith [L.positive]⟩]
    ring
  · intro h
    have he := e.injOn (hs hpV) (hs hqV) h
    have ha₀ : L.r = -L.r := by simpa [axis] using congrFun he (0 : Fin 5)
    linarith [L.positive]
  · ext x
    change (x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel g x) ↔
      x ∈ Crit S ∨ x = e (axis L.r) ∨ x = e (axis (-L.r))
    by_cases hx : x ∈ Ω
    · obtain ⟨y, hy, rfl⟩ := hx
      have hyΩ : e y ∈ Ω := mem_image_of_mem e hy
      rw [and_iff_right (hΩc hyΩ), hcrit y hy, L.critical_exact,
        or_iff_right (Set.disjoint_left.mp hdisj hyΩ)]
      exact or_congr
        ⟨congrArg e, e.injOn (hs hy) (hs hpV)⟩
        ⟨congrArg e, e.injOn (hs hy) (hs hqV)⟩
    · have hxK : x ∉ K := fun h => hx (hKΩ h)
      have hp : x ≠ e (axis L.r) := fun h => hxK (h ▸ hpImg)
      have hq : x ≠ e (axis (-L.r)) := fun h => hxK (h ▸ hqImg)
      rw [MonotoneShift.isCriticalPointAt_congr_nhds (hgerm x hxK)]
      simp only [hp, hq, or_false]
      rfl
  · intro x hx hc
    by_cases hy : x ∈ Ω
    · obtain ⟨y, hy, rfl⟩ := hy
      exact (hnew y hy ((hcrit y hy).1 hc)).1
    · have heq' := hgerm x (fun hk => hy (hKΩ hk))
      exact (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds heq').mpr
        (S.nondegenerate x hx ((MonotoneShift.isCriticalPointAt_congr_nhds heq').mp hc))
  · intro x hx
    exact MonotoneShift.morseIndex_congr_nhds
      (hgerm x (fun hk => Set.disjoint_left.mp hdisj (hKΩ hk) hx))
end Native
end Poincare4D.B2S.ZeroOne
