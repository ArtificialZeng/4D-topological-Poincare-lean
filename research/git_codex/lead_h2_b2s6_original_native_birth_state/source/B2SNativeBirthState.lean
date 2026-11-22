import B2SNativeBirthField

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Bundle TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞} {a h₀ b : ℝ}

/-- The actual closed normal-form regions and closed field cores in the old
state. The two radii use the respective norms in the frozen fields. -/
def oldMorseChartRegions (S : MorseState D) : Set (W U) :=
  ⋃ x : Crit S,
    let d := S.chart x.val x.property.1 x.property.2
    d.χ '' {y | morseNorm 5 y ≤ d.R} ∪ d.χ '' closedBall (0 : E5) d.r₀

omit [T2Space P] in
theorem isCompact_oldMorseChartRegions (S : MorseState D) :
    IsCompact (oldMorseChartRegions S) := by
  let : Finite (Crit S) := S.critical.to_subtype
  apply isCompact_iUnion
  intro x
  let d := S.chart x.val x.property.1 x.property.2
  refine (d.isCompact_image_le d.hRR').union ?_
  have hr : d.r₀ < d.R' := by linarith [d.hr₀, d.hr₀R, d.hRR']
  exact (isCompact_closedBall (0 : E5) d.r₀).image_of_continuousOn
    (d.χ.continuousOn.mono (fun y hy => d.hball (closedBall_subset_ball hr hy)))

/-- The complete frozen Morse state on the exact selected birth. Clearance
from the old regions gives the original charts with their original radii. -/
theorem exists_native_birth_state (B : NativeBirthHeight S e a h₀ b)
    (hclear : Disjoint (e '' B.localBirth.K) (oldMorseChartRegions S)) :
    ∃ (F : NativeBirthField B ((e '' ball (0 : E5) B.δ) \ oldMorseChartRegions S))
      (T : MorseState D), T.f = B.f ∧ T.V = F.V ∧ Changes S T := by
  classical
  let Ω := e '' ball (0 : E5) B.δ
  let O := Ω \ oldMorseChartRegions S
  have hΩ : IsOpen Ω := e.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball B.ball_source
  have hO : IsOpen O := hΩ.sdiff (isCompact_oldMorseChartRegions S).isClosed
  have hKO : e '' B.localBirth.K ⊆ O := fun _ hx =>
    ⟨image_mono B.localBirth.inside hx, Set.disjoint_left.mp hclear hx⟩
  obtain ⟨F⟩ := exists_native_birth_field_in B O hO hKO sdiff_subset
  let p := e (axis B.localBirth.r)
  let q := e (axis (-B.localBirth.r))
  have hFsupport : InteriorSupport Z D F.K :=
    ⟨F.compact, fun x hx =>
      ⟨(F.interior_support hx).1, fun hn => (F.interior_support hx).2 (subset_closure hn)⟩⟩
  have hHeightOff (x : W U) (hx : x ∉ F.K) : B.f x = S.f x :=
    (B.germ_off x (fun h => hx (F.contains_height_support h))).eq_of_nhds
  have hprotected (x : W U) (hx : x ∈ oldMorseChartRegions S) : x ∉ F.K :=
    fun h => (F.support_in h).2 hx
  have hNormProtected (x : W U) (hx : x ∈ Crit S) (y : E5)
      (hy : morseNorm 5 y ≤ (S.chart x hx.1 hx.2).R) :
      (S.chart x hx.1 hx.2).χ y ∈ oldMorseChartRegions S :=
    mem_iUnion.mpr ⟨⟨x,hx⟩, Or.inl (mem_image_of_mem _ hy)⟩
  have hCoreProtected (x : W U) (hx : x ∈ Crit S) (y : E5)
      (hy : ‖y‖ < (S.chart x hx.1 hx.2).r₀) :
      (S.chart x hx.1 hx.2).χ y ∈ oldMorseChartRegions S := by
    apply mem_iUnion.mpr
    refine ⟨⟨x,hx⟩, Or.inr (mem_image_of_mem _ ?_)⟩
    rw [mem_closedBall, dist_zero_right]
    exact hy.le
  have hOldPoint (x : W U) (hx : x ∈ Crit S) : x ∈ oldMorseChartRegions S := by
    let d := S.chart x hx.1 hx.2
    have h := hNormProtected x hx 0 (by simpa only [morseNorm_zero] using d.R_pos.le)
    exact d.hχ0 ▸ h
  let oldChart (x : W U) (hx : x ∈ Crit S) : MorseNormalChart fiveModel B.f x :=
    let d := S.chart x hx.1 hx.2
    { d with
      hkidx := (MonotoneShift.morseIndex_congr_nhds
        (B.germ_off x (fun hk => hprotected x (hOldPoint x hx) (F.contains_height_support hk)))).trans d.hkidx
      hnorm := by
        intro y hy
        rw [hHeightOff _ (hprotected _ (hNormProtected x hx y hy)),
          hHeightOff _ (hprotected _ (hOldPoint x hx))]
        exact d.hnorm y hy }
  have honly (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel B.f x) :
      x ∈ Crit S ∨ x = p ∨ x = q := by
    have h : x ∈ {z | z ∈ Z.carrier ∧ IsCriticalPointAt nativeModel B.f z} := ⟨hx,hc⟩
    rw [B.critical_exact] at h
    exact h
  have hSameOld (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel B.f x)
      (hp : x ≠ p) (hq : x ≠ q) : x ∈ Crit S :=
    (honly x hx hc).resolve_right (fun h => h.elim hp hq)
  let chart (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel B.f x) :
      MorseNormalChart fiveModel B.f x :=
    if hp : x = p then hp.symm ▸ F.low
    else if hq : x = q then hq.symm ▸ F.high
    else oldChart x (hSameOld x hx hc hp hq)
  have hModel (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel B.f x)
      (y : E5) (hy : ‖y‖ < (chart x hx hc).r₀) :
      mfderiv fiveModel 𝓘(ℝ,E5) (chart x hx hc).χ.symm ((chart x hx hc).χ y)
        (F.V ((chart x hx hc).χ y)) =
        ModelField.modelField (chart x hx hc).k (chart x hx hc).r₀ y := by
    by_cases hp : x = p
    · subst x
      have hchart : chart p hx hc = F.low := by simp [chart]
      rw [hchart] at hy ⊢
      exact F.low_model y hy
    by_cases hq : x = q
    · subst x
      have hchart : chart q hx hc = F.high := by simp [chart, hp]
      rw [hchart] at hy ⊢
      exact F.high_model y hy
    let hs := hSameOld x hx hc hp hq
    have hchart : chart x hx hc = oldChart x hs := by simp [chart, hp, hq]
    rw [hchart] at hy ⊢
    change mfderiv fiveModel 𝓘(ℝ,E5) (S.chart x hs.1 hs.2).χ.symm
      ((S.chart x hs.1 hs.2).χ y) (F.V ((S.chart x hs.1 hs.2).χ y)) =
        ModelField.modelField (S.chart x hs.1 hs.2).k (S.chart x hs.1 hs.2).r₀ y
    rw [F.eq_off _ (hprotected _ (hCoreProtected x hs y hy))]
    exact S.model x hs.1 hs.2 y hy
  let T : MorseState D := {
    f := B.f
    smooth := B.smooth
    fixed := B.fixed
    range := B.range
    critical := by
      rw [B.critical_exact]
      exact S.critical.union ((Set.finite_singleton q).insert p)
    nondegenerate := B.nondegenerate
    critical_interior := by
      intro x hx hc
      rcases honly x hx hc with h | h | h
      · exact S.critical_interior x h.1 h.2
      · exact h ▸ hFsupport.2 (F.contains_height_support B.low_in_support)
      · exact h ▸ hFsupport.2 (F.contains_height_support B.high_in_support)
    support := B.support_from_base
    V := F.V
    V_smooth := F.smooth
    V_fixed := fun x hx =>
      (F.eq_off x (fun hk => (hFsupport.2 hk).2 hx)).trans (S.V_fixed x hx)
    negative := F.negative
    chart := chart
    model := hModel
    joint_support := by
      obtain ⟨K, hK, hfK, hVK⟩ := S.joint_support
      refine ⟨F.K ∪ K, ⟨F.compact.union hK.1, union_subset hFsupport.2 hK.2⟩, ?_, ?_⟩
      · intro x hx
        exact (hHeightOff x (fun h => hx (Or.inl h))).trans (hfK (fun h => hx (Or.inr h)))
      · intro x hx
        exact (F.eq_off x (fun h => hx (Or.inl h))).trans (hVK x (fun h => hx (Or.inr h))) }
  exact ⟨F, T, rfl, rfl, ⟨F.K, hFsupport, hHeightOff, F.eq_off⟩⟩

/-- Consume the accepted birth-height supplier at the original regular point,
then put the two normalized charts and descending field on its very witness. -/
theorem exists_native_birth_field_at_regular_point (S : MorseState D) (p : W U)
    (hint : nativeModel.IsInteriorPoint p)
    (hwhere : p ∈ interior Z.carrier \ closure D.N)
    (hreg : ¬ IsCriticalPointAt nativeModel S.f p)
    {a b : ℝ} (ha : 0 ≤ a) (hab : S.f p ∈ Ioo a b) (hb : b ≤ 1) :
    ∃ (e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞), e 0 = p ∧
      ∃ B : NativeBirthHeight S e a (S.f p) b,
        Nonempty (NativeBirthField B (e '' ball (0 : E5) B.δ)) := by
  obtain ⟨e, he, ⟨B⟩⟩ := exists_native_birth_at_regular_point S p hint hwhere hreg ha hab hb
  exact ⟨e, he, B, exists_native_birth_field B⟩

/-- At a regular point outside the old closed chart regions, restrict the
actual height chart before selecting the birth and hence obtain clearance. -/
theorem exists_native_birth_state_at_clear_point (S : MorseState D) (p : W U)
    (hint : nativeModel.IsInteriorPoint p)
    (hwhere : p ∈ interior Z.carrier \ closure D.N)
    (hreg : ¬ IsCriticalPointAt nativeModel S.f p)
    (hclear : p ∉ oldMorseChartRegions S)
    {a b : ℝ} (ha : 0 ≤ a) (hab : S.f p ∈ Ioo a b) (hb : b ≤ 1) :
    ∃ (e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞), e 0 = p ∧
      ∃ (B : NativeBirthHeight S e a (S.f p) b)
        (F : NativeBirthField B ((e '' ball (0 : E5) B.δ) \ oldMorseChartRegions S))
        (T : MorseState D), T.f = B.f ∧ T.V = F.V ∧ Changes S T := by
  obtain ⟨e, he, hcenter, hheight⟩ := exists_native_regular_height_chart S p hint hreg
  let G := (oldMorseChartRegions S)ᶜ
  have hG : IsOpen G := (isCompact_oldMorseChartRegions S).isClosed.isOpen_compl
  let η := (e.toOpenPartialHomeomorph.symm.restrOpen G hG).symm
  let e' : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞ := {
    toPartialEquiv := η.toPartialEquiv
    open_source := η.open_source
    open_target := η.open_target
    contMDiffOn_toFun := e.contMDiffOn.mono (fun _ hx => hx.1)
    contMDiffOn_invFun := e.symm.contMDiffOn.mono (fun _ hx => hx.1) }
  have hzero : (0 : E5) ∈ e'.source := by
    refine ⟨he, ?_⟩
    change e 0 ∉ oldMorseChartRegions S
    rwa [hcenter]
  have hclear' : e'.target ⊆ G := fun _ hx => hx.2
  have hwhere' : e' 0 ∈ interior Z.carrier \ closure D.N := by
    change e 0 ∈ interior Z.carrier \ closure D.N
    rwa [hcenter]
  have hreg' : ¬ IsCriticalPointAt nativeModel S.f (e' 0) := by
    change ¬ IsCriticalPointAt nativeModel S.f (e 0)
    rwa [hcenter]
  obtain ⟨B⟩ := exists_native_birth_height S e' hzero
    hwhere' hreg' ha hab.1 hab.2 hb (fun y hy => hheight y hy.1)
  have hBclear : Disjoint (e' '' B.localBirth.K) (oldMorseChartRegions S) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y, hy, rfl⟩ h
    exact (hclear' (e'.map_source (B.ball_source (B.localBirth.inside hy)))) h
  obtain ⟨F, T, hT⟩ := exists_native_birth_state B hBclear
  exact ⟨e', hcenter, B, F, T, hT⟩

end Poincare4D.B2S
