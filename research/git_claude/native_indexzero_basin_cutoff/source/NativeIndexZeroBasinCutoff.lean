import NativeIndexZeroBasinTube
import NativeBoundaryFlowAvoidance

/-!
# CL-NATIVE-INDEXZERO-BASIN-CUTOFF: actual whole index-zero basin cutoff

Root dispatch `fa71df4e9`. This is the native port of reference
`stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/Isolate.lean:862-977`
(`bottomAt`, `isOpen_bottomAt`, `disjoint_bottomAt_basin`, `mem_bottomAt_or_exists_basin`, `exists_basinCutoff`). The
reference module is NOT imported. The setting is the same actual `W = CappedCylinder (U : Set P)`, model `fiveModel`,
`D : GradientLikeStrip fiveModel g a b crit` with arbitrary finite `crit`, and the actual `F : RelativeGradientFlow D`.
There is no `Boundaryless`.

The basin is Codex's original `F.indexZeroBasin` (`NativeIndexZeroBasinTube`): forward entry into the `rm` model
ball. Every partition, cover and boundary fact below is DERIVED. None is assumed.

* **CP0, the open partition of the band.**
  - `nativeBottomAt F a₁ = {x | ∃ t ≥ 0, g (F.flow t x) < a₁}` is open (`isOpen_nativeBottomAt`). It is disjoint from
    every index-zero basin at a level `≥ a₁` (`disjoint_nativeBottomAt_indexZeroBasin`), because `g ≥ g p` on an
    index-zero model ball and `g` decreases along the flow.
  - Distinct index-zero basins are disjoint (`disjoint_indexZeroBasin`). This uses forward stability of index-zero
    model balls (`F.flow_mem_of_negPart_eq_zero`) and `D.disjoint`.
  - The band is covered by bottom ∪ the basins of the critical points in the band
    (`mem_nativeBottomAt_or_exists_indexZeroBasin`). This uses `F.mem_regularFlowDomain_or_exists_throughBall`. On the
    regular domain, level transport and `D.unit` push `g` below `a₁`. Through a ball, `hsep` places the critical
    point in the band.
* **CP1, the indicator.** `μ` is the indicator of `F.indexZeroBasin p hp`. It is locally constant on the band, by the
  open partition, so it is smooth there with derivative `0`. It is `1` on the whole basin of `p` and `0` on the
  other basins in the band and on bottom.
* **CP2, the physical boundary.** A physical-boundary orbit never enters `p`'s interior model ball
  (`F.flow_not_mem_chart_of_boundary`, which uses `F.ends` and `hint`), so a boundary point is not in `p`'s basin.
  There `μ = 0`, and local constancy on the band gives `μ = 0` eventually.

`htan` is not needed, because `F` already preserves the actual ends. The final theorem's type is EXACTLY Codex's
mechanically typed `ClaudeBasinCutoffTarget.nativeBasinCutoffTarget`; the gate checks this.

Not done here: the p-only raising and final isolation (Codex), and the finite-shrink basin equivalence (DS181). Not
claimed: cancellation, Whitney/DET, a proper product, Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.BasinCutoff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {D : GradientLikeStrip fiveModel g a b crit}

omit [T2Space P] in
/-- In an index-zero chart there is no negative part. -/
theorem negPart_eq_zero_of_index_zero {p : CappedCylinder (U:Set P)} {hp : p ∈ crit}
    (hk : (D.chart p hp).k = 0) (y : Fin 5 → ℝ) : negPart (D.chart p hp).hk y = 0 := by
  ext i
  have := i.isLt
  omega

omit [T2Space P] in
/-- Port of reference `Isolate.lean:850`: on an index-zero model ball, `g ≥ g p`. -/
theorem g_p_le_of_mem_modelBall_index_zero {p : CappedCylinder (U:Set P)} {hp : p ∈ crit}
    (hk : (D.chart p hp).k = 0) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp}) : g p ≤ g x := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [(D.chart p hp).hnorm y ((le_of_lt hy).trans (D.hrm p hp).2), morseNormalForm_split,
    negPart_eq_zero_of_index_zero hk y, norm_zero]
  nlinarith [sq_nonneg ‖posPart (D.chart p hp).hk y‖]

/-- Forward stability of an index-zero model ball under the actual native flow. -/
theorem flow_mem_modelBall_of_index_zero (F : RelativeGradientFlow D) {p : CappedCylinder (U:Set P)}
    {hp : p ∈ crit} (hk : (D.chart p hp).k = 0) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp}) {t : ℝ} (ht : 0 ≤ t) :
    F.flow t x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp} := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hstay := F.flow_mem_of_negPart_eq_zero hp hy (negPart_eq_zero_of_index_zero hk y) ht
  exact image_mono (fun z hz => hz.1.trans_lt hy) hstay

/-- **The actual native bottom set** at level `a₁`: the orbits that eventually go below `a₁`. Port of reference
`Isolate.lean:872` `bottomAt`. -/
def nativeBottomAt (F : RelativeGradientFlow D) (a₁ : ℝ) : Set (CappedCylinder (U:Set P)) :=
  {x | ∃ t, 0 ≤ t ∧ g (F.flow t x) < a₁}

omit [T2Space P] in
/-- Port of reference `Isolate.lean:875`. -/
theorem isOpen_nativeBottomAt (F : RelativeGradientFlow D) (hgc : Continuous g) (a₁ : ℝ) :
    IsOpen (nativeBottomAt F a₁) := by
  have heq : nativeBottomAt F a₁ = ⋃ t ∈ Ici (0:ℝ), F.flow t ⁻¹' (g ⁻¹' Iio a₁) := by
    ext x
    simp only [nativeBottomAt, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_Iio, mem_Ici, exists_prop]
  rw [heq]
  exact isOpen_biUnion fun t _ => (isOpen_Iio.preimage hgc).preimage (F.continuous_flow t)

/-- Port of reference `Isolate.lean:882`: bottom avoids an index-zero basin at a level `≥ a₁`. -/
theorem disjoint_nativeBottomAt_indexZeroBasin (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {a₁ : ℝ} {p : CappedCylinder (U:Set P)} {hp : p ∈ crit}
    (hk : (D.chart p hp).k = 0) (hpa : a₁ ≤ g p) :
    Disjoint (nativeBottomAt F a₁) (F.indexZeroBasin p hp) := by
  rw [Set.disjoint_left]
  rintro x ⟨s, hs, hlt⟩ hxb
  have hxs : F.flow s x ∈ F.indexZeroBasin p hp := (F.flow_mem_indexZeroBasin_iff hk s).2 hxb
  obtain ⟨t, ht, hmem⟩ := hxs
  have h1 : g p ≤ g (F.flow t (F.flow s x)) := g_p_le_of_mem_modelBall_index_zero hk hmem
  have h2 : g (F.flow t (F.flow s x)) ≤ g (F.flow s x) := F.f_flow_le hg _ ht
  linarith

/-- Distinct actual index-zero basins are disjoint. Native counterpart of reference `Strip/Terminal.lean:225`. -/
theorem disjoint_indexZeroBasin (F : RelativeGradientFlow D) {p q : CappedCylinder (U:Set P)}
    {hp : p ∈ crit} {hq : q ∈ crit} (hk : (D.chart p hp).k = 0) (hk' : (D.chart q hq).k = 0)
    (hpq : p ≠ q) : Disjoint (F.indexZeroBasin p hp) (F.indexZeroBasin q hq) := by
  rw [Set.disjoint_left]
  rintro x ⟨s, hs, hmp⟩ ⟨s', hs', hmq⟩
  have h1 : F.flow (max s s') x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp} := by
    have h := flow_mem_modelBall_of_index_zero F hk hmp (t := max s s' - s)
      (by linarith [le_max_left s s'])
    have heq : F.flow (max s s' - s) (F.flow s x) = F.flow (max s s') x := by
      rw [F.add]; congr 1; ring
    rwa [heq] at h
  have h2 : F.flow (max s s') x ∈ (D.chart q hq).χ '' {y | morseNorm 5 y < D.rm q hq} := by
    have h := flow_mem_modelBall_of_index_zero F hk' hmq (t := max s s' - s')
      (by linarith [le_max_right s s'])
    have heq : F.flow (max s s' - s') (F.flow s' x) = F.flow (max s s') x := by
      rw [F.add]; congr 1; ring
    rwa [heq] at h
  exact Set.disjoint_left.1 (D.disjoint p hp q hq hpq) (D.modelBall_subset_image_ball p hp h1)
    (D.modelBall_subset_image_ball q hq h2)

omit [T2Space P] in
/-- Port of reference `Strip/Terminal.lean:237`: just after a unit-rate point, `g` decreases along the flow. -/
theorem eventually_g_flow_lt (F : RelativeGradientFlow D) (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    {x : CappedCylinder (U:Set P)} (hx : dfV fiveModel g D.V x = -1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g (F.flow t x) < g x := by
  have hd : HasDerivAt (fun s => g (F.flow s x)) (-1) 0 := by
    have := F.hasDerivAt_f_flow hg x 0
    rwa [F.flow_zero, hx] at this
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope (fun s => g (F.flow s x)) 0 t < 0 :=
    (tendsto_order.1 hd).2 0 (by norm_num)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (fun s => g (F.flow s x)) 0 t < 0 :=
    h1.filter_mono (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne')
  filter_upwards [h2, self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  rw [slope_def_field, sub_zero, F.flow_zero] at ht
  have := (div_lt_iff₀ ht0').1 ht
  linarith

omit [T2Space P] in
/-- **The actual cover of the band** (port of reference `Isolate.lean:892`). Every point of the band is in the open
bottom set, or in the basin of a critical point whose value is in the band. -/
theorem mem_nativeBottomAt_or_exists_indexZeroBasin (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {a₁ b₁ : ℝ} (ha₁ : a ≤ a₁) (hb₁ : b₁ ≤ b)
    (hsep : ∀ r hr, g r ∉ Ioo a₁ b₁ → g r + D.rm r hr ^ 2 / 2 < a₁ ∨ b₁ < g r - D.rm r hr ^ 2 / 2)
    {x : CappedCylinder (U:Set P)} (hx : g x ∈ Ioo a₁ b₁) :
    x ∈ nativeBottomAt F a₁ ∨ ∃ r hr, g r ∈ Ioo a₁ b₁ ∧ x ∈ F.indexZeroBasin r hr := by
  have hxab : g x ∈ Ioo a b := ⟨ha₁.trans_lt hx.1, hx.2.trans_le hb₁⟩
  have hcI : a₁ ∈ Icc a b := ⟨ha₁, hx.1.le.trans (hx.2.le.trans hb₁)⟩
  rcases F.mem_regularFlowDomain_or_exists_throughBall (c := a₁) (fun r hr => D.rm r hr)
    (fun r hr => D.r₀_lt_rm r hr) hxab with hΩ | ⟨r, hr, hmem⟩
  · left
    have hlev := F.f_flow_eq_sub_of_mem_regularFlowDomain hg hcI hΩ _ right_mem_uIcc
    have hfy : g (F.flow (g x - a₁) x) = a₁ := by rw [hlev]; ring
    have hunit : dfV fiveModel g D.V (F.flow (g x - a₁) x) = -1 := by
      refine D.unit _ (by rw [mem_preimage, hfy]; exact hcI) fun r hr hmem => ?_
      exact F.π_notMem_closedSmallBall hΩ r hr (D.smallBall_subset_closedSmallBall r hr hmem)
    obtain ⟨t, ht, ht0⟩ := ((eventually_g_flow_lt F hg hunit).and self_mem_nhdsWithin).exists
    have ht0' : (0 : ℝ) < t := ht0
    refine ⟨g x - a₁ + t, by linarith [hx.1], ?_⟩
    rw [← F.add]
    rw [hfy] at ht
    exact ht
  · right
    obtain ⟨-, s, hs, hsmem⟩ := hmem
    rw [uIcc_of_le (by linarith [hx.1])] at hs
    obtain ⟨y, hy, hyx⟩ := hsmem
    have hy' : morseNorm 5 y < D.rm r hr := hy
    have hlev : g (F.flow s x) < g r + D.rm r hr ^ 2 / 2 ∧
        g r - D.rm r hr ^ 2 / 2 < g (F.flow s x) := by
      rw [← hyx, (D.chart r hr).hnorm y (hy'.le.trans (D.hrm r hr).2), morseNormalForm_split]
      have h1 := morseNorm_sq_eq_negPart_add_posPart (D.chart r hr).hk y
      have h2 : morseNorm 5 y ^ 2 < D.rm r hr ^ 2 :=
        pow_lt_pow_left₀ hy' (ModelField.morseNorm_nonneg y) two_ne_zero
      constructor <;> nlinarith [sq_nonneg ‖negPart (D.chart r hr).hk y‖,
        sq_nonneg ‖posPart (D.chart r hr).hk y‖]
    have h1 := F.f_flow_le hg x hs.1
    have h2 := F.sub_le_f_flow hg x hs.1
    have hrI : g r ∈ Ioo a₁ b₁ := by
      by_contra hnot
      rcases hsep r hr hnot with h | h
      · linarith [hlev.1, hs.2]
      · linarith [hlev.2, hx.2]
    exact ⟨r, hr, hrI, s, hs.1, y, hy, hyx⟩

/-- **The actual native whole index-zero basin cutoff** (native port of reference `Isolate.lean:938`,
`exists_basinCutoff`, plus CP2 for the physical boundary). Its type is exactly Codex's
`ClaudeBasinCutoffTarget.nativeBasinCutoffTarget`. -/
theorem exists_native_basinCutoff {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hint : ∀ r hr x, x∈(D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' →
      nativeModel.IsInteriorPoint x)
    {a₁ b₁ : ℝ} (ha₁ : a≤a₁) (hb₁ : b₁≤b)
    (hsep : ∀ r hr, g r∉Ioo a₁ b₁ → g r+D.rm r hr^2/2<a₁ ∨ b₁<g r-D.rm r hr^2/2)
    (hidx0 : ∀ r hr, g r∈Ioo a₁ b₁ → (D.chart r hr).k=0)
    {p : CappedCylinder (U:Set P)} (hp : p∈crit) (hpI : g p∈Ioo a₁ b₁) :
    ∃ μ : CappedCylinder (U:Set P)→ℝ,
      ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ μ (g ⁻¹' Ioo a₁ b₁) ∧
      (∀ x, μ x∈Icc 0 1) ∧
      (∀ x∈g ⁻¹' Ioo a₁ b₁, (mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (D.V x)=0) ∧
      (∀ x∈F.indexZeroBasin p hp, μ x=1) ∧
      (∀ r hr, r≠p → g r∈Ioo a₁ b₁ → ∀ x∈F.indexZeroBasin r hr, μ x=0) ∧
      (∀ x, (∃ t : ℝ, 0≤t ∧ g (F.flow t x)<a₁) → μ x=0) ∧
      (∀ x∈nativeModel.boundary (CappedCylinder (U:Set P)), g x∈Ioo a₁ b₁ →
        ∀ᶠ y in 𝓝 x, μ y=0) := by
  classical
  have hk : (D.chart p hp).k = 0 := hidx0 p hp hpI
  set μ : CappedCylinder (U:Set P) → ℝ := fun x => if x ∈ F.indexZeroBasin p hp then 1 else 0 with hμ
  have hμ1 : ∀ x ∈ F.indexZeroBasin p hp, μ x = 1 := fun x hx => by simp only [hμ, ite_eq_left hx]
  have hμ0 : ∀ x, x ∉ F.indexZeroBasin p hp → μ x = 0 := fun x hx => by simp only [hμ, ite_eq_right hx]
  have hbot : ∀ x ∈ nativeBottomAt F a₁, μ x = 0 := fun x hx =>
    hμ0 x (Set.disjoint_left.1 (disjoint_nativeBottomAt_indexZeroBasin F hg hk hpI.1.le) hx)
  have hother : ∀ r hr, r ≠ p → g r ∈ Ioo a₁ b₁ → ∀ x ∈ F.indexZeroBasin r hr, μ x = 0 := by
    intro r hr hne hrI x hx
    exact hμ0 x (Set.disjoint_left.1 (disjoint_indexZeroBasin F (hidx0 r hr hrI) hk hne) hx)
  -- CP1: local constancy on the band, from the derived open partition
  have hloc : ∀ x ∈ g ⁻¹' Ioo a₁ b₁, ∀ᶠ y in 𝓝 x, μ y = μ x := by
    intro x hx
    by_cases hxb : x ∈ F.indexZeroBasin p hp
    · filter_upwards [(F.isOpen_indexZeroBasin p hp).mem_nhds hxb] with y hy
      rw [hμ1 y hy, hμ1 x hxb]
    · rcases mem_nativeBottomAt_or_exists_indexZeroBasin F hg ha₁ hb₁ hsep hx with
        hb | ⟨r, hr, hrI, hxb'⟩
      · filter_upwards [(isOpen_nativeBottomAt F hg.continuous a₁).mem_nhds hb] with y hy
        rw [hbot y hy, hbot x hb]
      · have hne : r ≠ p := fun h => by subst h; exact hxb hxb'
        filter_upwards [(F.isOpen_indexZeroBasin r hr).mem_nhds hxb'] with y hy
        rw [hother r hr hne hrI y hy, hother r hr hne hrI x hxb']
  -- CP2: a physical-boundary orbit never enters p's interior model ball (actual F.ends and hint)
  have hbdry : ∀ x ∈ nativeModel.boundary (CappedCylinder (U:Set P)), x ∉ F.indexZeroBasin p hp := by
    rintro x hx ⟨t, -, hmem⟩
    exact F.flow_not_mem_chart_of_boundary hint hx t p hp (D.modelBall_subset_image_ball p hp hmem)
  refine ⟨μ, fun x hx => ?_, fun x => ?_, fun x hx => ?_, hμ1, hother, hbot, fun x hx hxI => ?_⟩
  · exact ((contMDiffAt_const (c := μ x)).congr_of_eventuallyEq (hloc x hx)).contMDiffWithinAt
  · simp only [hμ]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · have hev : μ =ᶠ[𝓝 x] fun _ => μ x := hloc x hx
    rw [hev.mfderiv_eq, mfderiv_const]
    rfl
  · have h0 : μ x = 0 := hμ0 x (hbdry x hx)
    filter_upwards [hloc x hxI] with y hy
    rw [hy, h0]

end Poincare4D.NativeRelativeCriticalSwap.BasinCutoff
