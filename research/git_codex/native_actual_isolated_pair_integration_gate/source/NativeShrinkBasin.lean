import NativeGoodPairScale
import NativeLoweringModelRadii

/-!
# DS181 — actual native basin equivalence under finite shrink

The target proposition is the exact one supplied in the scaffold.  The proof is
the native port of the reference `mem_basin_iff_of_shrink`
(`Cancellation/Setup/Isolate.lean`), with the actual relative flow
`RelativeGradientFlow` replacing the old boundaryless flow.  All old closed
half-balls are those of the original strip `D`; the shrunken strip `E` is never
used for the first-entry argument.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.ShrinkBasin
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

def nativeShrinkBasinTarget : Prop :=
  ∀ {D E : GradientLikeStrip fiveModel g a b crit}
    (F : RelativeGradientFlow D) (FE : RelativeGradientFlow E),
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    (∀ r hr, (E.chart r hr).χ=(D.chart r hr).χ) →
    (∀ r hr, (E.chart r hr).k=(D.chart r hr).k) →
    (∀ r hr, E.rm r hr=D.rm r hr) →
    (∀ x, (∀ r hr, x∉(D.chart r hr).χ ''
      {z | morseNorm 5 z≤(D.chart r hr).r₀/2}) → E.V x=D.V x) →
    ∀ {ε r' : ℝ}, 0<ε →
    (∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2) →
    (∀ r hr, (D.chart r hr).r₀<r') →
    (∀ r hr s hs, (D.chart r hr).k<(D.chart s hs).k → g r<g s) →
    (∀ r hr q hq, (D.chart r hr).k=1 → (D.chart q hq).k=1 → g r<g q →
      ∀ x∈(D.chart q hq).χ '' (D.chart q hq).leftModelSphere ε,
      ∀ t, 0≤t → F.flow t x∉(D.chart r hr).χ '' {z | morseNorm 5 z<r'}) →
    ∀ {p q : CappedCylinder (U:Set P)} (hp : p∈crit) (hq : q∈crit),
      (D.chart p hp).k=0 → (D.chart q hq).k=1 →
      ∀ {y : Fin 5→ℝ}, y∈(D.chart q hq).leftModelSphere ε →
      ((D.chart q hq).χ y∈F.indexZeroBasin p hp ↔
        (D.chart q hq).χ y∈FE.indexZeroBasin p hp)

/-- Chart height bound from the normal form.  Port of the reference
`f_mem_Icc_of_morseNorm_le`, proved locally because the generic helper is not
imported. -/
private theorem f_mem_Icc_of_morseNorm_le
    {D : GradientLikeStrip fiveModel g a b crit} {r : CappedCylinder (U:Set P)}
    (hr : r ∈ crit) {ρ : ℝ} (hρ : ρ ≤ (D.chart r hr).R) {y : Fin 5 → ℝ}
    (hy : morseNorm 5 y ≤ ρ) :
    g ((D.chart r hr).χ y) ∈ Icc (g r - ρ ^ 2 / 2) (g r + ρ ^ 2 / 2) := by
  rw [(D.chart r hr).hnorm y (hy.trans hρ), morseNormalForm_split]
  have h1 := morseNorm_sq_eq_negPart_add_posPart (D.chart r hr).hk y
  have h2 := sq_nonneg ‖negPart (D.chart r hr).hk y‖
  have h3 := sq_nonneg ‖posPart (D.chart r hr).hk y‖
  have h4 : morseNorm 5 y ^ 2 ≤ ρ ^ 2 :=
    pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy 2
  constructor <;> linarith

private theorem f_mem_Icc_of_mem_image_le
    {D : GradientLikeStrip fiveModel g a b crit} {r : CappedCylinder (U:Set P)}
    (hr : r ∈ crit) {ρ : ℝ} (hρ : ρ ≤ (D.chart r hr).R)
    {x : CappedCylinder (U:Set P)}
    (hx : x ∈ (D.chart r hr).χ '' {y | morseNorm 5 y ≤ ρ}) :
    g x ∈ Icc (g r - ρ ^ 2 / 2) (g r + ρ ^ 2 / 2) := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact f_mem_Icc_of_morseNorm_le hr hρ hy

/-- Native index-zero forward model-ball invariance, proved from the actual
`flow_mem_of_negPart_eq_zero`.  This replaces the old boundaryless
`flow_mem_modelBall_of_index_zero`. -/
private theorem flow_mem_modelBall_of_index_zero
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    {p : CappedCylinder (U:Set P)} (hp : p ∈ crit)
    (hk : (D.chart p hp).k = 0) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp}) {t : ℝ} (ht : 0 ≤ t) :
    F.flow t x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp} := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hneg : negPart (D.chart p hp).hk y = 0 := by
    ext i
    have := i.isLt
    omega
  exact image_mono (fun z hz => hz.1.trans_lt hy)
    (F.flow_mem_of_negPart_eq_zero hp hy hneg ht)

/-- The scalar lower bound at an index-zero critical point, from the normal
form.  Port of the reference `f_p_le_of_mem_modelBall_index_zero`. -/
private theorem g_le_of_mem_modelBall_index_zero
    {D : GradientLikeStrip fiveModel g a b crit} {p : CappedCylinder (U:Set P)}
    (hp : p ∈ crit) (hkp : (D.chart p hp).k = 0) {w : CappedCylinder (U:Set P)}
    (hw : w ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp}) :
    g p ≤ g w := by
  obtain ⟨y, hy, rfl⟩ := hw
  have hneg : negPart (D.chart p hp).hk y = 0 := by
    ext i
    have := i.isLt
    omega
  rw [(D.chart p hp).hnorm y (hy.le.trans (D.hrm p hp).2), morseNormalForm_split,
    hneg, norm_zero]
  nlinarith [sq_nonneg ‖posPart (D.chart p hp).hk y‖]

/-- First entrance into a closed set along a continuous curve.  Port of the
reference `exists_first_time`; the old generic helper is not imported. -/
private theorem exists_first_time
    {K : Set (CappedCylinder (U:Set P))} (hK : IsClosed K)
    {γ : ℝ → CappedCylinder (U:Set P)} (hγ : Continuous γ)
    {t : ℝ} (h : ∃ s ∈ Icc 0 t, γ s ∈ K) :
    ∃ s₀ ∈ Icc 0 t, γ s₀ ∈ K ∧ ∀ s ∈ Ico 0 s₀, γ s ∉ K := by
  have hc : IsCompact {s | s ∈ Icc 0 t ∧ γ s ∈ K} :=
    isCompact_Icc.inter_right (hK.preimage hγ)
  obtain ⟨s₀, ⟨hs₀I, hs₀K⟩, hmin⟩ := hc.exists_isLeast h
  refine ⟨s₀, hs₀I, hs₀K, fun s hs hsK => ?_⟩
  have := hmin ⟨⟨hs.1, hs.2.le.trans hs₀I.2⟩, hsK⟩
  linarith [hs.2]

/-- CP1: an index-one arm cannot enter an old closed half-ball of nonzero
index.  Native port of the reference `arm_halfBall_aux`, using the actual
relative flow `F` in the supplied harm hypothesis. -/
private theorem arm_halfBall_aux
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ε r' : ℝ} (hε : 0 < ε)
    (hεr : ∀ p hp, (D.chart p hp).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm p hp ^ 2)
    (hr₀r' : ∀ p hp, (D.chart p hp).r₀ < r')
    (hidx : ∀ p hp q hq, (D.chart p hp).k < (D.chart q hq).k → g p < g q)
    (harm : ∀ p hp q hq, (D.chart p hp).k = 1 → (D.chart q hq).k = 1 → g p < g q →
      ∀ x ∈ (D.chart q hq).χ '' (D.chart q hq).leftModelSphere ε, ∀ t, 0 ≤ t →
        F.flow t x ∉ (D.chart p hp).χ '' {y | morseNorm 5 y < r'})
    {q : CappedCylinder (U:Set P)} (hq : q ∈ crit) (hkq : (D.chart q hq).k = 1)
    {y : Fin 5 → ℝ} (hy : y ∈ (D.chart q hq).leftModelSphere ε)
    {r : CappedCylinder (U:Set P)} (hr : r ∈ crit)
    (hkr : (D.chart r hr).k ≠ 0) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hz : F.flow s₀ ((D.chart q hq).χ y) ∈
      (D.chart r hr).χ '' {z | morseNorm 5 z ≤ (D.chart r hr).r₀ / 2}) : False := by
  have hεR : 2 * ε ≤ (D.chart q hq).R ^ 2 := by
    have h' := pow_le_pow_left₀ (D.rm_pos q hq).le (D.hrm q hq).2 2
    have h8 := (hεr q hq).2
    linarith [pow_pos (D.rm_pos q hq) 2]
  have hfx : g ((D.chart q hq).χ y) = g q - ε :=
    (D.chart q hq).f_chart_of_mem_leftModelSphere hεR hy
  have hfz : g (F.flow s₀ ((D.chart q hq).χ y)) ≤ g q - ε := by
    rw [← hfx]
    exact F.f_flow_le hg _ hs₀
  have hρR : (D.chart r hr).r₀ / 2 ≤ (D.chart r hr).R := by
    linarith [(D.chart r hr).hr₀, (D.chart r hr).hr₀R]
  have hlev := f_mem_Icc_of_mem_image_le hr hρR hz
  have hr₀sq : (D.chart r hr).r₀ ^ 2 / 8 < ε / 4 := by
    have := (hεr r hr).1
    nlinarith
  have hhalf : ((D.chart r hr).r₀ / 2) ^ 2 / 2 = (D.chart r hr).r₀ ^ 2 / 8 := by ring
  rw [hhalf] at hlev
  have hfr : g r < g q := by linarith [hlev.1, hfz, hr₀sq]
  rcases Nat.lt_or_ge (D.chart r hr).k 2 with hk1 | hk2
  · have hk1' : (D.chart r hr).k = 1 := by omega
    have hr₀r : (D.chart r hr).r₀ / 2 < r' :=
      (half_lt_self (D.chart r hr).hr₀).trans (hr₀r' r hr)
    refine harm r hr q hq hk1' hkq hfr _ ⟨y, hy, rfl⟩ s₀ hs₀ ?_
    exact image_mono (fun z hz => hz.trans_lt hr₀r) hz
  · have := hidx q hq r hr (by rw [hkq]; exact hk2)
    linarith

/-- **DS181 target.**  Actual native basin equivalence under a finite shrink
supported away from the old closed half-balls. -/
theorem native_mem_basin_iff_of_shrink :
    nativeShrinkBasinTarget (P := P) (U := U) (g := g) (a := a) (b := b) (crit := crit) := by
  intro D E F FE hg hχ hk hrm hV0 ε r' hε hεr hr₀r' hidx harm p q hp hq hkp hkq y hy
  classical
  set x := (D.chart q hq).χ y with hxdef
  set B := (D.chart p hp).χ '' {z | morseNorm 5 z < D.rm p hp} with hB
  have hEB : (E.chart p hp).χ '' {z | morseNorm 5 z < E.rm p hp} = B := by
    rw [hB, hχ, hrm]
  have hV : ∀ x, x ∉ PairTubeControl.halfBalls D → E.V x = D.V x := by
    intro x hx
    exact hV0 x (fun r hr hm =>
      hx ((PairTubeControl.mem_halfBalls_iff D).2 ⟨r, hr, hm⟩))
  have hhalf : ∀ r hr, (D.chart r hr).r₀ / 2 < D.rm r hr := by
    intro r hr
    linarith [D.r₀_lt_rm r hr, (D.chart r hr).hr₀]
  have hmodel : ∀ r hr, ∀ w ∈ (D.chart r hr).χ ''
      {z | morseNorm 5 z ≤ (D.chart r hr).r₀ / 2},
      w ∈ (D.chart r hr).χ '' {z | morseNorm 5 z < D.rm r hr} :=
    fun r hr w hw => image_mono (fun z hz => hz.trans_lt (hhalf r hr)) hw
  have hdisjB : ∀ r hr, r ≠ p → ∀ w ∈ (D.chart r hr).χ ''
      {z | morseNorm 5 z < D.rm r hr}, w ∉ B := by
    intro r hr hrp w hw hwB
    exact Set.disjoint_left.1 (D.disjoint r hr p hp hrp)
      (D.modelBall_subset_image_ball r hr hw)
      (D.modelBall_subset_image_ball p hp hwB)
  constructor
  · rintro ⟨t, ht, htB⟩
    change ∃ t', 0 ≤ t' ∧ FE.flow t' x ∈
      (E.chart p hp).χ '' {z | morseNorm 5 z < E.rm p hp}
    rw [hEB]
    by_cases hK : ∃ s ∈ Icc 0 t, F.flow s x ∈ PairTubeControl.halfBalls D
    · obtain ⟨s₀, hs₀I, hs₀K, hfirst⟩ :=
        exists_first_time (PairTubeControl.isClosed_halfBalls D)
          (F.continuous_flow_curve x) hK
      have hEq : FE.flow s₀ x = F.flow s₀ x :=
        relative_flow_eq_of_agree F FE (PairTubeControl.isClosed_halfBalls D).isOpen_compl
          (fun y hy => (hV y hy).symm) (fun s hs => hfirst s hs) s₀
          (right_mem_Icc.2 hs₀I.1)
      obtain ⟨r, hr, hzr⟩ := (PairTubeControl.mem_halfBalls_iff D).1 hs₀K
      by_cases hrp : r = p
      · subst hrp
        exact ⟨s₀, hs₀I.1, by rw [hEq]; exact hmodel r hr _ hzr⟩
      · exfalso
        rcases Nat.eq_zero_or_pos (D.chart r hr).k with hk0 | hkpos
        · have h1 := flow_mem_modelBall_of_index_zero F hr hk0
            (hmodel r hr _ hzr) (t := t - s₀) (by linarith [hs₀I.2])
          have heq : F.flow (t - s₀) (F.flow s₀ x) = F.flow t x := by
            rw [F.add]
            congr 1
            ring
          rw [heq] at h1
          exact hdisjB r hr hrp _ h1 htB
        · exact arm_halfBall_aux F hg hε hεr hr₀r' hidx harm hq hkq hy hr
            (by omega) hs₀I.1 hzr
    · push Not at hK
      have hEq : FE.flow t x = F.flow t x :=
        relative_flow_eq_of_agree F FE (PairTubeControl.isClosed_halfBalls D).isOpen_compl
          (fun y hy => (hV y hy).symm)
          (fun s hs => hK s (Ico_subset_Icc_self hs)) t (right_mem_Icc.2 ht)
      exact ⟨t, ht, by rw [hEq]; exact htB⟩
  · rintro ⟨t, ht, htB⟩
    rw [hEB] at htB
    by_cases hK : ∃ s ∈ Icc 0 t, FE.flow s x ∈ PairTubeControl.halfBalls D
    · obtain ⟨s₀, hs₀I, hs₀K, hfirst⟩ :=
        exists_first_time (PairTubeControl.isClosed_halfBalls D)
          (FE.continuous_flow_curve x) hK
      have hEq : F.flow s₀ x = FE.flow s₀ x :=
        relative_flow_eq_of_agree FE F (PairTubeControl.isClosed_halfBalls D).isOpen_compl
          (fun y hy => hV y hy) (fun s hs => hfirst s hs) s₀
          (right_mem_Icc.2 hs₀I.1)
      obtain ⟨r, hr, hzr⟩ := (PairTubeControl.mem_halfBalls_iff D).1 hs₀K
      by_cases hrp : r = p
      · subst hrp
        exact ⟨s₀, hs₀I.1, by rw [hEq]; exact hmodel r hr _ hzr⟩
      · exfalso
        rcases Nat.eq_zero_or_pos (D.chart r hr).k with hk0 | hkpos
        · have hEk : (E.chart r hr).k = 0 := by rw [hk r hr]; exact hk0
          have hzE : FE.flow s₀ x ∈
              (E.chart r hr).χ '' {z | morseNorm 5 z < E.rm r hr} := by
            rw [hχ r hr, hrm r hr]
            exact hmodel r hr _ hzr
          have h1 := flow_mem_modelBall_of_index_zero FE hr hEk hzE
            (t := t - s₀) (by linarith [hs₀I.2])
          have heq : FE.flow (t - s₀) (FE.flow s₀ x) = FE.flow t x := by
            rw [FE.add]
            congr 1
            ring
          rw [heq] at h1
          rw [hχ r hr, hrm r hr] at h1
          exact hdisjB r hr hrp _ h1 htB
        · exact arm_halfBall_aux F hg hε hεr hr₀r' hidx harm hq hkq hy hr
            (by omega) hs₀I.1 (by rw [hEq]; exact hzr)
    · push Not at hK
      have hEq : F.flow t x = FE.flow t x :=
        relative_flow_eq_of_agree FE F (PairTubeControl.isClosed_halfBalls D).isOpen_compl
          (fun y hy => hV y hy)
          (fun s hs => hK s (Ico_subset_Icc_self hs)) t (right_mem_Icc.2 ht)
      exact ⟨t, ht, by rw [hEq]; exact htB⟩

end Poincare4D.NativeRelativeCriticalSwap.ShrinkBasin
