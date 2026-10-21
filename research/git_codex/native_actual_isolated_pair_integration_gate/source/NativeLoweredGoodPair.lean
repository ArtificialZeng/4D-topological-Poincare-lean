import NativeLoweredStrip

/-! Actual all-pairs geometry to q-only lowering with the same native
good-pair predicate. The old-to-shrunk basin theorem is a separate supplier;
the positive scalar comparison is the frozen DS179 consumer. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open ActualNativeCriticalValueShift CountableMorseSupplier
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g g₁ : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The actual all-real near-ball separation implies all-real left-sphere
avoidance. A smaller actual arm lies in the upper near-ball, and the proved
native arm transport carries it to the given sphere point. -/
theorem native_leftSphere_avoids_of_allPairs
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ε r' : ℝ} (hε : 0<ε) (hr' : 0<r')
    (hrm : ∀ r hr, 2*ε<D.rm r hr^2)
    (horbit : ∀ p hp q hq, (D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
      ∀ x∈(D.chart p hp).χ '' {y | morseNorm 5 y<r'}, ∀ t,
        F.flow t x∉(D.chart q hq).χ '' {y | morseNorm 5 y<r'}) :
    ∀ p hp q hq, (D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
      ∀ x∈(D.chart q hq).χ '' (D.chart q hq).leftModelSphere ε, ∀ t,
        F.flow t x∉(D.chart p hp).χ '' {y | morseNorm 5 y<r'} := by
  intro p hp q hq hkp hkq hpq x hx t hmem
  obtain ⟨y,hy,rfl⟩ := hx
  have hi : ∃ i : Fin 2, y=NativeBridgeArmGeometry.armPt (D.chart q hq) hkq ε i := by
    rcases NativeBridgeArmGeometry.eq_armPt_of_mem_leftModelSphere (D.chart q hq) hkq hε hy with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨i,rfl⟩ := hi
  let δ : ℝ := min ε (r'^2/4)
  have hδ : 0<δ := lt_min hε (by positivity)
  have hδε : δ≤ε := min_le_left _ _
  have hδr : 2*δ<r'^2 := by
    have hh : δ≤r'^2/4 := min_le_right _ _
    nlinarith [sq_pos_of_pos hr']
  let z := (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hkq δ i)
  have hz : z∈(D.chart q hq).χ '' {w | morseNorm 5 w<r'} := by
    refine ⟨_,?_,rfl⟩
    have hyδ := NativeBridgeArmGeometry.armPt_mem_leftModelSphere (D.chart q hq) hkq hδ.le i
    have hn : morseNorm 5 (NativeBridgeArmGeometry.armPt (D.chart q hq) hkq δ i)^2=2*δ := by
      rw [morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk,hyδ.1,norm_zero,hyδ.2]
      ring
    exact lt_of_pow_lt_pow_left₀ 2 hr'.le (by rw [hn]; exact hδr)
  obtain ⟨s,_,hs⟩ := F.exists_native_flow_armPt_eq hg hq hkq hδ hδε (hrm q hq) i
  have heq : F.flow t ((D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hkq ε i))=
      F.flow (s+t) z := by
    rw [←hs,F.add]
  have hbad := horbit p hp q hq hkp hkq hpq _ hmem (-(s+t))
  apply hbad
  rw [heq,F.flow_neg_flow]
  exact hz

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The original native finite critical-set interface survives a modification
within the same outer strip and the proved global critical-point equality. -/
theorem native_criticalSet_iff_of_modifiedWithin
    (hcrit : ∀ x, x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x)
    (hmod : ModifiedWithin g a b g₁)
    (hcrit₁ : ∀ x, IsCriticalPointAt nativeModel g₁ x ↔ IsCriticalPointAt nativeModel g x) :
    ∀ x, x∈crit ↔ g₁ x∈Ioo a b ∧ IsCriticalPointAt nativeModel g₁ x := by
  intro x
  have hval : g₁ x∈Ioo a b ↔ g x∈Ioo a b := by
    change x∈g₁ ⁻¹' Ioo a b ↔ x∈g ⁻¹' Ioo a b
    rw [hmod.preimage_Ioo]
  rw [hcrit x,hval,hcrit₁ x]

omit [T2Space P] in
/-- Lowering q within its actual index-one band preserves the strict
index-to-height order, even when the finite critical set is arbitrary. -/
theorem native_index_order_of_lowered_height
    {D : GradientLikeStrip fiveModel g a b crit}
    {D₁ : GradientLikeStrip fiveModel g₁ a b crit}
    (hk : ∀ r hr, (D₁.chart r hr).k=(D.chart r hr).k)
    (hidx : ∀ r hr s hs, (D.chart r hr).k<(D.chart s hs).k → g r<g s)
    {a₂ b₂ : ℝ}
    (hidx1 : ∀ r hr, g r∈Ioo a₂ b₂ → (D.chart r hr).k=1)
    (hsep : ∀ r (_hr : r∈crit), g r∉Ioo a₂ b₂ → g r<a₂ ∨ b₂<g r)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit) (hqI : g q∈Ioo a₂ b₂)
    {y₂ : ℝ} (hy₂ : y₂∈Ioo a₂ b₂) (hvalq : g₁ q=y₂)
    (hother : ∀ r (_hr : r∈crit), r≠q → g₁ r=g r) :
    ∀ r hr s hs, (D₁.chart r hr).k<(D₁.chart s hs).k → g₁ r<g₁ s := by
  intro r hr s hs hrs
  rw [hk r hr,hk s hs] at hrs
  have hheight := hidx r hr s hs hrs
  have hkq := hidx1 q hq hqI
  by_cases hrq : r=q
  · subst r
    have hsq : s≠q := by intro h; subst s; omega
    have hsI : g s∉Ioo a₂ b₂ := by
      intro h
      have hks := hidx1 s hs h
      omega
    rcases hsep s hs hsI with h | h
    · exfalso; linarith [hqI.1]
    · rw [hvalq,hother s hs hsq]
      exact hy₂.2.trans h
  · by_cases hsq : s=q
    · subst s
      have hrI : g r∉Ioo a₂ b₂ := by
        intro h
        have hkr := hidx1 r hr h
        omega
      rcases hsep r hr hrI with h | h
      · rw [hother r hr hrq,hvalq]
        exact h.trans hy₂.1
      · exfalso; linarith [hqI.2]
    · rw [hother r hr hrq,hother s hs hsq]
      exact hheight

/-- The all-pairs geometry actually produces the band cutoff, retaining the
whole-ball radius and the outer-chart bound required by the lowered-strip
constructor. This invokes the frozen band supplier, not a new-function input. -/
theorem exists_native_band_cutoff_of_allPairs
    (D₀ : OriginalMorseData U g f₀ f₁)
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (hint : ∀ r hr x, x∈(D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' →
      nativeModel.IsInteriorPoint x)
    (hinj : Set.InjOn g (crit:Set (CappedCylinder (U:Set P))))
    {ε r' : ℝ} (hε : 0<ε) (hr'ε : r'^2<ε)
    (hrad : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 24*ε<D.rm r hr^2 ∧ (D.chart r hr).r₀<r')
    (horbit : ∀ p hp q hq, (D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
      ∀ x∈(D.chart p hp).χ '' {y | morseNorm 5 y<r'}, ∀ t,
        F.flow t x∉(D.chart q hq).χ '' {y | morseNorm 5 y<r'})
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    {a₂ b₂ : ℝ} (ha₂ : a≤a₂) (hb₂ : b₂≤b)
    (hidx1 : ∀ r hr, g r∈Ioo a₂ b₂ → (D.chart r hr).k=1)
    (hsep : ∀ r hr, g r∉Ioo a₂ b₂ →
      g r+(D.chart r hr).R^2/2+ε<a₂ ∨ b₂+ε<g r-(D.chart r hr).R^2/2)
    (hqI : g q∈Ioo a₂ b₂) {c : ℝ} (hc : c∈Ioo a₂ b₂)
    (hcr : ∀ r∈crit, g r∈Ioo a₂ b₂ → c<g r-ε) :
    ∃ (μ : CappedCylinder (U:Set P)→ℝ) (ρ : ∀ r∈crit, ℝ),
      (∀ r hr, (D.chart r hr).r₀<ρ r hr ∧ ρ r hr≤r' ∧
        (ρ r hr)^2≤2*ε ∧ ρ r hr≤(D.chart r hr).R') ∧
      ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ μ (g ⁻¹' Ioo a₂ b₂) ∧ (∀ x, μ x∈Icc 0 1) ∧
      (∀ x∈g ⁻¹' Ioo a₂ b₂, (mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (D.V x)=0) ∧
      (∀ r hr, r≠q → g r∈Ioo a₂ b₂ →
        ∀ x∈(D.chart r hr).χ '' {z | morseNorm 5 z<ρ r hr}, μ x=0) ∧
      (∀ x∈(D.chart q hq).χ '' {z | morseNorm 5 z<ρ q hq}, μ x=1) ∧
      (∀ x∈nativeModel.boundary (CappedCylinder (U:Set P)), g x∈Ioo a₂ b₂ →
        ∀ᶠ y in 𝓝 x, μ y=0) := by
  let := original_native_sigmaCompact D₀
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g := by
    have heq : g ∘ (modelChange U).symm=g := rfl
    simpa only [heq] using D₀.smooth.comp (modelChange U).symm.contMDiff
  have hεr : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2 :=
    fun r hr => ⟨(hrad r hr).1,by linarith [(hrad r hr).2.1]⟩
  have hsep' : ∀ r∈crit, g r∉Ioo a₂ b₂ → g r+ε≤a₂ ∨ b₂≤g r-ε := by
    intro r hr hrI
    rcases hsep r hr hrI with h | h
    · left; nlinarith [sq_nonneg (D.chart r hr).R]
    · right; nlinarith [sq_nonneg (D.chart r hr).R]
  have hcε : ∀ r∈crit, g r∈Ioo a₂ b₂ →
      (g r<c → g r+ε<c) ∧ (c<g r → c<g r-ε) := by
    intro r hr hrI
    constructor
    · intro h; linarith [hcr r hr hrI]
    · intro _; exact hcr r hr hrI
  have hcne : ∀ r∈crit, g r∈Ioo a₂ b₂ → g r≠c := by
    intro r hr hrI h
    linarith [hcr r hr hrI]
  have hnocommon := single_target_no_common_of_allPairs F hinj hidx1 horbit hq hqI
  obtain ⟨μ,ρ,hρ,hμ,hμ01,hμV,hμ0,hμ1,hμB,_,_⟩ :=
    CutoffRadius.exists_native_band_trajectoryCutoff_with_radius hg5 F hint ha₂ hb₂
      {r | r≠q} {q}
      (fun r _ _ => by by_cases h : r=q <;> simp [h])
      (fun r hr0 hr1 => hr0 (Set.mem_singleton_iff.mp hr1)) hc hε hεr hsep' hcε hcne
      (fun _ _ => r') (fun r hr => (hrad r hr).2.2) (by
        intro r hr q' hq' hr0 hq'1 hrI _
        have heq : q'=q := Set.mem_singleton_iff.mp hq'1
        subst q'
        exact hnocommon r hr hr0 hrI)
  refine ⟨μ,ρ,?_,hμ,hμ01,hμV,
    fun r hr hrq hrI => hμ0 r hr hrq hrI,hμ1 q hq rfl hqI,hμB⟩
  intro r hr
  have hr'rm : r'<D.rm r hr := lt_of_pow_lt_pow_left₀ 2 (D.rm_pos r hr).le
    (hr'ε.trans (by linarith [(hrad r hr).2.1]))
  exact ⟨(hρ r hr).1,(hρ r hr).2.1,(hρ r hr).2.2,
    ((hρ r hr).2.1.trans hr'rm.le).trans (D.rm_lt_R' r hr).le⟩

end Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering
