import NativePairRestrictionTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativePairRestrictionCore
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeHighPairTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b a₁ a₂ : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))} {p q : CappedCylinder (U:Set P)}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativePairRestrictionTargets

/-- Only the membership witness changes; the actual original chart is kept. -/
theorem pair_mem (hp : p∈crit) (hq : q∈crit) {r : CappedCylinder (U:Set P)}
    (hr : r∈({p,q}:Finset (CappedCylinder (U:Set P)))) : r∈crit := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact hp
  · exact hq

variable (D : GradientLikeStrip fiveModel g a b crit)
  (hp : p∈crit) (hq : q∈crit) (ha : a≤a₁) (hb : a₂≤b)
  (hpImage : (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' ⊆ g ⁻¹' Ioo a₁ a₂)
  (hqImage : (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' ⊆ g ⁻¹' Ioo a₁ a₂)
  (hclear : ∀ r hr, r ≠ p → r ≠ q → Disjoint
    ((D.chart r hr).χ '' {y | morseNorm 5 y<(D.chart r hr).r₀}) (g ⁻¹' Icc a₁ a₂))

include D hclear in
/-- Every old critical-chart centre in the closed new cut is selected.
The proof uses its actual chi(0) and strictly positive r0. -/
theorem old_centre_selected (r : CappedCylinder (U:Set P)) (hr : r∈crit)
    (hx : g r∈Icc a₁ a₂) : r=p ∨ r=q := by
  by_cases h : r=p
  · exact Or.inl h
  by_cases h' : r=q
  · exact Or.inr h'
  have hc : r∈(D.chart r hr).χ '' {y | morseNorm 5 y<(D.chart r hr).r₀} :=
    ⟨0,by
      change morseNorm 5 (0 : Fin 5→ℝ)<(D.chart r hr).r₀
      simpa only [morseNorm_zero] using (D.chart r hr).hr₀,(D.chart r hr).hχ0⟩
  exact False.elim (Set.disjoint_left.mp (hclear r hr h h') hc hx)

/-- Actual restriction. V, support, rate, charts and rm are literally old.
Only the indexed chart family and numerical unit/neg band are restricted. -/
def restrictedStrip : GradientLikeStrip fiveModel g a₁ a₂ {p,q} where
  V := D.V
  smooth := D.smooth
  compact := D.compact
  rate := D.rate
  chart := fun r hr=>D.chart r (pair_mem hp hq hr)
  disjoint := fun r hr s hs hne=>D.disjoint r (pair_mem hp hq hr) s (pair_mem hp hq hs) hne
  inStrip := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hpImage
    · exact hqImage
  unit := by
    intro x hx hout
    apply D.unit x ⟨ha.trans hx.1,hx.2.trans hb⟩
    intro r hr hball
    by_cases h : r=p
    · subst r
      exact hout p (by simp) hball
    by_cases h' : r=q
    · subst r
      exact hout q (by simp) hball
    exact Set.disjoint_left.mp (hclear r hr h h') hball hx
  neg := by
    intro x hx hn
    apply D.neg x ⟨ha.trans hx.1,hx.2.trans hb⟩
    intro hc
    apply hn
    simpa only [Finset.mem_insert,Finset.mem_singleton] using old_centre_selected D hclear x hc hx
  rm := fun r hr=>D.rm r (pair_mem hp hq hr)
  hrm := fun r hr=>D.hrm r (pair_mem hp hq hr)
  model := fun r hr=>D.model r (pair_mem hp hq hr)

/-- Every single field of the old actual flow is reused, at ALL times and
points, in BOTH models, with literal physical ends/support/stationarity. -/
def restrictedFlow (F : RelativeGradientFlow D) :
    RelativeGradientFlow (restrictedStrip D hp hq ha hb hpImage hqImage hclear) where
  flow := F.flow
  initial := F.initial
  integral := F.integral
  native_integral := F.native_integral
  add := F.add
  smooth := F.smooth
  native_smooth := F.native_smooth
  ends := F.ends
  support := F.support
  stationary := F.stationary

include D hp hq ha hb hpImage hqImage hclear in
/-- The restricted actual D.neg proves endpoint regularity; that neg field
was obtained directly from original D.neg and other-centre clearance. -/
theorem restrictedMorseStrip (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hM : MorseStrip fiveModel g a b) (hcut : a₁<a₂) : MorseStrip fiveModel g a₁ a₂ := by
  let Dp := restrictedStrip D hp hq ha hb hpImage hqImage hclear
  refine ⟨hg,hcut,?_,?_,?_⟩
  · exact hM.compact.of_isClosed_subset (isClosed_Icc.preimage hg.continuous)
      (fun x hx=>⟨ha.trans hx.1,hx.2.trans hb⟩)
  · intro x he hc
    have hx : g x∈Icc a₁ a₂ := by
      rcases he with he | he
      · rw [he]; exact ⟨le_rfl,hcut.le⟩
      · rw [he]; exact ⟨hcut.le,le_rfl⟩
    have hn : x∉({p,q}:Finset (CappedCylinder (U:Set P))) := by
      intro hm
      have hi := Dp.inStrip x hm (Dp.chart x hm).p_mem_image_ball
      rcases he with he | he
      · linarith [hi.1]
      · linarith [hi.2]
    have hnrate := Dp.neg x hx hn
    change mfderiv fiveModel 𝓘(ℝ,ℝ) g x=0 at hc
    change dfV fiveModel g Dp.V x<0 at hnrate
    unfold dfV at hnrate
    rw [hc] at hnrate
    simpa using hnrate
  · intro x hx hc
    exact hM.nondegenerate x ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩ hc

include D hp hq ha hb hpImage hqImage hclear in
/-- Exact critical locus on the smaller OPEN cut, including p=q. -/
theorem restricted_critical_five (x : CappedCylinder (U:Set P)) :
    (g x∈Ioo a₁ a₂ ∧ IsCriticalPointAt fiveModel g x) ↔ x∈({p,q}:Finset _) := by
  let Dp := restrictedStrip D hp hq ha hb hpImage hqImage hclear
  constructor
  · rintro ⟨hx,hc⟩
    by_contra hn
    have hr := Dp.neg x (Ioo_subset_Icc_self hx) hn
    change mfderiv fiveModel 𝓘(ℝ,ℝ) g x=0 at hc
    change dfV fiveModel g Dp.V x<0 at hr
    unfold dfV at hr
    rw [hc] at hr
    simpa using hr
  · intro hx
    exact ⟨Dp.inStrip x hx (Dp.chart x hx).p_mem_image_ball,
      NativeNegativeDualCharts.critical_of_normalChart (Dp.chart x hx)⟩

/-- CP1 actual restriction and CP2 exact basin/good-pair transport.
Proof irrelevance identifies the old membership witnesses in full charts. -/
theorem nativePairRestrictionTarget_holds :
    nativePairRestrictionTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
      (a₁:=a₁) (a₂:=a₂) (crit:=crit) (p:=p) (q:=q) := by
  intro hg hM D F hp hq ha hcut hb hpImage hqImage hclear
  refine ⟨restrictedStrip D hp hq ha hb hpImage hqImage hclear,
    restrictedFlow D hp hq ha hb hpImage hqImage hclear F,
    restrictedMorseStrip D hp hq ha hb hpImage hqImage hclear hg hM hcut,
    rfl,rfl,?_,restricted_critical_five D hp hq ha hb hpImage hqImage hclear,?_,?_,?_⟩
  · intro r hr hrold
    exact ⟨rfl,rfl⟩
  · intro x
    rw [← CancelOriginalMorse.critical_five_iff_native g x]
    exact restricted_critical_five D hp hq ha hb hpImage hqImage hclear x
  · intro r hr hrold
    rfl
  · intro ε hp' hq'
    rfl

#print axioms nativePairRestrictionTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativePairRestrictionCore
