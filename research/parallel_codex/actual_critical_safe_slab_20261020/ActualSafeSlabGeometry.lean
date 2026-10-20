import OriginalSafeSlabRadii

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalSafeSlab
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalShellField ActualCriticalBeltBarrier
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ActualSmoothMorseNormalProducts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {c : ℝ}

/-- The literal original asymmetric incoming-to-outgoing closed height slab. -/
def criticalSlab (Dq : MorseChart 5 2 two_le_five c fiveModel g) :
    Set (CappedCylinder (U:Set P)) := g ⁻¹' Icc (c-handleHeight Dq) (c+handleHeight Dq/2)

/-- Remove precisely the ORIGINAL open chart rb-ball. -/
def safeSlab (Dq : MorseChart 5 2 two_le_five c fiveModel g) (ρ : ℝ) :
    Set (CappedCylinder (U:Set P)) :=
  criticalSlab Dq \ openChartBall Dq (barrierRadius Dq ρ)

/-- Closed matching annulus in the SAME chart, cut by the SAME physical slab. -/
def matchingAnnulus (Dq : MorseChart 5 2 two_le_five c fiveModel g) (ρ : ℝ) :
    Set (CappedCylinder (U:Set P)) :=
  closedChartAnnulus Dq (innerShellRadius Dq ρ) (outerShellRadius Dq ρ) ∩ criticalSlab Dq

omit [T2Space P] in
theorem slab_upper_eq_original_beltEnergy (Dq : MorseChart 5 2 two_le_five c fiveModel g) :
    c+handleHeight Dq/2 = c+(handleRadius Dq)^2/2 := by
  rw [handleHeight_eq_radius_sq]

omit [T2Space P] in
theorem criticalSlab_closed (D₀ : OriginalMorseData U g f₀ f₁)
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) : IsClosed (criticalSlab Dq) :=
  isClosed_Icc.preimage D₀.smooth.continuous

omit [T2Space P] in
theorem criticalSlab_compact (D₀ : OriginalMorseData U g f₀ f₁)
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) : IsCompact (criticalSlab Dq) :=
  (D₀.sublevels (c+handleHeight Dq/2)).of_isClosed_subset
    (criticalSlab_closed D₀ Dq) (fun _ hx => hx.2)

omit [T2Space P] in
theorem safeSlab_compact (D₀ : OriginalMorseData U g f₀ f₁)
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq) : IsCompact (safeSlab Dq ρ) :=
  (criticalSlab_compact D₀ Dq).diff
    (isOpen_openChartBall Dq (barrierRadius_lt_chart_radii Dq hρ hρr).1.le)

theorem safeSlab_closed (D₀ : OriginalMorseData U g f₀ f₁)
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq) : IsClosed (safeSlab Dq ρ) :=
  (safeSlab_compact D₀ Dq hρ hρr).isClosed

omit [T2Space P] in
theorem matchingAnnulus_compact (D₀ : OriginalMorseData U g f₀ f₁)
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq) : IsCompact (matchingAnnulus Dq ρ) :=
  (closedChartAnnulus_compact Dq (outerShellRadius_lt_chartRadii Dq hρ hρr).1.le).inter_right
    (criticalSlab_closed D₀ Dq)

theorem matchingAnnulus_closed (D₀ : OriginalMorseData U g f₀ f₁)
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq) : IsClosed (matchingAnnulus Dq ρ) :=
  (matchingAnnulus_compact D₀ Dq hρ hρr).isClosed

omit [T2Space P] in
/-- Actual normal form and the exact asymmetric slab force both components
nonzero throughout the closed matching annulus. No model regularity or desired
shell containment certificate is supplied as a premise. -/
theorem matchingAnnulus_subset_actualShell
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq) :
    matchingAnnulus Dq ρ ⊆ actualShell Dq := by
  rintro x ⟨⟨y,hy,rfl⟩,hheight⟩
  have ho := shellRadii_order Dq hρ hρr
  have hn : 0 ≤ morseNorm 5 y := norm_nonneg _
  have hlow : 2*handleHeight Dq < morseNorm 5 y^2 := by
    nlinarith [innerShellRadius_pos Dq ρ,hy.1]
  have hbound : morseNorm 5 y^2 < (chartComplementRadius Dq)^2 := by
    nlinarith [chartComplementRadius_pos Dq,hy.2,outerShellRadius_pos Dq ρ]
  have hnf := Dq.normalForm_on y (norm_le_chartRadius_of_sq_lt Dq hbound)
  rw [morseNormalForm_split] at hnf
  have htotal := morseNorm_sq_eq_negPart_add_posPart two_le_five y
  have hleft := hheight.1
  have hright := hheight.2
  refine ⟨y,⟨hbound,?_,?_⟩,rfl⟩
  · change negPart two_le_five y ≠ 0
    intro hz
    have hzero : ‖negPart two_le_five y‖^2=0 := by rw [hz,norm_zero];norm_num
    nlinarith [attachingHeight_pos Dq]
  · change posPart two_le_five y ≠ 0
    intro hz
    have hzero : ‖posPart two_le_five y‖^2=0 := by rw [hz,norm_zero];norm_num
    nlinarith

/-- A genuine singleton condition on POINTS of the original closed slab.
Punctured critical-VALUE isolation alone does not imply this premise. -/
def NativeSlabSingleton (Dq : MorseChart 5 2 two_le_five c fiveModel g) : Prop :=
  ∀x∈criticalSlab Dq, IsCriticalPointAt nativeModel g x → x=Dq.χ 0

omit [T2Space P] in
theorem safeSlab_native_noncritical
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) {ρ : ℝ}
    (hOnly : NativeSlabSingleton Dq) :
    ∀x∈safeSlab Dq ρ, ¬IsCriticalPointAt nativeModel g x := by
  intro x hx hcrit
  apply hx.2
  rw [hOnly x hx.1 hcrit]
  exact chart_zero_mem_openChartBall Dq (barrierRadius_pos Dq ρ)

omit [T2Space P] in
theorem incoming_set_subset_safeSlab
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) (ρ : ℝ)
    (S : Set (CappedCylinder (U:Set P)))
    (hlevel : ∀x∈S,g x=c-handleHeight Dq)
    (havoid : Disjoint S (closedChartBall Dq (barrierRadius Dq ρ))) :
    S ⊆ safeSlab Dq ρ := by
  intro x hx
  refine ⟨?_,?_⟩
  · change g x ∈ Icc (c-handleHeight Dq) (c+handleHeight Dq/2)
    rw [hlevel x hx]
    exact ⟨le_rfl,by linarith [attachingHeight_pos Dq]⟩
  · intro hball
    exact (Set.disjoint_left.mp havoid hx)
      (openChartBall_subset_closedChartBall Dq _ hball)


omit [T2Space P] in
theorem chart_zero_original_height (Dq : MorseChart 5 2 two_le_five c fiveModel g) :
    g (Dq.χ 0)=c := by
  have hz : morseNorm 5 (0:MorseModel 5) ≤ Dq.R := by
    simpa [morseNorm] using Dq.radius_pos.le
  have h := Dq.normalForm_on 0 hz
  rw [morseNormalForm_split] at h
  have hn : negPart two_le_five (0:MorseModel 5)=0 := (negPartCLM two_le_five).map_zero
  have hp : posPart two_le_five (0:MorseModel 5)=0 := (posPartCLM two_le_five).map_zero
  simpa only [hn,hp,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),sub_self,mul_zero,add_zero] using h

omit [T2Space P] in
/-- Existing distinct-critical-value realizations plus a real punctured gap
supply singleton POINT isolation when the SAME chart's literal slab fits
inside that gap. No chart of an old function is transferred to a rebuilt one. -/
theorem nativeSlabSingleton_of_puncturedGap_injective
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) {δ : ℝ}
    (hwindow : handleHeight Dq < δ)
    (hgap : ∀t:ℝ, |t-c|<δ → t≠c →
      ∀x, g x=t → ¬IsCriticalPointAt nativeModel g x)
    (hinj : Set.InjOn g {x | IsCriticalPointAt nativeModel g x})
    (hcenter : IsCriticalPointAt nativeModel g (Dq.χ 0)) : NativeSlabSingleton Dq := by
  intro x hx hcrit
  have hbound : |g x-c|<δ := by
    apply abs_lt.mpr
    constructor <;> linarith [hx.1,hx.2,attachingHeight_pos Dq]
  have hvalue : g x=c := by
    by_contra hne
    exact hgap (g x) hbound hne x rfl hcrit
  exact hinj hcrit hcenter (hvalue.trans (chart_zero_original_height Dq).symm)

end Poincare4D.ActualCriticalSafeSlab
