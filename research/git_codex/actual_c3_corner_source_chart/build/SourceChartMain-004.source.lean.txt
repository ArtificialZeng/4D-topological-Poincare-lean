import SourceChartCore
import RadiusMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3CornerSourceChart
open Set Metric Function Filter Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualC3CornerRadiusHomeomorph
open ActualThirdCoreTrack (radialSource)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas.Incoming (ieSet)

def radiusDomain : TopologicalSpace.Opens (ℝ×ℝ) := ⟨radiusSource,radiusSource_isOpen⟩
def radiusRange : TopologicalSpace.Opens (ℝ×ℝ) := ⟨radiusTarget,radiusTarget_isOpen⟩
lemma radiusDomain_nonempty : Nonempty radiusDomain := ⟨⟨(1/8,1/8),by norm_num [radiusDomain,radiusSource]⟩⟩
lemma radiusRange_nonempty : Nonempty radiusRange := ⟨⟨(7/64,7/64),by norm_num [radiusRange,radiusTarget]⟩⟩

/-- The inverse radius map as an honest open partial homeomorphism. -/
def radiusCoords : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ) :=
  (radiusRange.openPartialHomeomorphSubtypeCoe radiusRange_nonempty).symm.trans
    (radiusHomeomorph.symm.toOpenPartialHomeomorph.trans
      (radiusDomain.openPartialHomeomorphSubtypeCoe radiusDomain_nonempty))
lemma radiusCoords_source : radiusCoords.source=radiusTarget := by
  ext y
  change (y ∈ (radiusRange.openPartialHomeomorphSubtypeCoe radiusRange_nonempty).target ∧ True ∧ True) ↔ y∈radiusTarget
  simp only [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target, and_true]
  rfl
lemma radiusCoords_apply (y : ℝ×ℝ) (hy : y∈radiusTarget) : radiusCoords y=radiusInverse y := by
  have h : (((radiusRange.openPartialHomeomorphSubtypeCoe radiusRange_nonempty).symm y):ℝ×ℝ)=y :=
    (radiusRange.openPartialHomeomorphSubtypeCoe radiusRange_nonempty).right_inv (by simpa using (show y∈radiusRange from hy))
  change radiusInverse (((radiusRange.openPartialHomeomorphSubtypeCoe radiusRange_nonempty).symm y):ℝ×ℝ)=_
  rw [h]

/-- The ORIGINAL glued disk acquires an open source chart containing the corner.
This is a local topological reparameterization, with no global smoothness claim. -/
theorem sourceChartTarget_holds : sourceChartTarget := by
  intro T w _hsign
  obtain ⟨_,_,_,f,hcont,hf,_⟩ := originalDiskSourceTarget_holds T w
  obtain ⟨ψ,hsrc,hψ⟩ := quotient_chart_of_singleton_fibers
    (originalDiskGluing T w) (diskGluing_quotient T w) (originalCornerChart T w)
    (corner_singleton_fibers T w)
  have hsrc' : ψ.source=radiusSource := hsrc.trans (originalCornerChart_source T w)
  let η := radiusCoords.trans ψ
  have hηsrc : η.source=radiusTarget := by
    ext y
    change (y∈radiusCoords.source ∧ radiusCoords y∈ψ.source) ↔ _
    rw [radiusCoords_source,hsrc']
    constructor
    · exact And.left
    · intro hy
      exact ⟨hy,by rw [radiusCoords_apply y hy]; exact radiusInverse_mem hy⟩
  have hηapply : ∀ y∈radiusTarget,
      η y=originalDiskGluing T w (originalCornerChart T w (radiusInverse y)) := by
    intro y hy
    change ψ (radiusCoords y)=_
    rw [radiusCoords_apply y hy,hψ]
  refine ⟨f,η,hcont,hf,hηsrc,?_,?_,?_⟩
  · rw [hηsrc]
    norm_num [radiusTarget]
  · intro y hy
    have hy' : y∈radiusTarget := hηsrc ▸ hy
    have hx : radiusInverse y∈(originalCornerChart T w).source :=
      (originalCornerChart_source T w).symm ▸ radiusInverse_mem hy'
    obtain ⟨h0,h1,hχ⟩ := originalCornerChart_form T w _ hx
    rw [hηapply y hy',hχ]
    rfl
  · intro y hy
    have hy' : y∈radiusTarget := hηsrc ▸ hy
    have hx : radiusInverse y∈(originalCornerChart T w).source :=
      (originalCornerChart_source T w).symm ▸ radiusInverse_mem hy'
    obtain ⟨h0,h1,hχ⟩ := originalCornerChart_form T w _ hx
    exact ⟨h0,h1,by rw [hηapply y hy',hf,hχ]⟩

end Poincare4D.ActualC3CornerSourceChart
#print axioms Poincare4D.ActualC3CornerSourceChart.sourceChartTarget_holds
