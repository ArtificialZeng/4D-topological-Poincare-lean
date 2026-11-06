import OriginalQtProtectedAmbientDetourTarget
import OriginalQtPipingMiddleRoomCore
import OriginalMarkedTorusSmallNormalExclusionCore
import NativeProtectedNormalAxisDetourCore
import CompactChartAmbientMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtProtectedAmbientDetour
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)
open ManifoldArcRealization (arcSplitLinear)
open ActualOriginalQtPipingMiddleRoom (originalQtPipingMiddleRoomTarget_holds)
open ActualOriginalMarkedTorusSmallNormalExclusion (originalMarkedTorusSmallNormalExclusionTarget_holds)
open ActualNativeProtectedNormalAxisDetour (nativeProtectedNormalAxisDetourTarget_holds)
open ActualCompactChartAmbientExtension (compactChartAmbientExtensionTarget_holds)

/-- Actual original torus avoidance, through the SAME chart, with literal
closed end traces and all protected ambient germs retained. -/
theorem originalQtProtectedAmbientDetourTarget_holds : originalQtProtectedAmbientDetourTarget := by
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let K := closedBall (0 : ℂ) R
  let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
  let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
  dsimp only
  intro F g hWitness S s₀ β γ Q A hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  obtain ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD⟩ :=
    originalQtPipingMiddleRoomTarget_holds T hT w F g hWitness S s₀ β γ Q A
      hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  refine ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD,?_⟩
  let EndAxis := axis '' (Icc 0 a ∪ Icc b 1)
  let MidAxis := axis '' Icc a b
  let Protect := g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S
  have hAxisCont : Continuous axis := by
    change Continuous (fun t : ℝ => ((t : ℂ),(0 : ℂ)))
    exact Complex.continuous_ofReal.prodMk continuous_const
  have hAxisInj : Injective axis := by
    intro s t h
    have e := congrArg (fun x : ℂ × ℂ => x.1.re) h
    exact e
  have hEndC : IsCompact EndAxis :=
    (isCompact_Icc.union isCompact_Icc).image hAxisCont
  have hRange : range qT = Qt := hqRange
  have hQtC : IsCompact Qt := by
    rw [←hRange]
    exact isCompact_range hq.continuous
  let V := A.source ∩ A ⁻¹' Qtᶜ
  let U := thickening δ MidAxis ∩ EndAxisᶜ
  have hVOpen : IsOpen V :=
    A.contMDiffOn.continuousOn.isOpen_inter_preimage A.open_source hQtC.isClosed.isOpen_compl
  have hUOpen : IsOpen U := isOpen_thickening.inter hEndC.isClosed.isOpen_compl
  have hURoom : U ⊆ cthickening δ MidAxis := by
    intro x hx
    exact thickening_subset_cthickening δ MidAxis hx.1
  have hUA : U ⊆ A.source := fun x hx => (hRoom (hURoom hx)).1
  have hVA : V ⊆ A.source := inter_subset_left
  have hWhole : axis '' Icc (0 : ℝ) 1 ⊆ A.source := by
    rintro _ ⟨t,ht,rfl⟩
    exact (hAxis t ht).1
  have hBad : ∀ s ∈ Icc (0 : ℝ) 1, axis s ∉ V → axis s ∈ U := by
    intro s hs hnot
    have hQt : A (axis s) ∈ Qt := by
      by_contra h
      exact hnot ⟨(hAxis s hs).1,h⟩
    have hNotEnd : s ∉ Icc 0 a ∪ Icc b 1 := by
      intro he
      apply disjoint_left.mp hEnd (mem_image_of_mem (β ∘ γ) he)
      rwa [(hAxis s hs).2] at hQt
    have hsa : a < s := by
      by_contra h
      exact hNotEnd (Or.inl ⟨hs.1,le_of_not_gt h⟩)
    have hsb : s < b := by
      by_contra h
      exact hNotEnd (Or.inr ⟨le_of_not_gt h,hs.2⟩)
    refine ⟨self_subset_thickening hδ MidAxis (mem_image_of_mem axis ⟨hsa.le,hsb.le⟩),?_⟩
    rintro ⟨t,ht,heq⟩
    exact hNotEnd (hAxisInj heq ▸ ht)
  have hNormal : ∀ ε : ℝ, 0 < ε → ∃ n : Fin 3 → ℝ,
      ‖arcSplitLinear.symm (0,n)‖ < ε ∧
      ∀ x ∈ A.source, (arcSplitLinear x).2 = n → x ∈ V := by
    intro ε hε
    obtain ⟨n,hn,hExclude⟩ := originalMarkedTorusSmallNormalExclusionTarget_holds T hT w A ε hε
    refine ⟨n,hn,?_⟩
    intro x hx hnx
    exact ⟨hx,fun hqt => hExclude x hx hqt hnx⟩
  obtain ⟨P,Φ,hPC,hPU,hΦ,hΦI,hΦ0,hFix,hTerminal,hFirst,hMaps⟩ :=
    nativeProtectedNormalAxisDetourTarget_holds A.source U V A.open_source hUOpen hVOpen
      hUA hVA hWhole hBad hNormal
  have hPRoom : P ⊆ cthickening δ MidAxis := hPU.trans hURoom
  have hPA : P ⊆ A.source := hPU.trans hUA
  have hPEnd : Disjoint P EndAxis := disjoint_left.mpr fun x hx he => (hPU hx).2 he
  have hPhysical : Disjoint (A '' P) Protect := hRoomD.mono_left (by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_image_of_mem A (hPRoom hx))
  have hImageSub : A '' P ⊆ Protectᶜ := by
    intro x hx hp
    exact disjoint_left.mp hPhysical hx hp
  obtain ⟨D⟩ := compactChartAmbientExtensionTarget_holds (ieSet T v) A Φ hΦ hΦI hΦ0
    P hPC hPA hFix Protectᶜ hImageSub
  have hGerms : ∀ t x, x ∈ Protect →
      (fun y => D.H t y) =ᶠ[𝓝 x] id ∧ (fun y => (D.H t).symm y) =ᶠ[𝓝 x] id := by
    intro t x hx
    have hout : x ∉ A '' P := fun h => disjoint_left.mp hPhysical h hx
    have hnb := D.support_closed.isOpen_compl.mem_nhds hout
    constructor
    · filter_upwards [hnb] with y hy
      exact (D.outside_support t y hy).1
    · filter_upwards [hnb] with y hy
      exact (D.outside_support t y hy).2
  have hEndFixed : ∀ t s, s ∈ Icc 0 a ∪ Icc b 1 →
      D.H t (β (γ s)) = β (γ s) ∧ (D.H t).symm (β (γ s)) = β (γ s) := by
    intro t s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := by
      rcases hs with hs | hs
      · exact ⟨hs.1,hs.2.trans (hab.le.trans hb.le)⟩
      · exact ⟨(ha.le.trans hab.le).trans hs.1,hs.2⟩
    have hnot : A (axis s) ∉ A '' P := by
      rintro ⟨x,hx,he⟩
      have hxEq := A.injOn (hPA hx) (hAxis s hs01).1 he
      have hxEnd : x ∈ EndAxis := hxEq.symm ▸ mem_image_of_mem axis hs
      exact disjoint_left.mp hPEnd hx hxEnd
    rw [←(hAxis s hs01).2]
    exact D.outside_support t (A (axis s)) hnot
  have hFinal : ∀ s ∈ Icc (0 : ℝ) 1, D.H 1 (β (γ s)) ∉ Qt := by
    intro s hs
    rw [←(hAxis s hs).2,D.conjugate 1 (axis s) (hAxis s hs).1]
    exact (hTerminal s hs).2
  exact ⟨P,Φ,D.H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,
    D.joint_forward,D.joint_inverse,D.initial,D.chart_formula,D.inverse_chart_formula,
    fun t x hx => ⟨D.conjugate t x hx,D.conjugate_inverse t x hx⟩,
    D.support_compact,hPhysical,D.outside_support,hGerms,hEndFixed,hFinal⟩

end Poincare4D.ActualOriginalQtProtectedAmbientDetour

#print axioms Poincare4D.ActualOriginalQtProtectedAmbientDetour.originalQtProtectedAmbientDetourTarget_holds
