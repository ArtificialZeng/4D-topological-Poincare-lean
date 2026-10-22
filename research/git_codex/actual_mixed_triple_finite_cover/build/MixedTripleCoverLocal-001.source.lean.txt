import ActualMixedTripleBumps

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleFiniteCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualMixedTripleExclusion ActualFixedSheetTransverseStep
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual original mixed coincidences supply two disjoint bumps, the native
target chart, an actual six-dimensional source chart and whole compact core. -/
theorem exists_original_mixed_triple_data
    (d : ℂ → X) (g : CellBoundary 3 → X)
    (hd : ContMDiff IPlane JFour ∞ d) (hg : ContMDiff SphereModel JFour ∞ g)
    (U : Set ℂ) (hU : IsOpen U) (q : MixedTriple)
    (hx : q.1∈U) (hy : q.2.1∈U) (hne : q.1≠q.2.1)
    (hexy : d q.1=d q.2.1) (heqs : d q.1=g q.2.2)
    (hint : JFour.IsInteriorPoint (d q.1)) :
    Nonempty (MixedTripleCoverData d g U q) := by
  obtain ⟨ρ,η,W₀,hW₀⟩ := exists_two_actual_mixed_bumps d g hd hg U hU q
    hx hy hne hexy heqs hint
  let e := nativeInteriorChart (d q.1)
  let a := DifferentialGeometry.PartialDiffeomorph.extChartAt MixedTripleModel ∞ q
  have hqa : q∈a.source := mem_extChartAt_source q
  obtain ⟨V,hV,hqV,hVV₀,hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=q)) (hW₀.open_region.inter a.open_source)
    (singleton_subset_iff.mpr ⟨hW₀.centre,hqa⟩)
  obtain ⟨W,hW,hqW,hWV,hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=q)) hV (singleton_subset_iff.mpr (hqV (mem_singleton _)))
  let C := tsupport ρ ∪ tsupport η
  have hlocal : ∀ r∈V, ρ r.1=1 ∧ η r.1=0 ∧ ρ r.2.1=0 ∧ η r.2.1=1 ∧
      d r.1∈e.source ∧ d r.2.1∈e.source ∧ g r.2.2∈e.source :=
    fun r hr => hW₀.local_data r (hVV₀ (subset_closure hr)).1
  refine ⟨{
    chart := e, pairChart := a, leftBump := ρ, rightBump := η,
    buffer := V, core := closure W, sourceBuffer := C,
    smooth_left := hW₀.smooth_left, smooth_right := hW₀.smooth_right,
    compact_left := hW₀.compact_left, compact_right := hW₀.compact_right,
    bounds := hW₀.bounds, disjoint := hW₀.disjoint,
    support_left_permitted := fun z hz => (hW₀.support_left hz).1,
    support_right_permitted := fun z hz => (hW₀.support_right hz).1,
    compact_source := hW₀.compact_left.isCompact.union hW₀.compact_right.isCompact,
    support_left_buffer := subset_union_left,
    support_right_buffer := subset_union_right,
    source_safe := ?_, open_buffer := hV, compact_core := hWc,
    center_core := mem_interior.mpr ⟨W,subset_closure,hW,hqW (mem_singleton _)⟩,
    core_buffer := hWV,
    core_chart := fun r hr => (hVV₀ (subset_closure (hWV hr))).2,
    first_buffer := ?_, second_buffer := ?_,
    fixed_sphere_safe := fun r hr => (hlocal r hr).2.2.2.2.2.2,
    plateau := fun r hr => ⟨(hlocal r hr).1,(hlocal r hr).2.1,
      (hlocal r hr).2.2.1,(hlocal r hr).2.2.2.1⟩ }⟩
  · intro z hz
    rcases hz with hz | hz
    · exact (hW₀.support_left hz).2
    · exact (hW₀.support_right hz).2
  · intro r hr
    apply Or.inl
    apply subset_closure
    change ρ r.1≠0
    rw [(hlocal r hr).1]
    norm_num
  · intro r hr
    apply Or.inr
    apply subset_closure
    change η r.2.1≠0
    rw [(hlocal r hr).2.2.2.1]
    norm_num

end Poincare4D.ActualMixedTripleFiniteCover
