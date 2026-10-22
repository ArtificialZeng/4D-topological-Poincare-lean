import FixedSheetFiniteCoverTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetFiniteCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep CoreReembedding.WhitneyGeneralPosition
open DifferentialGeometry.Topology
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- A real original coincidence supplies the complete buffered data. The
local fixed-sheet producer is consumed internally, not assumed as input. -/
theorem exists_fixed_sheet_cover_data
    (d : ℂ → X) (g : CellBoundary 3 → X)
    (hd : ContMDiff IPlane JFour ∞ d) (hg : ContMDiff SphereModel JFour ∞ g)
    (U : Set ℂ) (hU : IsOpen U) (p : MixedSpace)
    (hmove : p.1 ∈ U) (heq : d p.1 = g p.2)
    (hint : JFour.IsInteriorPoint (d p.1)) :
    Nonempty (FixedSheetCoverData d g U p) := by
  obtain ⟨ρ,V₀,η,hρ,hρc,hρb,hsupp,hV₀,hpV₀,hpair,_hη,_hjoint,_hchoices⟩ :=
    localFixedSheetTarget_holds X d g hd hg U hU p.1 p.2 hmove heq hint
  let e := nativeInteriorChart (d p.1)
  let a := DifferentialGeometry.PartialDiffeomorph.extChartAt MixedModel ∞ p
  have hpa : p ∈ a.source := mem_extChartAt_source p
  obtain ⟨V,hV,hpV,hVV₀,hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=p)) (hV₀.inter a.open_source)
      (singleton_subset_iff.mpr ⟨hpV₀,hpa⟩)
  obtain ⟨W,hW,hpW,hWV,hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=p)) hV (singleton_subset_iff.mpr (hpV (mem_singleton _)))
  have hfB : MapsTo Prod.fst (closure V) (tsupport ρ) := by
    intro q hq
    change q.1 ∈ closure (Function.support ρ)
    apply subset_closure
    change ρ q.1 ≠ 0
    rw [(hpair q (hVV₀ hq).1).1]
    norm_num
  exact ⟨{
    chart := e
    pairChart := a
    bump := ρ
    pairBuffer := V
    pairCore := closure W
    sourceBuffer := tsupport ρ
    smooth_bump := hρ
    compact_support := hρc
    bump_bounds := hρb
    support_permitted := fun z hz => (hsupp hz).1
    open_pairBuffer := hV
    center_in_buffer := hpV (mem_singleton _)
    compact_closure := hVc
    compact_pairCore := hWc
    center_in_core := mem_interior.mpr ⟨W,subset_closure,hW,hpW (mem_singleton _)⟩
    core_subset_buffer := hWV
    pair_chart_safe := fun q hq => (hVV₀ hq).2
    compact_sourceBuffer := hρc
    support_subset_source := subset_rfl
    fst_buffer := hfB
    chart_safe := fun z hz => (hsupp hz).2
    snd_chart_safe := fun q hq => (hpair q (hVV₀ hq).1).2.2
    left_one := fun q hq => (hpair q (hVV₀ hq).1).1 }⟩

#print axioms exists_fixed_sheet_cover_data
end Poincare4D.ActualFixedSheetFiniteCover
