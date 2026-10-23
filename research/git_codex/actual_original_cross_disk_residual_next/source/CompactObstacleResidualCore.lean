import CompactObstacleResidualTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalCrossDiskResidualNext
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ManifoldRelativeImmersion SameRichCollarGenericDisk
open ActualCollarImmersionBridge ActualProtectedDiskReplacement CollarFillingInsertion

/-- The closed finite union of the actual compact image obstacles gives one
open frontier neighborhood. The retained collar has compact closure in it. -/
theorem compactObstacleResidualTarget_holds : compactObstacleResidualTarget := by
  intro X _ _ ι _ d hd e K he hK havoid Ω hΩ hΓΩ
  let Z : Set X := ⋃ i, e i '' K i
  have hZ : IsCompact Z := isCompact_iUnion (fun i => (hK i).image (he i))
  let G : Set ℂ := Ω ∩ d ⁻¹' Zᶜ
  have hG : IsOpen G := hΩ.inter (hZ.isClosed.isOpen_compl.preimage hd)
  have hΓG : planeCoordinates ⁻¹' frontier lens ⊆ G := by
    intro z hz
    refine ⟨hΓΩ hz, ?_⟩
    intro hhit
    obtain ⟨i,hi⟩ := mem_iUnion.mp hhit
    exact havoid i z hz hi
  have hfront : IsCompact (frontier lens) :=
    isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz => isClosed_lens.closure_eq ▸ hz.1)
  obtain ⟨V,hVo,hVf,hVG,hVc⟩ := exists_open_between_and_isCompact_closure
    (compact_coordinate_preimage hfront) hG hΓG
  have hclosedAvoid (i : ι) (z : ℂ) (hz : z∈closure V) : d z∉e i '' K i := by
    intro hhit
    exact (hVG hz).2 (mem_iUnion.mpr ⟨i,hhit⟩)
  have hRi : ((planeCoordinates ⁻¹' lens) \ V) ⊆ planeCoordinates ⁻¹' interior lens := by
    intro z hz
    by_contra hzi
    exact hz.2 (hVf ⟨subset_closure hz.1,hzi⟩)
  have hfixed (β : ℂ → X)
      (hrep : RelativeReplacement d β ((planeCoordinates ⁻¹' interior lens) \ closure V)) :
      EqOn β d (closure V) := by
    rcases hrep with ⟨_,D,_,_,_,H,hH,hfix⟩
    intro z hz
    exact (hH z).2.symm.trans (hfix 1 z (fun hU => hU.2 hz))
  refine ⟨⟨V,hVo,hVf,fun z hz => (hVG hz).1,hVc,?_,
    (compact_coordinate_preimage isCompact_lens).diff hVo,hRi,
    (isOpen_interior.preimage planeCoordinates.continuous).sdiff isClosed_closure,
    ?_,hfixed,?_⟩⟩
  · intro i
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hhit
    exact hclosedAvoid i z hz hhit
  · intro i z hz hhit
    have hn : z∉closure V := fun hc => hclosedAvoid i z hc hhit
    have hres : z∈(planeCoordinates ⁻¹' lens) \ V :=
      ⟨hz,fun hv => hn (subset_closure hv)⟩
    exact ⟨hres,hRi hres,hn⟩
  · intro β hrep i z hz hhit
    refine ⟨hz,?_⟩
    intro hv
    have hcl := subset_closure hv
    have heq := hfixed β hrep hcl
    exact hclosedAvoid i z hcl (heq ▸ hhit)

/-- Consume the original ProtectedGenericDisk record, no new geometric
position or successful residual input. Its native smooth beta is unchanged. -/
theorem originalProtectedCrossResidualTarget_holds : originalProtectedCrossResidualTarget := by
  intro X _ _ _ _ r s O T Q S a b A C F N B ι _ e K he hK havoid
  exact compactObstacleResidualTarget_holds X ι B.beta B.smooth.continuous e K
    (fun i => (he i).continuous) hK havoid
    (planeCoordinates ⁻¹' interior B.K)
    (isOpen_interior.preimage planeCoordinates.continuous)
    (fun z hz => B.frontier_K hz)

end Poincare4D.ActualOriginalCrossDiskResidualNext
#print axioms Poincare4D.ActualOriginalCrossDiskResidualNext.compactObstacleResidualTarget_holds
#print axioms Poincare4D.ActualOriginalCrossDiskResidualNext.originalProtectedCrossResidualTarget_holds
