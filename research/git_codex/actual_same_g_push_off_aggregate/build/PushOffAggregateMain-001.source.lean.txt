import PushOffAggregateCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGPushOffAggregate
open ActualSameGPushOffCells

theorem pushOffAggregateFromCellsTarget_holds : pushOffAggregateFromCellsTarget := by
  intro X _ _ _ _ cap S P G D delta hd hne
  exact ⟨{
    index_injective := physical_index_injective_of_cells G D delta hd hne
    range_eq_union := physical_index_range G delta
    finite := physical_union_finite G delta
    count := physical_union_count_of_cells G D delta hd hne
  }⟩

/-- Supply the actual cells D internally, retaining that SAME D for every
small nonzero delta; the original G and all physical point labels are fixed. -/
theorem pushOffAggregateActualTarget_holds : pushOffAggregateActualTarget := by
  intro X _ _ _ _ cap S P G
  obtain ⟨D⟩ := sameGPushOffCellsTarget_holds X cap S P G
  exact ⟨D,fun delta hd hne => pushOffAggregateFromCellsTarget_holds X cap S P G D delta hd hne⟩

end Poincare4D.ActualSameGPushOffAggregate
#print axioms Poincare4D.ActualSameGPushOffAggregate.pushOffAggregateFromCellsTarget_holds
#print axioms Poincare4D.ActualSameGPushOffAggregate.pushOffAggregateActualTarget_holds
