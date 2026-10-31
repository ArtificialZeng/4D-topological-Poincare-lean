import PushOffAggregateTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGPushOffAggregate
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling ActualSameGPushOffCells

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket cap S}
  (G : CompatiblePlumbingData cap S P)

theorem physical_index_mem (delta : ℂ) (i : P.representatives) (side : Bool) :
    physicalIndex G delta (i,side)∈physicalPoints G i delta := by
  cases side <;> simp [physicalIndex,physicalPoints]

theorem physical_index_range (delta : ℂ) :
    range (physicalIndex G delta)=physicalUnion G delta := by
  ext x
  constructor
  · rintro ⟨⟨i,side⟩,rfl⟩
    exact mem_iUnion.mpr ⟨i,physical_index_mem G delta i side⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rcases hi with hl|hr
    · exact ⟨(i,false),hl.symm⟩
    · exact ⟨(i,true),hr.symm⟩

/-- Real geometric injection: same-label sides differ physically; different
labels lie in the actual disjoint original rooms. No center-only argument. -/
theorem physical_index_injective_of_cells (D : SameGPushOffCellsData G) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) D.epsilon) (hne : delta≠0) : Injective (physicalIndex G delta) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ heq
  by_cases hij : i=j
  · subst j
    apply Prod.ext
    · rfl
    · cases b <;> cases c
      · rfl
      · exact False.elim ((D.physical_distinct i delta hd hne) (by simpa [physicalIndex] using heq))
      · exact False.elim ((D.physical_distinct i delta hd hne) (by simpa [physicalIndex] using heq.symm))
      · rfl
  · have hi := physical_index_mem G delta i b
    have hj : physicalIndex G delta (i,b)∈physicalPoints G j delta := by
      rw [heq]
      exact physical_index_mem G delta j c
    exact False.elim (Set.disjoint_left.mp (D.cross_disjoint i j hij delta delta hd hd) hi hj)

theorem physical_union_finite (delta : ℂ) : (physicalUnion G delta).Finite := by
  let : Fintype P.representatives := P.representatives_finite.fintype
  rw [← physical_index_range G delta]
  exact Set.finite_range (physicalIndex G delta)

/-- Numeric count of the literal union of physical X points, including the
empty representative case. The true index injection supplies the count. -/
theorem physical_union_count_of_cells (D : SameGPushOffCellsData G) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) D.epsilon) (hne : delta≠0) :
    (physicalUnion G delta).ncard=2*Nat.card P.representatives := by
  have hBool : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  calc
    (physicalUnion G delta).ncard=(range (physicalIndex G delta)).ncard :=
      congrArg Set.ncard (physical_index_range G delta).symm
    _ = Nat.card (P.representatives × Bool) :=
      Set.ncard_range_of_injective (physical_index_injective_of_cells G D delta hd hne)
    _ = Nat.card P.representatives*Nat.card Bool := Nat.card_prod _ _
    _ = 2*Nat.card P.representatives := by rw [hBool,Nat.mul_comm]

end Poincare4D.ActualSameGPushOffAggregate
#print axioms Poincare4D.ActualSameGPushOffAggregate.physical_union_count_of_cells
