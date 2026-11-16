import H1I2CoreMap
import H1I2Noncompact
import H1I2Prelim
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Pi0 bijectivity passes from the actual core graph to the actual handle tail. -/
theorem endComponents_core_to_tail {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U))
    (Res : HandleResultR2 X N .attach S O) (s : Side)
    (h : EndComponents (sideSet U s) (X ∪ ⋃ i, (S i).disk)) :
    EndComponents (sideSet U s) Res.tail := by
  let C := X ∪ ⋃ i, (S i).disk
  have hCY : C ⊆ Res.tail := by
    intro w hw
    rcases hw with hx | hD
    · exact Res.nested hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hD
      exact interior_subset (Res.core_done i hi)
  obtain ⟨f, hf, hfC, hp, hpV⟩ :=
    global_core_map (neat_isClosed N) Res.closed Res.nested Res.retract_core
  let r : Res.tail → C := fun y => ⟨f y, hfC y⟩
  have hr : Continuous r := hf.subtype_mk _
  have hV : ∀ y : Res.tail, y.val ∈ sideSet U s → (r y).val ∈ sideSet U s := by
    intro y hy
    exact (hpV s y hy).target_mem.2
  apply endComponents_of_pair_map hCY r hr hV
  · intro y
    exact (hp y).joined_subtype.symm
  · intro y
    let k : (Res.tail ∩ sideSet U s : Set (W U)) →
        {w : Res.tail | w.val ∈ sideSet U s} :=
      fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
    have hk : Continuous k :=
      (continuous_subtype_val.subtype_mk _).subtype_mk _
    exact ((hpV s y.val y.property).joined_subtype.map hk).symm
  · exact h

theorem inv2_core_to_tail {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U))
    (Res : HandleResultR2 X N .attach S O)
    (h : Inv2 (X ∪ ⋃ i, (S i).disk)) : Inv2 Res.tail := by
  exact ⟨endComponents_core_to_tail S O Res .bottom h.1,
    endComponents_core_to_tail S O Res .top h.2⟩
/-- Finite compact cores and the actual trace paths preserve no-compact-component. -/
theorem inv1_core_to_tail {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U))
    (Res : HandleResultR2 X N .attach S O)
    (h : Inv1 (X ∪ ⋃ i, (S i).disk)) : Inv1 Res.tail := by
  have hC : IsClosed (X ∪ ⋃ i, (S i).disk) :=
    (neat_isClosed N).union (compact_coresR2 S).isClosed
  have hCY : X ∪ ⋃ i, (S i).disk ⊆ Res.tail := by
    intro w hw
    rcases hw with hx | hD
    · exact Res.nested hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hD
      exact interior_subset (Res.core_done i hi)
  obtain ⟨f, hf, hfC, hp, hpV⟩ :=
    global_core_map (neat_isClosed N) Res.closed Res.nested Res.retract_core
  apply inv1_of_closed_reachable_subset hC hCY h
  intro y
  exact ⟨⟨f y, hfC y⟩, hp y⟩

/-- Both I2 invariants pass from the actual core graph to every handle result. -/
theorem invUpTo_two_core_to_tail {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    (n : ℕ) (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U))
    (Res : HandleResultR2 X N .attach S O)
    (h : InvUpTo 2 n (X ∪ ⋃ i, (S i).disk)) : InvUpTo 2 n Res.tail := by
  rw [invUpTo_two_iff] at h ⊢
  exact ⟨inv1_core_to_tail S O Res h.1, inv2_core_to_tail S O Res h.2⟩
end Poincare4D.H1.Handle.H1I2
