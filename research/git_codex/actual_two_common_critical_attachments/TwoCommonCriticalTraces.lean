import TwoCommonCriticalModel

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.TwoCommonCriticalAttachments
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open OrderedInteriorSlabs NativeCriticalAttachment

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N} {c₁ c₂ η₁ η₂ : ℝ}
variable (A₁ : JointRoundings F c₁ η₁) (A₂ : JointRoundings F c₂ η₂)
  (J₁ : A₁.cut.adjunction≃ₜSublevelSpace g (c₁+A₁.b/4))
  (R : RegularTransport U g (c₁+A₁.b/4) (c₂-A₂.b/4))

variable (J₂ : A₂.cut.adjunction≃ₜSublevelSpace g (c₂+A₂.b/4))

/-- Transport an arbitrary original-W trace through the genuine regular gap,
retaining the whole original second-cell contribution. -/
theorem twoCommonUpper_one_stage_trace
    (Q : Set (CappedCylinder (U:Set P)))
    (hR : ∀x, R.ambient x∈Q ↔ x∈Q)
    (h₂ : ∀z, (J₂ z).val∈Q ↔
      (∃y : A₂.cut.lowerSet, y.val∈Q ∧ z=A₂.cut.lowerCopy y) ∨
      (∃q : A₂.cut.cells, A₂.cut.allCellMap q∈Q ∧ z=A₂.cut.cellCopy q))
    (z : twoCommonModel A₁ A₂ J₁ R) :
    (twoCommonUpperHomeomorph A₁ A₂ J₁ R J₂ z).val∈Q ↔
      (∃y : A₁.cut.adjunction, (J₁ y).val∈Q ∧ z=firstCopy A₁ A₂ J₁ R y) ∨
      (∃q : A₂.cut.cells, A₂.cut.allCellMap q∈Q ∧ z=secondCellCopy A₁ A₂ J₁ R q) := by
  constructor
  · intro hz
    rcases (h₂ (toSecondAdjunction A₁ A₂ J₁ R z)).mp hz with ⟨y,hy,he⟩|⟨q,hq,he⟩
    · let y₁ := (previousRealization A₁ A₂ J₁ R).symm y
      have hprev : (previousRealization A₁ A₂ J₁ R y₁).val∈Q := by
        simpa only [y₁,Homeomorph.apply_symm_apply] using hy
      have hq : (J₁ y₁).val∈Q := by
        rw [previousRealization_point] at hprev
        exact (hR _).mp hprev
      refine Or.inl ⟨y₁,hq,?_⟩
      apply (toSecondAdjunction A₁ A₂ J₁ R).injective
      rw [toSecondAdjunction_first,show previousRealization A₁ A₂ J₁ R y₁=y from
        (previousRealization A₁ A₂ J₁ R).apply_symm_apply y]
      exact he
    · refine Or.inr ⟨q,hq,?_⟩
      apply (toSecondAdjunction A₁ A₂ J₁ R).injective
      rw [toSecondAdjunction_second_cell]
      exact he
  · rintro (⟨y,hy,rfl⟩|⟨q,hq,rfl⟩)
    · apply (h₂ _).mpr
      refine Or.inl ⟨previousRealization A₁ A₂ J₁ R y,?_,rfl⟩
      rw [previousRealization_point]
      exact (hR _).mpr hy
    · exact (h₂ _).mpr (Or.inr ⟨q,hq,rfl⟩)

/-- Complete two-stage trace. In particular, apply this to either original end:
its cells at BOTH critical values remain explicit, rather than being falsely
identified with only the initial lower copy. -/
theorem twoCommonUpper_complete_trace
    (Q : Set (CappedCylinder (U:Set P)))
    (hR : ∀x, R.ambient x∈Q ↔ x∈Q)
    (h₁ : ∀z, (J₁ z).val∈Q ↔
      (∃y : A₁.cut.lowerSet, y.val∈Q ∧ z=A₁.cut.lowerCopy y) ∨
      (∃q : A₁.cut.cells, A₁.cut.allCellMap q∈Q ∧ z=A₁.cut.cellCopy q))
    (h₂ : ∀z, (J₂ z).val∈Q ↔
      (∃y : A₂.cut.lowerSet, y.val∈Q ∧ z=A₂.cut.lowerCopy y) ∨
      (∃q : A₂.cut.cells, A₂.cut.allCellMap q∈Q ∧ z=A₂.cut.cellCopy q))
    (z : twoCommonModel A₁ A₂ J₁ R) :
    (twoCommonUpperHomeomorph A₁ A₂ J₁ R J₂ z).val∈Q ↔
      (∃x : A₁.cut.lowerSet, x.val∈Q ∧ z=firstCopy A₁ A₂ J₁ R (A₁.cut.lowerCopy x)) ∨
      (∃q : A₁.cut.cells, A₁.cut.allCellMap q∈Q ∧ z=firstCopy A₁ A₂ J₁ R (A₁.cut.cellCopy q)) ∨
      (∃q : A₂.cut.cells, A₂.cut.allCellMap q∈Q ∧ z=secondCellCopy A₁ A₂ J₁ R q) := by
  rw [twoCommonUpper_one_stage_trace A₁ A₂ J₁ R J₂ Q hR h₂ z]
  constructor
  · rintro (⟨y,hy,he⟩|hq)
    · rcases (h₁ y).mp hy with ⟨x,hx,hxy⟩|⟨q,hq,hqy⟩
      · exact Or.inl ⟨x,hx,he.trans (congrArg (firstCopy A₁ A₂ J₁ R) hxy)⟩
      · exact Or.inr (Or.inl ⟨q,hq,he.trans (congrArg (firstCopy A₁ A₂ J₁ R) hqy)⟩)
    · exact Or.inr (Or.inr hq)
  · rintro (⟨x,hx,rfl⟩|⟨q,hq,rfl⟩|hq)
    · exact Or.inl ⟨A₁.cut.lowerCopy x,(h₁ _).mpr (Or.inl ⟨x,hx,rfl⟩),rfl⟩
    · exact Or.inl ⟨A₁.cut.cellCopy q,(h₁ _).mpr (Or.inr ⟨q,hq,rfl⟩),rfl⟩
    · exact Or.inr hq

end Poincare4D.TwoCommonCriticalAttachments
