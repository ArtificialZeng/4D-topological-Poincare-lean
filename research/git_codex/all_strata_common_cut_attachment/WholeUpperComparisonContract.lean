import AllStrataCriticalComplement

/-! This module states the remaining comparison geometrically on the actual W,
and proves its precise consumer. It does not assert that comparison exists. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.AllStrataCommonCut
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open HCCommonEndCutContract CommonEndCutProducer
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ε η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

namespace CutFamily
variable (T : CutFamily F c ε)

abbrev unionSpace := (T.lowerSet ∪ range T.allCellMap : Set (CappedCylinder (U:Set P)))

/-- The single remaining entire-upper geometric input. Both ends are preserved
setwise in both directions, but their newly attached faces are not erased.
The map fixes an actual whole deep sublevel of the original g. -/
structure WholeUpperComparison (η : ℝ) where
  homeomorph : T.unionSpace ≃ₜ {z : CappedCylinder (U:Set P) | g z≤c+η}
  bottom : ∀z,(homeomorph z).val∈range (ProperCobordism.bottom (U:Set P)) ↔
    z.val∈range (ProperCobordism.bottom (U:Set P))
  top : ∀z,(homeomorph z).val∈range (ProperCobordism.top (U:Set P)) ↔
    z.val∈range (ProperCobordism.top (U:Set P))
  depth : ℝ
  depth_lt : depth < c-T.δ
  fixed : ∀z,g z.val≤depth → (homeomorph z).val=z.val

namespace WholeUpperComparison
variable {T} (G : T.WholeUpperComparison η)

def entireUpper [T2Space P] (hg : Continuous g) :
    T.adjunction ≃ₜ {z : CappedCylinder (U:Set P) | g z≤c+η} :=
  (T.unionHomeomorph hg).trans G.homeomorph

theorem entireUpper_bottom [T2Space P] (hg : Continuous g) (z : T.adjunction) :
    (G.entireUpper hg z).val∈range (ProperCobordism.bottom (U:Set P)) ↔
      (∃x : T.lowerSet,x.val∈range (ProperCobordism.bottom (U:Set P)) ∧ z=T.lowerCopy x) ∨
      (∃p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c,
        ∃q : cellSpace F c (.inr (.inl p)),q.2=0 ∧ z=T.cellCopy ⟨.inr (.inl p),q⟩) :=
  (G.bottom (T.unionHomeomorph hg z)).trans (T.unionHomeomorph_bottom_trace hg z)

theorem entireUpper_top [T2Space P] (hg : Continuous g) (z : T.adjunction) :
    (G.entireUpper hg z).val∈range (ProperCobordism.top (U:Set P)) ↔
      (∃x : T.lowerSet,x.val∈range (ProperCobordism.top (U:Set P)) ∧ z=T.lowerCopy x) ∨
      (∃p : TopAt (f₁:=f₁) (u:=u) (v:=v) c,
        ∃q : cellSpace F c (.inr (.inr p)),q.2=0 ∧ z=T.cellCopy ⟨.inr (.inr p),q⟩) :=
  (G.top (T.unionHomeomorph hg z)).trans (T.unionHomeomorph_top_trace hg z)

theorem entireUpper_deep [T2Space P] (hg : Continuous g) (x : T.lowerSet)
    (hx : g x.val≤G.depth) :
    (G.entireUpper hg (T.lowerCopy x)).val=x.val := by
  change (G.homeomorph (T.unionHomeomorph hg (T.lowerCopy x))).val=x.val
  rw [G.fixed _ (by rwa [T.unionHomeomorph_lower]),T.unionHomeomorph_lower]

theorem entireUpper_inverse_deep [T2Space P] (hg : Continuous g)
    (z : {z : CappedCylinder (U:Set P) | g z≤c+η}) (hz : g z.val≤G.depth) :
    ∃hzlow : g z.val≤c-T.δ,
      (G.entireUpper hg).symm z=T.lowerCopy ⟨z.val,hzlow⟩ := by
  have hzlow : g z.val≤c-T.δ := hz.trans G.depth_lt.le
  refine ⟨hzlow,?_⟩
  apply (G.entireUpper hg).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (G.entireUpper_deep hg ⟨z.val,hzlow⟩ hz).symm

end WholeUpperComparison
end CutFamily
#print axioms CutFamily.WholeUpperComparison.entireUpper
#print axioms CutFamily.WholeUpperComparison.entireUpper_bottom
#print axioms CutFamily.WholeUpperComparison.entireUpper_top
#print axioms CutFamily.WholeUpperComparison.entireUpper_deep
#print axioms CutFamily.WholeUpperComparison.entireUpper_inverse_deep
end Poincare4D.AllStrataCommonCut
