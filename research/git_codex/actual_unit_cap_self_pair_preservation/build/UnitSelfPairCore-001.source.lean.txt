import UnitSelfTransfer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapSelfPairPreservation
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitPolarTwistPatch ActualUnitCapIntegerInsertion
open ActualOriginalSameCapBoundaryFrame

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {O : Set X}
  {E : PolarRoom cap c theta0 beta a O} {m : ℤ} {caller : ℝ}

lemma actual_self_source_pairs (L : UnitCapIntegerInsertionData E m caller)
    (hcol : ∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta))
    (hiso : SourceCollarIsolated cap c beta a O) :
    {p : ℂ × ℂ | p.1∈disk ∧ p.2∈disk ∧ p.1≠p.2 ∧ L.capNew p.1=L.capNew p.2}=
      {p : ℂ × ℂ | p.1∈disk ∧ p.2∈disk ∧ p.1≠p.2 ∧ cap p.1=cap p.2} := by
  ext p
  constructor
  · rintro ⟨hx,hy,hne,hp⟩
    exact ⟨hx,hy,hne,(actual_self_relation L hcol hiso hx hy hne).mp hp⟩
  · rintro ⟨hx,hy,hne,hp⟩
    exact ⟨hx,hy,hne,(actual_self_relation L hcol hiso hx hy hne).mpr hp⟩

theorem unitSelfPairChosenTarget_holds : unitSelfPairChosenTarget := by
  intro X _ _ _ _ cap c theta0 beta a O E m caller L hcol hiso
  refine ⟨{
    relation := fun x hx y hy hne=>actual_self_relation L hcol hiso hx hy hne
    source_pairs := actual_self_source_pairs L hcol hiso
    germs := fun x hx y hy hne hp=>actual_self_germs L hcol hiso hx hy hne hp
    actual_point_equalities := ?_
    native_derivatives := ?_ }⟩
  · intro x hx y hy hne hp
    have hg := actual_self_germs L hcol hiso hx hy hne hp
    exact ⟨hg.1.self_of_nhds,hg.2.self_of_nhds⟩
  · intro x hx y hy hne hp
    have hg := actual_self_germs L hcol hiso hx hy hne hp
    exact ⟨hg.1.mfderiv_eq.trans (by rfl),hg.2.mfderiv_eq.trans (by rfl)⟩
end Poincare4D.ActualUnitCapSelfPairPreservation
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfPairChosenTarget_holds
