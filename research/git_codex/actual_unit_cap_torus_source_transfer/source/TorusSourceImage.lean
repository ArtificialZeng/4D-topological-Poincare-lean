import TorusSourceGeometry
import Mathlib.Logic.Equiv.Set

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapTorusSourceTransfer
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitPolarTwistPatch ActualUnitCapCurvedTorusIncidence ActualUnitCapGenuineTorusCount

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

def sourceModelEquiv (L : UnitCapIntegerInsertionData E m caller) (hbeta : ‖beta‖=1) :
    physicalTorusSources L ≃ modelTorusHits beta L.P.epsilon m :=
  Set.equivOfEq (sources_eq_model L hbeta)

def sourceImageEquiv (L : UnitCapIntegerInsertionData E m caller) :
    physicalTorusSources L ≃ physicalTorusImages L :=
  Equiv.Set.imageOfInjOn (fun q : Plane=>L.capNew (unitSource theta0 L.P.epsilon q))
    (physicalTorusSources L) (physical_sources_injOn L)

def modelImageEquiv (L : UnitCapIntegerInsertionData E m caller) (hbeta : ‖beta‖=1) :
    modelTorusHits beta L.P.epsilon m ≃ physicalTorusImages L :=
  (sourceModelEquiv L hbeta).symm.trans (sourceImageEquiv L)

theorem sourceModelEquiv_value (L : UnitCapIntegerInsertionData E m caller) (hbeta : ‖beta‖=1)
    (q : physicalTorusSources L) : (sourceModelEquiv L hbeta q).val=q.val := rfl

theorem modelImageEquiv_value (L : UnitCapIntegerInsertionData E m caller) (hbeta : ‖beta‖=1)
    (q : modelTorusHits beta L.P.epsilon m) :
    (modelImageEquiv L hbeta q).val=L.capNew (unitSource theta0 L.P.epsilon q.val) := rfl

theorem finite_sets_iff_of_equiv {A B : Type*} (s : Set A) (t : Set B) (e : s ≃ t) :
    s.Finite ↔ t.Finite := by
  constructor
  · intro h
    have : Finite s := Set.finite_coe_iff.mpr h
    have : Finite t := Finite.of_equiv s e
    exact Set.toFinite _
  · intro h
    have : Finite t := Set.finite_coe_iff.mpr h
    have : Finite s := Finite.of_equiv t e.symm
    exact Set.toFinite _

theorem unitTorusSourceImageTarget_holds : unitTorusSourceImageTarget := by
  intro X _ _ _ _ cap c theta0 beta a U E m caller L hbeta
  refine ⟨⟨sourceModelEquiv L hbeta,sourceModelEquiv_value L hbeta⟩,
    ⟨modelImageEquiv L hbeta,modelImageEquiv_value L hbeta⟩,?_,?_,?_,?_⟩
  · exact finite_sets_iff_of_equiv _ _ (sourceModelEquiv L hbeta)
  · exact finite_sets_iff_of_equiv _ _ (modelImageEquiv L hbeta).symm
  · exact Nat.card_congr (sourceModelEquiv L hbeta)
  · exact Nat.card_congr (modelImageEquiv L hbeta).symm
end Poincare4D.ActualUnitCapTorusSourceTransfer
#print axioms Poincare4D.ActualUnitCapTorusSourceTransfer.sourceImageEquiv
#print axioms Poincare4D.ActualUnitCapTorusSourceTransfer.unitTorusSourceImageTarget_holds
