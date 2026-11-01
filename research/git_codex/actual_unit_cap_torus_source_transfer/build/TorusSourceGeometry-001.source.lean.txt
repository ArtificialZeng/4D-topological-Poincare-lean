import TorusSourceTransferTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapTorusSourceTransfer
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitPolarTwistPatch ActualUnitCapCurvedTorusIncidence ActualUnitCapGenuineTorusCount
open ActualIntegerFrequencyTwistPatch

theorem reading_zero_iff (beta : ℂ) (epsilon : ℝ) (m : ℤ) (q : Plane) :
    torusReading beta epsilon m q=(0,0) ↔ curvedTorusEquation beta epsilon m q := by
  simp only [torusReading,curvedTorusEquation,Prod.mk.injEq]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

theorem sources_eq_model (L : UnitCapIntegerInsertionData E m caller) (hbeta : ‖beta‖=1) :
    physicalTorusSources L=modelTorusHits beta L.P.epsilon m := by
  ext q
  constructor
  · rintro ⟨hq,hv,ht⟩
    refine ⟨hq,hv,?_⟩
    exact (reading_zero_iff beta L.P.epsilon m q).mpr
      ((actual_unit_cap_curved_torus_incidence X cap c theta0 beta a U E m caller L hbeta q hq).mp ht)
  · rintro ⟨hq,hv,ht⟩
    refine ⟨hq,hv,?_⟩
    exact (actual_unit_cap_curved_torus_incidence X cap c theta0 beta a U E m caller L hbeta q hq).mpr
      ((reading_zero_iff beta L.P.epsilon m q).mp ht)

/-- The actual SAME-L rectangle formula transfers the actual patch embedding.
No new physical-injection success premise is supplied. -/
theorem physical_rectangle_injective (L : UnitCapIntegerInsertionData E m caller) :
    Injective (fun q : ClosedBoundaryTwistPatch.rectangle =>
      L.capNew (unitSource theta0 L.P.epsilon q.val)) := by
  intro q p h
  apply L.P.patch_embedding.injective
  change physicalPatch E L.P.epsilon m q.val=physicalPatch E L.P.epsilon m p.val
  rw [←L.rectangle_formula q.val q.property,←L.rectangle_formula p.val p.property]
  exact h

theorem physical_sources_injOn (L : UnitCapIntegerInsertionData E m caller) :
    InjOn (fun q : Plane=>L.capNew (unitSource theta0 L.P.epsilon q)) (physicalTorusSources L) := by
  intro q hq p hp h
  have hs : (⟨q,hq.1⟩ : ClosedBoundaryTwistPatch.rectangle)=⟨p,hp.1⟩ :=
    physical_rectangle_injective L h
  exact congrArg Subtype.val hs

theorem unitTorusSourceGeometryTarget_holds : unitTorusSourceGeometryTarget := by
  intro X _ _ _ _ cap c theta0 beta a U E m caller L hbeta
  exact ⟨sources_eq_model L hbeta,physical_rectangle_injective L⟩
end Poincare4D.ActualUnitCapTorusSourceTransfer
#print axioms Poincare4D.ActualUnitCapTorusSourceTransfer.sources_eq_model
#print axioms Poincare4D.ActualUnitCapTorusSourceTransfer.physical_rectangle_injective
#print axioms Poincare4D.ActualUnitCapTorusSourceTransfer.unitTorusSourceGeometryTarget_holds
