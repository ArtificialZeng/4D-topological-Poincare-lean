import H2FFrameR31

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton B2S H2R5 NativeComparisonTransport ProperCobordism

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
  {A : RoundedInput Z} {MS : MorseState A.boundaryData}

/-- Pick the supplied geometric after-stage once. Core, opening, native
cuts, and all matching labels remain definitionally the chosen ones. -/
def withChosenAfterR31 (M : ChosenB3PresentationR31 MS)
    (ha : ∀ (p : Crit MS) (hp : B3PositiveR31 p), SidedAfterSupplyR3 (M.cut p hp)) :
    ChosenB3PresentationR31 MS :=
  { M with after := fun p hp => Classical.choose (ha p hp) }

theorem b3a_of_sided_after_supply_R31 (M : ChosenB3PresentationR31 MS)
    (hs : NativeCutOnlyFootSupplyR31 M)
    (ha : ∀ (p : Crit MS) (hp : B3PositiveR31 p), SidedAfterSupplyR3 (M.cut p hp)) :
    B3aTargetR31 (withChosenAfterR31 M ha) :=
  (b3aTargetR31_iff _).2 ⟨hs,fun p hp => Classical.choose_spec (ha p hp)⟩

/-- Actual whole-body opening, which is invalid as an after-stage of a
strictly interior cut. This uses the marked native upper side resident. -/
def openedWholeR31 (M : ChosenB3PresentationR31 MS) : CanonicalPresentationR5 U :=
  { M.core.canonical with
    final := ⟨fun x => M.core.opening.push (1,x), M.opening_smooth.continuous⟩
    final_embedding := M.core.opening.push_embedding 1 }

theorem openedWhole_not_after_R31 (M : ChosenB3PresentationR31 MS)
    (p : Crit MS) (hp : B3PositiveR31 p) :
    ¬ SidedAfterMarksR3 (M.cut p hp) (openedWholeR31 M) := by
  intro h
  obtain ⟨z,hz⟩ := A.side_nonempty
  let x := Z.side_chart.symm ((Z.side_chart ⟨z,hz⟩).1,1)
  have hxU : x.val ∈ Z.upper := (Z.side_upper x).2
    (congrArg Prod.snd (Z.side_chart.apply_symm_apply _))
  have hxN := A.boundaryData.faces_in (show x.val ∈ Z.boundary by
    rw [Z.boundary_eq]
    exact Or.inr hxU)
  have hx1 : MS.f x.val = 1 := (MS.fixed hxN).trans (A.boundaryData.upper _ hxU)
  have hxCarrier : x.val ∈ (openedWholeR31 M).carrier := by
    change x.val ∈ range (fun y => M.core.opening.push (1,y))
    rw [← M.core.opening.carrier_eq]
    exact Z.upper_in hxU
  have hxSub : x.val ∈ Z.carrier ∩ MS.f ⁻¹' Iic (M.cut p hp).above := h.carrier ▸ hxCarrier
  exact (not_le_of_gt (M.cut p hp).levels.2.2.2) (hx1 ▸ hxSub.2)

end Poincare4D.H2F
