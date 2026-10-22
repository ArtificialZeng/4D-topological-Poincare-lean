import SelectedPrescribedSignsTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSelectedPrescribedSigns
open ManifoldRelativeImmersion ActualDoublePointNormalForm ActualImmersionNormalFrame
open ActualImmersionSelfPairs ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualSameHNonlinearPlumbing ActualTriangularPlumbingIsotopy
open ActualOrientedPlumbingSigns

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}

/-- The original full compact source, not merely its interior. Restrict only
its open neighborhood to the actual native interior preimage. The map H and
both native frame columns remain literally the supplied prescribed values. -/
def prescribedFullFreeImmersion
    (hd : ContMDiff IPlane JFour ∞ d)
    (hi : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d S O u) : FreeImmersion d S := by
  let V := Tn.omega ∩ d ⁻¹' JFour.interior X
  have hv : IsOpen V := Tn.omega_open.inter
    ((JFour.isOpen_interior (n:=∞) (by simp)).preimage hd.continuous)
  have hsv : S⊆V := fun z hz=>⟨Tn.contains hz,hi z hz⟩
  let T : PrescribedThickening d V O u := { Tn with contains := inter_subset_left }
  let F := prescribedFreeImmersion (fun z (hz:z∈V)=>hz.2) hu T
  have hsF : S⊆F.Omega := by
    intro z hz
    change z∈interior V
    rw [hv.interior_eq]
    exact hsv hz
  exact { F with source_sub := hsF }

@[simp] theorem prescribedFullFreeImmersion_H (hd hi hu)
    (Tn : PrescribedThickening d S O u) :
    (prescribedFullFreeImmersion hd hi hu Tn).H=Tn.H := rfl

/-- Retain the caller-selected jets and SAME original native tube. The rooms
are produced by the existing finite packet theorem, not an extra input. -/
def selectedJetData (hd : ContMDiff IPlane JFour ∞ d)
    (hi : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    {δ ρ:ℝ} (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ) :
    PlumbingJetData d S P where
  free := prescribedFullFreeImmersion hd hi hu Tn
  rooms := Classical.choice (finitePlumbingRooms_of_packet hd P)
  left := fun i=>(J i).left_jet
  right := fun i=>(J i).right_jet

/-- Actual equality of reflection signs, not a chosen common orientation. -/
theorem selectedPrescribedSignsTarget_holds : selectedPrescribedSignsTarget := by
  intro X _ _ _ _ d hd S _ hi O u hu Tn P δ ρ J oX i
  let D := selectedJetData hd hi hu Tn P J
  have hp : 0<normalDet (J i).left_jet.change * normalDet (J i).right_jet.change :=
    actual_jet_sign_product P D oX i
  have hpos := positive_iff_of_product _ _ hp
  have href : reflection (J i).left_jet.change=reflection (J i).right_jet.change := by
    by_cases hl : 0<normalDet (J i).left_jet.change
    · have hr := hpos.mp hl
      simp only [reflection,ite_eq_left hl,ite_eq_left hr]
    · have hr : ¬0<normalDet (J i).right_jet.change := fun h=>hl (hpos.mpr h)
      simp only [reflection,ite_eq_right hl,ite_eq_right hr]
  refine ⟨hp,href,?_⟩
  intro a w
  rw [←href,reflection_planeTwist]
  rfl

#print axioms selectedPrescribedSignsTarget_holds
end Poincare4D.ActualSelectedPrescribedSigns
