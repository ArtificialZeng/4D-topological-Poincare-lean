import NativeWholeImage
import FiniteOrthantStraightening

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
open Set Function Topology

namespace Poincare4D.ActualHalfhandleFreeFaceCharts
open NativeArcNormalLift ActualFootCornerStraightening ActualActiveSlotCoordinates
  ActualFootCornerPullback

abbrev FreeFaceParameters (r : ℝ) (z₀ : ArcEndParameters) :=
  ℝ×((Active r z₀→ℝ)×(InactiveSlots r z₀→ℝ))

variable (r : ℝ) (hr : 0<r) (z₀ : ArcEndParameters)
variable [Nonempty (Active r z₀)]

def reference : Active r z₀ := Classical.choice inferInstance

/-- True global map with unchanged axis and inactive coordinates. The one
reference active output is max of all actual independent active constraints. -/
def freeStraightening : RealParameters≃ₜFreeFaceParameters r z₀ :=
  ((Homeomorph.refl ℝ).prodCongr (coordinates r hr z₀)).trans
    ((Homeomorph.refl ℝ).prodCongr
      ((FiniteOrthant.homeomorph (reference r z₀)).prodCongr (Homeomorph.refl _)))

theorem freeStraightening_clock
    (hroof : none∉ActiveFoot.active r z₀) (p : RealParameters) :
    (freeStraightening r hr z₀ p).2.2 (inactiveClock r z₀ hroof)=p.2 3 := rfl

theorem freeStraightening_halfspace (z : ArcEndParameters) :
    (freeStraightening r hr z₀ (z.1.1,parameterSlots z)).2.1 (reference r z₀)≤0 ↔
      ∀j,j∈ActiveFoot.active r z₀→ActiveFoot.value r z j≤0 := by
  change FiniteOrthant.homeomorph (reference r z₀)
    ((coordinates r hr z₀ (parameterSlots z)).1) (reference r z₀)≤0 ↔ _
  rw [FiniteOrthant.halfspace_iff]
  constructor
  · intro h j hj
    simpa only [coordinates_parameter_active] using h ⟨j,hj⟩
  · intro h a
    rw [coordinates_parameter_active]
    exact h a.1 a.2

def interiorFreeParameters : OpenPartialHomeomorph ArcEndParameters (FreeFaceParameters r z₀) :=
  packedInterior.transHomeomorph (freeStraightening r hr z₀)

theorem interiorFreeParameters_source (z : ArcEndParameters) :
    z∈(interiorFreeParameters r hr z₀).source ↔ 0<(z.2:ℝ) ∧ (z.2:ℝ)<1 :=
  packedInterior_source z

theorem interiorFreeParameters_halfspace (z : ArcEndParameters) :
    (interiorFreeParameters r hr z₀ z).2.1 (reference r z₀)≤0 ↔
      ∀j,j∈ActiveFoot.active r z₀→ActiveFoot.value r z j≤0 :=
  freeStraightening_halfspace r hr z₀ z

abbrev BoundaryFreeFaceParameters (hroof : none∉ActiveFoot.active r z₀) :=
  {p : FreeFaceParameters r z₀ //0≤p.2.2 (inactiveClock r z₀ hroof)}

def boundaryFreeStraightening (hroof : none∉ActiveFoot.active r z₀) :
    BoundaryRealParameters≃ₜBoundaryFreeFaceParameters r z₀ hroof :=
  (freeStraightening r hr z₀).subtype (fun p=>by
    rw [freeStraightening_clock])

def boundaryFreeParameters (hroof : none∉ActiveFoot.active r z₀) :
    OpenPartialHomeomorph ArcEndParameters (BoundaryFreeFaceParameters r z₀ hroof) :=
  (arcBoundary.transHomeomorph boundaryPackHomeomorph).transHomeomorph
    (boundaryFreeStraightening r hr z₀ hroof)

theorem boundaryFreeParameters_source (hroof : none∉ActiveFoot.active r z₀)
    (z : ArcEndParameters) :
    z∈(boundaryFreeParameters r hr z₀ hroof).source ↔ (z.2:ℝ)<1 :=
  arcBoundary_source z

theorem boundaryFreeParameters_halfspace (hroof : none∉ActiveFoot.active r z₀)
    (z : ArcEndParameters) :
    (boundaryFreeParameters r hr z₀ hroof z).val.2.1 (reference r z₀)≤0 ↔
      ∀j,j∈ActiveFoot.active r z₀→ActiveFoot.value r z j≤0 :=
  freeStraightening_halfspace r hr z₀ z

theorem boundaryFreeParameters_clock (hroof : none∉ActiveFoot.active r z₀)
    (z : ArcEndParameters) :
    (boundaryFreeParameters r hr z₀ hroof z).val.2.2 (inactiveClock r z₀ hroof)=(z.2:ℝ) := by
  change (freeStraightening r hr z₀ (z.1.1,parameterSlots z)).2.2
    (inactiveClock r z₀ hroof)=(z.2:ℝ)
  rw [freeStraightening_clock]
  exact parameterSlots_clock z

theorem boundaryFreeParameters_zero_iff (hroof : none∉ActiveFoot.active r z₀)
    (z : ArcEndParameters) :
    (boundaryFreeParameters r hr z₀ hroof z).val.2.2 (inactiveClock r z₀ hroof)=0 ↔ z.2=0 := by
  rw [boundaryFreeParameters_clock]
  change (z.2:ℝ)=(0:unitInterval).val ↔ z.2=0
  exact Subtype.val_injective.eq_iff

end Poincare4D.ActualHalfhandleFreeFaceCharts
