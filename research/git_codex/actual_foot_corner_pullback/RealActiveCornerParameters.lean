import FootChartPullback
import ActualActiveSlotCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Set Function Topology

namespace Poincare4D.ActualFootCornerPullback
open NativeArcNormalLift ActualFootCornerStraightening
open ActualActiveSlotCoordinates

abbrev RealParameters := ℝ×(Fin 4→ℝ)
abbrev CornerParameters (r : ℝ) (z₀ : ArcEndParameters) :=
  (ℝ×(Active r z₀→ℝ))×(InactiveSlots r z₀→ℝ)

variable (r : ℝ) (hr : 0<r) (z₀ : ArcEndParameters) (c : ℝ)
variable [Nonempty (Active r z₀)]

/-- The actual signed independent slots are composed with the ONE frozen
finite concave homeomorphism. Original inactive coordinates stay identity. -/
def realStraightening : RealParameters≃ₜCornerParameters r z₀ :=
  (((orientTime c).prodCongr (coordinates r hr z₀)).trans
    (Homeomorph.prodAssoc ℝ (Active r z₀→ℝ) (InactiveSlots r z₀→ℝ)).symm).trans
      (FiniteConcave.withInactive (InactiveSlots r z₀→ℝ))

theorem realStraightening_clock
    (hroof : none∉ActiveFoot.active r z₀) (p : RealParameters) :
    (realStraightening r hr z₀ c p).2 (inactiveClock r z₀ hroof)=p.2 3 := rfl

theorem realStraightening_symm_clock
    (hroof : none∉ActiveFoot.active r z₀) (p : CornerParameters r z₀) :
    ((realStraightening r hr z₀ c).symm p).2 3=p.2 (inactiveClock r z₀ hroof) := by
  have h := realStraightening_clock r hr z₀ c hroof ((realStraightening r hr z₀ c).symm p)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

theorem realStraightening_halfspace (z : ArcEndParameters) :
    (realStraightening r hr z₀ c (z.1.1,parameterSlots z)).1.1≤0 ↔
      (if c=0 then z.1.1≤0 else 1≤z.1.1) ∨
        ∀ j,j∈ActiveFoot.active r z₀ → ActiveFoot.value r z j≤0 := by
  change (FiniteConcave.homeomorph
    (orientTime c z.1.1,(coordinates r hr z₀ (parameterSlots z)).1)).1≤0 ↔ _
  rw [FiniteConcave.halfspace_iff]
  change (orientTime c z.1.1≤0 ∨ ∀ a : Active r z₀,
    (coordinates r hr z₀ (parameterSlots z)).1 a≤0) ↔ _
  rw [orientTime_outside_iff]
  apply or_congr Iff.rfl
  constructor
  · intro h j hj
    simpa only [coordinates_parameter_active] using h ⟨j,hj⟩
  · intro h a
    rw [coordinates_parameter_active]
    exact h a.1 a.2

/-- The inherited actual native interior chart is repacked by a TRUE global
finite-coordinate homeomorphism; no native interval=Real assertion occurs. -/
def realRepack : ((ℝ×(Fin 3→ℝ))×ℝ)≃ₜRealParameters :=
  (Homeomorph.prodAssoc ℝ (Fin 3→ℝ) ℝ).trans
    ((Homeomorph.refl ℝ).prodCongr realPackHomeomorph)

def packedInterior : OpenPartialHomeomorph ArcEndParameters RealParameters :=
  arcInterior.transHomeomorph realRepack

theorem packedInterior_apply (z : ArcEndParameters) :
    packedInterior z=(z.1.1,parameterSlots z) := rfl

theorem packedInterior_source (z : ArcEndParameters) :
    z∈packedInterior.source ↔ 0<(z.2:ℝ) ∧ (z.2:ℝ)<1 := arcInterior_source z

def interiorParameters : OpenPartialHomeomorph ArcEndParameters (CornerParameters r z₀) :=
  packedInterior.transHomeomorph (realStraightening r hr z₀ c)

theorem interiorParameters_source (z : ArcEndParameters) :
    z∈(interiorParameters r hr z₀ c).source ↔ 0<(z.2:ℝ) ∧ (z.2:ℝ)<1 :=
  packedInterior_source z

theorem interiorParameters_halfspace (z : ArcEndParameters) :
    (interiorParameters r hr z₀ c z).1.1≤0 ↔
      (if c=0 then z.1.1≤0 else 1≤z.1.1) ∨
        ∀ j,j∈ActiveFoot.active r z₀ → ActiveFoot.value r z j≤0 :=
  realStraightening_halfspace r hr z₀ c z

end Poincare4D.ActualFootCornerPullback
