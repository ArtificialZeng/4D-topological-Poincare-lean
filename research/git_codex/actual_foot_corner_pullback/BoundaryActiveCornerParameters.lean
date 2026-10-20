import RealActiveCornerParameters
import NativeClockBoundary

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Set Function Topology

namespace Poincare4D.ActualFootCornerPullback
open NativeArcNormalLift ActualFootCornerStraightening ActualActiveSlotCoordinates

abbrev BoundaryRealParameters := {p : RealParameters // 0≤p.2 3}
abbrev BoundaryCornerParameters (r : ℝ) (z₀ : ArcEndParameters)
    (hroof : none∉ActiveFoot.active r z₀) :=
  {p : CornerParameters r z₀ // 0≤p.2 (inactiveClock r z₀ hroof)}

theorem realPack_symm_clock (x : Fin 4→ℝ) :
    (realPackHomeomorph.symm x).2=x 3 := by
  have h := realPack_clock (realPackHomeomorph.symm x)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

/-- Repacking the ACTUAL half-line clock gives a real closed-halfspace
SUBTYPE model. That subtype is not called an open subset of Real5. -/
def boundaryPackHomeomorph : ((ℝ×(Fin 3→ℝ))×Ici (0:ℝ))≃ₜBoundaryRealParameters where
  toFun := fun p=>⟨(p.1.1,realPackHomeomorph (p.1.2,(p.2:ℝ))),by
    change 0≤realPackHomeomorph (p.1.2,(p.2:ℝ)) 3
    rw [realPack_clock]
    exact p.2.property⟩
  invFun := fun p=>((p.val.1,(realPackHomeomorph.symm p.val.2).1),
    ⟨(realPackHomeomorph.symm p.val.2).2,by
      rw [realPack_symm_clock]
      exact p.property⟩)
  left_inv := by
    intro p
    have h := realPackHomeomorph.symm_apply_apply (p.1.2,(p.2:ℝ))
    apply Prod.ext
    · exact Prod.ext rfl (congrArg Prod.fst h)
    · exact Subtype.ext (congrArg Prod.snd h)
  right_inv := by
    intro p
    apply Subtype.ext
    exact Prod.ext rfl (realPackHomeomorph.apply_symm_apply p.val.2)
  continuous_toFun := by
    have h : Continuous (fun p : ((ℝ×(Fin 3→ℝ))×Ici (0:ℝ))=>(p.1.2,(p.2:ℝ))) :=
      continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd)
    exact (continuous_fst.fst.prodMk (realPackHomeomorph.continuous.comp h)).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun p : BoundaryRealParameters=>realPackHomeomorph.symm p.val.2) :=
      realPackHomeomorph.symm.continuous.comp (continuous_snd.comp continuous_subtype_val)
    exact ((continuous_fst.comp continuous_subtype_val).prodMk h.fst).prodMk (h.snd.subtype_mk _)

variable (r : ℝ) (hr : 0<r) (z₀ : ArcEndParameters) (c : ℝ)
variable [Nonempty (Active r z₀)]

/-- Clock-inactive signed coordinates and the concave map genuinely preserve
the physical half-line as a marked factor. -/
def boundaryRealStraightening (hroof : none∉ActiveFoot.active r z₀) :
    BoundaryRealParameters≃ₜBoundaryCornerParameters r z₀ hroof :=
  (realStraightening r hr z₀ c).subtype (fun p=>by
    rw [realStraightening_clock r hr z₀ c hroof])

def boundaryParameters (hroof : none∉ActiveFoot.active r z₀) :
    OpenPartialHomeomorph ArcEndParameters (BoundaryCornerParameters r z₀ hroof) :=
  (arcBoundary.transHomeomorph boundaryPackHomeomorph).transHomeomorph
    (boundaryRealStraightening r hr z₀ c hroof)

theorem boundaryParameters_source (hroof : none∉ActiveFoot.active r z₀)
    (z : ArcEndParameters) :
    z∈(boundaryParameters r hr z₀ c hroof).source ↔ (z.2:ℝ)<1 := arcBoundary_source z

theorem boundaryParameters_halfspace (hroof : none∉ActiveFoot.active r z₀)
    (z : ArcEndParameters) :
    (boundaryParameters r hr z₀ c hroof z).val.1.1≤0 ↔
      (if c=0 then z.1.1≤0 else 1≤z.1.1) ∨
        ∀ j,j∈ActiveFoot.active r z₀ → ActiveFoot.value r z j≤0 :=
  realStraightening_halfspace r hr z₀ c z

theorem boundaryParameters_clock (hroof : none∉ActiveFoot.active r z₀)
    (z : ArcEndParameters) :
    (boundaryParameters r hr z₀ c hroof z).val.2 (inactiveClock r z₀ hroof)=(z.2:ℝ) := by
  change (realStraightening r hr z₀ c (z.1.1,parameterSlots z)).2
    (inactiveClock r z₀ hroof)=(z.2:ℝ)
  rw [realStraightening_clock]
  exact parameterSlots_clock z

theorem boundaryParameters_zero_iff (hroof : none∉ActiveFoot.active r z₀)
    (z : ArcEndParameters) :
    (boundaryParameters r hr z₀ c hroof z).val.2 (inactiveClock r z₀ hroof)=0 ↔ z.2=0 := by
  rw [boundaryParameters_clock]
  constructor
  · exact fun h=>Subtype.ext h
  · exact fun h=>congrArg (fun s : unitInterval=>(s:ℝ)) h

end Poincare4D.ActualFootCornerPullback
