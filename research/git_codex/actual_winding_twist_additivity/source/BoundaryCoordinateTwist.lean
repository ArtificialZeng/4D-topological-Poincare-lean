import LoopMultiplication

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWindingTwistAdditivity
open ActualIntegerFramingObstruction ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle

@[simp] theorem standardTwist_value (n : ℤ) (u : Circle) :
    (standardTwist n u).val=(u : ℂ)^n := by
  simp [standardTwist,phaseInclusion]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d} {S : Set ℂ}
  {E : S ≃ₜ ClosedDisk} {sigma : ActualBoundarySection d S E}

theorem twistedBoundaryValue_coordinates
    (D : ActualIntegerFramingData d hd S E sigma) (n : ℤ) (u : Circle) :
    (D.diskCoordinates ⟨boundaryBase E u,twistedBoundaryValue D n u⟩).2=
      (D.loop u).val*(u : ℂ)^n := by
  letI := D.disk_linear
  have hu : boundaryBase E u ∈ D.diskCoordinates.baseSet := by
    rw [D.disk_baseSet];trivial
  change (D.diskCoordinates ⟨boundaryBase E u,
    (D.diskCoordinates.linearEquivAt ℝ (boundaryBase E u) hu).symm
      ((D.loop u).val*(u : ℂ)^n)⟩).2=_
  rw [←D.diskCoordinates.linearEquivAt_apply (R:=ℝ) (boundaryBase E u) hu]
  exact (D.diskCoordinates.linearEquivAt ℝ (boundaryBase E u) hu).apply_symm_apply _

/-- Genuine native quotient TOTAL-space continuity, using the same existing
linear trivialization inverse, not an arbitrary topology or scalar frame. -/
theorem twistedBoundaryValue_continuous
    (D : ActualIntegerFramingData d hd S E sigma) (n : ℤ) :
    Continuous (fun u : Circle=>
      (⟨boundaryBase E u,twistedBoundaryValue D n u⟩ : NormalTotal d S)) := by
  letI := D.disk_linear
  have hz (z : S) : z ∈ D.diskCoordinates.baseSet := by rw [D.disk_baseSet];trivial
  have hb : Continuous (boundaryBase E) :=
    E.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hp : Continuous (fun u : Circle=>(u : ℂ)^n) := by
    exact (continuous_subtype_val.comp (standardTwist n).continuous).congr
      (fun u=>standardTwist_value n u)
  have hc : Continuous (fun u : Circle=>(D.loop u).val*(u : ℂ)^n) :=
    (continuous_subtype_val.comp D.loop.continuous).mul hp
  have hf : Continuous (fun u : Circle=>(boundaryBase E u,(D.loop u).val*(u : ℂ)^n)) :=
    hb.prodMk hc
  have hi := D.diskCoordinates.continuousOn_symm.comp_continuous hf
    (fun u=>⟨hz _,mem_univ _⟩)
  apply hi.congr
  intro u
  change (⟨boundaryBase E u,D.diskCoordinates.symm (boundaryBase E u)
    ((D.loop u).val*(u : ℂ)^n)⟩ : NormalTotal d S)=
    ⟨boundaryBase E u,(D.diskCoordinates.linearEquivAt ℝ (boundaryBase E u) (hz _)).symm
      ((D.loop u).val*(u : ℂ)^n)⟩
  rw [D.diskCoordinates.linearEquivAt_symm_apply (R:=ℝ)]

theorem twistedBoundaryValue_nonzero
    (D : ActualIntegerFramingData d hd S E sigma) (n : ℤ) (u : Circle) :
    twistedBoundaryValue D n u ≠ 0 := by
  letI := D.disk_linear
  intro hzero
  have h := twistedBoundaryValue_coordinates D n u
  have hu : boundaryBase E u ∈ D.diskCoordinates.baseSet := by
    rw [D.disk_baseSet];trivial
  rw [hzero,←D.diskCoordinates.linearEquivAt_apply (R:=ℝ) (boundaryBase E u) hu 0,
    map_zero] at h
  exact (mul_ne_zero (D.loop u).property (zpow_ne_zero n u.coe_ne_zero)) h.symm

/-- This is explicitly a NEW section, obtained by multiplying the original
section's actual complex coordinates by u^n. No disk or prescribed-data
preservation theorem is asserted. -/
def twistedBoundarySection
    (D : ActualIntegerFramingData d hd S E sigma) (n : ℤ) : ActualBoundarySection d S E where
  value := twistedBoundaryValue D n
  continuous_value := twistedBoundaryValue_continuous D n
  nonzero := twistedBoundaryValue_nonzero D n

/-- The same original linear coordinates identify the changed section's
extension obstruction with old winding+n. This does not assert the modified
section satisfies the original Whitney boundary prescription. -/
theorem twistedBoundarySection_extension_iff
    (D : ActualIntegerFramingData d hd S E sigma) (n : ℤ) :
    HasNonzeroExtension (twistedBoundarySection D n) ↔ integerWinding D.loop+n=0 := by
  letI := D.disk_linear
  rw [boundaryExtensionObstructionTarget_holds d S E D.diskCoordinates
    D.disk_baseSet D.disk_linear (twistedBoundarySection D n)]
  have hc (u : Circle) : (loopProduct D.loop (standardTwist n) u).val=
      (D.diskCoordinates ⟨boundaryBase E u,(twistedBoundarySection D n).value u⟩).2 := by
    rw [loopProduct_value,standardTwist_value]
    exact (twistedBoundaryValue_coordinates D n u).symm
  have hext : (∃ c : C(Circle,Punctured),
      (∀ u,(c u).val=(D.diskCoordinates
        ⟨boundaryBase E u,(twistedBoundarySection D n).value u⟩).2) ∧ c.Nullhomotopic) ↔
      (loopProduct D.loop (standardTwist n)).Nullhomotopic := by
    constructor
    · rintro ⟨c,hc',hn⟩
      have heq : c=loopProduct D.loop (standardTwist n) := by
        apply ContinuousMap.ext
        intro u
        apply Subtype.ext
        exact (hc' u).trans (hc u).symm
      exact heq ▸ hn
    · intro hn
      exact ⟨_,hc,hn⟩
  rw [hext,integerWinding_null_iff,integerWinding_coordinate_twist]

theorem actualBoundaryCoordinateTwistTarget_holds : actualBoundaryCoordinateTwistTarget := by
  intro X _ _ _ _ d hd S hS E himm hint sigma n
  let D := producedFramingData d hd S hS E himm hint sigma
  exact ⟨D,twistedBoundarySection D n,fun _=>rfl,
    twistedBoundaryValue_coordinates D n,integerWinding_coordinate_twist D.loop n,
    twistedBoundarySection_extension_iff D n⟩

end Poincare4D.ActualWindingTwistAdditivity
#print axioms Poincare4D.ActualWindingTwistAdditivity.actualBoundaryCoordinateTwistTarget_holds
