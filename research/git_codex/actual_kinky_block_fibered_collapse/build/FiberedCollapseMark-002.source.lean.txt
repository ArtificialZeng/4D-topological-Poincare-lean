import FiberedCollapseCore
import OutsideCylinderCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualKinkyBlockFiberedCollapse
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology ActualReembeddingContract
open ActualKinkyBlockMappingCylinder MappingCylinderHomotopy
open GlobalSelfPlumbing (Plane normalRadius)
variable {n : ℕ}

theorem outside_contraction_times (t s : I) (p : FiniteKinkPorts.Outside n) :
    FiniteKinkRetraction.outsideHomotopy n (unitInterval.symm (contractionTime t s),p) =
      FiniteKinkRetraction.outsideHomotopy n
        (t,FiniteKinkRetraction.outsideHomotopy n (unitInterval.symm s,p)) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1 - (1 - (1 - (t : ℝ)) * (s : ℝ))) • (p.2 : Plane) =
    (1 - (t : ℝ)) • ((1 - (1 - (s : ℝ))) • (p.2 : Plane))
    rw [smul_smul]
    congr 1
    ring

/-- On every original outside point the new fibered collapse retains the old
normal formula, including the zero normal. -/
theorem collapse_outside (sign : Fin n → Bool) (t : I) (p : FiniteKinkPorts.Outside n) :
    collapse sign (t,FiniteKinkPlumbing.outsideInclusion sign p) =
      FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkRetraction.outsideHomotopy n (t,p)) := by
  by_cases hz : (p.2 : Plane) = 0
  · let c : ActualCore sign := ⟨FiniteKinkPlumbing.outsideInclusion sign p,
      (outside_mem_core_iff sign p).mpr hz⟩
    have hc := collapse_core sign t c
    change collapse sign (t,FiniteKinkPlumbing.outsideInclusion sign p) =
      FiniteKinkPlumbing.outsideInclusion sign p at hc
    rw [hc]
    congr 1
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (p.2 : Plane) = (1 - (t : ℝ)) • (p.2 : Plane)
      rw [hz,smul_zero]
  · let x : ActualOutsideNormalCylinder.AwayOutside n := ⟨p,hz⟩
    obtain ⟨⟨b,s⟩,he⟩ := (ActualOutsideNormalCylinder.outsideCylinder n).surjective x
    have heout : FiniteKinkRetraction.outsideHomotopy n
        (unitInterval.symm (ActualOutsideNormalCylinder.unitTime s),b.val) = p :=
      congrArg Subtype.val he
    let a : PositiveBoundary sign := ⟨FiniteKinkPlumbing.outsideInclusion sign b.val,
      (outside_mem_positive_iff sign b.val).mpr b.property⟩
    have heray : blockRay sign (a,ActualOutsideNormalCylinder.unitTime s) =
        FiniteKinkPlumbing.outsideInclusion sign p :=
      congrArg (FiniteKinkPlumbing.outsideInclusion sign) heout
    rw [←heray,collapse_ray]
    change FiniteKinkPlumbing.outsideInclusion sign
        (FiniteKinkRetraction.outsideHomotopy n
          (unitInterval.symm (contractionTime t (ActualOutsideNormalCylinder.unitTime s)),b.val)) = _
    rw [outside_contraction_times,heout]

theorem collapse_outerMark (sign : Fin n → Bool) (t : I) (p : FiniteKinkPorts.OuterTorus n) :
    collapse sign (t,FiniteKinkPlumbing.outerMark sign p) =
      FiniteKinkPlumbing.outerMark sign (p.1,GlobalPlumbingRetraction.normalContraction t p.2) :=
  collapse_outside sign t (FiniteKinkPorts.outerMark p)

theorem markingTwist_contraction (sign : Fin n → Bool) (t : I)
    (p : FiniteKinkPorts.OuterTorus n) :
    FiniteCorrectedOuterMark.markingTwist sign
        (p.1,GlobalPlumbingRetraction.normalContraction t p.2) =
      ((FiniteCorrectedOuterMark.markingTwist sign p).1,
        GlobalPlumbingRetraction.normalContraction t
          (FiniteCorrectedOuterMark.markingTwist sign p).2) := by
  apply Prod.ext
  · simp only [FiniteCorrectedOuterMark.markingTwist_base]
  · apply Subtype.ext
    rw [FiniteCorrectedOuterMark.markingTwist_normal]
    change _ * ((1 - (t : ℝ)) • (p.2 : Plane)) =
      (1 - (t : ℝ)) • ((FiniteCorrectedOuterMark.markingTwist sign p).2 : Plane)
    rw [FiniteCorrectedOuterMark.markingTwist_normal,mul_smul_comm]

theorem collapse_correctedMark (sign : Fin n → Bool) (t : I) (p : FiniteKinkPorts.OuterTorus n) :
    collapse sign (t,FiniteCorrectedOuterMark.correctedMark sign p) =
      FiniteCorrectedOuterMark.correctedMark sign
        (p.1,GlobalPlumbingRetraction.normalContraction t p.2) := by
  change collapse sign (t,FiniteKinkPlumbing.outerMark sign
      (FiniteCorrectedOuterMark.markingTwist sign p)) =
    FiniteKinkPlumbing.outerMark sign
      (FiniteCorrectedOuterMark.markingTwist sign
        (p.1,GlobalPlumbingRetraction.normalContraction t p.2))
  rw [collapse_outerMark,markingTwist_contraction]

end Poincare4D.ActualKinkyBlockFiberedCollapse
