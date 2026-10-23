import KinkyBlockCylinderCoreSets
import KinkyBlockCylinderDescent
import PlumbingCylinderSigned
import OutsideCylinderCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualKinkyBlockMappingCylinder
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open ActualReembeddingContract
open ActualPlumbingMappingCylinder (PositiveTime unitTime signedPlumbingCylinder signedPlumbingCylinder_eq)
variable {n : ℕ}

def localBoundaryIn (sign : Fin n → Bool) (k : Fin n)
    (b : GlobalPlumbingBoundaryDefs.localBoundary (sign k)) : PositiveBoundary sign :=
  ⟨FiniteKinkPlumbing.localInclusion sign k b.val,(local_mem_positive_iff sign k b.val).mpr b.property⟩

def outsideBoundaryIn (sign : Fin n → Bool)
    (b : ActualOutsideNormalCylinder.BoundaryOutside n) : PositiveBoundary sign :=
  ⟨FiniteKinkPlumbing.outsideInclusion sign b.val,(outside_mem_positive_iff sign b.val).mpr b.property⟩

theorem positiveRay_local (sign : Fin n → Bool) (k : Fin n)
    (b : GlobalPlumbingBoundaryDefs.localBoundary (sign k)) (t : PositiveTime) :
    positiveRay sign (localBoundaryIn sign k b,t) =
      FiniteKinkPlumbing.localInclusion sign k (signedPlumbingCylinder (sign k) (b,t)).val := by
  change FiniteKinkRetraction.homotopyFun sign (unitInterval.symm (unitTime t),
    FiniteKinkPlumbing.localInclusion sign k b.val) = _
  rw [FiniteKinkRetraction.homotopyFun_local, signedPlumbingCylinder_eq]

theorem positiveRay_outside (sign : Fin n → Bool)
    (b : ActualOutsideNormalCylinder.BoundaryOutside n) (t : PositiveTime) :
    positiveRay sign (outsideBoundaryIn sign b,t) =
      FiniteKinkPlumbing.outsideInclusion sign
        (ActualOutsideNormalCylinder.outsideCylinder n (b,t)).val := rfl

theorem positiveRay_away (sign : Fin n → Bool) (p : PositiveBoundary sign × PositiveTime) :
    positiveRay sign p ∉ range (FiniteKinkCore.coreDisk sign) := by
  rcases p with ⟨a,t⟩
  rcases positive_cases sign a with ⟨k,b,he⟩ | ⟨b,hb,he⟩
  · have ha : a = localBoundaryIn sign k b := Subtype.ext he.symm
    rw [ha,positiveRay_local,local_mem_core_iff]
    exact (signedPlumbingCylinder (sign k) (b,t)).property
  · have ha : a = outsideBoundaryIn sign ⟨b,hb⟩ := Subtype.ext he.symm
    rw [ha,positiveRay_outside,outside_mem_core_iff]
    exact (ActualOutsideNormalCylinder.outsideCylinder n (⟨b,hb⟩,t)).property

theorem positiveRay_cover (sign : Fin n → Bool) (x : Block sign)
    (hx : x ∉ range (FiniteKinkCore.coreDisk sign)) : ∃ p, positiveRay sign p = x := by
  have h : x ∈ range (FiniteKinkPlumbing.localsInclusion sign) ∪
      range (FiniteKinkPlumbing.outsideInclusion sign) :=
    (FiniteKinkPlumbing.inclusions_cover sign) ▸ mem_univ x
  rcases h with ⟨⟨k,q⟩,he⟩ | ⟨q,he⟩
  · change FiniteKinkPlumbing.localInclusion sign k q = x at he
    have hq : q ∉ GlobalPlumbingCore.localAxes (sign k) := fun hq =>
      hx (he ▸ (local_mem_core_iff sign k q).mpr hq)
    obtain ⟨⟨b,t⟩,hp⟩ := (signedPlumbingCylinder (sign k)).surjective ⟨q,hq⟩
    refine ⟨(localBoundaryIn sign k b,t),?_⟩
    rw [positiveRay_local]
    exact (congrArg (fun z : ActualPlumbingMappingCylinder.ActualAway (sign k) =>
      FiniteKinkPlumbing.localInclusion sign k z.val) hp).trans he
  · have hq : (q.2 : Plane) ≠ 0 := fun hq => hx (he ▸ (outside_mem_core_iff sign q).mpr hq)
    obtain ⟨⟨b,t⟩,hp⟩ := (ActualOutsideNormalCylinder.outsideCylinder n).surjective ⟨q,hq⟩
    refine ⟨(outsideBoundaryIn sign b,t),?_⟩
    rw [positiveRay_outside]
    exact (congrArg (fun z : ActualOutsideNormalCylinder.AwayOutside n =>
      FiniteKinkPlumbing.outsideInclusion sign z.val) hp).trans he

theorem positiveRay_outside_injective (sign : Fin n → Bool)
    (b c : ActualOutsideNormalCylinder.BoundaryOutside n) (s t : PositiveTime)
    (he : positiveRay sign (outsideBoundaryIn sign b,s) = positiveRay sign (outsideBoundaryIn sign c,t)) :
    b = c ∧ s = t := by
  rw [positiveRay_outside,positiveRay_outside] at he
  have h := (ActualOutsideNormalCylinder.outsideCylinder n).injective
    (Subtype.ext ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he))
  exact Prod.mk.inj h

end Poincare4D.ActualKinkyBlockMappingCylinder
