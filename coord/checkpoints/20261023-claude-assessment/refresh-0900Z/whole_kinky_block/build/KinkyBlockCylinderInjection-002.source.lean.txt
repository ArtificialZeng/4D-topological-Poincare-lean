import KinkyBlockCylinderPositive
import OutsideCylinderPorts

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

abbrev LocalBoundaryFamily (sign : Fin n → Bool) :=
  Σ k, GlobalPlumbingBoundaryDefs.localBoundary (sign k)

def localCylinder (sign : Fin n → Bool) (p : LocalBoundaryFamily sign × PositiveTime) :
    FiniteKinkPlumbing.LocalPatches sign :=
  ⟨p.1.1,(signedPlumbingCylinder (sign p.1.1) (p.1.2,p.2)).val⟩

def boundaryFamilyIn (sign : Fin n → Bool) (b : LocalBoundaryFamily sign) : PositiveBoundary sign :=
  localBoundaryIn sign b.1 b.2

theorem localCylinder_injective (sign : Fin n → Bool) : Injective (localCylinder sign) := by
  rintro ⟨⟨k,b⟩,s⟩ ⟨⟨j,c⟩,t⟩ h
  have hkj : k = j := congrArg Sigma.fst h
  subst j
  have hc : (b,s) = (c,t) := (signedPlumbingCylinder (sign k)).injective
    (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))
  have hbc : b = c := congrArg Prod.fst hc
  have hst : s = t := congrArg Prod.snd hc
  subst c
  subst t
  rfl

theorem positiveRay_family (sign : Fin n → Bool) (b : LocalBoundaryFamily sign) (t : PositiveTime) :
    positiveRay sign (boundaryFamilyIn sign b,t) =
      FiniteKinkPlumbing.localsInclusion sign (localCylinder sign (b,t)) :=
  positiveRay_local sign b.1 b.2 t

theorem positiveRay_mixed_injective (sign : Fin n → Bool)
    (b : LocalBoundaryFamily sign) (c : ActualOutsideNormalCylinder.BoundaryOutside n)
    (s t : PositiveTime)
    (he : positiveRay sign (boundaryFamilyIn sign b,s) =
      positiveRay sign (outsideBoundaryIn sign c,t)) :
    (boundaryFamilyIn sign b,s) = (outsideBoundaryIn sign c,t) := by
  rw [positiveRay_family,positiveRay_outside] at he
  obtain ⟨a,ha,hc⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n)
    (localCylinder sign (b,s)) (ActualOutsideNormalCylinder.outsideCylinder n (c,t)).val).mp he
  have hane : (a.2.2 : Plane) ≠ 0 := by
    have hne := (ActualOutsideNormalCylinder.outsideCylinder n (c,t)).property
    have hn := congrArg (fun p : FiniteKinkPorts.Outside n => (p.2 : Plane)) hc
    exact fun hz => hne (hn.symm.trans hz)
  obtain ⟨a0,u,_hlabel,_hbase,hn,htrace⟩ :=
    ActualOutsideNormalCylinder.originalTraceNormalizationTarget_holds n a hane
  change FiniteKinkRetraction.traceContraction (unitInterval.symm (unitTime u)) a0 = a at htrace
  let b0 : LocalBoundaryFamily sign := ⟨a0.1.1,
    ⟨GlobalSelfPlumbing.localPorts (sign a0.1.1) (a0.1.2,a0.2),
      (FiniteKinkBoundary.localPorts_mem_boundary_iff sign a0).mpr hn⟩⟩
  let c0 : ActualOutsideNormalCylinder.BoundaryOutside n := ⟨FiniteKinkPorts.outsidePort a0,hn⟩
  have hb0 : localCylinder sign (b0,u) = FiniteKinkPlumbing.localPorts sign a := by
    change (⟨a0.1.1,(signedPlumbingCylinder (sign a0.1.1) (b0.2,u)).val⟩ :
      FiniteKinkPlumbing.LocalPatches sign) = _
    rw [signedPlumbingCylinder_eq]
    change FiniteKinkRetraction.localsHomotopy sign
      (unitInterval.symm (unitTime u),FiniteKinkPlumbing.localPorts sign a0) = _
    rw [FiniteKinkRetraction.localsHomotopy_port,htrace]
  have hc0 : (ActualOutsideNormalCylinder.outsideCylinder n (c0,u)).val =
      FiniteKinkPorts.outsidePort a := by
    change FiniteKinkRetraction.outsideHomotopy n
      (unitInterval.symm (unitTime u),FiniteKinkPorts.outsidePort a0) = _
    rw [FiniteKinkRetraction.outsideHomotopy_port,htrace]
  have hb' := localCylinder_injective sign (hb0.trans ha)
  have hc' := (ActualOutsideNormalCylinder.outsideCylinder n).injective (Subtype.ext (hc0.trans hc))
  have hbs : b0 = b := congrArg Prod.fst hb'
  have hus : u = s := congrArg Prod.snd hb'
  have hct : c0 = c := congrArg Prod.fst hc'
  have hut : u = t := congrArg Prod.snd hc'
  apply Prod.ext
  · calc
      boundaryFamilyIn sign b = boundaryFamilyIn sign b0 := congrArg (boundaryFamilyIn sign) hbs.symm
      _ = outsideBoundaryIn sign c0 := Subtype.ext (FiniteKinkPlumbing.port_coherence sign a0)
      _ = outsideBoundaryIn sign c := congrArg (outsideBoundaryIn sign) hct
  · exact hus.symm.trans hut

theorem positiveRay_injective (sign : Fin n → Bool) : Injective (positiveRay sign) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ he
  rcases positive_cases sign a with ⟨k,a0,ha⟩ | ⟨a0,ha0,ha⟩ <;>
    rcases positive_cases sign b with ⟨j,b0,hb⟩ | ⟨b0,hb0,hb⟩
  · have hae : a = boundaryFamilyIn sign ⟨k,a0⟩ := Subtype.ext ha.symm
    have hbe : b = boundaryFamilyIn sign ⟨j,b0⟩ := Subtype.ext hb.symm
    rw [hae,hbe] at he ⊢
    rw [positiveRay_family,positiveRay_family] at he
    have hi := localCylinder_injective sign
      ((FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective he)
    exact congrArg (fun p : LocalBoundaryFamily sign × PositiveTime =>
      (boundaryFamilyIn sign p.1,p.2)) hi
  · have hae : a = boundaryFamilyIn sign ⟨k,a0⟩ := Subtype.ext ha.symm
    have hbe : b = outsideBoundaryIn sign ⟨b0,hb0⟩ := Subtype.ext hb.symm
    rw [hae,hbe] at he ⊢
    exact positiveRay_mixed_injective sign ⟨k,a0⟩ ⟨b0,hb0⟩ s t he
  · have hae : a = outsideBoundaryIn sign ⟨a0,ha0⟩ := Subtype.ext ha.symm
    have hbe : b = boundaryFamilyIn sign ⟨j,b0⟩ := Subtype.ext hb.symm
    rw [hae,hbe] at he ⊢
    exact (positiveRay_mixed_injective sign ⟨j,b0⟩ ⟨a0,ha0⟩ t s he.symm).symm
  · have hae : a = outsideBoundaryIn sign ⟨a0,ha0⟩ := Subtype.ext ha.symm
    have hbe : b = outsideBoundaryIn sign ⟨b0,hb0⟩ := Subtype.ext hb.symm
    rw [hae,hbe] at he ⊢
    obtain ⟨h1,h2⟩ := positiveRay_outside_injective sign ⟨a0,ha0⟩ ⟨b0,hb0⟩ s t he
    exact Prod.ext (congrArg (outsideBoundaryIn sign) h1) h2

end Poincare4D.ActualKinkyBlockMappingCylinder
