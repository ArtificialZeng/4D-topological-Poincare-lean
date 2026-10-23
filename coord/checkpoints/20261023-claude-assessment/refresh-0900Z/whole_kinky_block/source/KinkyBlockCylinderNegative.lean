import KinkyBlockCylinderMap
import OutsideCylinderCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualKinkyBlockMappingCylinder
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open ActualReembeddingContract ActualKinkyBlockCorner
variable {n : ℕ}

theorem raw_coreBoundary_mem (sign : Fin n → Bool)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) :
    FiniteKinkPlumbing.outerMark sign (z,GlobalPlumbingCore.normalZero) ∈ coreBoundary sign := by
  exact ⟨z,FiniteCorrectedOuterMark.correctedMark_center sign z⟩

theorem blockProjection_edge (sign : Fin n → Bool) :
    MapsTo (blockProjection sign) (edge sign) (coreEdge sign) := by
  intro a ha
  change a.val ∈ negativeFace sign at ha
  rw [negativeFace_eq_raw] at ha
  obtain ⟨p,hp⟩ := ha
  change FiniteKinkRetraction.homotopyFun sign (1,a.val) ∈ coreBoundary sign
  rw [←hp,FiniteKinkRetraction.homotopyFun_outerMark]
  have hzero : GlobalPlumbingRetraction.normalContraction 1 p.2 = GlobalPlumbingCore.normalZero := by
    apply Subtype.ext
    simp [GlobalPlumbingRetraction.normalContraction,GlobalPlumbingCore.normalZero]
  rw [hzero]
  exact raw_coreBoundary_mem sign p.1

theorem blockRay_edge (sign : Fin n → Bool) (a : PositiveBoundary sign)
    (ha : a ∈ edge sign) (t : I) : blockRay sign (a,t) ∈ negativeFace sign := by
  change a.val ∈ negativeFace sign at ha
  rw [negativeFace_eq_raw] at ha ⊢
  obtain ⟨p,hp⟩ := ha
  change FiniteKinkRetraction.homotopyFun sign (unitInterval.symm t,a.val) ∈ _
  rw [←hp,FiniteKinkRetraction.homotopyFun_outerMark]
  exact mem_range_self _

theorem coreEdge_subset_negative (sign : Fin n → Bool) (c : ActualCore sign)
    (hc : c ∈ coreEdge sign) : c.val ∈ negativeFace sign := by
  obtain ⟨z,hz⟩ := hc
  exact ⟨(z,GlobalPlumbingCore.normalZero),hz⟩

theorem blockRealization_negative_subset (sign : Fin n → Bool) :
    blockRealization sign '' negativeCylinder sign (blockProjection sign) ⊆ negativeFace sign := by
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with ⟨⟨a,t⟩,⟨ha,_⟩,rfl⟩ | ⟨c,hc,rfl⟩
  · exact blockRay_edge sign a ha t
  · exact coreEdge_subset_negative sign c hc

theorem blockRealization_negative_surjective (sign : Fin n → Bool) :
    negativeFace sign ⊆ blockRealization sign '' negativeCylinder sign (blockProjection sign) := by
  rw [negativeFace_eq_raw]
  rintro _ ⟨p,rfl⟩
  by_cases hz : (p.2 : Plane) = 0
  · have hpzero : p.2 = GlobalPlumbingCore.normalZero := Subtype.ext hz
    let c : ActualCore sign := ⟨FiniteKinkPlumbing.outerMark sign (p.1,GlobalPlumbingCore.normalZero),
      coreBoundary_subset_core sign (raw_coreBoundary_mem sign p.1)⟩
    refine ⟨mappingCylinderOriginal (blockProjection sign) c,
      Or.inr ⟨c,raw_coreBoundary_mem sign p.1,rfl⟩,?_⟩
    change FiniteKinkPlumbing.outerMark sign (p.1,GlobalPlumbingCore.normalZero) =
      FiniteKinkPlumbing.outerMark sign p
    rw [←hpzero]
  · let x : ActualOutsideNormalCylinder.AwayOutside n := ⟨FiniteKinkPorts.outerMark p,hz⟩
    obtain ⟨⟨b,t⟩,he⟩ := (ActualOutsideNormalCylinder.outsideCylinder n).surjective x
    have hebase := congrArg (fun q : ActualOutsideNormalCylinder.AwayOutside n =>
      (q.val.1 : Plane)) he
    change (b.val.1 : Plane) = (p.1 : Plane) at hebase
    let a : PositiveBoundary sign := ⟨FiniteKinkPlumbing.outsideInclusion sign b.val,
      (outside_mem_positive_iff sign b.val).mpr b.property⟩
    have ha : a ∈ edge sign := by
      apply (outside_mem_negativeFace_iff sign b.val).mpr
      rw [hebase]
      exact mem_sphere_zero_iff_norm.mp p.1.property
    refine ⟨mappingCylinderProduct (blockProjection sign) (a,ActualOutsideNormalCylinder.unitTime t),
      Or.inl ⟨(a,ActualOutsideNormalCylinder.unitTime t),⟨ha,mem_univ _⟩,rfl⟩,?_⟩
    exact congrArg (fun q : ActualOutsideNormalCylinder.AwayOutside n =>
      FiniteKinkPlumbing.outsideInclusion sign q.val) he

theorem blockRealization_negative (sign : Fin n → Bool) :
    blockRealization sign '' negativeCylinder sign (blockProjection sign) = negativeFace sign :=
  Subset.antisymm (blockRealization_negative_subset sign) (blockRealization_negative_surjective sign)

end Poincare4D.ActualKinkyBlockMappingCylinder
