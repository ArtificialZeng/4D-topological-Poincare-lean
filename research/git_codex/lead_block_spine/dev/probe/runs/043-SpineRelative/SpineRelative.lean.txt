import CylinderInjective
import CylinderSurjective

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open PlacementContract
variable {n : ℕ}

 instance positiveCompact (s : Fin n → Bool) : CompactSpace (PositiveBoundary s) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

 instance actualCoreCompact (s : Fin n → Bool) : CompactSpace (ActualCore s) :=
  isCompact_iff_compactSpace.mp (isCompact_range (FiniteKinkCore.coreDisk s).continuous)

 instance cylinderCompact (s : Fin n → Bool) : CompactSpace (MappingCylinder (collapseCandidate s)) :=
  (isQuotientMap_adjunctionMk (fun a : PositiveBoundary s => (a, (0 : I))) (collapseCandidate s)).surjective.compactSpace
    (continuous_adjunctionMk _ _)

 def cylinderCandidate (s : Fin n → Bool) : MappingCylinder (collapseCandidate s) ≃ₜ Block s :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (cylinderMapCandidate s) ⟨cylinderMapCandidate_injective s,cylinderMapCandidate_surjective s⟩)
    (cylinderMapCandidate s).continuous

 theorem core_edge (s : Fin n → Bool) (c : ActualCore s) :
    c.val ∈ negativeFace s ↔ c.val ∈ range
      (fun z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n) =>
        FiniteCorrectedOuterMark.correctedMark s (z,GlobalPlumbingCore.normalZero)) := by
  constructor
  · intro hc
    change c.val ∈ range (FiniteCorrectedOuterMark.correctedMark s) at hc
    rw [FiniteCorrectedOuterMark.range_correctedMark] at hc
    obtain ⟨p,hp⟩ := hc
    have hc' : c.val ∈ ActualCore s := c.property
    rw [← hp] at hc'
    have hw := (outside_core_iff s (FiniteKinkPorts.outerMark p)).mp hc'
    refine ⟨p.1,?_⟩
    dsimp only
    rw [FiniteCorrectedOuterMark.correctedMark_center]
    have hp2 : p.2 = GlobalPlumbingCore.normalZero := Subtype.ext hw
    rw [← hp2]
    exact hp
  · rintro ⟨z,hz⟩
    change FiniteCorrectedOuterMark.correctedMark s (z,GlobalPlumbingCore.normalZero) = c.val at hz
    rw [← hz]
    exact ⟨(z,GlobalPlumbingCore.normalZero),rfl⟩

 theorem candidate_product_negative_iff (s : Fin n → Bool) (a : PositiveBoundary s) (t : I) :
    cylinderProductCandidate s (a,t) ∈ negativeFace s ↔ a.val ∈ negativeFace s := by
  constructor
  · intro hh
    have ha : a.val ∈ positiveFace s := a.property
    rw [positive_eq_model] at ha
    rcases ha with ⟨p,hp,he⟩ | ⟨p,hp,he⟩
    · change FiniteKinkRetraction.homotopyFun s (unitInterval.symm t,a.val) ∈ negativeFace s at hh
      rw [← he,homotopy_localRun] at hh
      exact (local_not_negative s (localRun s t p) hh).elim
    · change FiniteKinkRetraction.homotopyFun s (unitInterval.symm t,a.val) ∈ negativeFace s at hh
      rw [← he,homotopy_outsideRun,negative_outside] at hh
      rw [← he]
      exact (negative_outside s p).mpr hh
  · exact candidate_product_negative s a t

 theorem candidate_negative_eq (s : Fin n → Bool) : (cylinderCandidate s) ''
    (mappingCylinderProduct (collapseCandidate s) ''
      ({a : PositiveBoundary s | a.val ∈ negativeFace s} ×ˢ (univ : Set I)) ∪
     mappingCylinderOriginal (collapseCandidate s) ''
      {c : ActualCore s | c.val ∈ range
        (fun z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n) =>
          FiniteCorrectedOuterMark.correctedMark s (z,GlobalPlumbingCore.normalZero))}) = negativeFace s := by
  ext x
  constructor
  · rintro ⟨y,(⟨⟨a,t⟩,⟨ha,_⟩,rfl⟩ | ⟨c,hc,rfl⟩),rfl⟩
    · exact (candidate_product_negative_iff s a t).mpr ha
    · exact (core_edge s c).mpr hc
  · intro hx
    obtain ⟨y,hy⟩ := cylinderMapCandidate_surjective s x
    obtain ⟨y,rfl⟩ := Quot.exists_rep y
    cases y with
    | inl p =>
      refine ⟨mappingCylinderProduct (collapseCandidate s) p,Or.inl ⟨p,?_,rfl⟩,hy⟩
      exact ⟨(candidate_product_negative_iff s p.1 p.2).mp (hy.symm ▸ hx),mem_univ _⟩
    | inr c =>
      refine ⟨mappingCylinderOriginal (collapseCandidate s) c,Or.inr ⟨c,?_,rfl⟩,hy⟩
      change c.val = x at hy
      exact (core_edge s c).mp (hy.symm ▸ hx)

 def blockSpineOne (s : Fin 1 → Bool) : BlockSpine s where
  collapse := collapseCandidate s
  cylinder := cylinderCandidate s
  core_eq := candidate_core_eq s
  boundary_eq := candidate_boundary_eq s
  corner_eq := corner_eq s
  projection_edge := candidate_projection_edge s
  negative_eq := candidate_negative_eq s

end Poincare4D.BlockSpineConstruction
