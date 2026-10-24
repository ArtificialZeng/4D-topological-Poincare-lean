import RegularBoundarySeam

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteRegularBoundaryAtlas
open Set Topology GlobalSelfPlumbing
open scoped ContDiff
variable {n : ℕ}

/-- The full original physical boundary is covered by the four explicitly
constructed regular halfspace families, without a remaining port alternative. -/
theorem every_boundary_point (sign : Fin n → Bool) (x : FiniteKinkPlumbing.Space sign)
    (hx : x ∈ FiniteKinkBoundary.boundarySet sign) :
    ∃ (C : RegularChart sign) (p : C.domain), C.map p = x ∧ p.val.1.val = 0 := by
  suffices h : ∃ (C : RegularChart sign) (p : C.domain), C.map p = x by
    obtain ⟨C,p,hp⟩ := h
    exact ⟨C,p,hp,(C.boundary_iff p).mp (hp.symm ▸ hx)⟩
  rcases ActualFiniteBoundaryRegularCover.every_original_boundary_point sign x hx with h|h|h|h
  · obtain ⟨k,c,d,p,hp⟩ := h
    refine ⟨concave sign k c d,(cornerDomainEquiv _).symm p,?_⟩
    change ActualFiniteConcaveCollarPS.chart sign k c d
      ((cornerDomainEquiv _) ((cornerDomainEquiv _).symm p)) = x
    rw [Homeomorph.apply_symm_apply]
    exact hp
  · obtain ⟨b,c,p,hp⟩ := h
    exact ⟨outside sign b c,p,hp⟩
  · obtain ⟨c,d,p,hp⟩ := h
    refine ⟨outer sign c d,(cornerDomainEquiv _).symm p,?_⟩
    change ActualFiniteOuterCornerPS.chart sign c d
      ((cornerDomainEquiv _) ((cornerDomainEquiv _).symm p)) = x
    rw [Homeomorph.apply_symm_apply]
    exact hp
  · obtain ⟨a,ha,hx'⟩ := h
    obtain ⟨c,p,_,_,_,_,_,he⟩ := ActualClosedSeamHalfspaceProof.port_hit sign a.1 a.2 ha
    exact ⟨seam sign a.1 c,p,he.trans hx'⟩

/-- All original finite boundary points have actual regular physical-branch charts;
all their branches have smooth local inverses. Full PS transition compatibility is
not part of this statement and is not inferred merely from this coverage. -/
theorem regularBoundaryAtlasTarget_holds : regularBoundaryAtlasTarget := by
  exact ⟨fun _ sign x hx => every_boundary_point sign x hx,
    fun _ sign C b p hp => regularChart_inverse sign C b p hp⟩

theorem exact_consumer : regularBoundaryAtlasTarget := exactRaw regularBoundaryAtlasTarget_holds

end Poincare4D.ActualFiniteRegularBoundaryAtlas
