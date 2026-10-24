import RegularBoundaryCoordinates

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteRegularBoundaryAtlas
open Set Topology GlobalSelfPlumbing
open scoped ContDiff
variable {n : ℕ}

/-- The unchanged actual concave chart, only permuting its halfspace coordinates. -/
def concave (sign : Fin n → Bool) (k : Fin n) (c d : ℝ) : RegularChart sign where
  domain := cornerHomeo ⁻¹' ActualFiniteConcaveCollarPS.domain
  open_domain := ActualFiniteConcaveCollarPS.isOpen_domain.preimage cornerHomeo.continuous
  map := fun p => ActualFiniteConcaveCollarPS.chart sign k c d (cornerDomainEquiv _ p)
  open_map := (ActualFiniteConcaveCollarPS.isOpenEmbedding_chart sign k c d).comp (cornerDomainEquiv _).isOpenEmbedding
  boundary_iff p := ActualFiniteConcaveCollarPS.chart_boundary_iff sign k c d (cornerDomainEquiv _ p)
  piece := cornerPiece
  closed_piece := cornerPiece_closed
  pieces_cover p _ := cornerPiece_cover p
  extension b p := ActualFiniteConcaveCollarPS.extension c d b (reorder p)
  smooth b := smooth_reorder (ActualFiniteConcaveCollarPS.extension_contDiff c d b)
  physical b p hp := by
    refine Or.inl ⟨k,LocalPlumbingInwardCollar.localCollar (sign k)
      (ActualFiniteConcaveCollarPS.parameters c d (cornerDomainEquiv _ p)),rfl,?_⟩
    exact (ActualFiniteConcaveCollarPS.realization_physical (sign k) c d (cornerDomainEquiv _ p)).trans
      (ActualFiniteConcaveCollarPS.extension_agrees c d b (reorder (raw p.val)) hp).symm
  rank b p hp := rank_reorder (ActualFiniteConcaveCollarPS.extension_contDiff c d b) _
    (ActualFiniteConcaveCollarPS.extension_derivative_injective c d b (cornerDomainEquiv _ p) hp)

/-- The unchanged original outer-rim chart, with the same coordinate permutation. -/
def outer (sign : Fin n → Bool) (c d : ℝ) : RegularChart sign where
  domain := cornerHomeo ⁻¹' ActualFiniteOuterCornerPS.domain
  open_domain := ActualFiniteOuterCornerPS.isOpen_domain.preimage cornerHomeo.continuous
  map := fun p => ActualFiniteOuterCornerPS.chart sign c d (cornerDomainEquiv _ p)
  open_map := (ActualFiniteOuterCornerPS.isOpenEmbedding_chart sign c d).comp (cornerDomainEquiv _).isOpenEmbedding
  boundary_iff p := ActualFiniteOuterCornerPS.chart_boundary_iff sign c d (cornerDomainEquiv _ p)
  piece := cornerPiece
  closed_piece := cornerPiece_closed
  pieces_cover p _ := cornerPiece_cover p
  extension b p := ActualFiniteOuterCornerPS.extension n c d b (reorder p)
  smooth b := smooth_reorder (ActualFiniteOuterCornerPS.extension_contDiff n c d b)
  physical b p hp := by
    refine Or.inr ⟨ActualFiniteOuterCornerPS.representative n c d (cornerDomainEquiv _ p),
      (ActualFiniteOuterCornerPS.chart_representative sign c d (cornerDomainEquiv _ p)).symm,?_⟩
    exact (ActualFiniteOuterCornerPS.representative_physical n c d (cornerDomainEquiv _ p)).trans
      (ActualFiniteOuterCornerPS.extension_agrees n c d b (reorder (raw p.val)) hp).symm
  rank b p hp := rank_reorder (ActualFiniteOuterCornerPS.extension_contDiff n c d b) _
    (ActualFiniteOuterCornerPS.extension_derivative_injective n c d b (cornerDomainEquiv _ p) hp)

/-- Both original outside sheet families. Repeated pieces here represent one smooth map. -/
def outside (sign : Fin n → Bool) (b : Bool) (c : ℝ) : RegularChart sign where
  domain := ActualFiniteOutsideSheetPS.domain n b
  open_domain := ActualFiniteOutsideSheetPS.isOpen_domain n b
  map := ActualFiniteOutsideSheetPS.chart sign b c
  open_map := ActualFiniteOutsideSheetPS.isOpenEmbedding_chart sign b c
  boundary_iff := ActualFiniteOutsideSheetPS.chart_boundary_iff sign b c
  piece _ := univ
  closed_piece _ := isClosed_univ
  pieces_cover _ _ := ⟨false,mem_univ _⟩
  extension _ := ActualFiniteOutsideSheetPS.physical n b c
  smooth _ := ActualFiniteOutsideSheetPS.physical_contDiff n b c
  physical _ p _ := by
    obtain ⟨q,hq,hr⟩ := ActualFiniteOutsideSheetPS.chart_representative sign b c p
    exact Or.inr ⟨q,hq.symm,hr⟩
  rank _ p _ := ActualFiniteOutsideSheetPS.physical_derivative_injective n b c p

/-- Every regular physical branch of these actual charts has a local smooth inverse,
including points on its closed boundary piece. -/
theorem regularChart_inverse (sign : Fin n → Bool) (C : RegularChart sign)
    (b : Bool) (p : C.domain) (hp : p.val ∈ C.piece b) :
    ActualBoundaryPieceInverses.SmoothInverseAt (C.extension b) (raw p.val) := by
  apply ActualBoundaryPieceInverses.smoothInverseAt_of_injective
    (C.smooth b).contDiffAt (C.rank b p hp)
  norm_num [E,ActualFiniteOutsideSheetPS.E,Module.finrank_prod]

end Poincare4D.ActualFiniteRegularBoundaryAtlas
