import PCA2OffTubes
import PCA2OffOuter
import PCA2Inj
import PCA2Emb
import PCA2SmoothNeg

/-! Conditional assembly on the actual selected small preparations only.
The four remaining geometric predicates are explicit hypotheses, not axioms or producers. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
open PCA2

/-- The small-junction statement supplies all data and coordinate membership. Boundary and off_outer
are proved. Annular tube exclusion, fundamental injectivity, relative embeddings and canonical
negative transitions remain explicit inputs of this conditional result. -/
theorem pcollA2TargetR2_of_junctionSmall
    (hJ : junctionSmallTarget)
    (hT : OffTubesAnnulusProduced hJ)
    (hI : FundamentalInjectivityProduced hJ)
    (hE : EmbProduced hJ)
    (hS : SmoothNegProduced hJ) : pcollA2TargetR2 := by
  intro n sign k N ε₀ hε₀
  let T := chosenTube hJ sign k ε₀ hε₀
  let C := T.coordinates
  refine ⟨{
    ε := C.ε
    ε_pos := C.ε_pos
    ε_lt := T.small.data.ε_lt
    ε_small := C.small
    η₀ := C.η
    η₀_pos := C.η_pos
    η₀_small := C.η_small
    κ := C.κ
    lam := C.lam
    lam_profile := C.profile
    cone_fits := C.fits
    G := pieceMap C N
    periodic := fun q _ => pieceMap_periodic C N q
    inj := fun q hq q' hq' heq => inj_of_fundamental hJ hI sign k N ε₀ hε₀ q q' hq hq' heq
    emb := hE n sign k N ε₀ hε₀
    trace := fun q hq h0 hz => pieceMap_trace C N q hq h0 hz
    boundary := fun q hq => pieceMap_boundary T N q hq
    off_tubes := fun q hq count k' a heq => off_tubes_of_annulus hJ hT sign k N ε₀ hε₀ q hq count k' a heq
    off_outer := fun q hq a => pieceMap_off_outer C N q hq a
    local_formula := fun q hq hd hlo hhi => pieceMap_local_formula C N q hq hd hlo hhi
    outside_formula := fun q hq hd hlo hhi => pieceMap_outside_formula C N q hq hd hlo hhi
    cone_formula := fun j q hq hd hlo hhi => pieceMap_cone_formula C N j q hq hd hlo hhi
    smooth_neg := hS n sign k N ε₀ hε₀ }, T.epsilon_le⟩

end Poincare4D.ParentCollarLead
