import SelfSourceSeparation
import SelfWholeSourceLaws

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalInteriorSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualDoublePointPlumbing ActualDoublePointNormalForm
open ActualOriginalFiniteMixedPlumbing ActualOriginalClosedMixedPairs

/-- The SAME immersed map has two actual disjoint source branches. Shrinking
into the complement of the full remaining source image prevents hidden branches;
all full-source union identities are recovered from the actual branch records. -/
theorem isolatedSelfPlumbingTarget_holds : isolatedSelfPlumbingTarget := by
  intro X _ _ _ _ f hf S hS x y q hx hy hxy hxInt hyInt hint htrans hTwo
  obtain ⟨L,R,U,hL,hR,hLc,hRc,hD,hxL,hyR,hUniqueL,hUniqueR,hU,hqU,hDecU⟩ :=
    self_source_separation f hf.continuous S hS x y q hxy hxInt hyInt hTwo
  obtain ⟨P⟩ := isolatedMixedPlumbingTarget_holds X f f hf hf L R hLc hRc
    x y q hx hy hxL hyR hint htrans hUniqueL hUniqueR
  obtain ⟨P',_hChart,_hRadius,hNeighborhood,_hSubcell⟩ :=
    mixedPlumbingShrinkTarget_holds X f f hf hf L R x y q P U hU hqU
  obtain ⟨hRec⟩ := closedMixedPairRecognitionTarget_holds X f f L R x y q P'
  have hDec : ∀ z∈S, f z∈P'.neighborhood → z∈L∪R :=
    fun z hz hzN => hDecU z hz (hNeighborhood hzN).2
  obtain ⟨hFoot,hPre,hImage⟩ := self_whole_source_laws hL hR hD P' hRec hDec
  exact ⟨{
    leftSource := L
    rightSource := R
    left_subset := hL
    right_subset := hR
    branches_disjoint := hD
    localData := P'
    recognition := hRec
    whole_source_decomposition := hDec
    source_footprints_disjoint := hFoot
    whole_source_preimage := hPre
    whole_model_image := hImage }⟩

end Poincare4D.ActualOriginalInteriorSelfPlumbing
#print axioms Poincare4D.ActualOriginalInteriorSelfPlumbing.isolatedSelfPlumbingTarget_holds
