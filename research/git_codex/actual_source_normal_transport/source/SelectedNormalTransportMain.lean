import SourceNormalTransportMain
import NativeSourceAdapter
import FrameThickeningColumns
import FrameThickeningQuotient

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSourceNormalTransport
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSupportedPlumbingIsotopy ActualSelectedPrescribedSigns
open ActualRelativeGermFinite ActualGlobalSourceNormalization ActualDoublePointPlumbing


open ActualSourceNormalTransportSpec ActualFrameFromThickening ActualDoublePointNormalForm
open CoreReembedding.WhitneyGeneralPosition ActualImmersedNormalThickening
set_option linter.style.haveILetI false

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ→X} {S : Set ℂ}

open ActualRelativeGermPlumbing ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualGlobalPlumbingPasting ActualFinitePlumbingRooms

/-- Use the SAME selected J and the actual finite source change exactly once.
Its support inside the clipped full-source F domain is derived from interior S. -/
theorem selectedSameJNormalTransportTarget_holds : selectedSameJNormalTransportTarget := by
  intro X _ _ _ _ d hd S hS hi O u hu Tn P δ ρ hδ hρ hρT hsource J
  obtain ⟨a,b,ε,ha,haδ,hb,hbρ,hε,N,Z,hεN,hdisj,hbranch,hcore,hleft,hright⟩ :=
    selectedSameJGermGlobalTarget_holds X d hd S hS O u Tn P δ ρ hδ hρ hρT hsource J
  let F := prescribedFullFreeImmersion hd hi hu Tn
  let Q := ⋃ k,shift (branchCenter k) '' (N k).Q
  have hsub : Q⊆(F.Omega ×ˢ ball (0:ℂ) F.rho) ∩ (interior S ×ˢ (univ:Set ℂ)) := by
    intro p hp
    have hs := Z.support_sub hp
    exact ⟨⟨F.source_sub (interior_subset hs.2.1),hs.1.2⟩,hs.2⟩
  obtain ⟨F',hΩ,hρ',hH,hcols,V,hV,hfront,hVF,hfixed,hHeq,hveq⟩ :=
    sourceNormalTransportTarget_holds X d S F (Z.K 1) Q Z.compact_support hsub
      (fun p hp=>Z.outside 1 p hp) (fun z=>(Z.axis 1 z).1)
  refine ⟨a,b,ε,ha,haδ,hb,hbρ,hε,N,Z,hεN,hdisj,hbranch,hcore,hleft,hright,
    F',hΩ,hρ',hH,?_,V,hV,?_,?_,hfixed,hHeq,?_⟩
  · intro z hz
    apply hcols z
    rw [←hΩ]
    exact hz
  · simpa only [hΩ] using hfront
  · simpa only [hΩ] using hVF
  · intro z hz
    exact ⟨hveq 0 z hz,hveq 1 z hz⟩

end Poincare4D.ActualSourceNormalTransport
#print axioms Poincare4D.ActualSourceNormalTransport.selectedSameJNormalTransportTarget_holds
