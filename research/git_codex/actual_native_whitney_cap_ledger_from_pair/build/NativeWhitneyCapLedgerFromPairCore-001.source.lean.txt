import NativeWhitneyCapLedgerFromPairLiteral
import NativeWhitneySignedSmoothSpliceFromPairCore
import NativeWhitneyTwistSphereReadRetainedCore
import NativeWhitneyAddedMixedCellFamilyCore
import NativeWhitneyCapRelativeSupportCore
import NativeWhitneyCapPerturbSupportCore
import NativeWhitneyCapTransverseLedgerCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCapLedgerFromPair
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyAddedClosedMixedCell (correctedMixedDisk)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualNativeWhitneySignedSmoothSpliceFromPair (nativeWhitneySignedSmoothSpliceFromPairTarget_holds)
open ActualNativeWhitneyTwistSphereReadRetained (nativeWhitneyTwistSphereReadRetainedTarget_holds)
open ActualNativeWhitneyTwistNewHitTransverse (nativeWhitneyTwistNewHitTransverseTarget_holds)
open ActualNativeWhitneyAddedMixedCellFamily (nativeWhitneyAddedMixedCellFamilyTarget_holds)
open ActualNativeWhitneyCapRelativeSupport (nativeWhitneyCapRelativeSupportTarget_holds)
open ActualNativeWhitneyCapPerturbSupport (nativeWhitneyCapPerturbSupportTarget_holds)
open ActualNativeWhitneyCapTransverseLedger (nativeWhitneyCapTransverseLedgerTarget_holds)

theorem nativeWhitneyCapLedgerFromPairTarget_holds :
    nativeWhitneyCapLedgerFromPairTarget := by
  intro X ι _ _ _ _ oX S g R E i j μ hR hS hg hSr hSi hgr hgi hSf hgf hPair hμ hi hj
  obtain ⟨D,hEnd₀,hEnd₁,_⟩ := nativeWhitneySignedSmoothSpliceFromPairTarget_holds
    X ι oX S g R E i j μ hR hS hg hSr hSi hgr hgi hSf hgf hPair hμ hi hj
  obtain ⟨C,hSphere⟩ := nativeWhitneyTwistSphereReadRetainedTarget_holds X ι S g R E i j D
  have hGeom := nativeWhitneyTwistNewHitTransverseTarget_holds X ι S g R E i j D C hS hSr hSphere
  obtain ⟨s,h,V,P,hFinite,hInjective,_,_,hPairwise,hQ,hQDisj⟩ :=
    nativeWhitneyAddedMixedCellFamilyTarget_holds X ι S g R E i j D C hS hSr hg.continuous hSf hGeom
  let d := correctedMixedDisk C
  let Q := ⋃ q, mixedCell (P q).plumbing
  let cap := g '' closedBall (0 : ℂ) R
  have hQCap : Disjoint Q (d '' frontier complexLens ∪ cap) :=
    hQDisj.mono_right (fun _ hz => hz.elim Or.inl (fun hcap => Or.inr (Or.inl hcap)))
  obtain ⟨U,hU,hUJ,hUavoid,_⟩ :=
    nativeWhitneyCapRelativeSupportTarget_holds X ι S g R E i j D C hEnd₀ hEnd₁
  obtain ⟨U₀,U₁,U₂,_,_,_,hU₁,_,_,_,hU₁U₂,_,hU₂Avoid,_,_,hKO,hO,hOLens,hOProt,_,_,hOCell⟩ :=
    nativeWhitneyCapPerturbSupportTarget_holds X ι S g R E i j D C s h V P
      hg.continuous hQ hQCap U hU hUJ (fun z hz => (hUavoid z hz).2)
  let O := interior complexLens \ closure U₀
  have hOI : closure O ⊆ interior complexLens := by
    intro z hz
    by_contra hn
    have hf : z ∈ frontier complexLens := ⟨subset_closure (hOLens hz),hn⟩
    exact disjoint_left.mp hOProt hz (Or.inl hf)
  have hClosureAvoid (z : ℂ) (hz : z ∈ closure U₁ ∩ interior complexLens) : d z ∉ cap :=
    hU₂Avoid ⟨subset_closure (hU₁U₂ hz.1),hz.2⟩
  have hClosedSupport : MapsTo d (closure O) Qᶜ :=
    fun z hz => disjoint_left.mp hOCell ⟨z,hz,rfl⟩
  obtain ⟨β,hβ,hRank,hInterior,hSelf,hTrip,hClean,hRel,hEq,hβQ,hβCells,_,
      hPlane,hCompl,hCrossings⟩ :=
    nativeWhitneyCapTransverseLedgerTarget_holds X ι S g R E i j D C hg
      s h V P U₁ O hU₁ hO hKO hOI hClosureAvoid hQ hClosedSupport
  have hGerm (z : ℂ) (hz : z ∈ frontier complexLens) : β =ᶠ[𝓝 z] d := by
    have hzO : z ∈ (closure O)ᶜ := fun hc => disjoint_left.mp hOProt hc (Or.inl hz)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzO] with y hy using hEq hy
  exact ⟨D,C,hSphere,hGeom,s,h,V,P,hFinite,hInjective,hPairwise,hQ,hQDisj,
    O,β,hO,hOI,hRel,hEq,hGerm,hβ,hRank,hInterior,hSelf,hTrip,hClean,hβQ,hβCells,
    hPlane,hCompl,hCrossings⟩

end Poincare4D.ActualNativeWhitneyCapLedgerFromPair
#print axioms Poincare4D.ActualNativeWhitneyCapLedgerFromPair.nativeWhitneyCapLedgerFromPairTarget_holds
