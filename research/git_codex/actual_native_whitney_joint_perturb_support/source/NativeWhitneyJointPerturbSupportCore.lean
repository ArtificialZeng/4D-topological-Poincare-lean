import NativeWhitneyJointPerturbSupportLiteral
import NativeWhitneyCapRelativeSupportCore
import NativeWhitneySphereRelativeSupportCore
import NativeWhitneyClosedFootSphereRoomCore
import ExteriorIsolation

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyJointPerturbSupport
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalDiskIsolation (compact_complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualNativeWhitneyCapRelativeSupport (nativeWhitneyCapRelativeSupportTarget_holds)
open ActualNativeWhitneySphereRelativeSupport (nativeWhitneySphereRelativeSupportTarget_holds)
open ActualNativeWhitneyClosedFootSphereRoom (nativeWhitneyClosedFootSphereRoomTarget_holds)

theorem nativeWhitneyJointPerturbSupportTarget_holds : nativeWhitneyJointPerturbSupportTarget := by
  intro X ι _ _ _ _ S g R E i j D C d cap s h room P cells feet A Xadd
    hg hCells hAvoid hCorner₀ hCorner₁
  have hLensC : IsCompact complexLens := compact_complexLens
  have hLensClosed := hLensC.isClosed
  have hFrontierLens : frontier complexLens ⊆ complexLens := hLensClosed.frontier_subset
  have hFrontierC := hLensC.of_isClosed_subset isClosed_frontier hFrontierLens
  have hd : Continuous d := C.twist.smooth.continuous
  have hFeet : feet = complexLens ∩ d ⁻¹' cells := by
    ext z
    constructor
    · intro hz
      obtain ⟨q,hq⟩ := mem_iUnion.mp hz
      have hz' : z ∈ complexLens ∩ d ⁻¹' mixedCell (P q).plumbing := by
        rw [(P q).disk_original_preimage]
        exact hq
      exact ⟨hz'.1,mem_iUnion.mpr ⟨q,hz'.2⟩⟩
    · intro hz
      obtain ⟨q,hq⟩ := mem_iUnion.mp hz.2
      refine mem_iUnion.mpr ⟨q,?_⟩
      rw [← (P q).disk_original_preimage]
      exact ⟨hz.1,hq⟩
  have hFeetLens : feet ⊆ complexLens := by
    rw [hFeet]
    exact inter_subset_left
  have hFeetC : IsCompact feet := by
    rw [hFeet]
    exact hLensC.of_isClosed_subset (hLensClosed.inter (hCells.isClosed.preimage hd)) inter_subset_left
  have hAC : IsCompact A := hFrontierC.union hFeetC
  have hALens : A ⊆ complexLens := union_subset hFrontierLens hFeetLens
  obtain ⟨Uc,hUc,hFrontUc,hUcRead,_hCapResidual,_hCapInterior,_hCapHit⟩ :=
    nativeWhitneyCapRelativeSupportTarget_holds X ι S g R E i j D C hCorner₀ hCorner₁
  obtain ⟨Us,hUs,hFrontUs,hUsRead⟩ :=
    nativeWhitneySphereRelativeSupportTarget_holds X ι S g R E i j D C hCorner₀ hCorner₁
  have hCellCap : Disjoint cells cap := hAvoid.mono_right subset_union_right
  have hAllRooms (q : addedSource C.m) :
      ∃ U : Set ℂ, IsOpen U ∧
        closedBall (lowerTwistFitSource C.δ q.val) (P q).plumbing.plumbing.radius ⊆ U ∧
        (∀ z ∈ U ∩ complexLens, d z ∈ range S → z = lowerTwistFitSource C.δ q.val) ∧
        ∀ z ∈ U, d z ∉ cap := by
    have hDisjoint : Disjoint (mixedCell (P q).plumbing) cap :=
      hCellCap.mono_left (subset_iUnion (fun a => mixedCell (P a).plumbing) q)
    obtain ⟨U,hRead,hCap⟩ :=
      (nativeWhitneyClosedFootSphereRoomTarget_holds X ι S g R E i j D C q.val (s q) (room q)
        q.property (h q) (P q)).2 hg hDisjoint
    exact ⟨U,hRead.1,hRead.2.1,hRead.2.2.2,hCap⟩
  choose Ufoot hFootOpen hFootSub hFootSphere hFootCap using hAllRooms
  let V := (Uc ∩ Us) ∪ ⋃ q, Ufoot q
  have hV : IsOpen V := (hUc.inter hUs).union (isOpen_iUnion hFootOpen)
  have hAV : A ⊆ V := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl ⟨hFrontUc hz,hFrontUs hz⟩
    · obtain ⟨q,hq⟩ := mem_iUnion.mp hz
      exact Or.inr (mem_iUnion.mpr ⟨q,hFootSub q hq⟩)
  have hVread (z : ℂ) (hz : z ∈ V ∩ interior complexLens) :
      d z ∉ cap ∧ (d z ∈ range S → z ∈ Xadd) := by
    have hVz : z ∈ (Uc ∩ Us) ∪ ⋃ q, Ufoot q := hz.1
    rcases hVz with hzFront | hzFoot
    · exact ⟨(hUcRead z ⟨hzFront.1,hz.2⟩).2,(hUsRead z ⟨hzFront.2,hz.2⟩).2⟩
    · obtain ⟨q,hzq⟩ := mem_iUnion.mp hzFoot
      refine ⟨hFootCap q z hzq,?_⟩
      intro hs
      exact ⟨q,(hFootSphere q z ⟨hzq,interior_subset hz.2⟩ hs).symm⟩
  obtain ⟨U₂,hU₂,hA₂,hU₂V,hU₂C⟩ := exists_open_between_and_isCompact_closure hAC hV hAV
  obtain ⟨U₁,hU₁,hA₁,hU₁₂,_hU₁C⟩ := exists_open_between_and_isCompact_closure hAC hU₂ hA₂
  obtain ⟨U₀,hU₀,hA₀,hU₀₁,_hU₀C⟩ := exists_open_between_and_isCompact_closure hAC hU₁ hA₁
  have hU₂Joint (z : ℂ) (hz : z ∈ closure U₂ ∩ interior complexLens) :
      d z ∉ cap ∧ (d z ∈ range S → z ∈ Xadd) :=
    hVread z ⟨hU₂V hz.1,hz.2⟩
  let K := complexLens \ U₁
  let O := interior complexLens \ closure U₀
  let B := closure O ∩ closure U₁
  have hKC : IsCompact K := hLensC.diff hU₁
  have hKO : K ⊆ O := by
    intro z hz
    refine ⟨?_,fun h0 => hz.2 (hU₀₁ h0)⟩
    by_contra h
    exact hz.2 (hA₁ (Or.inl ⟨subset_closure hz.1,h⟩))
  have hO : IsOpen O := isOpen_interior.sdiff isClosed_closure
  have hOLens : closure O ⊆ complexLens :=
    closure_minimal (fun _ hz => interior_subset hz.1) hLensClosed
  have hOOutside : closure O ⊆ U₀ᶜ :=
    closure_minimal (fun _ hz h0 => hz.2 (subset_closure h0)) hU₀.isClosed_compl
  have hOA : Disjoint (closure O) A :=
    disjoint_left.mpr fun _ hz hzA => hOOutside hz (hA₀ hzA)
  have hOInterior : closure O ⊆ interior complexLens := by
    intro z hz
    by_contra h
    exact disjoint_left.mp hOA hz (Or.inl ⟨subset_closure (hOLens hz),h⟩)
  have hBC : IsCompact B :=
    hLensC.of_isClosed_subset (isClosed_closure.inter isClosed_closure) (fun _ hz => hOLens hz.1)
  have hXFeet : Xadd ⊆ feet := by
    rintro _ ⟨q,rfl⟩
    exact mem_iUnion.mpr ⟨q,mem_closedBall_self (P q).plumbing.plumbing.radius_pos.le⟩
  have hBJoint : MapsTo d B (cap ∪ range S)ᶜ := by
    intro z hz hHit
    have hRead := hU₂Joint z ⟨subset_closure (hU₁₂ hz.2),hOInterior hz.1⟩
    rcases hHit with hCap | hSphere
    · exact hRead.1 hCap
    · exact disjoint_left.mp hOA hz.1 (Or.inr (hXFeet (hRead.2 hSphere)))
  have hOCells : Disjoint (d '' closure O) cells := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ hzCell
    have hzFoot : z ∈ feet := by
      rw [hFeet]
      exact ⟨hOLens hz,hzCell⟩
    exact disjoint_left.mp hOA hz (Or.inr hzFoot)
  exact ⟨U₀,U₁,U₂,hAC,hALens,hU₀,hU₁,hU₂,hA₀,hU₀₁,hU₁₂,hU₂C,
    fun z hz => (hU₂Joint z hz).1,hKC,sdiff_subset,hKO,hO,hOLens,hOA,hBC,
    fun z hz hCap => hBJoint hz (Or.inl hCap),hOCells,hOInterior,hU₂Joint,hBJoint⟩

end Poincare4D.ActualNativeWhitneyJointPerturbSupport

#print axioms Poincare4D.ActualNativeWhitneyJointPerturbSupport.nativeWhitneyJointPerturbSupportTarget_holds
