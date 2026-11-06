import NativeWhitneyCapPerturbSupportLiteral

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCapPerturbSupport
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell)

theorem nativeWhitneyCapPerturbSupportTarget_holds :
    nativeWhitneyCapPerturbSupportTarget := by
  intro X ι _ _ _ _ S g R E i j D C d cap s h room P cells feet A hG hCells hAvoid U hU hJU hUCap
  have hLensC : IsCompact complexLens :=
    planeCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_lens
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
  have hCapClosed : IsClosed cap := ((isCompact_closedBall (0 : ℂ) R).image hG).isClosed
  have hCellCap : Disjoint cells cap := hAvoid.mono_right subset_union_right
  let V := U ∪ d ⁻¹' capᶜ
  have hV : IsOpen V := hU.union (hCapClosed.isOpen_compl.preimage hd)
  have hAV : A ⊆ V := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl (hJU hz)
    · rw [hFeet] at hz
      exact Or.inr (disjoint_left.mp hCellCap hz.2)
  obtain ⟨U₂,hU₂,hA₂,hU₂V,hU₂C⟩ := exists_open_between_and_isCompact_closure hAC hV hAV
  obtain ⟨U₁,hU₁,hA₁,hU₁₂,_hU₁C⟩ := exists_open_between_and_isCompact_closure hAC hU₂ hA₂
  obtain ⟨U₀,hU₀,hA₀,hU₀₁,_hU₀C⟩ := exists_open_between_and_isCompact_closure hAC hU₁ hA₁
  have hU₂Cap : MapsTo d (closure U₂ ∩ interior complexLens) capᶜ := by
    intro z hz
    rcases hU₂V hz.1 with hzU | hzCap
    · exact hUCap z ⟨hzU,hz.2⟩
    · exact hzCap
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
  have hBCap : MapsTo d B capᶜ :=
    fun _ hz => hU₂Cap ⟨subset_closure (hU₁₂ hz.2),hOInterior hz.1⟩
  have hOCells : Disjoint (d '' closure O) cells := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ hzCell
    have hzFoot : z ∈ feet := by
      rw [hFeet]
      exact ⟨hOLens hz,hzCell⟩
    exact disjoint_left.mp hOA hz (Or.inr hzFoot)
  exact ⟨U₀,U₁,U₂,hAC,hALens,hU₀,hU₁,hU₂,hA₀,hU₀₁,hU₁₂,hU₂C,hU₂Cap,
    hKC,sdiff_subset,hKO,hO,hOLens,hOA,hBC,hBCap,hOCells⟩

end Poincare4D.ActualNativeWhitneyCapPerturbSupport
#print axioms Poincare4D.ActualNativeWhitneyCapPerturbSupport.nativeWhitneyCapPerturbSupportTarget_holds
