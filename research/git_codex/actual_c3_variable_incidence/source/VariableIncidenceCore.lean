import VariableIncidenceTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3VariableIncidence
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk originalDiskGluing originalSourceCollar originalHit)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (ICoord JFour)
open ActualC3NativeRadiusReadout (readoutRect)
open ActualC3NegativeNativeReadout (readoutIndex readoutShift)
open ActualC3SupportedRounding (K)
open ActualC3VariableWidth (H)
open ActualPhaseLiftCompression ActualThirdCoreTrack
open ActualC3RoundingTorusAvoidance (roundingTorusAvoidanceTarget)
open ActualC3VariableGlobal (nativeH)

lemma baseline_incidence (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
    (hf : ∀ z, f (originalDiskGluing T w z) = truncC3Map T w z) :
    let := lChartedSpace (ieFamily T (T.children 1 w).1)
    OriginalSingleTorusIncidence (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
      (crossingAngles true).1 (-(crossingAngles true).2) f
      (originalDiskGluing T w (originalHit T w)) := by
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  obtain ⟨f₀,_,hf₀,_,hi⟩ := ActualOriginalC3TransverseAssembly.originalDiskIncidenceTarget_holds T hT w
  have he : f₀ = f := by
    funext y
    obtain ⟨z,rfl⟩ := ActualOriginalC3TransverseAssembly.diskGluing_surjective T w y
    rw [hf₀,hf]
  rw [he] at hi
  simpa only [hk] using hi

lemma native_ne_marked (hav : roundingTorusAvoidanceTarget)
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    (s : I) {x : ℝ × ℝ} (hx : x ∈ readoutRect)
    (z : ℂ × ℂ) (h1 : ‖z.1‖ = 1) (h2 : ‖z.2‖ = 1) :
    let := lChartedSpace (ieFamily T (T.children 1 w).1)
    nativeH T w hk (s,x) ≠
      (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2).toPartialEquiv z := by
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  change nativeH T w hk (s,x) ≠
    (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2).toPartialEquiv z
  intro he
  let Z1 := ActualTruncatedThirdCoreIncidence.unitPt z.1 h1
  let Z2 := ActualTruncatedThirdCoreIncidence.unitPt z.2 h2
  have hv := congrArg (fVal T (T.children 1 w).1) he
  have hz : z = ((Z1 : ℂ),(Z2 : ℂ)) := rfl
  rw [hz,ActualIncomingNativeCutNextSpec.incoming_marked_chart_unit] at hv
  exact hav T w hk s x hx (Z1,Z2) hv

set_option maxHeartbeats 800000 in
theorem variableIncidence_of_avoidance (hav : roundingTorusAvoidanceTarget) : variableIncidenceTarget := by
  intro T hT w hk
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨f,ψ,G,hf,hglue,hs,hv,hG,hzero,hK,hout,hfixed,hloc,hreg⟩ :=
    ActualC3VariableGlobal.variableGlobalTarget_holds T w hk
  have hi := baseline_incidence T hT w hk f hglue
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  let u := (crossingAngles true).1
  let β := -(crossingAngles true).2
  let y0 := originalDiskGluing T w (originalHit T w)
  have havoid : ∀ (s : I) (z : ℂ × ℂ), ‖z.1‖ = 1 → ‖z.2‖ = 1 →
      ∀ y ∈ ψ '' K, G (s,y) ≠ c.toPartialEquiv z := by
    intro s z h1 h2 y hy
    obtain ⟨x,hx,rfl⟩ := hy
    have hxr := ActualC3SupportedRounding.K_subset_readoutRect hx
    change G (s,ψ x) ≠ _
    rw [hloc s x hxr]
    exact native_ne_marked hav T hT w hk s hxr z h1 h2
  have hy0 : y0 ∉ ψ '' K := by
    intro hy
    have hn := havoid 0 ((u:ℂ),-(β:ℂ))
      (by simp) (by simp) y0 hy
    exact hn ((hzero y0).trans hi.1)
  have hinc : ∀ s : I, OriginalSingleTorusIncidence c u β (fun z => G (s,z)) y0 := by
    intro s
    refine ⟨(hout s y0 hy0).trans hi.1,?_⟩
    intro z h1 h2 y he
    by_cases hy : y ∈ ψ '' K
    · exact False.elim (havoid s z h1 h2 y hy he.symm)
    · change c.toPartialEquiv z = G (s,y) at he
      rw [hout s y hy] at he
      exact hi.2 z h1 h2 y he
  have hgerm : ∀ s : I, (fun z => G (s,z)) =ᶠ[𝓝 y0] f := by
    intro s
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy0] with z hz
    exact hout s z hz
  exact ⟨f,ψ,G,hf,hglue,hs,hv,hG,hzero,hK,hout,hfixed,hloc,hreg,hinc,hgerm⟩

end Poincare4D.ActualC3VariableIncidence
#print axioms Poincare4D.ActualC3VariableIncidence.variableIncidence_of_avoidance
