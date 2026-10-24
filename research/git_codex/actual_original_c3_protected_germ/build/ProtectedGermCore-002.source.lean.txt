import ProtectedGermCalculus

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalC3ProtectedGerm
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualC3SourceSmoothInverse
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualThirdCoreTrack ActualIncomingNativeCutNextSpec
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)

/-- Actual common open germ, transported through the genuine original collar
inverse and the literal quotient gluing, for ANY agreeing extension F. -/
theorem originalC3ProtectedGermTarget_holds : originalC3ProtectedGermTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  dsimp only
  intro F hF
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  let x0 : ℝ × ℝ := (1/8,7/36)
  obtain ⟨f,ψ,_hcont,hf,hψ0,hψhit,hψform,_hdet,hg,_hmd,_htrans,_hinc⟩ :=
    originalDiskNativeTarget_holds T hT w
  have hFf : ∀ a : OriginalExpandedDisk T w,F a=f a := by
    intro a
    obtain ⟨y,rfl⟩ := (diskGluing_quotient T w).surjective a
    rw [hF y,hf y]
  obtain ⟨e,he0,heq,hes,heis⟩ := sourceSmoothInverseTarget_holds.2
    (T.kinkCount 2 w) negative x0 (by norm_num [x0])
  have hparam : (fun x : ℝ × ℝ => f (ψ x)) =ᶠ[𝓝 x0]
      (fun x => c (markedTrack negative x)) := by
    have h := hg.comp_tendsto (e2Prod.symm.continuousAt (x:=x0)).tendsto
    simpa only [Function.comp_def,diskChartedC3,nativeTrack,ContinuousLinearEquiv.apply_symm_apply] using h
  have hmark0 : markedTrack negative x0∈c.source := by
    rw [show x0=(1/8,7/36) from rfl,markedTrack_crossing]
    apply incoming_marked_chart_annulus T hT _ _
    constructor <;> norm_num [annulus,TorusNeighborhood.collarWidth]
  have hnear : ∀ᶠ x : ℝ × ℝ in 𝓝 x0,
      x∈ψ.source ∧ x∈e.source ∧ f (ψ x)=c (markedTrack negative x) ∧
        markedTrack negative x∈c.source := by
    filter_upwards [ψ.open_source.mem_nhds hψ0,e.open_source.mem_nhds he0,hparam,
      (markedTrack_smooth negative).continuous.continuousAt.eventually
        (c.open_source.mem_nhds hmark0)] with x hψ he hformula hc
    exact ⟨hψ,he,hformula,hc⟩
  obtain ⟨W,hW,hWo,h0W⟩ := _root_.eventually_nhds_iff.mp hnear
  have hWe : W⊆e.source := fun x hx => (hW x hx).2.1
  let V : Set ℂ := e '' W
  have hVo : IsOpen V := e.isOpen_image_of_subset_source hWo hWe
  have hehit : e x0=(originalDiskGluing T w (originalHit T w):ℂ) := by
    rw [heq x0 he0,← (hψform x0 hψ0).2.2.2.2,hψhit]
  have h0V : (originalDiskGluing T w (originalHit T w):ℂ)∈V :=
    ⟨x0,h0W,hehit⟩
  have hVball : V⊆ball 0 ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨ht,ht',_hr,_hr',_hψ⟩ := hψform x (hW x hx).1
    rw [mem_ball_zero_iff,heq x (hWe hx),originalSourceCollar_norm _ _ _ (by linarith)]
    apply mul_lt_mul_of_pos_right _ (FiniteKinkPorts.outerRadius_pos _)
    dsimp only [t₁]
    linarith
  let G : ℂ → ieSet T (T.children 1 w).1 := fun z => c (markedTrack negative (e.symm z))
  have hFG : EqOn F G V := by
    rintro _ ⟨x,hx,rfl⟩
    have hψe : (ψ x:ℂ)=e x := ((hψform x (hW x hx).1).2.2.2.2).trans (heq x (hWe hx)).symm
    change F (e x)=c (markedTrack negative (e.symm (e x)))
    rw [e.left_inv (hWe hx),← hψe,hFf]
    exact (hW x hx).2.2.1
  refine ⟨V,hVo,h0V,hVball,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := hz
  have hext : e x∈e.target := e.map_source (hWe hx)
  have ht : -1<(e.symm (e x)).1 := by
    rw [e.left_inv (hWe hx)]
    have ht0 := (hψform x (hW x hx).1).1
    linarith
  have hct : markedTrack negative (e.symm (e x))∈c.source := by
    rw [e.left_inv (hWe hx)]
    exact (hW x hx).2.2.2
  have hG := inverse_native_formula_regular c negative e hes heis (e x) hext ht hct
  have hlocal : F =ᶠ[𝓝 (e x)] G := by
    filter_upwards [hVo.mem_nhds (show e x∈V from ⟨x,hx,rfl⟩)] with z hz
    exact hFG hz
  refine ⟨hG.1.congr_of_eventuallyEq hlocal,?_⟩
  rw [hlocal.mfderiv_eq]
  exact hG.2

end Poincare4D.ActualOriginalC3ProtectedGerm
#print axioms Poincare4D.ActualOriginalC3ProtectedGerm.originalC3ProtectedGermTarget_holds
