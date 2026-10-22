import RelativeNormalCompact

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.RelativeNormalMain
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalFrameApproximation ActualSmoothNormalQuotientBundle
open RelativeNormalTargets RelativeNormalCompact

/-- Nonvanishing of one continuous section is OPEN in an actual vector
bundle, proved in genuine local trivializations without a global norm. -/
theorem isOpen_nonzero_section
    {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : B→Type*} [∀x,AddCommGroup (V x)] [∀x,TopologicalSpace (V x)]
    [∀x,Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (s : ∀x,V x) (hs : Continuous (fun x=>(⟨x,s x⟩ : TotalSpace F V))) :
    IsOpen {x | s x≠0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let e := trivializationAt F V x
  have he : x∈e.baseSet := mem_baseSet_trivializationAt F V x
  have hc : ContinuousAt (fun y=>(e ⟨y,s y⟩).2) x :=
    ((e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.mpr he))).comp hs.continuousAt).snd
  have hn : (e ⟨x,s x⟩).2≠0 := by
    intro hz
    apply hx
    apply (e.linearEquivAt ℝ x he).injective
    rw [map_zero,Trivialization.linearEquivAt_apply]
    exact hz
  have hnear := hc.eventually_ne hn
  filter_upwards [e.open_baseSet.mem_nhds he,hnear] with y hy hny
  intro hz
  apply hny
  rw [←Trivialization.linearEquivAt_apply (R:=ℝ) e y hy (s y)]
  rw [hz,map_zero]

/-- Complete exact raw relative theorem: the actual canonical quotient
bundle enlarges nonzero-on-S to a true open neighbourhood of S. -/
theorem relativeSmoothNonzeroNormalTarget_holds : relativeSmoothNonzeroNormalTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint sigma hsigma hnonzero a O hO ha hagrees K hK hKS
  obtain ⟨v,hv,hn,N,hN,hKN,hNO,heq⟩ :=
    relativeSmoothNonzeroOnCompactTarget_holds X d hd S hS himm hint sigma hsigma hnonzero
      a O hO ha hagrees K hK hKS
  obtain ⟨R⟩ := regularRoom_of_native_rank d hd S himm hint
  let U : Set ℂ := R.omega
  let B := normalBundleFromCharts hd U (roomCharts hd R)
  letI := B.fiberBundle
  letI := B.vectorBundle
  let q : ∀z:U,NormalFiber d U z := fun z=>Submodule.Quotient.mk (v z)
  have hq : Continuous (fun z:U=>(⟨z,q z⟩ : NormalTotal d U)) :=
    B.quotient_continuous.comp (native_restricted_section_continuous d U v hv.continuous)
  let good : Set U := {z | q z≠0}
  have hgood : IsOpen good := isOpen_nonzero_section (F:=ℂ) q hq
  let Omega : Set ℂ := Subtype.val '' good
  have hOmega : IsOpen Omega := R.omega.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hgood
  have hOmegaU : Omega⊆U := by rintro z ⟨y,hy,rfl⟩;exact y.property
  have hSOmega : S⊆Omega := by
    intro z hz
    exact ⟨⟨z,R.contains hz⟩,hn z hz,rfl⟩
  refine ⟨Omega,hOmega,hSOmega,
    fun z hz=>R.injective_derivative z (hOmegaU hz),
    fun z hz=>R.native_interior z (hOmegaU hz),v,hv.contMDiffOn,?_,
    N∩Omega,hN.inter hOmega,?_,?_,?_⟩
  · rintro z ⟨y,hy,rfl⟩
    exact hy
  · intro z hz
    exact ⟨hKN hz,hSOmega (hKS hz).1⟩
  · intro z hz
    exact ⟨hNO hz.1,hz.2⟩
  · intro z hz
    exact heq z hz.1

#print axioms isOpen_nonzero_section
#print axioms relativeSmoothNonzeroNormalTarget_holds
end Poincare4D.RelativeNormalMain
