import JunctionEndpointReadout
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualJunctionTrackPieceCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily fSrc fMap)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- Stage one only: the original endpoint curve has a finite compact smooth
plane-image cover through the same native junction chart, including time zero. -/
theorem junctionEndpointPieceCoverTarget_holds : junctionEndpointPieceCoverTarget := by
  intro T w j
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let δ := min (4*jEta T w j) (1/16)
  have hδ : 0 < δ := lt_min (by positivity [jEta_pos T w j]) (by norm_num)
  have hdη : δ ≤ 4*jEta T w j := min_le_left _ _
  have hd16 : δ ≤ 1/16 := min_le_right _ _
  have hdt : δ < t₁ := by norm_num [t₁]; linarith
  have hd8 : δ < 1/8 := by linarith
  let g : ℂ → ℂ × ℂ := fun z => endpointCoord j z.re
  have hg : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun z : ℂ => (Complex.equivRealProdCLM.symm (jTau j,-z.re/8),0))
    exact (Complex.equivRealProdCLM.symm.contDiff.comp
      (contDiff_const.prodMk (Complex.reCLM.contDiff.neg.div_const 8))).prodMk contDiff_const
  let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) δ
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hm : ∀ z ∈ K, g z ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j) := by
    rintro z ⟨s,hs,rfl⟩
    apply endpoint_mem T w j s hs.1
    linarith [jEta_pos T w j,hs.2]
  obtain ⟨n,e,L,he,hL,hcover,_⟩ :=
    ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds T (T.children 1 w).1
      (junctionIndex T w j) g hg K hK hm
  refine ⟨δ,hδ,hdt,hd8,n,e,L,he,hL,?_⟩
  intro t htδ ht
  have hKt : ((t : ℝ) : ℂ) ∈ K := ⟨t,⟨t.2.1,htδ⟩,rfl⟩
  obtain ⟨i,hi,hei⟩ := hcover ((t : ℝ) : ℂ) hKt (hm _ hKt)
  refine mem_iUnion.mpr ⟨i,((t : ℝ) : ℂ),hi,?_⟩
  exact hei.trans (endpoint_readout T w j t ht (hm _ hKt))

end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.junctionEndpointPieceCoverTarget_holds
