import VariableGlobalTarget
import VariablePhysicalMain
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3VariableGlobal
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk originalDiskGluing originalSourceCollar)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (ICoord JFour)
open ActualC3NativeRadiusReadout (readoutRect)
open ActualC3NegativeNativeReadout (readoutIndex readoutShift)
open ActualC3SupportedRounding (K)
open ActualC3VariableWidth (H)
open ActualC3GlobalRounding (rect_subset_source support_norm_bounds)

lemma homotopy_mem (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    (s : I) {x : ℝ × ℝ} (hx : x ∈ readoutRect) :
    H (s,x) + readoutShift T w ∈ fSrc T (T.children 1 w).1 (readoutIndex T w hk) := by
  have h := ActualC3RoundingNative.crease_norm_bounds (fun q => ActualC3VariableWidth.smoothMax (ActualC3VariableWidth.width s x.1,q))
    hx (ActualC3VariableWidth.smoothMax_bound _ _)
  exact ActualC3RoundingNative.leftPortOffSpineTarget_holds T (T.children 1 w).1
    (T.children 1 w).2 _ (norm_pos_iff.mp h.1.1) (norm_pos_iff.mp h.2.1) h.1.2 h.2.2

def nativeH (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    (p : I × (ℝ × ℝ)) : ieSet T (T.children 1 w).1 :=
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
    (H p + readoutShift T w)

lemma nativeH_continuous (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) :
    Continuous (fun p : I × readoutRect => nativeH T w hk (p.1,p.2)) := by
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  let χ := lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)
  have hc : Continuous (fun p : I × readoutRect => H (p.1,p.2) + readoutShift T w) :=
    (ActualC3VariableWidthPhysical.continuous_H.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).add continuous_const
  have hs : χ.source = fSrc T (T.children 1 w).1 (readoutIndex T w hk) := lChartDiffeo_source _ _
  exact χ.contMDiffOn.continuousOn.comp_continuous hc (fun p =>
    hs.symm ▸ homotopy_mem T w hk p.1 p.2.property)

lemma nativeH_original (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
    (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w))
    (hs : ψ.source = {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < 1/4 ∧ 0 < x.2 ∧ x.2 < 1/4})
    (hread : ∀ x ∈ ψ.source, ∃ (h0 : x.1 ∈ I) (h1 : ((⟨x.1,h0⟩ : I) : ℝ) ≤ t₁),
      ψ x = originalDiskGluing T w (Sum.inr ⟨(⟨x.1,h0⟩, ActualThirdCoreTrack.radialSource (T.kinkCount 2 w) true x.2),h1⟩) ∧
      f (ψ x) = truncC3Map T w (Sum.inr ⟨(⟨x.1,h0⟩, ActualThirdCoreTrack.radialSource (T.kinkCount 2 w) true x.2),h1⟩))
    (s : I) {x : ℝ × ℝ} (hx : x ∈ readoutRect)
    (hH : H (s,x) = ActualC3NegativeNativeReadout.negativePhysical x) :
    nativeH T w hk (s,x) = f (ψ x) := by
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  obtain ⟨h0,h1,_,hf⟩ := hread x (rect_subset_source ψ hs hx)
  obtain ⟨g0,g1,hm,hr⟩ := ActualC3NegativeNativeReadout.readout_explicit T w hk hx
  rw [hk] at hr
  rw [nativeH,hH,lChartDiffeo_apply _ _ _ hm,←hr,←hf]

lemma nativeH_regular (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ x ∈ readoutRect, 5/64 < x.1 → x.1 < 11/64 →
      ContMDiffAt 𝓘(ℝ,ℝ × ℝ) JFour ∞ (fun y => nativeH T w hk (1,y)) x ∧
      MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) JFour (fun y => nativeH T w hk (1,y)) x ∧
      Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour (fun y => nativeH T w hk (1,y)) x) := by
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro x hx ht0 ht1
  let χ := lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)
  let F : (ℝ × ℝ) → ℂ × ℂ := fun y => H (1,y) + readoutShift T w
  have hphys := ActualC3VariableWidthPhysical.H_one_regular x ht0 ht1
  have hs : χ.source = fSrc T (T.children 1 w).1 (readoutIndex T w hk) := lChartDiffeo_source _ _
  have hz : F x ∈ χ.source := hs.symm ▸ homotopy_mem T w hk 1 hx
  have hFs : ContDiffAt ℝ ∞ F x := hphys.1.add contDiffAt_const
  have hf : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) ICoord ∞ F x := hFs.contMDiffAt
  have hc : ContMDiffAt ICoord JFour ∞ χ (F x) :=
    χ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds hz)
  have hdF := hf.mdifferentiableAt (by simp)
  have hdχ := hc.mdifferentiableAt (by simp)
  have hFi : Injective (fderiv ℝ F x) := by
    have hd := hphys.2.1.hasFDerivAt.add_const (readoutShift T w)
    rw [show fderiv ℝ F x = fderiv ℝ (fun y => H (1,y)) x from hd.fderiv]
    exact hphys.2.2
  refine ⟨hc.comp x hf, hdχ.comp x hdF, ?_⟩
  change Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour (χ.toPartialEquiv ∘ F) x)
  rw [mfderiv_comp x hdχ hdF,mfderiv_eq_fderiv]
  exact (ActualThirdCoreTrack.chart_derivative_injective χ hz).comp hFi

end Poincare4D.ActualC3VariableGlobal
