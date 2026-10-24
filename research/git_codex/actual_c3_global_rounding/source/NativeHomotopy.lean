import GlobalRoundingTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3GlobalRounding
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk originalDiskGluing originalSourceCollar)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (ICoord JFour)
open ActualC3NativeRadiusReadout (readoutRect)
open ActualC3NegativeNativeReadout (readoutIndex readoutShift)
open ActualC3SupportedRounding (H K)

lemma rect_subset_source {T : LevelTree} {w : Vertex T 2}
    (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w))
    (hs : ψ.source = {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < 1/4 ∧ 0 < x.2 ∧ x.2 < 1/4}) :
    readoutRect ⊆ ψ.source := by
  intro x hx
  rw [hs]
  exact ⟨by linarith [hx.1.1],by linarith [hx.1.2],by linarith [hx.2.1],by linarith [hx.2.2]⟩

lemma homotopy_mem (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    (s : I) {x : ℝ × ℝ} (hx : x ∈ readoutRect) :
    H (s,x) + readoutShift T w ∈ fSrc T (T.children 1 w).1 (readoutIndex T w hk) := by
  have h := ActualC3RoundingNative.crease_norm_bounds (ActualC3SupportedRounding.beta s x.1)
    hx (ActualC3SupportedRounding.beta_bound s x.1 _)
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
    (ActualC3SupportedRounding.continuous_H.comp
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

lemma support_norm_bounds {T : LevelTree} {w : Vertex T 2}
    (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w))
    (hs : ψ.source = {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < 1/4 ∧ 0 < x.2 ∧ x.2 < 1/4})
    (hv : ∀ x ∈ ψ.source, (ψ x : ℂ) = originalSourceCollar (T.kinkCount 2 w) true x)
    {z : OriginalExpandedDisk T w} (hz : z ∈ ψ '' K) :
    FiniteKinkPorts.outerRadius (T.kinkCount 2 w) < ‖(z : ℂ)‖ ∧
      ‖(z : ℂ)‖ < (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) := by
  obtain ⟨x,hx,rfl⟩ := hz
  have ht0 : (5:ℝ)/64 ≤ x.1 := hx.1
  have ht1 : x.1 ≤ (11:ℝ)/64 := hx.2.1
  rw [hv x (rect_subset_source ψ hs (ActualC3SupportedRounding.K_subset_readoutRect hx)),
    ActualOriginalC3TransverseAssembly.originalSourceCollar_norm _ _ _ (by linarith)]
  have hR := FiniteKinkPorts.outerRadius_pos (T.kinkCount 2 w)
  change _ ∧ _ < (1+(1:ℝ)/4)*_
  constructor <;> nlinarith

end Poincare4D.ActualC3GlobalRounding
