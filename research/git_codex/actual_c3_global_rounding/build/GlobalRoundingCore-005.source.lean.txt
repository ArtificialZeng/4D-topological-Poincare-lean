import NativeHomotopy
import PastingMain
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

lemma central_regularity (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w))
      (G : I × OriginalExpandedDisk T w → ieSet T (T.children 1 w).1),
      (∀ (s : I) x, x ∈ readoutRect → G (s,ψ x) = nativeH T w hk (s,x)) →
      ∀ x ∈ readoutRect, 6/64 < x.1 → x.1 < 10/64 →
        ContMDiffAt 𝓘(ℝ,ℝ × ℝ) JFour ∞ (fun y => G (1,ψ y)) x ∧
        MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) JFour (fun y => G (1,ψ y)) x ∧
        Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour (fun y => G (1,ψ y)) x) := by
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro ψ G hloc x hx ht0 ht1
  obtain ⟨g,hg,_,_,hreg⟩ := ActualC3RoundingNative.roundedNativeTarget_holds T w hk
    ActualC3SupportedRounding.eps (by norm_num [ActualC3SupportedRounding.eps])
  have he : (fun y => G (1,ψ y)) =ᶠ[𝓝 x] g := by
    filter_upwards [ActualC3NativeRadiusReadout.isOpen_readoutRect.mem_nhds hx,
      (isOpen_lt continuous_const continuous_fst).mem_nhds ht0,
      (isOpen_lt continuous_fst continuous_const).mem_nhds ht1] with y hy hy0 hy1
    rw [hloc 1 y hy,hg y,nativeH,ActualC3SupportedRounding.H_one_core y hy0.le hy1.le]
  have hr := hreg x hx
  refine ⟨hr.1.congr_of_eventuallyEq he,hr.2.1.congr_of_eventuallyEq he,?_⟩
  have hd : mfderiv 𝓘(ℝ,ℝ × ℝ) JFour (fun y => G (1,ψ y)) x =
      mfderiv 𝓘(ℝ,ℝ × ℝ) JFour g x := he.mfderiv_eq
  rw [hd]
  exact hr.2.2

set_option maxHeartbeats 800000 in
theorem globalRoundingTarget_holds : globalRoundingTarget := by
  intro T w hk
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨f,ψ,hf,hglue,hs,_,hv,hread⟩ := ActualC3NegativeSourceChart.negativeSourceChartTarget_holds T w hk
  have hr := rect_subset_source ψ hs
  let U : Set (OriginalExpandedDisk T w) := ψ '' readoutRect
  have hU : IsOpen U := ψ.isOpen_image_of_subset_source ActualC3NativeRadiusReadout.isOpen_readoutRect hr
  have hUt : U ⊆ ψ.target := fun _ hz => by
    obtain ⟨x,hx,rfl⟩ := hz
    exact ψ.map_source (hr hx)
  have hinv : ∀ z : U, ψ.symm z ∈ readoutRect := by
    intro z
    obtain ⟨x,hx,hxz⟩ := z.property
    rw [←hxz,ψ.left_inv (hr hx)]
    exact hx
  let coord : U → readoutRect := fun z => ⟨ψ.symm z,hinv z⟩
  have hc : Continuous coord :=
    (ψ.continuousOn_symm.comp_continuous continuous_subtype_val (fun z => hUt z.property)).subtype_mk _
  have hcback : ∀ z : U, ψ (coord z) = z := fun z => ψ.right_inv (hUt z.property)
  let h : I × U → ieSet T (T.children 1 w).1 :=
    (fun p : I × readoutRect => nativeH T w hk (p.1,p.2)) ∘ (fun p : I × U => (p.1,coord p.2))
  have hcprod : Continuous (fun p : I × U => (p.1,coord p.2)) :=
    continuous_fst.prodMk (hc.comp continuous_snd)
  have hh : Continuous h := by
    exact (nativeH_continuous T w hk).comp hcprod
  have hK : IsCompact (ψ '' K) := ActualC3SupportedRounding.isCompact_K.image_of_continuousOn
    (ψ.continuousOn.mono (ActualC3SupportedRounding.K_subset_readoutRect.trans hr))
  have hKU : ψ '' K ⊆ U := image_mono ActualC3SupportedRounding.K_subset_readoutRect
  have hzero : ∀ z : U, h (0,z) = f z := by
    intro z
    change nativeH T w hk (0,coord z) = f z
    rw [nativeH_original T w hk f ψ hs hread 0 (coord z).property (ActualC3SupportedRounding.H_zero _),hcback z]
  have hrel : ∀ (s : I) (z : U), (z : OriginalExpandedDisk T w) ∉ ψ '' K → h (s,z) = f z := by
    intro s z hz
    have hn : (coord z : ℝ × ℝ) ∉ K := fun hcK => hz ⟨coord z,hcK,hcback z⟩
    change nativeH T w hk (s,coord z) = f z
    rw [nativeH_original T w hk f ψ hs hread s (coord z).property
      (ActualC3SupportedRounding.H_eq_original_outside s _ hn),hcback z]
  obtain ⟨G,hG,hlocal,houtside,hinit⟩ := ActualC3CompactPasting.exists_pasted_homotopy
    f U (ψ '' K) h hf hU hK.isClosed hKU hh hzero hrel
  have hloc : ∀ (s : I) x, x ∈ readoutRect → G (s,ψ x) = nativeH T w hk (s,x) := by
    intro s x hx
    have hlocalx := hlocal s ⟨ψ x,⟨x,hx,rfl⟩⟩
    change G (s,ψ x) = nativeH T w hk (s,ψ.symm (ψ x)) at hlocalx
    simpa only [ψ.left_inv (hr hx)] using hlocalx
  refine ⟨f,ψ,G,hf,hglue,hs,hv,hG,hinit,hK,houtside,?_,hloc,central_regularity T w hk ψ G hloc⟩
  intro s z hz
  apply houtside s z
  intro hzk
  obtain ⟨ha,hb⟩ := support_norm_bounds ψ hs hv hzk
  exact hz.elim (not_le_of_gt ha) (not_le_of_gt hb)

end Poincare4D.ActualC3GlobalRounding
#print axioms Poincare4D.ActualC3GlobalRounding.globalRoundingTarget_holds
