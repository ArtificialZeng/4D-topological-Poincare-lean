import RoundedNativeTarget
import CreaseRankMain
import ThirdCoreNativeTransverse
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3RoundingNative
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (ICoord JFour)
open ActualC3NativeRadiusReadout (readoutRect)
open ActualC3NegativeNativeReadout (readoutIndex readoutShift)
open ActualC3SmoothCrease (creaseMap smoothCrease)

/-- The rank producer uses the exact same formula in affine source coordinates. -/
theorem same_crease (β : ℝ → ℝ) :
    ActualC3SmoothCreaseRank.creaseMap (fun y => β y.2) ∘ ActualC3SmoothCreaseRank.actualAffine =
      creaseMap β := by
  funext x
  simp only [Function.comp_apply, ActualC3SmoothCreaseRank.creaseMap,
    ActualC3SmoothCreaseRank.actualAffine, creaseMap]
  rw [show 2-8*((1-x.1)/8)=1+x.1 by ring,
    show 3*Real.pi/2+(x.2-1/8)-β (x.2-1/8) =
      3*Real.pi/2+(x.2-1/8-β (x.2-1/8)) by ring]

/-- No injectivity assumption: the actual scalar supplier feeds the proved kernel computation. -/
theorem rounded_rank (eps : ℝ) {x : ℝ × ℝ} (hx : x ∈ readoutRect) :
    DifferentiableAt ℝ (creaseMap (smoothCrease eps)) x ∧
      Injective (fderiv ℝ (creaseMap (smoothCrease eps)) x) := by
  have hB : DifferentiableAt ℝ (fun y : ℝ × ℝ => smoothCrease eps y.2)
      (ActualC3SmoothCreaseRank.actualAffine x) :=
    ((ActualC3SmoothCrease.smoothCrease_contDiff eps).comp contDiff_snd).differentiable (by simp) _
  simpa only [same_crease] using
    ActualC3SmoothCreaseRank.actualCrease_differentiable_injective hx.1.1 hx.1.2 hB

def shiftedCrease (eps : ℝ) (c : ℂ × ℂ) (x : ℝ × ℝ) : ℂ × ℂ := creaseMap (smoothCrease eps) x + c

theorem shiftedCrease_smooth (eps : ℝ) (c : ℂ × ℂ) : ContDiff ℝ ∞ (shiftedCrease eps c) :=
  (ActualC3SmoothCrease.creaseMap_contDiff eps).add contDiff_const

theorem shiftedCrease_rank (eps : ℝ) (c : ℂ × ℂ) {x : ℝ × ℝ} (hx : x ∈ readoutRect) :
    Injective (fderiv ℝ (shiftedCrease eps c) x) := by
  have h := rounded_rank eps hx
  have hd := h.1.hasFDerivAt.add_const c
  rw [show fderiv ℝ (shiftedCrease eps c) x = fderiv ℝ (creaseMap (smoothCrease eps)) x from hd.fderiv]
  exact h.2

theorem roundedNativeTarget_holds : roundedNativeTarget := by
  intro T w hk eps he
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  let χ := lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)
  let F := shiftedCrease eps (readoutShift T w)
  let g := χ.toPartialEquiv ∘ F
  have hs : χ.source = fSrc T (T.children 1 w).1 (readoutIndex T w hk) := lChartDiffeo_source _ _
  have hmem : ∀ x ∈ readoutRect, F x ∈ fSrc T (T.children 1 w).1 (readoutIndex T w hk) :=
    fun x hx => (roundingContainmentTarget_holds T w hk eps he x hx).2.2
  have hread : ∀ x (hx : x ∈ readoutRect), g x = fMap T (T.children 1 w).1 (readoutIndex T w hk) ⟨F x,hmem x hx⟩ := by
    intro x hx
    exact lChartDiffeo_apply _ _ _ (hmem x hx)
  refine ⟨g,fun _ => rfl,?_,?_,?_⟩
  · intro x hx
    exact ⟨hmem x hx,hread x hx⟩
  · intro x hx hstrip
    obtain ⟨h0,h1,hq,hread0⟩ := ActualC3NegativeNativeReadout.readout_explicit T w hk hx
    refine ⟨h0,h1,?_⟩
    rw [hread x hx,hread0]
    apply congrArg (fMap T (T.children 1 w).1 (readoutIndex T w hk))
    apply Subtype.ext
    exact congrArg (fun z => z + readoutShift T w) (ActualC3SmoothCrease.creaseMap_smooth_eq eps he x hstrip)
  · intro x hx
    have hz : F x ∈ χ.source := hs.symm ▸ hmem x hx
    have hf : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) ICoord ∞ F x :=
      (shiftedCrease_smooth eps (readoutShift T w)).contMDiff.contMDiffAt
    have hc : ContMDiffAt ICoord JFour ∞ χ (F x) :=
      χ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds hz)
    have hdF := hf.mdifferentiableAt (by simp)
    have hdχ := hc.mdifferentiableAt (by simp)
    refine ⟨hc.comp x hf,hdχ.comp x hdF,?_⟩
    change Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour (χ.toPartialEquiv ∘ F) x)
    rw [mfderiv_comp x hdχ hdF,mfderiv_eq_fderiv]
    exact (ActualThirdCoreTrack.chart_derivative_injective χ hz).comp
      (shiftedCrease_rank eps (readoutShift T w) hx)

end Poincare4D.ActualC3RoundingNative
#print axioms Poincare4D.ActualC3RoundingNative.roundedNativeTarget_holds
