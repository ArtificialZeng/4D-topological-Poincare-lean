import VariableGlobalPlaneTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3VariableGlobalPlane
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


open ActualC3OriginalPlaneRounding (planeChart planeChart_source collarChart_mem
  planeChart_symm_contDiffAt planeChart_symm_fderiv_injective)

def activeBand : Set (ℝ × ℝ) := {y | 5/64 < y.1 ∧ y.1 < 11/64}

lemma isOpen_activeBand : IsOpen activeBand :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)

/-- A point in a former transition zone, outside the old central plateau. -/
lemma transition_point_mem : ((11/128,1/8) : ℝ × ℝ) ∈ readoutRect ∩ activeBand ∧
    (11/128 : ℝ) < 6/64 := by
  norm_num [activeBand, ActualC3NativeRadiusReadout.readoutRect]

set_option maxHeartbeats 800000 in
theorem variableGlobalPlaneTarget_holds : variableGlobalPlaneTarget := by
  intro T w hk
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨f,ψ,G,hf,hglue,hs,hv,hG,hzero,hK,hout,hends,hloc,hcoord⟩ :=
    ActualC3VariableGlobal.variableGlobalTarget_holds T w hk
  refine ⟨f,ψ,G,hf,hglue,hs,hv,hG,hzero,hK,hout,hends,hloc,hcoord,?_⟩
  intro x hx ht0 ht1
  have hx1 : -1 < x.1 := by linarith [hx.1.1]
  let e := planeChart (T.kinkCount 2 w) hx1
  have hsrc : e.source ⊆ readoutRect := by
    intro y hy
    rw [planeChart_source] at hy
    exact hy.2
  have hex : x ∈ e.source := by
    rw [planeChart_source]
    exact ⟨collarChart_mem _ hx1,hx⟩
  have heCollar : ∀ y, e y = originalSourceCollar (T.kinkCount 2 w) true y := fun _ => rfl
  let g : (ℝ × ℝ) → ieSet T (T.children 1 w).1 := fun y => G (1,ψ y)
  let j : ℂ → ieSet T (T.children 1 w).1 := g ∘ e.symm
  let V : Set ℂ := e '' (e.source ∩ activeBand)
  have hVopen : IsOpen V :=
    e.isOpen_image_of_subset_source (e.open_source.inter isOpen_activeBand) inter_subset_left
  have hVmem : (ψ x : ℂ) ∈ V := by
    refine ⟨x,⟨hex,ht0,ht1⟩,?_⟩
    exact (heCollar x).trans (hv x (ActualC3GlobalRounding.rect_subset_source ψ hs hx)).symm
  refine ⟨V,j,hVopen,hVmem,?_,?_,?_⟩
  · intro z hz
    obtain ⟨y,⟨hy,_⟩,rfl⟩ := hz
    rw [heCollar y]
    exact ActualC3GlobalPlaneGerm.collar_norm_bounds _ (hsrc hy)
  · intro z hz
    obtain ⟨y,⟨hy,hband⟩,rfl⟩ := hz
    have htarget := e.map_source hy
    have hsc : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ × ℝ) ∞ e.symm (e y) :=
      (planeChart_symm_contDiffAt _ hx1 htarget).contMDiffAt
    have hsm : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ × ℝ) e.symm (e y) :=
      hsc.mdifferentiableAt (by simp)
    have hnr : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) JFour ∞ g (e.symm (e y)) ∧
        MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) JFour g (e.symm (e y)) ∧
        Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour g (e.symm (e y))) := by
      have hback : e.symm (e y) ∈ activeBand := by
        rw [e.left_inv hy]
        exact hband
      exact hcoord (e.symm (e y)) (hsrc (e.map_target htarget)) hback.1 hback.2
    refine ⟨hnr.1.comp (e y) hsc,hnr.2.1.comp (e y) hsm,?_⟩
    change Injective (mfderiv 𝓘(ℝ,ℂ) JFour (g ∘ e.symm) (e y))
    rw [mfderiv_comp (e y) hnr.2.1 hsm, mfderiv_eq_fderiv]
    exact hnr.2.2.comp (planeChart_symm_fderiv_injective _ hx1 htarget)
  · intro z hz
    obtain ⟨y,⟨hy,_⟩,heyz⟩ := hz
    have hys := ActualC3GlobalRounding.rect_subset_source ψ hs (hsrc hy)
    have hpoint : ψ y = z := Subtype.ext ((hv y hys).trans ((heCollar y).symm.trans heyz))
    change G (1,z) = G (1,ψ (e.symm (z : ℂ)))
    rw [← heyz,e.left_inv hy,hpoint]

end Poincare4D.ActualC3VariableGlobalPlane
