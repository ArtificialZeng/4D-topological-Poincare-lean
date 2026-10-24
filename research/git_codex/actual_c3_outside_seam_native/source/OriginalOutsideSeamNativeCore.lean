import OriginalOutsideSeamNativeTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3OriginalOutsideSeamNative
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkPorts (outerRadius)
open GlobalSelfPlumbing (normalRadius)
open ThreeStageSmoothAtlas (eArg)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualC3OutsideSeamSource
open ActualC3OutsideTimeZero
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (JFour)

lemma sourceBox_eq_outsideBox : sourceBox = outsideBox := by
  ext x
  simp only [sourceBox, outsideBox, mem_prod, mem_Ioo, mem_ofPred_eq]
  tauto

lemma sourceBox_open : IsOpen sourceBox := isOpen_Ioo.prod isOpen_Ioo

lemma circle_inverse (m : ℕ) (τ : ℝ) :
    ((FiniteOuterCoordinates.circleCoordinate m).symm
      (τ : DifferentialGeometry.Topology.loopCircle) : ℂ) = outerRadius m • eArg τ := by
  rw [FiniteOuterCoordinates.circleCoordinate_symm_coe, ThreeStageSmoothAtlas.phase_eq_eArg]

lemma seam_source_child (T : LevelTree) (w : Vertex T 2)
    (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w))
    (hsrc : ψ.source = sourceBox)
    (hψ : ∀ x ∈ ψ.source, (ψ x : ℂ) = sourceMap (T.kinkCount 2 w) x)
    (x : ℝ × ℝ) (hx : x ∈ sourceBox) (hd : 0 ≤ x.1)
    (hz : (outerRadius (T.kinkCount 2 w)-x.1) • eArg x.2 ∈
      closedBall (0 : ℂ) (outerRadius (T.kinkCount 2 w))) :
    ψ x = originalDiskGluing T w (Sum.inl ⟨_,hz⟩) := by
  apply Subtype.ext
  rw [hψ x (hsrc.symm ▸ hx)]
  simp only [sourceMap, radius, ite_eq_left hd]
  rfl

lemma seam_source_parent (T : LevelTree) (w : Vertex T 2)
    (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w))
    (hsrc : ψ.source = sourceBox)
    (hψ : ∀ x ∈ ψ.source, (ψ x : ℂ) = sourceMap (T.kinkCount 2 w) x)
    (x : ℝ × ℝ) (hx : x ∈ sourceBox) (hd : x.1 < 0)
    (h0 : -x.1 / normalRadius ∈ I)
    (h1 : ((⟨-x.1 / normalRadius,h0⟩ : I) : ℝ) ≤ t₁) :
    ψ x = originalDiskGluing T w (Sum.inr ⟨(⟨-x.1/normalRadius,h0⟩,
      (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
        (x.2 : DifferentialGeometry.Topology.loopCircle)),h1⟩) := by
  apply Subtype.ext
  rw [hψ x (hsrc.symm ▸ hx)]
  change sourceMap (T.kinkCount 2 w) x =
    (1+(-x.1/normalRadius)) •
      ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
        (x.2 : DifferentialGeometry.Topology.loopCircle) : ℂ)
  rw [sourceMap, radius, ite_eq_right (not_le.mpr hd), circle_inverse, smul_smul]
  congr 1
  ring

/-- Exact assembly with the two named producer propositions explicit. They are
not axioms and must be discharged by the final Main module. -/
theorem originalOutsideSeamNative_of_inputs
    (hsource : seamSourceChartTarget) (hnative : outsideSeamImmersionTarget) :
    originalOutsideSeamNativeTarget := by
  intro T w
  let := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
  let := ThreeStageSmoothAtlas.lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨_,_,_,f,hf,hglue,hrange⟩ := originalDiskSourceTarget_holds T w
  obtain ⟨ψ,hsrc,htgt,hψ⟩ := hsource T w
  obtain ⟨g,_hgform,hgreg,hgchild,hgparent⟩ := hnative T w
  have heq : ∀ x ∈ sourceBox, (f ∘ ψ) x = g x := by
    intro x hx
    have hx' : x ∈ outsideBox := sourceBox_eq_outsideBox ▸ hx
    by_cases hd : 0 ≤ x.1
    · obtain ⟨hz,hg⟩ := hgchild x hx' hd
      change f (ψ x) = g x
      rw [seam_source_child T w ψ hsrc hψ x hx hd hz,hglue,hg]
    · have hd' : x.1 < 0 := lt_of_not_ge hd
      obtain ⟨h0,h1,hg⟩ := hgparent x hx' hd'.le
      change f (ψ x) = g x
      rw [seam_source_parent T w ψ hsrc hψ x hx hd' h0 h1,hglue,hg]
  refine ⟨f,ψ,hf,hglue,hrange,hsrc,htgt,hψ,?_⟩
  intro x hx
  have he : (f ∘ ψ) =ᶠ[𝓝 x] g := by
    filter_upwards [sourceBox_open.mem_nhds hx] with y hy
    exact heq y hy
  obtain ⟨hc,hd,hi⟩ := hgreg x (sourceBox_eq_outsideBox ▸ hx)
  refine ⟨hc.congr_of_eventuallyEq he,hd.congr_of_eventuallyEq he,?_⟩
  rw [he.mfderiv_eq]
  exact hi

end Poincare4D.ActualC3OriginalOutsideSeamNative
#print axioms Poincare4D.ActualC3OriginalOutsideSeamNative.originalOutsideSeamNative_of_inputs
