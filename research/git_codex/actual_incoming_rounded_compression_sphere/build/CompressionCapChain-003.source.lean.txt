import CompressionProfileJets

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualIncomingJointCollar
open Set Function
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open CoreReembedding.WhitneyGeneralPosition (Ambient)
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualRoundedCompressionSource ActualRoundedCompressionProfiles

def parameterGraph (θ ell:ℝ→ℝ) (q:ℂ × ℝ) : ℝ × ℂ := (θ q.2,ell q.2 • q.1)

theorem parameterGraph_smooth {θ ell:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ) (hl:ContDiff ℝ ∞ ell) :
    ContDiff ℝ ∞ (parameterGraph θ ell) :=
  (hθ.comp contDiff_snd).prodMk ((hl.comp contDiff_snd).smul contDiff_fst)

/-- The true first jet at the seams; no false open constant germ is assumed. -/
theorem parameterGraph_flat_jet {θ ell:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ) (hl:ContDiff ℝ ∞ ell)
    (q:ℂ × ℝ) (ht:deriv θ q.2=0) (he:deriv ell q.2=0) (hv:ell q.2=capScale) :
    fderiv ℝ (parameterGraph θ ell) q=
      fderiv ℝ (fun x:ℂ × ℝ=>(θ q.2,capScale • x.1)) q := by
  have hdθ:HasDerivAt θ (deriv θ q.2) q.2:=hθ.contDiffAt.differentiableAt (by simp) |>.hasDerivAt
  have hdl:HasDerivAt ell (deriv ell q.2) q.2:=hl.contDiffAt.differentiableAt (by simp) |>.hasDerivAt
  have hS:HasFDerivAt (Prod.snd:ℂ × ℝ→ℝ) (ContinuousLinearMap.snd ℝ ℂ ℝ) q:=hasFDerivAt_snd
  have hF:HasFDerivAt (Prod.fst:ℂ × ℝ→ℂ) (ContinuousLinearMap.fst ℝ ℂ ℝ) q:=hasFDerivAt_fst
  have hprod:=(hdθ.comp_hasFDerivAt q hS).prodMk ((hdl.comp_hasFDerivAt q hS).smul hF)
  have hconst:=(hasFDerivAt_const (θ q.2) q).prodMk (hF.const_smul capScale)
  change HasFDerivAt (parameterGraph θ ell) _ q at hprod
  change HasFDerivAt (fun x:ℂ × ℝ=>(θ q.2,capScale • x.1)) _ q at hconst
  rw [hprod.fderiv,hconst.fderiv]
  simp [ht,he,hv]

/-- Actual cap-side rank by matching first jets, including the two seam heights. -/
theorem roundedCompressionMap_rank_cap {X:Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c:PartialDiffeomorph ICoord JFour Ambient X ∞) (d:ℂ→X) (ε:ℝ) (β:Circle)
    {θ ell:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ) (hl:ContDiff ℝ ∞ ell)
    (hjoint:ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (jointCap c d ε β))
    (p:CellBoundary 3) (ht:deriv θ (CompressionSphere.sh p)=0)
    (he:deriv ell (CompressionSphere.sh p)=0) (hv:ell (CompressionSphere.sh p)=capScale)
    (hcap:Injective (mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p))
    (hDrank:Injective (mfderiv IPlane JFour
      (fun w=>jointCap c d ε β (θ (CompressionSphere.sh p),w)) (CompressionSphere.capCoord p))) :
    Injective (mfderiv 𝓘(ℝ,E2) JFour (roundedCompressionMap c d ε β θ ell) p) := by
  let t:=θ (CompressionSphere.sh p)
  let F0:ℂ × ℝ→ℝ × ℂ:=fun q=>(t,capScale • q.1)
  let F:=parameterGraph θ ell
  let J:=jointCap c d ε β
  have hJn:ContMDiff 𝓘(ℝ,ℝ × ℂ) JFour ∞ J := by
    rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod]
    exact hjoint
  have hFn:ContMDiff 𝓘(ℝ,ℂ × ℝ) 𝓘(ℝ,ℝ × ℂ) ∞ F:=
    (parameterGraph_smooth hθ hl).contMDiff
  have hF0n:ContMDiff 𝓘(ℝ,ℂ × ℝ) 𝓘(ℝ,ℝ × ℂ) ∞ F0 := by
    exact (contDiff_const.prodMk (contDiff_fst.const_smul capScale)).contMDiff
  have hv0:F (sphereCoordinates p)=F0 (sphereCoordinates p) := by
    dsimp [F,F0,parameterGraph,sphereCoordinates,t]
    rw [hv]
  have hjf:mfderiv 𝓘(ℝ,E2) JFour (J ∘ F ∘ sphereCoordinates) p=
      mfderiv 𝓘(ℝ,E2) JFour (J ∘ F0 ∘ sphereCoordinates) p := by
    rw [mfderiv_comp p (hJn.mdifferentiableAt (by simp))
      ((hFn.comp sphereCoordinates_smooth).mdifferentiableAt (by simp)),
      mfderiv_comp p (hJn.mdifferentiableAt (by simp))
      ((hF0n.comp sphereCoordinates_smooth).mdifferentiableAt (by simp))]
    rw [mfderiv_comp p (hFn.mdifferentiableAt (by simp)) (sphereCoordinates_smooth.mdifferentiableAt (by simp)),
      mfderiv_comp p (hF0n.mdifferentiableAt (by simp)) (sphereCoordinates_smooth.mdifferentiableAt (by simp))]
    have hdf:mfderiv 𝓘(ℝ,ℂ × ℝ) 𝓘(ℝ,ℝ × ℂ) F (sphereCoordinates p)=
        mfderiv 𝓘(ℝ,ℂ × ℝ) 𝓘(ℝ,ℝ × ℂ) F0 (sphereCoordinates p) := by
      rw [mfderiv_eq_fderiv,mfderiv_eq_fderiv]
      change fderiv ℝ F (sphereCoordinates p)=fderiv ℝ F0 (sphereCoordinates p)
      exact parameterGraph_flat_jet hθ hl (sphereCoordinates p) ht he hv
    have hde:@Eq ((ℝ × ℂ)→L[ℝ]EuclideanSpace ℝ (Fin 4))
        (mfderiv 𝓘(ℝ,ℝ × ℂ) JFour J (F (sphereCoordinates p)))
        (mfderiv 𝓘(ℝ,ℝ × ℂ) JFour J (F0 (sphereCoordinates p))) :=
      mfderiv_congr_point hv0
    exact congrArg₂ ContinuousLinearMap.comp hde
      (congrArg (fun L=>L.comp (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,ℂ × ℝ) sphereCoordinates p)) hdf)
  change Injective (mfderiv 𝓘(ℝ,E2) JFour (J ∘ F ∘ sphereCoordinates) p)
  rw [hjf]
  change Injective (mfderiv 𝓘(ℝ,E2) JFour
    ((fun w=>jointCap c d ε β (t,w)) ∘ CompressionSphere.capCoord) p)
  have hd:ContMDiff IPlane JFour ∞ (fun w=>jointCap c d ε β (t,w)):=
    hjoint.comp (contMDiff_const.prodMk contMDiff_id)
  have hcp:ContMDiff 𝓘(ℝ,E2) IPlane ∞ CompressionSphere.capCoord := by
    change ContMDiff 𝓘(ℝ,E2) IPlane ∞ (fun x:CellBoundary 3=>capScale • CompressionSphere.sxy x)
    exact (contMDiff_const : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,ℝ) ∞ (fun _=>capScale)).smul compression_sxy_smooth
  rw [mfderiv_comp p (hd.mdifferentiableAt (by simp)) (hcp.mdifferentiableAt (by simp))]
  exact hDrank.comp hcap
end Poincare4D.ActualIncomingJointCollar
