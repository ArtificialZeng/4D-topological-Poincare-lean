import GlobalPlumbingChartJets

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingCompatibility
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

/-- Actual chart-coordinate interpolation, with source-only cutoff. -/
def branchCoordinateMix (F : FreeImmersion d S) (x : ℂ)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (T : TriangularChange) (alpha : ℂ → ℝ) (p : Ambient) : Ambient :=
  c (F.H (x+p.1,p.2)) + alpha p.1 • (T.Lambda p-c (F.H (x+p.1,p.2)))

/-- The cutoff-derivative term vanishes at a genuine common value/jet. -/
theorem interpolate_equal_first_jet {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : E → V) (a : E → ℝ) (p : E) (L : E →L[ℝ] V)
    (hf : HasFDerivAt f L p) (hg : HasFDerivAt g L p)
    (ha : DifferentiableAt ℝ a p) (hval : f p=g p) :
    HasFDerivAt (fun z=>f z+a z • (g z-f z)) L p := by
  have hdiff : HasFDerivAt (fun z=>g z-f z) (0 : E →L[ℝ] V) p := by
    simpa only [sub_self] using! hg.sub hf
  have hsmul : HasFDerivAt (fun z=>a z • (g z-f z)) (0 : E →L[ℝ] V) p := by
    simpa [hval] using! ha.hasFDerivAt.smul hdiff
  simpa only [add_zero] using! hf.add hsmul

/-- Entire original source axis is unchanged for every cutoff value, not only
at the center and not only where a derivative happens to vanish. -/
theorem branch_mix_zero_section (F : FreeImmersion d S) (x : ℂ)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (T : TriangularChange) (alpha : ℂ → ℝ) (u : ℂ)
    (hu : x+u∈F.Omega) (ha : c (d (x+u))=(u,0)) :
    branchCoordinateMix F x c T alpha (u,0)=(u,0) := by
  simp only [branchCoordinateMix,F.zero (x+u) hu,ha,triangular_axis,sub_self,smul_zero,add_zero]

theorem branch_mix_plateau_zero (F : FreeImmersion d S) (x : ℂ)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (T : TriangularChange) (alpha : ℂ → ℝ) (p : Ambient) (ha : alpha p.1=0) :
    branchCoordinateMix F x c T alpha p=c (F.H (x+p.1,p.2)) := by
  simp only [branchCoordinateMix,ha,zero_smul,add_zero]

theorem branch_mix_plateau_one (F : FreeImmersion d S) (x : ℂ)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (T : TriangularChange) (alpha : ℂ → ℝ) (p : Ambient) (ha : alpha p.1=1) :
    branchCoordinateMix F x c T alpha p=T.Lambda p := by
  simp only [branchCoordinateMix,ha,one_smul]
  abel

/-- Derive the actual ordinary coordinate jet from the native H jet and
THIS actual chart; no successful coordinate derivative is supplied. -/
theorem actual_branch_coordinate_jet (F : FreeImmersion d S) (x : ℂ)
    (hx : x∈F.Omega) (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (B : BranchJet F.H d x (c.symm : Ambient → X))
    (hs : d x∈c.source) (haxis : c (d x)=(0,0)) :
    HasFDerivAt (fun p : Ambient=>c (F.H (x+p.1,p.2)))
      B.change.Lambda.toContinuousLinearMap (0,0) := by
  have hroom : (x,0)∈F.Omega ×ˢ ball (0:ℂ) F.rho := ⟨hx,mem_ball_self F.rho_pos⟩
  have hH := F.smooth.contMDiffAt ((F.open_Omega.prod isOpen_ball).mem_nhds hroom)
  have hsource : F.H (x,0)∈c.source := (F.zero x hx).symm ▸ hs
  have hc := c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hsource)
  have hcm : ContMDiffAt 𝓘(ℝ,Ambient) 𝓘(ℝ,Ambient) ∞ (c ∘ F.H) (x,0) := by
    have hh := hc.comp (x,0) hH
    unfold IPlane at hh
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hh
    exact hh
  have hcfree : ContDiffAt ℝ ∞ (c ∘ F.H) (x,0) := hcm.contDiffAt
  have hcomp := mfderiv_comp (x,0) (hc.mdifferentiableAt (by simp))
    (hH.mdifferentiableAt (by simp))
  have hpoint := mfderiv_congr_point (I:=JFour) (I':=ICoord) (f:=c) (F.zero x hx)
  have hpost : (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord c (F.H (x,0)))=
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord c (d x)) := hpoint
  have hn : (show Ambient →L[ℝ] Ambient from
      mfderiv (IPlane.prod IPlane) ICoord (c ∘ F.H) (x,0))=
      fderiv ℝ (c ∘ F.H) (x,0) := by
    unfold IPlane
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  have hfd : fderiv ℝ (c ∘ F.H) (x,0)=B.change.Lambda.toContinuousLinearMap :=
    hn.symm.trans (hcomp.trans
      ((congrArg (fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient =>
        A.comp (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv (IPlane.prod IPlane) JFour F.H (x,0))) hpost).trans
        (branch_chart_jet F x c B hs haxis)))
  have hnorm : HasFDerivAt (c ∘ F.H) B.change.Lambda.toContinuousLinearMap (x,0) := by
    rw [←hfd]
    exact (hcfree.differentiableAt (by simp)).hasFDerivAt
  have hnorm' : HasFDerivAt (c ∘ F.H) B.change.Lambda.toContinuousLinearMap ((x,0)+(0:Ambient)) := by
    simpa only [add_zero] using hnorm
  have hshift := (hasFDerivAt_id (𝕜:=ℝ) (0:Ambient)).const_add (x,0)
  have hresult := hnorm'.comp (0:Ambient) hshift
  have hresult' : HasFDerivAt ((c ∘ F.H) ∘ (fun p : Ambient=>(x,0)+p))
      B.change.Lambda.toContinuousLinearMap (0,0) := by
    simpa only [ContinuousLinearMap.comp_id] using! hresult
  apply hresult'.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro p
  change c (F.H (x+p.1,p.2))=c (F.H (x+p.1,0+p.2))
  rw [zero_add]

/-- Actual cutoff interpolation center jet. All coordinate-jet conditions are
DERIVED from the raw-data BranchJet, not supplied as desired success. -/
theorem actual_branch_mix_center_jet (F : FreeImmersion d S) (x : ℂ)
    (hx : x∈F.Omega) (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (B : BranchJet F.H d x (c.symm : Ambient → X))
    (hs : d x∈c.source) (haxis : c (d x)=(0,0))
    (alpha : ℂ → ℝ) (halpha : DifferentiableAt ℝ alpha 0) :
    HasFDerivAt (branchCoordinateMix F x c B.change alpha)
      B.change.Lambda.toContinuousLinearMap (0,0) := by
  apply interpolate_equal_first_jet
    (fun p : Ambient=>c (F.H (x+p.1,p.2))) B.change.Lambda (fun p : Ambient=>alpha p.1)
    (0,0) B.change.Lambda.toContinuousLinearMap
    (actual_branch_coordinate_jet F x hx c B hs haxis) B.change.Lambda.hasFDerivAt
  · exact halpha.comp (0,0) differentiableAt_fst
  · have hh : c (F.H (x,0))=(0,0) := by rw [F.zero x hx,haxis]
    simpa only [add_zero,triangular_axis] using hh

end Poincare4D.ActualGlobalPlumbingCompatibility
