import PlumbingGeometry

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualDoublePointPlumbing
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualMorseSphereNormalFraming

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {x u : ℂ}

/-- Differentiate an actual horizontal original-branch law, with no auxiliary interior field. -/
theorem original_axis_derivative (hd : ContMDiff IPlane JFour ∞ d)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞) {r : ℝ}
    (hm : ∀ t ∈ ball (0 : ℂ) r, d (x+t) ∈ c.source)
    (ha : ∀ t ∈ ball (0 : ℂ) r, c (d (x+t)) = (t,0)) (hu : u ∈ ball (0 : ℂ) r) :
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord c (d (x+u))).comp
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d (x+u)) =
        ContinuousLinearMap.inl ℝ ℂ ℂ := by
  let z := x+u
  have hc := c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds (hm u hu))
  have hsm : ContDiffAt ℝ ∞ (c ∘ d) z := (hc.comp z (hd z)).contDiffAt
  have heq : (fun t : ℂ => c (d (x+t))) =ᶠ[𝓝 u] (fun t : ℂ => (t,0)) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) (fun t ht => ha t ht)
  have hlin : HasFDerivAt (fun t : ℂ => (t,0)) (ContinuousLinearMap.inl ℝ ℂ ℂ) u :=
    (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt
  have hcomp : HasFDerivAt (fun t : ℂ => c (d (x+t))) (fderiv ℝ (c ∘ d) z) u := by
    convert! (hsm.differentiableAt (by simp)).hasFDerivAt.comp u
      ((hasFDerivAt_id u).const_add x) using 1
  have hordinary : fderiv ℝ (c ∘ d) z = ContinuousLinearMap.inl ℝ ℂ ℂ :=
    hcomp.unique (hlin.congr_of_eventuallyEq heq)
  have hm' : (show ℂ →L[ℝ] Ambient from mfderiv IPlane ICoord (c ∘ d) z) =
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord c (d z)).comp
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d z) :=
    mfderiv_comp z (c.mdifferentiableAt (by simp) (hm u hu)) (hd.mdifferentiableAt (by simp))
  have hn : (show ℂ →L[ℝ] Ambient from mfderiv IPlane ICoord (c ∘ d) z) = fderiv ℝ (c ∘ d) z := by
    rw [mfderiv_eq_fderiv]; rfl
  rw [hn,hordinary] at hm'
  exact hm'.symm

/-- Actual inverse chart derivative, with the normal-plane factor placed first. -/
def originalFrameDerivative (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (hm : d (x+u) ∈ c.source) : (NormalPlane × ℂ) ≃L[ℝ] TangentSpace JFour (d (x+u)) :=
  normalSourceEquiv.trans ((chartMDifferentiable c).mfderiv hm).symm

theorem original_derivative_eq_tangentPart (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (hm : d (x+u) ∈ c.source)
    (hder : (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord c (d (x+u))).comp
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d (x+u)) =
        ContinuousLinearMap.inl ℝ ℂ ℂ) :
    (show ℂ →L[ℝ] TangentSpace JFour (d (x+u)) from mfderiv IPlane JFour d (x+u)) =
      tangentPart (originalFrameDerivative c hm) := by
  apply ContinuousLinearMap.ext
  intro v
  let D := (chartMDifferentiable c).mfderiv hm
  apply D.injective
  have hv := congrArg (fun L : ℂ →L[ℝ] Ambient => L v) hder
  change D ((mfderiv IPlane JFour d (x+u)) v) = D ((tangentPart (originalFrameDerivative c hm)) v)
  have hright : D ((tangentPart (originalFrameDerivative c hm)) v) = (v,0) := by
    change D (D.symm (normalSourceEquiv (0,v))) = (v,0)
    have hn : normalSourceEquiv (0,v) = (v,0) := by simp [normalSourceEquiv]
    rw [hn,D.apply_symm_apply]
  rw [hright]
  exact hv

/-- The existing finite-dimensional quotient algebra produces the literal native quotient basis. -/
def originalQuotientBasis (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (hm : d (x+u) ∈ c.source)
    (hder : (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord c (d (x+u))).comp
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d (x+u)) =
        ContinuousLinearMap.inl ℝ ℂ ℂ) : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d (x+u)) :=
  (normalQuotientBasis (originalFrameDerivative c hm)).map
    (Submodule.quotEquivOfEq _ _ (congrArg
      (fun L : ℂ →L[ℝ] TangentSpace JFour (d (x+u)) => L.range)
      (original_derivative_eq_tangentPart c hm hder))).symm

theorem originalQuotientBasis_apply (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (hm : d (x+u) ∈ c.source)
    (hder : (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord c (d (x+u))).comp
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d (x+u)) =
        ContinuousLinearMap.inl ℝ ℂ ℂ)
    (ha : c (d (x+u)) = (u,0)) (hi : c.symm (u,0) = d (x+u)) (i : Fin 2) :
    originalQuotientBasis c hm hder i = Submodule.Quotient.mk
      (tangentTransport hi (mfderiv ICoord JFour c.symm (u,0) (verticalColumn i))) := by
  simp only [originalQuotientBasis,Module.Basis.map_apply,normalQuotientBasis_apply]
  have hv : normalFrameVector (originalFrameDerivative c hm) i =
      tangentTransport hi (mfderiv ICoord JFour c.symm (u,0) (verticalColumn i)) := by
    change (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv ICoord JFour c.symm (c (d (x+u)))) (verticalColumn i) = _
    rw [ha,transport_apply]
    rfl
  rw [hv]
  rfl

end Poincare4D.ActualDoublePointPlumbing
