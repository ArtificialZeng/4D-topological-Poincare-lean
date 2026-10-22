import ImmersionFrameTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersionNormalFrame
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualMorseSphereNormalFraming ActualDoublePointNormalForm
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Normal coordinates first, tangent coordinates second, as in the existing quotient algebra. -/
def normalSourceEquiv : (NormalPlane × ℂ) ≃L[ℝ] Ambient :=
  (normalComplexEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).trans
    (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ)

theorem chartMDifferentiable (c : PartialDiffeomorph JFour ICoord X Ambient ∞) :
    c.toOpenPartialHomeomorph.MDifferentiable JFour ICoord :=
  ⟨c.mdifferentiableOn (by simp),c.symm.mdifferentiableOn (by simp)⟩

/-- The actual inverse chart derivative at the original disk image. -/
def inverseChartDerivative {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x)
    (u : ball (0 : ℂ) C.radius) : Ambient ≃L[ℝ] TangentSpace JFour (d (x+u.val)) :=
  ((chartMDifferentiable C.chart).mfderiv (C.source_mem u u.2)).symm

/-- Reuse the existing product-derivative quotient basis, with vertical first. -/
def frameDerivative {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x)
    (u : ball (0 : ℂ) C.radius) :
    (NormalPlane × ℂ) ≃L[ℝ] TangentSpace JFour (d (x+u.val)) :=
  normalSourceEquiv.trans (inverseChartDerivative C u)

/-- The exact coordinate law differentiates to the horizontal inclusion on the ENTIRE disk. -/
theorem disk_chart_derivative {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x)
    (u : ball (0 : ℂ) C.radius) :
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord C.chart (d (x+u.val))).comp
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d (x+u.val)) =
        ContinuousLinearMap.inl ℝ ℂ ℂ := by
  let z := x+u.val
  have hc := C.chart.contMDiffOn.contMDiffAt
    (C.chart.open_source.mem_nhds (C.source_mem u u.2))
  have hsm : ContDiffAt ℝ ∞ (C.chart ∘ d) z := (hc.comp z (hd z)).contDiffAt
  have heq : (fun t : ℂ => C.chart (d (x+t))) =ᶠ[𝓝 u.val] (fun t : ℂ => (t,0)) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds u.2) (fun t ht => C.axis t ht)
  have hlin : HasFDerivAt (fun t : ℂ => (t,0)) (ContinuousLinearMap.inl ℝ ℂ ℂ) u.val :=
    (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt
  have hcomp : HasFDerivAt (fun t : ℂ => C.chart (d (x+t)))
      (fderiv ℝ (C.chart ∘ d) z) u.val := by
    convert! (hsm.differentiableAt (by simp)).hasFDerivAt.comp u.val
      ((hasFDerivAt_id u.val).const_add x) using 1
  have hordinary : fderiv ℝ (C.chart ∘ d) z = ContinuousLinearMap.inl ℝ ℂ ℂ :=
    hcomp.unique (hlin.congr_of_eventuallyEq heq)
  have hm := mfderiv_comp z (C.chart.mdifferentiableAt (by simp) (C.source_mem u u.2))
    (hd.mdifferentiableAt (by simp))
  have hm' : (show ℂ →L[ℝ] Ambient from mfderiv IPlane ICoord (C.chart ∘ d) z) =
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord C.chart (d z)).comp
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d z) := hm
  have hn : (show ℂ →L[ℝ] Ambient from mfderiv IPlane ICoord (C.chart ∘ d) z) =
      fderiv ℝ (C.chart ∘ d) z := by rw [mfderiv_eq_fderiv]; rfl
  rw [hn,hordinary] at hm'
  exact hm'.symm

/-- Native derivative equality at each original source point, rather than an abstract range. -/
theorem disk_derivative_eq_tangentPart {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x)
    (u : ball (0 : ℂ) C.radius) :
    (show ℂ →L[ℝ] TangentSpace JFour (d (x+u.val)) from mfderiv IPlane JFour d (x+u.val)) =
      tangentPart (frameDerivative C u) := by
  apply ContinuousLinearMap.ext
  intro v
  let D := (chartMDifferentiable C.chart).mfderiv (C.source_mem u u.2)
  apply D.injective
  have hv := congrArg (fun L : ℂ →L[ℝ] Ambient => L v) (disk_chart_derivative hd C u)
  change D ((mfderiv IPlane JFour d (x+u.val)) v) =
    D ((tangentPart (frameDerivative C u)) v)
  have hright : D ((tangentPart (frameDerivative C u)) v) = (v,0) := by
    change D (D.symm (normalSourceEquiv (0,v)))=(v,0)
    have hn : normalSourceEquiv (0,v)=(v,0) := by simp [normalSourceEquiv]
    rw [hn,D.apply_symm_apply]
  rw [hright]
  exact hv

/-- The chosen normal representatives are exactly derivatives of the fixed vertical columns. -/
theorem frame_vector_formula {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x)
    (u : ball (0 : ℂ) C.radius) (i : Fin 2) :
    normalFrameVector (frameDerivative C u) i =
      tangentTransport (C.inverse_axis u u.2)
        (mfderiv ICoord JFour C.chart.symm (u.val,0) (verticalColumn i)) := by
  change (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv ICoord JFour C.chart.symm (C.chart (d (x+u.val)))) (verticalColumn i) = _
  rw [C.axis u u.2,transport_apply]
  rfl

/-- Equality-only basepoint transport is invisible in the actual total tangent bundle. -/
theorem tangent_bundle_transport {a b : X} (h : a=b) (v : TangentSpace JFour a) :
    (⟨b,tangentTransport h v⟩ : TangentBundle JFour X) = ⟨a,v⟩ := by
  subst b
  rfl

/-- Continuity is proved in the REAL total tangent bundle, using the smooth inverse-chart
 tangent map on the actual target, not just continuity of unbundled model vectors. -/
theorem frame_vectors_continuous {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x) (i : Fin 2) :
    Continuous (fun u : ball (0 : ℂ) C.radius =>
      (⟨d (x+u.val),normalFrameVector (frameDerivative C u) i⟩ : TangentBundle JFour X)) := by
  let σ : ball (0 : ℂ) C.radius → TangentBundle ICoord Ambient :=
    fun u => ⟨(u.val,0),verticalColumn i⟩
  have hσ : Continuous σ := by
    convert! (tangentBundleModelSpaceHomeomorph ICoord).symm.continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).prodMk
        (continuous_const : Continuous (fun _ : ball (0 : ℂ) C.radius => verticalColumn i))) using 1
  have hmap : Continuous (fun u => tangentMap ICoord JFour C.chart.symm (σ u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hs := C.chart.symm.contMDiffOn.contMDiffAt
      (C.chart.open_target.mem_nhds (C.target_mem u u.2))
    exact (hs.continuousAt_tangentMap (x₀:=σ u) (by simp)).comp hσ.continuousAt
  convert hmap using 1
  funext u
  rw [frame_vector_formula]
  exact tangent_bundle_transport (C.inverse_axis u u.2) _

/-- The existing quotient basis is transported to the LITERAL native disk quotient. -/
def diskQuotientBasis {d : ℂ → X} {x : ℂ} (hd : ContMDiff IPlane JFour ∞ d)
    (C : ImmersionChart d x) (u : ball (0 : ℂ) C.radius) :
    Module.Basis (Fin 2) ℝ (DiskNormalQuotient d (x+u.val)) :=
  (normalQuotientBasis (frameDerivative C u)).map
    (Submodule.quotEquivOfEq _ _ (congrArg
      (fun L : ℂ →L[ℝ] TangentSpace JFour (d (x+u.val)) => L.range)
      (disk_derivative_eq_tangentPart hd C u))).symm

theorem diskQuotientBasis_apply {d : ℂ → X} {x : ℂ} (hd : ContMDiff IPlane JFour ∞ d)
    (C : ImmersionChart d x) (u : ball (0 : ℂ) C.radius) (i : Fin 2) :
    diskQuotientBasis hd C u i = Submodule.Quotient.mk (normalFrameVector (frameDerivative C u) i) := by
  simp only [diskQuotientBasis,Module.Basis.map_apply,normalQuotientBasis_apply]
  rfl

/-- A genuine chart with the exact original branch law PRODUCES its actual local normal frame. -/
theorem immersion_frame_from_chart {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) :
    Nonempty (ImmersionNormalFrame d x) := by
  refine ⟨{
    toImmersionChart := C
    frame := {
      injective_derivative := ?_
      vector := fun u i => normalFrameVector (frameDerivative C u) i
      continuous_vector := frame_vectors_continuous C
      basis := diskQuotientBasis hd C
      basis_eq := diskQuotientBasis_apply hd C }
    frame_formula := frame_vector_formula C }⟩
  intro u hu
  let p : ball (0 : ℂ) C.radius := ⟨u,hu⟩
  have hD := disk_derivative_eq_tangentPart hd C p
  have hi := tangentPart_injective (frameDerivative C p)
  intro a b hab
  apply hi
  have ha := congrArg (fun L : ℂ →L[ℝ] TangentSpace JFour (d (x+u)) => L a) hD
  have hb := congrArg (fun L : ℂ →L[ℝ] TangentSpace JFour (d (x+u)) => L b) hD
  exact ha.symm.trans (hab.trans hb)
end Poincare4D.ActualImmersionNormalFrame
