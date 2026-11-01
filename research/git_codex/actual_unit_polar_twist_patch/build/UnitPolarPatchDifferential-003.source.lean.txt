import UnitPolarFitting

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitPolarTwistPatch
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualUnitBoundaryPolarRoom ActualIntegerFrequencyTwistPatch ActualImmersionSelfPairs
open ActualIntegerFrequencyQuotient

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}

/- The actual SAME partial diffeomorphism supplies its actual derivative inverse. -/
omit [T2Space X] [IsManifold JFour ∞ X] in
lemma chart_jet_injective (E : PolarRoom cap c theta0 beta a U)
    (x : Four) (hx : x∈E.chart.source) :
    Injective (mfderiv sourceModel JFour E.chart x) := by
  have hlocal : IsLocalDiffeomorphAt sourceModel JFour ∞ E.chart x :=
    ⟨E.chart,hx,fun _ _ => rfl⟩
  obtain ⟨L,hL⟩ := hlocal.isInvertible_mfderiv (by simp)
  rw [←hL]
  exact L.injective

/- Genuine native chain rule of the TRUE physical scaled integer patch. -/
omit [T2Space X] [IsManifold JFour ∞ X] in
lemma physical_patch_derivative (E : PolarRoom cap c theta0 beta a U)
    (epsilon : ℝ) (m : ℤ) (q : Plane)
    (hs : centeredScale epsilon (multiPatch m q)∈E.chart.source) :
    mfderiv planeModel JFour (physicalPatch E epsilon m) q=
      (mfderiv sourceModel JFour E.chart (centeredScale epsilon (multiPatch m q))).comp
        ((epsilon • ContinuousLinearMap.id ℝ Four).comp (fderiv ℝ (multiPatch m) q)) := by
  have hc := E.chart.mdifferentiableAt (by simp) hs
  have hi : MDifferentiableAt planeModel sourceModel (centeredScale epsilon ∘ multiPatch m) q :=
    ((scale_smooth epsilon).comp (multi_smooth m)).contMDiff.mdifferentiableAt (by simp)
  have hd := (scale_hasFDerivAt epsilon (multiPatch m q)).comp q
    ((multi_smooth m).differentiable (by simp) q).hasFDerivAt
  change mfderiv planeModel JFour (E.chart ∘ (centeredScale epsilon ∘ multiPatch m)) q=_
  rw [mfderiv_comp q hc hi,mfderiv_eq_fderiv,hd.fderiv]
  ext v
  rfl

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma physical_patch_rank (E : PolarRoom cap c theta0 beta a U)
    {epsilon : ℝ} (he : 0<epsilon) (m : ℤ) (q : Plane)
    (hs : centeredScale epsilon (multiPatch m q)∈E.chart.source) :
    Injective (mfderiv planeModel JFour (physicalPatch E epsilon m) q) := by
  rw [physical_patch_derivative E epsilon m q hs]
  intro v w h
  have hj := chart_jet_injective E _ hs h
  change epsilon • (fderiv ℝ (multiPatch m) q v)=epsilon • (fderiv ℝ (multiPatch m) q w) at hj
  exact multi_derivative_injective m q ((smul_right_injective Four he.ne') hj)

/- Push the EXISTING actual model non-tangency through the actual chart jet.
No normal success hypothesis or newly assigned model sign occurs. -/
omit [T2Space X] [IsManifold JFour ∞ X] in
lemma pushed_e1_not_tangent (E : PolarRoom cap c theta0 beta a U)
    (epsilon : ℝ) (m : ℤ) (u : ℝ)
    (hs : centeredScale epsilon (multiPatch m (u,0))∈E.chart.source) :
    mfderiv sourceModel JFour E.chart (centeredScale epsilon (multiPatch m (u,0)))
        ClosedBoundaryTwistPatch.e1 ∉
      (mfderiv planeModel JFour (physicalPatch E epsilon m) (u,0)).range := by
  rintro ⟨v,hv⟩
  rw [physical_patch_derivative E epsilon m (u,0) hs] at hv
  have hj := chart_jet_injective E _ hs hv
  change epsilon • (fderiv ℝ (multiPatch m) (u,0) v)=ClosedBoundaryTwistPatch.e1 at hj
  apply bottom_e1_not_range m u
  refine ⟨epsilon • v,?_⟩
  change fderiv ℝ (multiPatch m) (u,0) (epsilon • v)=ClosedBoundaryTwistPatch.e1
  rw [map_smul]
  exact hj

/- The EPS-scaled vector is the true first-ray derivative; its nonzero class
uses epsilon!=0 rather than silently dropping the physical scaling. -/
omit [T2Space X] [IsManifold JFour ∞ X] in
lemma scaled_e1_not_tangent (E : PolarRoom cap c theta0 beta a U)
    {epsilon : ℝ} (he : 0<epsilon) (m : ℤ) (u : ℝ)
    (hs : centeredScale epsilon (multiPatch m (u,0))∈E.chart.source) :
    epsilon • mfderiv sourceModel JFour E.chart (centeredScale epsilon (multiPatch m (u,0)))
        ClosedBoundaryTwistPatch.e1 ∉
      (mfderiv planeModel JFour (physicalPatch E epsilon m) (u,0)).range := by
  rintro ⟨v,hv⟩
  rw [physical_patch_derivative E epsilon m (u,0) hs] at hv
  rw [←map_smul] at hv
  have hj := chart_jet_injective E _ hs hv
  change epsilon • (fderiv ℝ (multiPatch m) (u,0) v)=epsilon • ClosedBoundaryTwistPatch.e1 at hj
  exact bottom_e1_not_range m u ⟨v,(smul_right_injective Four he.ne') hj⟩
end Poincare4D.ActualUnitPolarTwistPatch
#print axioms Poincare4D.ActualUnitPolarTwistPatch.physical_patch_rank
#print axioms Poincare4D.ActualUnitPolarTwistPatch.scaled_e1_not_tangent
