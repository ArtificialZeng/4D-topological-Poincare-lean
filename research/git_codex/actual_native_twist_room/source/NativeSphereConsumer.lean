import NativeSphereRoom
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoom
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ActualLowerWhitneyRepresentative CanonicalSphereArcNormal

theorem strip_literal_formula (γ : ℝ → CellBoundary 3) (t v : ℝ) :
    (gammaStrip γ (t,v)).val=
      ‖(γ t).val+v • canonicalSphereCross (γ t).val
        (fderiv ℝ (fun x : ℝ=>(γ x).val) t 1)‖⁻¹ •
      ((γ t).val+v • canonicalSphereCross (γ t).val
        (fderiv ℝ (fun x : ℝ=>(γ x).val) t 1)) := by
  simp only [gammaStrip,sphereVariation,normalizedVariation,transverseLine,
    canonicalAmbientNormal,ambientVelocity,mfderiv_eq_fderiv,canonical_sphere_cross_eq]
  rfl

theorem canonical_field_unique (γ : ℝ → CellBoundary 3)
    (ν μ : (t : ℝ) → TangentSpace sphereModel (γ t))
    (hν : CanonicalSourceNormal γ ν) (hμ : CanonicalSourceNormal γ μ) : ν=μ := by
  funext t
  apply cell_sphere_inclusion_injective (γ t)
  exact (hν t).trans (hμ t).symm

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold ManifoldRelativeImmersion.JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,ManifoldRelativeImmersion.JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,ManifoldRelativeImmersion.JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

/-- Expanded SAME original raw consumer with a produced actual smooth inverse. -/
theorem exact_original_sphere_room_consumer (A : TubeArcData O T Q S a b)
    (γL γR : ℝ → CellBoundary 3) (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ∃ (d : ℝ) (G : OpenPartialHomeomorph Plane (CellBoundary 3))
      (ν : (t : ℝ) → TangentSpace sphereModel (γL t)),
      0<d ∧ (∀ t v, |t-1/2|<d → |v|<d → (t,v)∈G.source) ∧
      ContMDiffOn planeModel sphereModel ∞ G G.source ∧
      ContMDiffOn sphereModel planeModel ∞ G.symm G.target ∧
      CanonicalSourceNormal γL ν ∧
      (∀ q∈G.source, G q=gammaStrip γL q) ∧
      (∀ t, |t-1/2|<d → G (t,0)=γL t) ∧
      (∀ t, |t-1/2|<d → ∃ h : G (t,0)=γL t,
        h ▸ mfderiv planeModel sphereModel G (t,0) (0,1)=ν t) ∧
      ∀ t v, (t,v)∈G.source → (G (t,v)).val=
        ‖(γL t).val+v • canonicalSphereCross (γL t).val
          (fderiv ℝ (fun x : ℝ=>(γL x).val) t 1)‖⁻¹ •
        ((γL t).val+v • canonicalSphereCross (γL t).val
          (fderiv ℝ (fun x : ℝ=>(γL x).val) t 1)) := by
  obtain ⟨R⟩ := original_sphere_room A γL γR E
  refine ⟨R.delta,R.chart,R.normal,R.positive,R.source_box,R.smooth,R.inverse_smooth,
    R.canonical,R.formula,R.axis,R.transverse,?_⟩
  intro t v hp
  rw [R.formula hp]
  exact strip_literal_formula γL t v

/-- Any field supplied by the original full-tube producer is literally the same field. -/
theorem original_lower_field_agrees (A : TubeArcData O T Q S a b)
    (γL γR : ℝ → CellBoundary 3) (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) :
    ∃ (R : SphereRoom γL) (ν : (t : ℝ) → TangentSpace sphereModel (γL t)),
      CanonicalSourceNormal γL ν ∧ R.normal=ν := by
  obtain ⟨R⟩ := original_sphere_room A γL γR E
  obtain ⟨ν,_hcont,hcan,_htrans,_hlift,_hclass⟩ :=
    actualLowerWhitneyRepresentativeTarget_holds O T Q S a b A γL γR E W
  exact ⟨R,ν,hcan,canonical_field_unique γL R.normal ν R.canonical hcan⟩
end Poincare4D.ActualNativeTwistRoom
