import BidiskDifference
import DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonCapFreeBoundary
open Set Metric Topology Function
open scoped unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.LocalDegree

private theorem chart_norm_pos (x : EuclideanSphere 3) : 0 < ‖coneProductChart x.val‖ :=
  norm_pos_iff.mpr (mt coneProductChart.map_eq_zero_iff.mp (ne_zero_of_mem_unit_sphere x))

private def radialPair (x : EuclideanSphere 3) : ℂ × ℂ :=
  ‖coneProductChart x.val‖⁻¹ • coneProductChart x.val

private theorem radialPair_norm (x : EuclideanSphere 3) : ‖radialPair x‖ = 1 := by
  rw [radialPair,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (chart_norm_pos x),
    inv_mul_cancel₀ (chart_norm_pos x).ne']

private def radialBoundaryParameter : C(EuclideanSphere 3,BidiskBoundary) :=
  ⟨fun x => ⟨(⟨(radialPair x).1,mem_closedBall_zero_iff.mpr
      ((norm_fst_le (radialPair x)).trans_eq (radialPair_norm x))⟩,
    ⟨(radialPair x).2,mem_closedBall_zero_iff.mpr
      ((norm_snd_le (radialPair x)).trans_eq (radialPair_norm x))⟩),by
      have h := radialPair_norm x
      rw [Prod.norm_def] at h
      rcases le_total ‖(radialPair x).1‖ ‖(radialPair x).2‖ with hh | hh
      · exact Or.inr ((max_eq_right hh).symm.trans h)
      · exact Or.inl ((max_eq_left hh).symm.trans h)⟩,by
    have hc : Continuous radialPair :=
      ((coneProductChart.continuous.comp continuous_subtype_val).norm.inv₀
        (fun x => (chart_norm_pos x).ne')).smul
          (coneProductChart.continuous.comp continuous_subtype_val)
    exact ((hc.fst.subtype_mk _).prodMk (hc.snd.subtype_mk _)).subtype_mk _⟩

private def pairDirection : C(PuncturedPair,EuclideanSphere 3) :=
  ⟨fun p => ((homeomorphUnitSphereProd E4)
    ⟨coneProductChart.symm p.val,mt coneProductChart.symm.map_eq_zero_iff.mp p.property⟩).1,
    (homeomorphUnitSphereProd E4).continuous.fst.comp
      ((coneProductChart.symm.continuous.comp continuous_subtype_val).subtype_mk _)⟩

private theorem doubleProductField_chart
    (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) (x : E4) :
    coneProductChart (doubleProductField ρ x) =
      ((coneProductChart x).1,complexCone ρ (coneProductChart x).2) := by
  have h := congrArg coneProductChart (doubleProductField_coordinates ρ (coneProductChart x))
  simpa only [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply] using h

private theorem doubleProductField_iso
    (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) : IsolatingRadius (doubleProductField ρ) 0 1 := by
  have hc : IsolatingRadius (sphereRadialExtension ρ) (0 : E2) 1 := by
    refine ⟨zero_lt_one,(sphereRadialExtension ρ).continuous.continuousOn,?_⟩
    intro x _
    constructor
    · intro h
      have hh := congrArg norm h
      simpa only [sphereRadialExtension_norm,norm_zero,norm_eq_zero] using hh
    · rintro rfl
      exact sphereRadialExtension_zero ρ
  exact hc.euclideanProduct.euclideanProduct

private def doubleProductSphereMap (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) :
    C(EuclideanSphere 3,EuclideanSphere 3) :=
  sphereMap (doubleProductField ρ) 0 1 (doubleProductField_iso ρ).continuousOn
    (doubleProductField_iso ρ).nonzero ⟨1,zero_lt_one,le_rfl⟩

private theorem conePair_direction_radial
    (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) (x : EuclideanSphere 3) :
    pairDirection ⟨conePair ρ (radialBoundaryParameter x).val,
      conePair_ne_zero ρ (radialBoundaryParameter x)⟩ = doubleProductSphereMap ρ x := by
  have harg : coneProductChart.symm (conePair ρ (radialBoundaryParameter x).val) =
      ‖coneProductChart x.val‖⁻¹ • doubleProductField ρ x.val := by
    apply coneProductChart.injective
    rw [ContinuousLinearEquiv.apply_symm_apply,map_smul,doubleProductField_chart]
    apply Prod.ext
    · rfl
    · change complexCone ρ (‖coneProductChart x.val‖⁻¹ • (coneProductChart x.val).2) = _
      exact complexCone_smul_nonneg ρ (inv_nonneg.mpr (norm_nonneg _)) _
  apply Subtype.ext
  change (((homeomorphUnitSphereProd E4)
    ⟨coneProductChart.symm (conePair ρ (radialBoundaryParameter x).val),_⟩).1 : E4) = _
  rw [homeomorphUnitSphereProd_apply_fst_coe]
  change ‖coneProductChart.symm (conePair ρ (radialBoundaryParameter x).val)‖⁻¹ •
    coneProductChart.symm (conePair ρ (radialBoundaryParameter x).val) = _
  rw [harg]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (chart_norm_pos x)),
    mul_inv_rev,smul_smul,inv_inv,mul_assoc,mul_inv_cancel₀ (chart_norm_pos x).ne',mul_one]
  simp only [doubleProductSphereMap,sphereMap_apply,zero_add,one_smul]

/-- The product-boundary bridge is concrete: a nullhomotopy of the actual cone
product boundary forces degree zero for its ORIGINAL circle map. -/
theorem circle_degree_zero_of_cone_boundary_nullhomotopic
    (ρ : C(EuclideanSphere 1,EuclideanSphere 1))
    (h : (⟨fun p : BidiskBoundary => ⟨conePair ρ p.val,conePair_ne_zero ρ p⟩,
      ((continuous_conePair ρ).comp continuous_subtype_val).subtype_mk _⟩ :
        C(BidiskBoundary,PuncturedPair)).Nullhomotopic) :
    euclideanSphereDegree ρ = 0 := by
  have hn := (h.comp_right pairDirection).comp_left radialBoundaryParameter
  have he : pairDirection.comp
      ((⟨fun p : BidiskBoundary => ⟨conePair ρ p.val,conePair_ne_zero ρ p⟩,
        ((continuous_conePair ρ).comp continuous_subtype_val).subtype_mk _⟩ :
          C(BidiskBoundary,PuncturedPair)).comp radialBoundaryParameter) =
      doubleProductSphereMap ρ := by
    apply ContinuousMap.ext
    exact conePair_direction_radial ρ
  change (pairDirection.comp
    ((⟨fun p : BidiskBoundary => ⟨conePair ρ p.val,conePair_ne_zero ρ p⟩,
      ((continuous_conePair ρ).comp continuous_subtype_val).subtype_mk _⟩ :
        C(BidiskBoundary,PuncturedPair)).comp radialBoundaryParameter)).Nullhomotopic at hn
  rw [he] at hn
  obtain ⟨c,⟨H⟩⟩ := hn
  have hz : euclideanSphereDegree (doubleProductSphereMap ρ) = 0 :=
    (euclideanSphereDegree_eq_of_homotopy H).trans (euclideanSphereDegree_const c)
  have hdeg := doubleProductField_degree ρ
  rw [euclideanLocalDegree_eq_sphereDegree _ (doubleProductField_iso ρ)
    ⟨1,zero_lt_one,le_rfl⟩] at hdeg
  exact hdeg.symm.trans hz

/-- Zero degree really gives a circle nullhomotopy; no filling certificate is
assumed. The proof uses the native winding-number isomorphism on π₁(S¹). -/
theorem circle_nullhomotopic_of_degree_zero
    (ρ : C(EuclideanSphere 1,EuclideanSphere 1))
    (hρ : euclideanSphereDegree ρ = 0) : ρ.Nullhomotopic := by
  let e := ComplexBoundaryDegree.circleCoordinates
  let μ : C(loopCircle,loopCircle) := (e.symm : C(_,_)).comp (ρ.comp (e : C(_,_)))
  have he : CircleHomologyWinding.conjugateMap e μ = ρ := by
    ext x
    simp [CircleHomologyWinding.conjugateMap,μ]
  have hw : AddCircle.windingNumber (FundamentalGroup.fromPath
      ⟦TwoKinkFundamentalGroup.standardCircleLoop.map μ.continuous⟧) = 0 := by
    rw [←CircleDegreeWinding.degree_eq_native_winding e μ,he]
    exact hρ
  let γ := TwoKinkFundamentalGroup.standardCircleLoop.map μ.continuous
  have hi : FundamentalGroup.fromPath ⟦γ⟧ = 1 := by
    apply (AddCircle.windingNumberIso (μ 0)).injective
    change Multiplicative.ofAdd (AddCircle.windingNumber (FundamentalGroup.fromPath ⟦γ⟧)) = _
    rw [hw,map_one]
    rfl
  have hγ : γ.Homotopic (Path.refl (μ 0)) := by
    apply Path.Homotopic.Quotient.eq.mp
    exact congrArg FundamentalGroup.toPath hi
  have hμ : μ.Nullhomotopic := by
    have hg : γ = circleToPath (⟨μ,rfl⟩ : basedCircleLoop (μ 0)) := by
      ext t
      rfl
    have hp : pathToCircle γ = μ := hg ▸ congrArg Subtype.val
      ((basedPathCircleHomeomorph (μ 0)).apply_symm_apply ⟨μ,rfl⟩)
    rw [←hp]
    exact (pathToCircle_nullhomotopic_iff γ).mpr hγ
  have hn := (hμ.comp_right (e : C(loopCircle,EuclideanSphere 1))).comp_left
    (e.symm : C(EuclideanSphere 1,loopCircle))
  convert hn using 1
  ext x
  simp [μ]

end Poincare4D.CassonCapFreeBoundary
