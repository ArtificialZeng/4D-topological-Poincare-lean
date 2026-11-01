import SphereOutwardClassTarget
import NativeCoefficientMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSphereHomologyOutwardComparison
open DifferentialGeometry.Homology DifferentialGeometry.Topology
open ActualSphereChartLocalIndex
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- The specified actual local generator is primitive, not a successful input. -/
theorem integral_origin_generator_primitive :
    Function.Bijective (fun k : ℤ=>k • integralOriginGenerator) := by
  let J := (integerRelativeIso (TopCat.of E) ({0}ᶜ : Set E) 2).toLinearEquiv
  let R := J.symm.toAddEquiv.trans (euclideanPointRead (0:E))
  have hr : R integralOriginGenerator=1 := by
    change euclideanPointRead (0:E) (J.symm (J (euclideanLocalGenerator 1)))=1
    rw [J.symm_apply_apply,←euclideanLocalGeneratorAt_zero 1]
    exact euclideanPointRead_generator (0:E)
  have heq : (fun k : ℤ=>k • integralOriginGenerator)=R.symm := by
    funext k
    apply R.injective
    simp only [map_zsmul,hr,smul_eq_mul,mul_one,R.apply_symm_apply]
  rw [heq]
  exact R.symm.bijective

/-- Real ambient outward volume orientation supplies actual tangent orientation locality. -/
theorem actual_sphere_outward_locality (p : Sphere) :
    ∃ (U : Set Sphere) (hUs : U ⊆ (chartAt E p).source),
      IsOpen U ∧ p∈U ∧ ∀ (x : Sphere) (hx : x∈U),
        Orientation.map (Fin 2)
          ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using hUs hx)).toLinearEquiv
          (actualSphereOutwardOrientation x)=
        Orientation.map (Fin 2)
          ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).continuousLinearEquivAt ℝ p
            (by simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source E p)).toLinearEquiv
          (actualSphereOutwardOrientation p) := by
  let c := chartAt E p
  let F := fun x : c.source=>Orientation.map (Fin 2)
    ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).continuousLinearEquivAt ℝ (x:Sphere)
      (by simpa only [TangentBundle.trivializationAt_baseSet] using x.property)).toLinearEquiv
      (actualSphereOutwardOrientation x)
  have hF : IsLocallyConstant F := sphereOutwardOrientation_chart_isLocallyConstant 2
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation p
  let p₀ : c.source := ⟨p,mem_chart_source E p⟩
  let V := {x : c.source | F x=F p₀}
  have hV : IsOpen V := hF.isOpen_fiber (F p₀)
  let U := Subtype.val '' V
  have hUs : U ⊆ c.source := by rintro x ⟨z,hz,rfl⟩; exact z.property
  have hU : IsOpen U := c.open_source.isOpenEmbedding_subtypeVal.isOpenMap V hV
  have hpU : p∈U := ⟨p₀,rfl,rfl⟩
  refine ⟨U,hUs,hU,hpU,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := hx
  exact hz

/-- Existing genuine fundamental-class theorem is applied to actual original sphere data. -/
theorem sphereOutwardClassTarget_holds : sphereOutwardClassTarget := by
  have H := exists_unique_absolute_generator_of_tangent_orientation_locality (E:=E) (M:=Sphere)
  have hd : Module.finrank ℝ E=2 := by simp only [E,finrank_euclideanSpace_fin]
  rw [hd] at H
  obtain ⟨a,ha,_huniq,hprim,hpoint⟩ := H actualSphereOutwardOrientation
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation integralOriginGenerator
    integral_origin_generator_primitive actual_sphere_outward_locality
  refine ⟨a,hprim,?_,hpoint⟩
  intro p x hx
  have h := ha p x hx
  change integralCenteredChart (chartAt E p) x hx
    (integralAbsoluteToRelative 2 ({x}ᶜ : Set Sphere) a)=
    (if _ then integralOriginGenerator else -integralOriginGenerator) at h
  simpa only [outwardChartSign,ite_smul,one_smul,neg_one_zsmul] using h

end Poincare4D.ActualSphereHomologyOutwardComparison
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.sphereOutwardClassTarget_holds
