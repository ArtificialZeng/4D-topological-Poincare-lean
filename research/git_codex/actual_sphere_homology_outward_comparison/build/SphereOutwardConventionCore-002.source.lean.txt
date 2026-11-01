import SphereCanonicalTransport
import SphereOutwardClassCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSphereHomologyOutwardComparison
open DifferentialGeometry.Homology DifferentialGeometry.Topology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- ONE genuine global convention; no per-point sign choice or successful comparison input. -/
theorem sphereOutwardConventionTarget_holds : sphereOutwardConventionTarget := by
  obtain ⟨a,hprim,hout,_hpoint⟩ := sphereOutwardClassTarget_holds
  obtain ⟨κ,hcoef⟩ := integral_canonical_sphere_primitive.2 a
  obtain ⟨m,hm⟩ := hprim.2 integralCanonicalSphereClass
  change κ • integralCanonicalSphereClass=a at hcoef
  change m • a=integralCanonicalSphereClass at hm
  have hmul : m*κ=1 := by
    apply integral_canonical_sphere_primitive.1
    change (m*κ) • integralCanonicalSphereClass=(1:ℤ) • integralCanonicalSphereClass
    rw [mul_smul,hcoef,hm,one_smul]
  have hunit : IsUnit κ := isUnit_iff_dvd_one.mpr
    ⟨m,by simpa only [mul_comm] using hmul.symm⟩
  have hκ : κ=1 ∨ κ= -1 := Int.isUnit_iff.mp hunit
  refine ⟨sphereOutwardClassTarget_holds,κ,hκ,?_⟩
  intro p x hx
  have h := hout p x hx
  rw [←hcoef] at h
  simp only [map_zsmul,integral_centered_canonical_class,smul_smul] at h
  have heq : κ*sphereChartFactor (chartAt E p) x hx=outwardChartSign p x hx :=
    integral_origin_generator_primitive.1 h
  rcases hκ with hpos|hneg
  · rw [hpos] at heq ⊢
    simpa only [one_mul] using heq
  · rw [hneg] at heq ⊢
    linarith

end Poincare4D.ActualSphereHomologyOutwardComparison
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.sphereOutwardConventionTarget_holds
