import R3CB4Model
import GeometricDualMeridian

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Row34R3.B4Model
open Thm51Rows34.R2 (Plane)
open CoreReembedding.GeometricDualMeridian (E3 Sphere Disk diskCenter punctureHomeomorph
  normalMeridian normalMeridian_free_nullhomotopic)

private def pole : Sphere := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩

private def orthogonalCoordinates : Plane ≃L[ℝ] (ℝ ∙ (pole : E3))ᗮ := by
  have hp : (pole : E3) ≠ 0 := by
    have h := mem_sphere_zero_iff_norm.mp pole.property
    exact norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  let _ : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [finrank_euclideanSpace_fin]⟩
  have hdim : Module.finrank ℝ (ℝ ∙ (pole : E3))ᗮ = 2 :=
    Submodule.finrank_orthogonal_span_singleton hp
  exact (LinearEquiv.ofFinrankEq Plane _ (Complex.finrank_real_complex.trans hdim.symm)).toContinuousLinearEquiv

private def sphereCoordinates : Plane ≃ₜ CoreReembedding.GeometricDualMeridian.Puncture pole :=
  orthogonalCoordinates.toHomeomorph.trans (punctureHomeomorph pole).symm

def dualDiskPatch : C(Disk 1, Sphere) :=
  ⟨fun x => (sphereCoordinates x.val).val,
    continuous_subtype_val.comp (sphereCoordinates.continuous.comp continuous_subtype_val)⟩

theorem dualDiskPatch_injective : Function.Injective dualDiskPatch :=
  Subtype.val_injective.comp (sphereCoordinates.injective.comp Subtype.val_injective)

def dualSphere : C(Sphere, Plane × Sphere) :=
  ⟨fun x => (0,x), continuous_const.prodMk continuous_id⟩

def modelSheet : Set (Plane × Sphere) :=
  range (fun z => (z, dualDiskPatch (diskCenter (show (0 : ℝ) < 1 by norm_num))))

theorem dualSphere_single (x : Sphere) :
    dualSphere x ∈ modelSheet ↔
      x = dualDiskPatch (diskCenter (show (0 : ℝ) < 1 by norm_num)) := by
  constructor
  · rintro ⟨z,hz⟩
    exact (congrArg Prod.snd hz).symm
  · intro hx
    exact ⟨0, Prod.ext rfl hx.symm⟩

/-- A nontrivial compact sphere dual to the proper plane in the product model.
This tests the same meridian null-homotopy used by the R3 dual-point proof. -/
theorem dualModel_meridian_null :
    (normalMeridian (show (0 : ℝ) < 1 by norm_num) modelSheet dualSphere dualDiskPatch
      dualDiskPatch_injective dualSphere_single).Nullhomotopic :=
  normalMeridian_free_nullhomotopic _ modelSheet dualSphere dualDiskPatch
    dualDiskPatch_injective dualSphere_single

end Poincare4D.Row34R3.B4Model
