import DifferentialGeometry.Topology.LocalDegree.ClosedBall
import DifferentialGeometry.Topology.LocalDegree.SphereDegree

/-! The relative degree of a map on a closed ball is the sphere degree
of its actual normalized boundary map. The boundary is parametrized by
the positive affine scaling v ↦ a + r • v. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.BallBoundaryDegree
open Set Metric CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology DifferentialGeometry.Homology DifferentialGeometry.LocalDegree

section Normed
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a : E) (r : ℝ) (hr : 0 < r)

def boundaryHomeomorph :
    sphere (0 : E) 1 ≃ₜ {y : closedBall a r | y.val ∈ sphere a r} :=
  (sphereAffineHomeomorph a r hr).trans {
    toFun := fun y => ⟨⟨y.val, sphere_subset_closedBall y.property⟩, y.property⟩
    invFun := fun y => ⟨y.val.val, y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

theorem boundaryHomeomorph_apply (v : sphere (0 : E) 1) :
    (boundaryHomeomorph a r hr v).val.val = a + r • v.val := rfl

def boundaryPoint (v : sphere (0 : E) 1) : closedBall a r :=
  (boundaryHomeomorph a r hr v).val

theorem boundaryPoint_mem_sphere (v : sphere (0 : E) 1) :
    (boundaryPoint a r hr v).val ∈ sphere a r :=
  (boundaryHomeomorph a r hr v).property

theorem continuous_boundaryPoint : Continuous (boundaryPoint a r hr) :=
  continuous_subtype_val.comp (boundaryHomeomorph a r hr).continuous

variable (f : C(closedBall a r, E))
  (hb : ∀ y : closedBall a r, y.val ∈ sphere a r → f y ≠ 0)

def boundaryToPuncture : C(sphere (0 : E) 1, ({0}ᶜ : Set E)) :=
  ⟨fun v => ⟨f (boundaryPoint a r hr v), hb _ (boundaryPoint_mem_sphere a r hr v)⟩,
    (f.continuous.comp (continuous_boundaryPoint a r hr)).subtype_mk _⟩

def normalizedBoundaryMap : C(sphere (0 : E) 1, sphere (0 : E) 1) :=
  (puncturedSpaceSphereHomotopyEquiv E).toFun.comp (boundaryToPuncture a r hr f hb)

theorem normalizedBoundaryMap_apply (v : sphere (0 : E) 1) :
    (normalizedBoundaryMap a r hr f hb v : E) =
      ‖f (boundaryPoint a r hr v)‖⁻¹ • f (boundaryPoint a r hr v) :=
  puncturedSpaceSphereHomotopyEquiv_apply E _

variable {k : Type} [Ring k] (A : ModuleCat k)

theorem closedBallBoundaryHomologyIso_inv (n : ℕ) :
    letI : ContractibleSpace (closedBall a r) :=
      (convex_closedBall a r).contractibleSpace ⟨a, mem_closedBall_self hr.le⟩
    (closedBallBoundaryHomologyIso a r hr A n).inv =
      reducedSingularHomologyMap A (TopCat.ofHom (boundaryHomeomorph a r hr).toHomotopyEquiv.toFun) n ≫
        (relativeReducedConnectingIso (TopCat.of (closedBall a r))
          {y : closedBall a r | y.val ∈ sphere a r} A n).inv := by
  rfl

theorem normalizedBoundaryMap_homology (n : ℕ) :
    (closedBallBoundaryHomologyIso a r hr A n).inv ≫
      closedBallRelativeHomologyMap A f hb (n + 1) ≫
      (relativeReducedConnectingIso (TopCat.of E) ({0}ᶜ : Set E) A n).hom ≫
      reducedSingularHomologyMap A (TopCat.ofHom (puncturedSpaceSphereHomotopyEquiv E).toFun) n =
        reducedSingularHomologyMap A (TopCat.ofHom (normalizedBoundaryMap a r hr f hb)) n := by
  let _ : ContractibleSpace (closedBall a r) :=
    (convex_closedBall a r).contractibleSpace ⟨a, mem_closedBall_self hr.le⟩
  have hn := relativeReducedConnectingIso_naturality A
    (X := TopCat.of (closedBall a r)) (Y := TopCat.of E)
    (s := {y : closedBall a r | y.val ∈ sphere a r}) (t := ({0}ᶜ : Set E))
    (TopCat.ofHom f) hb n
  have hn' := congrArg (fun g => g ≫ reducedSingularHomologyMap A
    (TopCat.ofHom (puncturedSpaceSphereHomotopyEquiv E).toFun) n) hn
  simp only [Category.assoc] at hn'
  rw [closedBallBoundaryHomologyIso_inv]
  simp only [Category.assoc]
  change reducedSingularHomologyMap A (TopCat.ofHom (boundaryHomeomorph a r hr).toHomotopyEquiv.toFun) n ≫
    (relativeReducedConnectingIso (TopCat.of (closedBall a r))
      {y : closedBall a r | y.val ∈ sphere a r} A n).inv ≫
    relativeHomologyMap A (X := TopCat.of (closedBall a r)) (Y := TopCat.of E)
      (s := {y : closedBall a r | y.val ∈ sphere a r}) (t := ({0}ᶜ : Set E))
      (TopCat.ofHom f) hb (n + 1) ≫
    (relativeReducedConnectingIso (TopCat.of E) ({0}ᶜ : Set E) A n).hom ≫
    reducedSingularHomologyMap A (TopCat.ofHom (puncturedSpaceSphereHomotopyEquiv E).toFun) n = _
  rw [← hn', Iso.inv_hom_id_assoc,
    ← reducedSingularHomologyMap_comp, ← reducedSingularHomologyMap_comp]
  rfl

end Normed

theorem euclideanBallDegree_eq_normalizedBoundaryDegree {d : ℕ}
    (a : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ) (hr : 0 < r)
    (f : C(closedBall a r, EuclideanSpace ℝ (Fin (d + 1))))
    (hb : ∀ y : closedBall a r, y.val ∈ sphere a r → f y ≠ 0) :
    euclideanBallDegree hr f hb = euclideanSphereDegree (normalizedBoundaryMap a r hr f hb) := by
  have h := congrArg (fun m => m (euclideanSphereTopGenerator d))
    (normalizedBoundaryMap_homology a r hr f hb (ModuleCat.of ℤ ℤ) d)
  apply congrArg (euclideanSphereTopReducedHomologyEquiv d) at h
  exact h

end Poincare4D.BallBoundaryDegree
