import HomologicalIncidenceTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
namespace Poincare4D.ActualOriginalHomologicalIncidence
open DifferentialGeometry.LocalDegree DifferentialGeometry.Homology

/-- Omitting a genuine target point factors the map through the actual contractible punctured sphere. -/
theorem sphere_degree_zero_of_avoids
    (F : C(CleanSphereArcs.SphereTwo,CleanSphereArcs.SphereTwo))
    (y : CleanSphereArcs.SphereTwo) (hy : ∀ z,F z≠y) : euclideanSphereDegree F=0 := by
  let U : Opens CleanSphereArcs.SphereTwo := poleComplement y
  let _ : ContractibleSpace U := contractibleSpace_poleComplement y
  let lift : C(CleanSphereArcs.SphereTwo,U) :=
    ⟨fun z=>⟨F z,hy z⟩,F.continuous.subtype_mk _⟩
  let inc : C(U,CleanSphereArcs.SphereTwo) := ⟨Subtype.val,continuous_subtype_val⟩
  have hl : lift.Nullhomotopic := by
    simpa only [ContinuousMap.id_comp] using (id_nullhomotopic U).comp_left lift
  have hi : inc.comp lift=F := by
    apply ContinuousMap.ext
    intro z
    rfl
  have hn : F.Nullhomotopic := by
    have hh := hl.comp_right inc
    rwa [hi] at hh
  obtain ⟨c,⟨H⟩⟩ := hn
  exact (euclideanSphereDegree_eq_of_homotopy H).trans (euclideanSphereDegree_const c)

/-- A nonzero HOMOLOGICAL coefficient forces actual surjectivity, not just a nonempty labelled count. -/
theorem sphere_surjective_of_degree_ne_zero
    (F : C(CleanSphereArcs.SphereTwo,CleanSphereArcs.SphereTwo))
    (hF : euclideanSphereDegree F≠0) : Surjective F := by
  intro y
  by_contra hn
  apply hF
  apply sphere_degree_zero_of_avoids F y
  intro z hz
  exact hn ⟨z,hz⟩

/-- The actual change of finite-compactification target coordinates, retaining BOTH chosen maps. -/
def sphereTargetChange {s : ℝ}
    (e e' : OnePoint (ActualSmoothMorseNormalProducts.NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo) :
    CleanSphereArcs.SphereTwo ≃ₜ CleanSphereArcs.SphereTwo := e.symm.trans e'

/-- The true induced homological coefficient of a target homeomorphism is a unit. -/
theorem sphereTargetChange_degree_unit {s : ℝ}
    (e e' : OnePoint (ActualSmoothMorseNormalProducts.NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo) :
    euclideanSphereDegree (sphereTargetChange e e').toHomotopyEquiv.toFun=1 ∨
      euclideanSphereDegree (sphereTargetChange e e').toHomotopyEquiv.toFun = -1 :=
  Int.isUnit_iff.mp (euclideanSphereDegree_isUnit (sphereTargetChange e e').toHomotopyEquiv)

end Poincare4D.ActualOriginalHomologicalIncidence
#print axioms Poincare4D.ActualOriginalHomologicalIncidence.sphere_degree_zero_of_avoids
#print axioms Poincare4D.ActualOriginalHomologicalIncidence.sphereTargetChange_degree_unit
