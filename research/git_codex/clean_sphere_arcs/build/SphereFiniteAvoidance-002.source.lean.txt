import PlanarCheckpointConsumer

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped unitInterval

namespace Poincare4D.CleanSphereArcs

def euclideanPlaneEquiv : (EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- Actual stereographic projection of the genuine unit S², followed by a
linear coordinate homeomorphism of the true two-dimensional target. -/
def spherePlaneChart (p : SphereTwo) : OpenPartialHomeomorph SphereTwo Plane :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩
  (stereographic' 2 p).trans euclideanPlaneEquiv.toHomeomorph.toOpenPartialHomeomorph

theorem spherePlaneChart_source (p : SphereTwo) : (spherePlaneChart p).source = {p}ᶜ := by
  simp [spherePlaneChart]

theorem spherePlaneChart_target (p : SphereTwo) : (spherePlaneChart p).target = univ := by
  simp [spherePlaneChart]

/-- The original punctured sphere, not an abstract replacement sphere. -/
def puncturedSphereHomeomorph (p : SphereTwo) : ({p}ᶜ : Set SphereTwo) ≃ₜ Plane :=
  (Homeomorph.setCongr (spherePlaneChart_source p).symm).trans
    ((spherePlaneChart p).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (spherePlaneChart_target p)).trans (Homeomorph.Set.univ Plane)))

theorem sphereTwo_infinite : Infinite SphereTwo := by
  let p : SphereTwo := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ),by simp⟩
  let e := puncturedSphereHomeomorph p
  exact Infinite.of_injective (fun z : Plane => (e.symm z).val)
    (Subtype.val_injective.comp e.symm.injective)

/-- Authorized successor to the planar checkpoint: choose a pole outside all
forbidden points and endpoints, then transport the actual produced polygon. -/
theorem sphereFiniteAvoidanceTarget_holds : sphereFiniteAvoidanceTarget := by
  intro F hF a b hab ha hb
  let _ : Infinite SphereTwo := sphereTwo_infinite
  obtain ⟨p,hp⟩ := (hF.union ((finite_singleton b).insert a)).exists_notMem
  have hpa : a ≠ p := by intro he; apply hp; right; simp [←he]
  have hpb : b ≠ p := by intro he; apply hp; right; simp [←he]
  let a' : ({p}ᶜ : Set SphereTwo) := ⟨a,hpa⟩
  let b' : ({p}ᶜ : Set SphereTwo) := ⟨b,hpb⟩
  let K : Set ({p}ᶜ : Set SphereTwo) := Subtype.val ⁻¹' F
  have hK : K.Finite := hF.preimage Subtype.val_injective.injOn
  obtain ⟨δ,hinj,hzero,hone,havoid⟩ := homeomorph_planar_arc (puncturedSphereHomeomorph p)
    K hK a' b' (fun h => hab (congrArg Subtype.val h)) ha hb
  let γ : C(unitInterval,SphereTwo) :=
    ⟨fun t => (δ t).val,continuous_subtype_val.comp δ.continuous⟩
  refine ⟨γ,?_,?_,?_,?_⟩
  · intro s t he
    exact hinj (Subtype.ext he)
  · exact congrArg Subtype.val hzero
  · exact congrArg Subtype.val hone
  · intro t ht
    exact havoid t ht

end Poincare4D.CleanSphereArcs
