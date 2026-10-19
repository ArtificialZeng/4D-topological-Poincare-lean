import PointAmbientExtension
import LocalStandardFaceLifting
import RestrictionFibration
import RegularDiskBoundaryCompression

/-! Actual lifting of a point germ while preserving an entire cubical front.
The target is the same four-dimensional Euclidean space. This is not a claim
of a manifold-target isotopy extension theorem. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap
open LashofHandleContract

namespace LashofEuclideanPointRestrictionLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [LocallyCompactSpace E]

/-- The original front is retained on its entire original open domain. The
ambient family from Theorem C is renormalized along every front parameter,
not merely at the zero vertex. -/
theorem exists_front_preserving_lift (h4 : Module.finrank ℝ E = 4)
    (k : ℕ) (V U : TopologicalSpace.Opens E) (x₀ : E)
    (f : RegularFamily (Cube k) V E)
    (g : RegularFamily (Cube k × unitInterval) U E)
    (hfg : AgreeNear {x₀} f.eval (g.along (front k))) :
    ∃ F : RegularFamily (Cube k × unitInterval) V E,
      (∀ p x, F.eval ((p,0),x) = f.eval (p,x)) ∧
      AgreeNear {x₀} F.eval g.eval := by
  obtain ⟨D,hxD,hDV,hDU,heq⟩ := hfg
  obtain ⟨W,hxW,hWU,K,hp,hK⟩ :=
    LashofPointAmbientExtension.exists_ambient_realization h4 k U g x₀
      (hDU (hxD (mem_singleton _)))
  let A := LashofGoodPosition.adjustmentTotal K hp
  let f' := f.reparam (ContinuousMap.fst : C(Cube k × unitInterval,Cube k))
  let F : RegularFamily (Cube k × unitInterval) V E :=
    { eval := ⟨fun z => (A (z.1,f'.eval z)).2,
        continuous_snd.comp (A.continuous.comp
          (continuous_fst.prodMk f'.eval.continuous))⟩
      regular := A.isLocalHomeomorph.comp f'.regular }
  refine ⟨F,?_,?_⟩
  · intro p x
    exact LashofGoodPosition.adjustment_zero K hp p (f.eval (p,x))
  · let B := D ⊓ W
    have hxB : ({x₀} : Set E) ⊆ B := by
      intro x hx
      exact ⟨hxD hx,mem_singleton_iff.mp hx ▸ hxW⟩
    refine ⟨B,hxB,(fun _ hx => hDV hx.1),(fun _ hx => hWU hx.2),?_⟩
    intro p x
    have hfx : f.eval (p.1,⟨x.val,hDV x.property.1⟩) =
        g.eval ((p.1,0),⟨x.val,hWU x.property.2⟩) := heq p.1 ⟨x.val,x.property.1⟩
    have hfront : ParameterHomeomorph.fiber K hp (p.1,0)
        (g.eval ((0,0),⟨x.val,hWU x.property.2⟩)) =
        g.eval ((p.1,0),⟨x.val,hWU x.property.2⟩) := hK (p.1,0) ⟨x.val,x.property.2⟩
    change LashofGoodPosition.adjustment K hp p
      (f.eval (p.1,⟨x.val,hDV x.property.1⟩)) = _
    rw [hfx]
    change ParameterHomeomorph.fiber K hp p
      ((ParameterHomeomorph.fiber K hp (p.1,0)).symm
        (g.eval ((p.1,0),⟨x.val,hWU x.property.2⟩))) = _
    rw [← hfront,Homeomorph.symm_apply_apply]
    exact hK p ⟨x.val,x.property.2⟩

/-- No supplied lifting certificate: Theorem C and the common-point embedding
producer construct the lift for every original neighborhood of K. -/
theorem neighborhood_lift_point (h4 : Module.finrank ℝ E = 4)
    (K : Set E) (x₀ : E) :
    LashofNeighborhoodLiftTransport.NeighborhoodLiftOn E E K {x₀} := by
  intro V hKV k U f g hfg
  obtain ⟨F,hfront,hagree⟩ := exists_front_preserving_lift h4 k V U x₀ f g hfg
  exact ⟨V,hKV,le_rfl,F,hfront,hagree⟩

/-- Literal compatible horn faces on the whole original spatial set extend,
with the prescribed original point germ. -/
theorem standard_face_lifting_point (h4 : Module.finrank ℝ E = 4)
    (K : Set E) (x₀ : E) (hxK : ({x₀} : Set E) ⊆ K) :
    LashofLocalStandardFaces.StandardFaceLifting E E K {x₀} hxK :=
  LashofLocalStandardFaces.of_horn_lift hxK
    (LashofLocalGermRestriction.of_neighborhood_lift hxK
      (neighborhood_lift_point h4 K x₀))

open HomotopicalAlgebra
open SSet.modelCategoryQuillen

/-- The actual regular simplicial restriction is a fibration. -/
theorem point_restriction_fibration (h4 : Module.finrank ℝ E = 4)
    (K : Set E) (x₀ : E) (hxK : ({x₀} : Set E) ⊆ K) :
    Fibration (LashofRegularGermSSet.restriction (Q := E) hxK) :=
  LashofRegularGermSSet.restriction_fibration_of_standard_faces hxK
    (standard_face_lifting_point h4 K x₀ hxK)

/-- The exact original unit-disk to origin restriction, with no lifting
hypothesis. -/
theorem disk_point_restriction_fibration (h4 : Module.finrank ℝ E = 4) :
    Fibration (LashofRegularGermSSet.restriction (Q := E)
      (LashofRegularDiskBoundary.origin_subset_disk (E := E))) :=
  point_restriction_fibration h4 (Metric.closedBall 0 1) 0
    LashofRegularDiskBoundary.origin_subset_disk

end LashofEuclideanPointRestrictionLift

#print axioms LashofEuclideanPointRestrictionLift.exists_front_preserving_lift
#print axioms LashofEuclideanPointRestrictionLift.neighborhood_lift_point
#print axioms LashofEuclideanPointRestrictionLift.standard_face_lifting_point
#print axioms LashofEuclideanPointRestrictionLift.disk_point_restriction_fibration
