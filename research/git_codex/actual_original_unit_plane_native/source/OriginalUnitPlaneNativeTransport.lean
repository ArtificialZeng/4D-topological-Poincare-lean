import FixedSheetTarget
import TwoLiftOriginalTorusGerm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalUnitPlaneNative

open DifferentialGeometry.Topology (CellBoundary)
open ActualSmoothMorseNormalProducts (E2)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedModel MixedSpace NativeMixedSurjectiveOn)
open ActualPhaseLiftCompression (NativeSheetTransverse same_point_tangent_transport)

/-- The original tangent equivalence supplies a preimage for the native mixed
product difference. The plane component is the actual reparametrization derivative. -/
theorem native_mixed_surjective_of_reparametrized_sheet
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (phi : E2 → ℂ)
    (p : CellBoundary 3) (x0 : E2) (y : ℂ)
    (hphi : MDifferentiableAt 𝓘(ℝ,E2) IPlane phi x0)
    (hg : MDifferentiableAt IPlane JFour g y)
    (hS : MDifferentiableAt SphereModel JFour S p)
    (hphiy : phi x0 = y)
    (htrans : NativeSheetTransverse SphereModel 𝓘(ℝ,E2) S (g ∘ phi) p x0) :
    NativeMixedSurjectiveOn g S ({(y,p)} : Set MixedSpace) := by
  obtain ⟨h, L, hL⟩ := htrans
  intro q hq _
  have hqp : q = (y,p) := mem_singleton_iff.mp hq
  subst q
  have hfst := mfderiv_comp (y,p) hg
    (mdifferentiableAt_fst : MDifferentiableAt MixedModel IPlane Prod.fst (y,p))
  have hsnd := mfderiv_comp (y,p) hS
    (mdifferentiableAt_snd : MDifferentiableAt MixedModel SphereModel Prod.snd (y,p))
  rw [hfst, hsnd, mfderiv_fst, mfderiv_snd]
  intro z
  obtain ⟨⟨v,w⟩, hvw⟩ := L.surjective (show TangentSpace JFour (S p) from z)
  have hsum := (hL v w).symm.trans hvw
  rw [same_point_tangent_transport _ _ h.symm,
    mfderiv_comp_apply_of_eq x0 hg hphi hphiy w] at hsum
  let Dphi : E2 →L[ℝ] ℂ := mfderiv 𝓘(ℝ,E2) IPlane phi x0
  let Dg : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour g y
  let DS : E2 →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv SphereModel JFour S p
  change DS v + Dg (Dphi w) = z at hsum
  refine ⟨(Dphi w,-v),?_⟩
  change Dg (Dphi w) - DS (-v) = z
  rw [DS.map_neg, sub_neg_eq_add]
  exact (add_comm _ _).trans hsum

end Poincare4D.ActualOriginalUnitPlaneNative

#print axioms Poincare4D.ActualOriginalUnitPlaneNative.native_mixed_surjective_of_reparametrized_sheet
