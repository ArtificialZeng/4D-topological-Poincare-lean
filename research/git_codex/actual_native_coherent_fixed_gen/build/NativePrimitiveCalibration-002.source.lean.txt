import NativeCoherentFixedGenTarget
import Mathlib.Algebra.Group.Int.Units

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Classical
namespace Poincare4D.ActualNativeCoherentFixedGen
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open ActualOriginalTwoHandleCollapse ActualOriginalNormalTubeCollapse
open ActualOriginalTwoCoreRelativeRead ActualNativeTubeRoleReadCoefficient
open ActualNativeTubeIntegralDegree

/-- Two actual primitive maps differ by a genuine integer unit. This is only
the additive algebra leaf; its two inputs are supplied by real geometry below. -/
theorem primitive_generators_calibration {M : Type} [AddCommGroup M] (g G : M)
    (hg : Bijective (fun k : ℤ => k • g))
    (hG : Bijective (fun k : ℤ => k • G)) :
    ∃ u : ℤ,(u=1 ∨ u= -1) ∧ g=u • G := by
  obtain ⟨u,hu⟩ := hG.surjective g
  obtain ⟨v,hv⟩ := hg.surjective G
  have hvu : v*u=1 := by
    apply hG.injective
    calc
      (v*u) • G=v • (u • G) := mul_smul v u G
      _=v • g := congrArg (fun x : M => v • x) hu
      _=G := hv
      _=1 • G := (one_smul ℤ G).symm
  have huv : u*v=1 := by simpa only [mul_comm] using hvu
  exact ⟨u,Int.eq_one_or_neg_one_of_mul_eq_one huv,hu.symm⟩

/-- The old actual transported canonical class remains primitive through the
TRUE singleton absolute-to-relative isomorphism on the fixed original target. -/
theorem relative_target_canonical_primitive {r : ℝ}
    (eT : OnePoint (NormalBall r) ≃ₜ CleanSphereArcs.SphereTwo)
    (eY : OnePoint (NormalBall r) ≃ₜ OnePoint OpenCore) :
    Bijective (fun k : ℤ => k •
      integralAbsoluteToRelative 2 targetPoint (targetCanonicalSphereClass eT eY)) := by
  let : ContractibleSpace targetPoint := targetPoint_contractible
  have ha := (integralAbsoluteToRelativeIsoOfContractible 0 targetPoint).toLinearEquiv.bijective
  change Bijective (integralAbsoluteToRelative 2 targetPoint) at ha
  have h := ha.comp (target_canonical_sphere_primitive eT eY)
  simpa only [Function.comp_def,map_zsmul] using h

/-- Both primitive maps are ACTUALLY supplied: the transported relative
canonical class and the exact independently fixed original targetGenerator.
No successful primitive/generator value is a caller hypothesis. -/
theorem actual_row_calibration {r : ℝ}
    (eT : OnePoint (NormalBall r) ≃ₜ CleanSphereArcs.SphereTwo)
    (eY : OnePoint (NormalBall r) ≃ₜ OnePoint OpenCore) :
    ∃ u : ℤ,(u=1 ∨ u= -1) ∧
      integralAbsoluteToRelative 2 targetPoint (targetCanonicalSphereClass eT eY)=
        u • ActualAllStrataLocalTwoPair.targetGenerator := by
  exact primitive_generators_calibration _ _
    (relative_target_canonical_primitive eT eY)
    ActualAllStrataLocalTwoPair.targetGenerator_primitive

#print axioms primitive_generators_calibration
#print axioms relative_target_canonical_primitive
#print axioms actual_row_calibration
end Poincare4D.ActualNativeCoherentFixedGen
