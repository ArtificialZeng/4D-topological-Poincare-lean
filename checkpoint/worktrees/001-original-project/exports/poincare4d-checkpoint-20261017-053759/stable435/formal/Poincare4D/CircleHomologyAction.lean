import Poincare4D.CirclePiOneAction
import Poincare4D.HurewiczNaturality
import Poincare4D.CircleReducedComparison
import DifferentialGeometry.Topology.LocalDegree.SphereDegree

/-! The native winding scalar on the actual first homology. Surjectivity of
Hurewicz transfers the actual pi1 action to every homology class; no sign for
the homology image of the positive loop is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CircleHomologyWinding
open CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Homology DifferentialGeometry.LocalDegree
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem integralHomologyOne_action (ρ : C(loopCircle,loopCircle)) (hρ : ρ 0=0)
    (c : integralSingularHomology 1 loopCircle) :
    integralSingularHomologyMap 1 ρ c=basedWinding ρ hρ • c := by
  obtain ⟨a,ha⟩:=HurewiczCompat.hurewiczOne_surjective (0:loopCircle) (Multiplicative.ofAdd c)
  have hn:=HurewiczCompat.hurewiczOne_mapOfEq ρ hρ a
  rw [mapOfEq_action,map_zpow,ha] at hn
  exact hn.symm

theorem reducedHomologyOne_action (ρ : C(loopCircle,loopCircle)) (hρ : ρ 0=0)
    (c : reducedSingularHomology (ModuleCat.of ℤ ℤ) (TopCat.of loopCircle) 1) :
    reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom ρ) 1 c=
      basedWinding ρ hρ • c := by
  obtain ⟨d,rfl⟩:=(HomologyComparison.integralReducedSingularHomologyEquiv 0 loopCircle).surjective c
  rw [HomologyComparison.integralReducedSingularHomologyEquiv_naturality,
    integralHomologyOne_action ρ hρ]
  exact map_zsmul (HomologyComparison.integralReducedSingularHomologyEquiv 0 loopCircle).toAddEquiv (basedWinding ρ hρ) d

def conjugateMap (e : loopCircle≃ₜEuclideanSphere 1) (ρ : C(loopCircle,loopCircle)) :
    C(EuclideanSphere 1,EuclideanSphere 1) :=
  (e:C(loopCircle,EuclideanSphere 1)).comp (ρ.comp (e.symm:C(EuclideanSphere 1,loopCircle)))

theorem conjugateMap_apply (e : loopCircle≃ₜEuclideanSphere 1)
    (ρ : C(loopCircle,loopCircle)) (x : EuclideanSphere 1) : conjugateMap e ρ x=e (ρ (e.symm x)) := rfl

theorem conjugate_reducedHomologyOne_action (e : loopCircle≃ₜEuclideanSphere 1)
    (ρ : C(loopCircle,loopCircle)) (hρ : ρ 0=0)
    (c : reducedSingularHomology (ModuleCat.of ℤ ℤ) (TopCat.of (EuclideanSphere 1)) 1) :
    reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom (conjugateMap e ρ)) 1 c=
      basedWinding ρ hρ • c := by
  have he : TopCat.ofHom (e.symm:C(EuclideanSphere 1,loopCircle)) ≫
      TopCat.ofHom (e:C(loopCircle,EuclideanSphere 1))=𝟙 (TopCat.of (EuclideanSphere 1)) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact e.apply_symm_apply x
  have hc : reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
      (TopCat.ofHom (e:C(loopCircle,EuclideanSphere 1))) 1
      (reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
        (TopCat.ofHom (e.symm:C(EuclideanSphere 1,loopCircle))) 1 c)=c := by
    change (reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) _ 1 ≫
      reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) _ 1) c=c
    rw [←reducedSingularHomologyMap_comp,he,reducedSingularHomologyMap_id]
    rfl
  change reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
    (TopCat.ofHom (e.symm:C(EuclideanSphere 1,loopCircle)) ≫ TopCat.ofHom ρ ≫
      TopCat.ofHom (e:C(loopCircle,EuclideanSphere 1))) 1 c=_
  rw [reducedSingularHomologyMap_comp,reducedSingularHomologyMap_comp]
  change reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
    (TopCat.ofHom (e:C(loopCircle,EuclideanSphere 1))) 1
    (reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom ρ) 1
      (reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
        (TopCat.ofHom (e.symm:C(EuclideanSphere 1,loopCircle))) 1 c))=_
  rw [reducedHomologyOne_action ρ hρ]
  rw [map_zsmul,hc]

theorem euclideanSphereDegree_conjugate (e : loopCircle≃ₜEuclideanSphere 1)
    (ρ : C(loopCircle,loopCircle)) (hρ : ρ 0=0) :
    euclideanSphereDegree (conjugateMap e ρ)=basedWinding ρ hρ := by
  have h:=conjugate_reducedHomologyOne_action e ρ hρ (euclideanSphereTopGenerator 1)
  have he:=congrArg (euclideanSphereTopReducedHomologyEquiv 1) h
  simpa only [euclideanSphereDegree,map_zsmul,
    euclideanSphereTopReducedHomologyEquiv_generator,smul_eq_mul,mul_one] using he

theorem euclideanSphereDegree_conjugate_native (e : loopCircle≃ₜEuclideanSphere 1)
    (ρ : C(loopCircle,loopCircle)) (hρ : ρ 0=0) :
    euclideanSphereDegree (conjugateMap e ρ)=
      AddCircle.windingNumber (FundamentalGroup.fromPath ⟦TwoKinkFundamentalGroup.standardCircleLoop.map ρ.continuous⟧) :=
  (euclideanSphereDegree_conjugate e ρ hρ).trans (basedWinding_eq_native ρ hρ)

end Poincare4D.CircleHomologyWinding
