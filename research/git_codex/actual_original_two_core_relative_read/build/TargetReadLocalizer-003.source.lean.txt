import SourceCoreReadGeometry
import NormalDiskSphereHomeomorph
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ContractiblePair
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SpherePuncture

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalTwoCoreRelativeRead
open DifferentialGeometry.Topology
open ActualOriginalTwoHandleCollapse ActualOriginalNormalTubeCollapse ActualSmoothMorseNormalProducts

def readOrigin : OpenCore := ⟨0,by simp [OpenCore]⟩
def targetPunctured : Set (OnePoint OpenCore) := {(readOrigin : OnePoint OpenCore)}ᶜ

def openCoreNormalHomeomorph : OpenCore ≃ₜ NormalBall 1 :=
  Homeomorph.setCongr (by
    ext u
    change dist u 0<1 ↔ ‖u‖<1
    rw [dist_zero_right])

def targetSphereHomeomorph : OnePoint OpenCore ≃ₜ CleanSphereArcs.SphereTwo :=
  openCoreNormalHomeomorph.onePointCongr.trans (normalDiskOnePointSphere 1 (by norm_num))

theorem targetPoint_contractible : ContractibleSpace targetPoint := by
  have : Nonempty targetPoint := ⟨⟨OnePoint.infty,rfl⟩⟩
  have : Subsingleton targetPoint := ⟨fun x y=>Subtype.ext
    ((show x.val=OnePoint.infty from x.property).trans
      (show y.val=OnePoint.infty from y.property).symm)⟩
  infer_instance

def targetPunctureHomeomorph : targetPunctured ≃ₜ
    ({targetSphereHomeomorph (readOrigin : OnePoint OpenCore)}ᶜ : Set CleanSphereArcs.SphereTwo) :=
  targetSphereHomeomorph.subtype (fun y=>by
    change y≠(readOrigin : OnePoint OpenCore) ↔
      targetSphereHomeomorph y≠targetSphereHomeomorph (readOrigin : OnePoint OpenCore)
    exact targetSphereHomeomorph.injective.ne_iff.symm)

theorem targetPunctured_contractible : ContractibleSpace targetPunctured := by
  have := spherePuncture_contractible (targetSphereHomeomorph (readOrigin : OnePoint OpenCore))
  exact targetPunctureHomeomorph.contractibleSpace

theorem targetPoint_subset_punctured : targetPoint⊆targetPunctured := by
  intro x hx
  have hx' : x=OnePoint.infty := hx
  subst x
  change (OnePoint.infty : OnePoint OpenCore)≠(readOrigin : OnePoint OpenCore)
  exact (OnePoint.coe_ne_infty readOrigin).symm

/-- Genuine inclusion-of-subspaces map, using the identity on the original target. -/
def targetLocalization : integralRelativeHomology 2 targetPoint →ₗ[ℤ]
    integralRelativeHomology 2 targetPunctured :=
  integralRelativeHomologyMap 2 (ContinuousMap.id (OnePoint OpenCore)) targetPoint_subset_punctured

/-- Both actual subspaces are contractible. The naturality square of the SAME
absolute-to-relative maps proves the target localizer bijective. -/
theorem targetLocalization_bijective : Bijective targetLocalization := by
  have := targetPoint_contractible
  have := targetPunctured_contractible
  have ha := (integralAbsoluteToRelativeIsoOfContractible 0 targetPoint).toLinearEquiv.bijective
  have hb := (integralAbsoluteToRelativeIsoOfContractible 0 targetPunctured).toLinearEquiv.bijective
  change Bijective (integralAbsoluteToRelative 2 targetPoint) at ha
  change Bijective (integralAbsoluteToRelative 2 targetPunctured) at hb
  have hn := integralAbsoluteToRelative_natural 2
    (ContinuousMap.id (OnePoint OpenCore)) targetPoint_subset_punctured
  rw [integralSingularHomologyMap_id] at hn
  simp only [LinearMap.comp_id] at hn
  change Bijective (integralRelativeHomologyMap 2
    (ContinuousMap.id (OnePoint OpenCore)) targetPoint_subset_punctured)
  constructor
  · intro a b hab
    obtain ⟨x,rfl⟩ := ha.surjective a
    obtain ⟨y,rfl⟩ := ha.surjective b
    have hxy : integralAbsoluteToRelative 2 targetPunctured x=
        integralAbsoluteToRelative 2 targetPunctured y :=
      (LinearMap.congr_fun hn x).trans (hab.trans (LinearMap.congr_fun hn y).symm)
    exact congrArg (integralAbsoluteToRelative 2 targetPoint) (hb.injective hxy)
  · intro b
    obtain ⟨x,hx⟩ := hb.surjective b
    exact ⟨integralAbsoluteToRelative 2 targetPoint x,(LinearMap.congr_fun hn x).symm.trans hx⟩

end Poincare4D.ActualOriginalTwoCoreRelativeRead
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.targetLocalization_bijective
