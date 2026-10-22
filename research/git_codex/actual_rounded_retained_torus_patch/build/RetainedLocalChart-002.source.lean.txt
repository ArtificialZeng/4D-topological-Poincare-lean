import RetainedParametrizationTarget
import RetainedClock

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundedRetainedTorus
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Dimension two and the ACTUAL original cylinder derivative give a native
local chart. Boundarylessness is used only for the standard source circle/real
and standard source sphere models, never imposed on the physical 4D ieSet. -/
theorem native_cylinder_local_diffeomorph (hnative:nativeRetainedCylinderTarget)
    (a:ℝ) (ha:0<a) (ha':a<1/2) (hlt:a<1) (q:Circle × heightWindow a) :
    IsLocalDiffeomorphAt (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel ∞ (cylinderPoint a hlt) q := by
  obtain ⟨hf,_he,_hm,hr⟩:=hnative a ha ha'
  let D:=mfderiv (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel (cylinderPoint a hlt) q
  have hdim:Module.finrank ℝ (TangentSpace (circleModel.prod 𝓘(ℝ,ℝ)) q)=
      Module.finrank ℝ (TangentSpace sphereModel (cylinderPoint a hlt q)) := by
    change Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1)) × ℝ)=Module.finrank ℝ E2
    simp [E2,Module.finrank_prod]
  let A:=(D.toLinearMap.linearEquivOfInjective (hr q) hdim).toContinuousLinearEquiv
  have hinv:D.IsInvertible:=⟨A,rfl⟩
  exact isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ q) hf.contMDiffOn hinv

/-- Same original σ, and an equation on the ENTIRE genuine open cylinder,
not merely a single retained hit. Final Main discharges the source producer. -/
theorem originalParametrizedPatch_from_native_cylinder (hnative:nativeRetainedCylinderTarget) :
    originalParametrizedPatchTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ hδ hδπ
  obtain ⟨d,ε,a,b,θ,ell,hε,_hεR,_hd,_hrank,_hcol,ha,hab,hbh,hθ,_hl,_hpos,
    _hlow,_hhigh,hderiv,_hleft,_hright,_houter,_hinner,_hmargin,hsmooth,hrank,
    _hbot,_htop,hmid⟩:=actualRoundedCompressionSphereTarget_holds T hT v j β δ hδ hδπ
  obtain ⟨hPsmooth,hPembedding,hmarks,_hPrank⟩:=hnative a ha (hab.trans hbh)
  refine ⟨d,ε,a,b,θ,ell,hε,ha,hab,hbh,hsmooth,hrank,
    (fun h hh=>clock_local_diffeomorph hθ (hderiv h hh).ne'),?_⟩
  intro hlt
  refine ⟨hPsmooth,hPembedding,(fun q=>native_cylinder_local_diffeomorph hnative a ha (hab.trans hbh) hlt q),?_⟩
  intro q
  have hp:|CompressionSphere.sh (cylinderPoint a hlt q)|≤a := by
    rw [(hmarks q).1,abs_le]
    exact ⟨q.2.property.1.le,q.2.property.2.le⟩
  rw [hmid _ hp,(hmarks q).1,(hmarks q).2]
end Poincare4D.ActualRoundedRetainedTorus
