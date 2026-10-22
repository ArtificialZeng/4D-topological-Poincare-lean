import RetainedCylinderRange

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRetainedTorusMeeting
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedRetainedTorus
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- The original torus/surface complementarity transfers through two ACTUAL
surjective source derivatives and an entire open-cylinder equation. No cap
avoidance, global unique hit, or orientation-preserving parameter is assumed. -/
theorem originalRetainedTorusMeetingTarget_holds : originalRetainedTorusMeetingTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ hδ hδπ
  obtain ⟨d,ε,a,b,θ,ell,hε,_hεR,_hd,_hdRank,_hcol,ha,hab,hbh,hθ,_hl,_hpos,
    _hlow,_hhigh,hderiv,hleft,hright,_houter,_hinner,_hmargin,hsmooth,hrank,
    _hbot,_htop,hmid⟩:=actualRoundedCompressionSphereTarget_holds T hT v j β δ hδ hδπ
  let σ:=roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
  let P:=cylinderPoint a (by linarith)
  let R:=torusParameter β θ a
  obtain ⟨_hPsmooth,_hPembedding,hmarks,_hPrank⟩:=
    ActualRetainedCylinderGeometry.nativeRetainedCylinderTarget_holds a ha (hab.trans hbh)
  have heq:∀q:Circle × heightWindow a,σ (P q)=originalTorusMap T hT v j (R q) := by
    intro q
    have hp:|CompressionSphere.sh (P q)|≤a := by
      rw [(hmarks q).1,abs_le]
      exact ⟨q.2.property.1.le,q.2.property.2.le⟩
    change roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell (P q)=_
    rw [hmid _ hp,(hmarks q).1,(hmarks q).2]
    rfl
  refine ⟨d,ε,a,b,θ,ell,hε,ha,hab,hbh,hsmooth,hrank,?_⟩
  intro u t ht0 ht1
  obtain ⟨h,hh,hunique⟩:=unique_trimmed_height hθ ha hab hderiv hleft hright ht0 ht1
  let q:Circle × heightWindow a:=(u,⟨h,abs_lt.mp hh.1⟩)
  let p:=P q
  have hsh:CompressionSphere.sh p=h:=(hmarks q).1
  have hdir:CompressionSphere.cylDir p=u:=(hmarks q).2
  have hR:R q=(u,β*Circle.exp t) := by
    change (u,β*Circle.exp (θ h))=(u,β*Circle.exp t)
    rw [hh.2]
  have hpoint:σ p=originalTorusMap T hT v j (u,β*Circle.exp t) := (heq q).trans (congrArg _ hR)
  have hplane:=cylinder_derivative_range σ (originalTorusMap T hT v j)
    hsmooth (originalTorusMap_smooth T hT v j) a ha (hab.trans hbh) (by linarith)
    β θ hθ heq q (hderiv h (hh.1.trans hab)).ne'
  change LinearMap.range (mfderiv sphereModel JFour σ p).toLinearMap=
    LinearMap.range (mfderiv (circleModel.prod circleModel) JFour (originalTorusMap T hT v j)
      (R q)).toLinearMap at hplane
  rw [hR] at hplane
  refine ⟨p,by rw [hsh];exact hh.1,hdir,by rw [hsh];exact hh.2,hpoint,?_,?_⟩
  · intro p' hp' hd' ht'
    have he:CompressionSphere.sh p'=h:=hunique _ ⟨hp',ht'⟩
    exact spherePoint_eq_of_height_dir (hp'.trans (hab.trans hbh))
      ((show |CompressionSphere.sh p|<a by rw [hsh];exact hh.1).trans (hab.trans hbh))
      (hd'.trans hdir.symm) (he.trans hsh.symm)
  · intro Y _ _ f s _hf hmeet hcompl
    refine ⟨hpoint.trans hmeet,?_⟩
    change IsCompl (LinearMap.range (mfderiv sphereModel JFour σ p).toLinearMap) _
    rw [hplane]
    exact hcompl
end Poincare4D.ActualRetainedTorusMeeting
#print axioms Poincare4D.ActualRetainedTorusMeeting.originalRetainedTorusMeetingTarget_holds
