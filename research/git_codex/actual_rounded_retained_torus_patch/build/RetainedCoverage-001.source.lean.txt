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

/-- The original closed cylinder's existing injectivity theorem already
identifies points with the same height and direction. No old phase is selected. -/
theorem spherePoint_eq_of_height_dir {p q:CellBoundary 3}
    (hp:|CompressionSphere.sh p|<1/2) (hq:|CompressionSphere.sh q|<1/2)
    (hd:CompressionSphere.cylDir p=CompressionSphere.cylDir q)
    (hh:CompressionSphere.sh p=CompressionSphere.sh q) : p=q := by
  apply CompressionSphere.cylinder_injective (1:Circle) hp hq hd
  unfold CompressionSphere.cylPhase
  rw [hh]

/-- NEW clock coverage and source uniqueness, using the actual retained native
cylinder's markings. The source interval is strictly inside the new central band. -/
theorem unique_trimmed_spherePoint {θ:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ) {δ a b t:ℝ}
    (ha:0<a) (hab:a<b) (hbh:b<1/2)
    (hderiv:∀ h,|h|<b → 0<deriv θ h)
    (hleft:θ (-a)<2*δ) (hright:2*Real.pi-2*δ<θ a)
    (hmarks:∀ q:Circle × heightWindow a,
      CompressionSphere.sh (cylinderPoint a (by linarith) q)=q.2.val ∧
      CompressionSphere.cylDir (cylinderPoint a (by linarith) q)=q.1)
    (u:Circle) (ht0:2*δ<t) (ht1:t<2*Real.pi-2*δ) :
    ∃! p:CellBoundary 3,|CompressionSphere.sh p|<a ∧
      CompressionSphere.cylDir p=u ∧ θ (CompressionSphere.sh p)=t := by
  obtain ⟨h,hh,hunique⟩:=unique_trimmed_height hθ ha hab hderiv hleft hright ht0 ht1
  let q:Circle × heightWindow a:=(u,⟨h,abs_lt.mp hh.1⟩)
  let p:=cylinderPoint a (by linarith) q
  have hsh:CompressionSphere.sh p=h:=(hmarks q).1
  have hdir:CompressionSphere.cylDir p=u:=(hmarks q).2
  refine ⟨p,⟨by rw [hsh];exact hh.1,hdir,by rw [hsh];exact hh.2⟩,?_⟩
  intro p' hp'
  have he:CompressionSphere.sh p'=h:=hunique _ ⟨hp'.1,hp'.2.2⟩
  exact spherePoint_eq_of_height_dir (hp'.1.trans (hab.trans hbh))
    ((show |CompressionSphere.sh p|<a by rw [hsh];exact hh.1).trans (hab.trans hbh))
    (hp'.2.1.trans hdir.symm) (he.trans hsh.symm)

/-- Intermediate assembly from the independently proved pure source-cylinder
geometry. Final Main must DISCHARGE it with its real producer, not expose this
successful geometry as an original-data premise. -/
theorem originalRetainedTorus_from_native_cylinder (hnative:nativeRetainedCylinderTarget) :
    originalRetainedTorusTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ hδ hδπ
  obtain ⟨d,ε,a,b,θ,ell,hε,_hεR,_hd,_hrank,_hcol,ha,hab,hbh,hθ,_hl,_hpos,
    _hlow,_hhigh,hderiv,hleft,hright,_houter,_hinner,_hmargin,hsmooth,hrank,
    _hbot,_htop,hmid⟩:=actualRoundedCompressionSphereTarget_holds T hT v j β δ hδ hδπ
  obtain ⟨_hPsmooth,_hPembedding,hmarks,_hPrank⟩:=hnative a ha (hab.trans hbh)
  refine ⟨d,ε,a,b,θ,ell,hε,ha,hab,hbh,hθ,hderiv,
    (fun h hh=>clock_local_diffeomorph hθ (hderiv h hh).ne'),hsmooth,hrank,?_⟩
  intro u t ht0 ht1
  obtain ⟨p,hp,hunique⟩:=unique_trimmed_spherePoint hθ ha hab hbh hderiv hleft hright hmarks u ht0 ht1
  refine ⟨p,⟨hp.1,hp.2.1,hp.2.2,?_⟩,?_⟩
  · rw [hmid p hp.1.le,hp.2.1,hp.2.2]
  · intro q hq
    exact hunique q ⟨hq.1,hq.2.1,hq.2.2.1⟩
end Poincare4D.ActualRoundedRetainedTorus
