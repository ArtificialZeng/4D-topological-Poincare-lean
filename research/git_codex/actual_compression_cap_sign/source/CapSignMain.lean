import CapSignGerms

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualCompressionCapSign
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionHemisphereRank
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Exact original-data assembly: all oriented source frames, the true native
first-jet identities, and opposite coefficients are internally produced for
one and the SAME rounded sphere. -/
theorem actualOpenCapSignTarget_holds : actualOpenCapSignTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ hδ hδπ
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,hd,_hrank,_hcol,ha,hab,hbh,hs,hsi,
    _hlne,_hune,_hiff,hpair⟩:=actualCapPairingTarget_holds.2.2 T hT v j β δ hδ hδπ
  have hε2:ε<2 := by
    norm_num [TorusNeighborhood.collarWidth] at hεR
    linarith
  have hne:∃ p:CellBoundary 3, CompressionSphere.sh p< -1/2 ∧
      ‖CompressionSphere.capCoord p‖<1-ε/2 := by
    refine ⟨lowerPole,?_,?_⟩
    · norm_num [lowerPole,CompressionSphere.sh]
    · change ‖(2/Real.sqrt 3:ℝ) • (0:ℂ)‖<1-ε/2
      rw [smul_zero,norm_zero]
      linarith
  refine ⟨d,ε,a,b,θ,ell,hε,hεR,ha,hab,hbh,hs,hsi,hne,?_⟩
  intro p hp hn
  let S:=roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
  have hfact:∀ q, q∈lowerCore ε ∪ upperCore ε → S q=d (CompressionSphere.capCoord q) :=
    fun q hq=>(hpair q hq).2.2.1
  have hrp:1/2<CompressionSphere.sh (capReflect p) := by
    rw [reflect_height]; linarith
  have hrn:‖CompressionSphere.capCoord (capReflect p)‖<1-ε/2 := by
    rwa [reflect_capCoord]
  have hD:=cap_germ_derivative S d hd p (cap_germ S d ε hfact p ⟨Or.inl hp,hn⟩)
  have hD':=cap_germ_derivative S d hd (capReflect p)
    (cap_germ S d ε hfact (capReflect p) ⟨Or.inr hrp,hrn⟩)
  obtain ⟨u,w,u',w',ho,ho',hx,hy,hx',hy'⟩:=paired_positive_frames p (by linarith)
  have himg:S (capReflect p)=S p := by
    have h:=hpair p (Or.inl ⟨hp.le,hn.le⟩)
    exact h.2.2.2.trans h.2.2.1.symm
  have hL : @Eq (ℂ→L[ℝ]E4)
      (mfderiv IPlane JFour d (CompressionSphere.capCoord (capReflect p)))
      (mfderiv IPlane JFour d (CompressionSphere.capCoord p)) :=
    mfderiv_congr_point (reflect_capCoord p)
  have ex:=congrArg (fun L:E2→L[ℝ]E4=>L u) hD
  have ey:=congrArg (fun L:E2→L[ℝ]E4=>L w) hD
  have ex':=congrArg (fun L:E2→L[ℝ]E4=>L u') hD'
  have ey':=congrArg (fun L:E2→L[ℝ]E4=>L w') hD'
  change mfderiv 𝓘(ℝ,E2) JFour S p u=
    mfderiv IPlane JFour d (CompressionSphere.capCoord p)
      (mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p u) at ex
  change mfderiv 𝓘(ℝ,E2) JFour S p w=
    mfderiv IPlane JFour d (CompressionSphere.capCoord p)
      (mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p w) at ey
  change mfderiv 𝓘(ℝ,E2) JFour S (capReflect p) u'=
    mfderiv IPlane JFour d (CompressionSphere.capCoord (capReflect p))
      (mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord (capReflect p) u') at ex'
  change mfderiv 𝓘(ℝ,E2) JFour S (capReflect p) w'=
    mfderiv IPlane JFour d (CompressionSphere.capCoord (capReflect p))
      (mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord (capReflect p) w') at ey'
  rw [hx] at ex
  rw [hy] at ey
  rw [hx'] at ex'
  rw [hy'] at ey'
  have h₀:mfderiv 𝓘(ℝ,E2) JFour S (capReflect p) u'=
      mfderiv 𝓘(ℝ,E2) JFour S p u :=
    ex'.trans ((congrArg (fun L:ℂ→L[ℝ]E4=>L ((2/Real.sqrt 3:ℝ) • (1:ℂ))) hL).trans ex.symm)
  have h₁:mfderiv 𝓘(ℝ,E2) JFour S (capReflect p) w'=
      -(mfderiv 𝓘(ℝ,E2) JFour S p w) := by
    have he:=congrArg (fun L:ℂ→L[ℝ]E4=>L ((2/Real.sqrt 3:ℝ) • Complex.I)) hL
    rw [map_neg] at ey
    exact (ey'.trans he).trans (by rw [ey,neg_neg]; rfl)
  exact ⟨u,w,u',w',ho,ho',himg,h₀,h₁,
    fun B=>opposite_frame_coefficients _ _ u w u' w' h₀ h₁ B⟩

theorem exact_consumer : actualOpenCapSignTarget := exactRaw actualOpenCapSignTarget_holds

end Poincare4D.ActualCompressionCapSign
#print axioms Poincare4D.ActualCompressionCapSign.actualOpenCapSignTarget_holds
