import CapSignClosedTarget
import CapSignClosedJets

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
open ActualIncomingNativeCutNextSpec
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Exact original-data assembly: all oriented source frames, the true native
first-jet identities, and opposite coefficients are internally produced for
one and the SAME rounded sphere. -/
theorem actualClosedCapSignTarget_holds : actualClosedCapSignTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ hδ hδπ
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,hd,_hrank,hcol,ha,hab,hbh,
    _hθ,_hell,_hpos,_hlow,_hhigh,_hclock,_hleft,_hright,_houter,_hinner,_hm,
    hs,hsi,hlo,hup,_hmid⟩:=actualRoundedCompressionSphereTarget_holds T hT v j β δ hδ hδπ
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
  have hR:0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  have hsmall:ε<1/4 := by
    norm_num [TorusNeighborhood.collarWidth] at hεR
    linarith
  have hle:S =ᶠ[𝓝 p] (fun w=>jointCap (ieMarkedChart T v hT j) d ε β (δ,w)) ∘
      CompressionSphere.capCoord := by
    have ho:IsOpen {q:CellBoundary 3 | CompressionSphere.sh q< -b} :=
      isOpen_lt original_sh_smooth.continuous continuous_const
    filter_upwards [ho.mem_nhds (by linarith : CompressionSphere.sh p< -b)] with q hq
    exact hlo q hq.le
  have hue:S =ᶠ[𝓝 (capReflect p)]
      (fun w=>jointCap (ieMarkedChart T v hT j) d ε β (2*Real.pi-δ,w)) ∘
        CompressionSphere.capCoord := by
    have ho:IsOpen {q:CellBoundary 3 | b<CompressionSphere.sh q} :=
      isOpen_lt continuous_const original_sh_smooth.continuous
    have hq:b<CompressionSphere.sh (capReflect p) := by rw [reflect_height];linarith
    filter_upwards [ho.mem_nhds hq] with q hq
    exact hup q hq.le
  have hD:=marked_joint_cap_jet (ieMarkedChart T v hT j) hR hε hεR hsmall
    (incoming_marked_chart_annulus T hT v j) β d hcol hd δ S p hle hn
  have hD':=marked_joint_cap_jet (ieMarkedChart T v hT j) hR hε hεR hsmall
    (incoming_marked_chart_annulus T hT v j) β d hcol hd (2*Real.pi-δ) S
      (capReflect p) hue (by rwa [reflect_capCoord])
  obtain ⟨u,w,u',w',ho,ho',hx,hy,hx',hy'⟩:=paired_positive_frames p (by linarith)
  have hfar:ε/2≤|‖CompressionSphere.capCoord p‖-1| := by
    rw [abs_of_nonpos (by linarith)];linarith
  have hfixed(t:ℝ):jointCap (ieMarkedChart T v hT j) d ε β (t,CompressionSphere.capCoord p)=
      d (CompressionSphere.capCoord p) :=
    jointCap_fixed (ieMarkedChart T v hT j) hε β d hcol hfar
  have himg:S (capReflect p)=S p := by
    dsimp only [S]
    rw [hup (capReflect p) (by rw [reflect_height];linarith),hlo p (by linarith),
      reflect_capCoord,hfixed,hfixed]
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

theorem closed_exact_consumer : actualClosedCapSignTarget := closedExactRaw actualClosedCapSignTarget_holds

end Poincare4D.ActualCompressionCapSign
#print axioms Poincare4D.ActualCompressionCapSign.actualClosedCapSignTarget_holds
