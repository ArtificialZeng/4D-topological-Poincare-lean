import WholeImageTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualCompressionWholeImage
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionHemisphereRank ActualCompressionCapSign
open ActualIncomingNativeCutNextSpec
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Same-witness version of the c1cf21e2d proof: consumes actual cap jets and
frames, with the ORIGINAL rounded sphere and markings fixed before invocation.
The final raw theorem below constructs every one of these premises. -/
theorem signed_pair_from_original_markings
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1) :
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ ε b : ℝ)
    (d : ℂ→ieSet T v) (θ ell : ℝ→ℝ)
    (_hε : 0<ε) (_hεR : ε<TorusNeighborhood.collarWidth/2)
    (_hd : ContMDiff IPlane JFour ∞ d)
    (_hcol : ∀ z : ℂ, |‖z‖-1|<ε → d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)))
    (_hbh : b<1/2)
    (_hlo : ∀ p : CellBoundary 3, CompressionSphere.sh p≤-b →
      roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
        jointCap (ieMarkedChart T v hT j) d ε β (δ,CompressionSphere.capCoord p))
    (_hup : ∀ p : CellBoundary 3, b≤CompressionSphere.sh p →
      roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
        jointCap (ieMarkedChart T v hT j) d ε β (2*Real.pi-δ,CompressionSphere.capCoord p))
    (p : CellBoundary 3) (_hp : CompressionSphere.sh p≤-1/2)
    (_hn : ‖CompressionSphere.capCoord p‖≤1-ε/2),
    SignedPair (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p := by
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ ε b d θ ell hε hεR hd hcol hbh hlo hup p hp hn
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

end Poincare4D.ActualCompressionWholeImage
