import ControlledRounding

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualCompressionWholeImage
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Semantic diagnostic: the historical single-real-phase formula factors
through the contractible space R x C. This is a genuine null homotopy, not a
claim that the intended torus-surgery sphere should be null homotopic. -/
theorem single_phase_rounded_nullhomotopic
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (d : ℂ→X) (ε : ℝ) (β : Circle) (θ ell : ℝ→ℝ)
    (hJ : Continuous (jointCap c d ε β)) (hθ : Continuous θ) (hell : Continuous ell) :
    ∃ hS : Continuous (roundedCompressionMap c d ε β θ ell),
      ContinuousMap.Homotopic ⟨roundedCompressionMap c d ε β θ ell,hS⟩
        (ContinuousMap.const _ (jointCap c d ε β (0,0))) := by
  let φ : CellBoundary 3→ℝ × ℂ:=fun p=>
    (θ (CompressionSphere.sh p),ell (CompressionSphere.sh p) • CompressionSphere.sxy p)
  have hφ : Continuous φ :=
    (hθ.comp compression_sh_smooth.continuous).prodMk
      ((hell.comp compression_sh_smooth.continuous).smul compression_sxy_smooth.continuous)
  refine ⟨hJ.comp hφ,⟨?_⟩⟩
  refine {toFun:=fun p=>jointCap c d ε β ((1-(p.1:ℝ)) • φ p.2)
          continuous_toFun:=?_
          map_zero_left:=?_
          map_one_left:=?_}
  · exact hJ.comp ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).smul (hφ.comp continuous_snd))
  · intro p
    change jointCap c d ε β ((1-(0:ℝ)) • φ p)=jointCap c d ε β (φ p)
    simp only [sub_zero,one_smul]
  · intro p
    change jointCap c d ε β ((1-(1:ℝ)) • φ p)=jointCap c d ε β (0,0)
    simp only [sub_self,zero_smul]
    rfl

/-- The original-data producer actually supplies every premise of the null
homotopy diagnostic, while still supplying its claimed native immersion.
Thus compilation of that immersion does not certify the desired dual class. -/
theorem original_single_phase_producer_is_nullhomotopic :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ : ℝ), 0<δ → δ<Real.pi →
      ∃ (d : ℂ→ieSet T v) (ε a b : ℝ) (θ ell : ℝ→ℝ),
        0<ε ∧ 0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p,Injective (mfderiv 𝓘(ℝ,E2) JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        ∃ hS : Continuous (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell),
          ContinuousMap.Homotopic
            ⟨roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell,hS⟩
            (ContinuousMap.const _ (d 0)) := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ hδ hδπ
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,_hερ,hd,_hdrank,hcol,ha,hab,hbh,hθ,hell,
    _hpos,_hlow,_hhigh,_hclock,_hleft,_hright,_houter,_hinner,_hm,hs,hsi,_hlo,_hup,_hmid⟩:=
    controlledRoundedTarget_holds T hT v j β δ 1 hδ hδπ zero_lt_one
  have hR : 0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  have hsmall : ε<1/4 := by
    norm_num [TorusNeighborhood.collarWidth] at hεR
    linarith
  have hJ:=jointCap_smooth (ieMarkedChart T v hT j) hR hε hεR hsmall
    (ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j) β d hcol hd
  obtain ⟨hS,hnull⟩:=single_phase_rounded_nullhomotopic (ieMarkedChart T v hT j)
    d ε β θ ell hJ.continuous hθ.continuous hell.continuous
  rw [jointCap_initial (ieMarkedChart T v hT j) β d hcol] at hnull
  exact ⟨d,ε,a,b,θ,ell,hε,ha,hab,hbh,hs,hsi,hS,hnull⟩

end Poincare4D.ActualCompressionWholeImage
#print axioms Poincare4D.ActualCompressionWholeImage.single_phase_rounded_nullhomotopic
#print axioms Poincare4D.ActualCompressionWholeImage.original_single_phase_producer_is_nullhomotopic
