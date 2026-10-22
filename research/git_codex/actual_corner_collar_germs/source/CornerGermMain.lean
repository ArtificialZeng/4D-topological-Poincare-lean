import CornerGermLocal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCornerCollarGerms
open ActualMatchedWhitneyCollar SmoothSignedWhitneyBoundaries PrescribedLocalCornerPatch
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality ActualMorseSphereNormalFraming
open OpenEqOnWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {gammaL gammaR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR}

theorem lower_zero_germ (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : 0<t) (hs : t<E.edges.F.width/8) :
    (fun z=>W.collar.map (lowerRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)]
      joinExtension E.edges.F.zeroLower (A.arcs.leftExtension 0) := by
  have hpoint := (actual_zero_source_points E ht hs).1
  have hpatch : ∀ᶠz:Plane in 𝓝 (0,t),lowerRibbonSource z∈zeroPatch E.edges.F.width :=
    lowerRibbonSource.continuous.continuousAt.eventually
      ((corner_patches_open E.edges.F.width_small).1.mem_nhds hpoint)
  have htime : cornerTime false t∈Ioo (-E.edges.F.width) E.edges.F.width := by
    change t∈Ioo (-E.edges.F.width) E.edges.F.width
    constructor <;> linarith [E.edges.F.width_pos]
  have hstrict : cornerTime false t<E.edges.F.width/4 := by
    change t<E.edges.F.width/4
    linarith [E.edges.F.width_pos]
  have hj := actual_join_corner_germ E.edges.F.zeroLower (A.arcs.leftExtension 0) htime hstrict
  have hp := lower_zero_source_germ E.edges.F.width_pos E.edges.F.width_small ht hs
  filter_upwards [hpatch,hj,hp] with z hz hjoin hpre
  exact (W.zero hz).trans ((congrArg E.edges.F.C₀.map hpre).trans hjoin.symm)

theorem upper_zero_germ (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : 0<t) (hs : t<E.edges.F.width/8) :
    (fun z=>W.collar.map (upperRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)]
      joinExtension E.edges.F.zeroUpper (A.arcs.leftExtension 0) := by
  have hpoint := (actual_zero_source_points E ht hs).2.1
  have hpatch : ∀ᶠz:Plane in 𝓝 (0,t),upperRibbonSource z∈zeroPatch E.edges.F.width :=
    upperRibbonSource.continuous.continuousAt.eventually
      ((corner_patches_open E.edges.F.width_small).1.mem_nhds hpoint)
  have htime : cornerTime false t∈Ioo (-E.edges.F.width) E.edges.F.width := by
    change t∈Ioo (-E.edges.F.width) E.edges.F.width
    constructor <;> linarith [E.edges.F.width_pos]
  have hstrict : cornerTime false t<E.edges.F.width/4 := by
    change t<E.edges.F.width/4
    linarith [E.edges.F.width_pos]
  have hj := actual_join_corner_germ E.edges.F.zeroUpper (A.arcs.leftExtension 0) htime hstrict
  have hp := upper_zero_source_germ E.edges.F.width_pos E.edges.F.width_small ht hs
  filter_upwards [hpatch,hj,hp] with z hz hjoin hpre
  exact (W.zero hz).trans ((congrArg E.edges.F.C₀.map hpre).trans hjoin.symm)

theorem lower_one_germ (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : 0<1-t) (hs : 1-t<E.edges.F.width/8) :
    (fun z=>W.collar.map (lowerRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)]
      joinExtension E.edges.F.oneLower (A.arcs.leftExtension 0) := by
  have hpoint := (actual_one_source_points E ht hs).1
  have hpatch : ∀ᶠz:Plane in 𝓝 (0,t),lowerRibbonSource z∈onePatch E.edges.F.width :=
    lowerRibbonSource.continuous.continuousAt.eventually
      ((corner_patches_open E.edges.F.width_small).2.mem_nhds hpoint)
  have htime : cornerTime true t∈Ioo (-E.edges.F.width) E.edges.F.width := by
    change 1-t∈Ioo (-E.edges.F.width) E.edges.F.width
    constructor <;> linarith [E.edges.F.width_pos]
  have hstrict : cornerTime true t<E.edges.F.width/4 := by
    change 1-t<E.edges.F.width/4
    linarith [E.edges.F.width_pos]
  have hj := actual_join_corner_germ E.edges.F.oneLower (A.arcs.leftExtension 0) htime hstrict
  have hp := lower_one_source_germ E.edges.F.width_pos E.edges.F.width_small ht hs
  filter_upwards [hpatch,hj,hp] with z hz hjoin hpre
  exact (W.one hz).trans ((congrArg E.edges.F.C₁.map hpre).trans hjoin.symm)

theorem upper_one_germ (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : 0<1-t) (hs : 1-t<E.edges.F.width/8) :
    (fun z=>W.collar.map (upperRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)]
      joinExtension E.edges.F.oneUpper (A.arcs.leftExtension 0) := by
  have hpoint := (actual_one_source_points E ht hs).2.1
  have hpatch : ∀ᶠz:Plane in 𝓝 (0,t),upperRibbonSource z∈onePatch E.edges.F.width :=
    upperRibbonSource.continuous.continuousAt.eventually
      ((corner_patches_open E.edges.F.width_small).2.mem_nhds hpoint)
  have htime : cornerTime true t∈Ioo (-E.edges.F.width) E.edges.F.width := by
    change 1-t∈Ioo (-E.edges.F.width) E.edges.F.width
    constructor <;> linarith [E.edges.F.width_pos]
  have hstrict : cornerTime true t<E.edges.F.width/4 := by
    change 1-t<E.edges.F.width/4
    linarith [E.edges.F.width_pos]
  have hj := actual_join_corner_germ E.edges.F.oneUpper (A.arcs.leftExtension 0) htime hstrict
  have hp := upper_one_source_germ E.edges.F.width_pos E.edges.F.width_small ht hs
  filter_upwards [hpatch,hj,hp] with z hz hjoin hpre
  exact (W.one hz).trans ((congrArg E.edges.F.C₁.map hpre).trans hjoin.symm)

theorem actualCornerCollarGermsTarget_holds : actualCornerCollarGermsTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W
  exact ⟨lower_zero_germ W,lower_one_germ W,upper_zero_germ W,upper_one_germ W⟩

#print axioms lower_zero_germ
#print axioms lower_one_germ
#print axioms upper_zero_germ
#print axioms upper_one_germ
#print axioms actualCornerCollarGermsTarget_holds
end Poincare4D.ActualCornerCollarGerms
