import NativeTwistRoomTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoom
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney SameRichCollarGenericDisk
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem lower_center_frontier : diam (1/2)∈frontier lens := by
  have hm : diam (1/2)∈lens := by norm_num [diam,lens]
  apply (mem_frontier_iff_notMem_interior hm).mpr
  intro hi
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hi)
  have hd : ((1/2:ℝ),-e/2)∈Metric.ball (diam (1/2)) e := by
    simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,diam,sub_self,abs_zero,sub_zero]
    rw [max_eq_right (abs_nonneg _),abs_div,abs_neg,abs_of_pos he]
    norm_num
    linarith
  have hx := interior_subset (hball hd)
  change _∈lens at hx
  have hx0 := hx.2.1
  dsimp at hx0
  linarith

theorem open_center_box {U : Set Plane} (hU : IsOpen U) (hp : ((0:ℝ),1/2)∈U) :
    ∃ d : ℝ, 0<d ∧ ∀ t σ, |t-1/2|<d → |σ|<d → (σ,t)∈U := by
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  refine ⟨d,hd,?_⟩
  intro t σ ht hs
  apply hball
  simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] using And.intro hs ht

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

theorem original_middle_baseline (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set Plane)
    (B : ProtectedGenericDisk W.collar F N) :
    ∃ d : ℝ, 0<d ∧ ∀ t σ, |t-1/2|<d → |σ|<d →
      lowerRibbonSource (σ,t)∈interior B.K ∧
      lowerRibbonSource (σ,t)∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width ∧
      ∃ z : NormalBall r, z.val=a.val+σ • E.edges.F.P.normal t ∧
        B.beta (planeCoordinates.symm (lowerRibbonSource (σ,t)))=(T (z,γL t)).val := by
  let P := E.edges.F.P
  let U : Set Plane := lowerRibbonSource ⁻¹' interior B.K ∩
    edgeMiddleOpen E.edges.width E.edges.F.width ∩ (normalRibbonStrip P.width : Set Plane)
  have hU : IsOpen U :=
    ((isOpen_interior.preimage lowerRibbonSource.continuous).inter (edgeMiddleOpen_isOpen _ _)).inter (normalRibbonStrip P.width).isOpen
  have hp : ((0:ℝ),1/2)∈U := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change lowerRibbonSource (0,1/2)∈interior B.K
      rw [(ribbon_sources_edge (1/2)).1]
      exact B.frontier_K lower_center_frontier
    · change (0,(1/2:ℝ))∈edgeMiddleOpen E.edges.width E.edges.F.width
      dsimp [edgeMiddleOpen,edgeRibbonDomain]
      have hw := E.edges.width_pos
      have hη := E.edges.F.width_pos
      have hs := E.edges.F.width_small
      exact ⟨⟨⟨by linarith,hw⟩,⟨by linarith,by linarith⟩⟩,⟨by linarith,by linarith⟩⟩
    · exact ⟨⟨by linarith [P.width_pos],P.width_pos⟩,trivial⟩
  obtain ⟨d,hd,hbox⟩ := open_center_box hU hp
  refine ⟨d,hd,?_⟩
  intro t σ ht hs
  have hh := hbox t σ ht hs
  have hk := hh.1.1
  have hm := hh.1.2
  have hp := hh.2
  let p : normalRibbonStrip P.width := ⟨(σ,t),hp⟩
  have hmid := W.lower_middle ⟨(σ,t),hm,rfl⟩
  simp only [Function.comp_apply,lowerRibbonSource.symm_apply_apply] at hmid
  rw [extend_open_apply (normalRibbonStrip P.width) _ _ p] at hmid
  let z := (T.symm (P.map p)).1
  have hn : z.val=a.val+σ • P.normal t := P.normal_eq p
  have hb : (T.symm (P.map p)).2=γL t := P.base_eq p
  have htube : P.map p=T (z,γL t) := by
    apply T.symm.injective
    change T.symm (P.map p)=T.symm (T (z,γL t))
    rw [T.symm_apply_apply]
    exact Prod.ext rfl hb
  refine ⟨hk,⟨(σ,t),hm,rfl⟩,z,hn,?_⟩
  exact (B.eq_open hk).trans (hmid.trans (congrArg Subtype.val htube))
end Poincare4D.ActualNativeTwistRoom
