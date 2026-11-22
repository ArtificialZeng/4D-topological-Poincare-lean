import B2CProductDynamicsDataR3b
import B2CProductFieldShapeR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

private theorem product_strip_transport {B : B2CProductBornStateR3b}
    {crit : Finset ProductNativeR3b} (he : crit = B.critPair)
    (D : GradientLikeStrip fiveModel B.T.val.f productBirthOuterA productBirthOuterB crit)
    (F : RelativeGradientFlow D)
    (hD : ∀ y ∈ B.box, B2CBirthVelocityR3b B.r y (B.readV y (D.V (B.e5 y)))) :
    Nonempty (B2CProductCubicStripR3b B) := by
  subst crit
  exact ⟨⟨D,F,hD⟩⟩

theorem exists_cubic_product_stripR3b (B : B2CProductBornStateR3b) :
    Nonempty (B2CProductCubicStripR3b B) := by
  obtain ⟨P⟩ := exists_aligned_birth_chartR3b B false
  obtain ⟨Q⟩ := exists_aligned_birth_chartR3b B true
  obtain ⟨G,hcrit,hchart⟩ := B.chart_backgroundR3b P Q
  obtain ⟨V,hV⟩ := B2CProductBornStateR3b.cubic_backgroundR3b (B := B) G
  let H : NativeChartBackground productCapR2 B.T.val.f productBirthOuterA productBirthOuterB :=
    {G with background := V}
  obtain ⟨D,_,htan,_,hD⟩ := b2c_relative_gradient_strip_formulaR3b B.T.val.smooth H
  obtain ⟨F⟩ := exists_relative_gradient_flow D htan
  refine product_strip_transport (B := B) hcrit D F ?_
  intro y hy
  let x := B.e5 y
  let chart := G.chart
  let Vr := toFiveField V.V
  change B2CBirthVelocityR3b B.r y (B.readV y (D.V x))
  rw [hD]
  change B2CBirthVelocityR3b B.r y (B.readV y (glued chart Vr x))
  have hModel (q : {z // z ∈ G.crit}) (hne : bumpFun chart q x ≠ 0) :
      B2CBirthVelocityR3b B.r y (B.readV y (modelPart chart q x)) := by
    obtain ⟨z,hz⟩ := q
    have hz' : z = B.p ∨ z = B.q := by
      rw [hcrit] at hz
      exact (mem_b2cPairFinsetR3b (P := Sphere4) (U := productCapR2)).mp hz
    rcases hz' with rfl | rfl
    · have he : chart B.p hz = P.d := (hchart _ _).trans (B.alignedCharts_p P Q _)
      change (chart B.p hz).pushFun (chart B.p hz).bumpY x ≠ 0 at hne
      change B2CBirthVelocityR3b B.r y
        (B.readV y ((chart B.p hz).push (chart B.p hz).modelY x))
      rw [he] at hne ⊢
      exact B.aligned_model_velocity P hy hne
    · have he : chart B.q hz = Q.d := (hchart _ _).trans (B.alignedCharts_q P Q _)
      change (chart B.q hz).pushFun (chart B.q hz).bumpY x ≠ 0 at hne
      change B2CBirthVelocityR3b B.r y
        (B.readV y ((chart B.q hz).push (chart B.q hz).modelY x))
      rw [he] at hne ⊢
      exact B.aligned_model_velocity Q hy hne
  have hBackground (hn : x ∉ normalSmallBalls chart) :
      B2CBirthVelocityR3b B.r y (B.readV y (Vr x)) := by
    apply B.background_velocity hy V.V _ (hV y hy hn)
    intro hc
    have hk := (G.critical x).mpr ⟨B.born_points_in_band hy,hc⟩
    apply hn
    apply mem_iUnion.mpr
    exact ⟨⟨x,hk⟩,0,by simpa only [mem_ofPred_eq,morseNorm_zero] using (chart x hk).hr₀,
      (chart x hk).hχ0⟩
  by_cases hSmall : x ∈ normalSmallBalls chart
  · obtain ⟨q,z,hz,hzx⟩ := mem_iUnion.mp hSmall
    have hOne : bumpFun chart q x = 1 := by
      rw [← hzx]
      exact (chart q.1 q.2).pushFun_bumpY_chart_eq_one
        (by have h := G.radius q.1 q.2; have h' := (chart q.1 q.2).hr₀; simp only [mem_ofPred_eq] at hz; linarith)
    have hne : bumpFun chart q x ≠ 0 := by rw [hOne]; exact one_ne_zero
    unfold glued
    rw [sum_eq_single_of_unique G.disjoint hne _ (fun i hi => by rw [hi,zero_smul]),
      sum_eq_single_of_unique G.disjoint hne _ (fun _ hi => hi),hOne,one_smul,
      sub_self,zero_smul,add_zero]
    exact hModel q hne
  · by_cases hSome : ∃ q, bumpFun chart q x ≠ 0
    · obtain ⟨q,hne⟩ := hSome
      unfold glued
      rw [sum_eq_single_of_unique G.disjoint hne _ (fun i hi => by rw [hi,zero_smul]),
        sum_eq_single_of_unique G.disjoint hne _ (fun _ hi => hi),map_add,map_smul,map_smul]
      exact (hModel q hne).blend (hBackground hSmall)
        ⟨(chart q.1 q.2).pushFun_bumpY_nonneg x,(chart q.1 q.2).pushFun_bumpY_le_one x⟩
    · push Not at hSome
      unfold glued
      simp only [hSome,zero_smul,Finset.sum_const_zero,sub_zero,one_smul,zero_add]
      exact hBackground hSmall

end Poincare4D.B2S
