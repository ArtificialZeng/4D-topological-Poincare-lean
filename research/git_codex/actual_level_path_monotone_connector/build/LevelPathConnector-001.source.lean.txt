import LevelPathArc

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.LevelPathConnector
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
open RegularLevelSmoothTransport LevelPathTargets LevelPathArc
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Actual construction from the ordinary level path, with a strictly
positive closed endpoint margin chosen inside the original regular band. -/
theorem derive_connector (D₀ : OriginalMorseData U g f₀ f₁)
    {l h a b c : ℝ} (B : SmoothRegularFlow U g l h)
    (hla : l<a) (hab : a<b) (hbh : b<h) (hc : c∈Icc l h)
    {alpha : ℝ→CappedCylinder (U:Set P)} {x0 x1 : CappedCylinder (U:Set P)}
    (hp : LevelPath g c alpha x0 x1) :
    ∃ delta : ℝ,DerivedConnector B a b c delta alpha x0 x1 := by
  let delta := min (a-l) (h-b)/2
  have hd : 0<delta := half_pos (lt_min (sub_pos.mpr hla) (sub_pos.mpr hbh))
  have hda : delta≤(a-l)/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hdb : delta≤(h-b)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hsub : Icc (a-delta) (b+delta)⊆Ioo l h := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hs := curve_smooth (a:=a) (b:=b) (c:=c) B hp.smooth
  have hh : ∀t∈Ioo l h,g (connectorCurve B a b c alpha t)=t :=
    fun t ht=>curve_height B hc hp.level ⟨ht.1.le,ht.2.le⟩
  have he0 : ∀t<a+plateauWidth a b,
      connectorCurve B a b c alpha t=B.flow x0 (c-t) := by
    intro t ht
    simp only [connectorCurve,step_zero hab ht,hp.start]
  have he1 : ∀t>b-plateauWidth a b,
      connectorCurve B a b c alpha t=B.flow x1 (c-t) := by
    intro t ht
    simp only [connectorCurve,step_one hab ht,hp.finish]
  refine ⟨delta,{
    width := by dsimp [plateauWidth];linarith
    short := by dsimp [plateauWidth];linarith
    stepSmooth := step_smooth a b
    stepRange := step_range a b
    stepZero := fun t ht=>step_zero hab ht
    stepOne := fun t ht=>step_one hab ht
    smooth := hs
    arc := {
      ordered := hab
      margin := hd
      smoothNear := ⟨univ,isOpen_univ,subset_univ _,hs.contMDiffOn⟩
      inside := fun t ht=>curve_inside B hc hp (hsub ht)
      height := fun t ht=>hh t (hsub ht) }
    height := hh
    inside := fun t ht=>curve_inside B hc hp ht
    injective := ?_
    unit := fun t ht=>unit_of_height D₀ hs hh ht
    rankOne := fun t ht=>rank_of_unit (unit_of_height D₀ hs hh ht)
    endpoint0 := he0
    endpoint1 := he1
    velocity0 := ?_
    velocity1 := ?_ }⟩
  · intro s hs t ht he
    calc
      s=g (connectorCurve B a b c alpha s) := (hh s hs).symm
      _=g (connectorCurve B a b c alpha t) := congrArg g he
      _=t := hh t ht
  · intro t ht
    apply plateau_velocity B
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    exact he0 s hs
  · intro t ht
    apply plateau_velocity B
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact he1 s hs

theorem actualLevelPathConnectorTarget_holds :
    actualLevelPathConnectorTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ l h a b c R B hla hab hbh hc alpha x0 x1 hp
  exact derive_connector D₀ B.dynamics hla hab hbh hc hp

#print axioms actualLevelPathConnectorTarget_holds
end Poincare4D.LevelPathConnector
