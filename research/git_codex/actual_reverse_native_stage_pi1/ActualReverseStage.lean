import ConnectedDeepStage
import ProperRelativeAllCellAttachment

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.ActualReverseNativeStagePi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open NativeComparisonTransport CountableMorseSupplier ActualNativeHighHandlePi1
open HCAllStrataCriticalValueContract ActualNativeStageInclusionPi1
open OriginalCountableMorseDecomposition ActualIsolatedCriticalValueGap
open ProperNativeCriticalAttachment

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)
  {q:CappedCylinder (U:Set P)} {a b:ℝ} (S : ReverseSingletonWindow R q a b)

/-- Actual reverse native crossing. The proper-only attachment of -g and
positive-g superlevel SDR are BOTH internally supplied. Every original
physical cell is actually eliminated before using the native high handle.
The conclusion is the LITERAL negative-sublevel inclusion, at EVERY incoming
basepoint; incoming PC is explicit and outgoing PC is proved. -/
theorem exists_reverse_stage_connected_inclusion_pi1 (η:ℝ) (hη:0<η) :
    ∃ρ:ℝ,0<ρ ∧ ρ≤η ∧ ∃A:JointRoundings S.family (-R.function q) ρ,
      ∀hPC:PathConnectedSpace A.cut.lowerSet,
        let _:=hPC
        PathConnectedSpace (SublevelSpace (fun x=>-R.function x) (-R.function q+A.b/4)) ∧
        ∀x:A.cut.lowerSet,Bijective (FundamentalGroup.map (actualStageInclusion A) x) := by
  let c:ℝ:= -R.function q
  let u:ℝ:= -S.window.upper
  let v:ℝ:= -S.window.lower
  have hpopen:c∈Ioo u v:=by simpa only [S.point_eq] using S.interior
  let ε:ℝ:=min η (min (c-u) (v-c)/2)
  have hε:0<ε:=lt_min hη (half_pos (lt_min (sub_pos.mpr hpopen.1) (sub_pos.mpr hpopen.2)))
  have hεη:ε≤η:=min_le_left _ _
  have hεu:ε≤(c-u)/2:=(min_le_right _ _).trans (by gcongr;exact min_le_left _ _)
  have hc:c∈allCriticalValues S.family:=by
    apply (exact_membership_checkpoint S.family c).mpr
    refine Or.inl ⟨S.point.val,S.point.property.1,S.point.property.2,?_⟩
    rw [S.point_eq]
  obtain ⟨ρ,hρ,hρε,A,_E,e,_hevalue,hefix,_⟩:=
    exists_proper_relative_all_cell_attachment S.family S.ends_regular c hc ε hε
      R.data.smooth.neg (original_negative_function_proper R.data)
      (fun x=>congrArg Neg.neg (congrFun (original_bottom_restriction_eq R.data) x))
      (fun x=>congrArg Neg.neg (congrFun (original_top_restriction_eq R.data) x))
  let p:InteriorAt (g:=fun x=>-R.function x) (u:=u) (v:=v) c:=
    ⟨S.point,by change -R.function S.point.val=c;rw [S.point_eq]⟩
  have hset:=original_all_cell_union_eq_native A.cut p S.only_critical S.bottom_regular S.top_regular
  let eN:nativeCellUnion A.cut p≃ₜSublevelSpace (fun x=>-R.function x) (c+A.b/4):=
    (Homeomorph.setCongr hset).symm.trans e
  have hfixN (z:nativeCellUnion A.cut p) (hz:-R.function z.val≤c-A.b):(eN z).val=z.val:=
    hefix ((Homeomorph.setCongr hset).symm z) hz
  have hupper:R.function q+A.b<S.window.upper:=by
    have hb:=A.small
    dsimp [c,u] at hεu
    linarith
  obtain ⟨H⟩:=exists_reverse_regular_deep_retraction R S A hupper
  refine ⟨ρ,hρ,hρε.trans hεη,A,?_⟩
  intro hPC
  let _:=hPC
  exact connected_stage_pi1_of_deep_retraction R.data.smooth.neg.continuous A p
    S.high_index H eN hfixN

end Poincare4D.ActualReverseNativeStagePi1
