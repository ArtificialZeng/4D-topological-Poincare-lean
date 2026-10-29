import OriginalMarkedBoundaryTarget
import MarkedBoundaryFrameMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Set Function Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualOriginalSameCapCanonicalRealization

/-- Only actual cap collar fields and the proved original marked-chart source
are used. All later ledger data, including selected normalized G', is transported unchanged. -/
theorem originalSameCapMarkedBoundaryFromReadyTarget_holds :
    originalSameCapMarkedBoundaryFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  unfold OriginalSameCapCanonicalReady at hReady
  unfold OriginalSameCapMarkedBoundaryReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hRest⟩
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  have hsource : ∀ u : Circle, ((u:ℂ),(β:ℂ))∈(ieMarkedChart T v hT j).source := by
    intro u
    exact ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j
      (ActualCassonMarkedNullityNextSpec.unit_mem_annulus u β)
  have hMarked : Nonempty (MarkedBoundaryFrame cap (ieMarkedChart T v hT j) (β:ℂ)) :=
    markedBoundaryFrameTarget_holds _ cap hcap (ieMarkedChart T v hT j) (β:ℂ)
      (a/2) (half_pos ha) (fun z hz => (hmark z hz).2) hsource
  refine ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,?_⟩
  revert hRest
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun hNorm => ⟨hNorm,hMarked⟩

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.originalSameCapMarkedBoundaryFromReadyTarget_holds
