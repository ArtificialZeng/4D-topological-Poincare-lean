import ImmersedOpposingCapTarget
import ImmersedOpposingCapAngles
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualImmersedOpposingCapPreparation
open Set Metric Function Filter Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour ICoord RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualOriginalC3TransverseAssembly
open ActualPhaseLiftCompression ActualThirdCoreTrack
open ManifoldRelativeImmersion ActualIncomingGenericCap ActualCollaredFiniteHits
open ActualIncomingNativeCutNextSpec

/-- Prepare a NEW actual incoming generator cap against the SAME original disk
carrying the new globally smooth immersed opposing map. No smooth cover or cap
genericity is an input; no old truncC3Map ledger is transferred. -/
def immersedGenericCapAvoidanceTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let β := betaPt (T.sign 1 v j)
    ∀ (g : ℂ → ieSet T v), ContMDiff IPlane JFour ∞ g →
      (∀ z ∈ (OriginalExpandedDisk T w : Set ℂ), Injective (mfderiv IPlane JFour g z)) →
      (∀ z, JFour.IsInteriorPoint (g z)) →
      OriginalSingleTorusIncidence (ieMarkedChart T v hT j)
        (crossingAngles (T.sign 1 v j)).1 β
        (fun y : OriginalExpandedDisk T w => g (y:ℂ))
        (originalDiskGluing T w (originalHit T w)) →
      ∃ (d0 d : ℂ → ieSet T v) (ε : ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧
        ContMDiff IPlane JFour ∞ d0 ∧
        (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d0 z)) ∧
        ContMDiff IPlane JFour ∞ d ∧
        (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d z)) ∧
        (∀ z:ℂ, JFour.IsInteriorPoint (d z)) ∧
        (∀ z:ℂ, |‖z‖-1|<ε →
          d0 z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)) ∧
          d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
        RelativeReplacement d0 d (ball (0:ℂ) (1-ε)) ∧
        NativeSelfTransverse d (closedBall (0:ℂ) 1) ∧
        selfTriples d (closedBall (0:ℂ) 1)=∅ ∧
        (selfPairs d (closedBall (0:ℂ) 1)).Finite ∧
        ActualPairInvolution d (closedBall (0:ℂ) 1) ∧
        (doublePointImages d (closedBall (0:ℂ) 1)).Finite ∧
        InjOn d (compactSourceCollar (ε/2)) ∧
        (∀ z:Circle, fVal T v (d (z:ℂ))=
          TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
        (∀ z:ℂ, |‖z‖-1|<ε → ∀ y : OriginalExpandedDisk T w, d z≠g (y:ℂ))


theorem immersedGenericCapAvoidanceTarget_holds : immersedGenericCapAvoidanceTarget := by
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let β := betaPt (T.sign 1 v j)
  dsimp only
  intro g hg _hgRank _hgInt hgInc
  let c := ieMarkedChart T v hT j
  let f : OriginalExpandedDisk T w → ieSet T v := fun y => g (y:ℂ)
  have hCompact : IsCompact (OriginalExpandedDisk T w : Set ℂ) := isCompact_closedBall _ _
  letI : CompactSpace (OriginalExpandedDisk T w) := isCompact_iff_compactSpace.mp hCompact
  have hf : Continuous f := hg.continuous.comp continuous_subtype_val
  obtain ⟨d0,d,ε0,hε0,hε0R,hd0,hr0,hd,hr,hi,hcol0,hrel0,ht,hn,hpairs,
    hinvolution,himages,hcollarinj0,hunit⟩ :=
    actualIncomingGenericCapTarget_holds T hT v j β
  have hR : 0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  have hs : ∀ z : ℂ × ℂ, ‖z.1‖=1 → ‖z.2‖=1 → z∈c.source := by
    intro z h1 h2
    apply incoming_marked_chart_annulus T hT v j
    constructor <;> simpa only [h1,h2,sub_self,abs_zero] using hR
  obtain ⟨r,hradius,havoidRaw⟩ := exists_transition_annulus_avoiding_opposing c
    (crossingAngles (T.sign 1 v j)).1 β f
    (originalDiskGluing T w (originalHit T w)) hf hs hgInc
  let ε : ℝ := min (ε0/2) (r/2)
  have hε : 0<ε := lt_min (half_pos hε0) (half_pos hradius)
  have hεε0 : ε<ε0 := (min_le_left _ _).trans_lt (half_lt_self hε0)
  have hεr : ε<r := (min_le_right _ _).trans_lt (half_lt_self hradius)
  have hεR : ε<TorusNeighborhood.collarWidth/2 := hεε0.trans hε0R
  have hcol (z : ℂ) (hz : |‖z‖-1|<ε) :
      d0 z=c.toPartialEquiv (z,(β:ℂ)) ∧ d z=c.toPartialEquiv (z,(β:ℂ)) :=
    hcol0 z (hz.trans hεε0)
  have hrel : RelativeReplacement d0 d (ball (0:ℂ) (1-ε)) :=
    relativeReplacement_mono hrel0 (ball_subset_ball (by linarith))
  have hcollarinj : InjOn d (compactSourceCollar (ε/2)) := by
    apply hcollarinj0.mono
    intro z hz
    change |‖z‖-1|≤ε0/2
    exact hz.trans (by linarith)
  have havoid (z : ℂ) (hz : |‖z‖-1|<ε) : ∀ y, d z≠f y := by
    intro y
    rw [(hcol z hz).2]
    apply havoidRaw (z,(β:ℂ))
    · exact ⟨hz.trans hεr,by simpa only [Circle.norm_coe,sub_self,abs_zero] using hradius⟩
    · simp [relativePhaseRe]
  exact ⟨d0,d,ε,hε,hεR,hd0,hr0,hd,hr,hi,hcol,hrel,ht,hn,hpairs,
    hinvolution,himages,hcollarinj,hunit,havoid⟩

end Poincare4D.ActualImmersedOpposingCapPreparation
#print axioms Poincare4D.ActualImmersedOpposingCapPreparation.immersedGenericCapAvoidanceTarget_holds
