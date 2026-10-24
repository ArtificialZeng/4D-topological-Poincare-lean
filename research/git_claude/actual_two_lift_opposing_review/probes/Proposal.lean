import TwoLiftOpposingTransverseTarget
import ThirdCoreTrackTarget
import IncomingMarkedChartConsumer

/-! PROPOSAL ONLY (Claude-Q review, not a frozen target, not proved, not a Codex source).

The first exact producer obligation for instantiating the root opposing-ledger input with the ORIGINAL extended
third core, after root's proved track incidence `ActualThirdCoreTrack.thirdCoreTrackTarget` (`724f370fc`):
one compact truncated extended-core source with ONE actual continuous map into the SAME smooth incoming footprint
`ieSet`, literally equal to the child core disk and to the original attachment track up to a time `t₁ ∈ (1/8, 1)`,
with the literal child-core seam, satisfying `OriginalSingleTorusIncidence` for the SAME marked chart at the
track hit. Native transversality is the SECOND obligation and is not stated here. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ClaudeQOpposingReviewProposal
open Set Metric Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily ieMarkedChart fVal)

/-- The original child (depth-two) core circle parameter of `w`. -/
abbrev ThirdCircle (T : LevelTree) (w : Vertex T 2) :=
  sphere (0 : GlobalSelfPlumbing.Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 2 w))

/-- Source of the truncated extended third core: the child core disk ⊕ the attachment track up to time `t₁`. -/
abbrev TruncatedC3Source (T : LevelTree) (w : Vertex T 2) (t₁ : ℝ) :=
  FiniteKinkCore.SourceDisk (T.kinkCount 2 w) ⊕ {p : I × ThirdCircle T w // (p.1 : ℝ) ≤ t₁}

/-- **Proposed first producer obligation (statement only).** -/
def truncatedExtendedC3IncidenceTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ (t₁ : ℝ) (ht₁ : 1 / 8 < t₁) (_ : t₁ < 1) (z₀ : ThirdCircle T w) (u β : Circle)
      (f : TruncatedC3Source T w t₁ → ieSet T (T.children 1 w).1),
      CompactSpace (TruncatedC3Source T w t₁) ∧ Continuous f ∧
      -- the literal pieces of the ORIGINAL extended core
      (∀ x, fVal T (T.children 1 w).1 (f (Sum.inl x)) = blockIn T 2 w (FiniteKinkCore.coreDisk (T.sign 2 w) x)) ∧
      (∀ p, fVal T (T.children 1 w).1 (f (Sum.inr p)) = ActualThirdCoreTrack.thirdCoreTrack T w p.1.1 p.1.2) ∧
      -- the literal child-core seam: the track at time 0 is the child core boundary circle
      (∀ z : ThirdCircle T w, ActualThirdCoreTrack.thirdCoreTrack T w 0 z =
        blockIn T 2 w (FiniteKinkCore.coreDisk (T.sign 2 w) ⟨z, sphere_subset_closedBall z.2⟩)) ∧
      -- the marked phases are the ORIGINAL crossing phases of the proved track incidence
      (((u : ℂ), -(β : ℂ)) = ((((ActualThirdCoreTrack.crossingAngles
          (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1 : Circle) : ℂ),
        (((ActualThirdCoreTrack.crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).2 : Circle) : ℂ))) ∧
      ActualPhaseLiftCompression.OriginalSingleTorusIncidence
        (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2) u β f
        (Sum.inr ⟨(⟨1 / 8, by norm_num, by norm_num⟩, z₀), ht₁.le⟩)

end Poincare4D.ClaudeQOpposingReviewProposal

#check @Poincare4D.ClaudeQOpposingReviewProposal.truncatedExtendedC3IncidenceTarget
#check @Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_unit
#check @Poincare4D.ActualThirdCoreTrack.thirdCoreTrackTarget
