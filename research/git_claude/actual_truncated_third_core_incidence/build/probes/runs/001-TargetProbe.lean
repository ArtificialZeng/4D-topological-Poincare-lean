import TwoLiftOpposingLedgerTarget
import ThirdCoreTrackTarget
import IncomingMarkedChartConsumer

/-! # CL-ACTUAL-TRUNCATED-C3-INCIDENCE: frozen targets

Freedman 1982 pp. 385 and 388. Lemma 4.2's extended third-stage core C3 is the child core disk together with its
connecting attachment track inside the depth-one parent. The bare depth-two disk never meets the parent's interior
torus; its extended original track does.

**`truncatedExtendedC3IncidenceTarget`.** This is the complete type of the Claude-Q review proposal
(`actual_two_lift_opposing_review/proposal/TruncatedExtendedC3Proposal.lean`, probe 002), unchanged. It asks for:
- ONE compact source: the literal child core disk ⊕ the literal original attachment track up to `1/8 < t₁ < 1`;
- ONE continuous map into the SAME `ieSet T v`, equal to both original formulas pointwise under `fVal`;
- the literal time-zero seam;
- phases from the original `crossingAngles`;
- `OriginalSingleTorusIncidence` for THIS `f` and the original `ieMarkedChart`.

No footprint membership, torus incidence, replacement source image or desired `f` is an input. The `Sum` source counts
seam points twice. That is allowed only for this compact incidence (the hit is at time `1/8`). It is not the final
native smooth source or an embedded extended core.

**`truncatedC3LedgerTarget`.** The real consumer. The SAME kind of `f`, with its full original data, also has root's
complete single-sphere opposing ledger. The ledger conclusion is copied verbatim from root's frozen
`twoLiftOpposingLedgerTarget` body (`cbcec10a7`).

NOT claimed: native smoothness or transversality of `f`, generic position, Whitney loops, framing, DET. The original
theorem is OPEN. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualTruncatedThirdCoreIncidence
open Set Metric Function Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily ieMarkedChart fVal)
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open ActualPhaseLiftCompression

/-- The original child (depth-two) core circle parameter of `w`. -/
abbrev ThirdCircle (T : LevelTree) (w : Vertex T 2) :=
  sphere (0 : GlobalSelfPlumbing.Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 2 w))

/-- Source of the truncated extended third core: the child core disk ⊕ the attachment track up to time `t₁`. -/
abbrev TruncatedC3Source (T : LevelTree) (w : Vertex T 2) (t₁ : ℝ) :=
  FiniteKinkCore.SourceDisk (T.kinkCount 2 w) ⊕ {p : I × ThirdCircle T w // (p.1 : ℝ) ≤ t₁}

/-- **Frozen target 1** (the complete type of the review proposal). -/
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

/-- **Frozen target 2 (the real consumer).** The same original truncated C3 data, AND, for this very `f`, root's
complete opposing ledger. The conclusion is verbatim root `twoLiftOpposingLedgerTarget` (`cbcec10a7`), with
`v := (T.children 1 w).1` and `j := (T.children 1 w).2`. -/
def truncatedC3LedgerTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := ThreeStageSmoothAtlas.lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ (δ ρ : ℝ), 0 < δ → δ < Real.pi / 4 → 0 < ρ →
    ∃ (t₁ : ℝ) (ht₁ : 1 / 8 < t₁) (_ : t₁ < 1) (z₀ : ThirdCircle T w) (u β : Circle)
      (f : TruncatedC3Source T w t₁ → ieSet T (T.children 1 w).1),
      CompactSpace (TruncatedC3Source T w t₁) ∧ Continuous f ∧
      (∀ x, fVal T (T.children 1 w).1 (f (Sum.inl x)) = blockIn T 2 w (FiniteKinkCore.coreDisk (T.sign 2 w) x)) ∧
      (∀ p, fVal T (T.children 1 w).1 (f (Sum.inr p)) = ActualThirdCoreTrack.thirdCoreTrack T w p.1.1 p.1.2) ∧
      ActualPhaseLiftCompression.OriginalSingleTorusIncidence
        (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2) u β f
        (Sum.inr ⟨(⟨1 / 8, by norm_num, by norm_num⟩, z₀), ht₁.le⟩) ∧
      ∃ (d : ℂ → ieSet T (T.children 1 w).1) (ε a b : ℝ) (θ ell : ℝ → ℝ),
        0 < ε ∧ ε < TorusNeighborhood.collarWidth / 2 ∧ ε < ρ ∧
        0 < a ∧ a < b ∧ b < 1 / 2 ∧ ContMDiff IPlane JFour ∞ d ∧
        ContMDiff 𝓘(ℝ, E2) JFour ∞
          (twoLiftCompressionMap (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2) d ε β θ ell) ∧
        (∀ p, Injective (mfderiv 𝓘(ℝ, E2) JFour
          (twoLiftCompressionMap (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2) d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (let S := twoLiftCompressionMap (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2) d ε β θ ell
         (∀ q, q ∈ lowerCore ε → SignedPair S q) ∧
         ∃ p : CellBoundary 3, p ∉ lowerCore ε ∪ upperCore ε ∧
           S p = f (Sum.inr ⟨(⟨1 / 8, by norm_num, by norm_num⟩, z₀), ht₁.le⟩) ∧
           NativeNormalTransverse S
             (originalRadialDisk (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2) u β) p ∧
           ∀ (q : CellBoundary 3) (y : TruncatedC3Source T w t₁),
             (S q = f y ∧ q ∉ lowerCore ε ∪ upperCore ε ↔
               q = p ∧ y = Sum.inr ⟨(⟨1 / 8, by norm_num, by norm_num⟩, z₀), ht₁.le⟩))

theorem truncatedExtendedC3IncidenceExactRaw (h : truncatedExtendedC3IncidenceTarget) :
    truncatedExtendedC3IncidenceTarget := h

theorem truncatedC3LedgerExactRaw (h : truncatedC3LedgerTarget) : truncatedC3LedgerTarget := h

end Poincare4D.ActualTruncatedThirdCoreIncidence

#print axioms Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedExtendedC3IncidenceTarget
#print axioms Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedC3LedgerTarget
