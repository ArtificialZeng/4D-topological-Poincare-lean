import H1I3AttachingTipPatches

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingAnnulus
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)

theorem upper_half_tipStrip_actual_depth {G : Set (W U)} {w : W U}
    (C : NativeTipBox U s w G) {v : Euclidean4} (hv : ‖v‖ = C.radius/2)
    (first : Bool) {z : ℝ × ℝ} (hz : z ∈ tipStripDomain C) (hupper : tipSigned first z.1 ≤ 0) :
    sideDepth U s (tipStrip C v first z) = z.2 := by
  rw [tipStrip_depth C hv first hz,tipFlatDepth,Real.smoothTransition.zero_of_nonpos hupper,
    mul_zero,zero_add]

/-- In each signed tip box the original upper read stays exactly on the cap,
and the entire positive radial read has unit inward depth in that native box. -/
theorem original_upper_tip_normals :
    SmoothMarkedAttachingCircle E K ∧
    (∀ (x : ℝ) (_hx : x ∈ tipInterval), x ≤ 0 →
      diskBoundaryRead E K (tipPhase T true x) ∈ sideSet U s ∧
      ∀ r ∈ Icc 0 (T.leftBox.depth/4),
        sideDepth U s (tipStrip T.leftBox T.leftTangent true (x,r)) = r) ∧
    (∀ (x : ℝ) (_hx : x ∈ tipInterval), 0 ≤ x →
      diskBoundaryRead E K (tipPhase T false x) ∈ sideSet U s ∧
      ∀ r ∈ Icc 0 (T.rightBox.depth/4),
        sideDepth U s (tipStrip T.rightBox T.rightTangent false (x,r)) = r) := by
  refine ⟨original_smooth_marked_attaching_circle E K,?_,?_⟩
  · intro x hx hsign
    have h (r : ℝ) (hr : r ∈ Icc 0 (T.leftBox.depth/4)) :
        sideDepth U s (tipStrip T.leftBox T.leftTangent true (x,r)) = r :=
      upper_half_tipStrip_actual_depth T.leftBox T.left_norm true ⟨hx,hr⟩ hsign
    refine ⟨(sideDepth_zero_iff s _).mp ?_,h⟩
    rw [← left_tip_strip_boundary E K hx]
    exact h 0 ⟨le_rfl,by linarith [T.leftBox.depth_pos]⟩
  · intro x hx hsign
    have h (r : ℝ) (hr : r ∈ Icc 0 (T.rightBox.depth/4)) :
        sideDepth U s (tipStrip T.rightBox T.rightTangent false (x,r)) = r :=
      upper_half_tipStrip_actual_depth T.rightBox T.right_norm false ⟨hx,hr⟩ (neg_nonpos.mpr hsign)
    refine ⟨(sideDepth_zero_iff s _).mp ?_,h⟩
    rw [← right_tip_strip_boundary E K hx]
    exact h 0 ⟨le_rfl,by linarith [T.rightBox.depth_pos]⟩

end Poincare4D.H1.Handle.I3AttachingAnnulus
