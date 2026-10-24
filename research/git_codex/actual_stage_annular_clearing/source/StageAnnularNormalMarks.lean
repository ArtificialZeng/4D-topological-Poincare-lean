import StageAnnularClearingRaw
import NormalProductBoundaryMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageAnnularClearing
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane)
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays ActualStageRetainedBoundary
open ActualTerminalAnnularShadows ActualTerminalNormalProducts ActualNormalProductBoundary
open ActualNativeAnnularFullDiskNext (fullBand)

/-- The already proved ORIGINAL Stage normal product is exactly the original
terminal block ray at EVERY original circle/normal/time parameter. No chosen
replacement normal coordinates or successful comparison is supplied. -/
theorem originalProduct_eq_block (T : LevelTree) (N : ℕ) (i : TerminalPort T N)
    (p : loopCircle × NormalDisk T N i) (t : ActualPositiveStageCollar.PositiveTime) :
    originalProduct T N i (p,t) = stageBlock T N N le_rfl i.1
      (ActualKinkyBlockMappingCylinder.blockRay (T.sign N i.1)
        (ActualAttachingCoreNDR.originalPositiveTube (T.sign N i.1) i.2
          (p.1,⟨p.2,ball_subset_closedBall p.2.property⟩),t.val)) := by
  let b := ActualAttachingCoreNDR.originalPositiveTube (T.sign N i.1) i.2
    (p.1,⟨p.2,ball_subset_closedBall p.2.property⟩)
  let a := positiveToLocal T N N i.1 (Nat.lt_irrefl N) b
  let idx : BlockIndex T N := ⟨⟨N,Nat.lt_succ_self N⟩,i.1⟩
  have hbase : (originalProducts T N).tube i p = indexIn T N idx a := by
    apply Subtype.ext
    exact (originalProducts T N).marked i p
  change actualRay T N ((originalProducts T N).tube i p,t.val) = _
  rw [hbase,actualRay_local]
  change stageBlock T N N le_rfl i.1 (localRay T N N i.1 (a,t.val)) = _
  exact congrArg (stageBlock T N N le_rfl i.1)
    (localRay_positive T N N i.1 (Nat.lt_irrefl N) b t.val)

/-- Full normal-parameter comparison, including BOTH original clock ends and
any closed subdisk strictly below the original radius. -/
theorem originalProduct_eq_fullBand (T : LevelTree) (N : ℕ) (i : TerminalPort T N)
    (r s : I) (hr : 0 < r) (hrs : r < s) (q : loopCircle × I)
    (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius (T.sign N i.1) i.2))
    (hw : ‖(w : Plane)‖ < ExplicitFiniteGeneratorTubes.radius (T.sign N i.1) i.2) :
    originalProduct T N i
      ((q.1,⟨w,mem_ball_zero_iff.mpr hw⟩),
        ⟨Icc.convexComb r s q.2,ActualStageBoundaryLayers.clock_ne_zero hr hrs.le q.2⟩) =
      stageBlock T N N le_rfl i.1 (fullBand (T.sign N i.1) i.2 r s (q,w)) := by
  exact originalProduct_eq_block T N i _ _

/-- The literal positive-time window of the EXISTING Stage normal products. -/
def originalProductWindows (T : LevelTree) (N : ℕ) (v : Vertex T N) {κ : Type}
    (k : κ → Fin (T.kinkCount N v)) (r s : κ → I) (δ : κ → ℝ) : Set (Stage T N) :=
  ⋃ l, originalProduct T N ⟨v,k l⟩ ''
    {p | ‖(p.1.2 : Plane)‖ ≤ δ l ∧ r l ≤ p.2.val ∧ p.2.val ≤ s l}

/-- Exact equality to the original normal-product windows, not just an unmarked
homeomorphic copy. This lets the same-Stage clearing consumer act on the p389
positive-time geometry. Every normal edge and both clock endpoints are included. -/
theorem normalBands_eq_originalProductWindows (T : LevelTree) (N : ℕ) (v : Vertex T N)
    {κ : Type} (k : κ → Fin (T.kinkCount N v)) (r s : κ → I) (δ : κ → ℝ)
    (hrs : ∀ l, 0 < r l ∧ r l < s l)
    (hδ : ∀ l, δ l < ExplicitFiniteGeneratorTubes.radius (T.sign N v) (k l)) :
    stageBlock T N N le_rfl v '' ActualRelativeAnnularFullFeet.normalBands (T.sign N v) k r s δ =
      originalProductWindows T N v k r s δ := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨l,q,hq,rfl⟩ := mem_iUnion.mp hy
    have hw := hq.trans_lt (hδ l)
    refine mem_iUnion.mpr ⟨l,((q.1.1,⟨q.2,mem_ball_zero_iff.mpr hw⟩),
      ⟨Icc.convexComb (r l) (s l) q.1.2,
        ActualStageBoundaryLayers.clock_ne_zero (hrs l).1 (hrs l).2.le q.1.2⟩),
      ⟨hq,Icc.le_convexComb (hrs l).2.le q.1.2,Icc.convexComb_le (hrs l).2.le q.1.2⟩,?_⟩
    exact originalProduct_eq_fullBand T N ⟨v,k l⟩ (r l) (s l) (hrs l).1 (hrs l).2 q.1 q.2 hw
  · intro hx
    obtain ⟨l,p,⟨hp,hrp,hps⟩,rfl⟩ := mem_iUnion.mp hx
    have ht : p.2.val ∈ range (Icc.convexComb (r l) (s l)) := by
      rw [ActualStageBoundaryLayers.clock_range (hrs l).2]
      exact ⟨hrp,hps⟩
    obtain ⟨u,hu⟩ := ht
    let w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius (T.sign N v) (k l)) :=
      ⟨p.1.2,ball_subset_closedBall p.1.2.property⟩
    refine ⟨fullBand (T.sign N v) (k l) (r l) (s l) ((p.1.1,u),w),
      mem_iUnion.mpr ⟨l,((p.1.1,u),w),hp,rfl⟩,?_⟩
    have hw : ‖(w : Plane)‖ < ExplicitFiniteGeneratorTubes.radius (T.sign N v) (k l) :=
      mem_ball_zero_iff.mp p.1.2.property
    have heq := originalProduct_eq_fullBand T N ⟨v,k l⟩ (r l) (s l) (hrs l).1 (hrs l).2
      (p.1.1,u) w hw
    have htime : (⟨Icc.convexComb (r l) (s l) u,
      ActualStageBoundaryLayers.clock_ne_zero (hrs l).1 (hrs l).2.le u⟩ :
      ActualPositiveStageCollar.PositiveTime) = p.2 := Subtype.ext hu
    simpa only [htime] using heq.symm

/-- An ambient homeomorphism preserves the ACTUAL original open normal chart.
This asserts no specified Kirby or Whitney framing. -/
theorem movedOriginalProduct_isOpenEmbedding (T : LevelTree) (N : ℕ)
    (i : TerminalPort T N) (H : Stage T N ≃ₜ Stage T N) :
    IsOpenEmbedding (fun p => H (originalProduct T N i p)) :=
  H.isOpenEmbedding.comp ((originalProducts T N).ambient_open i)

/-- Windows strictly before the physical top avoid the WHOLE retained boundary,
including the original negative attaching face. Both window endpoints are included. -/
theorem originalProductWindows_disjoint_retained (T : LevelTree) (N : ℕ) (v : Vertex T N)
    {κ : Type} (k : κ → Fin (T.kinkCount N v)) (r s : κ → I) (δ : κ → ℝ)
    (hs : ∀ l, s l < 1) :
    Disjoint (originalProductWindows T N v k r s δ) (retainedStageBoundary T N) := by
  apply Set.disjoint_left.mpr
  intro x hx hb
  obtain ⟨l,p,⟨_,_,hps⟩,rfl⟩ := mem_iUnion.mp hx
  have ht := (originalProduct_retained_iff T N ⟨v,k l⟩ p).mp hb
  exact (not_le_of_gt (hs l)) (ht ▸ hps)

end Poincare4D.ActualStageAnnularClearing
