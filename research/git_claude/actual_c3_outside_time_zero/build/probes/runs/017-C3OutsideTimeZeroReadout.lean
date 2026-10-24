import C3OutsideTimeZeroTarget

/-! # First target proof: the exact original two-sided readout in the SAME outside seam chart

The chart value is `fVal (fMap outsideSeamIndex ⟨Q x, _⟩) = seamChart T w ⟨Q x, _⟩` (rfl).
- **Child side `d ≥ 0`** (`seamChart_child`). `childCoord (τ + i d, 0) = ((R - d) • eArg τ, 0)`. Since `|d| < 1/16`,
  this point is in the ORIGINAL outer piece (`child_base_mem`), where the ORIGINAL core is
  `outsideInclusion ((R - d) • eArg τ, normalZero)` (`core_on_outerPiece`).
- **Parent side `d ≤ 0`** (`seamChart_parent`): this is the new positive-time computation.
  - `outsideArcFormula_holds` at `nn = normalZero` gives the ORIGINAL attach point
    `explicitAttachMap (ζ, 0) = outsideInclusion o`, with `o = parentCoord (τ, 0)`.
  - The ORIGINAL SDR on outside points is `homotopyFun_outside` (rfl) followed by `normalContraction t`, which scales the
    normal by `(1 - t)`.
  - At `t = -d/normalRadius` the normal radius is `(1 - t) · normalRadius = normalRadius + d`, which is exactly
    `parentCoord (τ + i d, 0)`.
- The time `t` lies in `[0, 1/8) ⊆ I` and `t ≤ t₁`. No kink-sign restriction is used. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualC3OutsideTimeZero
open Set Metric Function Topology unitInterval
open GlobalSelfPlumbing (normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageSmoothAtlas (eArg seamSrc seamDelta seamEps parentCoord childCoord)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap fVal)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

theorem seamQ_mem (T : LevelTree) (w : Vertex T 2) {x : ℝ × ℝ} (hx : x ∈ outsideBox) :
    seamQ x ∈ seamSrc (seamDelta T w) seamEps := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨h3, h4, ?_, ?_⟩
  · change |x.1| < seamEps
    rw [abs_lt]
    constructor <;> norm_num [seamEps] <;> linarith
  · change ‖(0 : ℂ)‖ < seamDelta T w
    rw [norm_zero]
    exact ThreeStageSmoothAtlas.seamDelta_pos T w

/-- The chart value is the seam chart. -/
theorem fMap_seam (T : LevelTree) (w : Vertex T 2) {x : ℝ × ℝ} (hm : seamQ x ∈ fSrc T (T.children 1 w).1 (outsideSeamIndex T w)) :
    fVal T (T.children 1 w).1 (fMap T (T.children 1 w).1 (outsideSeamIndex T w) ⟨seamQ x, hm⟩) =
      ThreeStageSmoothAtlas.seamChart T w ⟨seamQ x, hm⟩ := rfl

theorem normalZero_coe : ((GlobalPlumbingCore.normalZero : closedBall (0 : ℂ) normalRadius) : ℂ) = 0 := rfl

/-- **Child side.** -/
theorem child_readout (T : LevelTree) (w : Vertex T 2) {x : ℝ × ℝ} (hx : x ∈ outsideBox)
    (hm : seamQ x ∈ fSrc T (T.children 1 w).1 (outsideSeamIndex T w)) (hd : 0 ≤ x.1) :
    ∃ hz : (FiniteKinkPorts.outerRadius (T.kinkCount 2 w) - x.1) • eArg x.2 ∈
        closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (T.kinkCount 2 w)),
      fMap T (T.children 1 w).1 (outsideSeamIndex T w) ⟨seamQ x, hm⟩ =
        truncC3Map T w (Sum.inl ⟨(FiniteKinkPorts.outerRadius (T.kinkCount 2 w) - x.1) • eArg x.2, hz⟩) := by
  have hR : (4 : ℝ) ≤ FiniteKinkPorts.outerRadius (T.kinkCount 2 w) := by
    unfold FiniteKinkPorts.outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 2 w : ℝ) := Nat.cast_nonneg _; linarith
  have hz : (FiniteKinkPorts.outerRadius (T.kinkCount 2 w) - x.1) • eArg x.2 ∈
      closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) := by
    rw [mem_closedBall_zero_iff, norm_smul, ThreeStageSmoothAtlas.norm_eArg, mul_one,
      Real.norm_of_nonneg (by linarith [hx.2.1])]
    linarith
  refine ⟨hz, ?_⟩
  have hb := (ThreeStageSmoothAtlas.child_base_mem (T.kinkCount 2 w) (re := x.2) hd (by linarith [hx.2.1])).1
  apply Subtype.ext
  apply Subtype.ext
  change ThreeStageSmoothAtlas.seamChart T w ⟨seamQ x, hm⟩ = fVal T (T.children 1 w).1 (truncC3Map T w (Sum.inl _))
  rw [ThreeStageSmoothAtlas.seamChart_child T w ⟨seamQ x, hm⟩ hd, ActualTruncatedThirdCoreIncidence.truncC3Map_inl,
    FiniteKinkCore.core_on_outerPiece _ ⟨⟨_, hz⟩, hb⟩]
  apply congrArg (blockIn T 2 w)
  apply congrArg (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w))
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    change eArg x.2 ^ FiniteCorrectedOuterMark.correction (T.sign 2 w) *
      ((normalRadius / seamDelta T w) • (0 : ℂ)) = ((GlobalPlumbingCore.normalZero : closedBall (0 : ℂ) normalRadius) : ℂ)
    rw [smul_zero, mul_zero, normalZero_coe]

/-- **Parent side: the ORIGINAL positive-time track.** -/
theorem parent_readout (T : LevelTree) (w : Vertex T 2) {x : ℝ × ℝ} (hx : x ∈ outsideBox)
    (hm : seamQ x ∈ fSrc T (T.children 1 w).1 (outsideSeamIndex T w)) (hd : x.1 ≤ 0) :
    ∃ (h0 : -x.1 / normalRadius ∈ I) (h1 : ((⟨-x.1 / normalRadius, h0⟩ : I) : ℝ) ≤ t₁),
      fMap T (T.children 1 w).1 (outsideSeamIndex T w) ⟨seamQ x, hm⟩ =
        truncC3Map T w (Sum.inr ⟨(⟨-x.1 / normalRadius, h0⟩,
          (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
            ((x.2 : ℝ) : DifferentialGeometry.Topology.loopCircle)), h1⟩) := by
  obtain ⟨hd0, hd1, hτ0, hτ1⟩ := hx
  have hn : (normalRadius : ℝ) = 1/8 := rfl
  have h0 : -x.1 / normalRadius ∈ I := by
    rw [hn]
    exact ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith)⟩
  have h1 : ((⟨-x.1 / normalRadius, h0⟩ : I) : ℝ) ≤ t₁ := by
    change -x.1 / normalRadius ≤ 1/4
    rw [hn]
    norm_num
    linarith
  refine ⟨h0, h1, ?_⟩
  obtain ⟨o, hatt, hpc⟩ := ThreeStageSmoothAtlas.outsideArcFormula_holds (T.kinkCount 1 (T.children 1 w).1)
    (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w) (T.children 1 w).2 x.2 ⟨hτ0.le, hτ1.le⟩
    GlobalPlumbingCore.normalZero
  apply Subtype.ext
  apply Subtype.ext
  change ThreeStageSmoothAtlas.seamChart T w ⟨seamQ x, hm⟩ = fVal T (T.children 1 w).1 (truncC3Map T w (Sum.inr _))
  rw [ThreeStageSmoothAtlas.seamChart_parent T w ⟨seamQ x, hm⟩ hd, ActualTruncatedThirdCoreIncidence.truncC3Map_inr]
  unfold ActualThirdCoreTrack.thirdCoreTrack
  rw [hatt, FiniteKinkRetraction.homotopyFun_outside]
  apply congrArg (blockIn T 1 (T.children 1 w).1)
  apply congrArg (FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1))
  have hpc' : ((o.1 : ℂ), (o.2 : ℂ)) =
      parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ((x.2 : ℂ), 0) := by
    rw [hpc, normalZero_coe, smul_zero]
  have hp1 : (o.1 : ℂ) = (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ((x.2 : ℂ), 0)).1 :=
    congrArg Prod.fst hpc'
  have hp2 : (o.2 : ℂ) = (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ((x.2 : ℂ), 0)).2 :=
    congrArg Prod.snd hpc'
  apply Prod.ext
  · apply Subtype.ext
    change (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 (seamQ x)).1 = (o.1 : ℂ)
    rw [hp1]
    rfl
  · apply Subtype.ext
    change (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 (seamQ x)).2 =
      (1 - (-x.1 / normalRadius)) • (o.2 : ℂ)
    rw [hp2]
    simp only [parentCoord]
    rw [smul_smul]
    congr 1
    change normalRadius + x.1 = (1 - (-x.1 / normalRadius)) * (normalRadius + 0)
    rw [hn]
    field_simp
    ring

/-- **The first target holds.** -/
theorem outsideSeamReadoutTarget_holds : outsideSeamReadoutTarget := by
  intro T w x hx
  have hm : seamQ x ∈ fSrc T (T.children 1 w).1 (outsideSeamIndex T w) := seamQ_mem T w hx
  exact ⟨hm, child_readout T w hx hm, parent_readout T w hx hm⟩

theorem outsideSeamReadout_exact : outsideSeamReadoutTarget :=
  outsideSeamReadoutExactRaw outsideSeamReadoutTarget_holds

end Poincare4D.ActualC3OutsideTimeZero
#print axioms Poincare4D.ActualC3OutsideTimeZero.outsideSeamReadoutTarget_holds
