import TerminalShadowSmoothMain
import Poincare4D.FinitePhysicalInteriorCover

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalRayBlockInteriorNext
open Set Metric Topology unitInterval GlobalSelfPlumbing
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows ActualStageBoundaryLayers
open ActualTerminalShadowSmoothPieces (localRayPoint outsideRayPoint localPhysicalRay outsidePhysicalRay)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)

/-- **UNPROVED specification (CL-ACTUAL-TERMINAL-RAY-BLOCK-INTERIOR).** The original finite BLOCK ray
`homotopyFun (1-t)` from an original terminal circle `coreCircle` avoids the block's physical boundary
`FiniteKinkBoundary.boundarySet` for every t < 1, and meets it at t = 1.

The Stage retained-boundary law (root 9d285a504) does NOT imply this, because gluing can make block-boundary points
internal to the Stage.

The target also states:
- exact radii and the boundary iff `t = 1` for both actual half representatives;
- canonical chart coordinates;
- the SAME-Stage transport of terminal rays and annular shadows.

NOT claimed: compact parameter / chart refinement (root), changed `C_j` arcs, localization, framing, Whitney, DET. -/
def terminalRayBlockInteriorTarget : Prop :=
  -- (1) EXACT contract law: the original finite BLOCK ray from an original terminal circle avoids the block's
  -- physical boundary for 0 < t < 1
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (z : loopCircle) (t : unitInterval),
    0 < (t : ℝ) → (t : ℝ) < 1 →
    FiniteKinkRetraction.homotopyFun sign
      (unitInterval.symm t, ExplicitFiniteGeneratorTubes.coreCircle sign k z)
        ∉ FiniteKinkBoundary.boundarySet sign) ∧
  -- (2) the same law for EVERY t < 1, including the core time t = 0
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (z : loopCircle) (t : unitInterval), (t : ℝ) < 1 →
    FiniteKinkRetraction.homotopyFun sign
      (unitInterval.symm t, ExplicitFiniteGeneratorTubes.coreCircle sign k z)
        ∉ FiniteKinkBoundary.boundarySet sign) ∧
  -- (3) sharpness: at t = 1 every original terminal-circle point IS physical boundary
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (z : loopCircle),
    FiniteKinkRetraction.homotopyFun sign
      (unitInterval.symm 1, ExplicitFiniteGeneratorTubes.coreCircle sign k z)
        ∈ FiniteKinkBoundary.boundarySet sign) ∧
  -- (4) exact physical radii of root's two actual half representatives
  (∀ (negative : Bool) (s t : unitInterval),
    min ‖(localPhysicalRay negative s t).1‖ ‖(localPhysicalRay negative s t).2‖ = (t : ℝ) * normalRadius) ∧
  (∀ (n : ℕ) (negative : Bool) (k : Fin n) (s t : unitInterval),
    ‖(outsidePhysicalRay negative k s t).2‖ = (t : ℝ) * normalRadius ∧
    ‖(outsidePhysicalRay negative k s t).1‖ < FiniteKinkPorts.outerRadius n) ∧
  -- (5) both actual half representatives: physical boundary EXACTLY at t = 1
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (s t : unitInterval),
    (FiniteKinkPlumbing.localInclusion sign k (localRayPoint (sign k) s t) ∈
        FiniteKinkBoundary.boundarySet sign ↔ (t : ℝ) = 1) ∧
    (FiniteKinkPlumbing.outsideInclusion sign (outsideRayPoint (sign k) k s t) ∈
        FiniteKinkBoundary.boundarySet sign ↔ (t : ℝ) = 1)) ∧
  -- (6) original canonical chart coordinates of every ray point with t < 1
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (z : loopCircle) (t : unitInterval), (t : ℝ) < 1 →
    ∃ (i : ChartIndex n) (p : sourceSet i),
      chartMap sign i p = FiniteKinkRetraction.homotopyFun sign
        (unitInterval.symm t, ExplicitFiniteGeneratorTubes.coreCircle sign k z)) ∧
  -- (7) the SAME original Stage: actual terminal rays and annular shadows through the canonical block chart
  (∀ (T : LevelTree) (N : ℕ) (i : TerminalPort T N) (z : loopCircle) (t : unitInterval), (t : ℝ) < 1 →
    ∃ (c : ChartIndex (T.kinkCount N i.1)) (p : sourceSet c),
      actualRay T N (originalCircle T N i z, t) =
        stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) c p)) ∧
  (∀ (T : LevelTree) (N : ℕ) (i : TerminalPort T N) (r s : unitInterval), (r : ℝ) < 1 → (s : ℝ) < 1 →
    ∀ q : loopCircle × unitInterval, ∃ (c : ChartIndex (T.kinkCount N i.1)) (p : sourceSet c),
      shadow T N (originalCircle T N i) r s q = stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) c p))

end Poincare4D.ActualTerminalRayBlockInteriorNext


noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalRayBlockInteriorProof
open Set Metric Topology unitInterval GlobalSelfPlumbing
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows ActualStageBoundaryLayers
open ActualTerminalShadowSmoothPieces (localRayPoint outsideRayPoint localPhysicalRay outsidePhysicalRay)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualTerminalRayBlockInteriorNext

theorem normalRadius_pos : 0 < normalRadius := by norm_num [normalRadius]

/-- The two physical radii of the local formula: one of them is exactly `t * normalRadius`. -/
theorem min_radii (a θ φ : ℝ) (t : I) :
    min ‖((t:ℝ)*normalRadius + (2-(t:ℝ))*max a 0) • (Circle.exp θ : Plane)‖
      ‖((t:ℝ)*normalRadius + (2-(t:ℝ))*max (-a) 0) • (Circle.exp φ : Plane)‖ = (t:ℝ)*normalRadius := by
  have ht0 : 0 ≤ (t:ℝ) := t.2.1
  have ht1 : (t:ℝ) ≤ 1 := t.2.2
  have hr := normalRadius_pos
  rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hb : 0 ≤ (t:ℝ) * normalRadius := mul_nonneg ht0 hr.le
  have hc : 0 ≤ 2 - (t:ℝ) := by linarith
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), mul_zero, add_zero,
      abs_of_nonneg (add_nonneg hb (mul_nonneg hc h)), abs_of_nonneg hb]
    exact min_eq_right (le_add_of_nonneg_right (mul_nonneg hc h))
  · have h' : 0 ≤ -a := neg_nonneg.mpr h
    rw [max_eq_right h, max_eq_left h', mul_zero, add_zero,
      abs_of_nonneg hb, abs_of_nonneg (add_nonneg hb (mul_nonneg hc h'))]
    exact min_eq_left (le_add_of_nonneg_right (mul_nonneg hc h'))

theorem local_radii (negative : Bool) (s t : I) :
    min ‖(localPhysicalRay negative s t).1‖ ‖(localPhysicalRay negative s t).2‖ = (t:ℝ) * normalRadius := by
  rw [ActualTerminalShadowSmoothPieces.localPhysicalRay_formula]
  exact min_radii _ _ _ t

theorem outside_normal {n : ℕ} (negative : Bool) (k : Fin n) (s t : I) :
    ‖(outsidePhysicalRay negative k s t).2‖ = (t:ℝ) * normalRadius := by
  rw [← ActualTerminalShadowSmoothPieces.outsideExtension_agrees]
  have ht0 : 0 ≤ (t:ℝ) := t.2.1
  simp only [ActualTerminalShadowSmoothPieces.outsideExtension, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_eq_abs]
  exact abs_of_nonneg (mul_nonneg ht0 normalRadius_pos.le)

theorem outside_base {n : ℕ} (negative : Bool) (k : Fin n) (s t : I) :
    ‖(outsidePhysicalRay negative k s t).1‖ < FiniteKinkPorts.outerRadius n :=
  FiniteKinkGeneratorTubes.translation_norm_lt_outer k
    (TwoKinkGeneratorTubes.oldOutsideCore negative (unitInterval.symm s)).1.2

theorem local_mem_iff {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (s t : I) :
    FiniteKinkPlumbing.localInclusion sign k (localRayPoint (sign k) s t) ∈
      FiniteKinkBoundary.boundarySet sign ↔ (t:ℝ) = 1 := by
  refine (FiniteKinkBoundary.localInclusion_mem_iff sign k (localRayPoint (sign k) s t)).trans
    ((FiniteKinkBoundary.localBoundary_iff sign ⟨k, localRayPoint (sign k) s t⟩).trans ?_)
  rw [← le_min_iff]
  change normalRadius ≤ min ‖(localPhysicalRay (sign k) s t).1‖ ‖(localPhysicalRay (sign k) s t).2‖ ↔ _
  rw [local_radii]
  have hr := normalRadius_pos
  have ht1 : (t:ℝ) ≤ 1 := t.2.2
  constructor
  · intro h; nlinarith
  · intro h; rw [h, one_mul]

theorem outside_mem_iff {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (s t : I) :
    FiniteKinkPlumbing.outsideInclusion sign (outsideRayPoint (sign k) k s t) ∈
      FiniteKinkBoundary.boundarySet sign ↔ (t:ℝ) = 1 := by
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
  change ‖(outsidePhysicalRay (sign k) k s t).1‖ = FiniteKinkPorts.outerRadius n ∨
    ‖(outsidePhysicalRay (sign k) k s t).2‖ = normalRadius ↔ _
  rw [outside_normal]
  have hb := outside_base (sign k) k s t
  have hr := normalRadius_pos
  constructor
  · rintro (h | h)
    · exact absurd h (ne_of_lt hb)
    · nlinarith
  · intro h; right; rw [h, one_mul]

/-- Every point of the loop circle is on the first or the second original half. -/
theorem loop_halves (z : loopCircle) :
    ∃ s : I, z = (((s:ℝ)/2 : ℝ) : loopCircle) ∨ z = (((1+(s:ℝ))/2 : ℝ) : loopCircle) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hf : ((Int.fract x : ℝ) : loopCircle) = (x : loopCircle) := by
    rw [← Int.self_sub_floor x]
    simp
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  by_cases hh : Int.fract x ≤ 1/2
  · refine ⟨⟨2 * Int.fract x, by constructor <;> linarith⟩, Or.inl ?_⟩
    change (x : loopCircle) = (((2 * Int.fract x)/2 : ℝ) : loopCircle)
    rw [show (2 * Int.fract x)/2 = Int.fract x by ring, hf]
  · refine ⟨⟨2 * Int.fract x - 1, by constructor <;> linarith⟩, Or.inr ?_⟩
    change (x : loopCircle) = (((1 + (2 * Int.fract x - 1))/2 : ℝ) : loopCircle)
    rw [show (1 + (2 * Int.fract x - 1))/2 = Int.fract x by ring, hf]

theorem ray_mem_iff {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (z : loopCircle) (t : I) :
    FiniteKinkRetraction.homotopyFun sign
      (unitInterval.symm t, ExplicitFiniteGeneratorTubes.coreCircle sign k z)
        ∈ FiniteKinkBoundary.boundarySet sign ↔ (t:ℝ) = 1 := by
  obtain ⟨s, rfl | rfl⟩ := loop_halves z
  · rw [(ActualTerminalShadowSmoothPieces.original_halves n sign k s t).1]
    exact local_mem_iff sign k s t
  · rw [(ActualTerminalShadowSmoothPieces.original_halves n sign k s t).2]
    exact outside_mem_iff sign k s t

theorem ray_not_mem {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (z : loopCircle) (t : I)
    (ht : (t:ℝ) < 1) :
    FiniteKinkRetraction.homotopyFun sign
      (unitInterval.symm t, ExplicitFiniteGeneratorTubes.coreCircle sign k z)
        ∉ FiniteKinkBoundary.boundarySet sign :=
  fun h => (ne_of_lt ht) ((ray_mem_iff sign k z t).mp h)

theorem ray_chart {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (z : loopCircle) (t : I)
    (ht : (t:ℝ) < 1) : ∃ (i : ChartIndex n) (p : sourceSet i),
      chartMap sign i p = FiniteKinkRetraction.homotopyFun sign
        (unitInterval.symm t, ExplicitFiniteGeneratorTubes.coreCircle sign k z) := by
  obtain ⟨i, p, hp⟩ := FiniteOrientationTransitions.exists_chartMap sign _ (ray_not_mem sign k z t ht)
  exact ⟨i, p, hp⟩

theorem stage_chart (T : LevelTree) (N : ℕ) (i : TerminalPort T N) (z : loopCircle) (t : I)
    (ht : (t:ℝ) < 1) : ∃ (c : ChartIndex (T.kinkCount N i.1)) (p : sourceSet c),
      actualRay T N (originalCircle T N i z, t) =
        stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) c p) := by
  obtain ⟨c, p, hp⟩ := ray_chart (T.sign N i.1) i.2 z t ht
  refine ⟨c, p, ?_⟩
  rw [ActualTerminalShadowSmoothPieces.original_stage_ray, hp]

theorem convexComb_lt_one (r s u : I) (hr : (r:ℝ) < 1) (hs : (s:ℝ) < 1) :
    (Set.Icc.convexComb r s u : ℝ) < 1 := by
  rw [Set.Icc.coe_convexComb]
  have hu0 : 0 ≤ (u:ℝ) := u.2.1
  have hu1 : (u:ℝ) ≤ 1 := u.2.2
  nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_pos.mpr hr).le, mul_nonneg hu0 (sub_pos.mpr hs).le]

theorem shadow_chart (T : LevelTree) (N : ℕ) (i : TerminalPort T N) (r s : I)
    (hr : (r:ℝ) < 1) (hs : (s:ℝ) < 1) (q : loopCircle × I) :
    ∃ (c : ChartIndex (T.kinkCount N i.1)) (p : sourceSet c),
      shadow T N (originalCircle T N i) r s q = stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) c p) := by
  change ∃ (c : ChartIndex (T.kinkCount N i.1)) (p : sourceSet c),
    actualRay T N (originalCircle T N i q.1, Set.Icc.convexComb r s q.2) = _
  exact stage_chart T N i q.1 _ (convexComb_lt_one r s q.2 hr hs)

theorem terminalRayBlockInteriorTarget_holds : terminalRayBlockInteriorTarget := by
  refine ⟨fun n sign k z t _ ht => ray_not_mem sign k z t ht,
    fun n sign k z t ht => ray_not_mem sign k z t ht,
    fun n sign k z => (ray_mem_iff sign k z 1).mpr rfl,
    local_radii,
    fun n negative k s t => ⟨outside_normal negative k s t, outside_base negative k s t⟩,
    fun n sign k s t => ⟨local_mem_iff sign k s t, outside_mem_iff sign k s t⟩,
    fun n sign k z t ht => ray_chart sign k z t ht,
    stage_chart, shadow_chart⟩

end Poincare4D.ActualTerminalRayBlockInteriorProof

#print axioms Poincare4D.ActualTerminalRayBlockInteriorProof.terminalRayBlockInteriorTarget_holds
