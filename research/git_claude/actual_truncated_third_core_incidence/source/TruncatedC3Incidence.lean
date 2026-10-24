import TruncatedC3Target
import ThirdCoreTrackMain
import TwoLiftOpposingLedgerMain
import MeridianFilling
import SeamNullity
import OutsideSeamAtlas
import SeamAtlas
import InnerChart

/-! # CL-ACTUAL-TRUNCATED-C3-INCIDENCE: the proof

The ORIGINAL truncated extended third core: the child core disk `blockIn T 2 w ∘ coreDisk`, together with root's
literal attachment track `thirdCoreTrack T w t z` for `t ≤ 1/4`.

1. **Seam** (`track_zero_seam`). At time `0` the track is the child core boundary:
   `homotopyFun_zero`, the corrected depth-1↔2 seam `seam_one`, `markingTwist_center` and `core_outerCircle`. This
   is the depth-1↔2 copy of `attachCylinder_zero`.
2. **The same footprint `ieSet`**, via the frozen seam-atlas clauses of `saSet ⊆ ieSet`.
   - Core interior: `pushOffInterior_holds` and `pushOff_zero`, then the depth-2 interior clause.
   - Core boundary: the seam, then `seam_mem_saSet`.
   - Track for `0 < t < 1`: `track_props`, then the depth-1 interior clause.
   - Membership in `T₃ − C₁₋₂`: `depth2_mem` and `child_point_not_mem_lowSpine`.
3. **Single incidence.**
   - The child disk never meets the marked torus: the torus point is an interior parent point (`innerOpenPoint_eq`,
     `chart_not_boundary`), and `child_ne_parent` applies.
   - The track meets it only at root's hit (`thirdCoreTrackTarget_holds`, consumed). The marked chart's unit torus is
     `innerTorPoint` by `incoming_marked_chart_unit`.
4. **The real consumer.** Root's `twoLiftOpposingLedgerTarget_holds`, applied to THIS `f`.

NOT claimed: native smoothness or transversality of `f`, generic position, Whitney loops, framing, DET. The original
theorem is OPEN. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualTruncatedThirdCoreIncidence
open Set Metric Function Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily ieMarkedChart fVal)
open GlobalSelfPlumbing (Plane normalRadius)

variable (T : LevelTree) (w : Vertex T 2)

/-- The attaching circle point of the track at normal zero. -/
abbrev attachPt (z : ThirdCircle T w) : FiniteKinkPlumbing.Space (T.sign 1 (T.children 1 w).1) :=
  CoreFramedTubeBridge.explicitAttachMap (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w)
    (T.children 1 w).2 (z, GlobalPlumbingCore.normalZero)

theorem attachPt_boundary (z : ThirdCircle T w) :
    attachPt T w z ∈ FiniteKinkBoundary.boundarySet (T.sign 1 (T.children 1 w).1) :=
  CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _

theorem attachPt_ne_outer (z : ThirdCircle T w) :
    ∀ b, attachPt T w z ≠ FiniteKinkPlumbing.outerMark (T.sign 1 (T.children 1 w).1) b :=
  ThreeStageMeridian.explicitAttach_ne_outerMark _ _ _ _

/-- **The literal time-zero seam.** -/
theorem track_zero_seam (z : ThirdCircle T w) :
    ActualThirdCoreTrack.thirdCoreTrack T w 0 z =
      blockIn T 2 w (FiniteKinkCore.coreDisk (T.sign 2 w) ⟨z, sphere_subset_closedBall z.2⟩) := by
  change blockIn T 1 (T.children 1 w).1
      (FiniteKinkRetraction.homotopyFun (T.sign 1 (T.children 1 w).1) (0, attachPt T w z)) = _
  rw [FiniteKinkRetraction.homotopyFun_zero, ThreeStageMeridian.seam_one]
  congr 1
  change FiniteKinkPlumbing.outerMark (T.sign 2 w)
      (FiniteCorrectedOuterMark.markingTwist (T.sign 2 w) (z, GlobalPlumbingCore.normalZero)) = _
  rw [FiniteCorrectedOuterMark.markingTwist_center, ← FiniteKinkCore.core_outerCircle]

/-- A point of the complement transfers membership along an equality of underlying quotient points. -/
theorem mem_of_val_eq {s : Set (ThreeStageLowSpineComplement T)} {y y' : ThreeStageLowSpineComplement T}
    (h : (y : BlockUnion T) = y') (hy' : y' ∈ s) : y ∈ s := by
  rwa [Subtype.ext h]

/-- The child core lies in `T₃ − C₁₋₂`. -/
theorem core_mem (x : FiniteKinkCore.SourceDisk (T.kinkCount 2 w)) :
    blockIn T 2 w (FiniteKinkCore.coreDisk (T.sign 2 w) x) ∈ threeStagePrefix T \ lowSpine T :=
  ThreeStageMeridian.depth2_mem T w _

/-- **The child core lies in the SAME footprint.** -/
theorem core_mem_saSet (x : FiniteKinkCore.SourceDisk (T.kinkCount 2 w)) :
    (⟨_, core_mem T w x⟩ : ThreeStageLowSpineComplement T) ∈ ThreeStageSmoothAtlas.saSet T (T.children 1 w).1 := by
  by_cases hx : ‖(x : Plane)‖ < FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  · have hint := ActualSeamAtlasNullityDispatch.pushOffInterior_holds _ (T.sign 2 w) x GlobalPlumbingCore.normalZero
      hx (by simp [GlobalPlumbingCore.normalZero, GlobalSelfPlumbing.normalRadius])
    change FiniteNormalPushOff.pushOff (T.sign 2 w) GlobalPlumbingCore.normalZero x ∈ _ at hint
    rw [FiniteNormalPushOff.pushOff_zero] at hint
    exact Or.inl (Or.inl (Or.inr ⟨w, rfl, Or.inl ⟨_, hint, rfl⟩⟩))
  · have hR : ‖(x : Plane)‖ = FiniteKinkPorts.outerRadius (T.kinkCount 2 w) :=
      le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hx)
    let z : ThirdCircle T w := ⟨x, mem_sphere_zero_iff_norm.mpr hR⟩
    have hxz : x = ⟨z, sphere_subset_closedBall z.2⟩ := rfl
    have hseam := track_zero_seam T w z
    have hcm : blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) (z, GlobalPlumbingCore.normalZero)) ∈
        threeStagePrefix T \ lowSpine T := ThreeStageMeridian.depth2_mem T w _
    refine mem_of_val_eq T ?_ (ThreeStageSmoothAtlas.seam_mem_saSet T (T.children 1 w).1 w rfl
      (z, GlobalPlumbingCore.normalZero) (by simp [GlobalPlumbingCore.normalZero, GlobalSelfPlumbing.normalRadius]) hcm)
    change blockIn T 2 w (FiniteKinkCore.coreDisk (T.sign 2 w) x) =
      blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) (z, GlobalPlumbingCore.normalZero))
    rw [hxz, ← track_zero_seam, ← ThreeStageMeridian.seam_one]
    change blockIn T 1 (T.children 1 w).1
      (FiniteKinkRetraction.homotopyFun (T.sign 1 (T.children 1 w).1) (0, attachPt T w z)) = _
    rw [FiniteKinkRetraction.homotopyFun_zero]

/-- The track before the terminal time lies in `T₃ − C₁₋₂`. -/
theorem track_mem (t : I) (z : ThirdCircle T w) (ht : (t : ℝ) < 1) :
    ActualThirdCoreTrack.thirdCoreTrack T w t z ∈ threeStagePrefix T \ lowSpine T := by
  refine ⟨mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨(T.children 1 w).1, _, rfl⟩⟩, ?_⟩
  exact ThreeStageMeridian.child_point_not_mem_lowSpine T _ _
    ((ThreeStageMeridian.track_props _ _ (attachPt_boundary T w z) (attachPt_ne_outer T w z) t).1 ht)

/-- **The track before the terminal time lies in the SAME footprint.** -/
theorem track_mem_saSet (t : I) (z : ThirdCircle T w) (ht : (t : ℝ) < 1) :
    (⟨_, track_mem T w t z ht⟩ : ThreeStageLowSpineComplement T) ∈
      ThreeStageSmoothAtlas.saSet T (T.children 1 w).1 := by
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · have ht0 : t = 0 := Subtype.ext h0.symm
    subst ht0
    exact mem_of_val_eq T (track_zero_seam T w z) (core_mem_saSet T w _)
  · have hint := (ThreeStageMeridian.track_props _ _ (attachPt_boundary T w z) (attachPt_ne_outer T w z) t).2 h0
    exact Or.inl (Or.inl (Or.inl ⟨_, hint, rfl⟩))

/-- The truncation time. -/
def t₁ : ℝ := 1 / 4

theorem t₁_gt : 1 / 8 < t₁ := by norm_num [t₁]

theorem t₁_lt : t₁ < 1 := by norm_num [t₁]

/-- **The ONE map**: the literal child core disk ⊕ the literal original attachment track, into the SAME `ieSet`. -/
def truncC3Map : TruncatedC3Source T w t₁ → ieSet T (T.children 1 w).1
  | Sum.inl x => ⟨⟨_, core_mem T w x⟩, Or.inl (core_mem_saSet T w x)⟩
  | Sum.inr p => ⟨⟨_, track_mem T w p.1.1 p.1.2 (lt_of_le_of_lt p.2 t₁_lt)⟩,
      Or.inl (track_mem_saSet T w p.1.1 p.1.2 (lt_of_le_of_lt p.2 t₁_lt))⟩

theorem truncC3Map_inl (x : FiniteKinkCore.SourceDisk (T.kinkCount 2 w)) :
    fVal T (T.children 1 w).1 (truncC3Map T w (Sum.inl x)) = blockIn T 2 w (FiniteKinkCore.coreDisk (T.sign 2 w) x) :=
  rfl

theorem truncC3Map_inr (p : {p : I × ThirdCircle T w // (p.1 : ℝ) ≤ t₁}) :
    fVal T (T.children 1 w).1 (truncC3Map T w (Sum.inr p)) = ActualThirdCoreTrack.thirdCoreTrack T w p.1.1 p.1.2 :=
  rfl

theorem continuous_thirdCoreTrack :
    Continuous fun p : I × ThirdCircle T w => ActualThirdCoreTrack.thirdCoreTrack T w p.1 p.2 :=
  (blockIn T 1 (T.children 1 w).1).continuous.comp
    ((FiniteKinkRetraction.continuous_homotopyFun _).comp (continuous_fst.prodMk
      ((CoreFramedTubeBridge.explicitAttachMap _ _ _).continuous.comp (continuous_snd.prodMk continuous_const))))

theorem continuous_truncC3Map : Continuous (truncC3Map T w) := by
  refine continuous_sum_dom.mpr ⟨?_, ?_⟩
  · exact (((blockIn T 2 w).continuous.comp (FiniteKinkCore.coreDisk (T.sign 2 w)).continuous).subtype_mk _).subtype_mk _
  · exact (((continuous_thirdCoreTrack T w).comp continuous_subtype_val).subtype_mk _).subtype_mk _

instance compactSpace_source : CompactSpace (TruncatedC3Source T w t₁) := by
  have h1 : CompactSpace (FiniteKinkCore.SourceDisk (T.kinkCount 2 w)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have h2 : CompactSpace {p : I × ThirdCircle T w // (p.1 : ℝ) ≤ t₁} :=
    isCompact_iff_compactSpace.mp
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).isCompact
  infer_instance

/-- The unit-circle point with complex value `z`. -/
def unitPt (z : ℂ) (h : ‖z‖ = 1) : Circle := ⟨z, by simpa [Submonoid.unitSphere] using h⟩

/-- The marked second phase: `-(β : ℂ)` is the second original crossing angle. -/
def betaPt (s : Bool) : Circle := Circle.exp Real.pi * (ActualThirdCoreTrack.crossingAngles s).2

theorem neg_betaPt (s : Bool) : -((betaPt s : Circle) : ℂ) = ((ActualThirdCoreTrack.crossingAngles s).2 : ℂ) := by
  rw [betaPt, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I]
  ring

/-- **Target 1, proved.** -/
theorem truncatedExtendedC3IncidenceTarget_holds : truncatedExtendedC3IncidenceTarget := by
  intro T hT w
  letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
  obtain ⟨z₀, hiff⟩ := ActualThirdCoreTrack.thirdCoreTrackTarget_holds T w
  let s := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  let u : Circle := (ActualThirdCoreTrack.crossingAngles s).1
  let β : Circle := betaPt s
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  have hval : ∀ {a b : ieSet T (T.children 1 w).1}, fVal T _ a = fVal T _ b → a = b := fun h =>
    Subtype.ext (Subtype.ext h)
  -- the marked unit torus is the interior torus, never a depth-two point
  have hunit : ∀ (Z1 Z2 : Circle), fVal T _ (c.toPartialEquiv ((Z1 : ℂ), (Z2 : ℂ))) =
      TorusNeighborhood.innerTorPoint T (T.children 1 w).1 (T.children 1 w).2 (Z1, Z2) := fun Z1 Z2 =>
    ActualIncomingNativeCutNextSpec.incoming_marked_chart_unit T hT (T.children 1 w).1 (T.children 1 w).2 Z1 Z2
  have hdisk : ∀ (Z : Circle × Circle) (x : FiniteKinkCore.SourceDisk (T.kinkCount 2 w)),
      blockIn T 2 w (FiniteKinkCore.coreDisk (T.sign 2 w) x) ≠
        TorusNeighborhood.innerTorPoint T (T.children 1 w).1 (T.children 1 w).2 Z := by
    intro Z x
    rw [← (TorusNeighborhood.innerChart_holds T hT (T.children 1 w).1 (T.children 1 w).2).2.2.2.2.1 Z,
      TorusNeighborhood.innerOpenPoint_eq]
    exact ThreeStageSmoothAtlas.child_ne_parent T w rfl _ _
      (TorusNeighborhood.chart_not_boundary T _ _ _)
  have hy0 : truncC3Map T w (Sum.inr ⟨(⟨1 / 8, by norm_num, by norm_num⟩, z₀), t₁_gt.le⟩) =
      c.toPartialEquiv ((u : ℂ), -(β : ℂ)) := by
    apply hval
    rw [truncC3Map_inr, neg_betaPt, hunit]
    exact (hiff ⟨1 / 8, by norm_num, by norm_num⟩ z₀ _).mpr ⟨rfl, rfl, rfl⟩
  refine ⟨t₁, t₁_gt, t₁_lt, z₀, u, β, truncC3Map T w, compactSpace_source T w, continuous_truncC3Map T w,
    truncC3Map_inl T w, truncC3Map_inr T w, track_zero_seam T w, ?_, hy0, ?_⟩
  · exact Prod.ext rfl (neg_betaPt s)
  · intro z h1 h2 y hy
    let Z1 := unitPt z.1 h1
    let Z2 := unitPt z.2 h2
    have hz : z = ((Z1 : ℂ), (Z2 : ℂ)) := rfl
    have hfv := congrArg (fVal T (T.children 1 w).1) hy
    rw [hz, hunit] at hfv
    rcases y with x | p
    · exact ((hdisk (Z1, Z2) x) hfv.symm).elim
    · rw [truncC3Map_inr] at hfv
      obtain ⟨ht, hz₀, hZ⟩ := (hiff p.1.1 p.1.2 (Z1, Z2)).mp hfv.symm
      refine ⟨?_, ?_⟩
      · rw [hz, neg_betaPt]
        exact Prod.ext (congrArg (fun q : Circle × Circle => ((q.1 : Circle) : ℂ)) hZ)
          (congrArg (fun q : Circle × Circle => ((q.2 : Circle) : ℂ)) hZ)
      · congr 1
        exact Subtype.ext (Prod.ext (Subtype.ext ht) hz₀)

/-- **Target 2 (the real consumer), proved**: root's complete ledger for THIS `f`. -/
theorem truncatedC3LedgerTarget_holds : truncatedC3LedgerTarget := by
  intro T hT w
  letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := ThreeStageSmoothAtlas.lIsManifold (ieFamily T (T.children 1 w).1)
  intro δ ρ hδ0 hδ hρ
  obtain ⟨t, ht, ht1, z₀, u, β, f, hc, hf, hinl, hinr, -, -, hi⟩ := truncatedExtendedC3IncidenceTarget_holds T hT w
  haveI := hc
  exact ⟨t, ht, ht1, z₀, u, β, f, hc, hf, hinl, hinr, hi,
    ActualPhaseLiftCompression.twoLiftOpposingLedgerTarget_holds T hT (T.children 1 w).1 (T.children 1 w).2 u β δ ρ
      hδ0 hδ hρ (TruncatedC3Source T w t) f _ hf hi⟩

theorem truncatedExtendedC3Incidence_exact_consumer : truncatedExtendedC3IncidenceTarget :=
  truncatedExtendedC3IncidenceExactRaw truncatedExtendedC3IncidenceTarget_holds

theorem truncatedC3Ledger_exact_consumer : truncatedC3LedgerTarget :=
  truncatedC3LedgerExactRaw truncatedC3LedgerTarget_holds

end Poincare4D.ActualTruncatedThirdCoreIncidence

#print axioms Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedExtendedC3IncidenceTarget_holds
#print axioms Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedC3LedgerTarget_holds
