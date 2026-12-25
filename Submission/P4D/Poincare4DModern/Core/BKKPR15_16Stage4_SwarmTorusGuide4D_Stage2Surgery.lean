import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage2FillTransfer4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusLocalFill4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4GropeNoSphere4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Reinforcement — Stage-2 Dual-Branch Surgery & `Prop16_2GropePieceControl`
(`BKKPR15_16Stage4_SwarmTorusGuide4D_Stage2Surgery`)

Modular, 0-`sorry` Stage-2 surgery and `Prop16_2GropePieceControl` architecture for the canonical
two-round v4 torus attachment receiver `P1AStage4TorusAttachments_v4_canon`:

1. **Exact Two-Round Control Radius Budgets (`TwoRoundBudgets`)**:
   - Defines `swarmGuideGropeTightRadius η_fill` (`= chainControlRadius (stage4GropeTargetRadius_A3 η_fill) 3`,
     leaving a full 3-link star-union step for Obligation 3's fresh dual neighborhood `O k`) and
     `swarmGuidePieceRadius η_fill` (`= chainControlRadius (swarmGuideGropeTightRadius η_fill) 3`).
   - Proves `stage4LoopFillRadius_A3 η_fill ≤ swarmGuidePieceRadius η_fill` and
     `stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill) ≤ swarmGuidePieceRadius η_fill`, plus
     `swarmGuide_grope_tight_small_of_pieces` (one star-union around the Stage-1 thickening upgrades
     piece-scale Stage-1 + Stage-2 branches to tight height-2 grope control).
2. **Locally-Finite Filling-Disc Open-Complement Thinning (`FillingDiscAvoidance`)**:
   - Directly consumes `swarm_v4_twoRound_filled_cap_thresholds Qv`.
   - Proves that for ANY locally-finite family of selected parallel subcaps within the transferred
     threshold `ε`, the union `Z_fill` of ALL transferred controlled filling discs across ALL cap
     pairs is **closed** (`IsClosed Z_fill`), **disjoint from `Qv.Q.bodyObstacle_v4`**, and hence
     disjoint from every lifted parallel torus `swarmLiftParTorus`; provides the compactness normal
     thinning lemma `swarm_guide_normal_thinning_avoids_closed` to keep Stage-2 necks/bodies inside
     the open complement `Z_fillᶜ`.
3. **Pure Stage-1 Neck Handoff (`SwarmTorusStage1NeckHandoff`)**:
   - Captures ONLY the pure Stage-1 (Obligation 1) output `(δ, B, ρ, t)` with each puncture `(k, j)`
     tagged as `.localFill` (carrying `SwarmLocalPunctureFill`) or `.parallelTorus` (matching
     `SmoothCap4D.swarmParSubCap` along `torusBasisAMap`/`torusBasisBMap`), plus Stage-1 cross-index
     body disjointness, collar clearance, and control diameter; derives `stage1_pw`, `stage1_own`,
     `stage1_foreign`, and `stage1_small`.
4. **Stage-2 Branch Surgery Engines (`Stage2BranchEngines`)**:
   - `swarm_guide_stage2_branch_of_embedded_cap`: unconditional height-1 upgrade of ANY embedded
     `SmoothCap4D b` via `upgrade_embedded_cap_to_height1_A3`.
   - `swarm_guide_stage2_branch_of_punctured_cap`: general multi-puncture Stage-2 resolution
     (BKKPR Prop. 16.2 Step 3) via `SmoothModelSurfaceStage4D.ofMultiPuncturedBase` +
     `smoothModelGropeOne_of_basis_caps`, preserving exact body/open-cap containment, exact framed
     seam intersection with the lower Stage-1 body, and finite top-cap double points.
5. **Global Dual-Branch Stage-2 Assembly & `Prop16_2GropePieceControl` (`Stage2GlobalAssembly`)**:
   - `swarm_guide_stage2_of_embedded_subcaps`: 100% unconditional Stage-2 + `Prop16_2GropePieceControl`
     assembly from `SwarmTorusStage1NeckHandoff` alone when the selected parallel subcaps are
     embedded and mutually separated (plus arbitrary `.localFill` punctures).
   - `swarm_guide_stage2_and_pieceControl`: general Stage-2 + `Prop16_2GropePieceControl` assembly
     from `SwarmTorusStage1NeckHandoff` + `SwarmTorusStage2BranchHandoff` (cleanly isolating the
     two-round cap-separation/tubing branch resolution for non-embedded `.parallelTorus` punctures).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Exact Two-Round Control Radius Budgets -/

section TwoRoundBudgets

/-- Tight height-2 grope target radius leaving a full 3-link star-union step below
`stage4GropeTargetRadius_A3 η_fill` for Obligation 3's fresh dual neighborhood `O k`. -/
def swarmGuideGropeTightRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (stage4GropeTargetRadius_A3 η_fill) 3 (by omega)

/-- Per-piece control radius (Stage-1 thickening and each Stage-2 A/B branch) leaving
a 3-link star-union step below `swarmGuideGropeTightRadius η_fill`. -/
def swarmGuidePieceRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (swarmGuideGropeTightRadius η_fill) 3 (by omega)

lemma swarmGuideGropeTightRadius_one_lipschitz (η_fill : ControlRadius) :
    ∀ x y : HalfLine,
      |swarmGuideGropeTightRadius η_fill x - swarmGuideGropeTightRadius η_fill y| ≤ dist x y :=
  chainControlRadius_one_lipschitz _ (by omega)

lemma swarmGuideGropeTightRadius_eq_div (η_fill : ControlRadius) (t : HalfLine) :
    swarmGuideGropeTightRadius η_fill t = stage4GropeTargetRadius_A3 η_fill t / 12 := by
  unfold swarmGuideGropeTightRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
  norm_num

lemma swarmGuidePieceRadius_eq_div (η_fill : ControlRadius) (t : HalfLine) :
    swarmGuidePieceRadius η_fill t = stage4GropeTargetRadius_A3 η_fill t / 144 := by
  unfold swarmGuidePieceRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (swarmGuideGropeTightRadius_one_lipschitz η_fill),
    swarmGuideGropeTightRadius_eq_div]
  ring

lemma swarmGuideGropeTightRadius_le_target (η_fill : ControlRadius) (t : HalfLine) :
    swarmGuideGropeTightRadius η_fill t ≤ stage4GropeTargetRadius_A3 η_fill t :=
  chainControlRadius_le_self _ (by omega) t

/-- The transferred filling-disc radius `stage4LoopFillRadius_A3 η_fill` (`= target / 384`) sits
strictly inside `swarmGuidePieceRadius η_fill` (`= target / 144`). -/
lemma swarmGuide_loopFill_le_pieceRadius (η_fill : ControlRadius) (t : HalfLine) :
    stage4LoopFillRadius_A3 η_fill t ≤ swarmGuidePieceRadius η_fill t := by
  unfold stage4LoopFillRadius_A3 stage4CapSepRadius_A3
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (chainControlRadius_one_lipschitz _ (by omega)),
    chainControlRadius_eq_div_of_one_lipschitz _ (stage4GropeTargetRadius_one_lipschitz_A3 η_fill),
    swarmGuidePieceRadius_eq_div]
  have hpos : 0 < stage4GropeTargetRadius_A3 η_fill t := (stage4GropeTargetRadius_A3 η_fill).pos t
  norm_num
  linarith

/-- Any radius bounded by `stage4TwoRoundEta_v4 η_fill` sits well inside `swarmGuidePieceRadius η_fill`. -/
lemma swarmGuide_twoRoundEta_le_pieceRadius (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤ swarmGuidePieceRadius η_fill t := by
  have h1 := swarmTorusTwoRoundChainBudget η_fill t
  have h2 :
      chainControlRadius
        (chainControlRadius
          (chainControlRadius
            (chainControlRadius (stage4GropeTargetRadius_A3 η_fill) 3 (by omega))
            3 (by omega)) 3 (by omega)) 3 (by omega) t ≤
        swarmGuidePieceRadius η_fill t :=
    (chainControlRadius_le_self _ (by omega) t).trans (chainControlRadius_le_self _ (by omega) t)
  exact h1.trans h2

lemma swarmGuide_twoRound_capSep_le_pieceRadius (η_fill : ControlRadius) (t : HalfLine) :
    stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ swarmGuidePieceRadius η_fill t := by
  have h1 : stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ stage4TwoRoundEta_v4 η_fill t :=
    (chainControlRadius_le_self _ (by omega) t).trans
      (stage4TargetRadius_lt_etaFill_A3 (stage4TwoRoundEta_v4 η_fill) t).le
  exact h1.trans (swarmGuide_twoRoundEta_le_pieceRadius η_fill t)

lemma swarmGuide_twoRound_loopFill_le_pieceRadius (η_fill : ControlRadius) (t : HalfLine) :
    stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ swarmGuidePieceRadius η_fill t :=
  (chainControlRadius_le_self _ (by omega) t).trans
    (swarmGuide_twoRound_capSep_le_pieceRadius η_fill t)

lemma swarmGuide_twoRound_piece_le_pieceRadius (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ swarmGuidePieceRadius η_fill t :=
  (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
    (swarmGuide_twoRoundEta_le_pieceRadius η_fill t)

/-- Any `FramedDiskBoundary` has a canonical attaching point, hence nonempty range. -/
lemma swarmGuide_boundary_range_nonempty {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) : (Set.range b.map).Nonempty := by
  let p : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  exact ⟨b.map p, p, rfl⟩

/-- Height-1 grope `bodyCarrier` equals its stage thickening. -/
lemma swarmGuide_height1_bodyCarrier_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b 1) :
    G.bodyCarrier = G.stage.toThickened.thickening :=
  subset_antisymm
    (union_subset (union_subset Subset.rfl (iUnion_subset G.stage.toThickened.basisA_subset))
      (iUnion_subset G.stage.toThickened.basisB_subset))
    (subset_union_left.trans subset_union_left)

/-- Height-1 grope `openCapsCarrier` is contained in its `carrier`. -/
lemma swarmGuide_height1_openCaps_subset_carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b 1) :
    G.openCapsCarrier ⊆ G.carrier := by
  rintro y (hA | hB)
  · rcases mem_iUnion.mp hA with ⟨l, ⟨p, _, rfl⟩⟩
    exact Or.inr (Or.inl (mem_iUnion.mpr ⟨l, ⟨p, rfl⟩⟩))
  · rcases mem_iUnion.mp hB with ⟨l, ⟨p, _, rfl⟩⟩
    exact Or.inr (Or.inr (mem_iUnion.mpr ⟨l, ⟨p, rfl⟩⟩))

/-- One star-union around the Stage-1 thickening yields the tight height-2 grope diameter
`swarmGuideGropeTightRadius η_fill` (leaving a 3-link star-union step for Obligation 3!). -/
theorem swarmGuide_grope_tight_small_of_pieces
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {b : FramedDiskBoundary M K} {η_fill : ControlRadius}
    {S : SmoothModelSurfaceStage4D b} (A : Stage2BasisAttachments S)
    (hStage1 : HasControlDiameter r (swarmGuidePieceRadius η_fill) S.toThickened.thickening)
    (hBranchA : ∀ j : Fin S.toThickened.genus,
      HasControlDiameter r (swarmGuidePieceRadius η_fill)
        ((A.A j).bodyCarrier ∪ (A.A j).openCapsCarrier))
    (hBranchB : ∀ j : Fin S.toThickened.genus,
      HasControlDiameter r (swarmGuidePieceRadius η_fill)
        ((A.B j).bodyCarrier ∪ (A.B j).openCapsCarrier)) :
    HasControlDiameter r (swarmGuideGropeTightRadius η_fill)
      (A.grope.bodyCarrier ∪ A.grope.openCapsCarrier) := by
  let idx := Fin S.toThickened.genus ⊕ Fin S.toThickened.genus
  let piece : idx → Set M := Sum.elim
    (fun j => (A.A j).bodyCarrier ∪ (A.A j).openCapsCarrier)
    (fun j => (A.B j).bodyCarrier ∪ (A.B j).openCapsCarrier)
  have hPieceSmall : ∀ i : idx, HasControlDiameter r (swarmGuidePieceRadius η_fill) (piece i) := by
    rintro (j | j)
    · exact hBranchA j
    · exact hBranchB j
  have hPieceMeet : ∀ i : idx, (S.toThickened.thickening ∩ piece i).Nonempty := by
    rintro (j | j)
    · obtain ⟨y, hy⟩ := swarmGuide_boundary_range_nonempty (S.toThickened.basisA j)
      exact ⟨y, S.toThickened.basisA_subset j hy,
        Or.inl ((A.A j).stage.toThickened.bdry_subset.trans
          (subset_union_left.trans subset_union_left) hy)⟩
    · obtain ⟨y, hy⟩ := swarmGuide_boundary_range_nonempty (S.toThickened.basisB j)
      exact ⟨y, S.toThickened.basisB_subset j hy,
        Or.inl ((A.B j).stage.toThickened.bdry_subset.trans
          (subset_union_left.trans subset_union_left) hy)⟩
  have hStar : HasControlDiameter r (swarmGuideGropeTightRadius η_fill)
      (S.toThickened.thickening ∪ ⋃ i : idx, piece i) :=
    hasControlDiameter_star_union hStage1 hPieceSmall hPieceMeet
  refine hStar.mono ?_
  rintro y (((hyS | hyA) | hyB) | (hOA | hOB))
  · exact Or.inl hyS
  · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
    exact Or.inr (mem_iUnion.mpr ⟨Sum.inl j, Or.inl hj⟩)
  · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
    exact Or.inr (mem_iUnion.mpr ⟨Sum.inr j, Or.inl hj⟩)
  · rcases mem_iUnion.mp hOA with ⟨j, hj⟩
    exact Or.inr (mem_iUnion.mpr ⟨Sum.inl j, Or.inr hj⟩)
  · rcases mem_iUnion.mp hOB with ⟨j, hj⟩
    exact Or.inr (mem_iUnion.mpr ⟨Sum.inr j, Or.inr hj⟩)

end TwoRoundBudgets

/-! ## Section 2: Locally-Finite Transferred Filling-Disc Open-Complement Thinning -/

section FillingDiscAvoidance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Compactness normal-thinning lemma: if a continuous thickened family `F : X × ClosedD2 → M`
over a compact base `X` has zero-slice disjoint from a closed obstacle `Z`, then all sufficiently
small normal widths stay inside the open complement `Zᶜ`. -/
theorem swarm_guide_normal_thinning_avoids_closed
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : C(X × ClosedD2, M)) {Z : Set M} (hZ : IsClosed Z)
    (hCore : ∀ x : X, F (x, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ Z) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (x : X) (v : ClosedD2), ‖(v : Euc 2)‖ < ρ₀ → F (x, v) ∉ Z := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S : Set (X × ClosedD2) := F ⁻¹' Z
  have hS_closed : IsClosed S := hZ.preimage F.continuous
  by_cases hS : S.Nonempty
  · let Φ : X × ClosedD2 → ℝ := fun p => ‖(p.2 : Euc 2)‖
    have hΦ : Continuous Φ := (continuous_subtype_val.comp continuous_snd).norm
    obtain ⟨p, hp, hmin⟩ := hS_closed.isCompact.exists_isMinOn hS hΦ.continuousOn
    have hpos : 0 < Φ p := by
      by_contra! hle
      have hp0 : (p.2 : Euc 2) = 0 := norm_le_zero_iff.mp hle
      have hp' : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        Prod.ext rfl (Subtype.ext hp0)
      have hmem : F p ∈ Z := hp
      rw [hp'] at hmem
      exact hCore p.1 hmem
    exact ⟨Φ p, hpos, fun x v hv hmem => (not_lt_of_ge (hmin hmem)) hv⟩
  · exact ⟨1, zero_lt_one, fun x v _ hmem => hS ⟨(x, v), hmem⟩⟩

/-- A locally-finite selection of parallel subcaps within an offset threshold `ε`
(e.g. from `swarm_v4_twoRound_filled_cap_thresholds Qv`). -/
structure SwarmSelectedParSubcapFamily
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P)
    (ε : SwarmV4CapLabel Qv → ℝ) where
  Idx : Type
  label : Idx → SwarmV4CapLabel Qv
  finite_fiber : ∀ k : Qv.Q.S.κ, {a : Idx | (label a).1 = k}.Finite
  sgn : Idx → Bool
  offset : Idx → ℝ
  width : Idx → ℝ
  offset_le : ∀ a, |offset a| ≤ 1 / 2
  offset_lt : ∀ a, |offset a| < ε (label a)
  width_pos : ∀ a, 0 < width a
  width_le : ∀ a, width a ≤ 1 / 32

/-- The actual parallel subcap framing associated to a selected index `a`. -/
abbrev SwarmSelectedParSubcapFamily.cap
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P}
    {ε : SwarmV4CapLabel Qv → ℝ} (F : SwarmSelectedParSubcapFamily Qv ε) (a : F.Idx) :=
  (Qv.capSmooth (F.label a).1 (F.label a).2).swarmParSubCap
    (F.sgn a) (F.offset_le a) (F.width_pos a) (F.width_le a)

/-- **Locally-Finite Transferred Filling-Disc Open-Complement Theorem**:
Directly consumes `swarm_v4_twoRound_filled_cap_thresholds Qv`, obtaining a uniform threshold
`ε : SwarmV4CapLabel Qv → ℝ` (`0 < ε i ≤ 1/4`) such that for ANY selected parallel subcap family
`F` within `ε`, every pair `(a, b)` admits a genuine controlled `SwarmFilledPairing` at
`stage4LoopFillRadius_A3 η_fill` avoiding `Qv.Q.bodyObstacle_v4`, AND the combined union `Z_fill`
of ALL selected filling discs across ALL pairs `(a, b)` is **closed** (`IsClosed Z_fill`) and
**disjoint from `Qv.Q.bodyObstacle_v4`** (hence disjoint from every `swarmLiftParTorus`!). -/
theorem swarm_guide_twoRound_filled_union_closed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P) :
    ∃ ε : SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      ∀ (F : SwarmSelectedParSubcapFamily Qv ε),
        ∃ (pair : ∀ a b : F.Idx,
            SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
              (F.cap a).disc.core (F.cap b).disc.core
              {p : ClosedD2 × ClosedD2 |
                (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
              (fun p => manifoldTransverseSign4D P.orient
                (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc)
                p.1.1 p.2.1))
          (Z_fill : Set M),
          IsClosed Z_fill ∧
          Disjoint Z_fill Qv.Q.bodyObstacle_v4 ∧
          (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
              (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
              (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
            ∃ D : C(ClosedD2, M),
              (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
                whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                  p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                  ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
              Set.range D ⊆ Z_fill ∧
              HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (Set.range D)) ∧
          (∀ (hLift : SwarmCliffordModelLiftEq Qv) (l : Qv.Q.S.κ) (sgn : Bool)
              {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
            Disjoint
              ((swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)
              Z_fill) := by
  classical
  obtain ⟨ε, hε, hThresh⟩ := swarm_v4_twoRound_filled_cap_thresholds Qv
  refine ⟨ε, hε, fun F => ?_⟩
  have hPairNE (a b : F.Idx) :
      Nonempty (SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
        (F.cap a).disc.core (F.cap b).disc.core
        {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1)) :=
    hThresh (F.label a) (F.label b) (F.sgn a) (F.sgn b)
      (F.offset_le a) (F.offset_le b) (F.width_pos a) (F.width_pos b)
      (F.width_le a) (F.width_le b) (F.offset_lt a) (F.offset_lt b)
  let pair (a b : F.Idx) := Classical.choice (hPairNE a b)
  let S_ab (a b : F.Idx) :=
    {p : ClosedD2 × ClosedD2 |
      (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
      (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
  choose D_ab hD_bdry hD_disj hD_small using fun a b (p : S_ab a b) => (pair a b).fill p
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  -- Anchor every pair's union of filling discs on `Qv.Q.transverseSurface (F.label a).1`:
  let U_pair (ab : F.Idx × F.Idx) : Set M := ⋃ p : S_ab ab.1 ab.2, Set.range (D_ab ab.1 ab.2 p)
  have hCap_sub_car (a : F.Idx) :
      Set.range (F.cap a).disc.core ⊆ (Qv.Q.transverseSurface (F.label a).1).carrier :=
    ((F.cap a).disc.range_core_subset.trans
      ((Qv.capSmooth (F.label a).1 (F.label a).2).swarmParSubCap_range_subset
        (F.sgn a) (F.offset_le a) (F.width_pos a) (F.width_le a))).trans
      (Qv.swarm_cap_range_sub_carrier (F.label a).1 (F.label a).2)
  have hD_meets_car (a b : F.Idx) (p : S_ab a b) :
      (Set.range (D_ab a b p) ∩ (Qv.Q.transverseSurface (F.label a).1).carrier).Nonempty := by
    refine ⟨D_ab a b p (boundaryS1ToD2 basePointS1), ⟨boundaryS1ToD2 basePointS1, rfl⟩, ?_⟩
    rw [hD_bdry a b p basePointS1]
    have h0 : (basePointS1 : Euc 2) 1 = 0 := by rfl
    have h1 : (basePointS1 : Euc 2) 0 = 1 := by rfl
    have heq : whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
        p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
        ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) basePointS1 =
        (F.cap a).disc.core p.1.1 := by
      simp only [whitneySegLoop, ContinuousMap.coe_mk, h0, le_refl, ↓reduceIte]
      congr 1; apply Subtype.ext
      simp [closedD2Seg, h1]
    rw [heq]
    exact hCap_sub_car a ⟨p.1.1, rfl⟩
  -- For a fixed `a`, only finitely many `b` have `S_ab a b` nonempty (by `Qv.Q.transverse_lf`!):
  have hFin_b (a : F.Idx) : {b : F.Idx | (S_ab a b).Nonempty}.Finite := by
    have hcar_cpt : IsCompact (Qv.Q.transverseSurface (F.label a).1).carrier :=
      (Qv.Q.transverseSurface (F.label a).1).isCompact_carrier
    have hFin_k : {k : Qv.Q.S.κ |
        ((Qv.Q.transverseSurface (F.label a).1).carrier ∩
          (Qv.Q.transverseSurface k).carrier).Nonempty}.Finite := by
      choose U hU_nhds hU_fin using fun x => Qv.Q.transverse_lf x
      obtain ⟨s, hs⟩ := hcar_cpt.elim_nhds_subcover U (fun x _ => hU_nhds x)
      refine (s.finite_toSet.biUnion fun x _ => hU_fin x).subset ?_
      rintro k ⟨y, hy1, hy2⟩
      obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp (hs.2 hy1)
      exact mem_biUnion hx ⟨y, hy2, hyU⟩
    refine (hFin_k.biUnion fun k _ => F.finite_fiber k).subset ?_
    rintro b ⟨p, hp⟩
    refine mem_biUnion ?_ rfl
    exact ⟨(F.cap a).disc.core p.1, hCap_sub_car a ⟨p.1, rfl⟩,
      hp.2 ▸ hCap_sub_car b ⟨p.2, rfl⟩⟩
  -- Show `U_pair` is locally finite using `locallyFinite_of_proper_r_proximity` on `Qv.Q.transverse_lf`!
  let U_k (k : Qv.Q.S.κ) : Set M :=
    ⋃ (a : {a : F.Idx // (F.label a).1 = k}),
      ⋃ (b : {b : F.Idx // (S_ab a.1 b).Nonempty}), U_pair (a.1, b.1)
  have hUk_cpt (k : Qv.Q.S.κ) : IsCompact (U_k k) := by
    have : Finite {a : F.Idx // (F.label a).1 = k} := (F.finite_fiber k).to_subtype
    refine isCompact_iUnion fun a => ?_
    have : Finite {b : F.Idx // (S_ab a.1 b).Nonempty} := (hFin_b a.1).to_subtype
    refine isCompact_iUnion fun b => ?_
    have : Finite (S_ab a.1 b.1) := (pair a.1 b.1).finite.to_subtype
    exact isCompact_iUnion fun p => isCompact_range (D_ab a.1 b.1 p).continuous
  have hUk_lf : LocallyFinite U_k := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic (stage4LoopFillRadius_A3 η_fill) R
    refine ⟨R + C, ?_⟩
    intro k x hx hxr
    rcases mem_iUnion.mp hx with ⟨a, ha⟩
    rcases mem_iUnion.mp ha with ⟨b, hb⟩
    rcases mem_iUnion.mp hb with ⟨p, hp⟩
    obtain ⟨y, hyD, hyCar⟩ := hD_meets_car a.1 b.1 p
    have hd := (hD_small a.1 b.1 p x hp y hyD).le.trans (hC _ hxr)
    have hd' : |(r x).1 - (r y).1| ≤ C := by simpa [Subtype.dist_eq, Real.dist_eq] using hd
    exact ⟨y, a.2 ▸ hyCar, by linarith [(abs_le.mp hd').1]⟩
  let Z_fill : Set M := ⋃ k : Qv.Q.S.κ, U_k k
  have hZ_closed : IsClosed Z_fill := hUk_lf.isClosed_iUnion fun k => (hUk_cpt k).isClosed
  have hZ_disj : Disjoint Z_fill Qv.Q.bodyObstacle_v4 :=
    disjoint_iUnion_left.mpr fun k =>
      disjoint_iUnion_left.mpr fun a =>
        disjoint_iUnion_left.mpr fun b =>
          disjoint_iUnion_left.mpr fun p => hD_disj a.1 b.1 p
  refine ⟨pair, Z_fill, hZ_closed, hZ_disj, ?_, ?_⟩
  · intro a b p
    refine ⟨D_ab a b p, hD_bdry a b p, ?_, hD_small a b p⟩
    have hne : (S_ab a b).Nonempty := ⟨p.1, p.2⟩
    exact (subset_iUnion (fun p' : S_ab a b => Set.range (D_ab a b p')) p).trans
      ((subset_iUnion (fun b' : {b' : F.Idx // (S_ab a b').Nonempty} => U_pair (a, b'.1)) ⟨b, hne⟩).trans
        ((subset_iUnion (fun a' : {a' : F.Idx // (F.label a').1 = (F.label a).1} =>
            ⋃ (b' : {b' : F.Idx // (S_ab a'.1 b').Nonempty}), U_pair (a'.1, b'.1)) ⟨a, rfl⟩).trans
          (subset_iUnion U_k (F.label a).1)))
  · intro hLift l sgn α ρ hα hρ0 hρ
    refine hZ_disj.symm.mono_left ?_
    exact (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).subset_body_union_puncture.trans
      ((subset_iUnion (fun m => (Qv.Q.transverseSurface m).body.thickening ∪
        Set.range (Qv.Q.torusPuncture m).framing) l).trans subset_union_right)

end FillingDiscAvoidance

/-! ## Section 3: Pure Stage-1 Neck Handoff (`SwarmTorusStage1NeckHandoff`) -/

section Stage1Handoff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Pure Stage-1 classification of each puncture `(k, j)` attached to a separated base family:
either a `.localFill` handle inside a locally injective neighborhood of puncture `(C k).u j`,
or a `.parallelTorus` neck whose A/B basis loops match `SmoothCap4D.swarmParSubCap` at `(l, sgn, α, ρ_par)`. -/
inductive SwarmStage1PunctureKind
    (Qv : P1APreparedStage3Output_v4 η P)
    {k : Qv.Q.S.κ} (C : P1APunctureChoice_piece Qv.Q k) (δ : C.Sizes)
    (F : Euc4 → M) (t : P1ATorusChartPieces_piece C δ F) (j : Fin C.g) where
  | localFill
      (V : Set Euc4)
      (fill : SwarmLocalPunctureFill (stage3WhitneyObstacle P Qv.Q.S.F') F V (C.u j) (δ.1 j)
        (C.size_pos δ j) (C.size_in δ j))
      (htorus_eq : t.torusMap j = fill.torusMap)
      (hlocal_disj_retained :
        Disjoint
          (F '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - C.u j‖ < δ.1 j ∧ (p.2 : Euc 2) ∈ OpenD2}))
          (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l, δ.1 l ≤ ‖(p.1 : Euc 2) - C.u l‖})))
      (hlocal_disj_otherTor : ∀ l : Fin C.g, l ≠ j →
        Disjoint
          (F '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - C.u j‖ < δ.1 j ∧ (p.2 : Euc 2) ∈ OpenD2}))
          (t.torusMap l '' modelPuncturedTorus4D))
      (hlocal_own_collar :
        Disjoint
          (F '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - C.u j‖ < δ.1 j ∧ (p.2 : Euc 2) ∈ OpenD2}))
          ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf))
      (hlocal_foreign_collar : ∀ m : Qv.Q.S.κ, m ≠ k →
        Disjoint
          (F '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - C.u j‖ < δ.1 j ∧ (p.2 : Euc 2) ∈ OpenD2}))
          (Set.range (Qv.Q.S.outerCollar m).collarMap))
      (hlocal_small :
        HasControlDiameter r (stage4LoopFillRadius_A3 η)
          (F '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - C.u j‖ < δ.1 j ∧ (p.2 : Euc 2) ∈ OpenD2})))
  | parallelTorus
      (l : Qv.Q.S.κ) (sgn : Bool) (α ρ_par : ℝ)
      (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
      (hbasisA : ∀ p : attachingRegion,
        t.torusMap j (torusBasisAMap p) =
          ((Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
            sgn (show |8 * α| ≤ 1 / 2 by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
            hρ0 hρ).disc.framing p.1)
      (hbasisB : ∀ p : attachingRegion,
        t.torusMap j (torusBasisBMap p) =
          ((Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
            sgn (show |-(8 * α)| ≤ 1 / 2 by
              rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
            hρ0 hρ).disc.framing p.1)

/-- **Pure Stage-1 Neck Insertion Handoff (`SwarmTorusStage1NeckHandoff`)**:
Captures the exact output of Obligation 1 (Stage-1 neck insertion) with ZERO Stage-2 surgery
assumptions smuggled inside. Compatible directly with `SwarmTorusBaseControl4D`,
`SwarmTorusAmbientCharts4D`, `SwarmTorusLocalFill4D`, and `SwarmTorusTubeGlue4D`. -/
structure SwarmTorusStage1NeckHandoff
    (Qv : P1APreparedStage3Output_v4 η P)
    (_hLift : SwarmCliffordModelLiftEq Qv) where
  δ : ∀ k : Qv.Q.S.κ, (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).Sizes
  B : P1ASeparatedBaseFamilies_piece Qv.Q
        (fun k => Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k) δ
  ρ : ∀ k : Qv.Q.S.κ, (B.base k).Thinning
  t : ∀ k : Qv.Q.S.κ, P1ATorusChartPieces_piece
        (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k) (δ k) ((B.base k).F (ρ k))
  torus_disj_foreign_base : ∀ k l : Qv.Q.S.κ, k ≠ l →
    Disjoint (⋃ j, (t k).torusMap j '' modelPuncturedTorus4D) (B.swarmRetainedBase ρ l)
  torus_pw_cross : Pairwise fun k l : Qv.Q.S.κ =>
    Disjoint (⋃ j, (t k).torusMap j '' modelPuncturedTorus4D)
      (⋃ j, (t l).torusMap j '' modelPuncturedTorus4D)
  torus_own_collar : ∀ k j,
    Disjoint ((t k).torusMap j '' modelPuncturedTorus4D)
      ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf)
  torus_foreign_collar : ∀ k l, k ≠ l → ∀ j,
    Disjoint ((t k).torusMap j '' modelPuncturedTorus4D)
      (Set.range (Qv.Q.S.outerCollar l).collarMap)
  torus_small : ∀ k j,
    HasControlDiameter r (stage4LoopFillRadius_A3 η)
      ((t k).torusMap j '' modelPuncturedTorus4D)
  kind : ∀ k j, SwarmStage1PunctureKind Qv
    (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k) (δ k) ((B.base k).F (ρ k)) (t k) j
  /-- Local-fill open balls are pairwise disjoint across distinct local-fill punctures (same or
  different index `k`) and avoid foreign Stage-1 thickenings. -/
  localFill_pw : ∀ k₁ j₁ k₂ j₂, (⟨k₁, j₁⟩ : Σ k, Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g) ≠ ⟨k₂, j₂⟩ →
    match kind k₁ j₁, kind k₂ j₂ with
    | .localFill .., .localFill .. =>
        Disjoint
          ((B.base k₁).F (ρ k₁) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k₁).u j₁‖ < (δ k₁).1 j₁ ∧
            (p.2 : Euc 2) ∈ OpenD2}))
          ((B.base k₂).F (ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k₂).u j₂‖ < (δ k₂).1 j₂ ∧
            (p.2 : Euc 2) ∈ OpenD2}))
    | _, _ => True
  localFill_disj_foreign_stage1 : ∀ k l, k ≠ l → ∀ j,
    match kind k j with
    | .localFill .. =>
        Disjoint
          ((B.base k).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j‖ < (δ k).1 j ∧
            (p.2 : Euc 2) ∈ OpenD2}))
          (B.swarmRetainedBase ρ l ∪ ⋃ j', (t l).torusMap j' '' modelPuncturedTorus4D)
    | _ => True

namespace SwarmTorusStage1NeckHandoff

variable {Qv : P1APreparedStage3Output_v4 η P}
  {hLift : SwarmCliffordModelLiftEq Qv}

/-- The canonical Stage-1 puncture choice family. -/
abbrev C (_S1 : SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    P1APunctureChoice_piece Qv.Q k :=
  Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k

variable (S1 : SwarmTorusStage1NeckHandoff Qv hLift)

/-- The assembled Stage-1 punctured tubing for each label `k`. -/
def T (k : Qv.Q.S.κ) : Stage1PuncturedTubing (Qv.Q.S.b_W k)
    ((Qv.Q.S.outerCollar k).collarMap '' outerCollarInnerOpen) :=
  P1ATorusChartPieces_piece.tubing (S1.B.base k) (S1.ρ k) (S1.t k)

lemma stage1_thickening_eq (k : Qv.Q.S.κ) :
    (S1.T k).stage.toThickened.thickening =
      S1.B.swarmRetainedBase S1.ρ k ∪ ⋃ j, (S1.t k).torusMap j '' modelPuncturedTorus4D :=
  S1.B.swarmStage1_eq S1.ρ k (S1.t k)

lemma stage1_pw :
    Pairwise (Disjoint on fun k => (S1.T k).stage.toThickened.thickening) :=
  S1.B.swarmStage1_pw S1.ρ S1.t S1.torus_disj_foreign_base S1.torus_pw_cross

lemma stage1_own (k : Qv.Q.S.κ) :
    Disjoint ((S1.T k).stage.toThickened.thickening \ Set.range (Qv.Q.S.b_W k).map)
      ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) :=
  S1.B.swarmStage1_own S1.ρ k (S1.t k) (S1.torus_own_collar k)

lemma stage1_foreign (k l : Qv.Q.S.κ) (hkl : k ≠ l) :
    Disjoint (S1.T k).stage.toThickened.thickening
      (Set.range (Qv.Q.S.outerCollar l).collarMap) :=
  S1.B.swarmStage1_foreign S1.ρ k l hkl (S1.t k) (S1.torus_foreign_collar k l hkl)

lemma stage1_small_capSep (k : Qv.Q.S.κ) :
    HasControlDiameter r (stage4CapSepRadius_A3 η) (S1.T k).stage.toThickened.thickening :=
  S1.B.swarmStage1_small S1.ρ k (S1.t k) (S1.torus_small k)

/-- Exact genus and basis-boundary identifications from `ofMultiPuncturedBase` for `S1.T k`. -/
lemma stage1_basis_props (k : Qv.Q.S.κ) :
    ∃ hG : (S1.T k).stage.toThickened.genus = (S1.C k).g,
      (S1.T k).stage.toThickened.thickening =
        S1.B.swarmRetainedBase S1.ρ k ∪ ⋃ j, (S1.t k).torusMap j '' modelPuncturedTorus4D ∧
      (∀ (j : Fin (S1.C k).g) (p : attachingRegion),
        ((S1.T k).stage.toThickened.basisA (j.cast hG.symm)).map p =
          (S1.t k).torusMap j (torusBasisAMap p)) ∧
      (∀ (j : Fin (S1.C k).g) (p : attachingRegion),
        ((S1.T k).stage.toThickened.basisB (j.cast hG.symm)).map p =
          (S1.t k).torusMap j (torusBasisBMap p)) :=
  (SmoothModelSurfaceStage4D.ofMultiPuncturedBase
    (S1.T k).hg (S1.T k).u (S1.T k).δ (S1.T k).hδ0 (S1.T k).hu_in (S1.T k).hu_disj
    (S1.T k).F (S1.T k).UF (S1.T k).hUF_open (S1.T k).hF_cd (S1.T k).hF_bij
    (S1.T k).hF_dom (S1.T k).hF_inj (S1.T k).hF_K (S1.T k).hF_b
    (S1.T k).torusMap (S1.T k).torusOpenDom (S1.T k).htor_open (S1.T k).htor_cd
    (S1.T k).htor_bij (S1.T k).htor_dom (S1.T k).htor_inj (S1.T k).htor_pw (S1.T k).htor_K
    (S1.T k).seamParam (S1.T k).hseam_glue (S1.T k).hbase_inter_torus (S1.T k).hseam_open).property

end SwarmTorusStage1NeckHandoff

end Stage1Handoff

/-! ## Section 4: Stage-2 Branch Surgery Engines -/

section Stage2BranchEngines

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Transport a `SmoothCap4D` across a boundary equality. -/
def swarmGuideCapCastBoundary {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) : SmoothCap4D b₂ :=
  h ▸ C

@[simp] lemma swarmGuideCapCastBoundary_framing {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    (swarmGuideCapCastBoundary h C).disc.framing = C.disc.framing := by subst h; rfl

@[simp] lemma swarmGuideCapCastBoundary_doublePoints {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    (swarmGuideCapCastBoundary h C).disc.doublePoints = C.disc.doublePoints := by subst h; rfl

/-- **Stage-2 Branch Engine A (Embedded-Cap Height-1 Upgrade)**:
Upgrades ANY embedded `SmoothCap4D b` whose open cap avoids a lower body `S_lower` (containing
`Set.range b.map`) into a literal height-1 `SmoothModelGrope4D b 1` inside `Set.range C.disc.framing`,
with exact framed seam `G.bodyCarrier ∩ S_lower = Set.range b.map`, open caps inside
`C.disc.framing '' handleInterior`, and zero top-cap double points. -/
theorem swarm_guide_stage2_branch_of_embedded_cap
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    {S_lower : Set M} (hb_sub : Set.range b.map ⊆ S_lower)
    (hOpen_disj : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) S_lower) :
    ∃ G : SmoothModelGrope4D b 1,
      G.carrier ⊆ Set.range C.disc.framing ∧
      G.bodyCarrier ∩ S_lower = Set.range b.map ∧
      G.openCapsCarrier ⊆ C.disc.framing '' handleInterior ∧
      (∀ l, (G.childA l).disc.doublePoints.Finite) ∧
      (∀ l, (G.childB l).disc.doublePoints.Finite) := by
  obtain ⟨G, _, hG_car, hG_body, hG_caps, _, _, hdpA, hdpB, _⟩ :=
    upgrade_embedded_cap_to_height1_A3 C hInj
  have hOpen_sub : G.openCapsCarrier ⊆ G.capsCarrier :=
    union_subset_union (iUnion_mono fun _ => image_subset_range _ _)
      (iUnion_mono fun _ => image_subset_range _ _)
  refine ⟨G, hG_car, ?_, hOpen_sub.trans hG_caps,
    fun l => by rw [hdpA l]; exact Set.finite_empty,
    fun l => by rw [hdpB l]; exact Set.finite_empty⟩
  refine subset_antisymm ?_ ?_
  · rintro y ⟨hyB, hyS⟩
    by_contra hnot
    exact Set.disjoint_left.mp hOpen_disj (hG_body ⟨hyB, hnot⟩) hyS
  · intro y hy
    exact ⟨(G.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy,
      hb_sub hy⟩

/-- **Stage-2 Branch Engine B (General Multi-Puncture BKKPR Prop. 16.2 Step 3 Resolution)**:
Given a Stage-2 cap `C : SmoothCap4D b` whose core/framing is embedded outside `g ≥ 1` pairwise
disjoint interior punctures `(u j, δ j)` with smooth attached genus-1 tori `torusMap j` (e.g.
glued via smooth necks to parallel copies of transverse tori) and finite-double-point top caps
`(CA j, CB j)` on each torus's A/B basis loops avoiding the new Stage-2 body, assembles a literal
`G : SmoothModelGrope4D b 1` with:
- exact `G.bodyCarrier = puncturedCap ∪ ⋃ j, torusMap j '' modelPuncturedTorus4D`,
- exact framed seam `G.bodyCarrier ∩ S_lower = Set.range b.map`,
- exact `G.openCapsCarrier = (⋃ j, openCap (CA j)) ∪ (⋃ j, openCap (CB j))`,
- finite top-cap double points for all A and B top caps. -/
theorem swarm_guide_stage2_branch_of_punctured_cap
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b)
    {g : ℕ} (hg : 1 ≤ g)
    (u : Fin g → Euc2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hu_in : ∀ j, ‖u j‖ + δ j < 1)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (hC_inj : Set.InjOn C.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}))
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K)
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      C.disc.extMap (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - u j‖ = δ j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ C.disc.extMap (handleToEuc4 p) ∈ W ∧
        W ⊆ C.disc.extMap '' (handleToEuc4 '' (handleInterior ∩
              {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc2) - u l‖})) ∪
            (torusMap j '' modelPuncturedTorus4DInt) ∪
            C.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩
              {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})))
    (bA bB : Fin g → FramedDiskBoundary M K)
    (hbA_eq : ∀ j (p : attachingRegion), (bA j).map p = torusMap j (torusBasisAMap p))
    (hbB_eq : ∀ j (p : attachingRegion), (bB j).map p = torusMap j (torusBasisBMap p))
    (CA : ∀ j, SmoothCap4D (bA j)) (CB : ∀ j, SmoothCap4D (bB j))
    (hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖}) ∪
        ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
    (hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖}) ∪
        ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
    (hCA_fin : ∀ j, (CA j).disc.doublePoints.Finite)
    (hCB_fin : ∀ j, (CB j).disc.doublePoints.Finite)
    {S_lower : Set M} (hb_sub : Set.range b.map ⊆ S_lower)
    (hC_open_lower : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S_lower)
    (htor_lower : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) S_lower) :
    ∃ G : SmoothModelGrope4D b 1,
      G.bodyCarrier =
        C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ∪
        ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D ∧
      G.bodyCarrier ∩ S_lower = Set.range b.map ∧
      G.openCapsCarrier =
        (⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      (∀ l, (G.childA l).disc.doublePoints.Finite) ∧
      (∀ l, (G.childB l).disc.doublePoints.Finite) := by
  classical
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  have hDom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ U_bij := by
    rintro _ ⟨p, _, rfl⟩
    exact hUbij_sub ⟨p, trivial, rfl⟩
  have hBaseEq :
      C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}) =
        C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} := by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C.disc.extMap_eq p).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C.disc.extMap_eq p⟩
  have hC_K : Disjoint
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖})) K := by
    rw [hBaseEq]
    exact C.disc.disjoint_K.mono_left (Set.image_subset_range _ _)
  have hC_b : ∀ p : attachingRegion, C.disc.extMap (handleToEuc4 p.1) = b.map p := fun p =>
    (C.disc.extMap_eq p.1).trans (C.disc.agrees_boundary p)
  let S_sub := SmoothModelSurfaceStage4D.ofMultiPuncturedBase hg u δ hδ0 hu_in hu_disj
    C.disc.extMap U_bij hUbij_open C.disc.contMDiff_extMap.contMDiffOn hUbij hDom hC_inj hC_K hC_b
    torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
    seamParam hseam_glue hbase_inter_torus hseam_open
  let S : SmoothModelSurfaceStage4D b := S_sub.val
  obtain ⟨hG_eq, hThick_eq, hBasisA_eq, hBasisB_eq⟩ := S_sub.property
  have hCastA (j : Fin S.toThickened.genus) : bA (j.cast hG_eq) = S.toThickened.basisA j := by
    apply framedDiskBoundary_ext_map; funext p
    have h1 := hbA_eq (j.cast hG_eq) p
    have h2 := hBasisA_eq (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
    rw [hcast] at h2
    exact h1.trans h2.symm
  have hCastB (j : Fin S.toThickened.genus) : bB (j.cast hG_eq) = S.toThickened.basisB j := by
    apply framedDiskBoundary_ext_map; funext p
    have h1 := hbB_eq (j.cast hG_eq) p
    have h2 := hBasisB_eq (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
    rw [hcast] at h2
    exact h1.trans h2.symm
  let CA' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisA j) :=
    swarmGuideCapCastBoundary (hCastA j) (CA (j.cast hG_eq))
  let CB' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisB j) :=
    swarmGuideCapCastBoundary (hCastB j) (CB (j.cast hG_eq))
  have hCA'_disj (j : Fin S.toThickened.genus) :
      Disjoint ((CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening := by
    rw [hThick_eq, swarmGuideCapCastBoundary_framing]
    exact hCA_disj (j.cast hG_eq)
  have hCB'_disj (j : Fin S.toThickened.genus) :
      Disjoint ((CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening := by
    rw [hThick_eq, swarmGuideCapCastBoundary_framing]
    exact hCB_disj (j.cast hG_eq)
  let G : SmoothModelGrope4D b 1 := smoothModelGropeOne_of_basis_caps S CA' CB' hCA'_disj hCB'_disj
  have hBodyEq : G.bodyCarrier =
      C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ∪
      ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D := by
    rw [swarmGuide_height1_bodyCarrier_eq]
    change S.toThickened.thickening = _
    rw [hThick_eq, hBaseEq]
  refine ⟨G, hBodyEq, ?_, ?_,
    fun l => by simpa only [G, smoothModelGropeOne_of_basis_caps, CA', swarmGuideCapCastBoundary_doublePoints]
      using hCA_fin (l.cast hG_eq),
    fun l => by simpa only [G, smoothModelGropeOne_of_basis_caps, CB', swarmGuideCapCastBoundary_doublePoints]
      using hCB_fin (l.cast hG_eq)⟩
  · refine subset_antisymm ?_ ?_
    · rintro y ⟨hyB, hyS⟩
      rw [hBodyEq] at hyB
      rcases hyB with ⟨p, _, rfl⟩ | hyTor
      · by_cases hp : (p.1 : Euc2) ∈ OpenD2
        · exact (Set.disjoint_left.mp hC_open_lower ⟨p, hp, rfl⟩ hyS).elim
        · have hpn : ‖(p.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
              (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
          exact ⟨q, (C.disc.agrees_boundary q).symm⟩
      · rcases mem_iUnion.mp hyTor with ⟨j, hj⟩
        exact (Set.disjoint_left.mp (htor_lower j) hj hyS).elim
    · intro y hy
      exact ⟨(G.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy,
        hb_sub hy⟩
  · change (⋃ j : Fin S.toThickened.genus,
        (CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
      (⋃ j : Fin S.toThickened.genus,
        (CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) = _
    congr 1
    · ext y; simp only [mem_iUnion, CA', swarmGuideCapCastBoundary_framing]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j.cast hG_eq, hj⟩
      · rintro ⟨j, hj⟩
        refine ⟨j.cast hG_eq.symm, ?_⟩
        have hcast : (j.cast hG_eq.symm).cast hG_eq = j := Fin.ext rfl
        rwa [hcast]
    · ext y; simp only [mem_iUnion, CB', swarmGuideCapCastBoundary_framing]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j.cast hG_eq, hj⟩
      · rintro ⟨j, hj⟩
        refine ⟨j.cast hG_eq.symm, ?_⟩
        have hcast : (j.cast hG_eq.symm).cast hG_eq = j := Fin.ext rfl
        rwa [hcast]

end Stage2BranchEngines

/-! ## Section 5: Dual-Branch Stage-2 Global Assembly & `Prop16_2GropePieceControl` -/

section Stage2GlobalAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Explicit Stage-2 branch resolution handoff for `.parallelTorus` punctures of a pure Stage-1
neck handoff `S1` (`.localFill` punctures are already upgraded automatically by `SwarmLocalPunctureFill`!).
Each branch is built via `swarm_guide_stage2_branch_of_embedded_cap` (when embedded) or
`swarm_guide_stage2_branch_of_punctured_cap` (when resolved by BKKPR Prop. 16.2 Steps 2–3). -/
structure SwarmTorusStage2BranchHandoff
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P}
    {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (η_branch : ControlRadius) where
  GA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    SmoothModelGrope4D ((S1.T k).stage.toThickened.basisA j) 1
  GB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    SmoothModelGrope4D ((S1.T k).stage.toThickened.basisB j) 1
  seamA : ∀ k j,
    (GA k j).bodyCarrier ∩ (S1.T k).stage.toThickened.thickening =
      Set.range ((S1.T k).stage.toThickened.basisA j).map
  seamB : ∀ k j,
    (GB k j).bodyCarrier ∩ (S1.T k).stage.toThickened.thickening =
      Set.range ((S1.T k).stage.toThickened.basisB j).map
  branchBodiesDisjoint_global :
    Pairwise fun (x y : Σ k : Qv.Q.S.κ,
        Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) =>
      Disjoint
        (Sum.elim (fun j => (GA x.1 j).bodyCarrier) (fun j => (GB x.1 j).bodyCarrier) x.2)
        (Sum.elim (fun j => (GA y.1 j).bodyCarrier) (fun j => (GB y.1 j).bodyCarrier) y.2)
  branchBodyDisjointForeignStage1 : ∀ k l, k ≠ l →
    ∀ i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus,
      Disjoint
        (Sum.elim (fun j => (GA k j).bodyCarrier) (fun j => (GB k j).bodyCarrier) i)
        (S1.T l).stage.toThickened.thickening
  openCapsAvoidAllBodies : ∀ (k l : Qv.Q.S.κ)
    (i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus),
    Disjoint
      (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
      ((S1.T l).stage.toThickened.thickening ∪
        (⋃ j, (GA l j).bodyCarrier) ∪ (⋃ j, (GB l j).bodyCarrier))
  finiteAA : ∀ k j l, ((GA k j).childA l).disc.doublePoints.Finite
  finiteAB : ∀ k j l, ((GA k j).childB l).disc.doublePoints.Finite
  finiteBA : ∀ k j l, ((GB k j).childA l).disc.doublePoints.Finite
  finiteBB : ∀ k j l, ((GB k j).childB l).disc.doublePoints.Finite
  branchOwnCollar : ∀ k
    (i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus),
    Disjoint
      (Sum.elim (fun j => (GA k j).bodyCarrier ∪ (GA k j).openCapsCarrier)
        (fun j => (GB k j).bodyCarrier ∪ (GB k j).openCapsCarrier) i)
      ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf)
  branchForeignCollar : ∀ k l, k ≠ l →
    ∀ i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus,
      Disjoint
        (Sum.elim (fun j => (GA k j).bodyCarrier ∪ (GA k j).openCapsCarrier)
          (fun j => (GB k j).bodyCarrier ∪ (GB k j).openCapsCarrier) i)
        (Set.range (Qv.Q.S.outerCollar l).collarMap)
  branchSmall : ∀ k
    (i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus),
    HasControlDiameter r η_branch
      (Sum.elim (fun j => (GA k j).bodyCarrier ∪ (GA k j).openCapsCarrier)
        (fun j => (GB k j).bodyCarrier ∪ (GB k j).openCapsCarrier) i)

/-- Ambient carrier envelope for the A-branch of Stage-1 puncture `(k, j)`: the local filling
open ball for `.localFill`, or the range of the parallel A-subcap framing for `.parallelTorus`. -/
noncomputable def SwarmTorusStage1NeckHandoff.branchEnvA
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) : Set M :=
  match S1.kind k j with
  | .localFill .. =>
      (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u j‖ < (S1.δ k).1 j ∧ (p.2 : Euc 2) ∈ OpenD2})
  | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
      let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      Set.range ((Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
        sgn hA8 hρ0 hρ).disc.framing

/-- Ambient carrier envelope for the B-branch of Stage-1 puncture `(k, j)`: the local filling
open ball for `.localFill`, or the range of the parallel B-subcap framing for `.parallelTorus`. -/
noncomputable def SwarmTorusStage1NeckHandoff.branchEnvB
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) : Set M :=
  match S1.kind k j with
  | .localFill .. =>
      (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k).u j‖ < (S1.δ k).1 j ∧ (p.2 : Euc 2) ∈ OpenD2})
  | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
      let hB8 : |-(8 * α)| ≤ 1 / 2 := by
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      Set.range ((Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
        sgn hB8 hρ0 hρ).disc.framing

/-- **Master Dual-Branch Stage-2 & `Prop16_2GropePieceControl` Assembler**:
Given `S1 : SwarmTorusStage1NeckHandoff Qv hLift` and
`S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)`,
builds literal `A : ∀ k, Stage2BasisAttachments (S1.T k).stage`, literal
`Prop16_2GropePieceControl Qv.Q.toOG_twoRound S1.T A`, AND the tighter
`swarmGuideGropeTightRadius η_fill` carrier control required by Obligation 3 (`FreshDualHGeom`). -/
theorem swarm_guide_stage2_and_pieceControl
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)) :
    ∃ A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (S1.T k).stage,
      (∀ k, (A k).A = S2.GA k) ∧
      (∀ k, (A k).B = S2.GB k) ∧
      (∀ k, (A k).grope.bodyCarrier =
        (S1.T k).stage.toThickened.thickening ∪
          (⋃ j, (S2.GA k j).bodyCarrier) ∪ (⋃ j, (S2.GB k j).bodyCarrier)) ∧
      (∀ k, (A k).grope.openCapsCarrier =
        (⋃ j, (S2.GA k j).openCapsCarrier) ∪ (⋃ j, (S2.GB k j).openCapsCarrier)) ∧
      Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound S1.T A) ∧
      (∀ k, HasControlDiameter r (swarmGuideGropeTightRadius η_fill)
        ((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier)) := by
  let A (k : Qv.Q.S.κ) : Stage2BasisAttachments (S1.T k).stage := {
    A := S2.GA k
    B := S2.GB k
    seamA := S2.seamA k
    seamB := S2.seamB k
    branchBodiesDisjoint := fun i₁ i₂ hne =>
      @S2.branchBodiesDisjoint_global ⟨k, i₁⟩ ⟨k, i₂⟩
        (fun h => hne (eq_of_heq (Sigma.mk.inj h).2))
    openCapsAvoidBody := fun i => S2.openCapsAvoidAllBodies k k i
    finiteAA := S2.finiteAA k
    finiteAB := S2.finiteAB k
    finiteBA := S2.finiteBA k
    finiteBB := S2.finiteBB k }
  have hStage1Small (k : Qv.Q.S.κ) :
      HasControlDiameter r (swarmGuidePieceRadius η_fill) (S1.T k).stage.toThickened.thickening :=
    hasControlDiameter_mono_radius (swarmGuide_twoRound_capSep_le_pieceRadius η_fill)
      (S1.stage1_small_capSep k)
  have hTight (k : Qv.Q.S.κ) :
      HasControlDiameter r (swarmGuideGropeTightRadius η_fill)
        ((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier) :=
    swarmGuide_grope_tight_small_of_pieces (A k) (hStage1Small k)
      (fun j => S2.branchSmall k (.inl j)) (fun j => S2.branchSmall k (.inr j))
  refine ⟨A, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ⟨?_⟩, hTight⟩
  refine {
    bodyPairwise := fun k l hkl => ?_
    openCapsAvoidForeignBody := fun k l hkl => ?_
    bodyAvoidOwnExterior := fun k => ?_
    openCapsAvoidOwnExterior := fun k => ?_
    bodyAndOpenCapsAvoidForeignCollar := fun k l hkl => ?_
    small := fun k =>
      hasControlDiameter_mono_radius (swarmGuideGropeTightRadius_le_target η_fill) (hTight k) }
  · change Disjoint
      ((S1.T k).stage.toThickened.thickening ∪ (⋃ j, (S2.GA k j).bodyCarrier) ∪ (⋃ j, (S2.GB k j).bodyCarrier))
      ((S1.T l).stage.toThickened.thickening ∪ (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier))
    have hK_L1 : Disjoint (S1.T k).stage.toThickened.thickening (S1.T l).stage.toThickened.thickening :=
      S1.stage1_pw hkl
    have hK_LA : Disjoint (S1.T k).stage.toThickened.thickening (⋃ j, (S2.GA l j).bodyCarrier) :=
      disjoint_iUnion_right.mpr fun j => (S2.branchBodyDisjointForeignStage1 l k hkl.symm (.inl j)).symm
    have hK_LB : Disjoint (S1.T k).stage.toThickened.thickening (⋃ j, (S2.GB l j).bodyCarrier) :=
      disjoint_iUnion_right.mpr fun j => (S2.branchBodyDisjointForeignStage1 l k hkl.symm (.inr j)).symm
    have hKA_L : Disjoint (⋃ j, (S2.GA k j).bodyCarrier)
        ((S1.T l).stage.toThickened.thickening ∪ (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier)) :=
      disjoint_iUnion_left.mpr fun j =>
        Disjoint.union_right
          (Disjoint.union_right (S2.branchBodyDisjointForeignStage1 k l hkl (.inl j))
            (disjoint_iUnion_right.mpr fun j' =>
              @S2.branchBodiesDisjoint_global ⟨k, .inl j⟩ ⟨l, .inl j'⟩ (fun h => hkl (congrArg Sigma.fst h))))
          (disjoint_iUnion_right.mpr fun j' =>
            @S2.branchBodiesDisjoint_global ⟨k, .inl j⟩ ⟨l, .inr j'⟩ (fun h => hkl (congrArg Sigma.fst h)))
    have hKB_L : Disjoint (⋃ j, (S2.GB k j).bodyCarrier)
        ((S1.T l).stage.toThickened.thickening ∪ (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier)) :=
      disjoint_iUnion_left.mpr fun j =>
        Disjoint.union_right
          (Disjoint.union_right (S2.branchBodyDisjointForeignStage1 k l hkl (.inr j))
            (disjoint_iUnion_right.mpr fun j' =>
              @S2.branchBodiesDisjoint_global ⟨k, .inr j⟩ ⟨l, .inl j'⟩ (fun h => hkl (congrArg Sigma.fst h))))
          (disjoint_iUnion_right.mpr fun j' =>
            @S2.branchBodiesDisjoint_global ⟨k, .inr j⟩ ⟨l, .inr j'⟩ (fun h => hkl (congrArg Sigma.fst h)))
    exact Disjoint.union_left
      (Disjoint.union_left (Disjoint.union_right (Disjoint.union_right hK_L1 hK_LA) hK_LB) hKA_L)
      hKB_L
  · change Disjoint ((⋃ j, (S2.GA k j).openCapsCarrier) ∪ (⋃ j, (S2.GB k j).openCapsCarrier))
      ((S1.T l).stage.toThickened.thickening ∪ (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier))
    exact Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => S2.openCapsAvoidAllBodies k l (.inl j))
      (disjoint_iUnion_left.mpr fun j => S2.openCapsAvoidAllBodies k l (.inr j))
  · have hA_own : Disjoint (⋃ j, (S2.GA k j).bodyCarrier)
        ((Qv.Q.toOG_twoRound.outerCollar k).collarMap '' outerCollarClosedHalf) :=
      disjoint_iUnion_left.mpr fun j => (S2.branchOwnCollar k (.inl j)).mono_left subset_union_left
    have hB_own : Disjoint (⋃ j, (S2.GB k j).bodyCarrier)
        ((Qv.Q.toOG_twoRound.outerCollar k).collarMap '' outerCollarClosedHalf) :=
      disjoint_iUnion_left.mpr fun j => (S2.branchOwnCollar k (.inr j)).mono_left subset_union_left
    exact ((S1.stage1_own k).union_left (hA_own.union_left hB_own)).mono_left (by
      rintro y ⟨((hyS | hyA) | hyB), hnot⟩
      · exact Or.inl ⟨hyS, hnot⟩
      · exact Or.inr (Or.inl hyA)
      · exact Or.inr (Or.inr hyB))
  · change Disjoint ((⋃ j, (S2.GA k j).openCapsCarrier) ∪ (⋃ j, (S2.GB k j).openCapsCarrier)) _
    exact Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => (S2.branchOwnCollar k (.inl j)).mono_left subset_union_right)
      (disjoint_iUnion_left.mpr fun j => (S2.branchOwnCollar k (.inr j)).mono_left subset_union_right)
  · have hA_for : Disjoint (⋃ j, (S2.GA k j).bodyCarrier ∪ (S2.GA k j).openCapsCarrier)
        (Set.range (Qv.Q.toOG_twoRound.outerCollar l).collarMap) :=
      disjoint_iUnion_left.mpr fun j => S2.branchForeignCollar k l hkl (.inl j)
    have hB_for : Disjoint (⋃ j, (S2.GB k j).bodyCarrier ∪ (S2.GB k j).openCapsCarrier)
        (Set.range (Qv.Q.toOG_twoRound.outerCollar l).collarMap) :=
      disjoint_iUnion_left.mpr fun j => S2.branchForeignCollar k l hkl (.inr j)
    refine ((S1.stage1_foreign k l hkl).union_left (hA_for.union_left hB_for)).mono_left ?_
    rintro y (((hyS | hyA) | hyB) | (hOA | hOB))
    · exact Or.inl hyS
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
      exact Or.inr (Or.inl (mem_iUnion.mpr ⟨j, Or.inl hj⟩))
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
      exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩))
    · rcases mem_iUnion.mp hOA with ⟨j, hj⟩
      exact Or.inr (Or.inl (mem_iUnion.mpr ⟨j, Or.inr hj⟩))
    · rcases mem_iUnion.mp hOB with ⟨j, hj⟩
      exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩))

/-- **Unconditional Embedded-Subcap Stage-2 & `Prop16_2GropePieceControl` Constructor**:
When every `.parallelTorus` puncture of `S1 : SwarmTorusStage1NeckHandoff Qv hLift` has embedded
and mutually separated parallel subcaps (avoiding all Stage-1 thickenings, local-fill balls, and
other parallel subcaps), constructs `SwarmTorusStage2BranchHandoff S1` — and hence literal
`Stage2BasisAttachments`, `Prop16_2GropePieceControl`, and tight grope control — 100%
unconditionally using `SwarmLocalPunctureFill` + `upgrade_embedded_cap_to_height1_A3`. -/
theorem swarm_guide_stage2_of_embedded_subcaps
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P}
    {hLift : SwarmCliffordModelLiftEq Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (hLoopLe : ∀ t, stage4LoopFillRadius_A3 η t ≤ η_branch t)
    -- Helper predicate returning the ambient carrier set for each `(k, j, isB)` branch:
    (hParInj : ∀ k j, match S1.kind k j with
      | .localFill .. => True
      | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
          let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          let hB8 : |-(8 * α)| ≤ 1 / 2 := by
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          Function.Injective ((Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
            sgn hA8 hρ0 hρ).disc.framing ∧
          Function.Injective ((Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
            sgn hB8 hρ0 hρ).disc.framing)
    (hParOpenDisjStage1 : ∀ k j m, match S1.kind k j with
      | .localFill .. => True
      | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
          let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          let hB8 : |-(8 * α)| ≤ 1 / 2 := by
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          let CA := (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
            sgn hA8 hρ0 hρ
          let CB := (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
            sgn hB8 hρ0 hρ
          Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
            (S1.T m).stage.toThickened.thickening ∧
          Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
            (S1.T m).stage.toThickened.thickening ∧
          (m ≠ k → Disjoint (Set.range CA.disc.framing) (S1.T m).stage.toThickened.thickening) ∧
          (m ≠ k → Disjoint (Set.range CB.disc.framing) (S1.T m).stage.toThickened.thickening))
    (hParDisjLocal : ∀ k₁ j₁ k₂ j₂, match S1.kind k₁ j₁, S1.kind k₂ j₂ with
      | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _, .localFill .. =>
          let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          let hB8 : |-(8 * α)| ≤ 1 / 2 := by
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          let CA := (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
            sgn hA8 hρ0 hρ
          let CB := (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
            sgn hB8 hρ0 hρ
          let LB := (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2})
          Disjoint (Set.range CA.disc.framing) LB ∧ Disjoint (Set.range CB.disc.framing) LB
      | _, _ => True)
    (hParPairwise : ∀ k₁ j₁ k₂ j₂, match S1.kind k₁ j₁, S1.kind k₂ j₂ with
      | .parallelTorus l₁ sgn₁ α₁ ρ₁ hα₁ hρ₁0 hρ₁ _ _,
        .parallelTorus l₂ sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ _ _ =>
          let hA₁ : |8 * α₁| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          let hB₁ : |-(8 * α₁)| ≤ 1 / 2 := by
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          let hA₂ : |8 * α₂| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          let hB₂ : |-(8 * α₂)| ≤ 1 / 2 := by
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          let CA₁ := (Qv.capSmooth l₁ (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l₁).symm))).swarmParSubCap
            sgn₁ hA₁ hρ₁0 hρ₁
          let CB₁ := (Qv.capSmooth l₁ (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l₁).symm))).swarmParSubCap
            sgn₁ hB₁ hρ₁0 hρ₁
          let CA₂ := (Qv.capSmooth l₂ (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l₂).symm))).swarmParSubCap
            sgn₂ hA₂ hρ₂0 hρ₂
          let CB₂ := (Qv.capSmooth l₂ (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l₂).symm))).swarmParSubCap
            sgn₂ hB₂ hρ₂0 hρ₂
          Disjoint (Set.range CA₁.disc.framing) (Set.range CB₂.disc.framing) ∧
          ((⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩ →
            Disjoint (Set.range CA₁.disc.framing) (Set.range CA₂.disc.framing) ∧
            Disjoint (Set.range CB₁.disc.framing) (Set.range CB₂.disc.framing))
      | _, _ => True) :
    ∃ (S2 : SwarmTorusStage2BranchHandoff S1 η_branch)
      (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g),
      (∀ k j, (S2.GA k j).carrier ⊆ S1.branchEnvA k (j.cast (hG_eq k))) ∧
      (∀ k j, (S2.GB k j).carrier ⊆ S1.branchEnvB k (j.cast (hG_eq k))) := by
  classical
  -- Extract genus equality and basis identifications per `k`:
  choose hG_eq hThick_eq hBasisA_eq hBasisB_eq using fun k => S1.stage1_basis_props k
  -- For each `(k, j : Fin (S1.T k).stage.toThickened.genus)`, build `(GA k j, GB k j)` together with
  -- explicit ambient envelopes `EnvA k j`, `EnvB k j` containing their carriers!
  have hBuild (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
      ∃ (GA : SmoothModelGrope4D ((S1.T k).stage.toThickened.basisA j) 1)
        (GB : SmoothModelGrope4D ((S1.T k).stage.toThickened.basisB j) 1),
        GA.bodyCarrier ∩ (S1.T k).stage.toThickened.thickening =
          Set.range ((S1.T k).stage.toThickened.basisA j).map ∧
        GB.bodyCarrier ∩ (S1.T k).stage.toThickened.thickening =
          Set.range ((S1.T k).stage.toThickened.basisB j).map ∧
        Disjoint GA.carrier GB.carrier ∧
        Disjoint GA.openCapsCarrier (S1.T k).stage.toThickened.thickening ∧
        Disjoint GB.openCapsCarrier (S1.T k).stage.toThickened.thickening ∧
        (∀ l, (GA.childA l).disc.doublePoints.Finite) ∧
        (∀ l, (GA.childB l).disc.doublePoints.Finite) ∧
        (∀ l, (GB.childA l).disc.doublePoints.Finite) ∧
        (∀ l, (GB.childB l).disc.doublePoints.Finite) ∧
        (match S1.kind k (j.cast (hG_eq k)) with
         | .localFill .. =>
             let LB := (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
               ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (hG_eq k))‖ < (S1.δ k).1 (j.cast (hG_eq k)) ∧
               (p.2 : Euc 2) ∈ OpenD2})
             GA.carrier ⊆ LB ∧ GB.carrier ⊆ LB
         | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
             let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
             let hB8 : |-(8 * α)| ≤ 1 / 2 := by
               rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
             let CA := (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
               sgn hA8 hρ0 hρ
             let CB := (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
               sgn hB8 hρ0 hρ
             GA.carrier ⊆ Set.range CA.disc.framing ∧ GB.carrier ⊆ Set.range CB.disc.framing) := by
    let j0 : Fin (S1.C k).g := j.cast (hG_eq k)
    have hcast : j0.cast (hG_eq k).symm = j := Fin.ext rfl
    generalize hk : S1.kind k j0 = kind0
    cases kind0 with
    | localFill V fill htor_eq hret hoth _ _ _ =>
      have hbA : fill.bA = (S1.T k).stage.toThickened.basisA j := by
        apply framedDiskBoundary_ext_map; funext p
        have h1 := fill.hbA_map p
        have h2 := hBasisA_eq k j0 p
        rw [hcast, htor_eq] at h2
        exact h1.trans h2.symm
      have hbB : fill.bB = (S1.T k).stage.toThickened.basisB j := by
        apply framedDiskBoundary_ext_map; funext p
        have h1 := fill.hbB_map p
        have h2 := hBasisB_eq k j0 p
        rw [hcast, htor_eq] at h2
        exact h1.trans h2.symm
      let GA := grope1CastBoundary hbA fill.GA
      let GB := grope1CastBoundary hbB fill.GB
      have hGA_car_eq : GA.carrier = fill.GA.carrier := grope1CastBoundary_carrier hbA fill.GA
      have hGB_car_eq : GB.carrier = fill.GB.carrier := grope1CastBoundary_carrier hbB fill.GB
      have hGA_body_eq : GA.bodyCarrier = fill.GA.bodyCarrier := grope1CastBoundary_bodyCarrier hbA fill.GA
      have hGB_body_eq : GB.bodyCarrier = fill.GB.bodyCarrier := grope1CastBoundary_bodyCarrier hbB fill.GB
      have hGA_open_eq : GA.openCapsCarrier = fill.GA.openCapsCarrier :=
        grope1CastBoundary_openCapsCarrier hbA fill.GA
      have hGB_open_eq : GB.openCapsCarrier = fill.GB.openCapsCarrier :=
        grope1CastBoundary_openCapsCarrier hbB fill.GB
      refine ⟨GA, GB, ?_, ?_, ?_, ?_, ?_,
        grope1CastBoundary_finiteA hbA fill.GA fill.hGA_finA,
        grope1CastBoundary_finiteB hbA fill.GA fill.hGA_finB,
        grope1CastBoundary_finiteA hbB fill.GB fill.hGB_finA,
        grope1CastBoundary_finiteB hbB fill.GB fill.hGB_finB,
        ⟨hGA_car_eq ▸ fill.hGA_sub, hGB_car_eq ▸ fill.hGB_sub⟩⟩
      · rw [hGA_body_eq, hThick_eq k]
        refine subset_antisymm ?_ ?_
        · rintro y ⟨hyB, hyRet | hyTorU⟩
          · exact (Set.disjoint_left.mp hret (fill.hGA_sub (Or.inl hyB)) hyRet).elim
          · rcases mem_iUnion.mp hyTorU with ⟨l, hyTor⟩
            by_cases hlj : l = j0
            · rw [hlj, htor_eq] at hyTor
              have hmem : y ∈ fill.GA.bodyCarrier ∩ fill.torusMap '' modelPuncturedTorus4D := ⟨hyB, hyTor⟩
              rw [fill.hGA_seam, hbA] at hmem; exact hmem
            · exact (Set.disjoint_left.mp (hoth l hlj) (fill.hGA_sub (Or.inl hyB)) hyTor).elim
        · intro y hy
          have h1 : y ∈ fill.GA.bodyCarrier := by
            rw [← hGA_body_eq]
            exact ((GA.stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) hy)
          have h2 := (S1.T k).stage.toThickened.basisA_subset j hy
          rw [hThick_eq k] at h2; exact ⟨h1, h2⟩
      · rw [hGB_body_eq, hThick_eq k]
        refine subset_antisymm ?_ ?_
        · rintro y ⟨hyB, hyRet | hyTorU⟩
          · exact (Set.disjoint_left.mp hret (fill.hGB_sub (Or.inl hyB)) hyRet).elim
          · rcases mem_iUnion.mp hyTorU with ⟨l, hyTor⟩
            by_cases hlj : l = j0
            · rw [hlj, htor_eq] at hyTor
              have hmem : y ∈ fill.GB.bodyCarrier ∩ fill.torusMap '' modelPuncturedTorus4D := ⟨hyB, hyTor⟩
              rw [fill.hGB_seam, hbB] at hmem; exact hmem
            · exact (Set.disjoint_left.mp (hoth l hlj) (fill.hGB_sub (Or.inl hyB)) hyTor).elim
        · intro y hy
          have h1 : y ∈ fill.GB.bodyCarrier := by
            rw [← hGB_body_eq]
            exact ((GB.stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) hy)
          have h2 := (S1.T k).stage.toThickened.basisB_subset j hy
          rw [hThick_eq k] at h2; exact ⟨h1, h2⟩
      · rw [hGA_car_eq, hGB_car_eq]; exact fill.hGA_GB_disj
      · rw [hGA_open_eq, hThick_eq k]
        refine Disjoint.union_right
          (hret.mono_left ((swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub))
          (disjoint_iUnion_right.mpr fun l => ?_)
        by_cases hlj : l = j0
        · rw [hlj, htor_eq]; exact fill.hGA_openCaps_disj_torus
        · exact (hoth l hlj).mono_left
            ((swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub)
      · rw [hGB_open_eq, hThick_eq k]
        refine Disjoint.union_right
          (hret.mono_left ((swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub))
          (disjoint_iUnion_right.mpr fun l => ?_)
        by_cases hlj : l = j0
        · rw [hlj, htor_eq]; exact fill.hGB_openCaps_disj_torus
        · exact (hoth l hlj).mono_left
            ((swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub)
    | parallelTorus l sgn α ρ_par hα hρ0 hρ hbasisA hbasisB =>
      have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hB8 : |-(8 * α)| ≤ 1 / 2 := by
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      let CA0 := (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
        sgn hA8 hρ0 hρ
      let CB0 := (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
        sgn hB8 hρ0 hρ
      have hInj_pair := hParInj k j0
      rw [hk] at hInj_pair
      have hOpen_k := hParOpenDisjStage1 k j0 k
      rw [hk] at hOpen_k
      have hPw_self := hParPairwise k j0 k j0
      rw [hk] at hPw_self
      have hbA : ((preparedCapBoundary (Qv.Q.transverseSurface l)
            (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubDisc sgn hA8 hρ0 hρ) =
          (S1.T k).stage.toThickened.basisA j := by
        apply framedDiskBoundary_ext_map; funext p
        have h1 := CA0.disc.agrees_boundary p
        have h2 := hbasisA p
        have h3 := hBasisA_eq k j0 p
        rw [hcast] at h3
        exact h1.symm.trans (h2.symm.trans h3.symm)
      have hbB : ((preparedCapBoundary (Qv.Q.transverseSurface l)
            (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubDisc sgn hB8 hρ0 hρ) =
          (S1.T k).stage.toThickened.basisB j := by
        apply framedDiskBoundary_ext_map; funext p
        have h1 := CB0.disc.agrees_boundary p
        have h2 := hbasisB p
        have h3 := hBasisB_eq k j0 p
        rw [hcast] at h3
        exact h1.symm.trans (h2.symm.trans h3.symm)
      let CA := swarmGuideCapCastBoundary hbA CA0
      let CB := swarmGuideCapCastBoundary hbB CB0
      have hCA_fr : CA.disc.framing = CA0.disc.framing := swarmGuideCapCastBoundary_framing hbA CA0
      have hCB_fr : CB.disc.framing = CB0.disc.framing := swarmGuideCapCastBoundary_framing hbB CB0
      obtain ⟨GA, hGA_car, hGA_seam, hGA_open, hGA_fA, hGA_fB⟩ :=
        swarm_guide_stage2_branch_of_embedded_cap CA
          (hCA_fr ▸ hInj_pair.1)
          ((S1.T k).stage.toThickened.basisA_subset j)
          (hCA_fr ▸ hOpen_k.1)
      obtain ⟨GB, hGB_car, hGB_seam, hGB_open, hGB_fA, hGB_fB⟩ :=
        swarm_guide_stage2_branch_of_embedded_cap CB
          (hCB_fr ▸ hInj_pair.2)
          ((S1.T k).stage.toThickened.basisB_subset j)
          (hCB_fr ▸ hOpen_k.2.1)
      rw [hCA_fr] at hGA_car hGA_open
      rw [hCB_fr] at hGB_car hGB_open
      refine ⟨GA, GB, hGA_seam, hGB_seam, hPw_self.1.mono hGA_car hGB_car,
        hOpen_k.1.mono_left (hGA_open.trans (Set.image_mono (by exact fun _ hp => hp.1))),
        hOpen_k.2.1.mono_left (hGB_open.trans (Set.image_mono (by exact fun _ hp => hp.1))),
        hGA_fA, hGA_fB, hGB_fA, hGB_fB, hGA_car, hGB_car⟩
  choose GA GB hSeamA hSeamB hGAB_disj hOA_own hOB_own hfAA hfAB hfBA hfBB hEnv using hBuild
  -- Helper: ambient envelope disjointness across distinct punctures `(k₁, a') ≠ (k₂, b')`:
  have hCarDisj_diff : ∀ (k₁ k₂ : Qv.Q.S.κ)
      (a : Fin (S1.T k₁).stage.toThickened.genus)
      (b : Fin (S1.T k₂).stage.toThickened.genus),
      (⟨k₁, a.cast (hG_eq k₁)⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, b.cast (hG_eq k₂)⟩ →
      Disjoint (GA k₁ a).carrier (GA k₂ b).carrier ∧
      Disjoint (GA k₁ a).carrier (GB k₂ b).carrier ∧
      Disjoint (GB k₁ a).carrier (GA k₂ b).carrier ∧
      Disjoint (GB k₁ a).carrier (GB k₂ b).carrier := by
    intro k₁ k₂ a b hkj
    have ha := hEnv k₁ a
    have hb := hEnv k₂ b
    have hloc := S1.localFill_pw k₁ (a.cast (hG_eq k₁)) k₂ (b.cast (hG_eq k₂)) hkj
    have hdl1 := hParDisjLocal k₁ (a.cast (hG_eq k₁)) k₂ (b.cast (hG_eq k₂))
    have hdl2 := hParDisjLocal k₂ (b.cast (hG_eq k₂)) k₁ (a.cast (hG_eq k₁))
    have hpp1 := hParPairwise k₁ (a.cast (hG_eq k₁)) k₂ (b.cast (hG_eq k₂))
    have hpp2 := hParPairwise k₂ (b.cast (hG_eq k₂)) k₁ (a.cast (hG_eq k₁))
    generalize hk1 : S1.kind k₁ (a.cast (hG_eq k₁)) = K1 at ha hloc hdl1 hdl2 hpp1 hpp2
    generalize hk2 : S1.kind k₂ (b.cast (hG_eq k₂)) = K2 at hb hloc hdl1 hdl2 hpp1 hpp2
    cases K1 <;> cases K2
    · exact ⟨hloc.mono ha.1 hb.1, hloc.mono ha.1 hb.2, hloc.mono ha.2 hb.1, hloc.mono ha.2 hb.2⟩
    · exact ⟨hdl2.1.symm.mono ha.1 hb.1, hdl2.2.symm.mono ha.1 hb.2,
        hdl2.1.symm.mono ha.2 hb.1, hdl2.2.symm.mono ha.2 hb.2⟩
    · exact ⟨hdl1.1.mono ha.1 hb.1, hdl1.1.mono ha.1 hb.2,
        hdl1.2.mono ha.2 hb.1, hdl1.2.mono ha.2 hb.2⟩
    · exact ⟨(hpp1.2 hkj).1.mono ha.1 hb.1, hpp1.1.mono ha.1 hb.2,
        hpp2.1.symm.mono ha.2 hb.1, (hpp1.2 hkj).2.mono ha.2 hb.2⟩
  have hCarDisj : ∀ (k₁ k₂ : Qv.Q.S.κ)
      (i₁ : Fin (S1.T k₁).stage.toThickened.genus ⊕ Fin (S1.T k₁).stage.toThickened.genus)
      (i₂ : Fin (S1.T k₂).stage.toThickened.genus ⊕ Fin (S1.T k₂).stage.toThickened.genus),
      (⟨k₁, i₁⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) ≠ ⟨k₂, i₂⟩ →
      Disjoint
        (Sum.elim (fun j => (GA k₁ j).carrier) (fun j => (GB k₁ j).carrier) i₁)
        (Sum.elim (fun j => (GA k₂ j).carrier) (fun j => (GB k₂ j).carrier) i₂) := by
    intro k₁ k₂ i₁ i₂ hne
    rcases i₁ with a | a <;> rcases i₂ with b | b
    · refine (hCarDisj_diff k₁ k₂ a b ?_).1
      intro heq
      have hk : k₁ = k₂ := congrArg Sigma.fst heq
      subst hk
      have hab : a = b := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj heq).2))
      subst hab; exact hne rfl
    · by_cases hkj : (⟨k₁, a.cast (hG_eq k₁)⟩ : Σ k, Fin (S1.C k).g) = ⟨k₂, b.cast (hG_eq k₂)⟩
      · have hk : k₁ = k₂ := congrArg Sigma.fst hkj
        subst hk
        have hab : a = b := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj hkj).2))
        subst hab; exact hGAB_disj k₁ a
      · exact (hCarDisj_diff k₁ k₂ a b hkj).2.1
    · by_cases hkj : (⟨k₁, a.cast (hG_eq k₁)⟩ : Σ k, Fin (S1.C k).g) = ⟨k₂, b.cast (hG_eq k₂)⟩
      · have hk : k₁ = k₂ := congrArg Sigma.fst hkj
        subst hk
        have hab : a = b := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj hkj).2))
        subst hab; exact (hGAB_disj k₁ a).symm
      · exact (hCarDisj_diff k₁ k₂ a b hkj).2.2.1
    · refine (hCarDisj_diff k₁ k₂ a b ?_).2.2.2
      intro heq
      have hk : k₁ = k₂ := congrArg Sigma.fst heq
      subst hk
      have hab : a = b := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj heq).2))
      subst hab; exact hne rfl
  have hCarDisjForeignStage1 : ∀ k l, k ≠ l →
      ∀ i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus,
        Disjoint
          (Sum.elim (fun j => (GA k j).carrier) (fun j => (GB k j).carrier) i)
          (S1.T l).stage.toThickened.thickening := by
    intro k l hkl i
    rcases i with j | j
    · have hj := hEnv k j
      have hlf := S1.localFill_disj_foreign_stage1 k l hkl (j.cast (hG_eq k))
      have hpo := hParOpenDisjStage1 k (j.cast (hG_eq k)) l
      generalize hk : S1.kind k (j.cast (hG_eq k)) = K0 at hj hlf hpo
      cases K0
      · rw [hThick_eq l]; exact hlf.mono_left hj.1
      · exact (hpo.2.2.1 hkl.symm).mono_left hj.1
    · have hj := hEnv k j
      have hlf := S1.localFill_disj_foreign_stage1 k l hkl (j.cast (hG_eq k))
      have hpo := hParOpenDisjStage1 k (j.cast (hG_eq k)) l
      generalize hk : S1.kind k (j.cast (hG_eq k)) = K0 at hj hlf hpo
      cases K0
      · rw [hThick_eq l]; exact hlf.mono_left hj.2
      · exact (hpo.2.2.2 hkl.symm).mono_left hj.2
  have hSubA : ∀ k j, (GA k j).carrier ⊆ S1.branchEnvA k (j.cast (hG_eq k)) := by
    intro k j
    unfold SwarmTorusStage1NeckHandoff.branchEnvA
    have hj := hEnv k j
    generalize S1.kind k (j.cast (hG_eq k)) = K0 at hj ⊢
    cases K0 <;> exact hj.1
  have hSubB : ∀ k j, (GB k j).carrier ⊆ S1.branchEnvB k (j.cast (hG_eq k)) := by
    intro k j
    unfold SwarmTorusStage1NeckHandoff.branchEnvB
    have hj := hEnv k j
    generalize S1.kind k (j.cast (hG_eq k)) = K0 at hj ⊢
    cases K0 <;> exact hj.2
  refine ⟨{
    GA := GA
    GB := GB
    seamA := hSeamA
    seamB := hSeamB
    branchBodiesDisjoint_global := fun x y hxy =>
      (hCarDisj x.1 y.1 x.2 y.2 hxy).mono
        (by cases x.2 <;> exact subset_union_left)
        (by cases y.2 <;> exact subset_union_left)
    branchBodyDisjointForeignStage1 := fun k l hkl i =>
      (hCarDisjForeignStage1 k l hkl i).mono_left (by cases i <;> exact subset_union_left)
    openCapsAvoidAllBodies := fun k l i => ?_
    finiteAA := hfAA
    finiteAB := hfAB
    finiteBA := hfBA
    finiteBB := hfBB
    branchOwnCollar := fun k i => ?_
    branchForeignCollar := fun k l hkl i => ?_
    branchSmall := fun k i => ?_ }, hG_eq, hSubA, hSubB⟩
  · have hOpenSub : Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i ⊆
        Sum.elim (fun j => (GA k j).carrier) (fun j => (GB k j).carrier) i := by
      cases i <;> exact swarmGuide_height1_openCaps_subset_carrier _
    have hSelfStage1 :
        Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
          (S1.T l).stage.toThickened.thickening := by
      by_cases hkl : k = l
      · subst hkl; cases i with
        | inl j => exact hOA_own k j
        | inr j => exact hOB_own k j
      · exact (hCarDisjForeignStage1 k l hkl i).mono_left hOpenSub
    have hOpenAvoidSelf {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
        (G : SmoothModelGrope4D b' 1) : Disjoint G.openCapsCarrier G.bodyCarrier := by
      rw [swarmGuide_height1_bodyCarrier_eq]
      exact Disjoint.union_left
        (disjoint_iUnion_left.mpr fun r =>
          (G.child_openCaps_disj_body (.inl r)).mono_right (subset_union_left.trans subset_union_left))
        (disjoint_iUnion_left.mpr fun r =>
          (G.child_openCaps_disj_body (.inr r)).mono_right (subset_union_left.trans subset_union_left))
    refine Disjoint.union_right (Disjoint.union_right hSelfStage1 ?_) ?_
    · refine disjoint_iUnion_right.mpr fun j => ?_
      by_cases heq : (⟨k, i⟩ : Σ m : Qv.Q.S.κ,
          Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus) = ⟨l, .inl j⟩
      · cases heq; exact hOpenAvoidSelf (GA k j)
      · exact (hCarDisj k l i (.inl j) heq).mono hOpenSub subset_union_left
    · refine disjoint_iUnion_right.mpr fun j => ?_
      by_cases heq : (⟨k, i⟩ : Σ m : Qv.Q.S.κ,
          Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus) = ⟨l, .inr j⟩
      · cases heq; exact hOpenAvoidSelf (GB k j)
      · exact (hCarDisj k l i (.inr j) heq).mono hOpenSub subset_union_left
  · have hSubCar : Sum.elim (fun j => (GA k j).bodyCarrier ∪ (GA k j).openCapsCarrier)
        (fun j => (GB k j).bodyCarrier ∪ (GB k j).openCapsCarrier) i ⊆
        Sum.elim (fun j => (GA k j).carrier) (fun j => (GB k j).carrier) i := by
      cases i <;> exact union_subset subset_union_left (swarmGuide_height1_openCaps_subset_carrier _)
    rcases i with j | j
    · have hj := hEnv k j
      generalize hk : S1.kind k (j.cast (hG_eq k)) = K0 at hj
      cases K0 with
      | localFill _ _ _ _ _ hown _ _ => exact hown.mono_left (hSubCar.trans hj.1)
      | parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
        have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        exact ((Qv.swarm_par_subcap_clearances l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))
          sgn hA8 hρ0 hρ).2.2.2.1 k).mono (hSubCar.trans hj.1) (Set.image_subset_range _ _)
    · have hj := hEnv k j
      generalize hk : S1.kind k (j.cast (hG_eq k)) = K0 at hj
      cases K0 with
      | localFill _ _ _ _ _ hown _ _ => exact hown.mono_left (hSubCar.trans hj.2)
      | parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
        have hB8 : |-(8 * α)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        exact ((Qv.swarm_par_subcap_clearances l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))
          sgn hB8 hρ0 hρ).2.2.2.1 k).mono (hSubCar.trans hj.2) (Set.image_subset_range _ _)
  · have hSubCar : Sum.elim (fun j => (GA k j).bodyCarrier ∪ (GA k j).openCapsCarrier)
        (fun j => (GB k j).bodyCarrier ∪ (GB k j).openCapsCarrier) i ⊆
        Sum.elim (fun j => (GA k j).carrier) (fun j => (GB k j).carrier) i := by
      cases i <;> exact union_subset subset_union_left (swarmGuide_height1_openCaps_subset_carrier _)
    rcases i with j | j
    · have hj := hEnv k j
      generalize hk : S1.kind k (j.cast (hG_eq k)) = K0 at hj
      cases K0 with
      | localFill _ _ _ _ _ _ hfor _ => exact (hfor l hkl.symm).mono_left (hSubCar.trans hj.1)
      | parallelTorus m sgn α ρ_par hα hρ0 hρ _ _ =>
        have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        exact ((Qv.swarm_par_subcap_clearances m (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one m).symm))
          sgn hA8 hρ0 hρ).2.2.2.1 l).mono_left (hSubCar.trans hj.1)
    · have hj := hEnv k j
      generalize hk : S1.kind k (j.cast (hG_eq k)) = K0 at hj
      cases K0 with
      | localFill _ _ _ _ _ _ hfor _ => exact (hfor l hkl.symm).mono_left (hSubCar.trans hj.2)
      | parallelTorus m sgn α ρ_par hα hρ0 hρ _ _ =>
        have hB8 : |-(8 * α)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        exact ((Qv.swarm_par_subcap_clearances m (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one m).symm))
          sgn hB8 hρ0 hρ).2.2.2.1 l).mono_left (hSubCar.trans hj.2)
  · have hSubCar : Sum.elim (fun j => (GA k j).bodyCarrier ∪ (GA k j).openCapsCarrier)
        (fun j => (GB k j).bodyCarrier ∪ (GB k j).openCapsCarrier) i ⊆
        Sum.elim (fun j => (GA k j).carrier) (fun j => (GB k j).carrier) i := by
      cases i <;> exact union_subset subset_union_left (swarmGuide_height1_openCaps_subset_carrier _)
    rcases i with j | j
    · have hj := hEnv k j
      generalize hk : S1.kind k (j.cast (hG_eq k)) = K0 at hj
      cases K0 with
      | localFill _ _ _ _ _ _ _ hsm =>
        exact (hasControlDiameter_mono_radius hLoopLe hsm).mono (hSubCar.trans hj.1)
      | parallelTorus m sgn α ρ_par hα hρ0 hρ _ _ =>
        have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        have hPLe : ∀ t, stage4PieceRadius_A3 η t ≤ η_branch t := fun t =>
          (chainControlRadius_le_self _ (by omega) t).trans (hLoopLe t)
        exact (hasControlDiameter_mono_radius hPLe
          (Qv.swarm_par_subcap_clearances m (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one m).symm))
            sgn hA8 hρ0 hρ).1).mono (hSubCar.trans hj.1)
    · have hj := hEnv k j
      generalize hk : S1.kind k (j.cast (hG_eq k)) = K0 at hj
      cases K0 with
      | localFill _ _ _ _ _ _ _ hsm =>
        exact (hasControlDiameter_mono_radius hLoopLe hsm).mono (hSubCar.trans hj.2)
      | parallelTorus m sgn α ρ_par hα hρ0 hρ _ _ =>
        have hB8 : |-(8 * α)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        have hPLe : ∀ t, stage4PieceRadius_A3 η t ≤ η_branch t := fun t =>
          (chainControlRadius_le_self _ (by omega) t).trans (hLoopLe t)
        exact (hasControlDiameter_mono_radius hPLe
          (Qv.swarm_par_subcap_clearances m (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one m).symm))
            sgn hB8 hρ0 hρ).1).mono (hSubCar.trans hj.2)

end Stage2GlobalAssembly

#print axioms swarmGuide_grope_tight_small_of_pieces
#print axioms swarm_guide_normal_thinning_avoids_closed
#print axioms swarm_guide_twoRound_filled_union_closed
#print axioms swarm_guide_stage2_branch_of_embedded_cap
#print axioms swarm_guide_stage2_branch_of_punctured_cap
#print axioms swarm_guide_stage2_and_pieceControl
#print axioms swarm_guide_stage2_of_embedded_subcaps

end Poincare4DModern.Core
