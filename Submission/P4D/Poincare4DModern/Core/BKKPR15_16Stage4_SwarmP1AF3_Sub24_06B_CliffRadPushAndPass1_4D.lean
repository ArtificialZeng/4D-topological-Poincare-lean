import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06A_NarrowShellAndAudit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 06B: Parametric Narrow Shells, Clifford Radial Push-Out & Body-Preserving Pass 1
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_06B_CliffRadPushAndPass1_4D`)

Provides the exact geometric engine for closing Slot 1 (`Sub2.4`) unconditionally into untouched
frozen `Poincare4DModern.Core.hP1A_v3`:

1. **Parametric Narrow Closed Shells (`sub24NarrowClosedShellUnionC Qv c`)**:
   - Generalizes `sub24NarrowClosedShellUnion` to arbitrary threshold `c ≥ 1 / 5120`
     (in particular `c_out = 1 / 256` for Pass 2A and `c_in = 1 / 512` for Pass 2B),
     unconditionally satisfying `Cdx24FullTorProtected`, narrow-shell residual equivalence,
     and exact `Extra05Round1SeparatedCapsV2` upgrade via `Cdx24_37`.
2. **Exact Clifford Radial Push-Out (`sub24CliffordRadPush`) & Backward-Invariant 4D Boxes**:
   - Defines `sub24CliffordRadPush s z` scaling `(‖fst z‖ - 1, ‖snd z‖ - 1)` by `Real.exp s`
     while fixing `cliffDirPair z` identically.
   - Proves exact identities for `cliffRhoSq`, `‖fst‖ - ‖snd‖`, `cliffDirPair`, `s = 0`,
     continuity, and **exact backward-invariance** of `sub24CliffordRadBox r_max y_lo y_hi D_dir`
     (`y_lo ≤ 0 ≤ y_hi`, `s ≥ 0`).
   - Proves the manifold continuous box-clearing engine `sub24_cliffRadPush_clear_box_one`,
     reusable across BOTH Pass 1 (boundary `.localFill` balls) and Pass 2A (`B_nar_guard(l)`).
3. **Body-and-NeckSlab-Preserving Pass 1 (`sub24_pass1_clear_localFill_preserve_bodyNeckSlab`)**:
   - Proves exact carrier equality `Qv.swarmClosedTorusCarrier l = C.scaledEmbed '' {cliffRhoSq ≤ cliffR0^2}`
     and closed splitting `sub24BodyNeckObsWithoutCarrier Qv l` avoiding the open Whitney disc.
   - Proves `sub24_stepB_bdry_subset_carrierUnion`: `B.f_raw i '' parabLensBdry2D ⊆ outCaps.toF3S2.clean.carrierUnion`.
   - Clears ALL closed `.localFill` puncture balls `s24cLocalFillUnion S1` inside `< (3 / 10) * R`
     while preserving **ALL of `extra05_bodyAndNeckSlabObs Qv`** (handling exterior, interior no-op,
     and boundary-box `.localFill` balls uniformly via `Sub24Pass1LocalBallData`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

/-! ## Section 1: Parametric Narrow Closed Shells (`c ≥ 1 / 5120`) -/

/-- Parametric compact narrow closed subshell of `s24cModelParTorusShell`:
`{z ∈ s24cModelParTorusShell | ‖fst z‖ - ‖snd z‖ ≤ c}`. -/
def sub24ModelNarrowClosedShellC (c : ℝ) : Set Euc4 :=
  {z ∈ s24cModelParTorusShell | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ c}

lemma isCompact_sub24ModelNarrowClosedShellC (c : ℝ) :
    IsCompact (sub24ModelNarrowClosedShellC c) :=
  isCompact_s24cModelParTorusShell.inter_right
    (isClosed_le (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const)

lemma sub24_narrowParShell_subset_narrowClosedShellC {c : ℝ} (hc : (1 / 5120 : ℝ) ≤ c) :
    cdx24NarrowParShell ⊆ sub24ModelNarrowClosedShellC c := fun _ hz =>
  ⟨hz.1, hz.2.2.trans hc⟩

lemma sub24_parTorus_subset_narrowClosedShellC {c : ℝ} (hc : (1 / 5120 : ℝ) ≤ c)
    (sgn : Bool) {α ρ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D ⊆ sub24ModelNarrowClosedShellC c :=
  (cdx24_parTorus_subset_narrowShell sgn hα0 hα hρ0 hρ).trans
    (sub24_narrowParShell_subset_narrowClosedShellC hc)

section ParametricNarrowShellManifold

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global locally finite union of parametric narrow closed shells across all corners. -/
def sub24NarrowClosedShellUnionC
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (c : ℝ) : Set M :=
  ⋃ l : Qv.Q.S.κ, (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC c

lemma sub24_narrowClosedShellUnionC_mono
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂) :
    sub24NarrowClosedShellUnionC Qv c₁ ⊆ sub24NarrowClosedShellUnionC Qv c₂ := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨l, z, hz, rfl⟩
  exact Set.mem_iUnion.mpr ⟨l, z, ⟨hz.1, hz.2.trans hle⟩, rfl⟩

lemma sub24_narrowClosedShellUnionC_sub_shell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (c : ℝ) :
    sub24NarrowClosedShellUnionC Qv c ⊆ s24cParTorusShellUnion Qv := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨l, z, hz, rfl⟩
  exact Set.mem_iUnion.mpr ⟨l, z, hz.1, rfl⟩

lemma sub24_narrowClosedShellUnionC_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (c : ℝ)
    (hLF : LocallyFinite fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.imgBall) :
    IsClosed (sub24NarrowClosedShellUnionC Qv c) := by
  have hball {z : Euc4} (hz : z ∈ sub24ModelNarrowClosedShellC c) :
      z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 hz.1))
  refine (hLF.subset fun m => ?_).isClosed_iUnion fun m => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨z, hball hz, rfl⟩
  · exact ((isCompact_sub24ModelNarrowClosedShellC c).image_of_continuousOn
      (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono
        fun _ hz => hball hz)).isClosed

lemma sub24_lifted_parTorus_subset_narrowClosedShellUnionC
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {c : ℝ} (hc : (1 / 5120 : ℝ) ≤ c)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
      swarmFullThickTorus4D) ⊆ sub24NarrowClosedShellUnionC Qv c := by
  rintro _ ⟨z, hz, rfl⟩
  rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn
    (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap_eq]
  exact Set.mem_iUnion.mpr ⟨l, swarmParTorusMap sgn α ρ z,
    sub24_parTorus_subset_narrowClosedShellC hc sgn hα0 hα hρ0 hρ ⟨z, hz, rfl⟩, rfl⟩

/-- Unconditional `Cdx24FullTorProtected` for `sub24NarrowClosedShellUnionC Qv c` (`c ≥ 1 / 5120`). -/
theorem sub24_fullTorProtected_narrowClosedShellC
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {c : ℝ} (hc : (1 / 5120 : ℝ) ≤ c) :
    Cdx24FullTorProtected S1 (sub24NarrowClosedShellUnionC Qv c) := fun l sgn _ _ hα0 hα hρ0 hρ _ hy =>
  Or.inl (Or.inl (Or.inr
    (sub24_lifted_parTorus_subset_narrowClosedShellUnionC Qv hLift hc l sgn hα0 hα hρ0 hρ hy)))

/-- Parametric narrow-shell residual equivalence for any `c ≥ 1 / 5120`. -/
theorem sub24_narrowShellC_bodyClear_iff_residual
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {c : ℝ} (hc : (1 / 5120 : ℝ) ≤ c)
    {Z_extra X : Set M}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hX : Disjoint X (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c))) :
    Disjoint X (s24cStage1Obs Qv hLift S1 (sub24NarrowClosedShellUnionC Qv c)) ↔
      Disjoint X (cdx24BodyClearResidual S1) := by
  refine ⟨fun h => h.mono_right (cdx24_bodyClearResidual_sub_stage1Obs S1 _), fun hR => ?_⟩
  rw [Set.disjoint_left]
  rintro y hy ((hBase | hT) | hLoc)
  · exact Set.disjoint_left.mp hX hy hBase
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hT
    rw [S1.stage1_thickening_eq k] at hk
    rcases hk with hRet | hTor
    · exact Set.disjoint_left.mp hR hy (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hRet⟩)))
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hTor
      by_cases hp : S1.isParTorus k j
      · obtain ⟨z, hz, rfl⟩ := hj
        have hSp := hSplit k j
        have hKd := hKind k j
        cases hk' : S1.kind k j with
        | localFill =>
            simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk'] at hp
        | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
            rw [hk'] at hSp hKd
            obtain ⟨_, _, _, hc'⟩ := hSp
            by_cases hNeck : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
            · exact Set.disjoint_left.mp hR hy
                (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, ⟨j, hp⟩⟩, z, ⟨hz, hNeck⟩, rfl⟩))
            · have hFullTor := (hc' z hz).2 hNeck
              exact Set.disjoint_left.mp hX hy (Or.inr
                (sub24_lifted_parTorus_subset_narrowClosedShellUnionC Qv hLift hc l sgn
                  hKd.1 hKd.2.1 hρ0 hKd.2.2.1 hFullTor))
      · have hb := cdx24_localFill_torus_sub_closedBall S1 k j hp hj
        have hLocMem : y ∈ s24cLocalFillUnion S1 := by
          refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
          cases hk' : S1.kind k j with
          | parallelTorus =>
              simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk'] at hp
          | localFill => exact hb
        exact Set.disjoint_left.mp hR hy (Or.inl (Or.inl hLocMem))
  · exact Set.disjoint_left.mp hR hy (Or.inl (Or.inl hLoc))

/-- Parametric narrow-shell Step-C filling immediately upgrades to exact
`Extra05Round1SeparatedCapsV2` (with full `V0ValidCapBV2.hCoreDisjPar`). -/
theorem sub24_exact_sep_of_narrowShellC_stepC
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (hZsl_cl : IsClosed Z_slab) (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}
    {B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0}
    {c : ℝ} (hc : (1 / 5120 : ℝ) ≤ c)
    (SC : S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B
      (sub24NarrowClosedShellUnionC Qv c)) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) :=
  cdx24_exact_sep_of_protected_stepC hFull hClear hZsl_cl hZsl_disj B
    (sub24_narrowClosedShellUnionC_isClosed Qv c hFull.cornerChart_lf)
    (sub24_narrowClosedShellUnionC_sub_shell Qv c)
    (sub24_fullTorProtected_narrowClosedShellC Qv hLift S1 hc) SC

end ParametricNarrowShellManifold

/-! ## Section 2: Exact Clifford Radial Push-Out & Backward-Invariant 4D Boxes -/

section CliffordRadPush

/-- Exact radial push-out from `CliffordTorus 1`: scales `(‖fst z‖ - 1, ‖snd z‖ - 1)` by
`Real.exp s` while preserving `cliffDirPair z` identically. -/
def sub24CliffordRadPush (s : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (((1 + Real.exp s * (‖euc4FstCLM z‖ - 1)) / ‖euc4FstCLM z‖) • euc4FstCLM z,
     ((1 + Real.exp s * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖) • euc4SndCLM z)

lemma sub24_cliffRhoSq_coord_bounds {z : Euc4} {r : ℝ} (hr0 : 0 ≤ r) (hz : cliffRhoSq z ≤ r ^ 2) :
    |‖euc4FstCLM z‖ - 1| ≤ r ∧ |‖euc4SndCLM z‖ - 1| ≤ r := by
  unfold cliffRhoSq at hz
  have h1 : (‖euc4FstCLM z‖ - 1) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (‖euc4SndCLM z‖ - 1)]
  have h2 : (‖euc4SndCLM z‖ - 1) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (‖euc4FstCLM z‖ - 1)]
  exact ⟨abs_le_of_sq_le_sq h1 hr0, abs_le_of_sq_le_sq h2 hr0⟩

lemma sub24_cliffordRadPush_norms {s : ℝ} {z : Euc4}
    (hz : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2) (_hs0 : 0 ≤ s) (hs3 : Real.exp s ≤ 3) :
    ‖euc4FstCLM (sub24CliffordRadPush s z)‖ = 1 + Real.exp s * (‖euc4FstCLM z‖ - 1) ∧
    ‖euc4SndCLM (sub24CliffordRadPush s z)‖ = 1 + Real.exp s * (‖euc4SndCLM z‖ - 1) ∧
    0 < 1 + Real.exp s * (‖euc4FstCLM z‖ - 1) ∧
    0 < 1 + Real.exp s * (‖euc4SndCLM z‖ - 1) ∧
    0 < ‖euc4FstCLM z‖ ∧ 0 < ‖euc4SndCLM z‖ := by
  obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds (by norm_num : (0 : ℝ) ≤ 1 / 12) hz
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have hr1 : 0 < ‖euc4FstCLM z‖ := by linarith
  have hr2 : 0 < ‖euc4SndCLM z‖ := by linarith
  have hepos : 0 < Real.exp s := Real.exp_pos s
  have hp1 : 0 < 1 + Real.exp s * (‖euc4FstCLM z‖ - 1) := by nlinarith
  have hp2 : 0 < 1 + Real.exp s * (‖euc4SndCLM z‖ - 1) := by nlinarith
  refine ⟨?_, ?_, hp1, hp2, hr1, hr2⟩
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
      Real.norm_of_nonneg (div_nonneg hp1.le hr1.le), div_mul_cancel₀ _ hr1.ne']
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
      Real.norm_of_nonneg (div_nonneg hp2.le hr2.le), div_mul_cancel₀ _ hr2.ne']

lemma sub24_cliffordRadPush_cliffRhoSq {s : ℝ} {z : Euc4}
    (hz : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2) (hs0 : 0 ≤ s) (hs3 : Real.exp s ≤ 3) :
    cliffRhoSq (sub24CliffordRadPush s z) = Real.exp (2 * s) * cliffRhoSq z := by
  obtain ⟨hn1, hn2, _, _, _, _⟩ := sub24_cliffordRadPush_norms hz hs0 hs3
  unfold cliffRhoSq
  rw [hn1, hn2, show (2 : ℝ) * s = s + s by ring, Real.exp_add]
  ring

lemma sub24_cliffordRadPush_diff {s : ℝ} {z : Euc4}
    (hz : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2) (hs0 : 0 ≤ s) (hs3 : Real.exp s ≤ 3) :
    ‖euc4FstCLM (sub24CliffordRadPush s z)‖ - ‖euc4SndCLM (sub24CliffordRadPush s z)‖ =
      Real.exp s * (‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) := by
  obtain ⟨hn1, hn2, _, _, _, _⟩ := sub24_cliffordRadPush_norms hz hs0 hs3
  rw [hn1, hn2]; ring

lemma sub24_cliffordRadPush_dir {s : ℝ} {z : Euc4}
    (hz : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2) (hs0 : 0 ≤ s) (hs3 : Real.exp s ≤ 3) :
    cliffDirPair (sub24CliffordRadPush s z) = cliffDirPair z := by
  obtain ⟨hn1, hn2, hp1, hp2, hr1, hr2⟩ := sub24_cliffordRadPush_norms hz hs0 hs3
  unfold cliffDirPair
  congr 1; apply Prod.ext
  · change ‖euc4FstCLM (sub24CliffordRadPush s z)‖⁻¹ •
      (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hn1, smul_smul]
    congr 1; field_simp [hp1.ne', hr1.ne']
  · change ‖euc4SndCLM (sub24CliffordRadPush s z)‖⁻¹ •
      (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hn2, smul_smul]
    congr 1; field_simp [hp2.ne', hr2.ne']

lemma sub24_cliffordRadPush_zero {z : Euc4} (hz : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2) :
    sub24CliffordRadPush 0 z = z := by
  obtain ⟨_, _, _, _, hr1, hr2⟩ := sub24_cliffordRadPush_norms hz le_rfl (by simp)
  unfold sub24CliffordRadPush
  have h1 : (1 + Real.exp 0 * (‖euc4FstCLM z‖ - 1)) / ‖euc4FstCLM z‖ = 1 := by
    rw [Real.exp_zero]; field_simp [hr1.ne']; ring
  have h2 : (1 + Real.exp 0 * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖ = 1 := by
    rw [Real.exp_zero]; field_simp [hr2.ne']; ring
  rw [h1, h2, one_smul, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma sub24_cliffordRadPush_continuousOn :
    ContinuousOn (fun p : ℝ × Euc4 => sub24CliffordRadPush p.1 p.2)
      (Set.univ ×ˢ {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0}) := by
  unfold sub24CliffordRadPush
  refine euc2ProdToEuc4CLM.continuous.comp_continuousOn ?_
  refine ContinuousOn.prodMk ?_ ?_
  · refine ContinuousOn.smul
      (f := fun p : ℝ × Euc4 => (1 + Real.exp p.1 * (‖euc4FstCLM p.2‖ - 1)) / ‖euc4FstCLM p.2‖)
      (g := fun p : ℝ × Euc4 => euc4FstCLM p.2)
      ?_ (euc4FstCLM.continuous.comp continuous_snd).continuousOn
    refine ContinuousOn.div ?_ (euc4FstCLM.continuous.norm.comp continuous_snd).continuousOn ?_
    · exact continuousOn_const.add ((Real.continuous_exp.comp continuous_fst).continuousOn.mul
        ((euc4FstCLM.continuous.norm.comp continuous_snd).continuousOn.sub continuousOn_const))
    · intro p hp; exact norm_ne_zero_iff.mpr hp.2.1
  · refine ContinuousOn.smul
      (f := fun p : ℝ × Euc4 => (1 + Real.exp p.1 * (‖euc4SndCLM p.2‖ - 1)) / ‖euc4SndCLM p.2‖)
      (g := fun p : ℝ × Euc4 => euc4SndCLM p.2)
      ?_ (euc4SndCLM.continuous.comp continuous_snd).continuousOn
    refine ContinuousOn.div ?_ (euc4SndCLM.continuous.norm.comp continuous_snd).continuousOn ?_
    · exact continuousOn_const.add ((Real.continuous_exp.comp continuous_fst).continuousOn.mul
        ((euc4SndCLM.continuous.norm.comp continuous_snd).continuousOn.sub continuousOn_const))
    · intro p hp; exact norm_ne_zero_iff.mpr hp.2.2

/-- Exact 4D Clifford polar box `{cliffRhoSq ≤ r_max², y_lo ≤ ‖fst‖ - ‖snd‖ ≤ y_hi, cliffDirPair ∈ D_dir}`. -/
def sub24CliffordRadBox (r_max y_lo y_hi : ℝ) (D_dir : Set Euc4) : Set Euc4 :=
  {z : Euc4 | cliffRhoSq z ≤ r_max ^ 2 ∧
    y_lo ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
    ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ y_hi ∧
    cliffDirPair z ∈ D_dir}

lemma sub24_cliffordRadBox_subset_ball2 {r_max y_lo y_hi : ℝ} {D_dir : Set Euc4}
    (hr0 : 0 ≤ r_max) (hr4 : r_max ≤ 1 / 4) :
    sub24CliffordRadBox r_max y_lo y_hi D_dir ⊆ Metric.ball (0 : Euc4) 2 := fun _ hz =>
  (cliffRhoSq_lt_bounds hr0 hr4 hz.1).2.2.2.2

lemma continuousOn_cliffDirPair :
    ContinuousOn cliffDirPair {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0} := by
  unfold cliffDirPair
  refine euc2ProdToEuc4CLM.continuous.comp_continuousOn ?_
  refine ContinuousOn.prodMk ?_ ?_
  · exact (ContinuousOn.inv₀ (s := {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0}) (f := fun z => ‖euc4FstCLM z‖) euc4FstCLM.continuous.norm.continuousOn
    fun _ hz => norm_ne_zero_iff.mpr hz.1).smul
      euc4FstCLM.continuous.continuousOn
  · exact (ContinuousOn.inv₀ (s := {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0}) (f := fun z => ‖euc4SndCLM z‖) euc4SndCLM.continuous.norm.continuousOn
    fun _ hz => norm_ne_zero_iff.mpr hz.2).smul
      euc4SndCLM.continuous.continuousOn

lemma isCompact_sub24CliffordRadBox {r_max y_lo y_hi : ℝ} {D_dir : Set Euc4}
    (hr0 : 0 ≤ r_max) (hr4 : r_max ≤ 1 / 4) (hD_cl : IsClosed D_dir) :
    IsCompact (sub24CliffordRadBox r_max y_lo y_hi D_dir) := by
  let S₀ : Set Euc4 := {z : Euc4 | cliffRhoSq z ≤ r_max ^ 2}
  have hS₀_sub : S₀ ⊆ Metric.closedBall (0 : Euc4) 2 := fun _ hz =>
    Metric.ball_subset_closedBall (cliffRhoSq_lt_bounds hr0 hr4 hz).2.2.2.2
  have hS₀_nz : S₀ ⊆ {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0} := fun z hz => by
    obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds hr0 hz
    have h1' := (abs_le.mp h1).1
    have h2' := (abs_le.mp h2).1
    exact ⟨norm_pos_iff.mp (by linarith), norm_pos_iff.mp (by linarith)⟩
  have hS₀_cl : IsClosed S₀ := isClosed_le continuous_cliffRhoSq continuous_const
  have hS₀_cpt : IsCompact S₀ := (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hS₀_cl hS₀_sub
  have hDir_cl : IsClosed (S₀ ∩ cliffDirPair ⁻¹' D_dir) :=
    (continuousOn_cliffDirPair.mono hS₀_nz).preimage_isClosed_of_isClosed hS₀_cl hD_cl
  have hEq : sub24CliffordRadBox r_max y_lo y_hi D_dir =
      (S₀ ∩ cliffDirPair ⁻¹' D_dir) ∩
      ({z : Euc4 | y_lo ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖} ∩
       {z : Euc4 | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ y_hi}) := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, h.2.2.2⟩, h.2.1, h.2.2.1⟩, fun h => ⟨h.1.1, h.2.1, h.2.2, h.1.2⟩⟩
  rw [hEq]
  refine hS₀_cpt.of_isClosed_subset (hDir_cl.inter
    ((isClosed_le continuous_const (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm)).inter
     (isClosed_le (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const))) ?_
  intro z hz; exact hz.1.1

/-- **Key Exact Backward-Invariance**: for `y_lo ≤ 0 ≤ y_hi` and `s ≥ 0` (`exp s ≤ 3`),
`sub24CliffordRadPush s z ∈ sub24CliffordRadBox r_max y_lo y_hi D_dir` forces
`z ∈ sub24CliffordRadBox r_max y_lo y_hi D_dir` (zero shadow leak!). -/
lemma sub24_cliffordRadBox_backward_invariant {r_max y_lo y_hi s : ℝ} {D_dir : Set Euc4}
    (hylo : y_lo ≤ 0) (hyhi : 0 ≤ y_hi) (hs0 : 0 ≤ s) (hs3 : Real.exp s ≤ 3)
    {z : Euc4} (hz12 : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2)
    (hpush : sub24CliffordRadPush s z ∈ sub24CliffordRadBox r_max y_lo y_hi D_dir) :
    z ∈ sub24CliffordRadBox r_max y_lo y_hi D_dir := by
  have he1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
  have he2 : 1 ≤ Real.exp (2 * s) := Real.one_le_exp (by linarith)
  have hrho : cliffRhoSq z ≤ r_max ^ 2 := by
    have h := hpush.1
    rw [sub24_cliffordRadPush_cliffRhoSq hz12 hs0 hs3] at h
    nlinarith [cliffRhoSq_nonneg z]
  have hdiff : y_lo ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
      ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ y_hi := by
    have h1 := hpush.2.1
    have h2 := hpush.2.2.1
    rw [sub24_cliffordRadPush_diff hz12 hs0 hs3] at h1 h2
    rcases le_total 0 (‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) with hge | hle
    · exact ⟨by linarith, by nlinarith⟩
    · exact ⟨by nlinarith, by linarith⟩
  have hdir : cliffDirPair z ∈ D_dir := by
    have h := hpush.2.2.2
    rwa [sub24_cliffordRadPush_dir hz12 hs0 hs3] at h
  exact ⟨hrho, hdiff.1, hdiff.2, hdir⟩

/-- Forward containment of `sub24CliffordRadPush t '' B_box` for all `t ∈ [0, s]`. -/
lemma sub24_cliffordRadBox_push_subset {r_max y_lo y_hi s t : ℝ} {D_dir : Set Euc4}
    (hr0 : 0 ≤ r_max) (hr12 : r_max ≤ 1 / 12)
    (hylo : y_lo ≤ 0) (hyhi : 0 ≤ y_hi)
    (ht0 : 0 ≤ t) (hts : t ≤ s) (hs3 : Real.exp s ≤ 3)
    {z : Euc4} (hz : z ∈ sub24CliffordRadBox r_max y_lo y_hi D_dir) :
    sub24CliffordRadPush t z ∈
      sub24CliffordRadBox (Real.exp s * r_max) (Real.exp s * y_lo) (Real.exp s * y_hi) D_dir := by
  have hz12 : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2 :=
    hz.1.trans (sq_le_sq' (by linarith) hr12)
  have het_le : Real.exp t ≤ Real.exp s := Real.exp_le_exp.mpr hts
  have het3 : Real.exp t ≤ 3 := het_le.trans hs3
  have het0 : 0 < Real.exp t := Real.exp_pos t
  have hrho : cliffRhoSq (sub24CliffordRadPush t z) ≤ (Real.exp s * r_max) ^ 2 := by
    rw [sub24_cliffordRadPush_cliffRhoSq hz12 ht0 het3, show (2 : ℝ) * t = t + t by ring,
      Real.exp_add, mul_pow]
    have hsq : Real.exp t * Real.exp t ≤ Real.exp s ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left hz.1 (by positivity)).trans
      (mul_le_mul_of_nonneg_right hsq (sq_nonneg r_max))
  have hdiff : Real.exp s * y_lo ≤
      ‖euc4FstCLM (sub24CliffordRadPush t z)‖ - ‖euc4SndCLM (sub24CliffordRadPush t z)‖ ∧
      ‖euc4FstCLM (sub24CliffordRadPush t z)‖ - ‖euc4SndCLM (sub24CliffordRadPush t z)‖ ≤
        Real.exp s * y_hi := by
    rw [sub24_cliffordRadPush_diff hz12 ht0 het3]
    constructor
    · calc Real.exp s * y_lo ≤ Real.exp t * y_lo := by nlinarith
        _ ≤ Real.exp t * (‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) :=
          mul_le_mul_of_nonneg_left hz.2.1 het0.le
    · calc Real.exp t * (‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) ≤ Real.exp t * y_hi :=
          mul_le_mul_of_nonneg_left hz.2.2.1 het0.le
        _ ≤ Real.exp s * y_hi := by nlinarith
  exact ⟨hrho, hdiff.1, hdiff.2, (sub24_cliffordRadPush_dir hz12 ht0 het3).symm ▸ hz.2.2.2⟩

/-- Canonical push-out envelope `B_out` of `sub24CliffordRadBox (cliffR0 + ε_r) y_lo y_hi D_dir`
under `s = log ((cliffR0 + 2 * ε_r) / cliffR0)`. -/
def sub24CliffordRadBoxOut (ε_r y_lo y_hi : ℝ) (D_dir : Set Euc4) : Set Euc4 :=
  let lam := (cliffR0 + 2 * ε_r) / cliffR0
  sub24CliffordRadBox (lam * (cliffR0 + ε_r)) (lam * y_lo) (lam * y_hi) D_dir

end CliffordRadPush

/-! ## Section 3: Carrier Splitting & Manifold Continuous Box-Clearing Engine -/

section ManifoldBoxClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact model characterization: `Qv.swarmClosedTorusCarrier l` equals
`(Qv.Q.cornerChart l).chart.scaledEmbed '' {z | cliffRhoSq z ≤ cliffR0 ^ 2}`. -/
lemma sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) :
    Qv.swarmClosedTorusCarrier l =
      (Qv.Q.cornerChart l).chart.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2} := by
  ext y
  constructor
  · rintro (hB | ⟨p, rfl⟩)
    · rw [hLift.body_thickening_eq l] at hB
      rcases hB with ⟨z, hz, rfl⟩
      exact ⟨z, by rw [cliffR0_sq]; exact swarmModelStage_thickening_cliffRhoSq_le hz, rfl⟩
    · rw [hLift.puncture_framing_eq l p]
      refine ⟨swarmModelPuncture.framing p, ?_, rfl⟩
      obtain ⟨hn1, hn2, _⟩ := swarmModelPuncture_norms_and_dir p
      have hvsq : (p.2 : Euc 2) 0 ^ 2 + (p.2 : Euc 2) 1 ^ 2 ≤ 1 := by
        have h := EuclideanSpace.norm_sq_eq (p.2 : Euc 2); rw [Fin.sum_univ_two] at h
        have hv := mem_closedBall_zero_iff.mp p.2.2
        simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith [norm_nonneg (p.2 : Euc 2)]
      change cliffRhoSq _ ≤ cliffR0 ^ 2
      unfold cliffRhoSq; rw [cliffR0_sq, hn1, hn2]; nlinarith
  · rintro ⟨z, hz, rfl⟩
    rcases cliffRhoSq_le_mem_stage_union_puncture hz with hB | ⟨p, hp⟩
    · left; rw [hLift.body_thickening_eq l]; exact ⟨z, hB, rfl⟩
    · right; exact ⟨p, by rw [hLift.puncture_framing_eq l p, hp]⟩

lemma sub24_exactNeck_subset_carrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) :
    ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
      (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) ⊆
      Qv.swarmClosedTorusCarrier l := by
  rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨swarmBlendNeckShifted (1 / 16) (u.1, 0), ?_, rfl⟩
  have h1 := v0ModelExactNeck_fst_snd hu
  have hr1b := swarmR1_bounds (u.1 2)
  change cliffRhoSq _ ≤ cliffR0 ^ 2
  unfold cliffRhoSq
  rw [cliffR0_sq, h1.2.1, h1.2.2.1]
  have hA : (1 - swarmR1 (u.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1b.1, hr1b.2]
  have hB : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
    nlinarith [h1.2.2.2.1, h1.2.2.2.2.1]
  nlinarith

/-- Closed complement of `Qv.swarmClosedTorusCarrier l` inside `extra05_bodyAndNeckSlabObs Qv`:
retains ALL other components of `extra05_bodyAndNeckSlabObs Qv`, is CLOSED, and avoids the open
Whitney disc `(Qv.Q.S.whitney l).core '' {u | ‖u‖ < 1}`! -/
def sub24BodyNeckObsWithoutCarrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) : Set M :=
  stage3WhitneyObstacle P Qv.Q.S.F' ∪
    (⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, Qv.swarmClosedTorusCarrier m.1) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1) ∪
    ((Qv.Q.cornerChart l).chart.scaledEmbed ''
      (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}))

lemma sub24_extra05_bodyAndNeckSlabObs_subset_split
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) :
    extra05_bodyAndNeckSlabObs Qv ⊆
      sub24BodyNeckObsWithoutCarrier Qv l ∪ Qv.swarmClosedTorusCarrier l := by
  rintro y (((hW | hCol) | hCar) | hNS)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hW))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCol))))
  · rcases Set.mem_iUnion.mp hCar with ⟨m, hm⟩
    by_cases hml : m = l
    · exact Or.inr (hml ▸ hm)
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩))))
  · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
    by_cases hml : m = l
    · subst hml
      rcases hm with hNeck | hSlab
      · exact Or.inr (sub24_exactNeck_subset_carrier Qv hLift m hNeck)
      · exact Or.inl (Or.inr hSlab)
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩)))

lemma sub24_bodyNeckObsWithoutCarrier_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_lf : LocallyFinite fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.imgBall)
    (l : Qv.Q.S.κ) :
    IsClosed (sub24BodyNeckObsWithoutCarrier Qv l) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hCol_cl : IsClosed (⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) := by
    refine (Qv.Q.S.outerCollar_lf.subset fun m => Set.image_subset_range _ _).isClosed_iUnion fun m => ?_
    have hHalf_cpt : IsCompact outerCollarClosedHalf := by
      have : CompactSpace outerCollarAnnulus :=
        isCompact_iff_compactSpace.mp (isClosed_le continuous_const
          (continuous_subtype_val.comp continuous_fst).norm).isCompact
      exact (isClosed_le continuous_const
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm).isCompact
    have hcm_cont : Continuous (Qv.Q.S.outerCollar m).collarMap := by
      have hEq : (Qv.Q.S.outerCollar m).collarMap =
          fun p => Qv.Q.collarExt m (handleToEuc4 p.1) :=
        funext fun p => (Qv.Q.collarExt_eq m p).symm
      rw [hEq]
      exact (Qv.Q.collarExt_smooth m).continuousOn.comp_continuous
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
        (Qv.Q.collarDomain_contains m)
    exact (hHalf_cpt.image hcm_cont).isClosed
  have hCar_sub_img (m : Qv.Q.S.κ) : Qv.swarmClosedTorusCarrier m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
    rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift m]
    rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz).2.2.2.2), rfl⟩
  have hSlab_cpt (m : Qv.Q.S.κ) :
      IsCompact ((Qv.Q.cornerChart m).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})) := by
    have hP_cpt : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact
    refine (hP_cpt.image swarmModelMeridianB.framing.continuous).image_of_continuousOn
      (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono ?_)
    rintro _ ⟨p, _, rfl⟩
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
  have hNS_sub_img (m : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
    rintro y (hNeck | hSlab)
    · exact hCar_sub_img m (sub24_exactNeck_subset_carrier Qv hLift m hNeck)
    · rcases hSlab with ⟨z, ⟨p, _, rfl⟩, rfl⟩
      exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)), rfl⟩
  have hNS_cl (m : Qv.Q.S.κ) : IsClosed (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    unfold SwarmV5.swarmRound2ModelExactNeckAndSlab
    have hNeck_cpt : IsCompact ((fun u : SphereS2 => (Qv.Q.cornerChart m).chart.scaledEmbed
        (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) := by
      have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
      have hCN_cpt : IsCompact swarmContractionNeck :=
        (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          continuous_subtype_val).abs continuous_const).isCompact
      refine hCN_cpt.image_of_continuousOn ?_
      refine ((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).comp
        ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
          (continuous_subtype_val.prodMk continuous_const)).continuousOn fun u hu => ?_
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelExactNeck_fst_snd hu).2.2.2.2.2)
    exact hNeck_cpt.isClosed.union (hSlab_cpt m).isClosed
  have hFor_lf : LocallyFinite fun m : {m : Qv.Q.S.κ // m ≠ l} => (Qv.Q.cornerChart m.1).chart.imgBall :=
    hCorner_lf.comp_injective Subtype.val_injective
  refine (((Qv.Q.S.isClosed_obstacleW.union hCol_cl).union ?_).union ?_).union (hSlab_cpt l).isClosed
  · exact (hFor_lf.subset fun m => hCar_sub_img m.1).isClosed_iUnion
      fun m => (Qv.swarm_closed_torus_carrier_compact m.1).isClosed
  · exact (hFor_lf.subset fun m => hNS_sub_img m.1).isClosed_iUnion fun m => hNS_cl m.1

lemma sub24_bodyNeckObsWithoutCarrier_disj_whitney_open
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) :
    Disjoint ((Qv.Q.S.whitney l).core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1})
      (sub24BodyNeckObsWithoutCarrier Qv l) := by
  have hMB_clear (m : Qv.Q.S.κ) :
      Disjoint
        ((Qv.Q.cornerChart m).chart.scaledEmbed ''
          (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}))
        (Set.range (Qv.Q.S.whitney l).core) := by
    let M_B := Qv.capSmooth m (extra05_capBIdx Qv m)
    have hcol : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
        M_B.disc.framing p = (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
      fun p hp => by dsimp only [M_B]; rw [Qv.capSmooth_eq]; exact Qv.capB_matches_model_collar m p hp
    have hdisj := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m M_B hcol
    refine (hdisj.mono_right ((Set.subset_iUnion (fun k => Set.range (Qv.Q.S.whitney k).core) l).trans
      Set.subset_union_right)).mono_left ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp.1, hcol p hp.1⟩
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu1, rfl⟩ ((((hW | hCol) | hCar) | hNS) | hSlab)
  · exact Set.disjoint_left.mp (Qv.Q.S.whitney l).disjoint_K
      ((Qv.Q.S.whitney l).range_core_subset ⟨u, rfl⟩) hW
  · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
    by_cases hml : m = l
    · subst hml
      exact Qv.Q.central_core_clear m u hu1 hm
    · exact Set.disjoint_left.mp (Qv.Q.foreign_core_clear l m (Ne.symm hml))
        ⟨u, rfl⟩ (Set.image_subset_range _ _ hm)
  · rcases Set.mem_iUnion.mp hCar with ⟨⟨m, hml⟩, hm⟩
    exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hml) hm ⟨u, rfl⟩
  · rcases Set.mem_iUnion.mp hNS with ⟨⟨m, hml⟩, hNeck | hSl⟩
    · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hml)
        (sub24_exactNeck_subset_carrier Qv hLift m hNeck) ⟨u, rfl⟩
    · exact Set.disjoint_left.mp (hMB_clear m) hSl ⟨u, rfl⟩
  · exact Set.disjoint_left.mp (hMB_clear l) hSlab ⟨u, rfl⟩

lemma sub24_parabLensBdry2D_subset_parabLens2D : parabLensBdry2D ⊆ parabLens2D := by
  rintro p ⟨hp0, hp1⟩
  have hsq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0)]
  refine ⟨hp0, ?_, ?_⟩
  · rcases hp1 with h | h
    · rw [h]
    · rw [h]; linarith
  · rcases hp1 with h | h
    · rw [h]; linarith
    · rw [h]

lemma sub24_isCompact_parabLensBdry2D : IsCompact parabLensBdry2D := by
  have hEq : parabLensBdry2D =
      (fun x : Euc4 => (WithLp.toLp 2 ![x 1, x 2] : Euc 2)) '' parabLensBdry4D := by
    ext p; constructor
    · rintro ⟨hp0, hp1⟩
      refine ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0], ⟨rfl, rfl, hp0, hp1⟩, ?_⟩
      ext k; fin_cases k <;> rfl
    · rintro ⟨x, ⟨_, _, hx1, hx2⟩, rfl⟩
      exact ⟨hx1, hx2⟩
  rw [hEq]
  refine isCompact_parabLensBdry4D.image ?_
  have hcont : Continuous (fun x : Euc4 => (![x 1, x 2] : Fin 2 → ℝ)) := by
    rw [continuous_pi_iff]
    intro k; fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp hcont

omit [SecondCountableTopology M] in
set_option maxHeartbeats 1200000 in
/-- **Manifold Continuous Box-Clearing Engine (`sub24_cliffRadPush_clear_box_one`)**:
Given a continuous map `f` on `parabLens2D` inside open `U_shell` avoiding
`K_out ∪ C.scaledEmbed '' {cliffRhoSq ≤ cliffR0 ^ 2}`, pushes `f` continuously off
`C.scaledEmbed '' sub24CliffordRadBox (cliffR0 + ε_r) y_lo y_hi D_dir` while fixing
`parabLensBdry2D` identically, preserving `K_out ∪ C.scaledEmbed '' {cliffRhoSq ≤ cliffR0 ^ 2}`,
and staying inside `U_shell`! -/
theorem sub24_cliffRadPush_clear_box_one
    (C : SmoothChart4D M K) (hR4 : 4 * C.scale < C.radius)
    {ε_r y_lo y_hi : ℝ} {D_dir : Set Euc4}
    (hε0 : 0 < ε_r) (hε16 : cliffR0 + 2 * ε_r ≤ 1 / 16)
    (hylo : y_lo ≤ 0) (hyhi : 0 ≤ y_hi) (hD_cl : IsClosed D_dir)
    {K_out U_shell : Set M} (hKout_cl : IsClosed K_out) (hU_open : IsOpen U_shell)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_avoid_out : Disjoint (f '' parabLens2D) K_out)
    (hf_avoid_car : Disjoint (f '' parabLens2D) (C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2}))
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hBout_avoid_out : Disjoint (C.scaledEmbed '' sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir) K_out)
    (hBout_avoid_bdry : Disjoint (C.scaledEmbed '' sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir)
      (f '' parabLensBdry2D))
    (hBout_shell : C.scaledEmbed '' sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir ⊆ U_shell) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D)
        (K_out ∪ C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2} ∪
          C.scaledEmbed '' sub24CliffordRadBox (cliffR0 + ε_r) y_lo y_hi D_dir) ∧
      f' '' parabLens2D ⊆ U_shell := by
  let B_box : Set Euc4 := sub24CliffordRadBox (cliffR0 + ε_r) y_lo y_hi D_dir
  by_cases hBne : B_box.Nonempty
  · let lam : ℝ := (cliffR0 + 2 * ε_r) / cliffR0
    have hlam_gt1 : 1 < lam := by
      dsimp only [lam]; rw [one_lt_div cliffR0_pos]; linarith
    have hlam_le3 : lam ≤ 3 := by
      dsimp only [lam]; rw [div_le_iff₀ cliffR0_pos]
      have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
      have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith [cliffR0_pos]
      linarith
    let s : ℝ := Real.log lam
    have hs0 : 0 < s := Real.log_pos hlam_gt1
    have hexp_s : Real.exp s = lam := Real.exp_log (by linarith)
    have hs3 : Real.exp s ≤ 3 := hexp_s.symm ▸ hlam_le3
    have hrmax0 : 0 ≤ cliffR0 + ε_r := by linarith [cliffR0_pos]
    have hrmax12 : cliffR0 + ε_r < 1 / 12 := by linarith
    have hBbox_cpt : IsCompact B_box :=
      isCompact_sub24CliffordRadBox hrmax0 (by linarith) hD_cl
    let K_guard : Set M := K_out ∪ f '' parabLensBdry2D
    have hBdry_cpt : IsCompact (f '' parabLensBdry2D) :=
      sub24_isCompact_parabLensBdry2D.image_of_continuousOn
        (hf_cont.mono sub24_parabLensBdry2D_subset_parabLens2D)
    have hKguard_cl : IsClosed K_guard := hKout_cl.union hBdry_cpt.isClosed
    let U_good : Set M := K_guardᶜ ∩ U_shell
    have hUgood_open : IsOpen U_good := hKguard_cl.isOpen_compl.inter hU_open
    let V_12 : Set Euc4 := {z : Euc4 | cliffRhoSq z < (1 / 12 : ℝ) ^ 2}
    have hV12_open : IsOpen V_12 := isOpen_lt continuous_cliffRhoSq continuous_const
    have hV12_nz : ∀ z ∈ V_12, euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0 := fun z hz => by
      obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds (by norm_num : (0 : ℝ) ≤ 1 / 12) hz.le
      exact ⟨norm_pos_iff.mp (by linarith [(abs_le.mp h1).1]),
        norm_pos_iff.mp (by linarith [(abs_le.mp h2).1])⟩
    let F_push : ℝ × Euc4 → M := fun p => C.scaledEmbed (sub24CliffordRadPush p.1 p.2)
    have hPush_b4 : ∀ p ∈ Set.Ioo (-1 : ℝ) (s + 1) ×ˢ V_12,
        Real.exp p.1 ≤ 3 → 0 ≤ p.1 → sub24CliffordRadPush p.1 p.2 ∈ Metric.ball (0 : Euc4) 4 := by
      rintro ⟨t, z⟩ ⟨_, hz⟩ het ht0
      have hrho : cliffRhoSq (sub24CliffordRadPush t z) ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [sub24_cliffordRadPush_cliffRhoSq hz.le ht0 het, show (2 : ℝ) * t = t + t by ring,
          Real.exp_add]
        have hesq : Real.exp t * Real.exp t ≤ 9 := by nlinarith [Real.exp_pos t]
        have hzle : cliffRhoSq z ≤ 1 / 144 := by
          have hz' : cliffRhoSq z < (1 / 12 : ℝ) ^ 2 := hz
          linarith
        have hnn := cliffRhoSq_nonneg z
        nlinarith
      exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4) le_rfl hrho).2.2.2.2
    let U_dom : Set (ℝ × Euc4) :=
      {p : ℝ × Euc4 | p.2 ∈ V_12 ∧ sub24CliffordRadPush p.1 p.2 ∈ Metric.ball (0 : Euc4) 4}
    have hPush_cont : ContinuousOn (fun p : ℝ × Euc4 => sub24CliffordRadPush p.1 p.2) (Set.univ ×ˢ V_12) :=
      sub24_cliffordRadPush_continuousOn.mono (Set.prod_mono Subset.rfl hV12_nz)
    have hUdom_open : IsOpen U_dom := by
      have hEq : U_dom = (Set.univ ×ˢ V_12) ∩ (fun p : ℝ × Euc4 => sub24CliffordRadPush p.1 p.2) ⁻¹'
          Metric.ball (0 : Euc4) 4 := by ext p; simp [U_dom]
      rw [hEq]
      exact hPush_cont.isOpen_inter_preimage (isOpen_univ.prod hV12_open) Metric.isOpen_ball
    have hFpush_cont : ContinuousOn F_push U_dom :=
      ((C.scaledEmbed_continuousOn hR4.le).mono Metric.ball_subset_closedBall).comp
        (hPush_cont.mono (by exact fun _ hp => ⟨trivial, hp.1⟩)) (fun _ hp => hp.2)
    let W_prod : Set (ℝ × Euc4) := U_dom ∩ F_push ⁻¹' U_good
    have hWprod_open : IsOpen W_prod := hFpush_cont.isOpen_inter_preimage hUdom_open hUgood_open
    have hSub_Wprod : Set.Icc (0 : ℝ) s ×ˢ B_box ⊆ W_prod := by
      rintro ⟨t, z⟩ ⟨⟨ht0, hts⟩, hzB⟩
      have hzV : z ∈ V_12 := by
        change cliffRhoSq z < (1 / 12 : ℝ) ^ 2
        have h1 := hzB.1
        nlinarith
      have het3 : Real.exp t ≤ 3 := (Real.exp_le_exp.mpr hts).trans hs3
      have hmem_out : sub24CliffordRadPush t z ∈ sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir := by
        have h := sub24_cliffordRadBox_push_subset hrmax0 hrmax12.le hylo hyhi ht0 hts hs3 hzB
        rwa [hexp_s] at h
      refine ⟨⟨hzV, hPush_b4 (t, z) ⟨⟨by linarith, by linarith⟩, hzV⟩ het3 ht0⟩, ?_, ?_⟩
      · rintro (hKo | hBd)
        · exact Set.disjoint_left.mp hBout_avoid_out ⟨_, hmem_out, rfl⟩ hKo
        · exact Set.disjoint_left.mp hBout_avoid_bdry ⟨_, hmem_out, rfl⟩ hBd
      · exact hBout_shell ⟨_, hmem_out, rfl⟩
    obtain ⟨V_t, V_z, _, hVz_open, hIt_Vt, hB_Vz, hProd_sub⟩ :=
      generalized_tube_lemma isCompact_Icc hBbox_cpt hWprod_open hSub_Wprod
    obtain ⟨η, hη0, hη_sub⟩ := hBbox_cpt.exists_thickening_subset_open hVz_open hB_Vz
    have hWmem : ∀ t : ℝ, 0 ≤ t → t ≤ s → ∀ z ∈ Metric.thickening η B_box, (t, z) ∈ W_prod :=
      fun t ht0 hts z hz => hProd_sub (Set.mk_mem_prod (hIt_Vt ⟨ht0, hts⟩) (hη_sub hz))
    have hTh_V12 : Metric.thickening η B_box ⊆ V_12 := fun z hz =>
      (hWmem 0 le_rfl hs0.le z hz).1.1
    have hTh_b4 : Metric.thickening η B_box ⊆ Metric.ball (0 : Euc4) 4 := fun z hz =>
      Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds (by norm_num : (0 : ℝ) ≤ 1 / 12) (by norm_num) (hTh_V12 hz).le).2.2.2.2
    let U_M : Set M := C.scaledEmbed '' Metric.thickening η B_box
    have hUM_open : IsOpen U_M := isOpen_scaledEmbed_image hR4 Metric.isOpen_thickening hTh_b4
    have hHalf_sub : Metric.cthickening (η / 2) B_box ⊆ Metric.thickening η B_box :=
      Metric.cthickening_subset_thickening' hη0 (half_lt_self hη0) B_box
    let K_half : Set M := C.scaledEmbed '' Metric.cthickening (η / 2) B_box
    have hKhalf_cl : IsClosed K_half :=
      (hBbox_cpt.cthickening.image_of_continuousOn
        ((C.scaledEmbed_continuousOn hR4.le).mono
          (hHalf_sub.trans (hTh_b4.trans Metric.ball_subset_closedBall)))).isClosed
    let cInv : M → Euc4 := fun y => C.scale⁻¹ • (C.e y - C.center)
    have hcInv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, cInv (C.scaledEmbed z) = z := fun z hz => by
      dsimp only [cInv, SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine]
      have hbw : C.center + C.scale • z ∈ Metric.ball C.center C.radius := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg C.scale_pos.le]
        have h4 : ‖z‖ < 4 := mem_ball_zero_iff.mp hz
        nlinarith [C.scale_pos]
      rw [C.e.right_inv (C.closedBall_subset_target (Metric.ball_subset_closedBall hbw)),
        add_sub_cancel_left, smul_smul, inv_mul_cancel₀ C.scale_pos.ne', one_smul]
    have hUM_src : U_M ⊆ C.e.source := by
      rintro _ ⟨z, hz, rfl⟩
      have hbw : C.center + C.scale • z ∈ Metric.ball C.center C.radius := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg C.scale_pos.le]
        have h4 : ‖z‖ < 4 := mem_ball_zero_iff.mp (hTh_b4 hz)
        nlinarith [C.scale_pos]
      exact C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall hbw))
    have hcInv_cont : ContinuousOn cInv U_M :=
      ((C.e.continuousOn.mono hUM_src).sub continuousOn_const).const_smul C.scale⁻¹
    let ψ : Euc4 → ℝ := fun z => max 0 (min 1 (1 - Metric.infDist z B_box / (η / 2)))
    have hψ_cont : Continuous ψ :=
      continuous_const.max (continuous_const.min
        (continuous_const.sub ((Metric.continuous_infDist_pt B_box).div_const (η / 2))))
    have hψ_bounds : ∀ z : Euc4, 0 ≤ ψ z ∧ ψ z ≤ 1 := fun z =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hψ_one : ∀ z ∈ B_box, ψ z = 1 := fun z hz => by
      dsimp only [ψ]
      rw [Metric.infDist_zero_of_mem hz, zero_div, sub_zero, min_self, max_eq_right zero_le_one]
    have hψ_zero : ∀ z : Euc4, z ∉ Metric.cthickening (η / 2) B_box → ψ z = 0 := fun z hz => by
      have hge : η / 2 ≤ Metric.infDist z B_box := by
        by_contra hlt; push Not at hlt
        have hmem : z ∈ Metric.thickening (η / 2) B_box :=
          (Metric.mem_thickening_iff_infDist_lt hBne).mpr hlt
        exact hz (Metric.thickening_subset_cthickening (η / 2) B_box hmem)
      have hdiv : 1 ≤ Metric.infDist z B_box / (η / 2) := (one_le_div (half_pos hη0)).mpr hge
      dsimp only [ψ]
      have hle0 : min 1 (1 - Metric.infDist z B_box / (η / 2)) ≤ 0 :=
        (min_le_right _ _).trans (by linarith)
      exact max_eq_left hle0
    let G_M : M → M := fun y =>
      if y ∈ U_M then C.scaledEmbed (sub24CliffordRadPush (s * ψ (cInv y)) (cInv y)) else y
    have hGM_eq_id_compl : ∀ y ∈ K_halfᶜ, G_M y = y := fun y hy => by
      dsimp only [G_M]
      split_ifs with hU
      · rcases hU with ⟨z, hz, rfl⟩
        have hz_not : z ∉ Metric.cthickening (η / 2) B_box := fun h => hy ⟨z, h, rfl⟩
        rw [hcInv_left z (hTh_b4 hz), hψ_zero z hz_not, mul_zero,
          sub24_cliffordRadPush_zero (hTh_V12 hz).le]
      · rfl
    have hGM_cont : Continuous G_M := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hU : y ∈ U_M
      · have hOn : ContinuousOn G_M U_M := by
          have hEq : Set.EqOn G_M (fun x => F_push (s * ψ (cInv x), cInv x)) U_M := fun x hx => by
            simp [G_M, F_push, hx]
          refine (hFpush_cont.comp
            ((continuousOn_const.mul (hψ_cont.comp_continuousOn hcInv_cont)).prodMk hcInv_cont)
            ?_).congr hEq
          rintro _ ⟨z, hz, rfl⟩
          change (s * ψ (cInv (C.scaledEmbed z)), cInv (C.scaledEmbed z)) ∈ U_dom
          rw [hcInv_left z (hTh_b4 hz)]
          have ht0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
          have hts : s * ψ z ≤ s := mul_le_of_le_one_right hs0.le (hψ_bounds z).2
          exact (hWmem (s * ψ z) ht0 hts z hz).1
        exact hOn.continuousAt (hUM_open.mem_nhds hU)
      · have hyK : y ∈ K_halfᶜ := fun h => hU (Set.image_mono hHalf_sub h)
        have hOn : ContinuousOn G_M K_halfᶜ := continuousOn_id.congr hGM_eq_id_compl
        exact hOn.continuousAt (hKhalf_cl.isOpen_compl.mem_nhds hyK)
    refine ⟨G_M ∘ f, hGM_cont.comp_continuousOn hf_cont, ?_, ?_, ?_⟩
    · intro p hp
      change G_M (f p) = f p
      have hnotU : f p ∉ U_M := by
        rintro ⟨z, hz, hEq⟩
        have hG := (hWmem 0 le_rfl hs0.le z hz).2.1
        change F_push (0, z) ∉ K_guard at hG
        dsimp only [F_push] at hG
        rw [sub24_cliffordRadPush_zero (hTh_V12 hz).le, hEq] at hG
        exact hG (Or.inr ⟨p, hp, rfl⟩)
      simp [G_M, hnotU]
    · rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ((hKo | hCar) | hBx)
      · change G_M (f p) ∈ K_out at hKo
        by_cases hU : f p ∈ U_M
        · rcases hU with ⟨z, hz, hEq⟩
          have hU' : f p ∈ U_M := ⟨z, hz, hEq⟩
          dsimp only [G_M] at hKo
          simp only [hU', ↓reduceIte] at hKo
          rw [← hEq, hcInv_left z (hTh_b4 hz)] at hKo
          have ht0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
          have hts : s * ψ z ≤ s := mul_le_of_le_one_right hs0.le (hψ_bounds z).2
          exact (hWmem (s * ψ z) ht0 hts z hz).2.1 (Or.inl hKo)
        · dsimp only [G_M] at hKo; simp only [hU, ↓reduceIte] at hKo
          exact Set.disjoint_left.mp hf_avoid_out ⟨p, hp, rfl⟩ hKo
      · change G_M (f p) ∈ C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2} at hCar
        by_cases hU : f p ∈ U_M
        · rcases hU with ⟨z, hz, hEq⟩
          have hU' : f p ∈ U_M := ⟨z, hz, hEq⟩
          dsimp only [G_M] at hCar
          simp only [hU', ↓reduceIte] at hCar
          rw [← hEq, hcInv_left z (hTh_b4 hz)] at hCar
          rcases hCar with ⟨w, hw_rho, hwEq⟩
          have hw_le : cliffRhoSq w ≤ cliffR0 ^ 2 := hw_rho
          have ht0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
          have hts : s * ψ z ≤ s := mul_le_of_le_one_right hs0.le (hψ_bounds z).2
          have het3 : Real.exp (s * ψ z) ≤ 3 := (Real.exp_le_exp.mpr hts).trans hs3
          have hPush4 : sub24CliffordRadPush (s * ψ z) z ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall
              (hWmem (s * ψ z) ht0 hts z hz).1.2
          have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hw_rho).2.2.2.2)
          have hzw : sub24CliffordRadPush (s * ψ z) z = w :=
            C.scaledEmbed_injOn hR4.le hPush4 hw4 hwEq.symm
          have hz_gt : cliffR0 ^ 2 < cliffRhoSq z := by
            by_contra hle; push Not at hle
            exact Set.disjoint_left.mp hf_avoid_car ⟨p, hp, rfl⟩ ⟨z, hle, hEq⟩
          have he2 : 1 ≤ Real.exp (2 * (s * ψ z)) := Real.one_le_exp (by linarith)
          have hpush_rho : cliffRhoSq w = Real.exp (2 * (s * ψ z)) * cliffRhoSq z := by
            rw [← hzw, sub24_cliffordRadPush_cliffRhoSq (hTh_V12 hz).le ht0 het3]
          nlinarith [cliffRhoSq_nonneg z, hw_le]
        · dsimp only [G_M] at hCar; simp only [hU, ↓reduceIte] at hCar
          exact Set.disjoint_left.mp hf_avoid_car ⟨p, hp, rfl⟩ hCar
      · change G_M (f p) ∈ C.scaledEmbed '' B_box at hBx
        by_cases hU : f p ∈ U_M
        · rcases hU with ⟨z, hz, hEq⟩
          have hU' : f p ∈ U_M := ⟨z, hz, hEq⟩
          dsimp only [G_M] at hBx
          simp only [hU', ↓reduceIte] at hBx
          rw [← hEq, hcInv_left z (hTh_b4 hz)] at hBx
          rcases hBx with ⟨w, hwB, hwEq⟩
          have ht0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
          have hts : s * ψ z ≤ s := mul_le_of_le_one_right hs0.le (hψ_bounds z).2
          have het3 : Real.exp (s * ψ z) ≤ 3 := (Real.exp_le_exp.mpr hts).trans hs3
          have hPush4 : sub24CliffordRadPush (s * ψ z) z ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall
              (hWmem (s * ψ z) ht0 hts z hz).1.2
          have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (sub24_cliffordRadBox_subset_ball2 hrmax0 (by linarith) hwB))
          have hzw : sub24CliffordRadPush (s * ψ z) z = w :=
            C.scaledEmbed_injOn hR4.le hPush4 hw4 hwEq.symm
          have hzB : z ∈ B_box :=
            sub24_cliffordRadBox_backward_invariant hylo hyhi ht0 het3 (hTh_V12 hz).le (hzw.symm ▸ hwB)
          have hψ1 : ψ z = 1 := hψ_one z hzB
          have hz_gt : cliffR0 ^ 2 < cliffRhoSq z := by
            by_contra hle; push Not at hle
            exact Set.disjoint_left.mp hf_avoid_car ⟨p, hp, rfl⟩ ⟨z, hle, hEq⟩
          have hpush_rho : cliffRhoSq w = lam ^ 2 * cliffRhoSq z := by
            rw [← hzw, hψ1, mul_one,
              sub24_cliffordRadPush_cliffRhoSq (hTh_V12 hz).le hs0.le hs3,
              show (2 : ℝ) * s = s + s by ring, Real.exp_add, hexp_s, sq]
          have hlam_mul : lam ^ 2 * cliffR0 ^ 2 = (cliffR0 + 2 * ε_r) ^ 2 := by
            dsimp only [lam]; field_simp [cliffR0_pos.ne']
          have hlt_sq : (cliffR0 + ε_r) ^ 2 < (cliffR0 + 2 * ε_r) ^ 2 := by
            nlinarith [cliffR0_pos]
          have hgt_w : (cliffR0 + 2 * ε_r) ^ 2 < cliffRhoSq w := by
            rw [hpush_rho, ← hlam_mul]
            exact mul_lt_mul_of_pos_left hz_gt (sq_pos_of_pos (by linarith))
          linarith [hwB.1]
        · dsimp only [G_M] at hBx; simp only [hU, ↓reduceIte] at hBx
          exact hU (Set.image_mono (Metric.self_subset_thickening hη0 B_box) hBx)
    · rintro _ ⟨p, hp, rfl⟩
      change G_M (f p) ∈ U_shell
      by_cases hU : f p ∈ U_M
      · rcases hU with ⟨z, hz, hEq⟩
        have hU' : f p ∈ U_M := ⟨z, hz, hEq⟩
        dsimp only [G_M]
        simp only [hU', ↓reduceIte]
        rw [← hEq, hcInv_left z (hTh_b4 hz)]
        have ht0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
        have hts : s * ψ z ≤ s := mul_le_of_le_one_right hs0.le (hψ_bounds z).2
        exact (hWmem (s * ψ z) ht0 hts z hz).2.2
      · dsimp only [G_M]; simp only [hU, ↓reduceIte]; exact hf_shell ⟨p, hp, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hBne
    refine ⟨f, hf_cont, fun _ _ => rfl, ?_, hf_shell⟩
    change Disjoint (f '' parabLens2D)
      (K_out ∪ C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2} ∪ C.scaledEmbed '' B_box)
    rw [hBne, Set.image_empty, Set.union_empty]
    exact hf_avoid_out.union_right hf_avoid_car

end ManifoldBoxClear

/-! ## Section 4: Body-and-NeckSlab-Preserving Pass 1 -/

section BodyPreservingPass1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every Step-B raw-collar boundary `B.f_raw i '' parabLensBdry2D` lies inside the
predeclared Whitney-clear `outCaps.toF3S2.clean.carrierUnion`! -/
lemma sub24_stepB_bdry_subset_carrierUnion
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0) (i : B.Idx) :
    B.f_raw i '' parabLensBdry2D ⊆ outCaps.toF3S2.clean.carrierUnion := by
  rintro _ ⟨p, hp, rfl⟩
  rw [B.hf_raw_bdry i p hp]
  rcases hp.2 with hF | hG
  · have hEq : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] =
        parabSheetF (WithLp.toLp 2 ![p 0, (0 : ℝ)]) := by
      ext k; fin_cases k <;> simp [parabSheetF, hF]
    rw [hEq, B.hΦ_sheetF i (p 0) 0 (by linarith [hp.1, B.hδs0 i]) (by simp [(B.hδs0 i).le])]
    have hball : B.φ_F i (WithLp.toLp 2 ![p 0, (0 : ℝ)]) ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
      B.hφF_ball i ⟨WithLp.toLp 2 ![p 0, (0 : ℝ)],
        ⟨by simp; linarith [hp.1, B.hδs0 i], by simp [(B.hδs0 i).le]⟩, rfl⟩
    let u : ClosedD2 := ⟨B.φ_F i (WithLp.toLp 2 ![p 0, (0 : ℝ)]),
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hball)⟩
    rw [discCoreMap4D_eq_core _ u]
    exact s24c_baseCap0_sub_carrier outCaps (B.baseIdx i)
      ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.range_core_subset ⟨u, rfl⟩)
  · have hEq : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] =
        parabSheetG (WithLp.toLp 2 ![(0 : ℝ), p 0]) := by
      ext k; fin_cases k <;> simp [parabSheetG, hG]
    rw [hEq, B.hΦ_sheetG i 0 (p 0) (by linarith [hp.1, B.hδs0 i]) (by simp [(B.hδs0 i).le])]
    have hball : B.φ_G i (WithLp.toLp 2 ![(0 : ℝ), p 0]) ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
      B.hφG_ball i ⟨WithLp.toLp 2 ![(0 : ℝ), p 0],
        ⟨by simp [(B.hδs0 i).le], by simp; linarith [hp.1, B.hδs0 i]⟩, rfl⟩
    let u : ClosedD2 := ⟨B.φ_G i (WithLp.toLp 2 ![(0 : ℝ), p 0]),
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hball)⟩
    rw [discCoreMap4D_eq_core _ u]
    let c := B.parIdx i
    let l := S1.parTorusLabel c.1.1 c.1.2.1 c.1.2.2
    let α := S1.parTorusAlpha c.1.1 c.1.2.1 c.1.2.2
    have hho : |(if c.2 then -(8 * α) else 8 * α)| ≤ 1 / 2 := by
      cases c.2
      · exact extra05E_abs_eight_le_half (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).1
      · exact extra05E_abs_neg_eight_le_half (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).1
    obtain ⟨e, _, hfr, _, _, _⟩ :=
      (sub24_baseCap0 outCaps (l, c.2)).swarmParSubCap_handle_control_v5
        (S1.parTorusSgn c.1.1 c.1.2.1 c.1.2.2) hho
        (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).2.1
        (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).2.2
    have hmem_orig := C0.hCpar_sub_orig c ((C0.C_par c).disc.range_core_subset ⟨u, rfl⟩)
    rcases hmem_orig with ⟨q, hq⟩
    rw [sub24_parCap0_framing_eq] at hq
    exact s24c_baseCap0_sub_carrier outCaps (l, c.2) ⟨e q, (hfr q).symm.trans hq⟩

/-- Three-case classification of every `.localFill` puncture ball `(l, j)` relative to
`extra05_bodyAndNeckSlabObs Qv`:
- `exterior`: completely disjoint from `extra05_bodyAndNeckSlabObs Qv` (standard `v0d_clear_localFill_puncture_noUF`);
- `interior`: completely contained in `Qv.swarmClosedTorusCarrier l` (already avoided by `f`, literal no-op);
- `boundary`: contained in a small Clifford polar box `B_box` whose push-out envelope `B_out` avoids
  `sub24BodyNeckObsWithoutCarrier Qv l ∪ Z_bdry` and all other closed `.localFill` balls! -/
def Sub24Pass1LocalBallClass
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (Z_bdry : Set M)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) : Prop :=
  Disjoint (s24cPunctureClosedBall S1 l j) (extra05_bodyAndNeckSlabObs Qv) ∨
  s24cPunctureClosedBall S1 l j ⊆ Qv.swarmClosedTorusCarrier l ∨
  ∃ (ε_r y_lo y_hi : ℝ) (D_dir : Set Euc4),
    0 < ε_r ∧ cliffR0 + 2 * ε_r ≤ 1 / 16 ∧ y_lo ≤ 0 ∧ 0 ≤ y_hi ∧ IsClosed D_dir ∧
    s24cPunctureClosedBall S1 l j ⊆
      (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordRadBox (cliffR0 + ε_r) y_lo y_hi D_dir ∧
    Disjoint
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir)
      (sub24BodyNeckObsWithoutCarrier Qv l ∪ Z_bdry) ∧
    (∀ l' (j' : Fin (S1.C l').g), ¬ S1.isParTorus l' j' →
      (⟨l', j'⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ≠ ⟨l, j⟩ →
      Disjoint
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir)
        (s24cPunctureClosedBall S1 l' j'))

private lemma sub24_pass1_ball_in_28_100
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {p₀ y₁ : M} {l : Qv.Q.S.κ} {j : Fin (S1.C l).g}
    (hy₁ : y₁ ∈ s24cPunctureClosedBall S1 l j)
    (hy₁_sh : dist (r p₀) (r y₁) < (26 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    s24cPunctureClosedBall S1 l j ⊆
      {y : M | dist (r p₀) (r y) < (28 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  intro y hy
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη₁ := s24c_r1SlabClear_le_of_shell hy₁_sh
  have hd : dist (r y₁) (r y) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
    have h := (s24c_punctureClosedBall_small Qv hLift S1 l j y₁ hy₁ y hy).trans_le
      (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
    rwa [s24c_r1PreSlab2_eq_div] at h
  have htri := dist_triangle (r p₀) (r y₁) (r y)
  change dist (r p₀) (r y) < (28 / 100 : ℝ) * R
  linarith

private lemma sub24_cornerImgBall_in_3_10
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    {p₀ y₁ : M} {l : Qv.Q.S.κ}
    (hy₁ : y₁ ∈ (Qv.Q.cornerChart l).chart.imgBall)
    (hy₁_sh : dist (r p₀) (r y₁) < (28 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    (Qv.Q.cornerChart l).chart.imgBall ⊆
      {y : M | dist (r p₀) (r y) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  intro y hy
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη₁ : extra05_r1SlabClearRadius η_fill (r y₁) ≤ (4 / 3 : ℝ) * R := by
    have hlip := s24c_r1SlabClear_lipschitz η_fill (r p₀) (r y₁)
    have h1 := (abs_le.mp hlip).1
    have h2 := (abs_le.mp hlip).2
    linarith
  have hd : dist (r y₁) (r y) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
    have h1 := (Qv.Q.cornerChart l).imgBall_small y₁ hy₁ y hy
    have h2 : stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) (r y₁) ≤
        stage4TwoRoundEta_v4 η_fill (r y₁) := by
      rw [stage4PieceRadius_eq_div_A3]
      have hdiv : _ / (7680 : ℝ) ≤ stage4TwoRoundEta_v4 η_fill (r y₁) / 7680 :=
        div_le_div_of_nonneg_right (stage4TargetRadius_lt_etaFill_A3 _ (r y₁)).le (by norm_num)
      have hpos := (stage4TwoRoundEta_v4 η_fill).pos (r y₁)
      linarith
    have h3 := (h1.trans_le h2).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
    rwa [s24c_r1PreSlab2_eq_div] at h3
  have htri := dist_triangle (r p₀) (r y₁) (r y)
  change dist (r p₀) (r y) < (3 / 10 : ℝ) * R
  linarith

set_option maxHeartbeats 1800000 in
/-- **Body-and-NeckSlab-Preserving Pass 1 (`sub24_pass1_clear_localFill_preserve_bodyNeckSlab`)**:
Clears ALL closed `.localFill` puncture balls `s24cLocalFillUnion S1` inside `< (3 / 10) * R`
while preserving **ALL of `extra05_bodyAndNeckSlabObs Qv`** (hence ALL of `body.thickening`,
`K_nar_out`, `K_nar_in`, `s24cBaseObs Qv K_par`), using:
- Phase 1A (`v0d_clear_localFill_puncture_noUF`) for exterior `.localFill` balls (`< 28/100 * R`),
- Automatic no-op for interior `.localFill` balls (`⊆ Qv.swarmClosedTorusCarrier l`),
- Phase 1B (`sub24_cliffRadPush_clear_box_one`) for boundary `.localFill` balls (`< 3/10 * R`)! -/
theorem sub24_pass1_clear_localFill_preserve_bodyNeckSlab
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    {Z_bdry : Set M}
    (hClass : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Sub24Pass1LocalBallClass Qv hLift S1 Z_bdry l j)
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f_raw : Euc 2 → M}
    (hf_cont : ContinuousOn f_raw parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_raw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_bdry_Z : f_raw '' parabLensBdry2D ⊆ Z_bdry)
    (hf_disj : Disjoint (f_raw '' parabLens2D) (extra05_bodyAndNeckSlabObs Qv))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f_raw p)) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₁ : Euc 2 → M,
      ContinuousOn f₁ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₁ '' parabLens2D) (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hObs_cl : IsClosed (extra05_bodyAndNeckSlabObs Qv) :=
    extra05_isClosed_bodyAndNeckSlabObs Qv hLift
  -- Shrink `ρ_c` to `ρ_col` so `Φ_col '' thickening ρ_col parabLensBdry4D` also avoids `extra05_bodyAndNeckSlabObs Qv`!
  have hBdry4_disj : Disjoint (Φ_col '' parabLensBdry4D) (extra05_bodyAndNeckSlabObs Qv) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hz0, hz3, hz1, hz2⟩, rfl⟩ hObs
    let p : Euc 2 := WithLp.toLp 2 ![z 1, z 2]
    have hp : p ∈ parabLensBdry2D := ⟨hz1, hz2⟩
    have hzEq : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] = z := by
      ext k; fin_cases k
      · exact hz0.symm
      · rfl
      · rfl
      · exact hz3.symm
    have hfp : f_raw p = Φ_col z := (hf_bdry p hp).trans (congrArg Φ_col hzEq)
    exact Set.disjoint_left.mp hf_disj ⟨p, sub24_parabLensBdry2D_subset_parabLens2D hp, hfp⟩ hObs
  let W_col : Set Euc4 :=
    Metric.thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' (extra05_bodyAndNeckSlabObs Qv)ᶜ
  have hWcol_open : IsOpen W_col :=
    hΦ_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hObs_cl.isOpen_compl
  have hB4_Wcol : parabLensBdry4D ⊆ W_col := fun z hz =>
    ⟨Metric.self_subset_thickening hρc0 parabLensBdry4D hz,
      fun h => Set.disjoint_left.mp hBdry4_disj ⟨z, hz, rfl⟩ h⟩
  obtain ⟨ρ_a, hρa0, hρa_sub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open hWcol_open hB4_Wcol
  let ρ_col : ℝ := min ρ_a ρ_c
  have hρcol0 : 0 < ρ_col := lt_min hρa0 hρc0
  have hρcol1 : ρ_col < 1 / 4 := (min_le_right _ _).trans_lt hρc1
  have hTh_sub_c : Metric.thickening ρ_col parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.thickening_mono (min_le_right _ _) _
  have hTh_sub_a : Metric.thickening ρ_col parabLensBdry4D ⊆ Metric.thickening ρ_a parabLensBdry4D :=
    Metric.thickening_mono (min_le_left _ _) _
  have hΦ_disj_obs : Disjoint (Φ_col '' Metric.thickening ρ_col parabLensBdry4D)
      (extra05_bodyAndNeckSlabObs Qv) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hObs
    exact (hρa_sub (hTh_sub_a hz)).2 hObs
  -- Finite index set of `.localFill` balls inside the `< (3 / 10) * R` shell:
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).toFinset
  let LocIdx := Σ l : Qv.Q.S.κ, Fin (S1.C l).g
  let S_loc : Finset LocIdx :=
    (L_fin.sigma fun l => (Finset.univ : Finset (Fin (S1.C l).g))).filter
      fun x => ¬ S1.isParTorus x.1 x.2
  have hSloc_notPar : ∀ x ∈ S_loc, ¬ S1.isParTorus x.1 x.2 := fun x hx =>
    (Finset.mem_filter.mp hx).2
  let S_ext : Finset LocIdx :=
    S_loc.filter fun x => Disjoint (s24cPunctureClosedBall S1 x.1 x.2) (extra05_bodyAndNeckSlabObs Qv)
  let S_int : Finset LocIdx :=
    (S_loc \ S_ext).filter fun x => s24cPunctureClosedBall S1 x.1 x.2 ⊆ Qv.swarmClosedTorusCarrier x.1
  let S_bdy : Finset LocIdx := (S_loc \ S_ext) \ S_int
  let ctr : LocIdx → M := fun x =>
    (S1.B.base x.1).F (S1.ρ x.1) (euc2ProdToEuc4 ((S1.C x.1).u x.2, 0))
  have hctr_in_ball : ∀ x : LocIdx, ctr x ∈ s24cPunctureClosedBall S1 x.1 x.2 := fun x => by
    let p : StandardHandle :=
      (⟨(S1.C x.1).u x.2, mem_closedBall_zero_iff.mpr
        (by linarith [(S1.C x.1).size_pos (S1.δ x.1) x.2, (S1.C x.1).size_in (S1.δ x.1) x.2])⟩,
       ⟨0, mem_closedBall_self zero_le_one⟩)
    exact ⟨handleToEuc4 p, ⟨p, by simpa [p] using ((S1.C x.1).size_pos (S1.δ x.1) x.2).le, rfl⟩, rfl⟩
  have hBall_in_union : ∀ x ∈ S_loc, s24cPunctureClosedBall S1 x.1 x.2 ⊆ s24cLocalFillUnion S1 := by
    intro x hx y hy
    refine Set.mem_iUnion.mpr ⟨x.1, Set.mem_iUnion.mpr ⟨x.2, ?_⟩⟩
    cases hk : S1.kind x.1 x.2 with
    | parallelTorus =>
        exact False.elim (hSloc_notPar x hx (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill => exact hy
  have hBall_cl : ∀ x : LocIdx, IsClosed (s24cPunctureClosedBall S1 x.1 x.2) := fun x =>
    (s24cPunctureClosedBall_isCompact S1 x.1 x.2).isClosed
  -- Phase 1A: clear all exterior `.localFill` balls `S_ext` inside `< (28 / 100) * R` preserving `extra05_bodyAndNeckSlabObs Qv`!
  let P_pts : Set M := (S_ext.image ctr : Set M)
  have hΦ_disj_P : Disjoint (Φ_col '' Metric.thickening ρ_col parabLensBdry4D) P_pts := by
    refine (hΦ_disj.mono_left (Set.image_mono hTh_sub_c)).mono_right ?_
    rintro _ hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x, hxS, rfl⟩
    exact Or.inr (hBall_in_union x (Finset.mem_filter.mp hxS).1 (hctr_in_ball x))
  obtain ⟨f₀, hf₀_c, hf₀_b, hf₀_d, hf₀_s⟩ :=
    s24c_resmooth_miss_finite_pts P.continuous_r
      (by norm_num : (0 : ℝ) < 26 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 12)
      (by norm_num : 2 * (26 / 100 : ℝ) + (26 / 100) * (1 / 12) ≤ 1)
      (s24c_r1SlabClear_lipschitz η_fill)
      hObs_cl (Finset.finite_toSet _)
      hρcol0 hρcol1 (hΦ_sm.mono hTh_sub_c) (hΦ_inj.mono hTh_sub_c)
      (fun z hz => hΦ_bij z (hTh_sub_c hz))
      hΦ_disj_obs hΦ_disj_P
      (fun y hy => (hΦ_shell y (Set.image_mono hTh_sub_c hy)).trans (by linarith))
      hf_cont hf_bdry hf_disj
      (fun p hp => (hf_shell p hp).trans (by linarith))
  let U_28 : Set M := {y : M | dist (r p₀) (r y) < (28 / 100 : ℝ) * R}
  have hU28_open : IsOpen U_28 := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hInd_ext : ∀ done : Finset LocIdx, done ⊆ S_ext →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (extra05_bodyAndNeckSlabObs Qv ∪ ⋃ x ∈ done, s24cPunctureClosedBall S1 x.1 x.2) ∧
        (∀ x ∈ S_ext \ done, ctr x ∉ f '' parabLens2D) ∧
        (∀ x ∈ S_ext \ done, ∀ y ∈ f '' parabLens2D ∩ s24cPunctureClosedBall S1 x.1 x.2,
          dist (r p₀) (r y) < (26 / 100 : ℝ) * R) ∧
        f '' parabLens2D ⊆ U_28 := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₀, hf₀_c, hf₀_b, ?_, fun x hx hmem => ?_, fun x _ y hy => ?_, ?_⟩
      · simpa using hf₀_d.mono_right Set.subset_union_left
      · exact Set.disjoint_left.mp hf₀_d hmem
          (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem ctr (Finset.mem_sdiff.mp hx).1)))
      · rcases hy.1 with ⟨p, hp, rfl⟩; exact hf₀_s p hp
      · rintro _ ⟨p, hp, rfl⟩; exact (hf₀_s p hp).trans (by dsimp only [R]; linarith)
    | @insert a s ha_not ih =>
      intro hsub
      have haE : a ∈ S_ext := hsub (Finset.mem_insert_self a s)
      have haS : a ∈ S_loc := (Finset.mem_filter.mp haE).1
      have haDisjObs : Disjoint (s24cPunctureClosedBall S1 a.1 a.2) (extra05_bodyAndNeckSlabObs Qv) :=
        (Finset.mem_filter.mp haE).2
      have hsE : s ⊆ S_ext := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_ctr, hf_far, hf_u⟩ := ih hsE
      by_cases hAlready : Disjoint (f '' parabLens2D) (s24cPunctureClosedBall S1 a.1 a.2)
      · refine ⟨f, hf_c, hf_b, ?_, fun x hx => hf_ctr x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩),
          fun x hx => hf_far x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_u⟩
        rw [Set.disjoint_left]; rintro y hy (hb | hu)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl hb)
        · rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hyx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Set.disjoint_left.mp hAlready hy hyx
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_a⟩ := Set.not_disjoint_iff.mp hAlready
        have ha_sd : a ∈ S_ext \ s := Finset.mem_sdiff.mpr ⟨haE, ha_not⟩
        have hBa_sub_U : s24cPunctureClosedBall S1 a.1 a.2 ⊆ U_28 :=
          sub24_pass1_ball_in_28_100 Qv hLift S1 hy₁_a (hf_far a ha_sd y₁ ⟨hy₁_f, hy₁_a⟩)
        let K_rem_ctr : Set M := ((S_ext \ insert a s).image ctr : Set M)
        let K_rem_far : Set M :=
          (⋃ x ∈ S_ext \ insert a s, s24cPunctureClosedBall S1 x.1 x.2) ∩
            {y : M | (26 / 100 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_av : Set M :=
          (extra05_bodyAndNeckSlabObs Qv ∪ ⋃ x ∈ s, s24cPunctureClosedBall S1 x.1 x.2) ∪
            (K_rem_ctr ∪ K_rem_far)
        have hKav_cl : IsClosed K_av :=
          (hObs_cl.union (s.finite_toSet.isClosed_biUnion fun x _ => hBall_cl x)).union
            ((Finset.finite_toSet _).isClosed.union
              (((S_ext \ insert a s).finite_toSet.isClosed_biUnion fun x _ => hBall_cl x).inter
                (isClosed_le continuous_const (continuous_const.dist P.continuous_r))))
        have hBa_av : Disjoint (s24cPunctureClosedBall S1 a.1 a.2) K_av := by
          rw [Set.disjoint_left]; rintro y hya ((hb | hs') | (hc' | hfar'))
          · exact Set.disjoint_left.mp haDisjObs hya hb
          · rcases Set.mem_iUnion₂.mp hs' with ⟨x, hxs, hyx⟩
            have hne : a ≠ x := fun h => ha_not (h ▸ hxs)
            exact Set.disjoint_left.mp
              (hCL.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS)
                (hSloc_notPar x (Finset.mem_filter.mp (hsE hxs)).1) hne) hya hyx
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hc') with ⟨x, hx, rfl⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hCL.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS)
                (hSloc_notPar x (Finset.mem_filter.mp hxsd.1).1) hne) hya (hctr_in_ball x)
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hCL.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS)
                (hSloc_notPar x (Finset.mem_filter.mp hxsd.1).1) hne) hya hyx
        have hf_av : Disjoint (f '' parabLens2D) K_av := by
          rw [Set.disjoint_left]; rintro y hy (hd' | (hc' | hfar'))
          · exact Set.disjoint_left.mp hf_d hy hd'
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hc') with ⟨x, hx, rfl⟩
            have hxsd := Finset.mem_sdiff.mp hx
            exact hf_ctr x (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) hy
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hlt := hf_far x
              (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) y ⟨hy, hyx⟩
            have hge : (26 / 100 : ℝ) * R ≤ dist (r p₀) (r y) := hfar'.2
            linarith
        have hf_bdry_a : Disjoint (f '' parabLensBdry2D) (s24cPunctureClosedBall S1 a.1 a.2) := by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hya
          rw [hf_b p hp] at hya
          exact Set.disjoint_left.mp hΦ_disj
            ⟨_, Metric.self_subset_thickening hρc0 _ ⟨rfl, rfl, hp.1, hp.2⟩, rfl⟩
            (Or.inr (hBall_in_union a haS hya))
        obtain ⟨U_loc, hUloc_o, hB_sub, hF_cd, hF_bij, hF_inj⟩ :=
          hCL.hLoc_chart a.1 a.2 (hSloc_notPar a haS)
        obtain ⟨_, f', _, hf'_c, hf'_b, hf'_d, hf'_u⟩ :=
          v0d_clear_localFill_puncture_noUF S1 a.1 a.2 (hSloc_notPar a haS)
            hUloc_o hB_sub hF_cd hF_bij hF_inj hKav_cl hU28_open hBa_av hBa_sub_U
            hf_c hf_av hf_u hf_bdry_a (hf_ctr a ha_sd)
        refine ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hf_b p hp), ?_, ?_, ?_, hf'_u⟩
        · rw [Set.disjoint_left]; rintro y hy (hb | hu)
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl hb))))
          · rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hyx⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hyx))
            · exact Set.disjoint_left.mp hf'_d hy
                (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩)))))
        · intro x hx hmem
          exact Set.disjoint_left.mp hf'_d hmem
            (Or.inl (Or.inl (Or.inr (Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem ctr hx))))))
        · intro x hx y ⟨hyf, hyx⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inl (Or.inr (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨x, hx, hyx⟩, hge⟩))))
  obtain ⟨f_A, hfA_c, hfA_b, hfA_d, _, _, hfA_u⟩ := hInd_ext S_ext (Finset.Subset.refl _)
  -- Phase 1B: clear all boundary `.localFill` balls `S_bdy` inside `< (3 / 10) * R` via `sub24_cliffRadPush_clear_box_one`!
  let U_30 : Set M := {y : M | dist (r p₀) (r y) < (3 / 10 : ℝ) * R}
  have hU30_open : IsOpen U_30 := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hInd_bdy : ∀ done : Finset LocIdx, done ⊆ S_bdy →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (extra05_bodyAndNeckSlabObs Qv ∪
            (⋃ x ∈ S_ext, s24cPunctureClosedBall S1 x.1 x.2) ∪
            (⋃ x ∈ done, s24cPunctureClosedBall S1 x.1 x.2)) ∧
        (∀ x ∈ S_bdy \ done, ∀ y ∈ f '' parabLens2D ∩ s24cPunctureClosedBall S1 x.1 x.2,
          dist (r p₀) (r y) < (28 / 100 : ℝ) * R) ∧
        f '' parabLens2D ⊆ U_30 := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f_A, hfA_c, hfA_b, ?_, fun x _ y hy => hfA_u hy.1, ?_⟩
      · simpa using hfA_d
      · rintro y hy
        have h28 : dist (r p₀) (r y) < (28 / 100 : ℝ) * R := hfA_u hy
        change dist (r p₀) (r y) < (3 / 10 : ℝ) * R
        linarith
    | @insert a s ha_not ih =>
      intro hsub
      have haB : a ∈ S_bdy := hsub (Finset.mem_insert_self a s)
      have haS_notE : a ∈ S_loc \ S_ext := (Finset.mem_sdiff.mp haB).1
      have haS : a ∈ S_loc := (Finset.mem_sdiff.mp haS_notE).1
      have ha_notE : a ∉ S_ext := (Finset.mem_sdiff.mp haS_notE).2
      have ha_notI : a ∉ S_int := (Finset.mem_sdiff.mp haB).2
      have hsB : s ⊆ S_bdy := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_u⟩ := ih hsB
      by_cases hAlready : Disjoint (f '' parabLens2D) (s24cPunctureClosedBall S1 a.1 a.2)
      · refine ⟨f, hf_c, hf_b, ?_, fun x hx => hf_far x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_u⟩
        rw [Set.disjoint_left]; rintro y hy ((hb | he) | hu)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl hb))
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr he))
        · rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hyx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Set.disjoint_left.mp hAlready hy hyx
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_a⟩ := Set.not_disjoint_iff.mp hAlready
        have ha_sd : a ∈ S_bdy \ s := Finset.mem_sdiff.mpr ⟨haB, ha_not⟩
        have hcls := hClass a.1 a.2 (hSloc_notPar a haS)
        have hnot1 : ¬ Disjoint (s24cPunctureClosedBall S1 a.1 a.2) (extra05_bodyAndNeckSlabObs Qv) :=
          fun h => ha_notE (Finset.mem_filter.mpr ⟨haS, h⟩)
        have hnot2 : ¬ s24cPunctureClosedBall S1 a.1 a.2 ⊆ Qv.swarmClosedTorusCarrier a.1 :=
          fun h => ha_notI (Finset.mem_filter.mpr ⟨haS_notE, h⟩)
        obtain ⟨ε_r, y_lo, y_hi, D_dir, hε0, hε16, hylo, hyhi, hD_cl, hBa_box, hBout_disj, hBout_loc⟩ :=
          (hcls.resolve_left hnot1).resolve_left hnot2
        have hBout_img : (Qv.Q.cornerChart a.1).chart.scaledEmbed ''
            sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir ⊆ (Qv.Q.cornerChart a.1).chart.imgBall := by
          rintro _ ⟨z, hz, rfl⟩
          have hlam_le3 : (cliffR0 + 2 * ε_r) / cliffR0 ≤ 3 := by
            rw [div_le_iff₀ cliffR0_pos]
            have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
            have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith [cliffR0_pos]
            linarith
          have hlam_r : (cliffR0 + 2 * ε_r) / cliffR0 * (cliffR0 + ε_r) ≤ 1 / 4 := by
            have h1 : cliffR0 + ε_r ≤ 1 / 16 := by linarith
            nlinarith [cliffR0_pos]
          exact (Qv.Q.cornerChart a.1).chart.scaledEmbed_subset_imgBall
            (Qv.Q.cornerChart a.1).scale_four.le
            ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (sub24_cliffordRadBox_subset_ball2 (by positivity [cliffR0_pos]) hlam_r hz)), rfl⟩
        have hy₁_img : y₁ ∈ (Qv.Q.cornerChart a.1).chart.imgBall := by
          rcases hBa_box hy₁_a with ⟨z, hz, hEq⟩
          rw [← hEq]
          exact (Qv.Q.cornerChart a.1).chart.scaledEmbed_subset_imgBall
            (Qv.Q.cornerChart a.1).scale_four.le
            ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (sub24_cliffordRadBox_subset_ball2 (by linarith [cliffR0_pos]) (by linarith) hz)), rfl⟩
        have hBout_U : (Qv.Q.cornerChart a.1).chart.scaledEmbed ''
            sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir ⊆ U_30 :=
          hBout_img.trans (sub24_cornerImgBall_in_3_10 Qv hy₁_img (hf_far a ha_sd y₁ ⟨hy₁_f, hy₁_a⟩))
        let K_rem_far : Set M :=
          (⋃ x ∈ S_bdy \ insert a s, s24cPunctureClosedBall S1 x.1 x.2) ∩
            {y : M | (28 / 100 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_out : Set M :=
          sub24BodyNeckObsWithoutCarrier Qv a.1 ∪
            (⋃ x ∈ S_ext, s24cPunctureClosedBall S1 x.1 x.2) ∪
            (⋃ x ∈ s, s24cPunctureClosedBall S1 x.1 x.2) ∪
            K_rem_far
        have hKout_cl : IsClosed K_out :=
          (((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hFull.cornerChart_lf a.1).union
            (S_ext.finite_toSet.isClosed_biUnion fun x _ => hBall_cl x)).union
            (s.finite_toSet.isClosed_biUnion fun x _ => hBall_cl x)).union
            (((S_bdy \ insert a s).finite_toSet.isClosed_biUnion fun x _ => hBall_cl x).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
        have hf_avoid_out : Disjoint (f '' parabLens2D) K_out := by
          rw [Set.disjoint_left]; rintro y hy (((hW | hE) | hS) | hF)
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (by
              rcases hW with (((h1 | h2) | h3) | h4) | h5
              · exact Or.inl (Or.inl (Or.inl h1))
              · exact Or.inl (Or.inl (Or.inr h2))
              · rcases Set.mem_iUnion.mp h3 with ⟨m, hm⟩
                exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m.1, hm⟩))
              · rcases Set.mem_iUnion.mp h4 with ⟨m, hm⟩
                exact Or.inr (Set.mem_iUnion.mpr ⟨m.1, hm⟩)
              · exact Or.inr (Set.mem_iUnion.mpr ⟨a.1, Or.inr h5⟩))))
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr hE))
          · exact Set.disjoint_left.mp hf_d hy (Or.inr hS)
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hlt := hf_far x
              (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) y ⟨hy, hyx⟩
            have hge : (28 / 100 : ℝ) * R ≤ dist (r p₀) (r y) := hF.2
            linarith
        have hf_avoid_car : Disjoint (f '' parabLens2D)
            ((Qv.Q.cornerChart a.1).chart.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2}) := by
          rw [← sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift a.1]
          exact hf_d.mono_right fun y hy => Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a.1, hy⟩))))
        have hBout_out : Disjoint
            ((Qv.Q.cornerChart a.1).chart.scaledEmbed '' sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir)
            K_out := by
          rw [Set.disjoint_left]; rintro y hy (((hW | hE) | hS) | hF)
          · exact Set.disjoint_left.mp hBout_disj hy (Or.inl hW)
          · rcases Set.mem_iUnion₂.mp hE with ⟨x, hxE, hyx⟩
            have hne : x ≠ a := fun h => ha_notE (h ▸ hxE)
            exact Set.disjoint_left.mp
              (hBout_loc x.1 x.2 (hSloc_notPar x (Finset.mem_filter.mp hxE).1) hne) hy hyx
          · rcases Set.mem_iUnion₂.mp hS with ⟨x, hxs, hyx⟩
            have hne : x ≠ a := fun h => ha_not (h ▸ hxs)
            have hxS : x ∈ S_loc := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hsB hxs)).1).1
            exact Set.disjoint_left.mp (hBout_loc x.1 x.2 (hSloc_notPar x hxS) hne) hy hyx
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : x ≠ a := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            have hxS : x ∈ S_loc := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxsd.1).1).1
            exact Set.disjoint_left.mp (hBout_loc x.1 x.2 (hSloc_notPar x hxS) hne) hy hyx
        have hf_bdry_eq : f '' parabLensBdry2D = f_raw '' parabLensBdry2D := by
          ext y; constructor
          · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, (hf_bdry p hp).trans (hf_b p hp).symm⟩
          · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, (hf_b p hp).trans (hf_bdry p hp).symm⟩
        have hBout_bdry : Disjoint
            ((Qv.Q.cornerChart a.1).chart.scaledEmbed '' sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir)
            (f '' parabLensBdry2D) := by
          rw [hf_bdry_eq]
          exact hBout_disj.mono_right (hf_bdry_Z.trans Set.subset_union_right)
        obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_u⟩ :=
          sub24_cliffRadPush_clear_box_one (Qv.Q.cornerChart a.1).chart (Qv.Q.cornerChart a.1).scale_four
            hε0 hε16 hylo hyhi hD_cl hKout_cl hU30_open hf_c hf_avoid_out hf_avoid_car hf_u
            hBout_out hBout_bdry hBout_U
        refine ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hf_b p hp), ?_, ?_, hf'_u⟩
        · rw [Set.disjoint_left]; rintro y hy ((hObs | hE) | hU)
          · rcases sub24_extra05_bodyAndNeckSlabObs_subset_split Qv hLift a.1 hObs with hW | hCar
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hW)))))
            · rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift a.1] at hCar
              exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hCar))
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hE)))))
          · rcases Set.mem_iUnion₂.mp hU with ⟨x, hx, hyx⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact Set.disjoint_left.mp hf'_d hy (Or.inr (hBa_box hyx))
            · exact Set.disjoint_left.mp hf'_d hy
                (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩)))))
        · intro x hx y ⟨hyf, hyx⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨x, hx, hyx⟩, hge⟩)))
  obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, _, hf₁_u⟩ := hInd_bdy S_bdy (Finset.Subset.refl _)
  refine ⟨f₁, hf₁_c, hf₁_b, ?_, fun p hp => hf₁_u ⟨p, hp, rfl⟩⟩
  rw [Set.disjoint_left]; rintro y hy (hObs | hLoc)
  · exact Set.disjoint_left.mp hf₁_d hy (Or.inl (Or.inl hObs))
  · rcases Set.mem_iUnion.mp hLoc with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hl with ⟨j, hj⟩
    cases hk : S1.kind l j with
    | parallelTorus => simp [hk] at hj
    | localFill =>
        simp only [hk] at hj
        have hnot : ¬ S1.isParTorus l j := by
          simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
        have hl_mem : l ∈ L_fin :=
          (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).mem_toFinset.mpr
            ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨j, by simp [hk, hj]⟩),
              le_of_lt (show dist (r p₀) (r y) < (3 / 10 : ℝ) * R from hf₁_u hy)⟩
        have hxS : (⟨l, j⟩ : LocIdx) ∈ S_loc :=
          Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hl_mem, Finset.mem_univ j⟩, hnot⟩
        by_cases hxE : (⟨l, j⟩ : LocIdx) ∈ S_ext
        · exact Set.disjoint_left.mp hf₁_d hy (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨⟨l, j⟩, hxE, hj⟩)))
        · by_cases hxI : (⟨l, j⟩ : LocIdx) ∈ S_int
          · have hsubC := (Finset.mem_filter.mp hxI).2
            exact Set.disjoint_left.mp hf₁_d hy
              (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hsubC hj⟩)))))
          · have hxB : (⟨l, j⟩ : LocIdx) ∈ S_bdy :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, hxE⟩, hxI⟩
            exact Set.disjoint_left.mp hf₁_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨⟨l, j⟩, hxB, hj⟩))

/-- Family wrapper of `sub24_pass1_clear_localFill_preserve_bodyNeckSlab` across all `i : B.Idx`. -/
theorem sub24_pass1_rawFamily_preserve_bodyNeckSlab
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (hClass : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Sub24Pass1LocalBallClass Qv hLift S1 outCaps.toF3S2.clean.carrierUnion l j)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0) :
    ∃ f₁ : B.Idx → Euc 2 → M,
      (∀ i, ContinuousOn (f₁ i) parabLens2D) ∧
      (∀ i p, p ∈ parabLensBdry2D →
        f₁ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      (∀ i, Disjoint (f₁ i '' parabLens2D)
        (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1)) ∧
      (∀ i p, p ∈ parabLens2D →
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁ i p)) <
          (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
  have hEach : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D) (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    have hth_sub : Metric.thickening (B.ρ_c i) parabLensBdry4D ⊆
        Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (B.hρc_lt_hi i).le _
    exact sub24_pass1_clear_localFill_preserve_bodyNeckSlab Qv hLift hFull S1 hCL hClass
      (B.hρc0 i) ((B.hρc_lt_hi i).trans (B.hρhi_lt i))
      ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
      (fun z hz => B.hΦ_bij i z (hth_sub hz))
      ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
      (fun y hy => B.hCol_shell i y (Set.image_mono hth_sub hy))
      (B.hf_raw_cont i) (B.hf_raw_bdry i)
      (sub24_stepB_bdry_subset_carrierUnion B i)
      (B.hf_raw_disj_bodyNeckSlab i)
      (B.hf_raw_shell i)
  choose f hf₁ hf₂ hf₃ hf₄ using hEach
  exact ⟨f, hf₁, hf₂, hf₃, hf₄⟩

end BodyPreservingPass1

#print axioms sub24_fullTorProtected_narrowClosedShellC
#print axioms sub24_narrowShellC_bodyClear_iff_residual
#print axioms sub24_exact_sep_of_narrowShellC_stepC
#print axioms sub24_cliffordRadPush_cliffRhoSq
#print axioms sub24_cliffordRadPush_diff
#print axioms sub24_cliffordRadPush_dir
#print axioms sub24_cliffordRadBox_backward_invariant
#print axioms sub24_cliffRadPush_clear_box_one
#print axioms sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le
#print axioms sub24_bodyNeckObsWithoutCarrier_isClosed
#print axioms sub24_bodyNeckObsWithoutCarrier_disj_whitney_open
#print axioms sub24_stepB_bdry_subset_carrierUnion
#print axioms sub24_pass1_clear_localFill_preserve_bodyNeckSlab
#print axioms sub24_pass1_rawFamily_preserve_bodyNeckSlab

end Poincare4DModern.Core
