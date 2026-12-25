import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2A_LocalPatchTransportAndR2Audit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6A3_UnifiedFourTubing4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 Final Seal (Part 03A) — Top-Down M3 Skeleton, Seam Audit on `SwarmV5PreparedBase_R2` + `Part2A`, & `Part6A3` Supply Verification

Implements Claude Lead Msg 04 §1.3 & §2 ("top-down M3 skeleton & seam audit on the SINGLE
strengthened base `SwarmV5PreparedBase_R2 η_fill P A`, dropping `SwarmW14FineStage3Bundle`
completely"):

## Top-Down M3 Audit of `Part2A` (`SwarmW13M1PreSymFamily` + `SwarmW13M2PushedWhitney`)

Auditing every one of the 26 fields of `SwarmV5TubedCapsPackage m2.S3'` (`cap_transverse`,
`distinct_pair_fill`, `self_pair_fill`, `capA/B_outer_eq`, `cap_collar_clear`,
`added_outer_meridian`, `added_foreign_body`, `added_puncture`, `capA/B_whitney_clear`,
`capA/B_int_disj_core`, `transverse_small`, `transverse_lf`) reveals:

1. **Formal M1 Quantifier Obstruction on `Part2A`'s `SwarmW13M1PreHyp`**
   (`swarmV5Seal_part2A_m1_band_obstruction`):
   `SwarmW13M1PreSymFamily.U_cap_avoid_whitney_band` constrains `base.U` alone (without mentioning
   any field of `pre`), while `SwarmW12UncondMeridianTubing` does NOT exclude `U.gA/gB` from the
   Whitney outer band `{7/16 ≤ ‖p.1‖ < 1/2}`. Hence `SwarmW13M1PreSymFamily base` is formally
   `IsEmpty` if `base.U` meets that band; M1 must construct `(base, pre)` jointly via `Part6A3`
   on the SAME single base `SwarmV5PreparedBase_R2 η_fill P A`!
2. **Exact 6 Minimal M3 Seam Requirements (`SwarmV5SealM3PreSeam` + `SwarmV5SealM3M2Seam`)**:
   - **S1 (Double-3-Hop Scale Headroom)**: `p1aFineStage3Radius δ ≤ chainControlRadius (chainControlRadius δ 3) 3`
     (`swarmV5Seal_p1aFineStage3_le_chain3_chain3`), giving `chainControlRadius δ 3` on both
     `body k ∪ U_k` and `W' l ∪ pre.closedEnvelope l`, so M3's 3-hop star union hits
     `δ = stage4PieceRadius_A3 η_fill` (`transverse_small`).
   - **S2 (`W'` avoids `base.U`'s canonical 1D Clause-6 segments `swarmV5SealUSegSet`)**:
     eliminates triple points `U ∩ U ∩ W'` AND keeps `cap.core ∘ closedD2Seg = M₀.core ∘ closedD2Seg`
     verbatim on all `U`-pairs, transferring `base.U`'s `η_fill`-controlled filling discs with ZERO
     diameter loss!
   - **S3 (`U` avoids `W'` double points)**: eliminates triple points `U ∩ W' ∩ W'` so each hit
     `x ∈ OpenD2` on `U` lands on a unique `(l, y)` away from `W'` double points.
   - **S4 (`U` vs `MA_par/MB_par` and `MA_par/MB_par` mutual transversality + interior hits +
     `m2.ε_sym ≤ ε_max`)**: guarantees that for M3's computed stability threshold `ε_max > 0`,
     every hit of `(m2.sym l).sphere.parallelPushoff off` with `U` or another `sym` pushoff is
     transverse and cancels pairwise via `Part1D`'s local ribbon homotopy (`±MA_par / ±MB_par`)!
   - **S5 (`W'` avoids `U ∩ MA_par/MB_par` hits + `sym_model_disj_own_caps`)**: keeps every
     `U ∩ M_par` hit outside the excised pipe balls and restricts all `S_sym` intersections to
     the four parallel sheets `±MA_par, ±MB_par`.
   - **S6 (`hW'_band_self_avoid` + `U_g_disj_charts` + `hW'_bodyDisc_eq`)**: keeps guiding arcs on
     `W' l '' ball 0 (bandStart l)` 100% disjoint from `outerCollar l` AND from the tiny closed
     `body l ∪ punc l` disc `{(u - 1)² + (v - 1)² ≤ (9/64)²}` (whose complement in `ball 0 (bandStart l)`
     is explicitly path-connected around the QNF collar annulus!).

## Exports (0 `sorry`, strictly standard axioms)
- `swarmV5Seal_part2A_m1_band_obstruction`
- `swarmV5Seal_p1aFineStage3_le_chain3_chain3`, `swarmV5Seal_m2_starUnion_small_fine`,
  `swarmV5Seal_m3_starUnion_small`
- `swarmV5SealUSegSet` + compactness, `ball 0 (1/2)` containment, and fixed-locus clearance lemmas
- `SwarmV5SealM3PreSeam`, `SwarmV5SealM3M2Seam`
- `SwarmV5SealM1AuditedHyp`, `SwarmV5SealM2AuditedHyp`, `SwarmV5SealM3AuditedHyp`
- `swarmV5Seal_m4_p1aWhitneyCompletionHyp_v5_canon_of_audited` (wires directly to literal
  `Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon`)
- `swarmV5Seal_part6A3_supplies_preSeam` (verifies that `#20 v4`'s ALREADY-COMPILED
  `SwarmW09CUnifiedFourTubing` directly supplies every field of `SwarmV5SealM3PreSeam`!)
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section M3AuditAndScaleHeadroom

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Formal `Part2A` M1 Quantifier Obstruction (`swarmV5Seal_part2A_m1_band_obstruction`)**:
Because `SwarmW13M1PreSymFamily.U_cap_avoid_whitney_band` constrains `base.U` alone while
`SwarmW12UncondMeridianTubing` does NOT exclude `U.gA/gB` from the outer Whitney band
`{bandStart l ≤ ‖p.1‖}`, ANY `base : SwarmV5PreparedBase_R2` whose `U` meets a Whitney outer band
renders `SwarmW13M1PreSymFamily base` formally **empty**!
Hence audited M1 must construct `(base, pre)` jointly (e.g. from `Part6A3`'s unified 4-family
confined tubing on `SwarmV5PreparedBase_R2`), rather than universally quantifying over arbitrary `base`. -/
theorem swarmV5Seal_part2A_m1_band_obstruction
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (k l : base.B.S3.S.κ) (b : Bool) (x : ClosedD2) (p : StandardHandle)
    (hp_band : base.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖)
    (hHit : (if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core) x =
      (base.B.S3.S.whitney l).framing p) :
    IsEmpty (SwarmW13M1PreSymFamily base) :=
  ⟨fun pre => by
    cases b
    · exact Set.disjoint_left.mp (pre.U_cap_avoid_whitney_band k l false) ⟨x, rfl⟩ ⟨p, hp_band, hHit.symm⟩
    · exact Set.disjoint_left.mp (pre.U_cap_avoid_whitney_band k l true) ⟨x, rfl⟩ ⟨p, hp_band, hHit.symm⟩⟩

/-- **Double-3-Hop Scale Headroom (`swarmV5Seal_p1aFineStage3_le_chain3_chain3`)**:
`p1aFineStage3Radius δ` (already proved on all `Part6A3` envelopes and `W₀` discs!) sits strictly
below TWO nested 3-hop chain radii of `δ` — paying simultaneously for M2's star union (`W₀ → W'`)
AND M3's star union (`U → capA/capB`) inside `δ = stage4PieceRadius_A3 η_fill`! -/
lemma swarmV5Seal_p1aFineStage3_le_chain3_chain3 (δ : ControlRadius) (t : HalfLine) :
    p1aFineStage3Radius δ t ≤
      chainControlRadius (chainControlRadius δ 3 (by omega)) 3 (by omega) t :=
  (p1aFineStage3Radius_le_pipe δ t).trans
    (chainControlRadius_antitone (chainControlRadius δ 3 (by omega)) (by omega) (by omega) t)

lemma swarmV5Seal_p1aFineStage3_le_chain3 (δ : ControlRadius) (t : HalfLine) :
    p1aFineStage3Radius δ t ≤ chainControlRadius δ 3 (by omega) t :=
  (swarmV5Seal_p1aFineStage3_le_chain3_chain3 δ t).trans
    (chainControlRadius_le_self (chainControlRadius δ 3 (by omega)) (by omega) t)

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **M2 3-Hop Star-Union Scale Lemma (Preserving M3 Headroom)**:
When `W₀ l` and every `pre.closedEnvelope k` satisfy the double-fine radius
`chainControlRadius (chainControlRadius δ 3) 3`, the M2 star union
`W' l ∪ pre.closedEnvelope l` (which is contained in the star union of `W₀ l` with intersecting
envelopes since `W₀ l` meets `pre.closedEnvelope l` at `pre.sym_q l`) has control diameter
`chainControlRadius δ 3` — preserving a FULL 3-hop budget for M3! -/
theorem swarmV5Seal_m2_starUnion_small_fine
    {α : Type*} {δ : ControlRadius} {W₀ : Set M} {Env : α → Set M} {S : Set M}
    (hW₀ : HasControlDiameter r (chainControlRadius (chainControlRadius δ 3 (by omega)) 3 (by omega)) W₀)
    (hEnv : ∀ k, HasControlDiameter r (chainControlRadius (chainControlRadius δ 3 (by omega)) 3 (by omega)) (Env k))
    (hSub : S ⊆ W₀ ∪ ⋃ k ∈ {k : α | (W₀ ∩ Env k).Nonempty}, Env k) :
    HasControlDiameter r (chainControlRadius δ 3 (by omega)) S :=
  (swarmW13_hasControlDiameter_starUnion3 hW₀ (fun k _ => hEnv k)).mono hSub

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **M3 3-Hop Star-Union Scale Lemma (`transverse_small`)**:
When `body k ∪ U_k` and every intersecting `W' l ∪ pre.closedEnvelope l` have control diameter
`chainControlRadius δ 3`, the piped cap union `body k ∪ capA k ∪ capB k` has control diameter `δ`! -/
theorem swarmV5Seal_m3_starUnion_small
    {α : Type*} {δ : ControlRadius} {U_k : Set M} {WEnv : α → Set M} {Cap_k : Set M}
    (hU : HasControlDiameter r (chainControlRadius δ 3 (by omega)) U_k)
    (hWEnv : ∀ l, HasControlDiameter r (chainControlRadius δ 3 (by omega)) (WEnv l))
    (hSub : Cap_k ⊆ U_k ∪ ⋃ l ∈ {l : α | (U_k ∩ WEnv l).Nonempty}, WEnv l) :
    HasControlDiameter r δ Cap_k :=
  (swarmW13_hasControlDiameter_starUnion3 hU (fun l _ => hWEnv l)).mono hSub

end M3AuditAndScaleHeadroom

/-! ## Section 2: Canonical `base.U` 1D Pairing-Segment Set (`swarmV5SealUSegSet`) -/

section CanonicalUSegments

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Core map of the `(k, b)`-th intermediate tubed meridian cap in `base.U`. -/
abbrev swarmV5SealUCore
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A) (k : base.B.S3.S.κ) (b : Bool) : C(ClosedD2, M) :=
  if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core

/-- Canonical chosen opposite-sign involution for distinct `base.U` caps `(k, b) ≠ (l, b')`. -/
def swarmV5SealUDistInv
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (k l : base.B.S3.S.κ) (b b' : Bool) (hne : (k, b) ≠ (l, b')) :
    {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base k b p.1 = swarmV5SealUCore base l b' p.2} →
      {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base k b p.1 = swarmV5SealUCore base l b' p.2} :=
  Classical.choose (base.U.distinct_pair_fill k l b b' hne)

/-- Canonical chosen opposite-sign involution for self-intersections of `base.U` cap `(k, b)`. -/
def swarmV5SealUSelfInv
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (k : base.B.S3.S.κ) (b : Bool) :
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5SealUCore base k b p.1 = swarmV5SealUCore base k b p.2} →
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5SealUCore base k b p.1 = swarmV5SealUCore base k b p.2} :=
  Classical.choose (base.U.self_pair_fill k b)

/-- Closed straight line segment in `ClosedD2` between `x₁` and `x₂`. -/
def swarmV5SealClosedSeg (x₁ x₂ : ClosedD2) : Set ClosedD2 :=
  Set.range (closedD2SegPath x₁ x₂)

lemma swarmV5Seal_isCompact_closedSeg (x₁ x₂ : ClosedD2) :
    IsCompact (swarmV5SealClosedSeg x₁ x₂) :=
  isCompact_range (closedD2SegPath x₁ x₂).continuous

lemma swarmV5Seal_mem_closedSeg_left (x₁ x₂ : ClosedD2) :
    x₁ ∈ swarmV5SealClosedSeg x₁ x₂ :=
  ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, closedD2SegPath_zero x₁ x₂⟩

lemma swarmV5Seal_mem_closedSeg_right (x₁ x₂ : ClosedD2) :
    x₂ ∈ swarmV5SealClosedSeg x₁ x₂ :=
  ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, closedD2SegPath_one x₁ x₂⟩

lemma swarmV5Seal_closedSeg_lt_half {x₁ x₂ : ClosedD2}
    (h₁ : ‖(x₁ : Euc 2)‖ < 1 / 2) (h₂ : ‖(x₂ : Euc 2)‖ < 1 / 2)
    {x : ClosedD2} (hx : x ∈ swarmV5SealClosedSeg x₁ x₂) :
    ‖(x : Euc 2)‖ < 1 / 2 := by
  rcases hx with ⟨t, rfl⟩
  change ‖(1 - t.1) • (x₁ : Euc 2) + t.1 • (x₂ : Euc 2)‖ < 1 / 2
  have ht0 : 0 ≤ t.1 := t.2.1
  have ht1 : t.1 ≤ 1 := t.2.2
  have htri := norm_add_le ((1 - t.1) • (x₁ : Euc 2)) (t.1 • (x₂ : Euc 2))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0] at htri
  have h1' : (1 - t.1) * ‖(x₁ : Euc 2)‖ + t.1 * ‖(x₂ : Euc 2)‖ < (1 - t.1) * (1 / 2) + t.1 * (1 / 2) := by
    by_cases ht_eq : t.1 = 0
    · rw [ht_eq]; linarith
    · have ht_pos : 0 < t.1 := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
      have h1a : (1 - t.1) * ‖(x₁ : Euc 2)‖ ≤ (1 - t.1) * (1 / 2) :=
        mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr ht1)
      have h2a : t.1 * ‖(x₂ : Euc 2)‖ < t.1 * (1 / 2) := mul_lt_mul_of_pos_left h₂ ht_pos
      linarith
  linarith

/-- **Canonical 1D Pairing-Segment Set `swarmV5SealUSegSet base k b ⊆ ClosedD2`**:
Union of all straight segments `closedD2Seg` in `ClosedD2` used by `base.U`'s canonical Clause-6
involutions (`distinct_pair_fill` on both sides + `self_pair_fill` on both components) for cap
`(k, b)`. Contains every self- and cross-double point of `base.U` on `(k, b)`. -/
def swarmV5SealUSegSet
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (k : base.B.S3.S.κ) (b : Bool) : Set ClosedD2 :=
  (⋃ (l : base.B.S3.S.κ) (b' : Bool) (hne : (k, b) ≠ (l, b'))
      (p : {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base k b p.1 = swarmV5SealUCore base l b' p.2}),
      swarmV5SealClosedSeg p.1.1 (swarmV5SealUDistInv base k l b b' hne p).1.1) ∪
  (⋃ (l : base.B.S3.S.κ) (b' : Bool) (hne : (l, b') ≠ (k, b))
      (p : {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base l b' p.1 = swarmV5SealUCore base k b p.2}),
      swarmV5SealClosedSeg p.1.2 (swarmV5SealUDistInv base l k b' b hne p).1.2) ∪
  (⋃ (p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5SealUCore base k b p.1 = swarmV5SealUCore base k b p.2}),
      swarmV5SealClosedSeg p.1.1 (swarmV5SealUSelfInv base k b p).1.1 ∪
      swarmV5SealClosedSeg p.1.2 (swarmV5SealUSelfInv base k b p).1.2)

/-- Every intersection between two (or the same) intermediate tubed caps of `base.U` lies strictly
in `{‖x‖ < 1 / 2} × {‖y‖ < 1 / 2}` (proved unconditionally from `base.U` alone). -/
lemma swarmV5Seal_U_inter_lt_half
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    {k l : base.B.S3.S.κ} {b b' : Bool} {x y : ClosedD2}
    (hne : (k, b, x) ≠ (l, b', y))
    (hHit : swarmV5SealUCore base k b x = swarmV5SealUCore base l b' y) :
    ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(y : Euc 2)‖ < 1 / 2 := by
  have hone : ∀ (k₁ l₁ : base.B.S3.S.κ) (b₁ b₂ : Bool) (x₁ y₁ : ClosedD2),
      (k₁, b₁, x₁) ≠ (l₁, b₂, y₁) →
      swarmV5SealUCore base k₁ b₁ x₁ = swarmV5SealUCore base l₁ b₂ y₁ →
      ‖(x₁ : Euc 2)‖ < 1 / 2 := by
    intro k₁ l₁ b₁ b₂ x₁ y₁ hne₁ hHit₁
    by_contra hge
    push Not at hge
    let p₀ : StandardHandle := (x₁, ⟨0, mem_closedBall_self zero_le_one⟩)
    let q₀ : StandardHandle := (y₁, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hx_raw : swarmV5SealUCore base k₁ b₁ x₁ = base.B.S3.pkg.rawMeridianFraming k₁ b₁ p₀ := by
      cases b₁
      · exact base.U.meridianA_tubed_outer_eq k₁ p₀ hge
      · exact base.U.meridianB_tubed_outer_eq k₁ p₀ hge
    have hq_fr : (if b₂ then (base.U.meridianB_tubed l₁).framing else (base.U.meridianA_tubed l₁).framing) q₀ =
        base.B.S3.pkg.rawMeridianFraming k₁ b₁ p₀ := by
      have h1 : (if b₂ then (base.U.meridianB_tubed l₁).framing else (base.U.meridianA_tubed l₁).framing) q₀ =
          swarmV5SealUCore base l₁ b₂ y₁ := by cases b₂ <;> rfl
      rw [h1, ← hHit₁, hx_raw]
    rcases base.U.cap_cases l₁ b₂ q₀ with hraw | hadd
    · rw [hq_fr] at hraw
      by_cases hk : k₁ = l₁
      · subst hk
        by_cases hb : b₁ = b₂
        · subst hb
          have hpq : p₀ = q₀ := by
            cases b₁
            · exact base.B.S3.pkg.meridianA_framing_injective k₁ hraw
            · exact base.B.S3.pkg.meridianB_framing_injective k₁ hraw
          have hx : x₁ = y₁ := congrArg Prod.fst hpq
          exact hne₁ (by subst hx; rfl)
        · cases b₁ <;> cases b₂
          · exact hb rfl
          · exact Set.disjoint_left.mp (base.B.S3.pkg.lift k₁).meridians_disjoint ⟨p₀, rfl⟩ ⟨q₀, hraw.symm⟩
          · exact Set.disjoint_left.mp (base.B.S3.pkg.lift k₁).meridians_disjoint ⟨q₀, hraw.symm⟩ ⟨p₀, rfl⟩
          · exact hb rfl
      · exact Set.disjoint_left.mp (base.B.S3.pkg.CC.pairwise_disjoint hk)
          (base.B.S3.pkg.rawMeridianFraming_subset_imgBall k₁ b₁ ⟨p₀, rfl⟩)
          (hraw ▸ base.B.S3.pkg.rawMeridianFraming_subset_imgBall l₁ b₂ ⟨q₀, rfl⟩)
    · rw [hq_fr] at hadd
      exact Set.disjoint_left.mp (base.U.added_outer_meridian l₁ k₁ b₂ b₁) hadd ⟨p₀, hge, rfl⟩
  exact ⟨hone k l b b' x y hne hHit, hone l k b' b y x hne.symm hHit.symm⟩

lemma swarmV5Seal_U_dp_mem_segSet
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    {k l : base.B.S3.S.κ} {b b' : Bool} {x y : ClosedD2}
    (hne : (k, b, x) ≠ (l, b', y))
    (hHit : swarmV5SealUCore base k b x = swarmV5SealUCore base l b' y) :
    x ∈ swarmV5SealUSegSet base k b := by
  by_cases hkb : (k, b) = (l, b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
    have hxy : x ≠ y := fun h => hne (by subst h; rfl)
    right
    exact Set.mem_iUnion.mpr ⟨⟨(x, y), hxy, hHit⟩, Or.inl (swarmV5Seal_mem_closedSeg_left _ _)⟩
  · left; left
    exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr ⟨hkb,
      Set.mem_iUnion.mpr ⟨⟨(x, y), hHit⟩, swarmV5Seal_mem_closedSeg_left _ _⟩⟩⟩⟩

lemma swarmV5Seal_USegSet_lt_half
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    {k : base.B.S3.S.κ} {b : Bool} {x : ClosedD2}
    (hx : x ∈ swarmV5SealUSegSet base k b) :
    ‖(x : Euc 2)‖ < 1 / 2 := by
  rcases hx with (h1 | h2) | h3
  · rcases Set.mem_iUnion.mp h1 with ⟨l, h1⟩
    rcases Set.mem_iUnion.mp h1 with ⟨b', h1⟩
    rcases Set.mem_iUnion.mp h1 with ⟨hne, h1⟩
    rcases Set.mem_iUnion.mp h1 with ⟨p, hxseg⟩
    have hne1 : (k, b, p.1.1) ≠ (l, b', p.1.2) := fun h => hne (by
      injection h with h1 h2; injection h2 with h3 _; exact Prod.ext h1 h3)
    have hne2 : (k, b, (swarmV5SealUDistInv base k l b b' hne p).1.1) ≠
        (l, b', (swarmV5SealUDistInv base k l b b' hne p).1.2) := fun h => hne (by
      injection h with h1 h2; injection h2 with h3 _; exact Prod.ext h1 h3)
    exact swarmV5Seal_closedSeg_lt_half
      (swarmV5Seal_U_inter_lt_half base hne1 p.2).1
      (swarmV5Seal_U_inter_lt_half base hne2 (swarmV5SealUDistInv base k l b b' hne p).2).1 hxseg
  · rcases Set.mem_iUnion.mp h2 with ⟨l, h2⟩
    rcases Set.mem_iUnion.mp h2 with ⟨b', h2⟩
    rcases Set.mem_iUnion.mp h2 with ⟨hne, h2⟩
    rcases Set.mem_iUnion.mp h2 with ⟨p, hxseg⟩
    have hne1 : (l, b', p.1.1) ≠ (k, b, p.1.2) := fun h => hne (by
      injection h with h1 h2; injection h2 with h3 _; exact Prod.ext h1 h3)
    have hne2 : (l, b', (swarmV5SealUDistInv base l k b' b hne p).1.1) ≠
        (k, b, (swarmV5SealUDistInv base l k b' b hne p).1.2) := fun h => hne (by
      injection h with h1 h2; injection h2 with h3 _; exact Prod.ext h1 h3)
    exact swarmV5Seal_closedSeg_lt_half
      (swarmV5Seal_U_inter_lt_half base hne1 p.2).2
      (swarmV5Seal_U_inter_lt_half base hne2 (swarmV5SealUDistInv base l k b' b hne p).2).2 hxseg
  · rcases Set.mem_iUnion.mp h3 with ⟨p, hxseg | hxseg⟩
    · have hne1 : (k, b, p.1.1) ≠ (k, b, p.1.2) := fun h => p.2.1 (congrArg (fun z => z.2.2) h)
      have hne2 : (k, b, (swarmV5SealUSelfInv base k b p).1.1) ≠ (k, b, (swarmV5SealUSelfInv base k b p).1.2) :=
        fun h => (swarmV5SealUSelfInv base k b p).2.1 (congrArg (fun z => z.2.2) h)
      exact swarmV5Seal_closedSeg_lt_half
        (swarmV5Seal_U_inter_lt_half base hne1 p.2.2).1
        (swarmV5Seal_U_inter_lt_half base hne2 (swarmV5SealUSelfInv base k b p).2.2).1 hxseg
    · have hne1 : (k, b, p.1.1) ≠ (k, b, p.1.2) := fun h => p.2.1 (congrArg (fun z => z.2.2) h)
      have hne2 : (k, b, (swarmV5SealUSelfInv base k b p).1.1) ≠ (k, b, (swarmV5SealUSelfInv base k b p).1.2) :=
        fun h => (swarmV5SealUSelfInv base k b p).2.1 (congrArg (fun z => z.2.2) h)
      exact swarmV5Seal_closedSeg_lt_half
        (swarmV5Seal_U_inter_lt_half base hne1 p.2.2).2
        (swarmV5Seal_U_inter_lt_half base hne2 (swarmV5SealUSelfInv base k b p).2.2).2 hxseg

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma swarmV5Seal_locallyFinite_finite_inter_compact {α : Type*}
    {f : α → Set M} (hf : LocallyFinite f) {C : Set M} (hC : IsCompact C) :
    {i : α | (C ∩ f i).Nonempty}.Finite := by
  classical
  have hcov : ∀ x ∈ C, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ {i : α | (U ∩ f i).Nonempty}.Finite := by
    intro x _
    obtain ⟨U, hU_nhds, hU_fin⟩ := hf x
    obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
    exact ⟨V, hVo, hxV, hU_fin.subset fun i hi =>
      Set.Nonempty.mono (s := V ∩ f i) (t := f i ∩ U) (fun z hz => ⟨hz.2, hVU hz.1⟩) hi⟩
  choose U hVo hxU hUfin using fun x : C => hcov x.1 x.2
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : C => U x) (fun x => hVo x)
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  refine (s.finite_toSet.biUnion fun x _ => hUfin x).subset ?_
  rintro i ⟨y, hyC, hyf⟩
  obtain ⟨x, hxs, hyU⟩ := Set.mem_iUnion₂.mp (hs hyC)
  exact Set.mem_iUnion₂.mpr ⟨x, hxs, y, hyU, hyf⟩

/-- `swarmV5SealUSegSet base k b` is a **finite union of compact closed line segments**, hence
**compact** (so its complement in `ClosedD2` is open and any hit outside it admits a positive
excision-ball radius avoiding every Clause-6 segment of `base.U`!). -/
theorem swarmV5Seal_isCompact_USegSet
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (k : base.B.S3.S.κ) (b : Bool) :
    IsCompact (swarmV5SealUSegSet base k b) := by
  classical
  have hC_cpt : IsCompact (Set.range (swarmV5SealUCore base k b)) :=
    isCompact_range (swarmV5SealUCore base k b).continuous
  have hL_fin : {l : base.B.S3.S.κ |
      (Set.range (swarmV5SealUCore base k b) ∩
        ((base.B.S3.pkg.lift l).model.toThickened.thickening ∪
          Set.range (base.U.meridianA_tubed l).framing ∪
          Set.range (base.U.meridianB_tubed l).framing)).Nonempty}.Finite :=
    swarmV5Seal_locallyFinite_finite_inter_compact base.U.transverse_lf hC_cpt
  have hsub_tr : ∀ l b', Set.range (swarmV5SealUCore base l b') ⊆
      (base.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (base.U.meridianA_tubed l).framing ∪
        Set.range (base.U.meridianB_tubed l).framing := by
    rintro l b' _ ⟨x, rfl⟩
    cases b'
    · exact Or.inl (Or.inr ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    · exact Or.inr ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hDist_fin : ∀ (l : base.B.S3.S.κ) (b' : Bool) (hne : (k, b) ≠ (l, b')),
      {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base k b p.1 = swarmV5SealUCore base l b' p.2}.Finite := by
    intro l b' hne
    let D₁ : CInfFramedDisc (preparedWeakenBoundary
        (if b then (base.B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (base.B.S3.pkg.lift k).genus_one.symm)
         else (base.B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (base.B.S3.pkg.lift k).genus_one.symm))
        (swarmW05_K_subset_obstacle base.B.S3.S)) := by
      cases b
      · exact base.U.meridianA_tubed k
      · exact base.U.meridianB_tubed k
    let D₂ : CInfFramedDisc (preparedWeakenBoundary
        (if b' then (base.B.S3.pkg.lift l).model.toThickened.basisB ((0 : Fin 1).cast (base.B.S3.pkg.lift l).genus_one.symm)
         else (base.B.S3.pkg.lift l).model.toThickened.basisA ((0 : Fin 1).cast (base.B.S3.pkg.lift l).genus_one.symm))
        (swarmW05_K_subset_obstacle base.B.S3.S)) := by
      cases b'
      · exact base.U.meridianA_tubed l
      · exact base.U.meridianB_tubed l
    have hD₁_bij : ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D₁.extMap (handleToEuc4 p)) ∘ D₁.extMap) (handleToEuc4 p)) := by
      cases b
      · exact base.U.meridianA_tubed_bij k
      · exact base.U.meridianB_tubed_bij k
    have hD₁_c : D₁.core = swarmV5SealUCore base k b := by cases b <;> rfl
    have hD₂_c : D₂.core = swarmV5SealUCore base l b' := by cases b' <;> rfl
    have hD₁_m : discCoreMap4D D₁ =
        if b then discCoreMap4D (base.U.meridianB_tubed k) else discCoreMap4D (base.U.meridianA_tubed k) := by
      cases b <;> rfl
    have hD₂_m : discCoreMap4D D₂ =
        if b' then discCoreMap4D (base.U.meridianB_tubed l) else discCoreMap4D (base.U.meridianA_tubed l) := by
      cases b' <;> rfl
    have hres := disc_pert_transverse_stability_disc P.orient P.orient.chartSign_locallyConstant
      D₁ hD₁_bij D₂
      (fun x y hEq => by
        rw [hD₁_c, hD₂_c] at hEq
        have h12 := swarmV5Seal_U_inter_lt_half base
          (fun h => hne (by injection h with h1 h2; injection h2 with h3 _; exact Prod.ext h1 h3)) hEq
        exact ⟨by linarith [h12.1], by linarith [h12.2]⟩)
      (fun x y hEq => by
        refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr ?_
        rw [hD₁_m, hD₂_m]
        exact base.U.cap_transverse k l b b' x y
          (fun h => hne (by injection h with h1 h2; injection h2 with h3 _; exact Prod.ext h1 h3)))
    simpa only [hD₁_c, hD₂_c] using hres.1
  have hSelf_fin :
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5SealUCore base k b p.1 = swarmV5SealUCore base k b p.2}.Finite := by
    let D₁ : CInfFramedDisc (preparedWeakenBoundary
        (if b then (base.B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (base.B.S3.pkg.lift k).genus_one.symm)
         else (base.B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (base.B.S3.pkg.lift k).genus_one.symm))
        (swarmW05_K_subset_obstacle base.B.S3.S)) := by
      cases b
      · exact base.U.meridianA_tubed k
      · exact base.U.meridianB_tubed k
    have hD₁_bij : ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D₁.extMap (handleToEuc4 p)) ∘ D₁.extMap) (handleToEuc4 p)) := by
      cases b
      · exact base.U.meridianA_tubed_bij k
      · exact base.U.meridianB_tubed_bij k
    have hD₁_c : D₁.core = swarmV5SealUCore base k b := by cases b <;> rfl
    have hD₁_m : discCoreMap4D D₁ =
        if b then discCoreMap4D (base.U.meridianB_tubed k) else discCoreMap4D (base.U.meridianA_tubed k) := by
      cases b <;> rfl
    have hres := disc_pert_transverse_stability_self P.orient P.orient.chartSign_locallyConstant
      D₁ hD₁_bij
      (fun x y hne hEq => by
        rw [hD₁_c] at hEq
        have h12 := swarmV5Seal_U_inter_lt_half base
          (fun h => hne (congrArg (fun z => z.2.2) h)) hEq
        exact ⟨by linarith [h12.1], by linarith [h12.2]⟩)
      (fun x y hne hEq => by
        refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr ?_
        rw [hD₁_m]
        exact base.U.cap_transverse k k b b x y
          (fun h => hne (congrArg (fun z => z.2.2) h)))
    simpa only [hD₁_c] using hres.1
  -- Part 1: `(k, b)` on left
  have hC1 : IsCompact
      (⋃ (l : base.B.S3.S.κ) (b' : Bool) (hne : (k, b) ≠ (l, b'))
        (p : {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base k b p.1 = swarmV5SealUCore base l b' p.2}),
        swarmV5SealClosedSeg p.1.1 (swarmV5SealUDistInv base k l b b' hne p).1.1) := by
    have hEq : (⋃ (l : base.B.S3.S.κ) (b' : Bool) (hne : (k, b) ≠ (l, b'))
        (p : {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base k b p.1 = swarmV5SealUCore base l b' p.2}),
        swarmV5SealClosedSeg p.1.1 (swarmV5SealUDistInv base k l b b' hne p).1.1) =
        ⋃ l ∈ {l : base.B.S3.S.κ |
          (Set.range (swarmV5SealUCore base k b) ∩
            ((base.B.S3.pkg.lift l).model.toThickened.thickening ∪
              Set.range (base.U.meridianA_tubed l).framing ∪
              Set.range (base.U.meridianB_tubed l).framing)).Nonempty},
          ⋃ (b' : Bool) (hne : (k, b) ≠ (l, b'))
            (p : {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base k b p.1 = swarmV5SealUCore base l b' p.2}),
            swarmV5SealClosedSeg p.1.1 (swarmV5SealUDistInv base k l b b' hne p).1.1 := by
      ext x; constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨l, hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨b', hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨hne, hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨p, hxseg⟩
        have hl : l ∈ {l : base.B.S3.S.κ |
            (Set.range (swarmV5SealUCore base k b) ∩
              ((base.B.S3.pkg.lift l).model.toThickened.thickening ∪
                Set.range (base.U.meridianA_tubed l).framing ∪
                Set.range (base.U.meridianB_tubed l).framing)).Nonempty} :=
          ⟨swarmV5SealUCore base k b p.1.1, ⟨p.1.1, rfl⟩, hsub_tr l b' ⟨p.1.2, p.2.symm⟩⟩
        exact Set.mem_iUnion₂.mpr ⟨l, hl, Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr ⟨hne,
          Set.mem_iUnion.mpr ⟨p, hxseg⟩⟩⟩⟩
      · intro hx
        rcases Set.mem_iUnion₂.mp hx with ⟨l, _, hx⟩
        exact Set.mem_iUnion.mpr ⟨l, hx⟩
    rw [hEq]
    refine hL_fin.isCompact_biUnion fun l _ => isCompact_iUnion fun b' => isCompact_iUnion fun hne => ?_
    have _ : Finite {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base k b p.1 = swarmV5SealUCore base l b' p.2} :=
      (hDist_fin l b' hne).to_subtype
    exact isCompact_iUnion fun p => swarmV5Seal_isCompact_closedSeg _ _
  -- Part 2: `(k, b)` on right
  have hC2 : IsCompact
      (⋃ (l : base.B.S3.S.κ) (b' : Bool) (hne : (l, b') ≠ (k, b))
        (p : {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base l b' p.1 = swarmV5SealUCore base k b p.2}),
        swarmV5SealClosedSeg p.1.2 (swarmV5SealUDistInv base l k b' b hne p).1.2) := by
    have hEq : (⋃ (l : base.B.S3.S.κ) (b' : Bool) (hne : (l, b') ≠ (k, b))
        (p : {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base l b' p.1 = swarmV5SealUCore base k b p.2}),
        swarmV5SealClosedSeg p.1.2 (swarmV5SealUDistInv base l k b' b hne p).1.2) =
        ⋃ l ∈ {l : base.B.S3.S.κ |
          (Set.range (swarmV5SealUCore base k b) ∩
            ((base.B.S3.pkg.lift l).model.toThickened.thickening ∪
              Set.range (base.U.meridianA_tubed l).framing ∪
              Set.range (base.U.meridianB_tubed l).framing)).Nonempty},
          ⋃ (b' : Bool) (hne : (l, b') ≠ (k, b))
            (p : {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base l b' p.1 = swarmV5SealUCore base k b p.2}),
            swarmV5SealClosedSeg p.1.2 (swarmV5SealUDistInv base l k b' b hne p).1.2 := by
      ext x; constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨l, hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨b', hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨hne, hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨p, hxseg⟩
        have hl : l ∈ {l : base.B.S3.S.κ |
            (Set.range (swarmV5SealUCore base k b) ∩
              ((base.B.S3.pkg.lift l).model.toThickened.thickening ∪
                Set.range (base.U.meridianA_tubed l).framing ∪
                Set.range (base.U.meridianB_tubed l).framing)).Nonempty} :=
          ⟨swarmV5SealUCore base k b p.1.2, ⟨p.1.2, rfl⟩, hsub_tr l b' ⟨p.1.1, p.2⟩⟩
        exact Set.mem_iUnion₂.mpr ⟨l, hl, Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr ⟨hne,
          Set.mem_iUnion.mpr ⟨p, hxseg⟩⟩⟩⟩
      · intro hx
        rcases Set.mem_iUnion₂.mp hx with ⟨l, _, hx⟩
        exact Set.mem_iUnion.mpr ⟨l, hx⟩
    rw [hEq]
    refine hL_fin.isCompact_biUnion fun l _ => isCompact_iUnion fun b' => isCompact_iUnion fun hne => ?_
    have hfinR : {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base l b' p.1 = swarmV5SealUCore base k b p.2}.Finite := by
      have h1 := hDist_fin l b' hne.symm
      exact (h1.image Prod.swap).subset fun p hp => ⟨(p.2, p.1), hp.symm, rfl⟩
    have _ : Finite {p : ClosedD2 × ClosedD2 | swarmV5SealUCore base l b' p.1 = swarmV5SealUCore base k b p.2} :=
      hfinR.to_subtype
    exact isCompact_iUnion fun p => swarmV5Seal_isCompact_closedSeg _ _
  -- Part 3: self-intersections
  have hC3 : IsCompact
      (⋃ (p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5SealUCore base k b p.1 = swarmV5SealUCore base k b p.2}),
        swarmV5SealClosedSeg p.1.1 (swarmV5SealUSelfInv base k b p).1.1 ∪
        swarmV5SealClosedSeg p.1.2 (swarmV5SealUSelfInv base k b p).1.2) := by
    have _ : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5SealUCore base k b p.1 = swarmV5SealUCore base k b p.2} :=
      hSelf_fin.to_subtype
    exact isCompact_iUnion fun p =>
      (swarmV5Seal_isCompact_closedSeg _ _).union (swarmV5Seal_isCompact_closedSeg _ _)
  exact (hC1.union hC2).union hC3

/-- Habitability sanity check: the 1D segment image `swarmV5SealUCore base k b '' swarmV5SealUSegSet base k b`
is automatically 100% disjoint from all fixed loci of `W' l` (`pkg.q l`, `pre.sym_q l`, and every
protected Whitney outer band `{bandStart l ≤ ‖p.1‖}`), so `W'` avoiding it has ZERO fixed-locus obstruction! -/
lemma swarmV5Seal_USegSet_disj_fixedLoci
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base)
    (k l : base.B.S3.S.κ) (b : Bool) (x : ClosedD2) :
    swarmV5SealUCore base k b x ≠ base.B.S3.pkg.q l ∧
    swarmV5SealUCore base k b x ≠ pre.sym_q l ∧
    swarmV5SealUCore base k b x ∉
      (base.B.S3.S.whitney l).framing '' {p : StandardHandle | base.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖} := by
  refine ⟨swarmV5R2_cap_avoid_pkg_q base.B base.U k l b x, ?_, ?_⟩
  · intro hEq
    have hmem_ball2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 2 := by
      rw [mem_ball_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    have hmem_cap : pre.sym_q l ∈ Set.range
        (if b then (base.U.meridianB_tubed k).framing else (base.U.meridianA_tubed k).framing) := by
      refine ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
      cases b <;> exact hEq
    exact Set.disjoint_left.mp (pre.U_cap_avoid_chart k l b) hmem_cap
      ⟨DiffTop.cliffordParam 1 (0, 0), hmem_ball2, rfl⟩
  · intro hmem
    cases b
    · exact Set.disjoint_left.mp (pre.U_cap_avoid_whitney_band k l false) ⟨x, rfl⟩ hmem
    · exact Set.disjoint_left.mp (pre.U_cap_avoid_whitney_band k l true) ⟨x, rfl⟩ hmem

end CanonicalUSegments

/-! ## Section 3: Minimal Audited M3 Seam Interfaces (`SwarmV5SealM3PreSeam` / `SwarmV5SealM3M2Seam`) & M4 Master Bridge -/

section AuditedM3Seam

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Minimal Audited M1→M3 Extra Seam (`SwarmV5SealM3PreSeam`)** on `(base, pre)`:
Captures the exact 8 M1-side properties omitted from `#48`'s `SwarmW13M1PreSymFamily` that are
needed by M3's piping + local ribbon-cancellation engine — ALL 8 directly supplied by `#20 v4`'s
already-compiled `Part6A3_UnifiedFourTubing4D.olean` (verified below in
`swarmV5Seal_part6A3_supplies_preSeam`)! -/
structure SwarmV5SealM3PreSeam
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base) where
  -- S1 (Scale headroom for M2 + M3 nested 3-hop star unions):
  U_small_fine : ∀ k, HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    ((base.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (base.U.meridianA_tubed k).framing ∪ Set.range (base.U.meridianB_tubed k).framing)
  env_small_doubleFine : ∀ k, HasControlDiameter r
    (chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) 3 (by omega))
    (pre.closedEnvelope k)
  W_small_doubleFine : ∀ k, HasControlDiameter r
    (chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) 3 (by omega))
    (Set.range (base.B.S3.S.whitney k).framing)
  -- S4 (4-family mutual transversality & interior hit localization):
  U_transverse_M_par : ∀ k l (b s : Bool) (x u : ClosedD2),
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (base.U.meridianB_tubed k) else discCoreMap4D (base.U.meridianA_tubed k))
      (if s then discCoreMap4D (pre.MB_par l) else discCoreMap4D (pre.MA_par l)) x.1 u.1
  M_par_transverse : ∀ l₁ l₂ (s₁ s₂ : Bool) (u₁ u₂ : ClosedD2), (l₁, s₁, u₁) ≠ (l₂, s₂, u₂) →
    IsManifoldTransverseAt 4
      (if s₁ then discCoreMap4D (pre.MB_par l₁) else discCoreMap4D (pre.MA_par l₁))
      (if s₂ then discCoreMap4D (pre.MB_par l₂) else discCoreMap4D (pre.MA_par l₂)) u₁.1 u₂.1
  U_M_par_hit_interior : ∀ k l (b s : Bool) (x u : ClosedD2),
    swarmV5SealUCore base k b x = (if s then (pre.MB_par l).core else (pre.MA_par l).core) u →
    ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(u : Euc 2)‖ ^ 2 < 1 / 2
  M_par_hit_interior : ∀ l₁ l₂ (s₁ s₂ : Bool) (u₁ u₂ : ClosedD2), (l₁, s₁, u₁) ≠ (l₂, s₂, u₂) →
    (if s₁ then (pre.MB_par l₁).core else (pre.MA_par l₁).core) u₁ =
      (if s₂ then (pre.MB_par l₂).core else (pre.MA_par l₂).core) u₂ →
    ‖(u₁ : Euc 2)‖ ^ 2 < 1 / 2 ∧ ‖(u₂ : Euc 2)‖ ^ 2 < 1 / 2
  -- S6 (Dual-sphere chart clearance so `U ∩ W'` hits strictly avoid the `body ∪ punc` disc on `W'`):
  U_g_disj_charts : ∀ k l (b : Bool),
    Disjoint (Set.range (if b then (base.U.gB k).framing else (base.U.gA k).framing))
      ((base.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)

/-- The tiny closed disc `{(u - 1)² + (v - 1)² ≤ (9 / 64)²}` inside `ModelWhitneyQuarter`
containing all of `(W₀ l).core ∩ (body l.thickening ∪ punc l)` while staying strictly outside
`swarmW09CSymChart35 '' closedBall 0 2` (since `(55 / 64)² * 2 > (6 / 5)²`). -/
def swarmV5SealBodyModelDisc : Set Euc4 :=
  {z : Euc4 | z ∈ DiffTop.ModelWhitneyQuarter ∧ (z 0 - 1) ^ 2 + (z 2 - 1) ^ 2 ≤ (9 / 64 : ℝ) ^ 2}

/-- **Minimal Audited M2→M3 Extra Seam (`SwarmV5SealM3M2Seam`)** on `(base, pre, m2, ε_max)`:
Captures the exact 8 M2-side properties omitted from `#48`'s `SwarmW13M2PushedWhitney` that are
needed by M3's piping + local ribbon-cancellation engine — every one directly provable from
`#48`'s `Part2B` (`Part2B1` already proves `hW₁_rng_sub`, `hW₁_band_self_avoid`, and arbitrary-small
`ε_sym`) + `#20 v4`'s `Part6A3` (`model_disj_own_caps`)! -/
structure SwarmV5SealM3M2Seam
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base)
    (m2 : SwarmW13M2PushedWhitney base pre)
    (ε_max : base.B.S3.S.κ → ℝ) where
  -- S1 (M2 output retains 3-hop scale headroom for M3):
  hW'_env_small_fine : ∀ l, HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (m2.W' l).framing ∪ pre.closedEnvelope l)
  -- S2 (`W'` avoids `base.U`'s canonical 1D Clause-6 segments — kills `U ∩ U ∩ W'` and preserves `D_U` verbatim):
  W'_avoid_U_segs : ∀ k l (b : Bool) (x : ClosedD2),
    x ∈ swarmV5SealUSegSet base k b →
    swarmV5SealUCore base k b x ∉ Set.range (m2.W' l).core
  -- S3 (`U` avoids `W'` self/cross double points — kills `U ∩ W' ∩ W'`):
  cap_avoid_W'_dp : ∀ k b (x : ClosedD2) (l₁ l₂ : base.B.S3.S.κ) (y₁ y₂ : ClosedD2),
    (l₁, y₁) ≠ (l₂, y₂) → (m2.W' l₁).core y₁ = (m2.W' l₂).core y₂ →
    swarmV5SealUCore base k b x ≠ (m2.W' l₁).core y₁
  -- S4 (`m2.ε_sym` respects M3's transverse-stability bound `ε_max`):
  hε_sym_le : ∀ l, m2.ε_sym l ≤ ε_max l
  -- S5 (`W'` avoids `U ∩ MA_par/MB_par` hits + `sym` model zone disjoint from own `±MA_par/±MB_par` caps):
  W'_avoid_U_M_par_hits : ∀ k l m (b s : Bool) (x u : ClosedD2),
    swarmV5SealUCore base k b x = (if s then (pre.MB_par m).core else (pre.MA_par m).core) u →
    swarmV5SealUCore base k b x ∉ Set.range (m2.W' l).core
  sym_model_disj_own_caps : ∀ l (q q' : SphereS2) (w w' : ClosedD2),
    1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
    (symRadSqB q'.1 ≤ 1 / 128 ∨ symRadSqA q'.1 ≤ 1 / 128) →
    (m2.sym l).sphere.framing (q, w) ≠ (m2.sym l).sphere.framing (q', w')
  -- S6 (Inner-band self-avoidance already proved in `Part2B1.hW₁_band_self_avoid` + QNF body-disc preservation):
  hW'_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < base.B.S3.bandStart l →
    (m2.W' l).core x ∉
      (base.B.S3.S.whitney l).framing '' {p : StandardHandle | base.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  hW'_bodyDisc_eq : ∀ l (x : ClosedD2),
    (base.B.S3.S.whitney l).core x ∈ (base.B.S3.pkg.CC.chart l).chart.scaledEmbed '' swarmV5SealBodyModelDisc →
    (m2.W' l).core x = (base.B.S3.S.whitney l).core x

/-- Gateable Prop-level statement for **Audited M1** on the single strengthened base
`SwarmV5PreparedBase_R2` (constructing `(base, pre, preSeam)` jointly via `Part6A3`, resolving
`swarmV5Seal_part2A_m1_band_obstruction`). -/
def SwarmV5SealM1AuditedHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
    ∃ (base : SwarmV5PreparedBase_R2 η_fill P A) (pre : SwarmW13M1PreSymFamily base),
      Nonempty (SwarmV5SealM3PreSeam base pre)

/-- Gateable Prop-level statement for **Audited M2** on `(base, pre, preSeam, ε_max)`:
delivers `m2 : SwarmW13M2PushedWhitney base pre` together with `SwarmV5SealM3M2Seam base pre m2 ε_max`. -/
def SwarmV5SealM2AuditedHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base)
    (_preSeam : SwarmV5SealM3PreSeam base pre)
    (ε_max : base.B.S3.S.κ → ℝ) (_hε_max : ∀ k, 0 < ε_max k),
    ∃ m2 : SwarmW13M2PushedWhitney base pre,
      Nonempty (SwarmV5SealM3M2Seam base pre m2 ε_max)

/-- Gateable Prop-level statement for **Audited M3** on `(base, pre, preSeam)`:
computes the positive transverse-stability radius `ε_max > 0` purely from `(base, pre, preSeam)`
and unconditionally produces literal `SwarmV5TubedCapsPackage m2.S3'` for every `(m2, m2Seam)`
respecting `ε_max`! -/
def SwarmV5SealM3AuditedHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base)
    (_preSeam : SwarmV5SealM3PreSeam base pre),
    ∃ (ε_max : base.B.S3.S.κ → ℝ),
      (∀ k, 0 < ε_max k) ∧
      ∀ (m2 : SwarmW13M2PushedWhitney base pre)
        (_m2Seam : SwarmV5SealM3M2Seam base pre m2 ε_max),
        Nonempty (SwarmV5TubedCapsPackage m2.S3')

/-- **Audited M4 Master Assembly (`swarmV5Seal_m4_p1aWhitneyCompletionHyp_v5_canon_of_audited`)**:
Unconditionally wires `SwarmV5SealM1AuditedHyp + SwarmV5SealM2AuditedHyp + SwarmV5SealM3AuditedHyp`
on the single strengthened base `SwarmV5PreparedBase_R2` directly to literal
**`Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon`**! -/
theorem swarmV5Seal_m4_p1aWhitneyCompletionHyp_v5_canon_of_audited
    (hM1 : SwarmV5SealM1AuditedHyp)
    (hM2 : SwarmV5SealM2AuditedHyp)
    (hM3 : SwarmV5SealM3AuditedHyp) :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨base, pre, ⟨preSeam⟩⟩ := hM1 η_fill P A
  obtain ⟨ε_max, hε_max, hM3_build⟩ := hM3 η_fill P A base pre preSeam
  obtain ⟨m2, ⟨m2Seam⟩⟩ := hM2 η_fill P A base pre preSeam ε_max hε_max
  obtain ⟨caps⟩ := hM3_build m2 m2Seam
  exact ⟨m2.S3', base.B.hcoreF, fun i => by change (base.B.S3.S.G' i).core = _; rw [base.B.hG_eq], ⟨caps⟩⟩

end AuditedM3Seam

/-! ## Section 4: Direct Supply Verification from Already-Compiled `Part6A3_UnifiedFourTubing4D` -/

section Part6A3SupplyVerification

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Direct Kernel-Verified Supply Check from `#20 v4`'s Compiled `Part6A3_UnifiedFourTubing4D`**:
Whenever `(base.U, pre)` is instantiated from ANY `T : SwarmW09CUnifiedFourTubing base.Q`
(which exists unconditionally via `swarmW09C_exists_unifiedFourTubing base.Q`!), EVERY SINGLE ONE
of the 8 fields of `SwarmV5SealM3PreSeam base pre` holds unconditionally! -/
theorem swarmV5Seal_part6A3_supplies_preSeam
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base)
    (T : SwarmW09CUnifiedFourTubing base.Q)
    (hUA : ∀ k, base.U.meridianA_tubed k = T.M_tubed (k, 0))
    (hUB : ∀ k, base.U.meridianB_tubed k = T.M_tubed (k, 1))
    (hgA : ∀ k, Set.range (base.U.gA k).framing ⊆ Set.range (T.g_clear (k, 0)).framing)
    (hgB : ∀ k, Set.range (base.U.gB k).framing ⊆ Set.range (T.g_clear (k, 1)).framing)
    (hMA : ∀ k, Set.range (pre.MA_par k).framing = Set.range (T.M_tubed (k, 2)).framing ∧
      (pre.MA_par k).core = (T.M_tubed (k, 2)).core ∧
      discCoreMap4D (pre.MA_par k) = discCoreMap4D (T.M_tubed (k, 2)))
    (hMB : ∀ k, Set.range (pre.MB_par k).framing = Set.range (T.M_tubed (k, 3)).framing ∧
      (pre.MB_par k).core = (T.M_tubed (k, 3)).core ∧
      discCoreMap4D (pre.MB_par k) = discCoreMap4D (T.M_tubed (k, 3)))
    (hC_sub : ∀ k, (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆ T.env k)
    (hW_sub : ∀ k, Set.range (base.B.S3.S.whitney k).framing ⊆ T.env k) :
    Nonempty (SwarmV5SealM3PreSeam base pre) := by
  let δ := stage4PieceRadius_A3 η_fill
  have hfine1 : ∀ t, p1aFineStage3Radius δ t ≤ chainControlRadius δ 3 (by omega) t :=
    swarmV5Seal_p1aFineStage3_le_chain3 δ
  have hfine2 : ∀ t, p1aFineStage3Radius δ t ≤
      chainControlRadius (chainControlRadius δ 3 (by omega)) 3 (by omega) t :=
    swarmV5Seal_p1aFineStage3_le_chain3_chain3 δ
  have hρ_lt : ∀ kt, 1 / 2 * ((3 / 8 : ℝ) * T.ρ_s kt) < 1 / 2 := fun kt => by
    linarith [T.ρ_pos kt, T.ρ_lt_half kt]
  have hρ_sq : ∀ kt (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * T.ρ_s kt) →
      ‖(u : Euc 2)‖ ^ 2 < 1 / 2 := fun kt u hu => by
    have hlt : ‖(u : Euc 2)‖ < 1 / 2 := lt_of_le_of_lt hu (hρ_lt kt)
    nlinarith [norm_nonneg (u : Euc 2)]
  refine ⟨{
    U_small_fine := fun k => by
      refine (hasControlDiameter_mono_radius hfine1 (T.env_small k)).mono ?_
      rintro m ((hb | hA) | hB)
      · exact T.chart_sub_env k (base.B.S3.pkg.body_and_puncture_subset_imgBall k (Or.inl hb))
      · rw [hUA k] at hA; exact T.tubed_sub_env (k, 0) hA
      · rw [hUB k] at hB; exact T.tubed_sub_env (k, 1) hB
    env_small_doubleFine := fun k => by
      refine (hasControlDiameter_mono_radius hfine2 (T.env_small k)).mono ?_
      rintro m ((hA | hB) | hC)
      · rw [(hMA k).1] at hA; exact T.tubed_sub_env (k, 2) hA
      · rw [(hMB k).1] at hB; exact T.tubed_sub_env (k, 3) hB
      · exact hC_sub k hC
    W_small_doubleFine := fun k =>
      (hasControlDiameter_mono_radius hfine2 (T.env_small k)).mono (hW_sub k)
    U_transverse_M_par := fun k l b s x u => by
      cases b <;> cases s
      · rw [hUA k, (hMA l).2.2]
        exact T.four_transverse (k, 0) (l, 2) x u (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
      · rw [hUA k, (hMB l).2.2]
        exact T.four_transverse (k, 0) (l, 3) x u (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
      · rw [hUB k, (hMA l).2.2]
        exact T.four_transverse (k, 1) (l, 2) x u (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
      · rw [hUB k, (hMB l).2.2]
        exact T.four_transverse (k, 1) (l, 3) x u (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
    M_par_transverse := fun l₁ l₂ s₁ s₂ u₁ u₂ hne => by
      cases s₁ <;> cases s₂
      · rw [(hMA l₁).2.2, (hMA l₂).2.2]
        exact T.four_transverse (l₁, 2) (l₂, 2) u₁ u₂ (fun h => hne (by
          have h1 := congrArg (fun z => z.1.1) h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2; subst h1; subst h2; rfl))
      · rw [(hMA l₁).2.2, (hMB l₂).2.2]
        exact T.four_transverse (l₁, 2) (l₂, 3) u₁ u₂ (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
      · rw [(hMB l₁).2.2, (hMA l₂).2.2]
        exact T.four_transverse (l₁, 3) (l₂, 2) u₁ u₂ (by intro h; have := congrArg (fun z => z.1.2) h; norm_num at this)
      · rw [(hMB l₁).2.2, (hMB l₂).2.2]
        exact T.four_transverse (l₁, 3) (l₂, 3) u₁ u₂ (fun h => hne (by
          have h1 := congrArg (fun z => z.1.1) h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2; subst h1; subst h2; rfl))
    U_M_par_hit_interior := fun k l b s x u hHit => by
      cases b <;> cases s
      · dsimp only [swarmV5SealUCore] at hHit; rw [hUA k, (hMA l).2.1] at hHit
        have h := T.only_in_ne (k, 0) (l, 2) (by intro he; have := congrArg Prod.snd he; norm_num at this) x u hHit
        exact ⟨lt_of_le_of_lt h.1 (hρ_lt _), hρ_sq _ u h.2⟩
      · dsimp only [swarmV5SealUCore] at hHit; rw [hUA k, (hMB l).2.1] at hHit
        have h := T.only_in_ne (k, 0) (l, 3) (by intro he; have := congrArg Prod.snd he; norm_num at this) x u hHit
        exact ⟨lt_of_le_of_lt h.1 (hρ_lt _), hρ_sq _ u h.2⟩
      · dsimp only [swarmV5SealUCore] at hHit; rw [hUB k, (hMA l).2.1] at hHit
        have h := T.only_in_ne (k, 1) (l, 2) (by intro he; have := congrArg Prod.snd he; norm_num at this) x u hHit
        exact ⟨lt_of_le_of_lt h.1 (hρ_lt _), hρ_sq _ u h.2⟩
      · dsimp only [swarmV5SealUCore] at hHit; rw [hUB k, (hMB l).2.1] at hHit
        have h := T.only_in_ne (k, 1) (l, 3) (by intro he; have := congrArg Prod.snd he; norm_num at this) x u hHit
        exact ⟨lt_of_le_of_lt h.1 (hρ_lt _), hρ_sq _ u h.2⟩
    M_par_hit_interior := fun l₁ l₂ s₁ s₂ u₁ u₂ hne hHit => by
      cases s₁ <;> cases s₂
      · rw [(hMA l₁).2.1, (hMA l₂).2.1] at hHit
        by_cases hl : l₁ = l₂
        · subst hl
          have hu : u₁ ≠ u₂ := fun h => hne (by subst h; rfl)
          have h := T.only_in_self (l₁, 2) u₁ u₂ hu hHit
          exact ⟨hρ_sq _ u₁ h.1, hρ_sq _ u₂ h.2⟩
        · have h := T.only_in_ne (l₁, 2) (l₂, 2) (fun he => hl (congrArg Prod.fst he)) u₁ u₂ hHit
          exact ⟨hρ_sq _ u₁ h.1, hρ_sq _ u₂ h.2⟩
      · rw [(hMA l₁).2.1, (hMB l₂).2.1] at hHit
        have h := T.only_in_ne (l₁, 2) (l₂, 3) (by intro he; have := congrArg Prod.snd he; norm_num at this) u₁ u₂ hHit
        exact ⟨hρ_sq _ u₁ h.1, hρ_sq _ u₂ h.2⟩
      · rw [(hMB l₁).2.1, (hMA l₂).2.1] at hHit
        have h := T.only_in_ne (l₁, 3) (l₂, 2) (by intro he; have := congrArg Prod.snd he; norm_num at this) u₁ u₂ hHit
        exact ⟨hρ_sq _ u₁ h.1, hρ_sq _ u₂ h.2⟩
      · rw [(hMB l₁).2.1, (hMB l₂).2.1] at hHit
        by_cases hl : l₁ = l₂
        · subst hl
          have hu : u₁ ≠ u₂ := fun h => hne (by subst h; rfl)
          have h := T.only_in_self (l₁, 3) u₁ u₂ hu hHit
          exact ⟨hρ_sq _ u₁ h.1, hρ_sq _ u₂ h.2⟩
        · have h := T.only_in_ne (l₁, 3) (l₂, 3) (fun he => hl (congrArg Prod.fst he)) u₁ u₂ hHit
          exact ⟨hρ_sq _ u₁ h.1, hρ_sq _ u₂ h.2⟩
    U_g_disj_charts := fun k l b => by
      cases b
      · exact (T.g_clear_disj_charts (k, 0) l).mono_left (hgA k)
      · exact (T.g_clear_disj_charts (k, 1) l).mono_left (hgB k) }⟩

end Part6A3SupplyVerification

end Poincare4DModern.Core
