import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M1M4Spec4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6A1_QNFAndSymScale4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 `v5_canon` Revised Frozen M1–M4 Spec (`R2`) — Single Strengthened Base + Closed Seam Audit

Implements all 5 requirements of `coord_lead/W2/CLAUDE_LEAD_MSG_04.md` (§1–§2) in a **brand-new**
file (leaving the already Claude-gated `SwarmV5M1M4Spec4D.lean` untouched):

1. **Single Strengthened Base (`SwarmV5PreparedBase_R2`)**:
   - Combines the Claude-gated unified base `B : SwarmW12PreparedStage3Bundle η_fill P A` (`58,404`)
     with `#20 v4`'s quarter-plane normal form (`SwarmW09CStage3BundleWithQNF`, `Part6A1`), and
     the Claude-gated meridian tubing `U : SwarmW12UncondMeridianTubing B ε_off` (`58,794`).
   - Proved unconditionally habitable via `swarmV5R2_exists_preparedBase`.
   - Strictly ONE strengthened base for all of M1–M4; `SwarmW14FineStage3Bundle` is NOT used as a
     second base (only its base-independent diffeomorphism lemmas are reused by M2).
2. **Unconditional Proof of `pkg.q` Avoidance (`swarmV5R2_cap_avoid_pkg_q`)**:
   - Proves directly from `(B, U)` that `(if b then U.meridianB_tubed k else U.meridianA_tubed k).core x ≠ B.S3.pkg.q l`
     for all `k, l, b, x` — removing the `pkg.q` clause from M2 completely!
3. **Move `sym_q` Clause to M1 & Close All M1 → M2 / M3 Top-Down Seam Requirements**:
   - Moves `cap_avoid_sym_q` (and stronger `U_cap_avoid_chart`) into `SwarmV5M1SymContractionFamily_R2`
     so M1 constructs `C_par k` / `sym_q k` avoiding `U`'s fixed caps.
   - Adds the complete top-down M2/M3 seam fields to M1:
     - `MA_par` / `MB_par` regularity and clearances (avoiding `F'` obstacle, outer collars,
       original bodies & punctures, outer meridians `‖p.1‖ ≥ 1/2`, and foreign `C_par l`),
     - `sym_avoid_outer_meridian` (needed by M3's `added_outer_meridian`),
     - `sym_transverse_U_caps` and `sym_transverse_sym` (needed by M3's `cap_transverse`),
     - `sym_pair_fill_with_U` and `sym_pair_fill_with_sym` (controlled opposite-sign `bodyObstacle_v4`-
       avoiding `η_fill`-small Whitney fillings for `S_sym k ∩ U.cap l` and `S_sym k ∩ S_sym l`,
       ensuring M3's `distinct_pair_fill` and `self_pair_fill` hold for every `m1`).
   - Adds `hFixOuterMeridian` to M2's diffeomorphism `φ` so `W'_l` stays disjoint from every outer
     meridian `‖p.1‖ ≥ 1/2`, guaranteeing every `U.cap ∩ W'` hit lies in `{‖x‖ < 1/2}` (needed by
     M3's `capA_outer_eq / capB_outer_eq`).
4. **Unconditional `M4_R2` Master Assembly (`swarmV5R2_m4_p1aWhitneyCompletionHyp_v5_canon_of_M1_M2_M3`)**:
   - Wires `SwarmV5M1Hyp_R2 → SwarmV5M2Hyp_R2 → SwarmV5M3Hyp_R2 → P1AWhitneyCompletionHyp_v5_canon`
     atop `swarmV5R2_exists_preparedBase` and `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section V5M1M4SpecR2

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Single Strengthened Base `SwarmV5PreparedBase_R2` & Unconditional `pkg.q` Avoidance -/

/-- **Single Strengthened Base for Frontier #2 `R2`** (`B` + QNF fields + `U`).
Unifies `SwarmW12PreparedStage3Bundle`, `#20 v4`'s `SwarmW09CStage3BundleWithQNF`, and
`SwarmW12UncondMeridianTubing` into ONE canonical structure quantified over by M1–M3 and produced
once by `swarmV5R2_exists_preparedBase` in M4. -/
structure SwarmV5PreparedBase_R2
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  Q : SwarmW09CStage3BundleWithQNF η_fill P A
  ε_off : Q.B.S3.S.κ → Bool → ℝ
  hε_off_pos : ∀ k b, 0 < ε_off k b
  U : SwarmW12UncondMeridianTubing Q.B ε_off

/-- Underlying `SwarmW12PreparedStage3Bundle` of a `SwarmV5PreparedBase_R2`. -/
abbrev SwarmV5PreparedBase_R2.B
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A) :
    SwarmW12PreparedStage3Bundle η_fill P A :=
  base.Q.B

/-- Unconditional existence of the single strengthened base `SwarmV5PreparedBase_R2 η_fill P A`. -/
theorem swarmV5R2_exists_preparedBase
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmV5PreparedBase_R2 η_fill P A) := by
  obtain ⟨Q⟩ := swarmW09C_exists_stage3BundleWithQNF η_fill P A
  obtain ⟨U⟩ := swarmW12_exists_uncondMeridianTubing Q.B (fun _ _ => (1 : ℝ)) (fun _ _ => zero_lt_one)
  exact ⟨⟨Q, fun _ _ => (1 : ℝ), fun _ _ => zero_lt_one, U⟩⟩

/-- **Claude Lead Msg 04 §1.2 Standalone Lemma (`swarmV5R2_cap_avoid_pkg_q`)**:
Proves unconditionally from `(B, U)` ALONE (zero dependence on `M1` or `φ`) that every intermediate
tubed meridian cap `U.meridianA_tubed k` / `U.meridianB_tubed k` avoids every Clifford-torus
intersection point `B.S3.pkg.q l`! -/
theorem swarmV5R2_cap_avoid_pkg_q
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    {ε_off : B.S3.S.κ → Bool → ℝ}
    (U : SwarmW12UncondMeridianTubing B ε_off)
    (k l : B.S3.S.κ) (b : Bool) (x : ClosedD2) :
    (if b then (U.meridianB_tubed k).core else (U.meridianA_tubed k).core) x ≠ B.S3.pkg.q l := by
  intro hEq
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hfr : (if b then (U.meridianB_tubed k).framing else (U.meridianA_tubed k).framing) p0 =
      B.S3.pkg.q l := by
    cases b <;> exact hEq
  have hq_W : B.S3.pkg.q l ∈ Set.range (B.S3.S.whitney l).core := B.S3.pkg.q_core l
  have hq_core : B.S3.pkg.q l ∈ (B.S3.pkg.lift l).model.toThickened.coreSurface := by
    have hmem : B.S3.pkg.q l ∈ ({B.S3.pkg.q l} : Set M) := Set.mem_singleton _
    rw [← B.S3.pkg.body_hit l] at hmem
    exact hmem.1
  have hq_thick : B.S3.pkg.q l ∈ (B.S3.pkg.lift l).model.toThickened.thickening :=
    (B.S3.pkg.lift l).model.toThickened.coreSurface_subset hq_core
  rcases U.cap_cases k b p0 with hraw | hadd
  · rw [hfr] at hraw
    cases b
    · exact Set.disjoint_left.mp (B.hmerA_raw_disj_whitney k l) ⟨p0, hraw.symm⟩ hq_W
    · exact Set.disjoint_left.mp (B.hmerB_raw_disj_whitney k l) ⟨p0, hraw.symm⟩ hq_W
  · rw [hfr] at hadd
    by_cases hkl : k = l
    · subst hkl
      rcases lt_or_ge ‖(x : Euc 2)‖ 1 with hlt | hge
      · cases b
        · exact Set.disjoint_left.mp (U.meridianA_tubed_int_disj_core k) ⟨x, hlt, hEq⟩ hq_core
        · exact Set.disjoint_left.mp (U.meridianB_tubed_int_disj_core k) ⟨x, hlt, hEq⟩ hq_core
      · have hhalf : (1 / 2 : ℝ) ≤ ‖(p0.1 : Euc 2)‖ := by change (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖; linarith
        cases b
        · have hout := U.meridianA_tubed_outer_eq k p0 hhalf
          have hcore_eq : (U.meridianA_tubed k).framing p0 = B.S3.pkg.q k := hEq
          rw [hcore_eq] at hout
          exact Set.disjoint_left.mp (B.hmerA_raw_disj_whitney k k) ⟨p0, hout.symm⟩ hq_W
        · have hout := U.meridianB_tubed_outer_eq k p0 hhalf
          have hcore_eq : (U.meridianB_tubed k).framing p0 = B.S3.pkg.q k := hEq
          rw [hcore_eq] at hout
          exact Set.disjoint_left.mp (B.hmerB_raw_disj_whitney k k) ⟨p0, hout.symm⟩ hq_W
    · exact Set.disjoint_left.mp (U.added_foreign_body k l hkl b) hadd hq_thick

/-! ## Section 2: Helper Core Map for `CInfFramedSphere` Transversality -/

/-- Local 2D Euclidean core map of a `CInfFramedSphere` centered at `u : SphereS2` via
`sphereReflectTo u ∘ sphereS2HemispherePlus`. -/
def swarmV5SphereCoreAt (S : CInfFramedSphere M K) (u : SphereS2) : Euc 2 → M :=
  fun v => S.extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0)

/-! ## Section 3: Complete Top-Down-Audited Frozen M1–M3 Structures (`R2`) -/

/-- **Milestone M1 (`SwarmV5M1SymContractionFamily_R2`)**:
Parallel-copy symmetric contraction 2-sphere family built on the single strengthened base
`base : SwarmV5PreparedBase_R2 η_fill P A`, embedding `#48`'s compiled `SwarmW13SymContractionSphere`
AND carrying every geometric clearance, transversality, and ribbon-filling seam required by
top-down M2 and M3 (Claude Lead Msg 04 §1.1 & §1.3). -/
structure SwarmV5M1SymContractionFamily_R2
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A) where
  C_par : base.B.S3.S.κ → SmoothChart4D M K
  hR_par : ∀ k, 4 * (C_par k).scale < (C_par k).radius
  C_par_pw : Pairwise (fun k l => Disjoint (C_par k).imgBall (C_par l).imgBall)
  C_par_sub_corner : ∀ k, (C_par k).imgBall ⊆ (base.B.S3.pkg.CC.chart k).chart.imgBall
  b_MA_par : base.B.S3.S.κ → FramedDiskBoundary M K
  b_MB_par : base.B.S3.S.κ → FramedDiskBoundary M K
  MA_par : ∀ k, CInfFramedDisc (b_MA_par k)
  MB_par : ∀ k, CInfFramedDisc (b_MB_par k)
  MA_par_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((MA_par k).extMap (handleToEuc4 p)) ∘ (MA_par k).extMap) (handleToEuc4 p))
  MB_par_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((MB_par k).extMap (handleToEuc4 p)) ∘ (MB_par k).extMap) (handleToEuc4 p))
  ε_sym : base.B.S3.S.κ → ℝ
  ηM_sym : base.B.S3.S.κ → ℝ
  hε_pos : ∀ k, 0 < ε_sym k
  hε_le : ∀ k, ε_sym k ≤ 1 / 4
  hηM_pos : ∀ k, 0 < ηM_sym k
  hε_le_ηM : ∀ k, ε_sym k ≤ ηM_sym k / 2
  hMA_col : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
    (MA_par k).framing p = (C_par k).scaledEmbed (symFlatMeridianA (ηM_sym k) p)
  hMB_col : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
    (MB_par k).framing p = (C_par k).scaledEmbed (symFlatMeridianB (ηM_sym k) p)
  sym : ∀ k, SwarmW13SymContractionSphere (C_par k) (MA_par k) (MB_par k) (ε_sym k) (ηM_sym k)
  -- Clearances of `sym`, `C_par`, `MA_par`, `MB_par` (needed by M2 finger moves & M3 added-set fields):
  sym_avoid_obs : ∀ k,
    Disjoint (Set.range (sym k).sphere.framing) (stage3WhitneyObstacle P base.B.S3.S.F')
  sym_avoid_collar : ∀ k l,
    Disjoint (Set.range (sym k).sphere.framing) (Set.range (base.B.S3.S.outerCollar l).collarMap)
  sym_avoid_orig_body_punc : ∀ k l,
    Disjoint (Set.range (sym k).sphere.framing)
      ((base.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing)
  sym_avoid_outer_meridian : ∀ k l (b : Bool),
    Disjoint (Set.range (sym k).sphere.framing)
      (base.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  MA_par_avoid_obs : ∀ k,
    Disjoint (Set.range (MA_par k).framing) (stage3WhitneyObstacle P base.B.S3.S.F')
  MB_par_avoid_obs : ∀ k,
    Disjoint (Set.range (MB_par k).framing) (stage3WhitneyObstacle P base.B.S3.S.F')
  MA_par_avoid_collar : ∀ k l,
    Disjoint (Set.range (MA_par k).framing) (Set.range (base.B.S3.S.outerCollar l).collarMap)
  MB_par_avoid_collar : ∀ k l,
    Disjoint (Set.range (MB_par k).framing) (Set.range (base.B.S3.S.outerCollar l).collarMap)
  MA_par_avoid_orig_body_punc : ∀ k l,
    Disjoint (Set.range (MA_par k).framing)
      ((base.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing)
  MB_par_avoid_orig_body_punc : ∀ k l,
    Disjoint (Set.range (MB_par k).framing)
      ((base.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing)
  MA_par_avoid_outer_meridian : ∀ k l (b : Bool),
    Disjoint (Set.range (MA_par k).framing)
      (base.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  MB_par_avoid_outer_meridian : ∀ k l (b : Bool),
    Disjoint (Set.range (MB_par k).framing)
      (base.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  chart_avoid_obs : ∀ k,
    Disjoint ((C_par k).scaledEmbed '' Metric.ball (0 : Euc4) 2)
      (stage3WhitneyObstacle P base.B.S3.S.F')
  chart_avoid_collar : ∀ k l,
    Disjoint ((C_par k).scaledEmbed '' Metric.ball (0 : Euc4) 2)
      (Set.range (base.B.S3.S.outerCollar l).collarMap)
  chart_avoid_orig_body_punc : ∀ k l,
    Disjoint ((C_par k).scaledEmbed '' Metric.ball (0 : Euc4) 2)
      ((base.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing)
  chart_avoid_outer_meridian : ∀ k l (b : Bool),
    Disjoint ((C_par k).scaledEmbed '' Metric.ball (0 : Euc4) 2)
      (base.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  sym_cap_avoid_foreign_chart : ∀ k l, k ≠ l →
    Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing)
      ((C_par l).scaledEmbed '' Metric.ball (0 : Euc4) 2)
  /-- **Claude Lead Msg 04 §1.1 (moved from M2 to M1)**: `U`'s fixed caps avoid every `C_par l`'s
  ball-2 neck (hence in particular avoid every `sym_q l = (C_par l).scaledEmbed (cliffordParam 1 (0, 0))`!). -/
  U_cap_avoid_chart : ∀ k l (b : Bool),
    Disjoint
      (Set.range (if b then (base.U.meridianB_tubed k).framing else (base.U.meridianA_tubed k).framing))
      ((C_par l).scaledEmbed '' Metric.ball (0 : Euc4) 2)
  -- Control scale, local finiteness, and pole position:
  sym_small : ∀ k, HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (sym k).sphere.framing ∪ (C_par k).scaledEmbed '' Metric.ball (0 : Euc4) 2 ∪
      Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing)
  sym_lf : LocallyFinite fun k => Set.range (sym k).sphere.framing
  sym_q_on_W : ∀ k, ∃ x : ClosedD2,
    (base.B.S3.S.whitney k).core x = (C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∧
    0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < base.B.S3.bandStart k
  sym_q_ne_pkg_q : ∀ k l, (C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ≠ base.B.S3.pkg.q l
  -- M3 transversality seams (Claude Lead Msg 04 §1.3):
  sym_transverse_U_caps : ∀ k l (b : Bool) (u : SphereS2) (x : ClosedD2),
    IsManifoldTransverseAt 4
      (swarmV5SphereCoreAt (sym k).sphere u)
      (if b then discCoreMap4D (base.U.meridianB_tubed l) else discCoreMap4D (base.U.meridianA_tubed l))
      0 x.1
  sym_transverse_sym : ∀ k l (u v : SphereS2), (k, u) ≠ (l, v) →
    IsManifoldTransverseAt 4
      (swarmV5SphereCoreAt (sym k).sphere u)
      (swarmV5SphereCoreAt (sym l).sphere v)
      0 0
  -- M3 algebraic-triviality / ribbon-filling seams (`λ = μ = 0` for `S_sym` vs `U.caps` and vs `S_sym`):
  sym_pair_fill_U : ∀ k l (b : Bool),
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(ClosedD2, M) := if b then (base.U.meridianB_tubed l).core else (base.U.meridianA_tubed l).core
    let gMap : Euc 2 → M := if b then discCoreMap4D (base.U.meridianB_tubed l) else discCoreMap4D (base.U.meridianA_tubed l)
    ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient (swarmV5SphereCoreAt (sym k).sphere (inv p).1.1) gMap 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient (swarmV5SphereCoreAt (sym k).sphere p.1.1) gMap 0 p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
        ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
          γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
          γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
          (∀ t, γS t ≠ symHitPole) ∧
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            if 0 ≤ z.1 1 then
              f (γS ⟨(1 - z.1 0) / 2, by
                have hz : |z.1 0| ≤ 1 := by
                  have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
                  have h0 : |z.1 0| ≤ ‖z.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 0
                  linarith
                rw [abs_le] at hz; constructor <;> linarith⟩)
            else
              g (closedD2Seg p.1.2 (inv p).1.2 ((1 - z.1 0) / 2)
                (by
                  have hz : |z.1 0| ≤ 1 := by
                    have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
                    have h0 : |z.1 0| ≤ ‖z.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 0
                    linarith
                  rw [abs_le] at hz; linarith)
                (by
                  have hz : |z.1 0| ≤ 1 := by
                    have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
                    have h0 : |z.1 0| ≤ ‖z.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 0
                    linarith
                  rw [abs_le] at hz; linarith))) ∧
          Disjoint (Set.range D) base.B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D))
  sym_pair_fill_sym : ∀ k l,
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(SphereS2, M) := (sym l).sphere.core
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (sym k).sphere (inv p).1.1)
          (swarmV5SphereCoreAt (sym l).sphere (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (sym k).sphere p.1.1)
          (swarmV5SphereCoreAt (sym l).sphere p.1.2) 0 0))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
          γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
          γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
          γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
          γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
          (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            if 0 ≤ z.1 1 then
              f (γ1 ⟨(1 - z.1 0) / 2, by
                have hz : |z.1 0| ≤ 1 := by
                  have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
                  have h0 : |z.1 0| ≤ ‖z.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 0
                  linarith
                rw [abs_le] at hz; constructor <;> linarith⟩)
            else
              g (γ2 ⟨(1 - z.1 0) / 2, by
                have hz : |z.1 0| ≤ 1 := by
                  have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
                  have h0 : |z.1 0| ≤ ‖z.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 0
                  linarith
                rw [abs_le] at hz; constructor <;> linarith⟩)) ∧
          Disjoint (Set.range D) base.B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D))

abbrev SwarmV5M1SymContractionFamily_R2.S_sym
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    (m1 : SwarmV5M1SymContractionFamily_R2 base) (k : base.B.S3.S.κ) : CInfFramedSphere M K :=
  (m1.sym k).sphere

abbrev SwarmV5M1SymContractionFamily_R2.sym_q
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    (m1 : SwarmV5M1SymContractionFamily_R2 base) (k : base.B.S3.S.κ) : M :=
  (m1.C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0))

/-- Derived immediately from `m1.U_cap_avoid_chart` (since `cliffordParam 1 (0, 0) ∈ ball 0 2`):
every intermediate tubed cap of `base.U` avoids every `m1.sym_q l`! -/
theorem SwarmV5M1SymContractionFamily_R2.cap_avoid_sym_q
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    (m1 : SwarmV5M1SymContractionFamily_R2 base)
    (k l : base.B.S3.S.κ) (b : Bool) (x : ClosedD2) :
    (if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core) x ≠ m1.sym_q l := by
  intro hEq
  have hmem_ball2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]
      norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  have hmem_cap : m1.sym_q l ∈ Set.range (if b then (base.U.meridianB_tubed k).framing
      else (base.U.meridianA_tubed k).framing) := by
    refine ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
    cases b <;> exact hEq
  exact Set.disjoint_left.mp (m1.U_cap_avoid_chart k l b) hmem_cap
    ⟨DiffTop.cliffordParam 1 (0, 0), hmem_ball2, rfl⟩

/-- **Milestone M2 (`SwarmV5M2PushedWhitney_R2`)**:
Pushed Whitney disc family `φ_k ∘ W_k` (moved strictly by diffeomorphisms `φ_k` via
`swarmV5_m2_transport_of_diffeo`). Contains ONLY clauses genuinely controllable by `φ`!
- `pkg.q` avoidance is already proved unconditionally by `swarmV5R2_cap_avoid_pkg_q`;
- `sym_q` avoidance is already proved by `m1.cap_avoid_sym_q`;
- `hFixOuterMeridian` ensures `W'_l` stays disjoint from all raw outer meridians `{‖p.1‖ ≥ 1/2}`,
  so every `U.cap ∩ W'` hit lies strictly in `{‖x‖ < 1/2}` (needed by M3's `capA/B_outer_eq`)! -/
structure SwarmV5M2PushedWhitney_R2
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (m1 : SwarmV5M1SymContractionFamily_R2 base) where
  φ : base.B.S3.S.κ → SmoothDiffeo4D M
  hFixObs : ∀ k, ∀ x ∈ stage3WhitneyObstacle P base.B.S3.S.F', φ k x = x
  hFixCollar : ∀ k l, ∀ x ∈ Set.range (base.B.S3.S.outerCollar l).collarMap, φ k x = x
  hFixBand : ∀ k (p : StandardHandle), base.B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    φ k ((base.B.S3.S.whitney k).framing p) = (base.B.S3.S.whitney k).framing p
  hFixBodyPunc : ∀ k l, ∀ x ∈ (base.B.S3.pkg.lift l).model.toThickened.thickening ∪
    Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing, φ k x = x
  hFixOuterMeridian : ∀ k l (b : Bool) (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    φ k (base.B.S3.pkg.rawMeridianFraming l b p) = base.B.S3.pkg.rawMeridianFraming l b p
  hFixQNbhd : ∀ k, ∃ V : Set M, IsOpen V ∧ base.B.S3.pkg.q k ∈ V ∧ ∀ x ∈ V, φ k x = x
  hW'_small_fine : ∀ k, HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (φ k ∘ (base.B.S3.S.whitney k).framing))
  hW'_lf : LocallyFinite fun k => Set.range (φ k ∘ (base.B.S3.S.whitney k).framing)
  hW'_transverse : ∀ (k l : base.B.S3.S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (φ k ∘ discCoreMap4D (base.B.S3.S.whitney k))
      (φ l ∘ discCoreMap4D (base.B.S3.S.whitney l)) x.1 y.1
  hW'_no_triple : ∀ (k l m : base.B.S3.S.κ) (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    φ k ((base.B.S3.S.whitney k).core x) = φ l ((base.B.S3.S.whitney l).core y) →
    φ k ((base.B.S3.S.whitney k).core x) ≠ φ m ((base.B.S3.S.whitney m).core z)
  sym_hit_unique : ∀ k, ∃ x : ClosedD2,
    φ k ((base.B.S3.S.whitney k).core x) = m1.sym_q k ∧
    IsManifoldTransverseAt 4 (φ k ∘ discCoreMap4D (base.B.S3.S.whitney k))
      (swarmV5SphereCoreAt (m1.S_sym k) symHitPole) x.1 0 ∧
    (∀ u : SphereS2, ∀ y : ClosedD2,
      (m1.S_sym k).core u = φ k ((base.B.S3.S.whitney k).core y) → u = symHitPole ∧ y = x)
  sym_off_diag : ∀ k l, k ≠ l →
    Disjoint (Set.range (m1.S_sym k).framing) (Set.range (φ l ∘ (base.B.S3.S.whitney l).core))
  /-- **Explicit Claude Lead §1d Prerequisite (M0)**: finite transverse intersections between the
  fixed intermediate tubed caps `base.U.meridianA_tubed / meridianB_tubed` and `W'_l`. -/
  cap_whitney_transverse : ∀ k l (b : Bool) (x y : ClosedD2),
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (base.U.meridianB_tubed k) else discCoreMap4D (base.U.meridianA_tubed k))
      (φ l ∘ discCoreMap4D (base.B.S3.S.whitney l)) x.1 y.1

/-- Canonical transported `SwarmW09Stage3Package` produced by `M2_R2` via `swarmV5_m2_transport_of_diffeo`. -/
def SwarmV5M2PushedWhitney_R2.S3'
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {m1 : SwarmV5M1SymContractionFamily_R2 base}
    (m2 : SwarmV5M2PushedWhitney_R2 base m1) :
    SwarmW09Stage3Package η_fill P :=
  swarmV5_m2_transport_of_diffeo base.B m2.φ m2.hFixObs m2.hFixCollar m2.hFixBand m2.hFixBodyPunc
    m2.hFixQNbhd
    (fun k x hx y hy => (m2.hW'_small_fine k x hx y hy).trans_le
      (chainControlRadius_le_self (stage4PieceRadius_A3 η_fill) (by omega) (r x)))
    m2.hW'_lf m2.hW'_transverse m2.hW'_no_triple

/-- Derived immediately from `m2.hFixOuterMeridian`: every intersection of `base.U`'s intermediate
tubed cap with `W'_l` occurs strictly in the interior `{‖x‖ < 1/2}` (needed by M3's `capA/B_outer_eq`)! -/
theorem SwarmV5M2PushedWhitney_R2.cap_whitney_hit_lt_half
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {m1 : SwarmV5M1SymContractionFamily_R2 base}
    (m2 : SwarmV5M2PushedWhitney_R2 base m1)
    (k l : base.B.S3.S.κ) (b : Bool) (x y : ClosedD2)
    (hHit : (if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core) x =
      m2.φ l ((base.B.S3.S.whitney l).core y)) :
    ‖(x : Euc 2)‖ < 1 / 2 := by
  by_contra hge
  push Not at hge
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hout : (if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core) x =
      base.B.S3.pkg.rawMeridianFraming k b p0 := by
    cases b
    · exact base.U.meridianA_tubed_outer_eq k p0 hge
    · exact base.U.meridianB_tubed_outer_eq k p0 hge
  rw [hout, ← m2.hFixOuterMeridian l k b p0 hge] at hHit
  have hpre : base.B.S3.pkg.rawMeridianFraming k b p0 = (base.B.S3.S.whitney l).core y :=
    (m2.φ l).injective hHit
  cases b
  · exact Set.disjoint_left.mp (base.B.hmerA_raw_disj_whitney k l) ⟨p0, rfl⟩ ⟨y, hpre.symm⟩
  · exact Set.disjoint_left.mp (base.B.hmerB_raw_disj_whitney k l) ⟨p0, rfl⟩ ⟨y, hpre.symm⟩

/-- **Milestone M3 (`SwarmV5M3FinalTubedCaps_R2`)**:
Final caps `capA, capB` obtained by piping `base.U.meridianA_tubed / meridianB_tubed` at each
finite transverse interior hit (`‖x‖ < 1/2`, avoiding `sym_q l` and `pkg.q l`) into a parallel
copy of `m1.S_sym l`, delivering a complete `SwarmV5TubedCapsPackage m2.S3'`. -/
structure SwarmV5M3FinalTubedCaps_R2
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (m1 : SwarmV5M1SymContractionFamily_R2 base)
    (m2 : SwarmV5M2PushedWhitney_R2 base m1) where
  caps : SwarmV5TubedCapsPackage m2.S3'

/-! ## Section 4: Gateable Prop-Level Milestones M1–M3 (`R2`) & Unconditional Master Assembly M4 (`R2`) -/

/-- Gateable Prop-level statement for **M1 (`R2`)** on the single strengthened base `SwarmV5PreparedBase_R2`. -/
def SwarmV5M1Hyp_R2 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (base : SwarmV5PreparedBase_R2 η_fill P A),
    Nonempty (SwarmV5M1SymContractionFamily_R2 base)

/-- Gateable Prop-level statement for **M2 (`R2`)** on the single strengthened base `SwarmV5PreparedBase_R2`. -/
def SwarmV5M2Hyp_R2 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (m1 : SwarmV5M1SymContractionFamily_R2 base),
    Nonempty (SwarmV5M2PushedWhitney_R2 base m1)

/-- Gateable Prop-level statement for **M3 (`R2`)** on the single strengthened base `SwarmV5PreparedBase_R2`. -/
def SwarmV5M3Hyp_R2 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (m1 : SwarmV5M1SymContractionFamily_R2 base)
    (m2 : SwarmV5M2PushedWhitney_R2 base m1),
    Nonempty (SwarmV5M3FinalTubedCaps_R2 base m1 m2)

/-- **Milestone M4 (`R2`) Master Assembly (`swarmV5R2_m4_p1aWhitneyCompletionHyp_v5_canon_of_M1_M2_M3`)**:
Unconditionally wires `M1_R2 + M2_R2 + M3_R2` atop `swarmV5R2_exists_preparedBase` and
`swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps` to prove literal
**`Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon`**! -/
theorem swarmV5R2_m4_p1aWhitneyCompletionHyp_v5_canon_of_M1_M2_M3
    (hM1 : SwarmV5M1Hyp_R2) (hM2 : SwarmV5M2Hyp_R2) (hM3 : SwarmV5M3Hyp_R2) :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨base⟩ := swarmV5R2_exists_preparedBase η_fill P A
  obtain ⟨m1⟩ := hM1 η_fill P A base
  obtain ⟨m2⟩ := hM2 η_fill P A base m1
  obtain ⟨m3⟩ := hM3 η_fill P A base m1 m2
  exact ⟨m2.S3', base.B.hcoreF, fun i => by change (base.B.S3.S.G' i).core = _; rw [base.B.hG_eq],
    ⟨m3.caps⟩⟩

end V5M1M4SpecR2

end Poincare4DModern.Core
