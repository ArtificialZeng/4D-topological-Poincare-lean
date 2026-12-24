import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_01_FineStage3QNF4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6A3_UnifiedFourTubing4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_03A_M3Skeleton4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm V5 Base R3 — Module 02A: Final Consolidated Strictly-Linear Frontier #2 Specification

Defines the **ONE FINAL, STRICTLY LINEAR, OBSTRUCTION-FREE FRONTIER #2 SPECIFICATION**
(`BASE → M1 → M2 → M3 → M4`), satisfying Claude Lead Msg 05 §2's earliest-stage mechanical rule
on every single field and incorporating ALL THREE R3 formal obstruction audits:
- `#64`'s `swarmV5M2_own_body_transversality_obstruction` (`51,869`): fixed by exposing
  `U_avoid_whitney_in_chart` (hence `own_body_clear` and `U_cap_avoid_pkg_q`) in `SwarmV5FinalBase`;
- `#61 v2`'s `swarmV5Seal_part2A_m1_band_obstruction` (`51,825`): fixed by placing
  `W_small_doubleFine`, `W_self_band_clear`, `W_outer_clear`, `U_cap_avoid_whitney_band`,
  `U_small_fine`, and `U_g_disj_charts` at their earliest stage (`SwarmV5FinalBase`);
- `#20 v5`'s `Part6B` 4D topological degree obstruction (`swarmW09C_isEmpty_m1PreSymFamily_of_nonempty`):
  fixed by removing the unprovable global `C_par '' closedBall 0 2` avoidance of `obs/collar/band`
  and replacing unguarded `x_sym_unique_chart` with cap-cutout-guarded `x_sym_unique_model`
  (`1/128 < symRadSqB q.1 → 1/128 < symRadSqA q.1`) + exact `Part6A3` clearances on
  `MA_par/MB_par`, `ribBox`, and `build_sym`.

## Main Declarations
- `SwarmV5FinalMeridianTubing` (and `ofUncond` bridge from `SwarmW12UncondMeridianTubing`)
- `SwarmV5FinalBase` (strictly base-only fields; includes all 6 audited BASE fields + `own_body_clear`)
- `SwarmV5FinalSymSphereFamily` (exact `ε`-parameterized `Part6A3` symmetric sphere output)
- `SwarmV5FinalM1Pre` (strictly `(fb, pre)` fields; zero misplaced BASE/M2 fields; obstruction-free)
- `SwarmV5FinalM2` (exact `Part2A` fields + `#65`'s 11 linear M2 fields + `sym` clearances + `S3'`)
- `SwarmV5FinalM2Hyp`, `SwarmV5FinalM3Hyp`

All results use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section UnifiedFinalSpec

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Canonical boundary parameterization `S¹ → [0, 1]` used in M2/M3 symmetric-sphere Clause-6 fillings. -/
def swarmV5FinalBdyParam (z : BoundaryS1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(1 - z.1 0) / 2, by
    have h0 : |z.1 0| ≤ 1 := by
      have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 0 : |z.1 0| ≤ ‖z.1‖).trans h1.le
    rw [abs_le] at h0; constructor <;> linarith⟩

/-- **Final Meridian Tubing Package (`SwarmV5FinalMeridianTubing B`)**:
Exact fields of `SwarmW12UncondMeridianTubing B ε_off` minus the two unused `gA_framing_sub` /
`gB_framing_sub` fields (which are never used by `SwarmV5TubedCapsPackage`, M3, or M4, and whose
sole historical role was deriving `own_body_clear` — now exposed directly on `SwarmV5FinalBase`).
Populated directly from `Part6A3.SwarmW09CUnifiedFourTubing` AND coercible from any
`SwarmW12UncondMeridianTubing` via `SwarmV5FinalMeridianTubing.ofUncond`. -/
structure SwarmV5FinalMeridianTubing
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A) where
  meridianA_raw : ∀ k : B.S3.S.κ,
    CInfFramedDisc (preparedWeakenBoundary
      ((B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle B.S3.S))
  meridianB_raw : ∀ k : B.S3.S.κ,
    CInfFramedDisc (preparedWeakenBoundary
      ((B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle B.S3.S))
  meridianA_raw_core_eq : ∀ k, (meridianA_raw k).core = (B.S3.pkg.lift k).meridianA.core
  meridianB_raw_core_eq : ∀ k, (meridianB_raw k).core = (B.S3.pkg.lift k).meridianB.core
  meridianA_tubed : ∀ k : B.S3.S.κ,
    CInfFramedDisc (preparedWeakenBoundary
      ((B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle B.S3.S))
  meridianB_tubed : ∀ k : B.S3.S.κ,
    CInfFramedDisc (preparedWeakenBoundary
      ((B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle B.S3.S))
  offA : B.S3.S.κ → ClosedD2
  offB : B.S3.S.κ → ClosedD2
  offA_ne : ∀ k, (offA k).1 ≠ 0
  offB_ne : ∀ k, (offB k).1 ≠ 0
  gA : B.S3.S.κ → CInfFramedSphere M K
  gB : B.S3.S.κ → CInfFramedSphere M K
  gA_core_rng : ∀ k, Set.range (gA k).core =
    Set.range ((B.S3.S.G' (B.S3.S.whitneyPair k).secondDisc).parallelPushoff (offA k))
  gB_core_rng : ∀ k, Set.range (gB k).core =
    Set.range ((B.S3.S.G' (B.S3.S.whitneyPair k).firstDisc).parallelPushoff (offB k))
  meridianA_dual_prep : ∀ k, PreparedFramedPipeReplacement (meridianA_raw k) (meridianA_tubed k) (gA k)
  meridianB_dual_prep : ∀ k, PreparedFramedPipeReplacement (meridianB_raw k) (meridianB_tubed k) (gB k)
  meridianA_tubed_clear : ∀ k,
    Disjoint (Set.range (meridianA_tubed k).framing) (stage3WhitneyObstacle P B.S3.S.F')
  meridianB_tubed_clear : ∀ k,
    Disjoint (Set.range (meridianB_tubed k).framing) (stage3WhitneyObstacle P B.S3.S.F')
  meridianA_tubed_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((meridianA_tubed k).extMap (handleToEuc4 p)) ∘ (meridianA_tubed k).extMap)
      (handleToEuc4 p))
  meridianB_tubed_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((meridianB_tubed k).extMap (handleToEuc4 p)) ∘ (meridianB_tubed k).extMap)
      (handleToEuc4 p))
  meridianA_tubed_int_disj_core : ∀ k,
    Disjoint ((meridianA_tubed k).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (B.S3.pkg.lift k).model.toThickened.coreSurface
  meridianB_tubed_int_disj_core : ∀ k,
    Disjoint ((meridianB_tubed k).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (B.S3.pkg.lift k).model.toThickened.coreSurface
  meridianA_tubed_outer_eq : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (meridianA_tubed k).framing p = (B.S3.pkg.lift k).meridianA.framing p
  meridianB_tubed_outer_eq : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (meridianB_tubed k).framing p = (B.S3.pkg.lift k).meridianB.framing p
  meridianA_tubed_collar_clear : ∀ k l,
    Disjoint (Set.range (meridianA_tubed k).framing) (Set.range (B.S3.S.outerCollar l).collarMap)
  meridianB_tubed_collar_clear : ∀ k l,
    Disjoint (Set.range (meridianB_tubed k).framing) (Set.range (B.S3.S.outerCollar l).collarMap)
  imgBallA : B.S3.S.κ → Set M
  imgBallB : B.S3.S.κ → Set M
  meridianA_tubed_rng_sub : ∀ k, Set.range (meridianA_tubed k).framing ⊆
    Set.range (B.S3.pkg.lift k).meridianA.framing ∪ imgBallA k ∪ Set.range (gA k).framing
  meridianB_tubed_rng_sub : ∀ k, Set.range (meridianB_tubed k).framing ⊆
    Set.range (B.S3.pkg.lift k).meridianB.framing ∪ imgBallB k ∪ Set.range (gB k).framing
  imgBallA_whitney_clear : ∀ k,
    Disjoint (imgBallA k) (⋃ l, Set.range (B.S3.S.whitney l).core)
  imgBallB_whitney_clear : ∀ k,
    Disjoint (imgBallB k) (⋃ l, Set.range (B.S3.S.whitney l).core)
  pipe_and_raw_whitney_clear : ∀ k (b : Bool),
    Disjoint
      ((if b then Set.range (meridianB_tubed k).framing \ Set.range (gB k).framing
        else Set.range (meridianA_tubed k).framing \ Set.range (gA k).framing))
      (⋃ l, Set.range (B.S3.S.whitney l).core)
  transverse_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
    ((B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (meridianA_tubed k).framing ∪ Set.range (meridianB_tubed k).framing)
  meridianB_small_with_tubNhd : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
    (Set.range (meridianB_tubed k).framing ∪
      (B.S3.pkg.CC.chart k).chart.scaledEmbed ''
        (Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1))
  transverse_lf : LocallyFinite fun k =>
    (B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (meridianA_tubed k).framing ∪ Set.range (meridianB_tubed k).framing
  added : B.S3.S.κ → Bool → Set M
  cap_cases : ∀ k (b : Bool) (p : StandardHandle),
    (if b then (meridianB_tubed k).framing else (meridianA_tubed k).framing) p =
      B.S3.pkg.rawMeridianFraming k b p ∨
    (if b then (meridianB_tubed k).framing else (meridianA_tubed k).framing) p ∈ added k b
  added_foreign_body : ∀ k l, k ≠ l → ∀ b,
    Disjoint (added k b) (B.S3.pkg.lift l).model.toThickened.thickening
  added_puncture : ∀ k l b,
    Disjoint (added k b) (Set.range (B.S3.pkg.lift l).punctureCap.disc.framing)
  added_outer_meridian : ∀ k l b b',
    Disjoint (added k b)
      (B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  cap_transverse : ∀ k l (b b' : Bool) (x y : ClosedD2),
    (k, b, x) ≠ (l, b', y) →
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (meridianB_tubed k) else discCoreMap4D (meridianA_tubed k))
      (if b' then discCoreMap4D (meridianB_tubed l) else discCoreMap4D (meridianA_tubed l))
      x.1 y.1
  distinct_pair_fill : ∀ k l (b b' : Bool), (k, b) ≠ (l, b') →
    let f : C(ClosedD2, M) := if b then (meridianB_tubed k).core else (meridianA_tubed k).core
    let g : C(ClosedD2, M) := if b' then (meridianB_tubed l).core else (meridianA_tubed l).core
    let fMap : Euc 2 → M := if b then discCoreMap4D (meridianB_tubed k) else discCoreMap4D (meridianA_tubed k)
    let gMap : Euc 2 → M := if b' then discCoreMap4D (meridianB_tubed l) else discCoreMap4D (meridianA_tubed l)
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} →
        {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))
  self_pair_fill : ∀ k (b : Bool),
    let f : C(ClosedD2, M) := if b then (meridianB_tubed k).core else (meridianA_tubed k).core
    let fMap : Euc 2 → M := if b then discCoreMap4D (meridianB_tubed k) else discCoreMap4D (meridianA_tubed k)
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
      (∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))

/-- Bridge coercing any `SwarmW12UncondMeridianTubing` into `SwarmV5FinalMeridianTubing`. -/
def SwarmV5FinalMeridianTubing.ofUncond
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {B : SwarmW12PreparedStage3Bundle η_fill P A}
    {ε_off : B.S3.S.κ → Bool → ℝ}
    (U : SwarmW12UncondMeridianTubing B ε_off) :
    SwarmV5FinalMeridianTubing B where
  meridianA_raw := U.meridianA_raw
  meridianB_raw := U.meridianB_raw
  meridianA_raw_core_eq := U.meridianA_raw_core_eq
  meridianB_raw_core_eq := U.meridianB_raw_core_eq
  meridianA_tubed := U.meridianA_tubed
  meridianB_tubed := U.meridianB_tubed
  offA := U.offA
  offB := U.offB
  offA_ne := U.offA_ne
  offB_ne := U.offB_ne
  gA := U.gA
  gB := U.gB
  gA_core_rng := U.gA_core_rng
  gB_core_rng := U.gB_core_rng
  meridianA_dual_prep := U.meridianA_dual_prep
  meridianB_dual_prep := U.meridianB_dual_prep
  meridianA_tubed_clear := U.meridianA_tubed_clear
  meridianB_tubed_clear := U.meridianB_tubed_clear
  meridianA_tubed_bij := U.meridianA_tubed_bij
  meridianB_tubed_bij := U.meridianB_tubed_bij
  meridianA_tubed_int_disj_core := U.meridianA_tubed_int_disj_core
  meridianB_tubed_int_disj_core := U.meridianB_tubed_int_disj_core
  meridianA_tubed_outer_eq := U.meridianA_tubed_outer_eq
  meridianB_tubed_outer_eq := U.meridianB_tubed_outer_eq
  meridianA_tubed_collar_clear := U.meridianA_tubed_collar_clear
  meridianB_tubed_collar_clear := U.meridianB_tubed_collar_clear
  imgBallA := U.imgBallA
  imgBallB := U.imgBallB
  meridianA_tubed_rng_sub := U.meridianA_tubed_rng_sub
  meridianB_tubed_rng_sub := U.meridianB_tubed_rng_sub
  imgBallA_whitney_clear := U.imgBallA_whitney_clear
  imgBallB_whitney_clear := U.imgBallB_whitney_clear
  pipe_and_raw_whitney_clear := U.pipe_and_raw_whitney_clear
  transverse_small := U.transverse_small
  meridianB_small_with_tubNhd := U.meridianB_small_with_tubNhd
  transverse_lf := U.transverse_lf
  added := U.added
  cap_cases := U.cap_cases
  added_foreign_body := U.added_foreign_body
  added_puncture := U.added_puncture
  added_outer_meridian := U.added_outer_meridian
  cap_transverse := U.cap_transverse
  distinct_pair_fill := U.distinct_pair_fill
  self_pair_fill := U.self_pair_fill

/-- **Final Consolidated Frontier #2 BASE (`SwarmV5FinalBase η_fill P A`)**:
Every single field depends ONLY on `(FQ, U)`. Consolidates ALL 6 audited BASE fields
(`W_small_doubleFine`, `W_self_band_clear`, `W_outer_clear`, `U_cap_avoid_whitney_band`,
`U_small_fine`, `U_g_disj_charts`) PLUS `U_avoid_whitney_in_chart` (deriving `own_body_clear`
fixing `#64`'s `51,869` `IsEmpty` obstruction, and `U_cap_avoid_pkg_q`!). -/
structure SwarmV5FinalBase
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  FQ : SwarmV5FineStage3QNF η_fill P A
  U : SwarmV5FinalMeridianTubing FQ.Q.B
  U_small_fine : ∀ k : FQ.Q.B.S3.S.κ,
    HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      ((FQ.Q.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (U.meridianA_tubed k).framing ∪ Set.range (U.meridianB_tubed k).framing)
  U_g_disj_charts : ∀ k l (b : Bool),
    Disjoint (Set.range (if b then (U.gB k).framing else (U.gA k).framing))
      ((FQ.Q.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)
  U_cap_avoid_whitney_band : ∀ k l (b : Bool),
    Disjoint
      (Set.range (if b then (U.meridianB_tubed k).framing else (U.meridianA_tubed k).framing))
      ((FQ.Q.B.S3.S.whitney l).framing '' {p : StandardHandle | FQ.Q.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖})
  U_avoid_whitney_in_chart : ∀ k l (b : Bool),
    Disjoint
      (Set.range (if b then (U.meridianB_tubed k).framing else (U.meridianA_tubed k).framing))
      (Set.range (FQ.Q.B.S3.S.whitney l).core ∩
        (FQ.Q.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)

section FinalBaseDerived

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

abbrev SwarmV5FinalBase.Q (fb : SwarmV5FinalBase η_fill P A) :
    SwarmW09CStage3BundleWithQNF η_fill P A := fb.FQ.Q

abbrev SwarmV5FinalBase.B (fb : SwarmV5FinalBase η_fill P A) :
    SwarmW12PreparedStage3Bundle η_fill P A := fb.FQ.Q.B

abbrev SwarmV5FinalBase.W_small_doubleFine (fb : SwarmV5FinalBase η_fill P A) :=
  fb.FQ.W_small_doubleFine

abbrev SwarmV5FinalBase.W_small_fine (fb : SwarmV5FinalBase η_fill P A) :=
  fb.FQ.W_small_fine

abbrev SwarmV5FinalBase.W_self_band_clear (fb : SwarmV5FinalBase η_fill P A) :=
  fb.FQ.W_self_band_clear

abbrev SwarmV5FinalBase.W_outer_clear (fb : SwarmV5FinalBase η_fill P A) :=
  fb.FQ.W_outer_clear

abbrev SwarmV5FinalBase.bandStart_eq (fb : SwarmV5FinalBase η_fill P A) :=
  fb.FQ.bandStart_eq

abbrev SwarmV5FinalBase.hQNF_own_inj (fb : SwarmV5FinalBase η_fill P A) :=
  fb.FQ.hQNF_own_inj

abbrev swarmV5FinalUCore (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    C(ClosedD2, M) :=
  if b then (fb.U.meridianB_tubed k).core else (fb.U.meridianA_tubed k).core

/-- Canonical 1D pairing-segment set in `ClosedD2` for `fb.U`'s Clause-6 involutions (`BASE`). -/
def swarmV5FinalUSegSet (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    Set ClosedD2 :=
  (⋃ (l : fb.B.S3.S.κ) (b' : Bool) (hne : (k, b) ≠ (l, b'))
      (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2}),
      Set.range (closedD2SegPath p.1.1 (Classical.choose (fb.U.distinct_pair_fill k l b b' hne) p).1.1)) ∪
  (⋃ (l : fb.B.S3.S.κ) (b' : Bool) (hne : (l, b') ≠ (k, b))
      (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b' p.1 = swarmV5FinalUCore fb k b p.2}),
      Set.range (closedD2SegPath p.1.2 (Classical.choose (fb.U.distinct_pair_fill l k b' b hne) p).1.2)) ∪
  (⋃ (p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2}),
      Set.range (closedD2SegPath p.1.1 (Classical.choose (fb.U.self_pair_fill k b) p).1.1) ∪
      Set.range (closedD2SegPath p.1.2 (Classical.choose (fb.U.self_pair_fill k b) p).1.2))

/-- Derived own-body clearance (directly fixing `#64`'s `51,869` `IsEmpty` obstruction!). -/
lemma SwarmV5FinalBase.own_body_clear (fb : SwarmV5FinalBase η_fill P A)
    (k : fb.B.S3.S.κ) (b : Bool) :
    Disjoint
      (Set.range (if b then (fb.U.meridianB_tubed k).core else (fb.U.meridianA_tubed k).core))
      (Set.range (fb.B.S3.S.whitney k).core ∩
        (fb.B.S3.pkg.lift k).model.toThickened.thickening) := by
  have hcore_sub : Set.range (if b then (fb.U.meridianB_tubed k).core else (fb.U.meridianA_tubed k).core) ⊆
      Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) := by
    cases b
    · exact (fb.U.meridianA_tubed k).range_core_subset
    · exact (fb.U.meridianB_tubed k).range_core_subset
  have hth_sub : (fb.B.S3.pkg.lift k).model.toThickened.thickening ⊆
      (fb.B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
    (fb.B.S3.pkg.lift k).body_in_ball2.trans
      (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))))
  exact (fb.U_avoid_whitney_in_chart k k b).mono hcore_sub (Set.inter_subset_inter_right _ hth_sub)

/-- Derived `pkg.q` avoidance on `SwarmV5FinalBase` (standalone 4-line corollary). -/
lemma SwarmV5FinalBase.U_cap_avoid_pkg_q (fb : SwarmV5FinalBase η_fill P A)
    (k l : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) :
    swarmV5FinalUCore fb k b x ≠ fb.B.S3.pkg.q l := by
  intro hEq
  have hmemU : fb.B.S3.pkg.q l ∈
      Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) := by
    refine ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
    cases b <;> exact hEq
  have hmem4 : fb.B.S3.pkg.q l ∈
      (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
    rw [fb.B.S3.pkg.q_eq l]
    refine ⟨DiffTop.cliffordParam 1 (0, 0), ?_, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  exact Set.disjoint_left.mp (fb.U_avoid_whitney_in_chart k l b) hmemU ⟨fb.B.S3.pkg.q_core l, hmem4⟩

end FinalBaseDerived

/-- Concrete `ε`-family of symmetric contraction spheres built by `SwarmV5FinalM1Pre.build_sym`,
packaging all `Part6A3` framing clearances and cap-cutout-guarded model disjointness. -/
structure SwarmV5FinalSymSphereFamily
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (C_par : fb.B.S3.S.κ → SmoothChart4D M K)
    {b_MA_par b_MB_par : fb.B.S3.S.κ → FramedDiskBoundary M K}
    (MA_par : ∀ k, CInfFramedDisc (b_MA_par k))
    (MB_par : ∀ k, CInfFramedDisc (b_MB_par k))
    (ηM_sym : fb.B.S3.S.κ → ℝ)
    (x_sym : fb.B.S3.S.κ → ClosedD2)
    (ε : fb.B.S3.S.κ → ℝ) where
  sph : ∀ k : fb.B.S3.S.κ,
    SwarmW13SymContractionSphere (C_par k) (MA_par k) (MB_par k) (ε k) (ηM_sym k)
  framing_sub_env : ∀ k,
    Set.range (sph k).sphere.framing ⊆
      Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing ∪
        (C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2
  framing_disj_bodyObs : ∀ k,
    Disjoint (Set.range (sph k).sphere.framing) fb.B.S3.pkg.bodyObstacle_v4
  framing_disj_outerCollar : ∀ k l,
    Disjoint (Set.range (sph k).sphere.framing) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  framing_disj_whitney_band : ∀ k l,
    Disjoint (Set.range (sph k).sphere.framing)
      ((fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖})
  framing_disj_outer_rawMer : ∀ k l (b : Bool),
    Disjoint (Set.range (sph k).sphere.framing)
      (fb.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  model_disj_U : ∀ k l (b : Bool) (q : SphereS2) (w : ClosedD2),
    1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
    (sph k).sphere.framing (q, w) ∉
      Set.range (if b then (fb.U.meridianB_tubed l).framing else (fb.U.meridianA_tubed l).framing)
  model_disj_other_sym : ∀ k l, k ≠ l → ∀ (q : SphereS2) (w : ClosedD2),
    1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
    (sph k).sphere.framing (q, w) ∉ Set.range (sph l).sphere.framing
  model_disj_own_caps : ∀ k (q q' : SphereS2) (w w' : ClosedD2),
    1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
    (symRadSqB q'.1 ≤ 1 / 128 ∨ symRadSqA q'.1 ≤ 1 / 128) →
    (sph k).sphere.framing (q, w) ≠ (sph k).sphere.framing (q', w')
  model_whitney_hits : ∀ k l (q : SphereS2) (x : ClosedD2),
    1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
    (sph k).sphere.core q = (fb.B.S3.S.whitney l).core x →
    k = l ∧ q = symHitPole ∧ x = x_sym k

/-- **Final Consolidated Obstruction-Free M1 Seam (`SwarmV5FinalM1Pre fb`)**:
Every field depends ONLY on `(fb, pre)`. Fixes `#20 v5`'s `Part6B` 4D topological degree
obstruction, moves all 4 misplaced BASE fields into `fb`, moves `W_transverse_M` / `W_M_hit_clean`
to M2 Step 0 (`M_par_avoid_corner_W` supplies the exact clean corner-chart guard!), and exposes
all 5 M1-side M3 fields (`env_small_doubleFine`, `U_transverse_M_par`, `M_par_transverse`,
`U_M_par_hit_interior`, `M_par_hit_interior`), 4-family Clause-6 fillings, and `build_sym`.
Unconditionally inhabited in `SwarmV5BaseR3_02_UnifiedBaseAndM14D`! -/
structure SwarmV5FinalM1Pre
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) where
  C_par : fb.B.S3.S.κ → SmoothChart4D M K
  hR_par : ∀ k, 4 * (C_par k).scale < (C_par k).radius
  C_par_pw : Pairwise (fun k l => Disjoint (C_par k).imgBall (C_par l).imgBall)
  C_par_sub_corner : ∀ k, (C_par k).imgBall ⊆ (fb.B.S3.pkg.CC.chart k).chart.imgBall
  C_par_ball2_sub_corner4 : ∀ k,
    (C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
      (fb.B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  b_MA_par : fb.B.S3.S.κ → FramedDiskBoundary M K
  b_MB_par : fb.B.S3.S.κ → FramedDiskBoundary M K
  MA_par : ∀ k, CInfFramedDisc (b_MA_par k)
  MB_par : ∀ k, CInfFramedDisc (b_MB_par k)
  MA_par_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((MA_par k).extMap (handleToEuc4 p)) ∘ (MA_par k).extMap) (handleToEuc4 p))
  MB_par_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((MB_par k).extMap (handleToEuc4 p)) ∘ (MB_par k).extMap) (handleToEuc4 p))
  ηM_sym : fb.B.S3.S.κ → ℝ
  hηM_pos : ∀ k, 0 < ηM_sym k
  hηM_le1 : ∀ k, ηM_sym k ≤ 1
  hMA_col : ∀ k (p : StandardHandle), 3 / 16 ≤ ‖(p.1 : Euc 2)‖ →
    (MA_par k).framing p = (C_par k).scaledEmbed (symFlatMeridianA (ηM_sym k) p)
  hMB_col : ∀ k (p : StandardHandle), 3 / 16 ≤ ‖(p.1 : Euc 2)‖ →
    (MB_par k).framing p = (C_par k).scaledEmbed (symFlatMeridianB (ηM_sym k) p)
  -- Scale & local finiteness of the full closed envelope (`env_small_doubleFine` from `#65`/`#61 v2`):
  env_lf : LocallyFinite fun k =>
    Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing ∪
      (C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2
  env_small_doubleFine : ∀ k, HasControlDiameter r
    (chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) 3 (by omega))
    (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing ∪
      (C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2)
  -- Obstruction-free parallel-meridian clearances:
  M_par_avoid_obs : ∀ k,
    Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing)
      (stage3WhitneyObstacle P fb.B.S3.S.F')
  M_par_avoid_collar : ∀ k l,
    Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing)
      (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  M_par_avoid_orig_body_punc : ∀ k l,
    Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing)
      ((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing)
  M_par_avoid_outer_meridian : ∀ k l (b : Bool),
    Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing)
      (fb.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  M_par_avoid_whitney_band : ∀ k l,
    Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing)
      ((fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖})
  M_par_avoid_foreign_model : ∀ k l, k ≠ l →
    Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing)
      ((C_par l).scaledEmbed '' swarmW09CSymCoreUnivBox)
  M_par_avoid_corner_W : ∀ k l (side : Bool),
    Disjoint
      (Set.range (if side then (MB_par k).framing else (MA_par k).framing) ∩
        Set.range (fb.B.S3.S.whitney l).core)
      ((fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)
  -- Obstruction-free ribbon-zone clearances (`symRibBoxB ∪ symRibBoxA ⊆ swarmW09CSymRibUnivBox`):
  ribBox_avoid_bodyObs : ∀ k,
    Disjoint ((C_par k).scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox))
      fb.B.S3.pkg.bodyObstacle_v4
  ribBox_avoid_collar : ∀ k l,
    Disjoint ((C_par k).scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox))
      (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  ribBox_avoid_whitney_band : ∀ k l,
    Disjoint ((C_par k).scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox))
      ((fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖})
  ribBox_avoid_outer_meridian : ∀ k l (b : Bool),
    Disjoint ((C_par k).scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox))
      (fb.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  U_cap_avoid_ribBox : ∀ k l (b : Bool),
    Disjoint
      (Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing))
      ((C_par l).scaledEmbed '' swarmW09CSymRibUnivBox)
  -- Full `C_par '' ball 0 2` avoidance of `body ∪ punc` & foreign Whitney cores:
  chart_ball2_avoid_orig_body_punc : ∀ k l,
    Disjoint ((C_par k).scaledEmbed '' Metric.ball (0 : Euc4) 2)
      ((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing)
  W_foreign_avoid_chart : ∀ k l, k ≠ l →
    Disjoint (Set.range (fb.B.S3.S.whitney l).core)
      ((C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2)
  -- Internal meridian bad-point sets & model-box clearances:
  M_bad : fb.B.S3.S.κ → Bool → Set (Euc 2)
  M_bad_fin : ∀ k side, (M_bad k side).Finite
  M_bad_sub_half : ∀ k side, ∀ u ∈ M_bad k side, ‖u‖ < 1 / 2
  M_self_dp_in_bad : ∀ k (side : Bool) (a b : ClosedD2), a ≠ b →
    (if side then (MB_par k).core else (MA_par k).core) a =
      (if side then (MB_par k).core else (MA_par k).core) b →
    a.1 ∈ M_bad k side ∧ b.1 ∈ M_bad k side
  M_cross_in_bad : ∀ k l (s₁ s₂ : Bool) (a b : ClosedD2), (k, s₁) ≠ (l, s₂) →
    (if s₁ then (MB_par k).core else (MA_par k).core) a =
      (if s₂ then (MB_par l).core else (MA_par l).core) b →
    a.1 ∈ M_bad k s₁
  M_int_avoid_neck_rib : ∀ k (side : Bool) (ε : ℝ), 0 < ε → ε ≤ 1 / 64 →
    ∀ u : ClosedD2, ‖(u : Euc 2)‖ ≤ 1 / 2 →
      (if side then (MB_par k).core else (MA_par k).core) u ∉
        (C_par k).scaledEmbed '' (symNeckSet ε ∪ symRibBoxB ∪ symRibBoxA)
  -- Unique transverse `sym_q` pole with cap-cutout-guarded model uniqueness (fixing `Part6B`!):
  x_sym : fb.B.S3.S.κ → ClosedD2
  x_sym_pos : ∀ k, 0 < ‖(x_sym k : Euc 2)‖
  x_sym_lt_band : ∀ k, ‖(x_sym k : Euc 2)‖ < fb.B.S3.bandStart k
  x_sym_hit : ∀ k, (fb.B.S3.S.whitney k).core (x_sym k) =
    (C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0))
  x_sym_ne_q : ∀ k l,
    (C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ≠ fb.B.S3.pkg.q l
  x_sym_transverse : ∀ k (ε : ℝ), IsManifoldTransverseAt 4
    (discCoreMap4D (fb.B.S3.S.whitney k))
    (fun v : Euc 2 => (C_par k).scaledEmbed (symCore ε (sphereReflectTo symHitPole (sphereS2HemispherePlus v))))
    (x_sym k).1 0
  x_sym_unique_model : ∀ k l (ε : ℝ), 0 < ε → ε ≤ 1 / 64 →
    ∀ (x : ClosedD2) (q : SphereS2),
      1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
      (fb.B.S3.S.whitney l).core x = (C_par k).scaledEmbed (symCore ε q.1) →
      l = k ∧ x = x_sym k ∧ q = symHitPole
  x_sym_not_dp : ∀ k l (y : ClosedD2), (l, y) ≠ (k, x_sym k) →
    (fb.B.S3.S.whitney l).core y ≠ (fb.B.S3.S.whitney k).core (x_sym k)
  W_avoid_chart_rib_and_Mcollar : ∀ k l (x : ClosedD2),
    (fb.B.S3.S.whitney l).core x ∉ (C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA) ∧
    ∀ (side : Bool) (u : ClosedD2), 1 / 2 ≤ ‖(u : Euc 2)‖ →
      (fb.B.S3.S.whitney l).core x ≠ (if side then (MB_par k).core else (MA_par k).core) u
  -- Remaining 4 M1-side M3 fields (`#65` / `#61 v2`):
  U_transverse_M_par : ∀ k l (b s : Bool) (x u : ClosedD2), IsManifoldTransverseAt 4
    (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k))
    (if s then discCoreMap4D (MB_par l) else discCoreMap4D (MA_par l)) x.1 u.1
  M_par_transverse : ∀ l₁ l₂ (s₁ s₂ : Bool) (u₁ u₂ : ClosedD2), (l₁, s₁, u₁) ≠ (l₂, s₂, u₂) →
    IsManifoldTransverseAt 4
      (if s₁ then discCoreMap4D (MB_par l₁) else discCoreMap4D (MA_par l₁))
      (if s₂ then discCoreMap4D (MB_par l₂) else discCoreMap4D (MA_par l₂)) u₁.1 u₂.1
  U_M_par_hit_interior : ∀ k l (b s : Bool) (x u : ClosedD2),
    swarmV5FinalUCore fb k b x = (if s then (MB_par l).core else (MA_par l).core) u →
    ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(u : Euc 2)‖ ^ 2 < 1 / 2
  M_par_hit_interior : ∀ l₁ l₂ (s₁ s₂ : Bool) (u₁ u₂ : ClosedD2), (l₁, s₁, u₁) ≠ (l₂, s₂, u₂) →
    (if s₁ then (MB_par l₁).core else (MA_par l₁).core) u₁ =
      (if s₂ then (MB_par l₂).core else (MA_par l₂).core) u₂ →
    ‖(u₁ : Euc 2)‖ ^ 2 < 1 / 2 ∧ ‖(u₂ : Euc 2)‖ ^ 2 < 1 / 2
  -- 4-family Clause-6 fillings directly from `Part6A3` (supplies M2's `sym_pair_fill_U` / `sym_pair_fill_sym`!):
  U_M_par_pair_fill : ∀ k l (b s : Bool),
    let f : C(ClosedD2, M) := swarmV5FinalUCore fb k b
    let g : C(ClosedD2, M) := if s then (MB_par l).core else (MA_par l).core
    let fMap : Euc 2 → M := if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k)
    let gMap : Euc 2 → M := if s then discCoreMap4D (MB_par l) else discCoreMap4D (MA_par l)
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} →
        {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))
  M_par_distinct_pair_fill : ∀ l₁ l₂ (s₁ s₂ : Bool), (l₁, s₁) ≠ (l₂, s₂) →
    let f : C(ClosedD2, M) := if s₁ then (MB_par l₁).core else (MA_par l₁).core
    let g : C(ClosedD2, M) := if s₂ then (MB_par l₂).core else (MA_par l₂).core
    let fMap : Euc 2 → M := if s₁ then discCoreMap4D (MB_par l₁) else discCoreMap4D (MA_par l₁)
    let gMap : Euc 2 → M := if s₂ then discCoreMap4D (MB_par l₂) else discCoreMap4D (MA_par l₂)
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} →
        {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))
  M_par_self_pair_fill : ∀ l (s : Bool),
    let f : C(ClosedD2, M) := if s then (MB_par l).core else (MA_par l).core
    let fMap : Euc 2 → M := if s then discCoreMap4D (MB_par l) else discCoreMap4D (MA_par l)
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
      (∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))
  -- Universal `ε`-parameterized symmetric contraction sphere family builder (`0 < ε ≤ 1/64`):
  build_sym : ∀ (ε : fb.B.S3.S.κ → ℝ), (∀ k, 0 < ε k) → (∀ k, ε k ≤ 1 / 64) →
    Nonempty (SwarmV5FinalSymSphereFamily fb C_par MA_par MB_par ηM_sym x_sym ε)

section FinalM1Derived

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

abbrev SwarmV5FinalM1Pre.closedEnvelope {fb : SwarmV5FinalBase η_fill P A}
    (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) : Set M :=
  Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing ∪
    (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2

abbrev SwarmV5FinalM1Pre.sym_q {fb : SwarmV5FinalBase η_fill P A}
    (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) : M :=
  (pre.C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0))

lemma SwarmV5FinalM1Pre.env_small {fb : SwarmV5FinalBase η_fill P A}
    (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) :
    HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      (pre.closedEnvelope k) :=
  hasControlDiameter_mono_radius
    (chainControlRadius_le_self (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) (by omega))
    (pre.env_small_doubleFine k)

lemma SwarmV5FinalM1Pre.U_cap_avoid_sym_q {fb : SwarmV5FinalBase η_fill P A}
    (pre : SwarmV5FinalM1Pre fb) (k l : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) :
    swarmV5FinalUCore fb k b x ≠ pre.sym_q l := by
  intro hEq
  have hmemU : pre.sym_q l ∈
      Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) := by
    refine ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
    cases b <;> exact hEq
  have hmem2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 2 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  exact Set.disjoint_left.mp (fb.U_avoid_whitney_in_chart k l b) hmemU
    ⟨⟨pre.x_sym l, pre.x_sym_hit l⟩, pre.C_par_ball2_sub_corner4 l ⟨_, hmem2, rfl⟩⟩

end FinalM1Derived

/-- **Final Strictly-Linear M2 Output (`SwarmV5FinalM2 fb pre`)**:
Combines all 22 `Part2A.SwarmW13M2PushedWhitney` fields + the 4 `sym`-framing clearances supplied
directly by `pre.build_sym` + `#65`'s exact 11 linear M2 fields (`hW'_env_small_fine`,
`hW'_band_self_avoid`, `hW'_bodyDisc_eq`, `cap_avoid_W'_dp`, `W'_avoid_U_segs`,
`W'_avoid_U_M_par_hits`, `sym_model_disj_own_caps`, `sym_transverse_U_caps`, `sym_transverse_sym`,
`sym_pair_fill_U`, `sym_pair_fill_sym`), directly feeding M3 (`SwarmV5TubedCapsPackage m2.S3'`)
with ZERO feedback loop! -/
structure SwarmV5FinalM2
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb) where
  ε_sym : fb.B.S3.S.κ → ℝ
  hε_pos : ∀ k, 0 < ε_sym k
  hε_le : ∀ k, ε_sym k ≤ 1 / 64
  hε_le_ηM : ∀ k, ε_sym k ≤ pre.ηM_sym k / 2
  sym : ∀ k, SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
    (ε_sym k) (pre.ηM_sym k)
  -- Framing clearances of `sym` (supplied directly by `pre.build_sym`):
  sym_framing_sub_env : ∀ k, Set.range (sym k).sphere.framing ⊆ pre.closedEnvelope k
  sym_avoid_bodyObs : ∀ k, Disjoint (Set.range (sym k).sphere.framing) fb.B.S3.pkg.bodyObstacle_v4
  sym_avoid_collar : ∀ k l,
    Disjoint (Set.range (sym k).sphere.framing) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  sym_avoid_outer_meridian : ∀ k l (b : Bool),
    Disjoint (Set.range (sym k).sphere.framing)
      (fb.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  -- Pushed Whitney discs `W'` (exact `Part2A` fields):
  W' : ∀ k, CInfFramedDisc (fb.B.S3.S.b_W k)
  hW'_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W' k).extMap (handleToEuc4 p)) ∘ (W' k).extMap) (handleToEuc4 p))
  hW'_band_eq : ∀ k (p : StandardHandle), fb.B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    (W' k).framing p = (fb.B.S3.S.whitney k).framing p
  hW'_band_core_clear : ∀ k (x : ClosedD2) (q : StandardHandle),
    ‖(x : Euc 2)‖ < fb.B.S3.bandStart k → fb.B.S3.bandStart k ≤ ‖(q.1 : Euc 2)‖ →
    (q.2 : Euc 2) ≠ 0 → (W' k).core x ≠ (fb.B.S3.S.whitney k).framing q
  hW'_dp_open : ∀ k (x y : ClosedD2), x ≠ y → (W' k).core x = (W' k).core y →
    (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  hW'_finite_dp : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (W' k).core p.1 = (W' k).core p.2}.Finite
  hW'_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (W' k).framing)
  hW'_lf : LocallyFinite fun k => Set.range (W' k).framing
  hW'_central_collar : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W' k).core x ∉ (fb.B.S3.S.outerCollar k).collarMap '' outerCollarClosedHalf
  hW'_foreign_collar : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' k).core) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  hW'_q_ev : ∀ k (x : ClosedD2), (fb.B.S3.S.whitney k).core x = fb.B.S3.pkg.q k →
    discCoreMap4D (W' k) =ᶠ[𝓝 x.1] discCoreMap4D (fb.B.S3.S.whitney k)
  hW'_own_bodyPunc : ∀ k (x : ClosedD2),
    (W' k).core x ∈ (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift k).punctureCap.disc.framing →
    (W' k).core x = (fb.B.S3.S.whitney k).core x
  hW'_foreign_bodyPunc : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' l).core)
      ((fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift k).punctureCap.disc.framing)
  hW'_transverse : ∀ (k l : fb.B.S3.S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (discCoreMap4D (W' k)) (discCoreMap4D (W' l)) x.1 y.1
  hW'_no_triple : ∀ (k l m : fb.B.S3.S.κ) (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (W' k).core x = (W' l).core y → (W' k).core x ≠ (W' m).core z
  hW'_outer_meridian_disj : ∀ k l (b : Bool),
    Disjoint (Set.range (W' l).core)
      (fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  sym_hit_unique : ∀ k, ∃ x : ClosedD2,
    (W' k).core x = pre.sym_q k ∧
    IsManifoldTransverseAt 4 (discCoreMap4D (W' k))
      (swarmV5SphereCoreAt (sym k).sphere symHitPole) x.1 0 ∧
    (∀ (u : SphereS2) (y : ClosedD2),
      (sym k).sphere.core u = (W' k).core y → u = symHitPole ∧ y = x)
  sym_off_diag : ∀ k l, k ≠ l →
    Disjoint (Set.range (sym k).sphere.framing) (Set.range (W' l).core)
  cap_whitney_transverse : ∀ k l (b : Bool) (x y : ClosedD2),
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k))
      (discCoreMap4D (W' l)) x.1 y.1
  -- `#65`'s exact 11 linear M2 fields (complete M3 handoff, zero feedback loop!):
  hW'_env_small_fine : ∀ l, HasControlDiameter r
    (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (W' l).framing ∪ pre.closedEnvelope l)
  hW'_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    (W' l).core x ∉
      (fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  hW'_bodyDisc_eq : ∀ l (x : ClosedD2),
    (fb.B.S3.S.whitney l).core x ∈ (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' swarmV5SealBodyModelDisc →
    (W' l).core x = (fb.B.S3.S.whitney l).core x
  cap_avoid_W'_dp : ∀ k b (x : ClosedD2) (l₁ l₂ : fb.B.S3.S.κ) (y₁ y₂ : ClosedD2),
    (l₁, y₁) ≠ (l₂, y₂) → (W' l₁).core y₁ = (W' l₂).core y₂ →
    swarmV5FinalUCore fb k b x ≠ (W' l₁).core y₁
  W'_avoid_U_segs : ∀ k l (b : Bool) (x : ClosedD2),
    x ∈ swarmV5FinalUSegSet fb k b → swarmV5FinalUCore fb k b x ∉ Set.range (W' l).core
  W'_avoid_U_M_par_hits : ∀ k l m (b s : Bool) (x u : ClosedD2),
    swarmV5FinalUCore fb k b x = (if s then (pre.MB_par m).core else (pre.MA_par m).core) u →
    swarmV5FinalUCore fb k b x ∉ Set.range (W' l).core
  sym_model_disj_own_caps : ∀ l (q q' : SphereS2) (w w' : ClosedD2),
    1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
    (symRadSqB q'.1 ≤ 1 / 128 ∨ symRadSqA q'.1 ≤ 1 / 128) →
    (sym l).sphere.framing (q, w) ≠ (sym l).sphere.framing (q', w')
  sym_transverse_U_caps : ∀ k l (b : Bool) (u : SphereS2) (x : ClosedD2),
    IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (sym k).sphere u)
      (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)) 0 x.1
  sym_transverse_sym : ∀ k l (u v : SphereS2), (k, u) ≠ (l, v) →
    IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (sym k).sphere u)
      (swarmV5SphereCoreAt (sym l).sphere v) 0 0
  sym_pair_fill_U : ∀ k l (b : Bool),
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
    let gMap : Euc 2 → M := if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
    ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient (swarmV5SphereCoreAt (sym k).sphere (inv p).1.1) gMap 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient (swarmV5SphereCoreAt (sym k).sphere p.1.1) gMap 0 p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2}, ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧ γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γS (swarmV5FinalBdyParam z)) else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D))
  sym_pair_fill_sym : ∀ k l,
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(SphereS2, M) := (sym l).sphere.core
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (sym k).sphere (inv p).1.1) (swarmV5SphereCoreAt (sym l).sphere (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (sym k).sphere p.1.1) (swarmV5SphereCoreAt (sym l).sphere p.1.2) 0 0))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧ γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧ γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γ1 (swarmV5FinalBdyParam z)) else g (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D))

/-- Canonical transported `SwarmW09Stage3Package` built from `m2 : SwarmV5FinalM2 fb pre` via
`swarmW13_transport_stage3Package_of_localPatches`. -/
def SwarmV5FinalM2.S3'
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) :
    SwarmW09Stage3Package η_fill P :=
  swarmW13_transport_stage3Package_of_localPatches fb.B m2.W'
    m2.hW'_bij m2.hW'_band_eq m2.hW'_band_core_clear m2.hW'_dp_open m2.hW'_finite_dp
    m2.hW'_small m2.hW'_lf m2.hW'_central_collar m2.hW'_foreign_collar
    m2.hW'_q_ev m2.hW'_own_bodyPunc m2.hW'_foreign_bodyPunc m2.hW'_transverse m2.hW'_no_triple

lemma SwarmV5FinalM2.cap_whitney_hit_lt_half
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k l : fb.B.S3.S.κ) (b : Bool) (x y : ClosedD2)
    (hHit : swarmV5FinalUCore fb k b x = (m2.W' l).core y) :
    ‖(x : Euc 2)‖ < 1 / 2 := by
  by_contra hge; push Not at hge
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hout : swarmV5FinalUCore fb k b x = fb.B.S3.pkg.rawMeridianFraming k b p0 := by
    cases b
    · exact fb.U.meridianA_tubed_outer_eq k p0 hge
    · exact fb.U.meridianB_tubed_outer_eq k p0 hge
  exact Set.disjoint_left.mp (m2.hW'_outer_meridian_disj k l b) ⟨y, hHit.symm.trans hout⟩ ⟨p0, hge, rfl⟩

lemma SwarmV5FinalM2.cap_whitney_hit_lt_band
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k l : fb.B.S3.S.κ) (b : Bool) (x y : ClosedD2)
    (hHit : swarmV5FinalUCore fb k b x = (m2.W' l).core y) :
    ‖(y : Euc 2)‖ < fb.B.S3.bandStart l := by
  by_contra hge; push Not at hge
  let p0 : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hband : (m2.W' l).core y = (fb.B.S3.S.whitney l).framing p0 := m2.hW'_band_eq l p0 hge
  have hmemU : (fb.B.S3.S.whitney l).framing p0 ∈
      Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) := by
    refine ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
    cases b <;> exact hHit.trans hband
  exact Set.disjoint_left.mp (fb.U_cap_avoid_whitney_band k l b) hmemU ⟨p0, hge, rfl⟩

/-- **Final Gateable Strictly-Linear M2 Hypothesis (`SwarmV5FinalM2Hyp`)**. -/
def SwarmV5FinalM2Hyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb),
    Nonempty (SwarmV5FinalM2 fb pre)

/-- **Final Gateable Strictly-Linear M3 Hypothesis (`SwarmV5FinalM3Hyp`)**. -/
def SwarmV5FinalM3Hyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre),
    Nonempty (SwarmV5TubedCapsPackage m2.S3')

end UnifiedFinalSpec

end Poincare4DModern.Core
