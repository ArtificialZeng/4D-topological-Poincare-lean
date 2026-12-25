import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B_ContractionAndCrossGeneric4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07_PieceCliffordAndMeridians4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 09C (Part 1) — Aligned Tubed-Caps Package, Canonical `v4_canon` Assembly, Dual-Sphere Balance Transfer, Stage-3 Whitney Sliding & Contraction Lift Adapter

Modular foundation for Frontier #2 (`P1AWhitneyCompletionHyp_v4_canon`) final tubed-caps assembly:

1. **Section 1 — Core-Aligned `SwarmW09CTubedCapsPackage` & `swarmW09C_assemble_v4_canon`**:
   Resolves the unaligned raw-meridian `.extMap` obstruction (where `a4BallClamp` keeps
   `(S3.pkg.lift k).meridian{A,B}.extMap` inside `(CC.chart k).chart.imgBall`, disjoint from
   `Set.range g.core`) without modifying peer-owned `09A`, by accepting aligned
   `meridianA_raw` / `meridianB_raw` matching `(S3.pkg.lift k).meridian{A,B}` on `.core` and
   `{1/2 ≤ ‖p.1‖}`, matching `SwarmW07PieceCliffordAndMeridians` verbatim.
   Provides direct canonical upgrade `swarmW09C_assemble_v4_canon` to
   `{Qv : P1APreparedStage3Output_v4 η_fill P // Qv.Q.S = S3.S ∧ SwarmCliffordModelLiftEq Qv}`
   and literal reduction `swarmW09C_p1aWhitneyCompletionHyp_v4_canon_of_aligned`.
2. **Section 2 — Core-Equality Transfer for Dual-Sphere Balance & Control-Radius Headroom**:
   Transfers `A.GG_ne_balanced` and `A.GG_self_balanced` from `Stage3CassonGeometricData` across
   `∀ i, (S.G' i).core = (A.G i).core`, proves signed-sum vanishing and finiteness/transversality,
   and records multi-link chain headroom from `p1aPreparedCassonRadius` to `stage4PieceRadius_A3`
   and `p1aRebasedOuterRadius`.
3. **Section 3 — `SwarmW09Stage3Package` Whitney Postcomposition & Dual-Disc Sliding**:
   Lifts any global `SmoothDiffeo4D M` fixing `stage3WhitneyObstacle P S3.S.F'`, all outer collars,
   and all closed-ball-4 corner charts pointwise to an upgraded `SwarmW09Stage3Package`, and wraps
   `09B`'s `swarmW09B_slide_stage3_whitney_into_dual_discs_preserving_crossGeneric` directly.
4. **Section 4 — Turnkey `SwarmLiftedContraction` Adapter**:
   Constructs the full contraction bundle (including `contraction_unique_hit` via `09B`'s
   `swarmW09B_contraction_unique_hit_of_stage3Package`, `contraction_clear`, `contraction_small`,
   and full `bij_fderiv` regularity) from any regular `M_B` matching the model collar on
   `{1/2 ≤ ‖p.1‖}` and avoiding all Whitney cores.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Core-Aligned `SwarmW09CTubedCapsPackage` & Master `v4_canon` Assembly -/

section AlignedTubedCapsAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- Core-aligned version of `SwarmW09TubedCapsPackage`: accepts aligned `meridianA_raw` /
`meridianB_raw` matching `(S3.pkg.lift k).meridian{A,B}` on `.core` (so `PreparedFramedPipeReplacement`
with `SmoothPipeTubingData` is directly realizable by Module `07B`/`07`!). Supports both empty
(`final{A,B}_len = 0`) and multi-step final contraction tubing chains, and direct Clause-6
`bodyObstacle_v4`-avoiding opposite-sign pairing witnesses (which also accept disjoint splits via
`swarmW09C_distinctPair_of_split` / `swarmW09C_selfPair_of_split`). -/
structure SwarmW09CTubedCapsPackage
    (S3 : SwarmW09Stage3Package η_fill P) where
  capA : ∀ k : S3.S.κ,
    SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisA
      ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
  capB : ∀ k : S3.S.κ,
    SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisB
      ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
  capA_int_disj_core : ∀ k,
    Disjoint ((capA k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (S3.pkg.lift k).model.toThickened.coreSurface
  capB_int_disj_core : ∀ k,
    Disjoint ((capB k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (S3.pkg.lift k).model.toThickened.coreSurface
  transverse_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
    ((S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (capA k).disc.framing ∪ Set.range (capB k).disc.framing)
  transverse_lf : LocallyFinite fun k =>
    (S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (capA k).disc.framing ∪ Set.range (capB k).disc.framing
  -- Aligned raw meridians matching `(S3.pkg.lift k).meridian{A,B}` on `.core`:
  meridianA_raw : ∀ k,
    CInfFramedDisc (preparedWeakenBoundary
      ((S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle S3.S))
  meridianB_raw : ∀ k,
    CInfFramedDisc (preparedWeakenBoundary
      ((S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle S3.S))
  meridianA_raw_core_eq : ∀ k, (meridianA_raw k).core = (S3.pkg.lift k).meridianA.core
  meridianB_raw_core_eq : ∀ k, (meridianB_raw k).core = (S3.pkg.lift k).meridianB.core
  -- Stage 1 tubing (`meridian{A,B}_raw` → `meridian{A,B}_tubed` into a `G'` pushoff):
  meridianA_tubed : ∀ k,
    CInfFramedDisc (preparedWeakenBoundary
      ((S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle S3.S))
  meridianB_tubed : ∀ k,
    CInfFramedDisc (preparedWeakenBoundary
      ((S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle S3.S))
  meridianA_dual_tube : ∀ k,
    ∃ (off : ClosedD2) (g : CInfFramedSphere M K), off.1 ≠ 0 ∧
      Set.range g.core =
        Set.range ((S3.S.G' (S3.S.whitneyPair k).secondDisc).parallelPushoff off) ∧
      PreparedFramedPipeReplacement (meridianA_raw k) (meridianA_tubed k) g
  meridianB_dual_tube : ∀ k,
    ∃ (off : ClosedD2) (g : CInfFramedSphere M K), off.1 ≠ 0 ∧
      Set.range g.core =
        Set.range ((S3.S.G' (S3.S.whitneyPair k).firstDisc).parallelPushoff off) ∧
      PreparedFramedPipeReplacement (meridianB_raw k) (meridianB_tubed k) g
  meridianA_tubed_clear : ∀ k,
    Disjoint (Set.range (meridianA_tubed k).framing) (stage3WhitneyObstacle P S3.S.F')
  meridianB_tubed_clear : ∀ k,
    Disjoint (Set.range (meridianB_tubed k).framing) (stage3WhitneyObstacle P S3.S.F')
  -- Contracted parallel sphere for each corner:
  contraction : S3.S.κ → CInfFramedSphere M K
  contraction_side : S3.S.κ → Bool
  contraction_offset : S3.S.κ → Bool → ClosedD2
  contraction_offset_distinct : ∀ k, contraction_offset k true ≠ contraction_offset k false
  contraction_cap_param : S3.S.κ → Bool → C(ClosedD2, SphereS2)
  contraction_param_embedding : ∀ k s, IsEmbedding (contraction_cap_param k s)
  contraction_param_disjoint : ∀ k,
    Disjoint (Set.range (contraction_cap_param k true)) (Set.range (contraction_cap_param k false))
  contraction_cap_agrees : ∀ k s x,
    (contraction k).core (contraction_cap_param k s x) =
      (if contraction_side k then (meridianB_tubed k).framing else (meridianA_tubed k).framing)
        (x, contraction_offset k s)
  contraction_neck : S3.S.κ → Set SphereS2
  contraction_neck_annulus : ∀ k,
    Nonempty (contraction_neck k ≃ₜ (Set.Icc (0 : ℝ) 1 × BoundaryS1))
  contraction_param_cover : ∀ k,
    contraction_neck k ∪ Set.range (contraction_cap_param k true) ∪
      Set.range (contraction_cap_param k false) = Set.univ
  contraction_neck_in_body : ∀ k,
    (contraction k).core '' contraction_neck k ⊆
      (S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (S3.pkg.lift k).punctureCap.disc.framing
  contraction_clear : ∀ k,
    Disjoint (Set.range (contraction k).framing) (stage3WhitneyObstacle P S3.S.F')
  contraction_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
    (Set.range (contraction k).framing)
  contraction_unique_hit : ∀ k, ∃ (x : ClosedD2) (u : SphereS2),
    (S3.S.whitney k).core x = (contraction k).core u ∧
    IsManifoldTransverseAt 4 (discCoreMap4D (S3.S.whitney k))
      (fun v : Euc 2 => (contraction k).extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0))
      x.1 0 ∧
    ∀ l y v, (S3.S.whitney l).core y = (contraction k).core v → l = k ∧ y = x ∧ v = u
  -- Stage 2 tubing (`meridian{A,B}_tubed` → final `capA`/`capB`):
  finalA_tubing : ∀ k,
    ∃ (n : ℕ) (D : ℕ → CInfFramedDisc (preparedWeakenBoundary
        ((S3.pkg.lift k).model.toThickened.basisA
          ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
        (swarmW05_K_subset_obstacle S3.S))),
      D 0 = meridianA_tubed k ∧
      (D n).framing = (capA k).disc.framing ∧
      ∀ m < n, ∃ (l : S3.S.κ) (off : ClosedD2) (g : CInfFramedSphere M K),
        off.1 ≠ 0 ∧
        Set.range g.core = Set.range ((contraction l).parallelPushoff off) ∧
        PreparedFramedPipeReplacement (D m) (D (m + 1)) g
  finalB_tubing : ∀ k,
    ∃ (n : ℕ) (D : ℕ → CInfFramedDisc (preparedWeakenBoundary
        ((S3.pkg.lift k).model.toThickened.basisB
          ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
        (swarmW05_K_subset_obstacle S3.S))),
      D 0 = meridianB_tubed k ∧
      (D n).framing = (capB k).disc.framing ∧
      ∀ m < n, ∃ (l : S3.S.κ) (off : ClosedD2) (g : CInfFramedSphere M K),
        off.1 ≠ 0 ∧
        Set.range g.core = Set.range ((contraction l).parallelPushoff off) ∧
        PreparedFramedPipeReplacement (D m) (D (m + 1)) g
  -- Final cap outer-collar preservation & added-set clearances (Method (a)):
  capA_outer_eq : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (capA k).disc.framing p = (S3.pkg.lift k).meridianA.framing p
  capB_outer_eq : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (capB k).disc.framing p = (S3.pkg.lift k).meridianB.framing p
  added : S3.S.κ → Bool → Set M
  cap_cases : ∀ k (b : Bool) (p : StandardHandle),
    (if b then (capB k).disc.framing else (capA k).disc.framing) p =
      S3.pkg.rawMeridianFraming k b p ∨
    (if b then (capB k).disc.framing else (capA k).disc.framing) p ∈ added k b
  added_foreign_body : ∀ k l, k ≠ l → ∀ b,
    Disjoint (added k b) (S3.pkg.lift l).model.toThickened.thickening
  added_puncture : ∀ k l b,
    Disjoint (added k b) (Set.range (S3.pkg.lift l).punctureCap.disc.framing)
  added_outer_meridian : ∀ k l b b',
    Disjoint (added k b)
      (S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  -- Whitney & outer-collar clearances:
  capA_whitney_clear : ∀ k,
    Disjoint (Set.range (capA k).disc.framing) (⋃ l, Set.range (S3.S.whitney l).core)
  capB_whitney_clear : ∀ k,
    Disjoint (Set.range (capB k).disc.framing) (⋃ l, Set.range (S3.S.whitney l).core)
  capA_collar_clear : ∀ k l,
    Disjoint (Set.range (capA k).disc.framing) (Set.range (S3.S.outerCollar l).collarMap)
  capB_collar_clear : ∀ k l,
    Disjoint (Set.range (capB k).disc.framing) (Set.range (S3.S.outerCollar l).collarMap)
  -- Transversality & Clause-6 `bodyObstacle_v4`-avoiding opposite-sign pairings:
  cap_transverse : ∀ k l (b b' : Bool) (x y : ClosedD2),
    (k, b, x) ≠ (l, b', y) →
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (capB k).disc else discCoreMap4D (capA k).disc)
      (if b' then discCoreMap4D (capB l).disc else discCoreMap4D (capA l).disc) x.1 y.1
  distinct_pair_fill : ∀ k l (b b' : Bool), (k, b) ≠ (l, b') →
    let f : C(ClosedD2, M) := if b then (capB k).disc.core else (capA k).disc.core
    let g : C(ClosedD2, M) := if b' then (capB l).disc.core else (capA l).disc.core
    let fMap : Euc 2 → M := if b then discCoreMap4D (capB k).disc else discCoreMap4D (capA k).disc
    let gMap : Euc 2 → M := if b' then discCoreMap4D (capB l).disc else discCoreMap4D (capA l).disc
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} →
        {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))
  self_pair_fill : ∀ k (b : Bool),
    let f : C(ClosedD2, M) := if b then (capB k).disc.core else (capA k).disc.core
    let fMap : Euc 2 → M := if b then discCoreMap4D (capB k).disc else discCoreMap4D (capA k).disc
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
      (∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))

omit [SecondCountableTopology M] in
private lemma swarmW09C_fin_eq_zero_cast {g : ℕ} (hg : g = 1) (i : Fin g) :
    i = (0 : Fin 1).cast hg.symm := by
  ext; simp only [Fin.val_cast, Fin.val_zero]; omega

private def swarmW09CCastCapA {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisA i)) : SmoothCap4D (body.basisA i') :=
  h ▸ C

private def swarmW09CCastCapB {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisB i)) : SmoothCap4D (body.basisB i') :=
  h ▸ C

omit [SecondCountableTopology M] in
private lemma swarmW09CCastCapA_framing {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisA i)) :
    (swarmW09CCastCapA h C).disc.framing = C.disc.framing := by
  subst h; rfl

omit [SecondCountableTopology M] in
private lemma swarmW09CCastCapB_framing {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisB i)) :
    (swarmW09CCastCapB h C).disc.framing = C.disc.framing := by
  subst h; rfl

omit [SecondCountableTopology M] in
private lemma swarmW09CCastCapA_extMap {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisA i)) :
    (swarmW09CCastCapA h C).disc.extMap = C.disc.extMap := by
  subst h; rfl

omit [SecondCountableTopology M] in
private lemma swarmW09CCastCapB_extMap {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisB i)) :
    (swarmW09CCastCapB h C).disc.extMap = C.disc.extMap := by
  subst h; rfl

private def swarmW09CCastDiscA {Obs K' : Set M} {hK : K' ⊆ Obs} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (D : CInfFramedDisc (preparedWeakenBoundary (body.basisA i) hK)) :
    CInfFramedDisc (preparedWeakenBoundary (body.basisA i') hK) :=
  h ▸ D

private def swarmW09CCastDiscB {Obs K' : Set M} {hK : K' ⊆ Obs} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (D : CInfFramedDisc (preparedWeakenBoundary (body.basisB i) hK)) :
    CInfFramedDisc (preparedWeakenBoundary (body.basisB i') hK) :=
  h ▸ D

omit [SecondCountableTopology M] in
private lemma swarmW09CCastDiscA_framing {Obs K' : Set M} {hK : K' ⊆ Obs}
    {b : FramedDiskBoundary M Obs} {body : ThickenedSurface4D b} {i i' : Fin body.genus}
    (h : i = i') (D : CInfFramedDisc (preparedWeakenBoundary (body.basisA i) hK)) :
    (swarmW09CCastDiscA h D).framing = D.framing := by
  subst h; rfl

omit [SecondCountableTopology M] in
private lemma swarmW09CCastDiscB_framing {Obs K' : Set M} {hK : K' ⊆ Obs}
    {b : FramedDiskBoundary M Obs} {body : ThickenedSurface4D b} {i i' : Fin body.genus}
    (h : i = i') (D : CInfFramedDisc (preparedWeakenBoundary (body.basisB i) hK)) :
    (swarmW09CCastDiscB h D).framing = D.framing := by
  subst h; rfl

omit [SecondCountableTopology M] in
private lemma swarmW09CCastDiscA_prepared {Obs K' : Set M} {hK : K' ⊆ Obs}
    {b : FramedDiskBoundary M Obs} {body : ThickenedSurface4D b} {i i' : Fin body.genus}
    (h : i = i') {D D' : CInfFramedDisc (preparedWeakenBoundary (body.basisA i) hK)}
    {g : CInfFramedSphere M K'} (hp : PreparedFramedPipeReplacement D D' g) :
    PreparedFramedPipeReplacement (swarmW09CCastDiscA h D) (swarmW09CCastDiscA h D') g := by
  subst h; exact hp

omit [SecondCountableTopology M] in
private lemma swarmW09CCastDiscB_prepared {Obs K' : Set M} {hK : K' ⊆ Obs}
    {b : FramedDiskBoundary M Obs} {body : ThickenedSurface4D b} {i i' : Fin body.genus}
    (h : i = i') {D D' : CInfFramedDisc (preparedWeakenBoundary (body.basisB i) hK)}
    {g : CInfFramedSphere M K'} (hp : PreparedFramedPipeReplacement D D' g) :
    PreparedFramedPipeReplacement (swarmW09CCastDiscB h D) (swarmW09CCastDiscB h D') g := by
  subst h; exact hp

omit [SecondCountableTopology M] in
/-- Transfer `IsManifoldTransverseAt 4` across two framed discs with identical `.core` at an
interior point `x.1 ∈ OpenD2`. -/
lemma swarmW09C_disc_transverse_of_core_eq
    {K' : Set M} {b₁ b₂ : FramedDiskBoundary M K'}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (hcore : D₁.core = D₂.core) {β : Euc 2 → M} {x : ClosedD2} {y : Euc 2}
    (hx_open : x.1 ∈ OpenD2)
    (htr : IsManifoldTransverseAt 4 (discCoreMap4D D₂) β x.1 y) :
    IsManifoldTransverseAt 4 (discCoreMap4D D₁) β x.1 y := by
  have hev : discCoreMap4D D₁ =ᶠ[𝓝 x.1] discCoreMap4D D₂ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_open] with u hu
    have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu
    rw [discCoreMap4D_eq_core D₁ ⟨u, hu_cl⟩, discCoreMap4D_eq_core D₂ ⟨u, hu_cl⟩, hcore]
  intro hEq
  have hEq2 : discCoreMap4D D₂ x.1 = β y := hev.self_of_nhds.symm.trans hEq
  let e := chartAt Euc4 (discCoreMap4D D₁ x.1)
  have hpt : discCoreMap4D D₁ x.1 = discCoreMap4D D₂ x.1 := hev.self_of_nhds
  change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D D₁) x.1).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ β) y).toLinearMap = ⊤
  rw [(hev.fun_comp e).fderiv_eq]
  simpa only [e, hpt] using htr hEq2

/-- Any point where `(pkg.lift k).meridianA.core` or `.meridianB.core` hits `S.F'` lies in `OpenD2`
(in fact equals `0`!). -/
private lemma swarmW09C_meridian_hit_eq_zero
    {S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)} {cornerSide : S.κ → Bool}
    (pkg : SwarmW07CliffordPackage S cornerSide) (k : S.κ) (b : Bool)
    {i : ι} {x y : ClosedD2}
    (hHit : (if b then (pkg.lift k).meridianB.core else (pkg.lift k).meridianA.core) x =
      (S.F' i).core y) :
    x.1 = 0 := by
  by_contra hne
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hobs : (if b then (pkg.lift k).meridianB.framing else (pkg.lift k).meridianA.framing) p0 ∈
      stage3WhitneyObstacle P S.F' := by
    cases b
    · exact hHit ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, y, rfl⟩)
    · exact hHit ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, y, rfl⟩)
  cases b
  · have hEq : (pkg.lift k).meridianA.framing p0 =
        (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianA.framing p0) := by
      rw [pkg.lift_eq_canonical k]; rfl
    rw [ite_eq_right Bool.false_ne_true, hEq] at hobs
    have hcl4 : swarmModelMeridianA.framing p0 ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianA_framing_subset_ball2 ⟨p0, rfl⟩))
    exact hne ((swarmModelMeridianA_framing_mem_planes_iff p0).mp (pkg.CC.clean k _ hcl4 hobs))
  · have hEq : (pkg.lift k).meridianB.framing p0 =
        (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianB.framing p0) := by
      rw [pkg.lift_eq_canonical k]; rfl
    rw [ite_eq_left rfl, hEq] at hobs
    have hcl4 : swarmModelMeridianB.framing p0 ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p0, rfl⟩))
    exact hne ((swarmModelMeridianB_framing_mem_planes_iff p0).mp (pkg.CC.clean k _ hcl4 hobs))

/-- Helper: builds `SwarmW09CTubedCapsPackage.distinct_pair_fill` from an `O_ext`- & chart-avoiding
`G'–G'` involution on `A` and a `bodyObstacle_v4`-avoiding homotopy involution on `B`. -/
theorem swarmW09C_distinctPair_of_split
    (S3 : SwarmW09Stage3Package η_fill P)
    {f g : C(ClosedD2, M)} {fMap gMap : Euc 2 → M}
    (A B : Set {p : ClosedD2 × ClosedD2 | f p.1 = g p.2})
    (hDisj : Disjoint A B) (hCov : A ∪ B = Set.univ)
    (invA : A → A) (hinvA : Function.Involutive invA) (hnofixA : ∀ a : A, invA a ≠ a)
    (hoppA : ∀ a : A,
      decide (0 < manifoldTransverseSign4D P.orient fMap gMap (invA a).1.1.1.1 (invA a).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap a.1.1.1.1 a.1.1.2.1)))
    (hFillA : ∀ a : A, ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop f g a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2 (invA a).1.2 z) ∧
      Disjoint (Set.range D) S3.S.obstacleWExt ∧
      (∀ m : S3.S.κ, Disjoint (S3.pkg.CC.chart m).chart.imgBall (Set.range D)) ∧
      HasControlDiameter r η_fill (Set.range D))
    (invB : B → B) (hinvB : Function.Involutive invB) (hnofixB : ∀ c : B, invB c ≠ c)
    (hoppB : ∀ c : B,
      decide (0 < manifoldTransverseSign4D P.orient fMap gMap (invB c).1.1.1.1 (invB c).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap c.1.1.1.1 c.1.1.2.1)))
    (hDataB : ∀ c : B, Nonempty (SwarmW09BParallelHomotopyData r η_fill S3.pkg.bodyObstacle_v4
      f g c.1.1.1 (invB c).1.1.1 c.1.1.2 (invB c).1.1.2)) :
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} →
        {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  refine swarmW09_compose_disjoint_involution
    (fun p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} =>
      decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))
    (fun p q => ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop f g p.1.1 q.1.1 p.1.2 q.1.2 p.2 q.2 z) ∧
      Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range D))
    A B hDisj hCov invA hinvA hnofixA hoppA ?_ invB hinvB hnofixB hoppB ?_
  · intro a
    obtain ⟨D, hDbdy, hDOext, hDChart, hDsmall⟩ := hFillA a
    refine ⟨D, hDbdy, ?_, hDsmall⟩
    unfold SwarmW07CliffordPackage.bodyObstacle_v4
    rw [disjoint_union_right, disjoint_iUnion_right]
    exact ⟨hDOext, fun m => ((hDChart m).mono_left (S3.pkg.body_and_puncture_subset_imgBall m)).symm⟩
  · intro c
    obtain ⟨H, hTop, hBot, hLeft, hRight, hAvoid, hSmall⟩ := (hDataB c).some.toSegHomotopy
    obtain ⟨D, hDbdy, hDsub⟩ := swarmW08_fillingDisc_of_segHomotopy f g
      c.1.1.1 (invB c).1.1.1 c.1.1.2 (invB c).1.1.2 c.1.2 (invB c).1.2 H hTop hBot hLeft hRight
    exact ⟨D, hDbdy, hAvoid.mono_left hDsub, hSmall.mono hDsub⟩

/-- Helper: builds `SwarmW09CTubedCapsPackage.self_pair_fill` from an `O_ext`- & chart-avoiding
`G'–G'` involution on `A` and a `bodyObstacle_v4`-avoiding homotopy involution on `B`. -/
theorem swarmW09C_selfPair_of_split
    (S3 : SwarmW09Stage3Package η_fill P)
    {f : C(ClosedD2, M)} {fMap : Euc 2 → M}
    (A B : Set {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2})
    (hDisj : Disjoint A B) (hCov : A ∪ B = Set.univ)
    (invA : A → A) (hinvA : Function.Involutive invA) (hnofixA : ∀ a : A, invA a ≠ a)
    (hoppA : ∀ a : A,
      decide (0 < manifoldTransverseSign4D P.orient fMap fMap (invA a).1.1.1.1 (invA a).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap a.1.1.1.1 a.1.1.2.1)))
    (hFillA : ∀ a : A, ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop f f a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2.2 (invA a).1.2.2 z) ∧
      Disjoint (Set.range D) S3.S.obstacleWExt ∧
      (∀ m : S3.S.κ, Disjoint (S3.pkg.CC.chart m).chart.imgBall (Set.range D)) ∧
      HasControlDiameter r η_fill (Set.range D))
    (invB : B → B) (hinvB : Function.Involutive invB) (hnofixB : ∀ c : B, invB c ≠ c)
    (hoppB : ∀ c : B,
      decide (0 < manifoldTransverseSign4D P.orient fMap fMap (invB c).1.1.1.1 (invB c).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap c.1.1.1.1 c.1.1.2.1)))
    (hDataB : ∀ c : B, Nonempty (SwarmW09BParallelHomotopyData r η_fill S3.pkg.bodyObstacle_v4
      f f c.1.1.1 (invB c).1.1.1 c.1.1.2 (invB c).1.1.2)) :
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
      (∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  refine swarmW09_compose_disjoint_involution
    (fun p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} =>
      decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))
    (fun p q => ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop f f p.1.1 q.1.1 p.1.2 q.1.2 p.2.2 q.2.2 z) ∧
      Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range D))
    A B hDisj hCov invA hinvA hnofixA hoppA ?_ invB hinvB hnofixB hoppB ?_
  · intro a
    obtain ⟨D, hDbdy, hDOext, hDChart, hDsmall⟩ := hFillA a
    refine ⟨D, hDbdy, ?_, hDsmall⟩
    unfold SwarmW07CliffordPackage.bodyObstacle_v4
    rw [disjoint_union_right, disjoint_iUnion_right]
    exact ⟨hDOext, fun m => ((hDChart m).mono_left (S3.pkg.body_and_puncture_subset_imgBall m)).symm⟩
  · intro c
    obtain ⟨H, hTop, hBot, hLeft, hRight, hAvoid, hSmall⟩ := (hDataB c).some.toSegHomotopy
    obtain ⟨D, hDbdy, hDsub⟩ := swarmW08_fillingDisc_of_segHomotopy f f
      c.1.1.1 (invB c).1.1.1 c.1.1.2 (invB c).1.1.2 c.1.2.2 (invB c).1.2.2 H hTop hBot hLeft hRight
    exact ⟨D, hDbdy, hAvoid.mono_left hDsub, hSmall.mono hDsub⟩

set_option maxHeartbeats 1600000 in
/-- **Master Core-Aligned Canonical Assembly**: converts any `(S3 : SwarmW09Stage3Package η_fill P)`
and `(Caps : SwarmW09CTubedCapsPackage S3)` directly into literal `P1APreparedStage3Output_v4`
with `Qv.Q.S = S3.S` and `SwarmCliffordModelLiftEq Qv`. -/
def swarmW09C_assemble_v4_canon
    (S3 : SwarmW09Stage3Package η_fill P)
    (Caps : SwarmW09CTubedCapsPackage S3) :
    {Qv : P1APreparedStage3Output_v4 η_fill P // Qv.Q.S = S3.S ∧ SwarmCliffordModelLiftEq Qv} := by
  classical
  let surf (k : S3.S.κ) : EmbeddedCappedSurface4D (S3.pkg.lift k).b_Sigma := {
    body := (S3.pkg.lift k).model.toThickened
    capA := fun i =>
      (swarmW09CCastCapA (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm
        (Caps.capA k)).disc
    capB := fun i =>
      (swarmW09CCastCapB (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm
        (Caps.capB k)).disc
    capA_int_disjoint_core := fun i => by
      have h := swarmW09CCastCapA_framing
        (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capA k)
      have hc : (swarmW09CCastCapA (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm
          (Caps.capA k)).disc.core = (Caps.capA k).disc.core := by
        ext x; exact congrArg (fun f : C(StandardHandle, M) => f (x, ⟨0, mem_closedBall_self zero_le_one⟩)) h
      rw [hc]; exact Caps.capA_int_disj_core k
    capB_int_disjoint_core := fun i => by
      have h := swarmW09CCastCapB_framing
        (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capB k)
      have hc : (swarmW09CCastCapB (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm
          (Caps.capB k)).disc.core = (Caps.capB k).disc.core := by
        ext x; exact congrArg (fun f : C(StandardHandle, M) => f (x, ⟨0, mem_closedBall_self zero_le_one⟩)) h
      rw [hc]; exact Caps.capB_int_disj_core k }
  have hSurf_carrier (k : S3.S.κ) :
      (surf k).carrier =
        (S3.pkg.lift k).model.toThickened.thickening ∪
          Set.range (Caps.capA k).disc.framing ∪ Set.range (Caps.capB k).disc.framing := by
    unfold EmbeddedCappedSurface4D.carrier
    have hA : (⋃ i : Fin (S3.pkg.lift k).model.toThickened.genus, Set.range ((surf k).capA i).framing) =
        Set.range (Caps.capA k).disc.framing := by
      ext y; simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hy⟩; rwa [swarmW09CCastCapA_framing] at hy
      · intro hy; refine ⟨(0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm, ?_⟩
        rwa [swarmW09CCastCapA_framing]
    have hB : (⋃ i : Fin (S3.pkg.lift k).model.toThickened.genus, Set.range ((surf k).capB i).framing) =
        Set.range (Caps.capB k).disc.framing := by
      ext y; simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hy⟩; rwa [swarmW09CCastCapB_framing] at hy
      · intro hy; refine ⟨(0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm, ?_⟩
        rwa [swarmW09CCastCapB_framing]
    change (S3.pkg.lift k).model.toThickened.thickening ∪
      (⋃ i, Set.range ((surf k).capA i).framing) ∪ (⋃ i, Set.range ((surf k).capB i).framing) = _
    rw [hA, hB]
  let idxBool {k : S3.S.κ} : PreparedCapIndex (surf k) → Bool
    | Sum.inl _ => false
    | Sum.inr _ => true
  have hIdxBool_inj : ∀ {k : S3.S.κ} {j₁ j₂ : PreparedCapIndex (surf k)},
      idxBool j₁ = idxBool j₂ → j₁ = j₂ := by
    intro k j₁ j₂ h
    rcases j₁ with i₁ | i₁ <;> rcases j₂ with i₂ | i₂
    · exact congrArg Sum.inl ((swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i₁).trans
        (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i₂).symm)
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · exact congrArg Sum.inr ((swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i₁).trans
        (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i₂).symm)
  let capFramingBool (k : S3.S.κ) : Bool → C(StandardHandle, M)
    | false => (Caps.capA k).disc.framing
    | true => (Caps.capB k).disc.framing
  have hCapFraming_eq_bool (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      preparedCapFraming (surf k) j = capFramingBool k (idxBool j) := by
    rcases j with i | i
    · exact swarmW09CCastCapA_framing _ _
    · exact swarmW09CCastCapB_framing _ _
  have hCapCore_eq_if (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      preparedCapCore (surf k) j =
        (if idxBool j then (Caps.capB k).disc.core else (Caps.capA k).disc.core) := by
    ext x
    have hF := congrArg (fun f : C(StandardHandle, M) => f (x, ⟨0, mem_closedBall_self zero_le_one⟩))
      (hCapFraming_eq_bool k j)
    rcases j with i | i <;> exact hF
  obtain ⟨hPuncCollar, hPuncForeign, hCapForeignBody, hCapPunc, hBodyForW, hBodyOwnW, hCapBCollar, hCapCentral⟩ :=
    swarmW09_clearances_and_central_of_cliffordPackage S3.pkg capFramingBool Caps.added
      (fun k b p hp => by cases b; exact Caps.capA_outer_eq k p hp; exact Caps.capB_outer_eq k p hp)
      (fun k b p => by cases b; exact Caps.cap_cases k false p; exact Caps.cap_cases k true p)
      Caps.added_foreign_body Caps.added_puncture Caps.added_outer_meridian
  let capSmooth (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      SmoothCap4D (preparedCapBoundary (surf k) j) :=
    match j with
    | Sum.inl i => swarmW09CCastCapA (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capA k)
    | Sum.inr i => swarmW09CCastCapB (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capB k)
  have hCapSmooth_eq (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      (capSmooth k j).disc.framing = preparedCapFraming (surf k) j := by
    cases j <;> rfl
  have hCapSmooth_discCoreMap (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      discCoreMap4D (capSmooth k j).disc =
        (if idxBool j then discCoreMap4D (Caps.capB k).disc else discCoreMap4D (Caps.capA k).disc) := by
    ext u
    rcases j with i | i
    · change (swarmW09CCastCapA _ (Caps.capA k)).disc.extMap (euc2ProdToEuc4 (u, 0)) = _
      rw [swarmW09CCastCapA_extMap]; rfl
    · change (swarmW09CCastCapB _ (Caps.capB k)).disc.extMap (euc2ProdToEuc4 (u, 0)) = _
      rw [swarmW09CCastCapB_extMap]; rfl
  have hCapTrans : ∀ k l (j : PreparedCapIndex (surf k)) (j' : PreparedCapIndex (surf l))
      (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : S3.S.κ, PreparedCapIndex (surf k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1 := by
    intro k l j j' x y hne
    rw [hCapSmooth_discCoreMap k j, hCapSmooth_discCoreMap l j']
    refine Caps.cap_transverse k l (idxBool j) (idxBool j') x y fun h => hne ?_
    have hkl : k = l := congrArg Prod.fst h
    subst hkl
    have hbb : idxBool j = idxBool j' := congrArg (fun t => t.2.1) h
    have hxy : x = y := congrArg (fun t => t.2.2) h
    rw [hIdxBool_inj hbb, hxy]
  have hDistinctPair_raw : ∀ k l (j : PreparedCapIndex (surf k)) (j' : PreparedCapIndex (surf l)),
      (⟨k, j⟩ : Σ k : S3.S.κ, PreparedCapIndex (surf k)) ≠ ⟨l, j'⟩ →
      ∃ inv : {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2} →
          {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2},
          ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (surf k) j) (preparedCapCore (surf l) j')
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
          Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D)) := by
    intro k l j j' hne
    have hneB : (k, idxBool j) ≠ (l, idxBool j') := fun h => hne (by
      have hkl : k = l := congrArg Prod.fst h; subst hkl
      exact congrArg (Sigma.mk k) (hIdxBool_inj (congrArg Prod.snd h)))
    have hRes := Caps.distinct_pair_fill k l (idxBool j) (idxBool j') hneB
    rw [hCapSmooth_discCoreMap k j, hCapSmooth_discCoreMap l j']
    have hC1 := hCapCore_eq_if k j
    have hC2 := hCapCore_eq_if l j'
    revert hC2 hC1
    generalize preparedCapCore (surf k) j = f'
    generalize preparedCapCore (surf l) j' = g'
    rintro rfl rfl
    exact hRes
  have hSelfPair_raw : ∀ k (j : PreparedCapIndex (surf k)),
      ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ preparedCapCore (surf k) j p.1 = preparedCapCore (surf k) j p.2} →
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ preparedCapCore (surf k) j p.1 = preparedCapCore (surf k) j p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1))) ∧
        (∀ p, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (surf k) j) (preparedCapCore (surf k) j)
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
          Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D)) := by
    intro k j
    have hRes := Caps.self_pair_fill k (idxBool j)
    rw [hCapSmooth_discCoreMap k j]
    have hC1 := hCapCore_eq_if k j
    revert hC1
    generalize preparedCapCore (surf k) j = f'
    rintro rfl
    exact hRes
  have hCapCore_sub_carr (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      Set.range (preparedCapCore (surf k) j) ⊆ (surf k).carrier := by
    rcases j with i | i
    · exact ((surf k).capA i).range_core_subset.trans
        ((subset_iUnion (fun a => Set.range ((surf k).capA a).framing) i).trans
          (subset_union_right.trans subset_union_left))
    · exact ((surf k).capB i).range_core_subset.trans
        ((subset_iUnion (fun a => Set.range ((surf k).capB a).framing) i).trans subset_union_right)
  have hSurf_small (k : S3.S.κ) : HasControlDiameter r (stage4PieceRadius_A3 η_fill) (surf k).carrier := by
    rw [hSurf_carrier k]; exact Caps.transverse_small k
  have hSurf_lf : LocallyFinite (fun k => (surf k).carrier) := by
    have hEq : (fun k => (surf k).carrier) = fun k =>
        (S3.pkg.lift k).model.toThickened.thickening ∪
          Set.range (Caps.capA k).disc.framing ∪ Set.range (Caps.capB k).disc.framing :=
      funext hSurf_carrier
    rw [hEq]; exact Caps.transverse_lf
  have hSurf_full_collar (k l : S3.S.κ) :
      Disjoint (surf k).carrier (Set.range (S3.S.outerCollar l).collarMap) := by
    rw [hSurf_carrier k]
    exact ((S3.pkg.body_collar_clear k l).union_left (Caps.capA_collar_clear k l)).union_left
      (Caps.capB_collar_clear k l)
  have hFin_distinct : ∀ k l (j : PreparedCapIndex (surf k)) (j' : PreparedCapIndex (surf l)),
      (⟨k, j⟩ : Σ k : S3.S.κ, PreparedCapIndex (surf k)) ≠ ⟨l, j'⟩ →
      {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2}.Finite := by
    intro k l j j' hne
    have hfin : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
        discCoreMap4D (capSmooth k j).disc p.1 = discCoreMap4D (capSmooth l j').disc p.2}.Finite :=
      finite_manifold_transverse_intersections (by norm_num)
        (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
        (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
        (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
        (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
        (fun x hx y hy => hCapTrans k l j j' ⟨x, hx⟩ ⟨y, hy⟩ fun h => hne (congrArg
          (fun z : Σ m : S3.S.κ, PreparedCapIndex (surf m) × ClosedD2 =>
            (⟨z.1, z.2.1⟩ : Σ m : S3.S.κ, PreparedCapIndex (surf m))) h))
    let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
    have hf : Function.Injective f := fun p q hpq =>
      Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))
    refine (hfin.preimage hf.injOn).subset ?_
    rintro ⟨x, y⟩ hEq
    refine ⟨x.2, y.2, ?_⟩
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    have h1 : (capSmooth k j).disc.core x = preparedCapCore (surf k) j x := by cases j <;> rfl
    have h2 : (capSmooth l j').disc.core y = preparedCapCore (surf l) j' y := by cases j' <;> rfl
    rw [h1, h2]; exact hEq
  have hFin_self : ∀ k (j : PreparedCapIndex (surf k)),
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        preparedCapCore (surf k) j p.1 = preparedCapCore (surf k) j p.2}.Finite := by
    intro k j
    have hself_fin : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧
        discCoreMap4D (capSmooth k j).disc p.1 = discCoreMap4D (capSmooth k j).disc p.2}.Finite := by
      have hloc : ∀ x ∈ ClosedD2, ∃ U ∈ 𝓝 x, Set.InjOn (discCoreMap4D (capSmooth k j).disc) U := by
        intro x hx
        let p0 : StandardHandle := (⟨x, hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        let f := (capSmooth k j).disc.extMap
        let z0 := handleToEuc4 p0
        let e := chartAt Euc4 (f z0)
        have he_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (f z0) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 (f z0)))
        have hg_cd : ContDiffAt ℝ ∞ (e ∘ f) z0 :=
          contMDiffAt_iff_contDiffAt.mp (he_cd.comp z0 ((capSmooth k j).disc.contMDiff_extMap z0))
        let L : Euc4 ≃L[ℝ] Euc4 :=
          (LinearEquiv.ofBijective (fderiv ℝ (e ∘ f) z0).toLinearMap
            ((capSmooth k j).bij_fderiv p0)).toContinuousLinearEquiv
        have hg_strict : HasStrictFDerivAt (e ∘ f) (L : Euc4 →L[ℝ] Euc4) z0 := by
          have hEqL : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ f) z0 := by ext v; rfl
          rw [hEqL]; exact hg_cd.hasStrictFDerivAt_fderiv (by simp)
        let ph := hg_strict.toOpenPartialHomeomorph (e ∘ f)
        have hcont0 : Continuous (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) :=
          contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const)
        refine ⟨(fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' ph.source,
          hcont0.continuousAt.preimage_mem_nhds
            (ph.open_source.mem_nhds hg_strict.mem_toOpenPartialHomeomorph_source), ?_⟩
        intro u₁ hu₁ u₂ hu₂ hEq
        have h4 := ph.injOn hu₁ hu₂ (congrArg e hEq)
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using
          congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h4
      let S_off : Set (Euc 2 × Euc 2) :=
        {p | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧
          discCoreMap4D (capSmooth k j).disc p.1 = discCoreMap4D (capSmooth k j).disc p.2}
      have hS_cpt : IsCompact S_off := by
        have hcl : IsClosed S_off := by
          rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
          intro p hp
          by_cases hmem : p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2
          · by_cases hEq : discCoreMap4D (capSmooth k j).disc p.1 =
                discCoreMap4D (capSmooth k j).disc p.2
            · have hp12 : p.1 = p.2 := by by_contra hne; exact hp ⟨hmem.1, hmem.2, hne, hEq⟩
              obtain ⟨U, hU, hUinj⟩ := hloc p.1 hmem.1
              refine Filter.mem_of_superset (prod_mem_nhds hU (hp12 ▸ hU)) fun q hq hqS =>
                hqS.2.2.1 (hUinj hq.1 hq.2 hqS.2.2.2)
            · have hop : IsOpen {q : Euc 2 × Euc 2 |
                  discCoreMap4D (capSmooth k j).disc q.1 ≠ discCoreMap4D (capSmooth k j).disc q.2} :=
                (isClosed_eq ((swarmW03_contMDiff_discCoreMap4D _).continuous.comp continuous_fst)
                  ((swarmW03_contMDiff_discCoreMap4D _).continuous.comp continuous_snd)).isOpen_compl
              exact Filter.mem_of_superset (hop.mem_nhds hEq) fun q hq hqS => hq hqS.2.2.2
          · have hop : IsOpen ((ClosedD2 ×ˢ ClosedD2)ᶜ : Set (Euc 2 × Euc 2)) :=
              ((isClosed_closedBall (x := (0 : Euc 2)) (ε := 1)).prod
                (isClosed_closedBall (x := (0 : Euc 2)) (ε := 1))).isOpen_compl
            exact Filter.mem_of_superset (hop.mem_nhds hmem) fun q hq hqS => hq ⟨hqS.1, hqS.2.1⟩
        exact ((isCompact_closedBall (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).of_isClosed_subset
          hcl (fun p hp => ⟨hp.1, hp.2.1⟩)
      have hiso : ∀ p ∈ S_off, ∃ V : Set (Euc 2 × Euc 2), IsOpen V ∧ p ∈ V ∧ (V ∩ S_off).Finite := by
        intro p hp
        let e := chartAt Euc4 (discCoreMap4D (capSmooth k j).disc p.1)
        have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
          (discCoreMap4D (capSmooth k j).disc p.1)
        have hsrc : discCoreMap4D (capSmooth k j).disc p.1 ∈ e.source := mem_chart_source Euc4 _
        have hsm := swarmW03_contMDiff_discCoreMap4D (capSmooth k j).disc
        let U1 : Set (Euc 2) := (discCoreMap4D (capSmooth k j).disc) ⁻¹' e.source
        have hU1_open : IsOpen U1 := e.open_source.preimage hsm.continuous
        have hp2_U1 : p.2 ∈ U1 := by change discCoreMap4D _ p.2 ∈ e.source; rw [← hp.2.2.2]; exact hsrc
        have hcd : ContDiffOn ℝ 1 (e ∘ discCoreMap4D (capSmooth k j).disc) U1 :=
          (contMDiffOn_iff_contDiffOn.mp
            ((contMDiffOn_of_mem_maximalAtlas he_max).comp hsm.contMDiffOn (fun _ hx => hx))).of_le (by simp)
        have htr_p : IsTransverseAt (e ∘ discCoreMap4D (capSmooth k j).disc)
            (e ∘ discCoreMap4D (capSmooth k j).disc) p.1 p.2 := by
          have hmt := hCapTrans k k j j ⟨p.1, hp.1⟩ ⟨p.2, hp.2.1⟩ (fun h => by
            have := congrArg (fun z : Σ m : S3.S.κ, PreparedCapIndex (surf m) × ClosedD2 => z.2.2) h
            exact hp.2.2.1 (congrArg Subtype.val this))
          exact (isManifoldTransverseAt_iff_chart (hsm p.1) (hsm p.2) he_max hsrc (hp.2.2.2 ▸ hsrc)).mp hmt
        let F : Euc4 → Euc4 := diffMap (show 2 + 2 = 4 by norm_num)
          (e ∘ discCoreMap4D (capSmooth k j).disc) (e ∘ discCoreMap4D (capSmooth k j).disc)
        let zP : Euc4 := prodEucEquiv (show 2 + 2 = 4 by norm_num) (p.1, p.2)
        have hd1 : DifferentiableAt ℝ (e ∘ discCoreMap4D (capSmooth k j).disc)
            (projLeft (show 2 + 2 = 4 by norm_num) zP) := by
          simpa [zP] using (hcd.contDiffAt (hU1_open.mem_nhds hsrc)).differentiableAt one_ne_zero
        have hd2 : DifferentiableAt ℝ (e ∘ discCoreMap4D (capSmooth k j).disc)
            (projRight (show 2 + 2 = 4 by norm_num) zP) := by
          simpa [zP] using (hcd.contDiffAt (hU1_open.mem_nhds hp2_U1)).differentiableAt one_ne_zero
        have hp1_U1 : p.1 ∈ U1 := hsrc
        have hF_cd : ContDiffAt ℝ 1 F zP := by
          have h1 : ContDiffAt ℝ 1 (fun z => (e ∘ discCoreMap4D (capSmooth k j).disc)
              (projLeft (show 2 + 2 = 4 by norm_num) z)) zP :=
            (hcd.contDiffAt (hU1_open.mem_nhds (by simpa [zP] using hp1_U1))).comp zP
              (projLeft (show 2 + 2 = 4 by norm_num)).contDiff.contDiffAt
          have h2 : ContDiffAt ℝ 1 (fun z => (e ∘ discCoreMap4D (capSmooth k j).disc)
              (projRight (show 2 + 2 = 4 by norm_num) z)) zP :=
            (hcd.contDiffAt (hU1_open.mem_nhds (by simpa [zP] using hp2_U1))).comp zP
              (projRight (show 2 + 2 = 4 by norm_num)).contDiff.contDiffAt
          exact h1.sub h2
        have hdet_ne : LinearMap.det (fderiv ℝ F zP).toLinearMap ≠ 0 := by
          rw [fderiv_diffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) hd1 hd2]
          simpa [zP] using htr_p (congrArg e hp.2.2.2)
        have hF_bij : Function.Bijective (fderiv ℝ F zP) := by
          have hsurj : Function.Surjective (fderiv ℝ F zP).toLinearMap :=
            LinearMap.range_eq_top.mp ((det_ne_zero_iff_range_eq_top (fderiv ℝ F zP)).mp hdet_ne)
          exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
        let LF : Euc4 ≃L[ℝ] Euc4 :=
          (LinearEquiv.ofBijective (fderiv ℝ F zP).toLinearMap hF_bij).toContinuousLinearEquiv
        have hF_strict : HasStrictFDerivAt F (LF : Euc4 →L[ℝ] Euc4) zP := by
          have hEqL : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ F zP := by ext v; rfl
          rw [hEqL]; exact hF_cd.hasStrictFDerivAt_fderiv one_ne_zero
        let phF := hF_strict.toOpenPartialHomeomorph F
        let V : Set (Euc 2 × Euc 2) := (prodEucEquiv (show 2 + 2 = 4 by norm_num)) ⁻¹' phF.source
        refine ⟨V, phF.open_source.preimage (prodEucEquiv (show 2 + 2 = 4 by norm_num)).continuous,
          hF_strict.mem_toOpenPartialHomeomorph_source, (Set.finite_singleton p).subset fun q hq => ?_⟩
        have hFq : F (prodEucEquiv (show 2 + 2 = 4 by norm_num) q) =
            F (prodEucEquiv (show 2 + 2 = 4 by norm_num) p) := by
          change e (discCoreMap4D (capSmooth k j).disc q.1) - e (discCoreMap4D (capSmooth k j).disc q.2) =
            e (discCoreMap4D (capSmooth k j).disc p.1) - e (discCoreMap4D (capSmooth k j).disc p.2)
          rw [hq.2.2.2.2, hp.2.2.2, sub_self, sub_self]
        exact Set.mem_singleton_iff.mpr ((prodEucEquiv (show 2 + 2 = 4 by norm_num)).injective
          (phF.injOn hq.1 hF_strict.mem_toOpenPartialHomeomorph_source hFq))
      choose V hV_open hpV hV_fin using fun (p : S_off) => hiso p.1 p.2
      let Ucov : (Euc 2 × Euc 2) → Set (Euc 2 × Euc 2) := fun p =>
        if hp : p ∈ S_off then V ⟨p, hp⟩ else ∅
      obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hS_cpt.elim_finite_subcover_image (c := Ucov)
        (fun p hp => by dsimp only [Ucov]; rw [dite_eq_left hp]; exact hV_open ⟨p, hp⟩)
        (fun p hp => mem_iUnion₂.mpr ⟨p, hp, by dsimp only [Ucov]; rw [dite_eq_left hp]; exact hpV ⟨p, hp⟩⟩)
      refine (ht_fin.biUnion (t := fun p => Ucov p ∩ S_off) fun p hp => by
        dsimp only [Ucov]; rw [dite_eq_left (ht_sub hp)]; exact hV_fin ⟨p, ht_sub hp⟩).subset ?_
      intro q hq
      obtain ⟨p, hpt, hqU⟩ := mem_iUnion₂.mp (ht_cov hq)
      exact mem_iUnion₂.mpr ⟨p, hpt, hqU, hq⟩
    let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
    have hf : Function.Injective f := fun p q hpq =>
      Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))
    refine (hself_fin.preimage hf.injOn).subset ?_
    rintro ⟨x, y⟩ ⟨hne, hEq⟩
    refine ⟨x.2, y.2, fun hxy => hne (Subtype.ext hxy), ?_⟩
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    have h1 : (capSmooth k j).disc.core x = preparedCapCore (surf k) j x := by cases j <;> rfl
    have h2 : (capSmooth k j).disc.core y = preparedCapCore (surf k) j y := by cases j <;> rfl
    rw [h1, h2]; exact hEq
  let Q : P1APreparedStage3Output_piece η_fill P := {
    S := S3.S
    pushTubes := S3.pushTubes
    charts := S3.charts
    excision := S3.excision
    q := S3.pkg.q
    q_core := S3.pkg.q_core
    q_clean := S3.pkg.q_clean
    collarDomain := S3.collarDomain
    collarExt := S3.collarExt
    collarDomain_open := S3.collarDomain_open
    collarDomain_contains := S3.collarDomain_contains
    collarExt_smooth := S3.collarExt_smooth
    collarExt_regular := S3.collarExt_regular
    collarExt_eq := S3.collarExt_eq
    inner_match := S3.inner_match
    cornerSide := S3.cornerSide
    cornerChart := S3.pkg.CC.chart
    clifford := S3.pkg.clifford
    clifford_torus := S3.pkg.clifford_torus
    clifford_capA := S3.pkg.clifford_capA
    clifford_capB := S3.pkg.clifford_capB
    b_Sigma := fun k => (S3.pkg.lift k).b_Sigma
    transverseSurface := surf
    genus_one := fun k => (S3.pkg.lift k).genus_one
    torusPuncture := fun k => (S3.pkg.lift k).punctureCap.disc
    puncture_core_embedding := fun k => (S3.pkg.lift k).puncture_core_embedding
    puncture_core_in_torus := fun k => by rw [S3.pkg.clifford_torus k]; exact (S3.pkg.lift k).puncture_core_in_torus
    body_eq := fun k => by rw [S3.pkg.clifford_torus k]; exact (S3.pkg.lift k).body_eq
    puncture_avoids_whitney := S3.pkg.puncture_avoids_whitney
    puncture_avoids_basis := fun k j => by
      rcases j with i | i
      · have h := swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i
        change Disjoint _ (Set.range ((S3.pkg.lift k).model.toThickened.basisA i).map)
        rw [h]; exact (S3.pkg.lift k).puncture_avoids_basisA
      · have h := swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i
        change Disjoint _ (Set.range ((S3.pkg.lift k).model.toThickened.basisB i).map)
        rw [h]; exact (S3.pkg.lift k).puncture_avoids_basisB
    body_chart := fun k => by rw [S3.pkg.clifford_tubNhd k]; exact (S3.pkg.lift k).body_in_tubNhd
    puncture_chart := fun k => by rw [S3.pkg.clifford_tubNhd k]; exact (S3.pkg.lift k).puncture_in_tubNhd
    transverse_small := hSurf_small
    transverse_lf := hSurf_lf
    body_pw := S3.pkg.body_pw
    body_hit := S3.pkg.body_hit
    body_off_diag := S3.pkg.body_off_diag
    body_transverse := S3.pkg.body_transverse
    meridian := fun k j =>
      match j with
      | Sum.inl i => swarmW09CCastDiscA (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.meridianA_raw k)
      | Sum.inr i => swarmW09CCastDiscB (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.meridianB_raw k)
    meridian_radius := fun _ j => Sum.elim (fun _ => swarmMeridianRadiusA) (fun _ => swarmMeridianRadiusB) j
    meridian_normal := fun _ j => Sum.elim (fun _ => swarmMeridianNormalA) (fun _ => swarmMeridianNormalB) j
    meridian_radius_near := fun _ j => by
      cases j; exact swarmMeridianRadiusA_near; exact swarmMeridianRadiusB_near
    meridian_normal_near := fun _ j => by
      cases j; exact swarmMeridianNormalA_near; exact swarmMeridianNormalB_near
    meridian_core_eq := fun k j => by
      rcases j with i | i
      · dsimp only [preparedCapBoundary, Sum.elim]
        generalize (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0
        cases h0
        change Set.range (Caps.meridianA_raw k).core = _
        rw [Caps.meridianA_raw_core_eq k]
        exact (S3.pkg.lift k).meridianA_core_eq
      · dsimp only [preparedCapBoundary, Sum.elim]
        generalize (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0
        cases h0
        change Set.range (Caps.meridianB_raw k).core = _
        rw [Caps.meridianB_raw_core_eq k]
        exact (S3.pkg.lift k).meridianB_core_eq
    meridian_unique_sheet_hit := fun k j => by
      rcases j with i | i
      · dsimp only
        generalize (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0
        cases h0
        obtain ⟨x, y, hhit, htr, huniq⟩ := S3.pkg.meridianA_unique_hit k
        have hx0 : x.1 = 0 := swarmW09C_meridian_hit_eq_zero S3.pkg k false hhit
        have hx_open : x.1 ∈ OpenD2 := by rw [hx0, OpenD2, mem_ball_zero_iff, norm_zero]; norm_num
        refine ⟨x, y, ?_, ?_, ?_⟩
        · change (Caps.meridianA_raw k).core x = _
          rw [Caps.meridianA_raw_core_eq k]; exact hhit
        · exact swarmW09C_disc_transverse_of_core_eq (Caps.meridianA_raw k) _
            (Caps.meridianA_raw_core_eq k) hx_open htr
        · intro l u v huv
          change (Caps.meridianA_raw k).core u = _ at huv
          rw [Caps.meridianA_raw_core_eq k] at huv
          exact huniq l u v huv
      · dsimp only
        generalize (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0
        cases h0
        obtain ⟨x, y, hhit, htr, huniq⟩ := S3.pkg.meridianB_unique_hit k
        have hx0 : x.1 = 0 := swarmW09C_meridian_hit_eq_zero S3.pkg k true hhit
        have hx_open : x.1 ∈ OpenD2 := by rw [hx0, OpenD2, mem_ball_zero_iff, norm_zero]; norm_num
        refine ⟨x, y, ?_, ?_, ?_⟩
        · change (Caps.meridianB_raw k).core x = _
          rw [Caps.meridianB_raw_core_eq k]; exact hhit
        · exact swarmW09C_disc_transverse_of_core_eq (Caps.meridianB_raw k) _
            (Caps.meridianB_raw_core_eq k) hx_open htr
        · intro l u v huv
          change (Caps.meridianB_raw k).core u = _ at huv
          rw [Caps.meridianB_raw_core_eq k] at huv
          exact huniq l u v huv
    meridian_tubed := fun k j =>
      match j with
      | Sum.inl i => swarmW09CCastDiscA (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.meridianA_tubed k)
      | Sum.inr i => swarmW09CCastDiscB (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.meridianB_tubed k)
    meridian_dual_tube := fun k j => by
      rcases j with i | i
      · obtain ⟨off, g, hoff, hrng, hprep⟩ := Caps.meridianA_dual_tube k
        exact ⟨off, g, hoff, hrng, swarmW09CCastDiscA_prepared _ hprep⟩
      · obtain ⟨off, g, hoff, hrng, hprep⟩ := Caps.meridianB_dual_tube k
        exact ⟨off, g, hoff, hrng, swarmW09CCastDiscB_prepared _ hprep⟩
    meridian_tubed_clear := fun k j => by
      rcases j with i | i
      · dsimp only; rw [swarmW09CCastDiscA_framing]; exact Caps.meridianA_tubed_clear k
      · dsimp only; rw [swarmW09CCastDiscB_framing]; exact Caps.meridianB_tubed_clear k
    contraction := Caps.contraction
    contraction_cap_index := fun k =>
      if Caps.contraction_side k then
        Sum.inr ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm)
      else
        Sum.inl ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm)
    contraction_offset := Caps.contraction_offset
    contraction_offset_distinct := Caps.contraction_offset_distinct
    contraction_cap_param := Caps.contraction_cap_param
    contraction_param_embedding := Caps.contraction_param_embedding
    contraction_param_disjoint := Caps.contraction_param_disjoint
    contraction_cap_agrees := fun k s x => by
      have h := Caps.contraction_cap_agrees k s x
      cases hside : Caps.contraction_side k
      · rw [hside] at h; simpa [hside, swarmW09CCastDiscA_framing] using h
      · rw [hside] at h; simpa [hside, swarmW09CCastDiscB_framing] using h
    contraction_neck := Caps.contraction_neck
    contraction_neck_annulus := Caps.contraction_neck_annulus
    contraction_param_cover := Caps.contraction_param_cover
    contraction_neck_in_body := Caps.contraction_neck_in_body
    contraction_clear := Caps.contraction_clear
    contraction_small := Caps.contraction_small
    contraction_unique_hit := Caps.contraction_unique_hit
    final_tubing := fun k j => by
      rcases j with i | i
      · obtain ⟨n, D, hD0, hDn, hSteps⟩ := Caps.finalA_tubing k
        refine ⟨n,
          fun m => swarmW09CCastDiscA (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (D m),
          by dsimp only; rw [hD0],
          by rw [swarmW09CCastDiscA_framing, hDn]; exact (swarmW09CCastCapA_framing _ _).symm,
          fun m hm => ?_⟩
        obtain ⟨l, off, g, hoff, hrng, hprep⟩ := hSteps m hm
        exact ⟨l, off, g, hoff, hrng, swarmW09CCastDiscA_prepared _ hprep⟩
      · obtain ⟨n, D, hD0, hDn, hSteps⟩ := Caps.finalB_tubing k
        refine ⟨n,
          fun m => swarmW09CCastDiscB (swarmW09C_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (D m),
          by dsimp only; rw [hD0],
          by rw [swarmW09CCastDiscB_framing, hDn]; exact (swarmW09CCastCapB_framing _ _).symm,
          fun m hm => ?_⟩
        obtain ⟨l, off, g, hoff, hrng, hprep⟩ := hSteps m hm
        exact ⟨l, off, g, hoff, hrng, swarmW09CCastDiscB_prepared _ hprep⟩
    final_cap_whitney_clear := fun k j => by
      rcases j with i | i
      · rw [hCapFraming_eq_bool]; exact Caps.capA_whitney_clear k
      · rw [hCapFraming_eq_bool]; exact Caps.capB_whitney_clear k
    transverse_outer_clear := fun k => by
      rw [Set.disjoint_iUnion_right]
      exact fun l => (hSurf_full_collar k l).mono_right (Set.image_subset_range _ _)
    caps_alg_trivial_distinct := fun k l j j' hne => by
      obtain ⟨inv, hinv, hnofix, hopp, _⟩ := hDistinctPair_raw k l j j' hne
      exact ⟨{
        points := {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2}
        finite := hFin_distinct k l j j' hne
        eq_coincidence := rfl
        sign := fun p => decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc) (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1)
        pairInvolution := inv
        involutive := hinv
        no_fixed := hnofix
        opposite_sign := hopp
        controlled_whitney := fun p =>
          ⟨swarmW08_controlledWhitneyPairing_of_cap (preparedCapCore (surf k) j)
            ((surf k).disjoint_K.mono_left (hCapCore_sub_carr k j))
            ((hSurf_small k).mono (hCapCore_sub_carr k j)) p.1.1 (inv p).1.1⟩ }⟩
    caps_self_trivial := fun k j => by
      obtain ⟨inv, hinv, hnofix, hopp, _⟩ := hSelfPair_raw k j
      exact ⟨{
        points := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          preparedCapCore (surf k) j p.1 = preparedCapCore (surf k) j p.2}
        eq_offdiag_coincidence := rfl
        finite := hFin_self k j
        sign := fun p => decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc) (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1)
        pairInvolution := inv
        involutive := hinv
        no_fixed := hnofix
        opposite_sign := hopp
        controlled_whitney := fun p =>
          ⟨swarmW08_controlledWhitneyPairing_of_cap (preparedCapCore (surf k) j)
            ((surf k).disjoint_K.mono_left (hCapCore_sub_carr k j))
            ((hSurf_small k).mono (hCapCore_sub_carr k j)) p.1.1 (inv p).1.1⟩ }⟩
    central_core_clear := S3.central_core_clear
    foreign_core_clear := S3.foreign_core_clear
    bandStart := S3.bandStart
    bandStart_pos := S3.bandStart_pos
    bandStart_lt_half := S3.bandStart_lt_half
    band_regular_injective := S3.band_regular_injective
    band_own_clear := S3.band_own_clear
    band_foreign_clear := S3.band_foreign_clear
    private_hit_room := S3.private_hit_room
    transverse_model := fun k => (S3.pkg.lift k).model
    transverse_model_eq := fun _ => rfl
    transverse_cap_smooth := fun k j => ⟨capSmooth k j, hCapSmooth_eq k j⟩
    transverse_full_collar_clear := hSurf_full_collar }
  have hQ_bodyObs : Q.bodyObstacle_v4 = S3.pkg.bodyObstacle_v4 := rfl
  have hW_eq (k : S3.S.κ) :
      swarmLiftCliffordModel (Q.cornerChart k).chart (Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F')
        (swarmW08_cleanChart_body_clear (Q.cornerChart k).chart (S3.pkg.CC.clean k))
        (swarmW08_cleanChart_puncture_clear (Q.cornerChart k).chart (S3.pkg.CC.clean k)) =
      S3.pkg.lift k := by
    rw [S3.pkg.lift_eq_canonical k]; rfl
  let res := swarmW08_upgrade_piece_to_v4_canon Q
    S3.pkg.CC.clean
    (fun k => congrArg SwarmLiftedCliffordModel.b_Sigma (hW_eq k))
    (fun k => congr_arg_heq SwarmLiftedCliffordModel.model (hW_eq k))
    (fun k => congrArg (fun W => W.punctureCap.disc.framing) (hW_eq k))
    hPuncCollar
    hPuncForeign
    (fun k l hkl j => by rw [hCapFraming_eq_bool]; exact hCapForeignBody k l hkl (idxBool j))
    (fun k l j => by rw [hCapFraming_eq_bool]; exact hCapPunc k l (idxBool j))
    ⟨S3.whitney_transverse, S3.whitney_no_triple⟩
    hBodyForW
    hBodyOwnW
    (fun k p hp => by
      have h1 : preparedCapFraming (Q.transverseSurface k)
          (Sum.inr ((0 : Fin 1).cast (Q.genus_one k).symm)) p = capFramingBool k true p :=
        congrArg (fun f : C(StandardHandle, M) => f p) (hCapFraming_eq_bool k _)
      rw [h1]; exact hCapBCollar k p hp)
    capSmooth
    hCapSmooth_eq
    hCapTrans
    (fun k l j j' x y hne hHit => by
      have hneB : (k, idxBool j, x) ≠ (l, idxBool j', y) := fun h => by
        apply hne
        have hkl : k = l := congrArg Prod.fst h; subst hkl
        have hbb : idxBool j = idxBool j' := congrArg (fun t => t.2.1) h
        have hxy : x = y := congrArg (fun t => t.2.2) h
        rw [hIdxBool_inj hbb, hxy]
      have hHit' : capFramingBool k (idxBool j) (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
          capFramingBool l (idxBool j') (y, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        have h1 : (capSmooth k j).disc.core x = capFramingBool k (idxBool j) (x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          change (capSmooth k j).disc.framing _ = _
          rw [hCapSmooth_eq k j, hCapFraming_eq_bool k j]
        have h2 : (capSmooth l j').disc.core y = capFramingBool l (idxBool j') (y, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          change (capSmooth l j').disc.framing _ = _
          rw [hCapSmooth_eq l j', hCapFraming_eq_bool l j']
        rw [← h1, ← h2]; exact hHit
      exact hCapCentral k l (idxBool j) (idxBool j') x y hneB hHit')
    (fun k l j j' hne => by rw [hQ_bodyObs]; exact hDistinctPair_raw k l j j' hne)
    (fun k j => by rw [hQ_bodyObs]; exact hSelfPair_raw k j)
  exact ⟨res.1, congrArg P1APreparedStage3Output_piece.S res.2.1, res.2.2⟩

/-- **Literal `P1AWhitneyCompletionHyp_v4_canon` Reduction via Aligned Tubed Caps**. -/
theorem swarmW09C_p1aWhitneyCompletionHyp_v4_canon_of_aligned
    (hProduce :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
        (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
        ∃ (S3 : SwarmW09Stage3Package η_fill P),
          (∀ i, (S3.S.F' i).core = (A.F i).core) ∧
          (∀ i, (S3.S.G' i).core = (A.G i).core) ∧
          Nonempty (SwarmW09CTubedCapsPackage S3)) :
    P1AWhitneyCompletionHyp_v4_canon := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨S3, hF, hG, ⟨Caps⟩⟩ := hProduce η_fill P A
  let res := swarmW09C_assemble_v4_canon S3 Caps
  refine ⟨res.1, ?_, ?_, ⟨res.2.2⟩⟩
  · intro i; have hS := res.2.1; cases hS; exact hF i
  · intro i; have hS := res.2.1; cases hS; exact hG i

end AlignedTubedCapsAssembly

/-! ## Section 2: Dual-Sphere Core-Equality Balance Transfer & Control-Radius Headroom -/

section BalanceTransferAndScales

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
lemma swarmW09C_sphereLocalParam4D_mem_sphere (y : SphereS2) (u : Euc 2) :
    sphereLocalParam4D y u ∈ SphereS2 := by
  unfold sphereLocalParam4D
  split_ifs
  · exact sphereS2HemispherePlus_mem_sphere u
  · exact sphereS2HemisphereMinusOriented_mem_sphere u

omit [SecondCountableTopology M] in
/-- Two `CInfFramedSphere`s with equal `.core` have identical `sphereLocalCoreMap4D` everywhere! -/
lemma swarmW09C_sphereLocalCoreMap4D_eq_of_core_eq {K : Set M}
    {g₁ g₂ : CInfFramedSphere M K} (hcore : g₁.core = g₂.core) (y : SphereS2) :
    sphereLocalCoreMap4D g₁ y = sphereLocalCoreMap4D g₂ y := by
  ext u
  let s : SphereS2 := ⟨sphereLocalParam4D y u, swarmW09C_sphereLocalParam4D_mem_sphere y u⟩
  have h1 : sphereLocalCoreMap4D g₁ y u = g₁.core s :=
    g₁.extMap_eq s ⟨0, mem_closedBall_self zero_le_one⟩
  have h2 : sphereLocalCoreMap4D g₂ y u = g₂.core s :=
    g₂.extMap_eq s ⟨0, mem_closedBall_self zero_le_one⟩
  rw [h1, h2, hcore]

/-- Transfers `GG_ne_balanced` from `Stage3CassonGeometricData` across `∀ i, (G' i).core = (A.G i).core`. -/
theorem swarmW09C_GG_ne_balanced_of_core_eq
    {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ)
    (G' : ι → CInfFramedSphere M K)
    (hG_core : ∀ i, (G' i).core = (A.G i).core)
    {i j : ι} (hij : i ≠ j) :
    IsAlgebraicallyBalanced {p : SphereS2 × SphereS2 | (G' i).core p.1 = (G' j).core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (G' i) p.1) (sphereLocalCoreMap4D (G' j) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)) := by
  have hset : {p : SphereS2 × SphereS2 | (G' i).core p.1 = (G' j).core p.2} =
      {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} := by
    ext p; simp only [mem_ofPred_eq, hG_core i, hG_core j]
  have hsgn : (fun p : SphereS2 × SphereS2 => manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (G' i) p.1) (sphereLocalCoreMap4D (G' j) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)) =
      (fun p : SphereS2 × SphereS2 => manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (A.G i) p.1) (sphereLocalCoreMap4D (A.G j) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)) := by
    ext p
    rw [swarmW09C_sphereLocalCoreMap4D_eq_of_core_eq (hG_core i) p.1,
      swarmW09C_sphereLocalCoreMap4D_eq_of_core_eq (hG_core j) p.2]
  rw [hset, hsgn]
  exact A.GG_ne_balanced i j hij

/-- Transfers `GG_self_balanced` from `Stage3CassonGeometricData` across `∀ i, (G' i).core = (A.G i).core`. -/
theorem swarmW09C_GG_self_balanced_of_core_eq
    {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ)
    (G' : ι → CInfFramedSphere M K)
    (hG_core : ∀ i, (G' i).core = (A.G i).core)
    (i : ι) :
    IsAlgebraicallyBalanced
      {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (G' i).core p.1 = (G' i).core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (G' i) p.1) (sphereLocalCoreMap4D (G' i) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)) := by
  have hset : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (G' i).core p.1 = (G' i).core p.2} =
      {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} := by
    ext p; simp only [mem_ofPred_eq, hG_core i]
  have hsgn : (fun p : SphereS2 × SphereS2 => manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (G' i) p.1) (sphereLocalCoreMap4D (G' i) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)) =
      (fun p : SphereS2 × SphereS2 => manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (A.G i) p.1) (sphereLocalCoreMap4D (A.G i) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)) := by
    ext p
    rw [swarmW09C_sphereLocalCoreMap4D_eq_of_core_eq (hG_core i) p.1,
      swarmW09C_sphereLocalCoreMap4D_eq_of_core_eq (hG_core i) p.2]
  rw [hset, hsgn]
  exact A.GG_self_balanced i

/-- Any `IsAlgebraicallyBalanced S sgn` admits a fixed-point-free opposite-sign involution on `S`. -/
theorem swarmW09C_involution_of_isAlgebraicallyBalanced {α : Type*}
    {S : Set α} {sgn : α → ℤ} (hbal : IsAlgebraicallyBalanced S sgn) :
    ∃ inv : S → S, Function.Involutive inv ∧ (∀ x : S, inv x ≠ x) ∧
      (∀ x : S, sgn (inv x).1 = -(sgn x.1)) ∧
      (∀ x : S, decide (0 < sgn (inv x).1) = !(decide (0 < sgn x.1))) := by
  classical
  obtain ⟨_, hpm, ⟨e⟩⟩ := hbal
  let inv : S → S := fun x =>
    if hx : sgn x.1 = 1 then
      let y := e ⟨x.1, x.2, hx⟩
      ⟨y.1, y.2.1⟩
    else
      have hxm : sgn x.1 = -1 := (hpm x.1 x.2).resolve_left hx
      let y := e.symm ⟨x.1, x.2, hxm⟩
      ⟨y.1, y.2.1⟩
  have hinv : Function.Involutive inv := fun x => by
    dsimp only [inv]
    by_cases hx : sgn x.1 = 1
    · rw [dite_eq_left hx]
      have hy : sgn (e ⟨x.1, x.2, hx⟩).1 = -1 := (e ⟨x.1, x.2, hx⟩).2.2
      have hyn : ¬ sgn (e ⟨x.1, x.2, hx⟩).1 = 1 := by omega
      rw [dite_eq_right hyn]
      apply Subtype.ext
      have hsub : (⟨(e ⟨x.1, x.2, hx⟩).1, (e ⟨x.1, x.2, hx⟩).2.1,
          (hpm _ (e ⟨x.1, x.2, hx⟩).2.1).resolve_left hyn⟩ : {y : α // y ∈ S ∧ sgn y = -1}) =
          e ⟨x.1, x.2, hx⟩ := Subtype.ext rfl
      exact congrArg (Subtype.val : {y : α // y ∈ S ∧ sgn y = 1} → α)
        ((congrArg e.symm hsub).trans (e.symm_apply_apply ⟨x.1, x.2, hx⟩))
    · rw [dite_eq_right hx]
      have hxm : sgn x.1 = -1 := (hpm x.1 x.2).resolve_left hx
      have hy : sgn (e.symm ⟨x.1, x.2, hxm⟩).1 = 1 := (e.symm ⟨x.1, x.2, hxm⟩).2.2
      rw [dite_eq_left hy]
      apply Subtype.ext
      have hsub : (⟨(e.symm ⟨x.1, x.2, hxm⟩).1, (e.symm ⟨x.1, x.2, hxm⟩).2.1, hy⟩ :
          {y : α // y ∈ S ∧ sgn y = 1}) = e.symm ⟨x.1, x.2, hxm⟩ := Subtype.ext rfl
      exact congrArg (Subtype.val : {y : α // y ∈ S ∧ sgn y = -1} → α)
        ((congrArg e hsub).trans (e.apply_symm_apply ⟨x.1, x.2, hxm⟩))
  have hsgn_neg : ∀ x : S, sgn (inv x).1 = -(sgn x.1) := fun x => by
    dsimp only [inv]
    by_cases hx : sgn x.1 = 1
    · rw [dite_eq_left hx]
      have hy : sgn (e ⟨x.1, x.2, hx⟩).1 = -1 := (e ⟨x.1, x.2, hx⟩).2.2
      change sgn (e ⟨x.1, x.2, hx⟩).1 = -(sgn x.1)
      omega
    · have hxm : sgn x.1 = -1 := (hpm x.1 x.2).resolve_left hx
      rw [dite_eq_right hx]
      have hy : sgn (e.symm ⟨x.1, x.2, hxm⟩).1 = 1 := (e.symm ⟨x.1, x.2, hxm⟩).2.2
      change sgn (e.symm ⟨x.1, x.2, hxm⟩).1 = -(sgn x.1)
      omega
  have hnofix : ∀ x : S, inv x ≠ x := fun x h => by
    have h1 := hsgn_neg x
    rw [h] at h1
    rcases hpm x.1 x.2 with hp | hm <;> omega
  have hopp : ∀ x : S, decide (0 < sgn (inv x).1) = !(decide (0 < sgn x.1)) := fun x => by
    have h1 := hsgn_neg x
    rcases hpm x.1 x.2 with hp | hm
    · simp [h1, hp]
    · simp [h1, hm]
  exact ⟨inv, hinv, hnofix, hsgn_neg, hopp⟩

/-- Control-radius headroom: `p1aPreparedCassonRadius δ ≤ p1aFineStage3Radius δ / 12` for every
`δ : ControlRadius`. -/
lemma swarmW09C_cassonRadius_le_fine_div (δ : ControlRadius) (t : HalfLine) :
    p1aPreparedCassonRadius δ t ≤ p1aFineStage3Radius δ t / 12 := by
  have h1 : p1aPreparedCassonRadius δ t ≤ p1aPreparedDiscWhitneyRadius δ t :=
    (stage3WhitneySourceRadius_le_loop _ t).trans (stage3WhitneyLoopRadius_le_self _ t)
  have h2 : p1aPreparedDiscWhitneyRadius δ t ≤ p1aFineStage3Radius δ t / (4 * (3 : ℝ)) :=
    chainControlRadius_le (p1aFineStage3Radius δ) (by omega) t
  linarith

end BalanceTransferAndScales

/-! ## Section 3: `SwarmW09Stage3Package` Whitney Postcomposition & Dual-Disc Sliding -/

section Stage3Sliding

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- Standard closed obstacle fixed pointwise when sliding `S3.S.whitney` into dual discs:
`stage3WhitneyObstacle P S3.S.F'`, all outer collars, and all closed-ball-4 corner charts. -/
def SwarmW09Stage3Package.slideObstacle (S3 : SwarmW09Stage3Package η_fill P) : Set M :=
  stage3WhitneyObstacle P S3.S.F' ∪
    (⋃ l : S3.S.κ, Set.range (S3.S.outerCollar l).collarMap) ∪
    (⋃ k : S3.S.κ, (S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)

lemma SwarmW09Stage3Package.isClosed_slideObstacle (S3 : SwarmW09Stage3Package η_fill P) :
    IsClosed S3.slideObstacle := by
  have hCol_cpt : ∀ l : S3.S.κ, IsCompact (Set.range (S3.S.outerCollar l).collarMap) := by
    intro l
    have hO : CompactSpace outerCollarAnnulus := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      have : CompactSpace StandardHandle := instCompactSpaceProd
      exact isCompact_iff_compactSpace.mp
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    exact isCompact_range (S3.S.outerCollar l).isEmbedding.continuous
  have hCol_cl : IsClosed (⋃ l : S3.S.κ, Set.range (S3.S.outerCollar l).collarMap) :=
    S3.S.outerCollar_lf.isClosed_iUnion fun l => (hCol_cpt l).isClosed
  have hCh_lf : LocallyFinite (fun k : S3.S.κ =>
      (S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) :=
    S3.pkg.CC.locally_finite.subset fun k =>
      (S3.pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (S3.pkg.CC.chart k).scale_four.le
  have hCh_cl : IsClosed (⋃ k : S3.S.κ,
      (S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) :=
    hCh_lf.isClosed_iUnion fun k =>
      ((isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
        ((S3.pkg.CC.chart k).chart.scaledEmbed_continuousOn (S3.pkg.CC.chart k).scale_four.le)).isClosed
  have hObsW_cl : IsClosed (stage3WhitneyObstacle P S3.S.F') := by
    have hD2 : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hFlf : LocallyFinite (fun i => Set.range (S3.S.F' i).core) :=
      S3.S.FG'_lf.subset fun i =>
        ((S3.S.F' i).range_core_subset).trans Set.subset_union_left
    exact P.isClosed_K_union_bdy.union
      (hFlf.isClosed_iUnion fun i => (isCompact_range (S3.S.F' i).core.continuous).isClosed)
  exact (hObsW_cl.union hCol_cl).union hCh_cl

/-- Pushes `S3 : SwarmW09Stage3Package η_fill P` forward along any global `SmoothDiffeo4D M` `Φ`
that fixes `S3.slideObstacle` pointwise, preserving `F'`, `G'`, `outerCollar`, `pushTubes`,
`charts`, `excision`, `bandStart`, `pkg.CC`, `CrossGeneric_v4`, and `private_hit_room` verbatim! -/
def swarmW09C_stage3Package_postcompose
    (S3 : SwarmW09Stage3Package η_fill P)
    (Φ : SmoothDiffeo4D M)
    (hΦ_fix : ∀ x ∈ S3.slideObstacle, Φ x = x)
    (hΦ_small : ∀ k : S3.S.κ,
      HasControlDiameter r (stage4PieceRadius_A3 η_fill)
        (Φ '' Set.range (S3.S.whitney k).framing)) :
    SwarmW09Stage3Package η_fill P := by
  have hΦ_obs : ∀ x ∈ stage3WhitneyObstacle P S3.S.F', Φ x = x := fun x hx =>
    hΦ_fix x (Or.inl (Or.inl hx))
  have hΦ_col : ∀ l x, x ∈ Set.range (S3.S.outerCollar l).collarMap → Φ x = x := fun l x hx =>
    hΦ_fix x (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hx⟩)))
  have hΦ_bW : ∀ k (q : attachingRegion), Φ ((S3.S.b_W k).map q) = (S3.S.b_W k).map q := fun k q => by
    apply hΦ_col k
    refine ⟨⟨(⟨(1 / 2 : ℝ) • (q.1.1 : Euc 2), ?_⟩, q.1.2), ?_⟩, (S3.S.outerCollar k).seam_eq q⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        mem_sphere_zero_iff_norm.mp q.2]; norm_num
    · change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (q.1.1 : Euc 2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        mem_sphere_zero_iff_norm.mp q.2]; norm_num
  have hΦ_ball4 : ∀ k z, z ∈ Metric.closedBall (0 : Euc4) 4 →
      Φ ((S3.pkg.CC.chart k).chart.scaledEmbed z) = (S3.pkg.CC.chart k).chart.scaledEmbed z :=
    fun k z hz => hΦ_fix _ (Or.inr (Set.mem_iUnion.mpr ⟨k, z, hz, rfl⟩))
  have hΦ_ball2 : ∀ k z, z ∈ Metric.ball (0 : Euc4) 2 →
      Φ ((S3.pkg.CC.chart k).chart.scaledEmbed z) = (S3.pkg.CC.chart k).chart.scaledEmbed z :=
    fun k z hz => hΦ_ball4 k z (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hz))
  have hΦ_body : ∀ k x, x ∈ (S3.pkg.lift k).model.toThickened.thickening → Φ x = x := fun k x hx => by
    obtain ⟨z, hz, rfl⟩ := (S3.pkg.lift k).body_in_ball2 hx
    exact hΦ_ball2 k z hz
  have hΦ_punc : ∀ k x, x ∈ Set.range (S3.pkg.lift k).punctureCap.disc.framing → Φ x = x :=
    fun k x hx => by
      obtain ⟨z, hz, rfl⟩ := (S3.pkg.lift k).puncture_in_ball2 hx
      exact hΦ_ball2 k z hz
  let W' : ∀ k : S3.S.κ, CInfFramedDisc (S3.S.b_W k) := fun k =>
    swarmW09B_postcompose_disc (S3.S.whitney k) Φ (hΦ_bW k) hΦ_obs
  have hW'_rng (k : S3.S.κ) : Set.range (W' k).framing = Φ '' Set.range (S3.S.whitney k).framing := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨(S3.S.whitney k).framing p, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  have hW'_lf : LocallyFinite (fun k => Set.range (W' k).framing) := by
    intro x
    obtain ⟨U, hU_nhds, hU_fin⟩ := S3.S.whitney_lf (Φ.toHomeomorph.symm x)
    refine ⟨Φ.toHomeomorph.symm ⁻¹' U,
      Φ.toHomeomorph.symm.continuous.continuousAt.preimage_mem_nhds hU_nhds, hU_fin.subset ?_⟩
    rintro k ⟨y, ⟨p, rfl⟩, hyU⟩
    refine ⟨(S3.S.whitney k).framing p, ⟨p, rfl⟩, ?_⟩
    have hy' : Φ.toHomeomorph.symm (Φ ((S3.S.whitney k).framing p)) ∈ U := hyU
    rwa [Φ.toHomeomorph.symm_apply_apply] at hy'
  let S' : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill) :=
    S3.S.withWhitney W'
      (fun k => by rw [hW'_rng k]; exact hΦ_small k)
      hW'_lf
      (fun k p => swarmW09B_postcompose_disc_bij_fderiv (S3.S.whitney k) Φ (hΦ_bW k) hΦ_obs
        (S3.S.whitney_bij_fderiv k) p)
      (fun k x y hne hEq => S3.S.whitney_dp_open k x y hne (Φ.injective hEq))
      (fun k => (S3.S.whitney_finite_dp k).subset fun p hp => ⟨hp.1, Φ.injective hp.2⟩)
  have hcp0_ball4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  have hΦ_q (k : S3.S.κ) : Φ (S3.pkg.q k) = S3.pkg.q k := by
    rw [S3.pkg.q_eq k]
    exact hΦ_ball4 k _ (Metric.ball_subset_closedBall hcp0_ball4)
  -- Transfer `S3.pkg.CC`, `S3.pushTubes`, `S3.charts`, and `S3.pkg` to `S'` (all fields definitionally `rfl`!):
  let CC' : SwarmW07CleanCornerChart S' (stage4PieceRadius_A3 η_fill) S3.cornerSide := {
    chart := S3.pkg.CC.chart
    clean := S3.pkg.CC.clean
    planeA := S3.pkg.CC.planeA
    planeB := S3.pkg.CC.planeB
    avoids_K_bdy := S3.pkg.CC.avoids_K_bdy
    no_other_dp := S3.pkg.CC.no_other_dp
    avoids_G := S3.pkg.CC.avoids_G
    pairwise_disjoint := S3.pkg.CC.pairwise_disjoint
    locally_finite := S3.pkg.CC.locally_finite }
  let pushTubes' : S'.Stage3FramingPushoutTubes := {
    tube := fun i => {
      base := (S3.pushTubes.tube i).base
      base_open := (S3.pushTubes.tube i).base_open
      base_subset := (S3.pushTubes.tube i).base_subset
      radius := (S3.pushTubes.tube i).radius
      radius_gt_one := (S3.pushTubes.tube i).radius_gt_one
      map := (S3.pushTubes.tube i).map
      isOpenEmbedding := (S3.pushTubes.tube i).isOpenEmbedding
      extends_framing := (S3.pushTubes.tube i).extends_framing
      fixed_on_axis := (S3.pushTubes.tube i).fixed_on_axis
      small := (S3.pushTubes.tube i).small }
    pairwise_disjoint := S3.pushTubes.pairwise_disjoint
    covers := S3.pushTubes.covers
    avoids_inner_half := S3.pushTubes.avoids_inner_half }
  have charts' : S'.OuterCollarMatchesTwistedModel := {
    moving_sheet := S3.charts.moving_sheet
    moving_frontier := S3.charts.moving_frontier
    collisions_covered := S3.charts.collisions_covered
    stationary_sheet := S3.charts.stationary_sheet
    stationary_injective := S3.charts.stationary_injective }
  let pkg' : SwarmW07CliffordPackage S' S3.cornerSide := {
    CC := CC'
    clifford := S3.pkg.clifford
    clifford_torus := S3.pkg.clifford_torus
    clifford_tubNhd := S3.pkg.clifford_tubNhd
    clifford_capA := S3.pkg.clifford_capA
    clifford_capB := S3.pkg.clifford_capB
    lift := S3.pkg.lift
    lift_eq_canonical := S3.pkg.lift_eq_canonical
    q := S3.pkg.q
    q_eq := S3.pkg.q_eq
    q_core := fun k => by
      obtain ⟨x, hx⟩ := S3.pkg.q_core k
      exact ⟨x, show Φ ((S3.S.whitney k).core x) = S3.pkg.q k by rw [hx, hΦ_q k]⟩
    q_clean := fun k l hkl ⟨x, hx⟩ =>
      S3.pkg.q_clean k l hkl ⟨x, Φ.injective (hx.trans (hΦ_q k).symm)⟩
    body_hit := fun k => by
      ext y; constructor
      · rintro ⟨hyB, x, hx⟩
        have hy_fix : Φ y = y := hΦ_body k y
          ((S3.pkg.lift k).model.toThickened.coreSurface_subset hyB)
        have hx' : (S3.S.whitney k).core x = y := Φ.injective (hx.trans hy_fix.symm)
        have : y ∈ (S3.pkg.lift k).model.toThickened.coreSurface ∩ Set.range (S3.S.whitney k).core :=
          ⟨hyB, x, hx'⟩
        rwa [S3.pkg.body_hit k] at this
      · intro hy; rw [Set.mem_singleton_iff.mp hy]
        have hmem : S3.pkg.q k ∈ (S3.pkg.lift k).model.toThickened.coreSurface ∩
            Set.range (S3.S.whitney k).core := by rw [S3.pkg.body_hit k]; exact Set.mem_singleton _
        obtain ⟨x, hx⟩ := hmem.2
        exact ⟨hmem.1, x, show Φ ((S3.S.whitney k).core x) = S3.pkg.q k by rw [hx, hΦ_q k]⟩
    body_off_diag := fun k l hkl => by
      rw [Set.disjoint_left]; rintro y hyB ⟨x, hx⟩
      have hy_fix : Φ y = y := hΦ_body k y
        ((S3.pkg.lift k).model.toThickened.coreSurface_subset hyB)
      exact Set.disjoint_left.mp (S3.pkg.body_off_diag k l hkl) hyB
        ⟨x, Φ.injective (hx.trans hy_fix.symm)⟩
    body_foreign_whitney_clear := fun k l hkl => by
      rw [Set.disjoint_left]; rintro y hyB ⟨x, hx⟩
      exact Set.disjoint_left.mp (S3.pkg.body_foreign_whitney_clear k l hkl) hyB
        ⟨x, Φ.injective (hx.trans (hΦ_body k y hyB).symm)⟩
    body_own_whitney_model := fun k => by
      rintro y ⟨⟨x, hx⟩, hyBP⟩
      have hy_fix : Φ y = y := by
        rcases hyBP with hyB | hyP
        · exact hΦ_body k y hyB
        · exact hΦ_punc k y hyP
      exact S3.pkg.body_own_whitney_model k ⟨⟨x, Φ.injective (hx.trans hy_fix.symm)⟩, hyBP⟩
    body_transverse := fun k => by
      obtain ⟨x, hx, hq, htr⟩ := S3.pkg.body_transverse k
      refine ⟨x, show Φ ((S3.S.whitney k).core x) = S3.pkg.q k by rw [hx, hΦ_q k], hq, ?_⟩
      let β : Euc 2 → M := fun u => (S3.pkg.CC.chart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))
      let C := (S3.pkg.CC.chart k).chart
      let U4 : Set M := C.e.source ∩ C.e ⁻¹' Metric.ball C.center (4 * C.scale)
      have hU4_open : IsOpen U4 :=
        C.e.continuousOn.isOpen_inter_preimage C.e.open_source
          (Metric.isOpen_ball (x := C.center) (ε := 4 * C.scale))
      have hU4_sub : U4 ⊆ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
        rintro y ⟨hy_src, hy_ball⟩
        let z : Euc4 := C.scale⁻¹ • (C.e y - C.center)
        refine ⟨z, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr C.scale_pos.le)]
          have hd : ‖C.e y - C.center‖ < 4 * C.scale := by
            simpa [dist_eq_norm] using Metric.mem_ball.mp hy_ball
          rw [inv_mul_le_iff₀ C.scale_pos]; linarith
        · change C.e.symm (C.center + C.scale • (C.scale⁻¹ • (C.e y - C.center))) = y
          rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel]
          exact C.e.left_inv hy_src
      have hq_U4 : discCoreMap4D (S3.S.whitney k) x.1 ∈ U4 := by
        rw [discCoreMap4D_eq_core, hx, hq]
        have htgt : C.center + C.scale • DiffTop.cliffordParam 1 (0, 0) ∈ C.e.target :=
          C.closedBall_subset_target (Metric.ball_subset_closedBall (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg C.scale_pos.le]
            have hlt4 : ‖DiffTop.cliffordParam 1 (0, 0)‖ < 4 := mem_ball_zero_iff.mp hcp0_ball4
            have hsc := (S3.pkg.CC.chart k).scale_four
            nlinarith [C.scale_pos]))
        refine ⟨C.e.map_target htgt, ?_⟩
        change C.e (C.e.symm (C.center + C.scale • DiffTop.cliffordParam 1 (0, 0))) ∈
          Metric.ball C.center (4 * C.scale)
        rw [C.e.right_inv htgt, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg C.scale_pos.le]
        have hlt4 : ‖DiffTop.cliffordParam 1 (0, 0)‖ < 4 := mem_ball_zero_iff.mp hcp0_ball4
        nlinarith [C.scale_pos]
      have hW_ev : (Φ ∘ discCoreMap4D (S3.S.whitney k)) =ᶠ[𝓝 x.1] discCoreMap4D (S3.S.whitney k) := by
        filter_upwards [(hU4_open.preimage (swarmW03_contMDiff_discCoreMap4D (S3.S.whitney k)).continuous).mem_nhds hq_U4]
          with u hu
        obtain ⟨z, hz, hzEq⟩ := hU4_sub hu
        change Φ (discCoreMap4D (S3.S.whitney k) u) = discCoreMap4D (S3.S.whitney k) u
        rw [← hzEq]; exact hΦ_ball4 k z hz
      change IsManifoldTransverseAt 4 (Φ ∘ discCoreMap4D (S3.S.whitney k)) β x.1 0
      intro hEq
      have hpt : (Φ ∘ discCoreMap4D (S3.S.whitney k)) x.1 = discCoreMap4D (S3.S.whitney k) x.1 :=
        hW_ev.self_of_nhds
      let e := chartAt Euc4 ((Φ ∘ discCoreMap4D (S3.S.whitney k)) x.1)
      change LinearMap.range (fderiv ℝ (e ∘ (Φ ∘ discCoreMap4D (S3.S.whitney k))) x.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ β) 0).toLinearMap = ⊤
      rw [(hW_ev.fun_comp e).fderiv_eq]
      simpa only [e, hpt] using htr (hpt.symm.trans hEq)
    body_pw := S3.pkg.body_pw
    puncture_avoids_whitney := fun k => by
      rw [Set.disjoint_left]; rintro y hyP hyW
      obtain ⟨l, x, hx⟩ := Set.mem_iUnion.mp hyW
      exact Set.disjoint_left.mp (S3.pkg.puncture_avoids_whitney k) hyP
        (Set.mem_iUnion.mpr ⟨l, x, Φ.injective (hx.trans (hΦ_punc k y hyP).symm)⟩)
    puncture_foreign_clear := S3.pkg.puncture_foreign_clear
    body_collar_clear := S3.pkg.body_collar_clear
    puncture_collar_clear := S3.pkg.puncture_collar_clear
    meridianA_unique_hit := S3.pkg.meridianA_unique_hit
    meridianB_unique_hit := S3.pkg.meridianB_unique_hit }
  exact {
    S := S'
    pushTubes := pushTubes'
    charts := charts'
    excision := S3.excision
    collarDomain := S3.collarDomain
    collarExt := S3.collarExt
    collarDomain_open := S3.collarDomain_open
    collarDomain_contains := S3.collarDomain_contains
    collarExt_smooth := S3.collarExt_smooth
    collarExt_regular := S3.collarExt_regular
    collarExt_eq := S3.collarExt_eq
    inner_match := fun k p hp => by
      have h1 := S3.inner_match k p hp
      change (S3.S.outerCollar k).collarMap p = Φ ((S3.S.whitney k).framing (preparedInnerHandle p hp))
      rw [← h1, hΦ_col k _ ⟨p, rfl⟩]
    central_core_clear := fun k x hx ⟨p, hp, hpEq⟩ => by
      have hcol_fix : Φ ((S3.S.outerCollar k).collarMap p) = (S3.S.outerCollar k).collarMap p :=
        hΦ_col k _ ⟨p, rfl⟩
      have hEq : (S3.S.whitney k).core x = (S3.S.outerCollar k).collarMap p :=
        Φ.injective (hpEq.symm.trans hcol_fix.symm)
      exact S3.central_core_clear k x hx ⟨p, hp, hEq.symm⟩
    foreign_core_clear := fun k l hkl => by
      rw [Set.disjoint_left]; rintro y ⟨x, hx⟩ hyC
      exact Set.disjoint_left.mp (S3.foreign_core_clear k l hkl)
        ⟨x, Φ.injective (hx.trans (hΦ_col l y hyC).symm)⟩ hyC
    bandStart := S3.bandStart
    bandStart_pos := S3.bandStart_pos
    bandStart_lt_half := S3.bandStart_lt_half
    band_regular_injective := fun k p q hp hq hnz hEq =>
      S3.band_regular_injective k p q hp hq hnz (Φ.injective hEq)
    band_own_clear := fun k p hp1 hp2 ⟨q, hq, hqEq⟩ => by
      have hcol_fix := hΦ_col k _ ⟨q, rfl⟩
      exact S3.band_own_clear k p hp1 hp2 ⟨q, hq, (Φ.injective (hqEq.symm.trans hcol_fix.symm)).symm⟩
    band_foreign_clear := fun k l hkl p hp hmem => by
      change Φ ((S3.S.whitney k).framing p) ∈ Set.range (S3.S.outerCollar l).collarMap at hmem
      have hcol_fix := hΦ_col l _ hmem
      have heq : (S3.S.whitney k).framing p = Φ ((S3.S.whitney k).framing p) :=
        Φ.injective hcol_fix.symm
      exact S3.band_foreign_clear k l hkl p hp (heq ▸ hmem)
    whitney_transverse := fun k l x y hne =>
      swarmW09B_postcompose_disc_transverse (S3.S.whitney k) (S3.S.whitney l) Φ
        (hΦ_bW k) hΦ_obs (hΦ_bW l) hΦ_obs x.1 y.1 (S3.whitney_transverse k l x y hne)
    whitney_no_triple := fun k l m x y z h12 h13 h23 hE1 hE2 =>
      S3.whitney_no_triple k l m x y z h12 h13 h23 (Φ.injective hE1) (Φ.injective hE2)
    cornerSide := S3.cornerSide
    pkg := pkg'
    private_hit_room := fun k => by
      obtain ⟨x, hx, hpos, hlt, huniq⟩ := S3.private_hit_room k
      refine ⟨x, show Φ ((S3.S.whitney k).core x) = S3.pkg.q k by rw [hx, hΦ_q k], hpos, hlt,
        fun l y hy => huniq l y (Φ.injective (hy.trans (hΦ_q k).symm))⟩ }

end Stage3Sliding

/-! ## Section 4: Turnkey `SwarmLiftedContraction` Adapter -/

section ContractionAdapter

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- **Turnkey Contraction Lift on `SwarmW09Stage3Package`**: given ANY regular `M_B` agreeing with
`(S3.pkg.lift k).meridianB.framing` on `{1/2 ≤ ‖p.1‖}`, clear of `stage3WhitneyObstacle P S3.S.F'`,
clear of all Whitney cores on `swarmContractionOffset s`, and having combined control diameter
`≤ stage4PieceRadius_A3 η_fill` with the Clifford tubular neighborhood, unconditionally emits a
`SwarmLiftedContraction` with `contraction_clear`, `contraction_small`, `contraction_unique_hit`,
and full `bij_fderiv` regularity! -/
theorem swarmW09C_exists_contraction_of_meridianB
    (S3 : SwarmW09Stage3Package η_fill P) (k : S3.S.κ)
    (M_B : CInfFramedDisc (preparedWeakenBoundary
      ((S3.pkg.lift k).model.toThickened.basisB
        ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle S3.S)))
    (hMB_collar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = (S3.pkg.lift k).meridianB.framing p)
    (hMB_clear : Disjoint (Set.range M_B.framing) (stage3WhitneyObstacle P S3.S.F'))
    (hMB_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (M_B.extMap (handleToEuc4 p)) ∘ M_B.extMap) (handleToEuc4 p)))
    (hMB_disj_W : ∀ (s : Bool) (u : ClosedD2) (l : S3.S.κ) (y : ClosedD2),
      (S3.S.whitney l).core y ≠ M_B.framing (u, swarmContractionOffset s))
    (hSmall : HasControlDiameter r (stage4PieceRadius_A3 η_fill)
      (Set.range M_B.framing ∪
        (S3.pkg.CC.chart k).chart.scaledEmbed ''
          (Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1))) :
    ∃ (L : SwarmLiftedContraction (S3.pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S3.S)
        (S3.pkg.lift k) M_B),
      Disjoint (Set.range L.sphere.framing) (stage3WhitneyObstacle P S3.S.F') ∧
      HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range L.sphere.framing) ∧
      (∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (L.sphere.framing (x, v)) ∘ sphereLocalFramedMap4D L.sphere x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
      (∃ (x : ClosedD2) (u : SphereS2),
        (S3.S.whitney k).core x = L.sphere.core u ∧
        IsManifoldTransverseAt 4 (discCoreMap4D (S3.S.whitney k))
          (fun v : Euc 2 => L.sphere.extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0))
          x.1 0 ∧
        ∀ l y v, (S3.S.whitney l).core y = L.sphere.core v → l = k ∧ y = x ∧ v = u) := by
  have hL_eq : S3.pkg.lift k = S3.pkg.CC.cliffordModel k := S3.pkg.lift_eq_canonical k
  have hcol_model : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = (S3.pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
    fun p hp => (hMB_collar p hp).trans (S3.pkg.rawMeridianB_framing_eq_model k p)
  have hEx : Nonempty (SwarmLiftedContraction (S3.pkg.CC.chart k).chart
      (swarmW05_K_subset_obstacle S3.S) (S3.pkg.lift k) M_B) := by
    revert M_B hMB_collar hMB_clear hMB_bij hMB_disj_W hSmall hcol_model
    rw [hL_eq]
    intro M_B _ _ _ _ _ hcol_model
    exact exists_swarmLiftContraction (S3.pkg.CC.chart k).chart (S3.pkg.CC.chart k).scale_four
      (swarmW05_K_subset_obstacle S3.S) (S3.pkg.CC.body_clear k) (S3.pkg.CC.puncture_clear k)
      M_B hcol_model
  obtain ⟨L⟩ := hEx
  have hTub_sub : Set.range L.sphere.framing ⊆
      Set.range M_B.framing ∪
        (S3.pkg.CC.chart k).chart.scaledEmbed ''
          (Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1) :=
    L.framing_subset.trans (Set.union_subset_union_left _ (Set.image_subset_range _ _))
  have hTub_clear : Disjoint
      ((S3.pkg.CC.chart k).chart.scaledEmbed ''
        (Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1))
      (stage3WhitneyObstacle P S3.S.F') := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hz2, hzT⟩, rfl⟩ hobs
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2)
    have hAB := S3.pkg.CC.clean k z hz4 hobs
    exact Set.disjoint_left.mp (DiffTop.cliffordTubularNhd_disjoint_planes (r := 1) (by norm_num))
      hzT hAB
  exact ⟨L, (hMB_clear.union_left hTub_clear).mono_left hTub_sub,
    hSmall.mono hTub_sub,
    L.regular_of_MB_regular hMB_bij,
    swarmW09B_contraction_unique_hit_of_stage3Package S3 k M_B L hMB_disj_W⟩

end ContractionAdapter

#print axioms swarmW09C_distinctPair_of_split
#print axioms swarmW09C_selfPair_of_split
#print axioms swarmW09C_assemble_v4_canon
#print axioms swarmW09C_p1aWhitneyCompletionHyp_v4_canon_of_aligned
#print axioms swarmW09C_GG_ne_balanced_of_core_eq
#print axioms swarmW09C_GG_self_balanced_of_core_eq
#print axioms swarmW09C_involution_of_isAlgebraicallyBalanced
#print axioms swarmW09C_stage3Package_postcompose
#print axioms swarmW09C_exists_contraction_of_meridianB

end Poincare4DModern.Core
