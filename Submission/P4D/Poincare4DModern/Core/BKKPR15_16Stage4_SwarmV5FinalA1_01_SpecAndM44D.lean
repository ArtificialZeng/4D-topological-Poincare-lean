import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02_UnifiedBaseAndM14D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #70 — Final Spec Amendment **A1** Freeze & M4 Closure (`SwarmV5FinalA1_01_SpecAndM44D`)

Implements Claude Lead's **one and only final specification amendment (`A1`)** approved in
`coord_lead/W2/CLAUDE_LEAD_MSG_07.md` §1:
1. **ZERO edits** to `SwarmV5FinalBase`, `SwarmV5FinalM1Pre`, `SwarmV5BaseR3_*`, or any existing
   frozen file. Reuses the Claude-gated unconditional theorem
   `Poincare4DModern.Core.swarmV5Final_exists_base_and_m1` (`visited = 59,704`) **verbatim**.
2. **ONLY 2 fields** of `SwarmV5FinalM2` are amended in `SwarmV5FinalM2_A1`:
   - `sym_pair_fill_U`: `swarmV5SphereCoreAt` (at `0`) replaced by `sphereLocalCoreMap4D` (at
     `sphereLocalCoord4D`), and `HasControlDiameter r η_fill` replaced by
     `HasControlDiameter r (swarmW12FineFillRadius η_fill)` (`= chainControlRadius η_fill 3 _`);
   - `sym_pair_fill_sym`: `swarmV5SphereCoreAt` (at `0`) replaced by `sphereLocalCoreMap4D` (at
     `sphereLocalCoord4D`), and `HasControlDiameter r η_fill` replaced by
     `HasControlDiameter r (swarmW12FineFillRadius η_fill)`.
   These two fields match `#68`'s `SwarmV5FinalM2SymFillRepaired` character-for-character,
   simultaneously eliminating `#67`'s `northPoleS2` sign-jump `IsEmpty` obstructions and `#68`'s
   zero-headroom `η_fill` chaining obstruction while staying strictly weaker than `#48 v2`'s
   `stage4PieceRadius_A3 η_fill` ribbon-filler scale (`Part2C0b2`).
3. Provides the shared 35-field forgetful record `SwarmV5FinalM2Core` (`toM2Core`, `ofCore`) plus
   `S3'`, `cap_whitney_hit_lt_half`, `cap_whitney_hit_lt_band`, `sym_small_fineFill`, and the
   exact scale-headroom lemmas so `#68` (M3) and `#69`/`#48 v2` (M2) plug directly into
   `SwarmV5FinalM2_A1`.
4. Proves and exports **`swarmV5Final_m4_A1_p1aWhitneyCompletionHyp_v5_canon_of_M2_M3`**.

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section FinalSpecA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Shared 35-Field Core (`SwarmV5FinalM2Core fb pre`)**:
The exact 35 unamended fields common to `SwarmV5FinalM2` and `SwarmV5FinalM2_A1` (all 22 `Part2A`
fields + 4 `pre.build_sym` framing clearances + the first 9 linear `#65` M2 fields, omitting only
`sym_pair_fill_U` and `sym_pair_fill_sym`). Allows M2/M3 geometric helpers that do not inspect
Clause-6 pair fillings to interoperate cleanly between the original and `A1` records. -/
structure SwarmV5FinalM2Core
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
  sym_framing_sub_env : ∀ k, Set.range (sym k).sphere.framing ⊆ pre.closedEnvelope k
  sym_avoid_bodyObs : ∀ k, Disjoint (Set.range (sym k).sphere.framing) fb.B.S3.pkg.bodyObstacle_v4
  sym_avoid_collar : ∀ k l,
    Disjoint (Set.range (sym k).sphere.framing) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  sym_avoid_outer_meridian : ∀ k l (b : Bool),
    Disjoint (Set.range (sym k).sphere.framing)
      (fb.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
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

/-- **Final Spec Amendment A1 — Strictly-Linear M2 Output (`SwarmV5FinalM2_A1 fb pre`)**:
Verbatim identical to `SwarmV5FinalM2 fb pre` (`SwarmV5BaseR3_02A_UnifiedSpec4D.lean:657-784`)
EXCEPT for the two surgical repairs approved in `CLAUDE_LEAD_MSG_07.md` §1:
- `sym_pair_fill_U`: `sphereLocalCoreMap4D` at `sphereLocalCoord4D` + `swarmW12FineFillRadius η_fill`;
- `sym_pair_fill_sym`: `sphereLocalCoreMap4D` at `sphereLocalCoord4D` + `swarmW12FineFillRadius η_fill`. -/
structure SwarmV5FinalM2_A1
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
  -- `#65`'s 9 unamended linear M2 fields:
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
  -- **A1 Amended Field #1** (verbatim `SwarmV5FinalM2SymFillRepaired.sym_pair_fill_U_repaired`):
  sym_pair_fill_U : ∀ k l (b : Bool),
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
    let gMap : Euc 2 → M := if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
    ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere (inv p).1.1) gMap
          (sphereLocalCoord4D (inv p).1.1) (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere p.1.1) gMap
          (sphereLocalCoord4D p.1.1) p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
        ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γS (swarmV5FinalBdyParam z))
          else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D))
  -- **A1 Amended Field #2** (verbatim `SwarmV5FinalM2SymFillRepaired.sym_pair_fill_sym_repaired`):
  sym_pair_fill_sym : ∀ k l,
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(SphereS2, M) := (sym l).sphere.core
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere (inv p).1.1)
          (sphereLocalCoreMap4D (sym l).sphere (inv p).1.2)
          (sphereLocalCoord4D (inv p).1.1) (sphereLocalCoord4D (inv p).1.2)) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere p.1.1)
          (sphereLocalCoreMap4D (sym l).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
        γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γ1 (swarmV5FinalBdyParam z))
          else g (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D))

/-- Forgetful projection from `SwarmV5FinalM2_A1` to the shared 35-field core. -/
def SwarmV5FinalM2_A1.toM2Core
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) : SwarmV5FinalM2Core fb pre where
  ε_sym := m2.ε_sym
  hε_pos := m2.hε_pos
  hε_le := m2.hε_le
  hε_le_ηM := m2.hε_le_ηM
  sym := m2.sym
  sym_framing_sub_env := m2.sym_framing_sub_env
  sym_avoid_bodyObs := m2.sym_avoid_bodyObs
  sym_avoid_collar := m2.sym_avoid_collar
  sym_avoid_outer_meridian := m2.sym_avoid_outer_meridian
  W' := m2.W'
  hW'_bij := m2.hW'_bij
  hW'_band_eq := m2.hW'_band_eq
  hW'_band_core_clear := m2.hW'_band_core_clear
  hW'_dp_open := m2.hW'_dp_open
  hW'_finite_dp := m2.hW'_finite_dp
  hW'_small := m2.hW'_small
  hW'_lf := m2.hW'_lf
  hW'_central_collar := m2.hW'_central_collar
  hW'_foreign_collar := m2.hW'_foreign_collar
  hW'_q_ev := m2.hW'_q_ev
  hW'_own_bodyPunc := m2.hW'_own_bodyPunc
  hW'_foreign_bodyPunc := m2.hW'_foreign_bodyPunc
  hW'_transverse := m2.hW'_transverse
  hW'_no_triple := m2.hW'_no_triple
  hW'_outer_meridian_disj := m2.hW'_outer_meridian_disj
  sym_hit_unique := m2.sym_hit_unique
  sym_off_diag := m2.sym_off_diag
  cap_whitney_transverse := m2.cap_whitney_transverse
  hW'_env_small_fine := m2.hW'_env_small_fine
  hW'_band_self_avoid := m2.hW'_band_self_avoid
  hW'_bodyDisc_eq := m2.hW'_bodyDisc_eq
  cap_avoid_W'_dp := m2.cap_avoid_W'_dp
  W'_avoid_U_segs := m2.W'_avoid_U_segs
  W'_avoid_U_M_par_hits := m2.W'_avoid_U_M_par_hits
  sym_model_disj_own_caps := m2.sym_model_disj_own_caps
  sym_transverse_U_caps := m2.sym_transverse_U_caps
  sym_transverse_sym := m2.sym_transverse_sym

/-- Forgetful projection from unamended `SwarmV5FinalM2` to the shared 35-field core. -/
def SwarmV5FinalM2.toM2Core
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) : SwarmV5FinalM2Core fb pre where
  ε_sym := m2.ε_sym
  hε_pos := m2.hε_pos
  hε_le := m2.hε_le
  hε_le_ηM := m2.hε_le_ηM
  sym := m2.sym
  sym_framing_sub_env := m2.sym_framing_sub_env
  sym_avoid_bodyObs := m2.sym_avoid_bodyObs
  sym_avoid_collar := m2.sym_avoid_collar
  sym_avoid_outer_meridian := m2.sym_avoid_outer_meridian
  W' := m2.W'
  hW'_bij := m2.hW'_bij
  hW'_band_eq := m2.hW'_band_eq
  hW'_band_core_clear := m2.hW'_band_core_clear
  hW'_dp_open := m2.hW'_dp_open
  hW'_finite_dp := m2.hW'_finite_dp
  hW'_small := m2.hW'_small
  hW'_lf := m2.hW'_lf
  hW'_central_collar := m2.hW'_central_collar
  hW'_foreign_collar := m2.hW'_foreign_collar
  hW'_q_ev := m2.hW'_q_ev
  hW'_own_bodyPunc := m2.hW'_own_bodyPunc
  hW'_foreign_bodyPunc := m2.hW'_foreign_bodyPunc
  hW'_transverse := m2.hW'_transverse
  hW'_no_triple := m2.hW'_no_triple
  hW'_outer_meridian_disj := m2.hW'_outer_meridian_disj
  sym_hit_unique := m2.sym_hit_unique
  sym_off_diag := m2.sym_off_diag
  cap_whitney_transverse := m2.cap_whitney_transverse
  hW'_env_small_fine := m2.hW'_env_small_fine
  hW'_band_self_avoid := m2.hW'_band_self_avoid
  hW'_bodyDisc_eq := m2.hW'_bodyDisc_eq
  cap_avoid_W'_dp := m2.cap_avoid_W'_dp
  W'_avoid_U_segs := m2.W'_avoid_U_segs
  W'_avoid_U_M_par_hits := m2.W'_avoid_U_M_par_hits
  sym_model_disj_own_caps := m2.sym_model_disj_own_caps
  sym_transverse_U_caps := m2.sym_transverse_U_caps
  sym_transverse_sym := m2.sym_transverse_sym

/-- Assemble `SwarmV5FinalM2_A1` from `core : SwarmV5FinalM2Core fb pre` plus the 2 A1 Clause-6
fill obligations. -/
def SwarmV5FinalM2_A1.ofCore
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (core : SwarmV5FinalM2Core fb pre)
    (hFillU : ∀ k l (b : Bool),
      let f : C(SphereS2, M) := (core.sym k).sphere.core
      let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
      let gMap : Euc 2 → M := if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
      ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p, decide (0 < manifoldTransverseSign4D P.orient
            (sphereLocalCoreMap4D (core.sym k).sphere (inv p).1.1) gMap
            (sphereLocalCoord4D (inv p).1.1) (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (sphereLocalCoreMap4D (core.sym k).sphere p.1.1) gMap
            (sphereLocalCoord4D p.1.1) p.1.2.1))) ∧
        (∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
          ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
          γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
          γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
          (∀ t, γS t ≠ symHitPole) ∧
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            if 0 ≤ z.1 1 then f (γS (swarmV5FinalBdyParam z))
            else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
          Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D)))
    (hFillSym : ∀ k l,
      let f : C(SphereS2, M) := (core.sym k).sphere.core
      let g : C(SphereS2, M) := (core.sym l).sphere.core
      ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} →
          {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p, decide (0 < manifoldTransverseSign4D P.orient
            (sphereLocalCoreMap4D (core.sym k).sphere (inv p).1.1)
            (sphereLocalCoreMap4D (core.sym l).sphere (inv p).1.2)
            (sphereLocalCoord4D (inv p).1.1) (sphereLocalCoord4D (inv p).1.2)) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (sphereLocalCoreMap4D (core.sym k).sphere p.1.1)
            (sphereLocalCoreMap4D (core.sym l).sphere p.1.2)
            (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)))) ∧
        (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
          ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
          γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
          γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
          γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
          γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
          (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            if 0 ≤ z.1 1 then f (γ1 (swarmV5FinalBdyParam z))
            else g (γ2 (swarmV5FinalBdyParam z))) ∧
          Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D))) :
    SwarmV5FinalM2_A1 fb pre where
  ε_sym := core.ε_sym
  hε_pos := core.hε_pos
  hε_le := core.hε_le
  hε_le_ηM := core.hε_le_ηM
  sym := core.sym
  sym_framing_sub_env := core.sym_framing_sub_env
  sym_avoid_bodyObs := core.sym_avoid_bodyObs
  sym_avoid_collar := core.sym_avoid_collar
  sym_avoid_outer_meridian := core.sym_avoid_outer_meridian
  W' := core.W'
  hW'_bij := core.hW'_bij
  hW'_band_eq := core.hW'_band_eq
  hW'_band_core_clear := core.hW'_band_core_clear
  hW'_dp_open := core.hW'_dp_open
  hW'_finite_dp := core.hW'_finite_dp
  hW'_small := core.hW'_small
  hW'_lf := core.hW'_lf
  hW'_central_collar := core.hW'_central_collar
  hW'_foreign_collar := core.hW'_foreign_collar
  hW'_q_ev := core.hW'_q_ev
  hW'_own_bodyPunc := core.hW'_own_bodyPunc
  hW'_foreign_bodyPunc := core.hW'_foreign_bodyPunc
  hW'_transverse := core.hW'_transverse
  hW'_no_triple := core.hW'_no_triple
  hW'_outer_meridian_disj := core.hW'_outer_meridian_disj
  sym_hit_unique := core.sym_hit_unique
  sym_off_diag := core.sym_off_diag
  cap_whitney_transverse := core.cap_whitney_transverse
  hW'_env_small_fine := core.hW'_env_small_fine
  hW'_band_self_avoid := core.hW'_band_self_avoid
  hW'_bodyDisc_eq := core.hW'_bodyDisc_eq
  cap_avoid_W'_dp := core.cap_avoid_W'_dp
  W'_avoid_U_segs := core.W'_avoid_U_segs
  W'_avoid_U_M_par_hits := core.W'_avoid_U_M_par_hits
  sym_model_disj_own_caps := core.sym_model_disj_own_caps
  sym_transverse_U_caps := core.sym_transverse_U_caps
  sym_transverse_sym := core.sym_transverse_sym
  sym_pair_fill_U := hFillU
  sym_pair_fill_sym := hFillSym

/-- Canonical transported `SwarmW09Stage3Package` built from `core : SwarmV5FinalM2Core fb pre`. -/
def SwarmV5FinalM2Core.S3'
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (core : SwarmV5FinalM2Core fb pre) :
    SwarmW09Stage3Package η_fill P :=
  swarmW13_transport_stage3Package_of_localPatches fb.B core.W'
    core.hW'_bij core.hW'_band_eq core.hW'_band_core_clear core.hW'_dp_open core.hW'_finite_dp
    core.hW'_small core.hW'_lf core.hW'_central_collar core.hW'_foreign_collar
    core.hW'_q_ev core.hW'_own_bodyPunc core.hW'_foreign_bodyPunc core.hW'_transverse core.hW'_no_triple

/-- Canonical transported `SwarmW09Stage3Package` built from `m2 : SwarmV5FinalM2_A1 fb pre` via
`swarmW13_transport_stage3Package_of_localPatches`. Definitionally equal to `m2.toM2Core.S3'`. -/
def SwarmV5FinalM2_A1.S3'
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) :
    SwarmW09Stage3Package η_fill P :=
  swarmW13_transport_stage3Package_of_localPatches fb.B m2.W'
    m2.hW'_bij m2.hW'_band_eq m2.hW'_band_core_clear m2.hW'_dp_open m2.hW'_finite_dp
    m2.hW'_small m2.hW'_lf m2.hW'_central_collar m2.hW'_foreign_collar
    m2.hW'_q_ev m2.hW'_own_bodyPunc m2.hW'_foreign_bodyPunc m2.hW'_transverse m2.hW'_no_triple

lemma SwarmV5FinalM2_A1.S3'_eq_core
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) :
    m2.S3' = m2.toM2Core.S3' := rfl

lemma SwarmV5FinalM2.S3'_eq_core
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) :
    m2.S3' = m2.toM2Core.S3' := rfl

lemma SwarmV5FinalM2_A1.cap_whitney_hit_lt_half
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k l : fb.B.S3.S.κ) (b : Bool) (x y : ClosedD2)
    (hHit : swarmV5FinalUCore fb k b x = (m2.W' l).core y) :
    ‖(x : Euc 2)‖ < 1 / 2 := by
  by_contra hge; push Not at hge
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hout : swarmV5FinalUCore fb k b x = fb.B.S3.pkg.rawMeridianFraming k b p0 := by
    cases b
    · exact fb.U.meridianA_tubed_outer_eq k p0 hge
    · exact fb.U.meridianB_tubed_outer_eq k p0 hge
  exact Set.disjoint_left.mp (m2.hW'_outer_meridian_disj k l b) ⟨y, hHit.symm.trans hout⟩ ⟨p0, hge, rfl⟩

lemma SwarmV5FinalM2_A1.cap_whitney_hit_lt_band
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k l : fb.B.S3.S.κ) (b : Bool) (x y : ClosedD2)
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

/-- `stage4PieceRadius_A3 η_fill ≤ swarmW12FineFillRadius η_fill` (matching `#68`'s
`swarmV5FinalM3_stage4Piece_le_fineFill`), bridging `#48 v2`'s local ribbon fillers directly to A1. -/
lemma swarmV5FinalA1_stage4Piece_le_fineFill (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 η_fill t ≤ swarmW12FineFillRadius η_fill t := by
  have h1 : stage4PieceRadius_A3 η_fill t ≤ stage4GropeTargetRadius_A3 η_fill t :=
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  have h2 : stage4GropeTargetRadius_A3 η_fill t ≤
      p1aRebasedOuterRadius (swarmW12FineFillRadius η_fill) t :=
    swarmW12_gropeTarget_le_rebasedOuter_fine η_fill t
  have h3 : p1aRebasedOuterRadius (swarmW12FineFillRadius η_fill) t ≤
      swarmW12FineFillRadius η_fill t :=
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  exact h1.trans (h2.trans h3)

/-- Every symmetric contraction sphere framing of `m2 : SwarmV5FinalM2_A1 fb pre` has control
diameter `< swarmW12FineFillRadius η_fill` (giving M3 full 3-link star-union headroom into `η_fill`). -/
lemma SwarmV5FinalM2_A1.sym_small_fineFill
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) :
    HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range (m2.sym k).sphere.framing) :=
  hasControlDiameter_mono_radius
    (fun t => (chainControlRadius_le_self _ (by omega) t).trans
      (swarmV5FinalA1_stage4Piece_le_fineFill η_fill t))
    ((pre.env_small k).mono (m2.sym_framing_sub_env k))

/-- **Final Gateable Strictly-Linear M2 Hypothesis — Amendment A1 (`SwarmV5FinalM2Hyp_A1`)**. -/
def SwarmV5FinalM2Hyp_A1 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb),
    Nonempty (SwarmV5FinalM2_A1 fb pre)

/-- **Final Gateable Strictly-Linear M3 Hypothesis — Amendment A1 (`SwarmV5FinalM3Hyp_A1`)**. -/
def SwarmV5FinalM3Hyp_A1 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre),
    Nonempty (SwarmV5TubedCapsPackage m2.S3')

/-- **Flagship Theorem A1-M4 (`swarmV5Final_m4_A1_p1aWhitneyCompletionHyp_v5_canon_of_M2_M3`)**:
Final Frontier #2 M4 master closure under Claude-approved Spec Amendment **A1**, reusing the
independently Claude-gated unconditional theorem `swarmV5Final_exists_base_and_m1` (`59,704`)
**verbatim**. Only `SwarmV5FinalM2Hyp_A1` and `SwarmV5FinalM3Hyp_A1` remain to prove literal
`P1AWhitneyCompletionHyp_v5_canon`! -/
theorem swarmV5Final_m4_A1_p1aWhitneyCompletionHyp_v5_canon_of_M2_M3
    (hM2 : SwarmV5FinalM2Hyp_A1)
    (hM3 : SwarmV5FinalM3Hyp_A1) :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, ⟨pre⟩⟩ := swarmV5Final_exists_base_and_m1 η_fill P A
  obtain ⟨m2⟩ := hM2 η_fill P A fb pre
  obtain ⟨caps⟩ := hM3 η_fill P A fb pre m2
  exact ⟨m2.S3', fb.B.hcoreF, fun i => by change (fb.B.S3.S.G' i).core = _; rw [fb.B.hG_eq], ⟨caps⟩⟩

end FinalSpecA1

#print axioms swarmV5Final_m4_A1_p1aWhitneyCompletionHyp_v5_canon_of_M2_M3

end Poincare4DModern.Core
