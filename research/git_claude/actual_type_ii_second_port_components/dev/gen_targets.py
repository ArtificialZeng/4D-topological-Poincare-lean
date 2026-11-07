#!/usr/bin/env python3
"""Generate the two frozen raw entries and their two independent full literals for
CL-ACTUAL-TYPE-II-SECOND-PORT-COMPONENTS (root 4aeec1ab9).

Entry A (`...BudgetTarget`) takes the explicit numeric angular margin; Entry B (`...Target`) takes the actual disjunct.
Both share ONE conclusion block, byte-identical, so they state the same mathematical conclusions. The full literals
expand every owned helper (this task's `secondInputAngle`, the descendant packet's `liftVertex`/`compW`, the meridian
packet's `conjIf`/`hatchMap`/`hatchAngle`/`parentSign`/`diskUinv`, the ramified packet's `phaseLift`/`phaseBudget`/
`dFac`/`hatchAlpha`/`sigmaOf`) into local `let`s with their literal values, and keep upstream originals."""
import pathlib

S = pathlib.Path(__file__).resolve().parent.parent / 'source'

CONCLUSION = """\
    ∃ P P₂ : Bool → closedBall (0 : ℂ) 2 → Parameters,
      -- (0) the unary first port: the constant computed angle, the literal normal coordinate and its inverse
      ((θ₀ : ℝ) : Real.Angle) = -((σb : ℝ) : Real.Angle) ∧
      (∀ ξ : closedBall (0 : ℂ) 2, (P b ξ).1 = ((θ₀ : ℝ) : Real.Angle) ∧ ((P b ξ).2 : ℂ) = N ξ) ∧
      (∀ ξ : closedBall (0 : ℂ) 2,
        sourceRead T D w L (G b ξ) = toPair (stdPath T (D + 1 + 1) v₀.val (P b ξ))) ∧
      Isometry J ∧ (∀ Z : ℂ, ‖J Z‖ = ‖Z‖) ∧ (∀ ξ : ℂ, J (N ξ) = ξ) ∧ (∀ Z : ℂ, N (J Z) = Z) ∧
      -- (1) the second native parameters, the original pattern law with uniqueness, and the physical read
      (∀ (c : Bool) (η : closedBall (0 : ℂ) 2),
        (P₂ c η).1 = -((σ₂ c η : ℝ) : Real.Angle) ∧ ((P₂ c η).2 : ℂ) = c₂ c η) ∧
      (∀ (c : Bool) (η : closedBall (0 : ℂ) 2), ∃ ξ : closedBall (0 : ℂ) 2, (ξ : ℂ) = J (Z₂ c η) ∧
        G₂ c η = G b ξ ∧ stdPattern sign' k' (P₂ c η) = P b ξ ∧
        ∀ p'' : Parameters, stdPattern sign' k' p'' = P b ξ → p'' = P₂ c η) ∧
      (∀ (c : Bool) (η : closedBall (0 : ℂ) 2),
        sourceRead T D w L (G₂ c η) = toPair (stdPath T (D + 1 + (1 + 1)) u.val (P₂ c η))) ∧
      -- (2) the WHOLE refined second piece is exactly two complete source components
      K = range (G₂ false) ∪ range (G₂ true) ∧
      (range (G₂ false)).Nonempty ∧ (range (G₂ true)).Nonempty ∧
      IsCompact (range (G₂ false)) ∧ IsCompact (range (G₂ true)) ∧
      IsConnected (range (G₂ false)) ∧ IsConnected (range (G₂ true)) ∧
      Disjoint (range (G₂ false)) (range (G₂ true)) ∧
      IsClosedEmbedding (G₂ false) ∧ IsClosedEmbedding (G₂ true) ∧
      (∀ c : Bool, ∀ x ∈ range (G₂ c), connectedComponentIn K x = range (G₂ c)) ∧
      -- (3) strict nesting in the first range and in the original coarse parent
      (∀ c : Bool, range (G₂ c) ⊆ interior (range (G b)) ∧
        range (G₂ c) ⊆ interior (descPiece T D w L 0 (h, v₀))) ∧
      -- (4) the explicit quantitative source contraction of each new source disk
      (∀ (c : Bool) (η η' : closedBall (0 : ℂ) 2), dist (z₂ c η) (z₂ c η') = (ρ₁ * ρ₂) * dist η η') ∧
      (∀ (c : Bool) (η η' : closedBall (0 : ℂ) 2),
        dist (G₂ c η) (G₂ c η') ≤ (4 * wtr) * (ρ₁ * ρ₂) * dist η η') ∧
      ρ₁ = 7 / 8192 ∧ 0 < ρ₂ ∧ ρ₂ ≤ 7 / 8192"""

RAW_LETS = """\
    let a := (T.children (D + 1) v₀.val).1
    let k := (T.children (D + 1) v₀.val).2
    let sign := T.sign (D + 1) a
    let s := sign k
    let m := s ^^ true
    let a' := (T.children (D + 1 + 1) (liftVertex u)).1
    let k' := (T.children (D + 1 + 1) (liftVertex u)).2
    let n' := T.kinkCount (D + 1 + 1) a'
    let sign' := T.sign (D + 1 + 1) a'
    let s' := sign' k'
    let m' := s' ^^ true
    -- the accepted first-port maps `G_b`, literally as in the component-descendant target
    let G := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) =>
      hatchMap h (diskUinv (parentSign T D w) (hatchAngle h)
        (childA k + childC (n := T.kinkCount (D + 1) a) • conjIf m (compW b ξ)))
    -- the unary first normal coordinate `N_b` and its literal inverse `J_b`
    let θ₀ := secondInputAngle h b
    let σb := sigmaOf b (hatchAlpha h)
    let Fb := if b then AIII (hatchAlpha h) else AI (hatchAlpha h)
    let Ab : Circle := angleH ((σb : ℝ) : Real.Angle) ^ 2
    let N := fun ξ : ℂ => conjIf s (((Ab⁻¹ : Circle) : ℂ) * frameInv Fb b ξ)
    let J := fun Z : ℂ => frameMap Fb b ((Ab : ℂ) * conjIf s Z)
    -- the second-port source maps `G₂(c, η)` and native parameters `P₂(c, η)`
    let V₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) => conjIf m' (compW c η)
    let Z₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) => childA k' + childC (n := n') • V₂ c η
    let z₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) =>
      diskUinv (parentSign T D w) (hatchAngle h)
        (childA k + childC (n := T.kinkCount (D + 1) a) • conjIf m (compW b (J (Z₂ c η))))
    let G₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) => hatchMap h (z₂ c η)
    let α₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) => θ₀ - phaseLift sign' k' (V₂ c η)
    let σ₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) => sigmaOf c (α₂ c η)
    let ζ₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) =>
      frameInv (if c then AIII (α₂ c η) else AI (α₂ c η)) c η
    let c₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) =>
      conjIf s' ((((angleH ((σ₂ c η : ℝ) : Real.Angle) ^ 2)⁻¹ : Circle) : ℂ) * ζ₂ c η)
    let K := descPiece T D w L 1 (h, u) ∩ range (G b)
    let ρ₁ := childC (n := T.kinkCount (D + 1) a) * wtr
    let ρ₂ := childC (n := n') * wtr"""

LIT_LETS = """\
    let C : Bool → ℂ → ℂ := fun b z => if b then (starRingEnd ℂ) z else z
    let sw : Bool := T.sign D (T.children D w).1 (T.children D w).2
    let uh : Real.Angle := ((if h then cB else cA : ℝ) : Real.Angle)
    let q : ℂ → ℝ × ℝ :=
      if h then fun z : ℂ => (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im))
      else fun z : ℂ => ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im)
    let Uinv : ℂ → ℂ := fun Z : ℂ => ((angleH uh : Circle) : ℂ) ^ 2 * C sw Z
    let W : Bool → ℂ → ℂ := fun b ξ => (if b then -lq else lq) + (wtr : ℂ) * ξ
    let sg : Bool → ℝ → ℝ := fun b α =>
      if b then (9 * Real.pi - 3 / 4 - α) / 4 else (α + 3 * Real.pi - 3 / 4) / 4
    let αh : ℝ := if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16
    let a := (T.children (D + 1) v₀.val).1
    let k := (T.children (D + 1) v₀.val).2
    let sign := T.sign (D + 1) a
    let s := sign k
    let m := s ^^ true
    let a' := (T.children (D + 1 + 1) (Fin.cast (congrArg T.width (Nat.add_right_comm (D + 1) 1 1)) u.val)).1
    let k' := (T.children (D + 1 + 1) (Fin.cast (congrArg T.width (Nat.add_right_comm (D + 1) 1 1)) u.val)).2
    let n' := T.kinkCount (D + 1 + 1) a'
    let sign' := T.sign (D + 1 + 1) a'
    let s' := sign' k'
    let m' := s' ^^ true
    let dF' : Fin (T.kinkCount (D + 1 + 1) a') → ℂ → ℂ := fun ℓ x =>
      1 + (((7 / (32 * ((k'.val : ℝ) - (ℓ.val : ℝ)))) : ℝ) : ℂ) * x
    let φ' : ℂ → ℝ := fun x => ∑ ℓ : Fin (T.kinkCount (D + 1 + 1) a'), if ℓ = k' then 0 else
      ((phaseExponent (sign' ℓ) : ℤ) : ℝ) * Real.arctan ((dF' ℓ x).im / (dF' ℓ x).re)
    let G := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) =>
      q (Uinv (childA k + childC (n := T.kinkCount (D + 1) a) • C m (W b ξ)))
    let θ₀ : ℝ := if b then (if h then Real.pi / 8 + 15 / 64 else 15 * Real.pi / 8 + 15 / 64)
      else (if h then 7 * Real.pi / 8 + 9 / 64 else 9 * Real.pi / 8 + 9 / 64)
    let σb := sg b αh
    let Fb := if b then AIII αh else AI αh
    let Ab : Circle := angleH ((σb : ℝ) : Real.Angle) ^ 2
    let N := fun ξ : ℂ => C s (((Ab⁻¹ : Circle) : ℂ) * frameInv Fb b ξ)
    let J := fun Z : ℂ => frameMap Fb b ((Ab : ℂ) * C s Z)
    let V₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) => C m' (W c η)
    let Z₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) => childA k' + childC (n := n') • V₂ c η
    let z₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) =>
      Uinv (childA k + childC (n := T.kinkCount (D + 1) a) • C m (W b (J (Z₂ c η))))
    let G₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) => q (z₂ c η)
    let α₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) => θ₀ - φ' (V₂ c η)
    let σ₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) => sg c (α₂ c η)
    let ζ₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) =>
      frameInv (if c then AIII (α₂ c η) else AI (α₂ c η)) c η
    let c₂ := fun (c : Bool) (η : closedBall (0 : ℂ) 2) =>
      C s' ((((angleH ((σ₂ c η : ℝ) : Real.Angle) ^ 2)⁻¹ : Circle) : ℂ) * ζ₂ c η)
    let K := descPiece T D w L 1 (h, u) ∩ range (G b)
    let ρ₁ := childC (n := T.kinkCount (D + 1) a) * wtr
    let ρ₂ := childC (n := n') * wtr"""

BINDERS = """\
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (v₀ : Desc T D w 0) (u : Desc T D w 1)
    (b : Bool),
    T.kinkCount (D + 1) w = 1 →"""

RAW_ROUTE = "    (T.children (D + 1 + 1) (liftVertex u)).1 = v₀.val →"
LIT_ROUTE = ("    (T.children (D + 1 + 1) (Fin.cast (congrArg T.width (Nat.add_right_comm (D + 1) 1 1)) u.val)).1 =\n"
             "      v₀.val →")

RAW_MARGIN = """\
    let margin := min (θ₀ - (3 / 8 + 1 / 128)) (2 * Real.pi - (15 / 128 + 33 / 4096) - θ₀)
    phaseBudget k' < margin →"""
LIT_MARGIN = """\
    let B' : ℝ := ∑ ℓ : Fin (T.kinkCount (D + 1 + 1) a'), if ℓ = k' then 0 else
      238 / (2048 * |(k'.val : ℝ) - (ℓ.val : ℝ)| - 119)
    let margin := min (θ₀ - (3 / 8 + 1 / 128)) (2 * Real.pi - (15 / 128 + 33 / 4096) - θ₀)
    B' < margin →"""
RAW_CASES = "    (b = false ∧ (phaseBudget k' < 1 ∨ n' ≤ 9)) ∨ n' = 1 →"
LIT_CASES = """\
    let B' : ℝ := ∑ ℓ : Fin (T.kinkCount (D + 1 + 1) a'), if ℓ = k' then 0 else
      238 / (2048 * |(k'.val : ℝ) - (ℓ.val : ℝ)| - 119)
    (b = false ∧ (B' < 1 ∨ n' ≤ 9)) ∨ n' = 1 →"""

RAW_HEAD = '''import TypeIIComponentDescendantTarget
import TypeIIRamifiedComponents

/-!
# CL-ACTUAL-TYPE-II-SECOND-PORT-COMPONENTS: frozen raw targets (root 4aeec1ab9)

Codex root dispatched this successor (`integration 4aeec1ab9`, `CL-ACTUAL-TYPE-II-SECOND-PORT-COMPONENTS/TASK.md`).
It consumes the accepted fixed-first component descendants (`c2f89ecdc`, integrated as `dd6d2668b`), the ramified
phase, margin and arcs (`d1f1e2be4`), and the hatch meridian inverse (`b1c6638ee`). It uses the original names of
`TypeIIComponentDescendantTarget.lean` (`liftVertex`, `compW`, `Desc T D w 0/1`).

**The situation.** The first port `v₀` is unary (`T.kinkCount (D + 1) w = 1`). The depth-one vertex `u` is routed
through it (`(T.children (D + 2) (liftVertex u)).1 = v₀.val`). The first tag `b` is fixed.
- **Entry A** (`originalSecondPortComponentsBudgetTarget`) takes the explicit numeric angular margin
  `phaseBudget k′ < min (θ₀ − (3/8 + 1/128)) (2π − (15/128 + 33/4096) − θ₀)` at the computed second incoming angle
  `θ₀ = secondInputAngle h b`.
- **Entry B** (`originalSecondPortComponentsTarget`) takes the actual disjunct
  `(b = false ∧ (phaseBudget k′ < 1 ∨ n′ ≤ 9)) ∨ n′ = 1` instead.

Both entries share ONE conclusion block, so they state the same mathematical conclusions. There is no
successful-geometry premise.

**Conclusions**, for `K = descPiece T D w L 1 (h, u) ∩ range G_b` (the old refined piece with the SAME first tag `b`):
0. **The first port.** `θ₀ ≡ −σ_b`. The first parameter has the constant angle `θ₀` and the literal normal coordinate
   `N_b ξ = C_s(A_b⁻¹ · frameInv F_b b ξ)`, with the accepted first read. `J_b Z = frameMap F_b b (A_b · C_s Z)` is an
   isometry, preserves the norm, and is a two-sided inverse of `N_b` on all of `ℂ`.
1. **The second native parameter.** `P₂(c, η) = (−σ₂, C_{s′}(e(σ₂)⁻² ζ₂))`. For the first-ball point
   `ξ = J_b (Z₂ c η)`, `G₂ c η = G_b ξ` and `stdPattern sign′ k′ (P₂ c η) = P b ξ`, uniquely. The read is
   `sourceRead (G₂ c η) = toPair (stdPath T (D + 1 + (1 + 1)) u.val (P₂ c η))`.
2. **The whole piece.** `K = range (G₂ false) ∪ range (G₂ true)`. The two ranges are nonempty, compact, connected
   and disjoint, both maps are closed embeddings, and each range is the connected component in `K` of each of its
   points.
3. **Nesting.** Both ranges lie in `interior (range G_b)` and in `interior (descPiece T D w L 0 (h, v₀))`.
4. **Quantitative source contraction.** On `z₂` (the complex source before `hatchMap h`),
   `dist (z₂ c η) (z₂ c η′) = ρ₁ ρ₂ · dist η η′`. Also `dist (G₂ c η) (G₂ c η′) ≤ 4 wtr · ρ₁ ρ₂ · dist η η′`,
   `ρ₁ = 7/8192` and `0 < ρ₂ ≤ 7/8192`.

The new second tag `c` is geometric and independent of the prior scalar-height labels.

Not claimed:
- that the accepted `Θinf` separates the new tags;
- non-unary first ports, ineligible second ports, hook/connector geometry, or all-valence and all-depth statements;
- physical solid-torus diameter decay, survival, singletons, Casson standardness, DET and Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIISecondPort

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPath stdPattern)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (wtr lq AI AIII frameMap frameInv)
open Poincare4D.ActualDesignOpenCharts (toPair angleH childA childC)
open Poincare4D.ActualTypeIIFirstHeight (sourceRead)
open Poincare4D.ActualTypeIIDescendantTrace (Desc descPiece)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf hatchMap hatchAngle parentSign diskUinv)
open Poincare4D.ActualTypeIIRamifiedHatch (phaseLift phaseBudget hatchAlpha sigmaOf)
open Poincare4D.ActualTypeIIComponentDescendant (liftVertex compW)

/-- **The computed second incoming angle** `θ₀(h, b)`: the angle of the unary first parameter `−σ_b`, mod `2π`. -/
def secondInputAngle (h b : Bool) : ℝ :=
  if b then (if h then Real.pi / 8 + 15 / 64 else 15 * Real.pi / 8 + 15 / 64)
  else (if h then 7 * Real.pi / 8 + 9 / 64 else 9 * Real.pi / 8 + 9 / 64)
'''

LIT_HEAD = '''import TypeIIRamifiedHatchTarget
import DepthTubes

/-!
# CL-ACTUAL-TYPE-II-SECOND-PORT-COMPONENTS: frozen complete full literals (root 4aeec1ab9)

These are the two raw entries, independently written out. They use NO owned global helper:
- this task's `secondInputAngle` is expanded;
- the descendant packet's `liftVertex` (the explicit `Fin.cast` along `Nat.add_right_comm`) and `compW` are expanded;
- the meridian packet's `conjIf`, `hatchMap`, `hatchAngle`, `parentSign` and `diskUinv` are expanded;
- the ramified packet's `phaseLift`, `dFac`, `phaseBudget`, `hatchAlpha` and `sigmaOf` are expanded.

Each becomes a local `let` carrying its literal value. Upstream original symbols (`descPiece`, `sourceRead`,
`stdPath`, `stdPattern`, `toPair`, `angleH`, `childA`, `childC`, `phaseExponent`, `frameMap`, `frameInv`, `AI`,
`AIII`) are kept. The conclusion block is byte-identical to the raw entries'.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIISecondPort

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.CassonDesignRealization.ArbitraryFinite (phaseExponent)
open Poincare4D.ActualDepthDesign (stdPath stdPattern)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (wtr wtε lq AI AIII frameMap frameInv cA cB)
open Poincare4D.ActualDesignOpenCharts (toPair angleH childA childC)
open Poincare4D.ActualTypeIIFirstHeight (sourceRead)
open Poincare4D.ActualTypeIIDescendantTrace (Desc descPiece)
'''


def entry(name, doc, route, lets, premise):
    return '/-- %s -/\ndef %s : Prop :=\n%s\n%s\n%s\n%s\n%s\n' % (doc, name, BINDERS, route, lets, premise, CONCLUSION)


raw = RAW_HEAD + '\n' + entry(
    'originalSecondPortComponentsBudgetTarget',
    '**Entry A: the second-port source components under the explicit numeric angular margin.**',
    RAW_ROUTE, RAW_LETS, RAW_MARGIN) + '\n' + entry(
    'originalSecondPortComponentsTarget',
    '**Entry B: the second-port source components on the original numeric cases.**',
    RAW_ROUTE, RAW_LETS, RAW_CASES) + '\nend Poincare4D.ActualTypeIISecondPort\n'
lit = LIT_HEAD + '\n' + entry(
    'originalSecondPortComponentsBudgetFullLiteralTarget',
    '**The complete literal of Entry A.**',
    LIT_ROUTE, LIT_LETS, LIT_MARGIN) + '\n' + entry(
    'originalSecondPortComponentsFullLiteralTarget',
    '**The complete literal of Entry B.**',
    LIT_ROUTE, LIT_LETS, LIT_CASES) + '\nend Poincare4D.ActualTypeIISecondPort\n'
(S / 'TypeIISecondPortTarget.lean').write_text(raw)
(S / 'TypeIISecondPortFullLiteralTarget.lean').write_text(lit)
print('ok', len(raw), len(lit))
