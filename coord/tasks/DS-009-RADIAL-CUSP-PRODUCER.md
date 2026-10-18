# DS-009 — explicit proper cusp, a genuine tube producer

Owner: DeepSeek, in `/Users/zeng/Lean4D-worktrees/deepseek`, branch
`agent/deepseek`. State: READY after integration registration. Write only
`research/git_deepseek/DS-009-radial-cusp/`, its own milestone directory, and
its task handoff. Do not edit the already accepted DS005/006/007 sources or
Codex's puncture seed/centering sources.

This is the next geometric proof task. DS008's finite/countable extensions
remain preserved proposals; their supplied separated-support hypotheses do
not construct the missing tubes. No further unchanged regression runs or
status-only commits are needed while DS009 has an unproved obligation.

## Exact mathematical data and target

Let `E3 := EuclideanSpace ℝ (Fin 3)`. For `c scale : ℝ`, `0 < scale`, and a
continuous `w : ℝ → ℝ` with `∀ t, 0 < w t`, define the ACTUAL maps

```lean
def height (c scale : ℝ) (x : ℝ × E3) : ℝ :=
  c + scale * Real.exp x.1 + ‖x.2‖ ^ 2

def cusp (c scale : ℝ) (w : ℝ → ℝ) (x : ℝ × E3) : ℝ × E3 :=
  (height c scale x, (w (height c scale x) / (1 + ‖x.2‖)) • x.2)
```

API-verified implementation choice: Mathlib's `univUnitBall` uses
`z / sqrt (1 + ‖z‖²)`, rather than the rational denominator above. The owner
may instead choose the explicit denominator `Real.sqrt (1 + ‖x.2‖ ^ 2)`
in `cusp` to reuse that existing homeomorphism. Record which of these TWO
concrete formulas is used before the attempt; all four conclusions below
must hold for that same formula. No abstract chosen chart is allowed.

Prove all of the following from precisely those elementary hypotheses:

```lean
IsOpenEmbedding (cusp c scale w)

IsProperMap (fun x : {x : ℝ × E3 // 0 ≤ x.1} => cusp c scale w x.1)

∀ x, c < (cusp c scale w x).1 ∧
  ‖(cusp c scale w x).2‖ < w ((cusp c scale w x).1)

cusp c scale w (1, 0) = (c + scale * Real.exp 1, 0)
```

The properness statement is for the WHOLE closed halfspace, including
unbounded transverse coordinates. A proper axis alone is insufficient.
Do not add properness, injectivity, a desired homeomorphism, fitted chart,
bounded inverse, or corridor certificate as a premise. A more general
finite-dimensional normed-space helper is welcome only if this E3 instance
is also actually compiled. Do not replace the displayed map by an abstract
chosen object.

## Suggested proof and actual consumer

For openness/injectivity, first send `(s,z)` to
`(c + scale*exp(s) + ‖z‖², z)`. Its image is the open region
`t > c + ‖z‖²`, with inverse first coordinate
`log ((t-c-‖z‖²)/scale)`. Next use the radial homeomorphism
`z ↦ z/(1+‖z‖)` into the open unit ball, followed by multiplication by the
positive continuous width `w(t)`. This is an outline to verify, not a
supplied proof hypothesis. Existing Mathlib ball homeomorphism and proper
map APIs should be reused where their literal formulas agree. For the
square-root option use the existing `univUnitBall` formula throughout;
do not identify the two distinct radial functions.

On the closed halfspace, bounded first output coordinate bounds `‖z‖²`
and `exp(s)`; together with `s ≥ 0`, this bounds the whole source. Use
closedness of compact-set preimages and finite-dimensional compactness.
Check the actual subspace topology and all upper-bound signs.

Codex separately owns the original-center radialization and corridor
selection plan. The intended consumer chooses `c > 0` and a corridor
width, rotates coordinates and inverts this cusp toward the deleted
point, then transports it by a genuine ambient homeomorphism. The exact
center formula permits `scale = (T₀-c)/exp(1)` with `T₀>c`. This task supplies
the missing explicit local geometry; it does not assert the existence of
the global disjoint family or the whole Freedman theorem.

## Sources, dependencies, and acceptance

Mathematical source: explicit elementary construction proposed in this
coordination; its intended role is the normal-tube construction in Lashof,
printed pp.308–309. Do not attribute this particular formula to Lashof.
The original source is indexed in
`research/git_codex/puncture_tube_family_boundary/SOURCE_READS.json`.
The exact consumer is `RegularRayChart` in the frozen
`AnchoredTubeGeometry.lean` (source SHA
`d14e663190bbd8806f51db0084d62218e8121c5f16bff2d68320315698e0db3a`).

Use official Lean 4.35.0, pinned Mathlib, and an exact paired dependency
bank. Codex's primitive seed demonstrates the compatible exponential
and inversion APIs; reuse and credit it rather than duplicating its
puncture construction. Its source commit is
`46e966c187907d6e543e3db7c0bb51f25e843c1c`; independent peer commit is
`fa08a00d828d0ee3cfd4c0bbd4dcd54ac505705e`.

Completion: actual source compilation, all-owned strict safety and
transitive axiom audit (standard three only), independent mathematical
and kernel review, source/object provenance, proof commit followed by
handoff citing its SHA. An author PASS is not integration acceptance.
Proof SHA, compile result, axiom result, peer result: pending.

Record attempts by exact obligation, not shell command. After three
guided attempts without a discharged obligation or a justified new route,
hand the precise blocker to Codex; at most five only with a documented
new approach. Preserve every draft and its authorship.

The scalar is spelled `scale` in Lean; the earlier mathematical glyph lambda is reserved syntax and is not a valid binder. This is a spelling correction, with no change to the formula, hypotheses or conclusions.
