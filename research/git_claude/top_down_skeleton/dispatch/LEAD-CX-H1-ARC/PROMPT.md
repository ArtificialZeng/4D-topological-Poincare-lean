# LEAD-CX-H1-ARC (lead: Claude, 2026-11-16): smooth embedded arcs with controlled ends, then the H1 leaf `ArcSiteLeaf`

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox;
boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_arc_site` (prefix `ARC`). Everything else is read-only (the
  I2 scope `codex-3/research/git_codex/lead_h1_i2_geometry` belongs to another active worker). No Git commands that change state, no
  installs, no environment edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` and `python3 dev/probe/run.py dev/probe/X.lean` (`dev/probe/Imp.lean` imports
  `H1I2Statements`, `H1I2EndpointCollars`, run 001 exit 0). Caps 240 s / 8 GiB. PROBE every module until `exit=0` BEFORE its official build;
  strikes = official builds (three per module). HARD OUTPUT CAP 8 KB per tool output. No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`,
  `implemented_by`, `native_decide`, no new axioms. `HANDOFF.md` first and after every module.

## Targets
(T) `theorem arcSiteLeaf_holds : ArcSiteLeaf U` — frozen in the I2 scope (`H1I2Statements.lean` l. 23–47): for a neat `X` and an `ArcRequest`
(a continuous path in one stratum, outside `X` except its two ends on the frontier, inside an open support) there is a `HandleSiteR2 X N .attach`
with `k = 1`, the same placement, disk inside the support, attaching ends `{source, target}`. The previous worker's third attempt elaborated
the whole `HandleSiteR2` constructor from "exact smooth core data" and stopped only at the relative smooth embedded approximation: read its
`HANDOFF.md` (§ "Arc leaf") and the excluded source `H1I2Arc.lean` (read-only) and reuse that reduction and `H1I2EndpointCollars`.
(E) The missing library lemma, Euclidean form first. Freeze in `ARCStatements.lean` (official compile, `STATEMENT_FREEZE.sha256`), in a
finite-dimensional real inner product space `E` with `2 ≤ finrank ℝ E`:
```
def embeddedArcTarget : Prop := ∀ (O : Set E), IsOpen O → ∀ p q : E, p ≠ q → JoinedIn O p q →
  ∀ (u v : E) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc (0:ℝ) a, p + t • u ∈ O) → (∀ t ∈ Set.Icc (0:ℝ) a, q - t • v ∈ O) → u ≠ 0 → v ≠ 0 →
  ∃ (γ : ℝ → E) (b : ℝ), 0 < b ∧ ContDiff ℝ ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧ Set.InjOn γ (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, deriv γ t ≠ 0) ∧ γ '' Set.Icc 0 1 ⊆ O ∧
    (∀ t ∈ Set.Icc (0:ℝ) b, γ t = p + t • u) ∧ (∀ t ∈ Set.Icc (0:ℝ) b, γ (1 - t) = q - t • v)
```
(adjust scalings so the statement is TRUE — e.g. allow `γ t = p + (c t) • u` with a fixed positive constant `c`, or a reparametrisation —
and record the final form; sanity: a compiled instance for a straight segment and a rejected variant with `finrank = 1` argued in a comment.)

## Route for (E) (the lead's; verify the first step numerically or by a probe before building on it)
Ambient diffeomorphisms instead of cutting and pasting curves.
1. `ARCBump`: for a ball `B(x, r)` and `y` with `‖y − x‖` small against `r`, the map `φ z = z + ψ z • (y − x)` (`ψ` a smooth bump, `1` near
   `x`, support in `B(x, r)`) is a smooth diffeomorphism of `E` with smooth inverse, identity off `B(x, r)`, and `φ x = y` (Lipschitz
   perturbation of the identity: derivative `1 + (y − x) ⊗ dψ`, invertible when `‖y − x‖ · Lip ψ < 1`; inverse smooth by the inverse function
   theorem plus bijectivity). The same with a bump-blended linear map fixing `x` (to turn an arrival direction).
2. `ARCReach`: fix the start germ. `R :=` the set of `x ∈ O` reached by a "good arc" (smooth, injective on `[0,1]`, nonvanishing derivative,
   inside `O`, equal to `p + t • u` near `0`). `R ∪ (initial segment)` is open in `O` (push the endpoint by `φ` supported in a small ball around
   it that misses the rest of the arc's start germ) and closed in `O` (if `x` is a limit of reached points `y`, apply `φ` moving `y` to `x`),
   hence contains the path component of `p` in `O`: use `JoinedIn O p q` and connectedness of the image of the path.
3. `ARCEnd`: arrive at `q` with the prescribed end germ: reach the point `q − b • v` first, straighten the arrival germ by a local
   diffeomorphism fixing that point (bump-blended linear map, then the germ is a straight line after a further local straightening; if exact
   straightness is too costly, change the frozen end clause to "`deriv γ 1` is a positive multiple of `v`" BEFORE freezing and say why this
   suffices for transversality in (T)).
4. `ARCManifold`/`ARCSite`: transport to the stratum (an open subset of `W U` or of a side `V_s`, through charts; the arc may cross several
   charts: either run the reach argument on the manifold with chart-supported `φ`, or cover the given path by finitely many charts and
   concatenate with matching straight germs), then (T) with the endpoint collars for transversality to `ρ` and the previous reduction.
Order: 1, 2 (the core), then freeze, then 3, 4. Modules ≤ 300 lines. Throwing audit `ARCAudit`, `REPORT.md` (list 40–70-line Mathlib-level
sub-lemmas for a weaker prover with exact statements and hints), `HANDOFF.md`.
Final message (≤ 25 lines): what is proved unconditionally, the exact open statements, official exit codes, `HANDOFF.md` path.
