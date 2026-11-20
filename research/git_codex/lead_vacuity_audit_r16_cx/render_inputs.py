from pathlib import Path
import re

here = Path(__file__).resolve().parent
root = Path('/Users/zeng/Lean4D-worktrees')
index = {}
for line in (here / 'BINDER_INDEX.md').read_text().splitlines():
    m = re.match(r'- \[([^]]+)\]\((.+):(\d+)\) —', line)
    if m:
        name, file, number = m.groups()
        index.setdefault(name, []).append((Path(file), number))

method_lines = {
    'Agreement': 55,
    'Negligible': 67,
    'Nullity': 72,
    'NoLinking': 77,
    'IsSmooth': 83,
}
for method, line in method_lines.items():
    index['InternalTower.' + method] = [(root/'integration/research/git_claude/lead_thm51_rows34/source/R34Row4.lean', str(line))]

states = {
    'I': 'INHABITED',
    'C': 'CONDITIONALLY INHABITED',
    'E': 'EMPTY',
    'U': 'UNKNOWN',
}
header = """# Frozen inputs on the route to `poincare_4d_topological`

The source anchors are the two 2026-11-21 critical-path analyses in
`claude-q/research/git_codex/lead_critical_path_20261121{,_agy}/CRITICAL_PATH.md`,
the corresponding source declarations in integration, and the lead's R16 gates
through `AcceptH2FrameR2` and `AcceptRow4A9PartsCx`. [Binder index](BINDER_INDEX.md) gives the exact
source spellings and records the frozen targets and their immediate reductions.

Status is for the index chosen by the consumer. A model example counts only when
it is the stated counterexample index or the producer supplies the same original
carrier. `EMPTY` on a universal proposition means its negation. On a dependent
type, the stated index restriction is essential. An inhabited arrow may still
have an impossible antecedent. Conditional production lists the precise gate or
the attached record whose remaining fields are open. A declaration named in the
producer column is an edge or witness, with its viability given in the status.

## Benchmark, original realization and generic hypotheses

- The [benchmark theorem](/Users/zeng/Lean4D-worktrees/integration/analysis/official-benchmark-3f3786f/generated/poincare_4d_topological/Challenge.lean:6) has `M : Type u`, `[TopologicalSpace M]`,
  `[T2Space M]`, `[ChartedSpace Euclidean4 M]` and `h : M ≃ₕ Sphere4`.
  These are benchmark premises, **CONDITIONALLY INHABITED** on the instance
  and equivalence supplied by the problem. `Sphere4` with the identity
  equivalence is an inhabited index. The terminal transports the actual
  (M) to its type-zero `N` with `hN`. `p : N` is obtained from the
  homotopy equivalence. The endpoint's `c`, `hc : IsManifold ...`,
  `U : Opens ({p}ᶜ)` and `R : OriginalRealization U` are jointly
  **INHABITED** by `exists_original_countable_morse_decomposition`.
- Every downstream ambient `[TopologicalSpace]`, `[T2Space]`,
  `[ChartedSpace]`, `[IsManifold]`, `[CompactSpace]` and algebraic,
  finite-index or metric instance is conditional on the named carrier
  and its actual atlas or structure. Standard subtypes, products, sets,
  continuous maps and point/index binders inherit the indicated ambient
  data. `NeZero`/nonemptiness of kink ports at low levels comes from
  `LowNonterminal`, and the homotopy, point and atlas premises in the
  terminal are supplied as above. A generic carrier does not provide the missing actual geometry fields.
- Exact equations, incidence, smoothness, support, finiteness and
  universal conditions in records are tracked jointly at the first
  producer of that record. The binder index records them verbatim in
  context. Individual fields of an unknown record stay unknown on its
  actual index unless the inventory cites a separate field producer.
"""
with (here / 'INPUTS.md').open('w') as out:
    out.write(header)
    unresolved = []
    for entry in (here / 'input_status.tsv').read_text().splitlines():
        if entry.startswith('# '):
            out.write(f'\n## {entry[2:]}\n\n| Frozen input and file:line | Status | Producer or evidence | Actual index and dependency |\n|---|---|---|---|\n')
            continue
        names, status, prod, context = entry.split('|')
        refs = []
        for token in names.split():
            stem, _, name = token.partition('.')
            candidates = [x for x in index.get(name, []) if x[0].stem == stem] if name else []
            if not candidates:
                candidates = index.get(token, [])
            if candidates:
                refs.append(' / '.join(f'`{token}` [{p.stem}:{n}]({p}:{n})' for p,n in candidates[:3]))
            else:
                unresolved.append(token)
                refs.append(f'`{token}`')
        out.write(f'| {"<br>".join(refs)} | {states[status]} | `{prod}` | {context} |\n')
    out.write("""
## Anonymous binder groups on the endpoint and shrinking edges

- `ActualProductEndpointUniverse.lean:12–32` (the alternate terminal) binds
  the universal product producer for arbitrary eligible `U`, **UNKNOWN**,
  **NO PRODUCER**. Its chart and manifold premises, second countability,
  simple connectivity, simple connectivity at infinity, `CappedEndEquivalences`,
  exact disjoint physical ends, empty residual boundary and dimension five
  are **CONDITIONALLY INHABITED** for its chosen original realization and
  compatible charts. The bridge quantifies over stronger arbitrary-`U` input.
- `RelativeSphereShrinking.lean:178–184` uses the same placed sphere map
  `f`, `Continuous f`, `Function.Surjective f`, `HasFlatCellNeighborhoods
  (SingularValues f)`, `IsNowhereDense (SingularValues f)`,
  `IsClosed C`, `Disjoint C (SingularValues f)` and `0 < ε`.
  The first six placement/control conditions remain **UNKNOWN** on the
  selected actual sphere map. In the marked variant
  `RelativeSphereShrinking.lean:231–238`, the disjointness follows from
  `disjoint_singularValues_of_marked_preimage_homeomorph` given
  `k : (f ⁻¹' C) ≃ₜ C` with `∀ x, (k x).1 = f x.1`. That exact marked
  homeomorphism remains **UNKNOWN**, **NO PRODUCER** on the placed β data.
  The scale premise is supplied by the user of the approximation theorem.
- The finite-based tool uses explicit controls on the exact same fibres.
  `DefiningSequence.lean:30–50` binds `DefiningSequenceData π T`
  and `ShrinksInside T A`. `NullShrinkingRel.lean:172–179` additionally
  binds continuity, surjectivity, countable nullity and the family of
  `FibreLocallyShrinkableRel` at singular fibres. Their actual
  relative geometric witnesses are **UNKNOWN**. A raw whole-region
  fixed-rim ball-shrinking input is **EMPTY** at the obstructed depth
  and scale by `actualRegion_no_relative_small_ball` (not a uniform
  refutation for an arbitrary stage-selection sequence).
- `H1HandleTargetR21.lean:183` binds the frontier condition at the exact
  `R`. The arbitrary-realization positive assertion fails for strictly
  above-four top values by `sideNonContainment_requires_topBelowFour`.
  Its selected anchored instance is **INHABITED** as recorded above.
  The mixed-site subtype `{S : HandleSiteR2 X N mode // S.placement =
  .mixed s}` is **EMPTY** by `mixed_handleSiteR2_impossible`
  (`I3CMixedObstruction.lean:67`). The live interior/half route uses
  separate inputs.
""")
    print('Unresolved locators:', ' '.join(dict.fromkeys(unresolved)))
