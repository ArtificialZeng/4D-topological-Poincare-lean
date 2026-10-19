# DS046 preflight — existing Mathlib result; reuse instead of duplicate proof

Status: **EXISTING_API_FOUND; no DeepSeek proof task dispatched by this packet.**
Prepared by Codex `boundary_consumer_packet`, 2026-10-19. Root owns allocation.
Recommended action: Codex's `closed_overlap_germ_gluing` should consume this
existing API directly; DeepSeek can continue DS045 without waiting for a new
normal-separation proof or its review.

## Exact existing result

In the pinned Mathlib source
`Mathlib/Topology/Separation/Regular.lean:543`:

```lean
theorem IsClosed.nhdsSet_inter_eq [NormalSpace M]
    {X Y : Set M} (hX : IsClosed X) (hY : IsClosed Y) :
    𝓝ˢ (X ∩ Y) = 𝓝ˢ X ⊓ 𝓝ˢ Y
```

This is the neighbourhood-filter form of the requested overlap control. Its
existing proof already separates `X \ W` and `Y \ W` using normality, and
takes the unions with W. Reimplementing that argument would duplicate library
mathematics. Only conversion to open neighbourhoods and optional intersections
with prescribed domains remain as routine consumer plumbing. The bounded
search did not locate a separately named theorem returning the exact pair
of `Opens`; the filter identity is the stronger reusable core, not literally
the same displayed existential signature.

Use the already compiled imports:

```lean
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sets.Opens
open Set Topology Filter
```

Actual checked helper signatures:

```lean
IsOpen.mem_nhdsSet (hW : IsOpen W) : W ∈ 𝓝ˢ S ↔ S ⊆ W

Filter.mem_inf_iff_superset :
  W ∈ f ⊓ g ↔ ∃ A ∈ f, ∃ B ∈ g, A ∩ B ⊆ W

mem_nhdsSet_iff_exists :
  A ∈ 𝓝ˢ X ↔ ∃ U, IsOpen U ∧ X ⊆ U ∧ U ⊆ A
```

Thus start from `(hW.mem_nhdsSet).2 hXY`, rewrite with
`hX.nhdsSet_inter_eq hY`, extract the two neighbourhoods with
`mem_inf_iff_superset`, and extract actual open subsets with
`mem_nhdsSet_iff_exists`. Intersect them with U0 and V0 if the caller supplied
prescribed open representative domains. Package those intersections as
`TopologicalSpace.Opens M`. No compact parameter argument is part of this
step; Codex's germ-gluing consumer retains that responsibility.

## Desired consumer signature, if a local adapter is convenient

This is a specification only; no new proof was written here.

```lean
-- Variables:
-- {M : Type*} [TopologicalSpace M] [NormalSpace M]
-- {X Y W : Set M}
-- (hX : IsClosed X) (hY : IsClosed Y) (hW : IsOpen W)
-- (hXY : X ∩ Y ⊆ W)
-- (U0 V0 : TopologicalSpace.Opens M)
-- (hX0 : X ⊆ (U0 : Set M)) (hY0 : Y ⊆ (V0 : Set M))

∃ U V : TopologicalSpace.Opens M,
  X ⊆ (U : Set M) ∧ Y ⊆ (V : Set M) ∧
  U ≤ U0 ∧ V ≤ V0 ∧ (U : Set M) ∩ (V : Set M) ⊆ W
```

`NormalSpace` suffices; T1 or a full T4 assumption is unnecessary for this
lemma. The caller may have T4 through other geometry. The unrestricted
version uses U0 = V0 = top. No additional separation, compactness or
nonemptiness assumptions should be introduced.

## Official 4.35 environment test

`Smoke.lean` contains imports and `#check` commands only, plus the axiom query
for the existing `IsClosed.nhdsSet_inter_eq`. Final `smoke-result.json` records
official Lean 4.35.0, exit 0, zero warnings; printed axioms are exactly
`propext`, `Classical.choice`, `Quot.sound`. `environment.json` uses only the
official toolchain and already existing package object banks, with no project
proof dependency or new worker process.

The first import attempt is preserved in `initial-smoke-result.json` and
`initial-smoke.log`: `Separation.Regular` alone does not expose the bundled
`TopologicalSpace.Opens` type. Adding `Mathlib.Topology.Sets.Opens` resolved it.
This was an import check, not a failed mathematical proof.

Re-run the exact smoke from this directory:

```sh
python3 - <<'PY'
import json, os, subprocess
from pathlib import Path
p = Path.cwd()
e = json.loads((p / 'environment.json').read_text())
raise SystemExit(subprocess.run(
    [e['tool'], '-DautoImplicit=false', '--root=' + str(p), str(p / 'Smoke.lean')],
    cwd=p, env=dict(os.environ, LEAN_PATH=e['LEAN_PATH'])).returncode)
PY
```

No mathematical source or queue state was changed; the coordinator should
record reuse rather than a new model-authored theorem.
