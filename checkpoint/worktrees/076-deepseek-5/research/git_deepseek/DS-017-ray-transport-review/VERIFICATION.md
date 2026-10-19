# DS-017 verification receipt

Status: **INDEPENDENT_KERNEL_PROVENANCE_GATE_PASS (scoped review only)**.
Reviewer: DeepSeek proof engineer `<deepseek@local.invalid>`. Worktree
`/Users/zeng/Lean4D-worktrees/deepseek-5`, branch `agent/deepseek-5`, base HEAD
at start `084b0aef7efae5a46228edddc6e58d34e99ea5c3`.
Gate script: `gate.py` (one run, no retry, no source edit after freeze).
Gate status: `evidence/gate-status.json`; verdict: `evidence/verification.json`.

## Inputs

| Input | SHA-256 |
|---|---|
| Reviewed source (copy == author file, 140 lines) | `282b2fabb5dc278f6e1ebc8e88f0d5b6609f87596fe68dbd229703713229be63` |
| Author FINAL `RegularRayHomeomorphTransport.lean` | same |
| Author raw gate `evidence/verification.json` | `c6e6ddeb0ec8a04de4a8b62f72808b080b5382341f223ca85053f18749195083` |
| Official Lean 4.35.0 executable | `d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf` |

The author file was copied byte-for-byte to `sources/` before compilation;
nothing in the author scope or the accepted PureEnd peer was written.

## Fresh whole-source compile into an EMPTY own prefix

Command (exactly, one compile):

```
<lean> -DautoImplicit=false -DmaxHeartbeats=4000000 \
  --root=<scope>/sources <scope>/sources/RegularRayHomeomorphTransport.lean \
  -o <scope>/fresh/objects/RegularRayHomeomorphTransport.olean \
  -i <scope>/fresh/objects/RegularRayHomeomorphTransport.ilean
```

`fresh/objects/` was asserted empty before this command. Result: exit 0,
empty output/log (`e3b0c442…`, zero bytes), zero warnings.
Reproduced author hashes exactly:

- object `e483cdd6cd1ebd150858241d8788688f44e2453424ece004721320f05460cb8b`;
- ilean `580cb3629bc97a24dc526d60d4bb93acd0e90994829d0b3fd2da5cb1e28cc1d2`.

The author object was not used as a fallback; only the compiled object exists
in the own prefix and is the one the loader resolves.

## Old dependency selection (accepted PureEnd exact choice)

Independent discovery: `import AnchoredTubeGeometry` with
`LEAN_PATH=<peer>/formal_02/objects:<peer>/formal_01/old_objects` printed
**5582** modules. The set equals the author ledger's 5582 modules and the
peer ledger's records for them, and every resolved physical object/source hash
matches both ledgers. No `RegularRayHomeomorphTransport` object was on that
path and the author target prefix was never on `LEAN_PATH`.

A private overlay `fresh/old_objects/` was then built as symlinks to exactly
those 5582 physical old objects and their **33470** accepted native-family
companions. The author's `evidence/namespace-aliases.json` was read: its 33470
entries resolve to exactly the same physical family set with the same hashes;
it contains no target entries. No object was copied, rebuilt, or relabelled.

## Loader and declaration audit

`evidence/consumer.lean` (independently written, not the author's reader) was
run with `LEAN_PATH=fresh/old_objects:fresh/objects`:

- actual loader **5583** modules = 5582 old + 1 own; the own module resolves to
  `fresh/objects/RegularRayHomeomorphTransport.olean`; every old module resolves
  to the exact selected physical object; the author's actual-loader module set
  and physical objects match one-for-one;
- `stored == indexed == 26`; 22 public, 0 private, **4 generated**
  (`mapHomeomorph._proof_{1,2,3}`, `modelRegularRayChart.eq_1`) included;
- every declaration rejects `isAxiom`, `isUnsafe`, `isPartial`,
  `implemented_by`; all transitive axioms are exactly within
  `{propext, Classical.choice, Quot.sound}`;
- declaration flags and axiom sets match the author's own all-owned ledger;
- the audit log has no `warning:`, `error:` or `sorryAx`.

Native-family closure: 33470 old + 2 own (olean/ilean) = **33472** unique
files; all bound by SHA-256, 0 unbound; compact-JSON digest
`14e8db1f4017faf879a690bdf8cb907f3d9654bbe339b3967bdff6247734fc0b`.

## Prospective hash binding and read-only controls

Expectations (source, object, ilean, 5582 old modules, 5583 loader, 33470 old
family files, 26 declarations, 4 generated, 22 public, 0 private) were recorded
in `evidence/prospective-expectations.json` **before** the compile/audit and
all matched afterwards (`evidence/prospective-hash-binding.json`); no receipt
was copied or rewritten after the fact.

Read-only tree digests before/after are identical:

| Prefix | Digest | Entries |
|---|---|---|
| peer `formal_02/objects` | `34a2b20589597a8f0d47bef7340bf461fd4f67fb6bcfea0e159d49c6e5232720` | 2 |
| peer `formal_01/old_objects` | `ae1d3afcd13a3d8efbd5ecd349019cee84fecdd4218ea75b6879b9b81b589379` | 37182 |
| author scope | `167883a0e9c5f18edb16e59a6c7bc91e941b409f84cb9184ba406db1704ea750` | 33509 |

The two peer digests equal those independently recorded for the same accepted
PureEnd prefixes in the earlier DS-014 review, giving a cross-round check. The
author source and raw verification hashes were re-checked after the audit.

## Independent semantic consumers (compiled)

`evidence/consumer.lean` compiles: exact F/ray/center/chartDomain/tube/range
images; the generic inverse-centre + full-domain LF/disjointness consumer;
full-domain tube LF; `ambientExtend` equality; `(1,0) → (3,0)` translation
calibration and nonidentity; concrete centre round trip; `R = S = 1` inverse
bound with exterior fixation only; generic full-range bound; literal 5/16→1
unit-margin consumer; `#print axioms` for three key theorems shows only the
standard three.

## Boundaries

Scoped PASS for the frozen 140-line transport module only. No DS012 `H`, no
DS015 chart family, no root/global family, no original-hole or full Freedman
topological Poincaré claim, no root integration or author acceptance is
claimed. Large local ledgers/logs/objects are SHA-bound in
`LOCAL_EVIDENCE_INDEX.json`; concise receipts are committed.
