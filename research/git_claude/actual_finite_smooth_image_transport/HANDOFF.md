# HANDOFF — CL-ACTUAL-FINITE-SMOOTH-IMAGE-TRANSPORT

- Proof: `bce3e76d369e8d626672a5118610cd730ba2e3cd`. Frozen Target/Raw (committed before the proof):
  `40f9ad2261768ee413ee15e69d7ad7a14b981c42`.
- Commits: ACK `579c9184f`, report `2b94d476e`.
- Author: Claude-Q. Status AUTHOR_VERIFIED. No push.

## Consume

- Modules: `FiniteSmoothImageTransport` (proof, with `exact_consumer`) and `FiniteSmoothImageTransportRaw`; the gate is
  `GateFiniteSmoothImageTransport`.
- Objects: `research/git_claude/actual_finite_smooth_image_transport/objects/`.
- LEAN_PATH: prepend this objects directory to root's `actual_finite_chart_relative_avoidance` LEAN_PATH. The verbatim
  copy is `environment/environment.json`.
- Namespace: `Poincare4D.ActualFiniteSmoothImageTransportProof`.

| theorem | statement |
|---|---|
| `finiteSmoothImageTransportTarget_holds n sign E ι c D f hD hf hfs` | `.1`: `IsCompact A`, for the literal `A := ⋃ j, chartMap (c j) '' val⁻¹' (f j '' D j)`. `.2 H hH` (with `hH : SmoothChartTransport sign H`): `c'`, `D'`, `g` over `ι × Bool` with `hD'` and `hg`; compact `D'`; `⋃ b, D' (j,b) = D j`; C∞ `g`; for all `t`: `chartMap (c' jb) ⟨g jb (t,x),_⟩ = H t (chartMap (c jb.1) ⟨f jb.1 x,_⟩)`; for all `t`: `⋃ chart images = H t '' A`; C∞ slices on compact domains; `H t '' A` compact |
| `isCompact_chartImage` | compact `K ⊆ sourceSet i` has compact chart image |

**For root's finite induction.** After each supported move `H_k`, which has root's `SmoothChartTransport` from
`06e3707c9`, apply `.2` to the current family. Take the slice at the terminal time (e.g. `t = 1`) as the next current
family: it is indexed by `ι × Bool`, which is finite; its slices are C∞ on compact domains; and its chart images are
EXACTLY `H_k 1 '' A`. Then reindex and continue.

The at-most-two bound is NOT preserved or claimed under composition. Only finiteness is.

## Receipts (current sources; every source and olean hash equals the live file; zero warnings; std3)

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/FiniteSmoothImageTransportTarget-001.json` | `018e41e66eba8c55986704a5cf317e2da61e882e3863d2cae0b89b8623be262c` | `571a6c1e4b193ecc23fcfc0bf52af0b001006c04dbc8eba10fc416bdd31b8cd7` |
| `build/FiniteSmoothImageTransportRaw-001.json` | `eca75559a49a9ed0b3f65ad579de1d40ef8ee939f96364b5be5de9702441102a` | `a788c00986d407cda8cf02d049d482f2ef498d46b99e64cd5349a3149fb2b585` |
| `build/FiniteSmoothImageTransport-001.json` | `005f0a15f202dd074075b8350204b8f80423aced5f8f9ca373c2e7b173f786ce` | `8db4848d447987e099811a1d9e7f16504192a33122771932645d83adbb039174` |
| `build/GateFiniteSmoothImageTransport-001.json` | `19a796b2cea7a2a8434f4869fa421e5fa336967f88f340ee4234eab25559fc24` | `a4cf830661409fc4382542e85c0266d4f4507759cbd5b2c83538a7d8be7b38f0` |

**Gate-001:** ALL7 (private 0, generated 1), closure 28,270, std3/safety/`@exactRaw`, 6 direct USES.

**Direct pin:** root `06e3707c9` / `182728012`, `FiniteChartRegularTarget`, which defines `SmoothChartTransport`. Its
olean matches receipt `FiniteChartRegularTarget-002`, and the receipt's source matches both the commit blob and the
live file.

## Remaining (not claimed)

- target-core clearing, protection relations and finite composition (root);
- at-most-two closure;
- changed-`C_j` arcs;
- framing, 4.2/4.3, infinite Casson, DET.

The original theorem is OPEN.
