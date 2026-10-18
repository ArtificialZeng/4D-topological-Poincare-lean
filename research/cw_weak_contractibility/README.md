# Maps from actual CW complexes into the benchmark puncture

This directory adds a proved arbitrary-dimensional CW-domain consequence of
`GeneralPunctureHomotopy`. It does **not** assume or conclude that the puncture
has a CW structure, has CW homotopy type, is CW-dominated, or is contractible.

## Reused minimal source

Exactly six further sources (975 original lines) were taken from the same
read-only snapshot:
<https://github.com/frenzymath/PoincareConjecture/tree/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib>.
They are `SphereDiskExtension`, `CWCellExtension`, `CWCellPasting`,
`DiskRelativeHomotopy`, `CWRelativeHomotopy`, and `CWHomotopyPasting`.
`module-order.json` records their actual dependency order. The port changes
only deprecated `if`/`dite` lemma spellings; its exact diff is
`official435-cw-port.patch`. No contract or geometric definition was changed.

These six modules use only six already pinned Mathlib imports. The missing
`Mathlib.Topology.CWComplex.Classical.Subcomplex` target was built directly
(success, 1,726 cached/build jobs), rather than building the original project.

Provenance, original notices and the qualified licensing record remain in
`../general_hurewicz_puncture/provenance/`; the snapshot does not supply a
blanket license grant for otherwise unattributed material. `initial-manifest.json`
retains original source hashes. No source in the original clone, canonical
formalization or previous 35-source port was edited.

## New, actually proved infinite pasting

`CWLimitPasting.lean` (69 lines), `exists_limit`, accepts a genuine Mathlib
`RelCWComplex C D` and continuous maps on **all** natural-number skeleta that
agree exactly under the successor inclusions. It constructs a map on the
whole complex with the prescribed value on every skeleton.

The proof first derives agreement at any two ordered skeleton levels. A
pointwise choice of a containing skeleton defines the map. Exact agreement
identifies its restriction to each characteristic closed disk with a single
already continuous skeleton map; likewise on the relative base. The actual
CW weak-topology criterion `continuous_of_cw_disks` then proves continuity.
Neither finite dimension, a continuity premise for the limit, nor a
CW structure on a product with the interval is assumed.

## New arbitrary-CW homotopy theorem

`CWNullHomotopy.lean` (115 lines) proves `homotopic_const` and `nullhomotopic`:
for every actual Hausdorff CW domain `C`, every path-connected target `Y`
whose based `π_n` are trivial for every `n≥1` and every basepoint, and every
continuous map `f:C→Y`, there is an actual homotopy from `f` to a constant.

Zero-cells use actual chosen paths. Every positive-dimensional cell uses the
reused **relative** characteristic-prism filler, retaining both time endpoints
and the previously constructed skeleton homotopy. Dependent natural recursion
produces exactly compatible homotopies on all skeleta. Currying them into
`C(unitInterval,Y)` permits the proved infinite weak-topology pasting above;
uncurrying constructs the whole homotopy. Its endpoints are checked pointwise
using a containing finite skeleton. There is no finite-dimensional cutoff.

`CWPunctureMaps.lean` (31 lines) consumes the already proved **actual** all-degree
puncture homotopy groups under the exact original benchmark hypotheses. Its
`Poincare4D.CWPunctureMaps.nullhomotopic h p C f` proves every continuous map
from any actual CW domain into any benchmark puncture null-homotopic.
The CW hypothesis belongs to the **source**, and is not silently imposed on
the puncture. Thus this theorem still cannot be applied to the puncture's
identity map. A genuine CW domination/type construction for that space is the
remaining bridge, rather than an extra field in this theorem.

## Reproducible official check

`source-freeze.json` lists the exact nine new proof sources: six imports plus
three new proofs (1,190 lines total). The `port` directory also has read-only
symlinks to the previous frozen 35-source port and its objects, solely to form
a complete import-prefix overlay; those are not new or edited sources.

From the workspace root, run:

```sh
python3 research/cw_weak_contractibility/verify.py
```

This uses the official Lean 4.35.0 binary. It first obtains the pinned project
base import path via `lake env printenv LEAN_PATH`, then directly invokes that
binary with the research overlay **prepended**. This is necessary after the
canonical project registers `PoincareLib`: a plain `lake env lean` can otherwise
put the canonical module directory ahead of the isolated new modules.

The gate freshly checks all six source dependencies, all three new source
files, and all **18 named public declarations**, including the disk/prism
fillers and weak-topology criterion. It checks all previous 36 frozen source
hashes as well as the new sources and exact canonical benchmark inputs.
Raw logs, exact commands, actual environment, axiom results and before/after
hashes are in `evidence/`; the final result is `verification.json` there.
No final four-dimensional Poincare solution or submission is claimed.
