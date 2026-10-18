# Actual finite-kink disk core and exact fibres

These two new frozen sources construct one actual disk map into
`FiniteKinkPlumbing.Space sign` for every natural `n` and every
`sign : Fin n → Bool`, including zero. They import only the already compiled
canonical238 finite-port/quotient chain, the old actual local core APIs,
and the proved finite closed-cover pasting theorem. No frozen source or
canonical configuration is edited.

Namespace: `Poincare4D.FiniteKinkCore`.

## Actual map

`SourceDisk n` is the complex-plane closed disk of radius
`FiniteKinkPorts.outerRadius n = 4*(n+1)`. `SmallDisk` is the original local
closed disk of radius R = 1/4.

`outerPiece n` is the source outside region. For each label
`a : Fin n × Bool`, `holePiece a` is the actual closed radius-R source disk
about that port centre. `closedPiece n`, indexed by `Option (Fin n × Bool)`,
consists of the outside piece and these holes. The code proves its cardinal
index count `2*n+1`, actual closedness and complete source coverage.
Distinct hole pieces are disjoint by the previously proved centre distance
bound two. Their overlap with the outside is exactly the port circle.

The outside branch has actual normal coordinate zero. A hole branch uses
the actual source coordinate `x - centre a`, the original signed local
axis map, and the actual finite quotient inclusion. On the overlap the
original finite `port_coherence` proves the branch maps equal.
`ContinuousMap.liftClosedCover` then constructs

```
coreDisk (sign : Fin n → Bool) :
  C(SourceDisk n, FiniteKinkPlumbing.Space sign).
```

All closed-cover and compatibility obligations are proved. There is no
pasting, continuity, coverage or core-existence field.

`core_on_outerPiece` and `core_on_holePiece` give exact branch values.
`core_outerCircle` identifies the entire source boundary with the actual
outer marking's zero section, with the original parameter unchanged.

## Complete fibre theorem

`sourceCenter a` is the actual point at the explicit port centre. Its norm
is strictly below the source radius. The centres are injectively indexed
by `Fin n × Bool`; the two centres of each kink are distinct.

The key endpoint is

```
core_eq_iff sign x y :
  coreDisk sign x = coreDisk sign y ↔
    x = y ∨ ∃ k : Fin n, ∃ b : Bool,
      x = sourceCenter (k,b) ∧ y = sourceCenter (k,!b).
```

The proof checks every outside/hole pair of representatives. Outside
points are injective. A quotient collision across an outside/local seam
forces equality of the original source points, by the complete actual
adjunction relation and the exact local-axis/port formula. Within local
pieces the joint quotient inclusion first forces the same kink index;
then the original exact axis fibres yield either equality or that kink's
single centre pair. No extra seam or cross-kink collisions are omitted.

Public consequences include:

* `sourceCenter_range_ncard = 2*n`;
* `injective_away_centers`;
* `injective_doublePoint` and `doublePoint_range_ncard = n`;
* `core_eq_doublePoint_iff` and `preimage_doublePoint`, identifying each
  entire exceptional fibre with its prescribed two-point set;
* `injective_coreDisk_zero`, with the zero case proved from the same exact
  fibre theorem, not supplied as a separate model hypothesis.

## Interfaces for the separate SDR/graph consumers

`SourceDisk n`, `outerPiece n` use explicit n; `holePiece a`,
`holeCoordinate a x`, `sourceCenter a` infer it from the label. The actual
continuous maps are `outsideCore sign`, `holeCore sign a` and `coreDisk sign`.
The separate retraction branch may identify `range (coreDisk sign)` with
its actual outside-zero/local-axes set using the two exact branch formulas.
The separate graph branch may descend its source homotopy using
`core_eq_iff`, `core_centers_eq`, and `sourceCenter_interior`. Neither SDR
is postulated or proved as a redundant constructor field here.

## Verification and limits

`source-freeze.json` records both final SHA256 values and all 46 public
declarations. `verify.py` fresh-compiles the two entire sources into new
`evidence/objects`, queries every public declaration, checks forbidden
proof tokens, and compares the complete actual import-header closure hashes
before/after with official Lean 4.35.0. Full evidence is in `evidence/`.

This is a genuine continuous topological disk map with the exact finite
fibre relation. It is not asserted to be a smooth immersion, to carry a
preferred normal framing, to have standard handle type, or to establish
an infinite/branching Casson-handle theorem or the final Poincaré result.
