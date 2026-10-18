# Actual two-kink disk core with exact fibers

The two frozen sources construct one continuous actual disk in the genuine
four-hole/two-local-patch quotient from `research/two_kink_ports`. Namespace:
`Poincare4D.TwoKinkCore`. No earlier proof, canonical source, or reference
file was modified.

The only parameter is the actual pair of kink signs `sign : Bool → Bool`.
No disk map, fiber classification, generators, deformation retraction, or
standardness property is accepted as a model field or a theorem hypothesis.

## Actual disk and boundary

```lean
SourceDisk = closedBall (0 : ℂ) 3
coreDisk (sign : Bool → Bool) : C(SourceDisk, TwoKinkPlumbing.Space sign)
```

The source is the same single closed radius-three disk for both kink pairs.
Its four closed hole pieces have centers `center (k,side)` and radius `1/4`;
they are proved pairwise disjoint by center separation `≥1>2(1/4)`. The fifth
closed piece is the four-hole outside region. These five pieces are proved
to cover the whole source disk.

The outside piece maps to the outside zero section. Hole `(k,side)` maps to

```lean
TwoKinkPlumbing.localInclusion sign k
  (GlobalPlumbingCore.localAxis (sign k) side (x - center (k,side)))
```

All hole radii equal the already proved local-axis radius, so only translation
is used; no new scaling or angular transition is assumed. The actual right
axis keeps the existing signed swap. Each outer/hole overlap is proved to
have exactly radius `1/4`; actual `port_coherence` gives pointwise agreement
in every such overlap. `ContinuousMap.liftClosedCover` constructs the actual
continuous `coreDisk` from these maps.

`core_outerCircle` proves its entire outer boundary equals the actual retained
outer marking with zero normal coordinate, pointwise.

## Exact fibers

`sourceCenter : Bool × Bool → SourceDisk` is proved injective and all its four
values have norm strictly less than three. For every `x y : SourceDisk`:

```lean
core_eq_iff (sign : Bool → Bool) (x y : SourceDisk) :
  coreDisk sign x = coreDisk sign y ↔
    x = y ∨ ∃ k side,
      x = sourceCenter (k,side) ∧ y = sourceCenter (k,!side)
```

This is the complete actual quotient fiber relation. In particular:

- Outside/outside equality implies the same source point by the actual
  outside inclusion embedding.
- Outside/hole equality is analyzed by the **full** ordinary adjunction
  equality criterion. The actual local-axis/port comparison recovers the
  same hole label and source coordinate, so these seams create no new
  identifications.
- Hole/hole equality first passes through the actual closed embedding of
  the **whole disjoint sum** of local patches. Hence different kink indices
  cannot collide. In one local patch, the existing signed-axis injectivity
  and cross-axis zero criterion identify exactly that pair of hole centers.

`injective_away_centers` gives actual injectivity off the four centers.
`doublePoint sign k = coreDisk sign (sourceCenter (k,false))` is proved
injective as a function of `k`, so the two double values are different.
`core_eq_doublePoint_iff` additionally proves the entire preimage of each
of those values is precisely its prescribed two-point pair.

This is an actual continuous pinched-disk core with two distinct unordered
double fibers. It does not assert a smooth immersion, whole four-manifold
atlas on the new block, a strong deformation retraction onto the core,
rank-two fundamental group or independent generators, generator tubes,
required zero framing, finite or infinite Casson-handle standardness, or the
topological Poincaré conclusion. Those are subsequent proof obligations.

## Official verification and frozen hashes

Run `python3 research/two_kink_core/verify.py` from the workspace root.
Both entire sources fresh-compile under official Lean 4.35.0 (commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with empty diagnostics.
All **40** explicit public declarations (25 disk construction + 15 exact
fiber statements) were queried: only `propext`, `Classical.choice`,
`Quot.sound`, with no `sorryAx`. All **8,640** recursively resolved source
hashes were unchanged. Author gate PASS; exact commands, raw logs, full
queries, declarations and before/after hashes are in `evidence/`.

- `TwoKinkCore.lean`:
  `688706c11ccfce92c15152531f40d294eb934bdb840a03a9094bdfab480740ea`
- `TwoKinkCoreFibers.lean`:
  `3d445ec40448fa78ea2b3fcdd421e3292069c98271de6461bdbc0b851d4b3902`

Independent peer evidence is separate from this author gate.
