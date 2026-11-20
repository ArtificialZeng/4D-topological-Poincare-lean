# R16 H2 A2a lane

## Frozen output and actual inputs

The frozen A2a deliverable is `Poincare4D.H2R5.BoundaryCollar U`, declared in
`H2R5TargetR21.lean:81` and used as the type of `H2F.SlabLayout.collar` in
the accepted R2 frame. Its fields are the continuous map
`C((P ⊕ U) × Set.Icc (0 : ℝ) 2, W U)`, a proof of `IsEmbedding map`,
and the identities `map (Sum.inl p, 0) = bottom (U : Set P) p` and
`map (Sum.inr u, 0) = top (U : Set P) u`, with zero taken in the interval
subtype. `H2FStatementsR2` imports this structure. Its `A2TargetR2` concerns
the downstream slab and push identities and remains A2b scope.

The parameters are the actual puncture `P` with its topology and the actual
open cap `U : Opens P` already fixed at realization entry. The cylinder
`W U` is literally `{(p,t) | t < 1 ∨ p ∈ U}` in `P × unitInterval`.
`ProperCobordism.bottom` and `ProperCobordism.top` construct the two actual
face inclusions. `CappedBoundary.cappedChartedSpace` and
`CappedBoundary.isManifold_capped` supply the inherited smooth atlas.
`AnchoredOutput seed` is produced by `H1FC.h1Target_of_i3_i4_i5` once I3–I5
are supplied. The A2a construction quantifies over the cap itself and needs
neither H1 output nor raw shells, layouts, or slab witnesses.

## Construction

Use `(p, a/8)` on the bottom and `(u.val, 1 - a/8)` on the top for
`a ∈ [0,2]`. The bottom membership follows from `a/8 ≤ 1/4 < 1` and the
top membership from `u.property`. Prove embedding of each branch by products
of the identity or subtype inclusion with an affine interval embedding.
Use `Homeomorph.sumProdDistrib` and the disjoint open height separators
`t < 1/2` and `1/2 < t` to combine the branches. For the supplemental
smooth compatibility certificates, use the open-subtype smooth inclusion
and lift lemmas for the actual cap, product smoothness and the standard
interval chart. Give the exact height identities for the actual cylinder
projection. The frozen structure itself requires no additional smooth or
height field.

## A2b interface

Fix one value of `BoundaryCollar U` as `S.collar` for
`S : H2F.SlabLayout L` on the same `W U`. All four carved pieces for chunk
`i` use this exact collar. Each `CarvedSlab S.collar Z` requires a compact
base in `P ⊕ U`, a nondegenerate subinterval of `[0,2]`, image formulas
for the carrier and its two endpoint faces, and full collar lines for its
side. `SlabPushR2 S i` needs the single joint map and its range for the
support predicate `x.val ∉ range S.collar.map`, plus start and
closed-embedding conditions on the supplied whole-shell push. A2b supplies
the footprints and the push.

## Result

T1 and T2 are complete. `A2XCollar` constructs `boundaryCollar U` and
proves disjointness, exact ranges, and the open neighborhood property.
`A2XSmooth` proves smoothness of the joint map and split differentials on
both strips. The official `A2XAudit` build checked the exact frozen type,
the A2b input specialization, and the allowed axiom closure. See
`HANDOFF.md` for the named receipts and the A2b interface.

## Continuation 2 — frozen A2b and A2 contracts

The supplied collar is `K := Poincare4D.A2X.boundaryCollar U` from
AcceptH2A2aCx. The actual base remains `O : AnchoredOutput seed`
(`H1FC.h1Target_of_i3_i4_i5` modulo I3–I5 at the frozen R2 anchor).
`H2F.e1R2_arithmetic_exists O` produces actual forward `Windows O`,
with parity and the optional adjacency, on this one output. A1's exact
pending input is `H2F.A1Target w`. It supplies the three
`Nonempty (UnroundedShell ...)` witnesses on the literal sets
`w.Y i`, `w.Q i`, and `w.whole i` and their indicated physical corner
sets. E1/A1's `E1AShell` has a compiled strict shell interior producer.
H2's existing `tail_shell_compact` already gives the compactness needed
for the topological push, even while A1's chart assembly is pending.

`H2FCollarsR2.SlabPushR2` (Lean name `Poincare4D.H2F.SlabPushR2`) takes
`S : SlabLayout L`, `i : ℕ`, and carries `Y_in : w.Y i ⊆ w.whole i`,
`Q_in : w.Q i ⊆ w.whole i`, `push : C(unitInterval × w.whole i, W U)`,
`start : ∀ x, push (0,x) = x.val`,
`embedding : ∀ t, IsClosedEmbedding (fun x => push (t,x))`, and
`fixed : ∀ t x, x.val ∉ range S.collar.map → push (t,x) = x.val`.
`SlabLayout L` includes the actual four nonempty carved piece constructions
to be supplied in this lane and uses `S.collar = K`.

`H2F.A2TargetR2 L S E`, for `E : ∀ i, SlabPushR2 S i`, requires
`∃ i, ((S.Yslabs i).away.carrier \ w.Y i).Nonempty`. At every index it
requires the respective Yplus/Qplus carriers to be `range (E i).Ymap`
or `range (E i).Qmap` union the corresponding pair of slabs, and the Z
carrier to be the time-one whole-shell image union all four slabs. The
time-one image must be disjoint from the ambient interior of that union
of slabs. Y's toward slab must lie in the raw `w.Q i`. The Y away base
must lie on `w.lowerEnd i`, and Y toward, Q away and Q toward on
`w.upperEnd i` (all tested by `SlabOn` at parameter zero).
The conjunction is global in the chosen windows. A single-index
construction must be iterated before reporting the frozen A2 target.

Plan: push the whole compact shell by an increasing vertical
reparametrization, with an affine interpolation in time. Compactness
bounds the cylinder levels of the points of the shell outside the
horizontal open cap away from one, so the top push can be confined to
the existing top collar. Use literal compact product footprints over the
two faces, selecting the upper footprint inside the raw Q shell and the
lower away footprint outside the raw Y shell. Use strict nested-tail
inclusions, physical end incidence, and local compactness for footprint
selection. Certify carrier unions and any marked side data separately.

### Continuation 2 result

T2 is proved by `actualSlabPush` in `A2XLayout`. T3 is proved by
`actualA2_holds` and packaged at the anchored H1 output by `actualA2_at`
in `A2XActual`. `e1R2_arithmetic_exists` supplies the actual selected
windows. The construction uses compactness of the literal windows from
`tail_shell_compact`, so A1's cornered atlas is unnecessary for this
topological push and carving. `A2XAudit2` officially exited 0.
See the continuation section of `HANDOFF.md` for the chosen slab marks
and the separate obligations of the rounding and incidence consumers.
