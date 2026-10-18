# Arbitrarily many actual local plumbing ports

This batch constructs the literal finite-kink ports and quotient for every
natural number `n`, including zero. No desired embedding, disjointness,
separation, atlas or local-neighborhood assertion is a constructor field.

## Actual geometry

`Poincare4D.FiniteKinkPorts` uses labels `Fin n × Bool`, complex-plane centres

```
center (k,b) = 4*k + (if b then -1 else 1)
```

and outer base radius `4*(n+1)`. The original fixed local radii are retained:
port radius R = 1/4 and normal radius r = 1/8. In particular the old
`false ↦ +1`, `true ↦ -1` port order is preserved in every pair.

`center_separation` proves distance at least two between every two distinct
labels, using the actual integer index gap and both Boolean cases. The base
is one closed outer disk with the union of all `2*n` open inner disks
removed. `outsidePort` is the literal translated circular face times the
normal disk. Its continuity, joint injectivity, closed embedding, each
individual closed port embedding and pairwise disjoint images are proved.

`bandRadius n = outerRadius n - 1` defines a retained outer band. Every port
base has norm at most `4*n + 5/4`, strictly below this band. The entire band
is proved to miss all holes, and the actual outer torus has a closed
embedding into it, disjoint from every port.

## Actual finite quotient

`Poincare4D.FiniteKinkPlumbing` forms the single ordinary adjunction of
`Σ k : Fin n, LocalPatch (sign k)` with that one outside disk bundle. Its
trace uses all labels and the actual original signed local-port maps.
The quotient is genuinely compact Hausdorff. The full local union, every
individual local piece, the outside piece and the retained outer torus
have actual closed embeddings. Different local-piece images are disjoint.
Their union with the outside image is the whole actual quotient.

`outerOpenMap` is an actual open embedding of an entire neighborhood of the
retained outer marking. The full marking image is proved contained in its
range. These are relative-topology statements on the existing quotient,
including the outer boundary, rather than a claim about an open subset of
the ambient complex vector space.

The existing `FiniteMarkedAttachment` is specialized to attaching whole old
plumbing blocks by their radius-three outer solid tori; it is not silently
identified with these radius-R local patches. This batch reuses its proved
underlying ordinary-adjunction separation and off-trace APIs with the
actual new local patches and actual port maps.

## Complete representatives and zero kinks

`FiniteKinkRepresentatives` gives full quotient preimages of arbitrary
subsets of either branch image. The opposite branch contribution is exactly
the corresponding transported attaching subset. `preimage_image_trace`
identifies the complete preimage of every trace subset, with no extra
labels. `preimage_image_outerOpenMap` excludes every local representative
for every subset of the protected outer neighborhood.

When `n = 0`, the hole union and the local-piece union are empty. The actual
outside base equals the radius-four closed disk. Surjectivity of the actual
outside inclusion is proved by quotient induction. `zeroHomeomorph sign`
then gives a genuine homeomorphism of the zero-kink quotient with

```
closedBall (0 : ℂ) 4 × closedBall (0 : ℂ) (1/8).
```

This is a result about the constructed space, not a separate zero-case
space definition.

## Verification and scope

The three proof sources are frozen. `verify.py` runs full official Lean
4.35.0 source checks in dependency order, queries all 67 public declarations
including all three named instances, and compares the actual recursively
resolved source hashes before and after. Evidence and logs are in
`evidence/`.

This batch supplies actual ports, separation, topology and representative
formulas for arbitrary finite `n`. It does not yet supply a complete general
finite-kink atlas, a global core with exactly `n` pairs of double fibres,
its fundamental group, a preferred framing, or handle/Casson standardness.
No canonical225, original reference, or previous frozen source was edited.
