# Actual signed local port exchange

`LocalPlumbingPortSwap.lean` constructs the actual self-homeomorphism

```
localPortSwap (negative : Bool) :
  GlobalSelfPlumbing.LocalPatch negative ≃ₜ GlobalSelfPlumbing.LocalPatch negative
```

in namespace `Poincare4D.LocalPlumbingPortSwap`. It is the conjugate of
`KinkyPlumbing.signedSwap negative` through the already proved actual
`closedPlumbingHomeomorph`. The signed interchange preserves the entire
closed physical cross, with a directly constructed inverse and continuity.

Its exact endpoint formula is:

```
localPortSwap_ports negative b p :
  localPortSwap negative (localPorts negative (b,p)) =
    localPorts negative (!b,p)
```

The full original torus parameter `p` is unchanged, including in the
negative/conjugated case. This is an actual quotient-space equality, proved
by injectivity of its closed physical realization and the genuine signed
involution. No seam equation is assumed as a constructor field.

`localPortSwap_realization` is the pointwise physical-coordinate formula;
`localPortSwap_involutive` proves that the same homeomorphism is its inverse.
`localPortSwap_axis` exchanges the two actual core branches with the same
original `SmallDisk` parameter. The local good locus, its actual boundary,
and the literal local axes are preserved in both directions; exact
preimage equalities for the latter two sets are also public.

The source is frozen at SHA256
`e0960f4c1eb21c9211c624e1d0726db1941b02adcb1a2935849978a1554fe891`.
`verify.py` performs a complete official Lean 4.35.0 source check, all 12
public axiom queries, and before/after hashes of the actual source closure.
Results and logs are in `evidence/`.

This local topological symmetry does not assert a preferred global framing,
a global outside extension, or standardness of any handle. No frozen
canonical, atlas, boundary, reference, or peer source was edited.
