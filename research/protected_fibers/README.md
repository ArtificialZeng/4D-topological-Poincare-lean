# Protected fibers: the finite-patch invariant

Source: `formal435/Poincare4D/ProtectedFibers.lean`.

For arbitrary maps `f, g : Y → Z`, the two hypotheses

```
EqOn f g (g ⁻¹' P)
f ⁻¹' P = g ⁻¹' P
```

prove equality of every fiber over `a ∈ P`, and hence
`SingularValues f ∩ P = SingularValues g ∩ P`.
Pointwise agreement alone would not exclude additional fiber points arriving
from outside the old protected preimage; the complete preimage equality is
used to exclude precisely those points.

For `P = Bᶜ`, this gives

```
SingularValues f ⊆ SingularValues g ∪ B.
```

If `B` is closed, it further gives

```
closure (SingularValues f) ⊆ closure (SingularValues g) ∪ B.
```

Consequently any set `D` disjoint from both `B` and the old singular closure
is still disjoint from the new singular closure. No continuity or topology
on the map domain is needed; only the closure results require a topology on
the base.

## Finite-patch use

When a replacement is performed in a closed cell `B`, the protected output
of `AdmissibleDiagram.localReplacement` supplies exactly the two displayed
hypotheses. Every subsequently selected cell `B_j` disjoint from `B` and
the old target singular closure therefore stays regular for the new target
map. Its complete target preimage remains unchanged by applying the protected
output with `P = B_j`; the source map `r` remains unchanged as well. Thus
the already established `B_j` fiber rectangle remains the same subset of
the prescribed neighborhood `N`.

The exact left-part update is `A_new = A_old \ U`: each local operation only
deletes its retained core from that part. These are the invariants for a
finite sequence of disjoint-cell replacements; this note does not itself
claim to have implemented that sequence or a global shrinking limit.

## Verification

`lake build Poincare4D.ProtectedFibers` succeeded on Lean 4.35.0-rc3,
3381 jobs, no warnings or errors. All five theorems were queried with
`#print axioms`; only `propext`, `Classical.choice`, and `Quot.sound` occur.
The source contains no `sorry`, `admit`, new axiom, `opaque`, or `unsafe`
declaration. Exact command, source hashes, compiler output, and axiom audit
are retained in `build.json`, `build.log`, `AxiomAudit.lean`, `axioms.log`,
and `axioms.json`. Existing modules and the main aggregate were not edited.
