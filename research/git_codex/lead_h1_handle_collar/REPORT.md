# LEAD-CX-H1-HA0A report (2026-11-13)

Status: **CONDITIONAL; frozen HA0a remains OPEN**. The original
`poincare_4d_topological` is INCOMPLETE. Claude retains leadership.

## Proved interface

`Poincare4D.H1.Handle.handleCollarTarget_holds_of_compactLevelCollars`:

```lean
hcCompactLevelCollarsTarget U → handleCollarTarget U
```

This concludes with the exact imported frozen `handleCollarTarget U`.
There is no unconditional `handleCollarTarget_holds` in this scope.

The remaining analytic hypothesis `hcCompactLevelCollarsTarget U` is defined
in `source/HCCollar.lean`. For each `X`, `N : NeatFrontier U X` and compact
`K ⊆ {w | N.ρ w = N.c}`, it asks for an open neighbourhood R of K, one η>0,
and `HCLevelCollars N R η`. That record contains three maps:

- fflow smooth on R × (-η,η), zero at time zero, raising ρ exactly by time,
  and preserving both original strata.
- bflow smooth on (bottom⁻¹ R) × [0,η), zero at bottom, preserving ρ,
  entering the interior at positive time, injective on its full stated domain.
- tflow with the corresponding top properties.

Their zero-time identities are needed only over R; the assembly supplies
the global zero-time identities required by the frozen CollarData.
This analytic supplier is **not proved** and is not an axiom. It does not
mention batches, O, G, disjointness, or compact-neighbourhood fields.

## Modules and actual content

| Module | Official receipt | Exit | Content |
|---|---|---:|---|
| HCCompact | build/HCCompact-001.json | 0 | Compact coreDom, core disks and finite union; open G around all cores with compact closure and closure G ⊆ O |
| HCUniform | build/HCUniform-001.json | 0 | Uniform thin-level-band inclusion in an open neighbourhood of a compact level |
| HCCollar | build/HCCollar-001.json | 0 | Conditional exact-target assembly, time restriction, global extensions, injectivity restriction |
| HCFlow | build/HCFlow-001.json | 0 | Uniform jointly smooth capped-cylinder flow near any compact K from a supplied smooth compactly supported field tangent to both ends; pointwise normalized directions |

All four official sources and objects match their receipt hashes. No failed
official attempts and no watchdog kills. Only harmless style, unused-variable
and deprecation warnings occur. Probes are development records, not evidence.

HCCollar chooses compact G independently of the analytic maps, takes
K = closure G ∩ {ρ=c}, obtains R and η from the explicit input, and uses
HCUniform to choose δ>0 such that the δ-band in closure G lies in R. It sets
ε=min(δ,η). Piecewise identity extensions agree with the germ maps everywhere
on the frozen smoothness domains. They therefore preserve smoothness there.
Both boundary maps retain full-domain injectivity by restriction. Pairwise
disjointness is not needed for this collar construction.

HCFlow proves a useful analytic substep, not a normalized field supplier.
For a supplied smooth compactly supported V tangent to both ends it constructs
an actual flow with the flow law, zero-time identity, both-stratum preservation,
and integral curves. A finite open cover yields one smooth neighbourhood and
one positive time for any compact K. It also proves vectors with dρ(v)=1 at
level points, and vectors with d(ρ∘bottom)(v)=1 / d(ρ∘top)(v)=1 on the faces.
These pointwise vectors are not claimed to vary smoothly.

## Analytic routes checked and remaining obstruction

Mathlib Geometry/Manifold/IntegralCurve/ExistUnique.lean explicitly leaves
boundary trajectories as a TODO. The existing continuous compact collar
theorem does not supply the frozen smoothness and ρ identities.

However, the prepared library **does** contain a hand-built capped-cylinder
boundary-flow construction: CappedBoundaryLocalFlow → CappedUniformLocalFlow
→ CappedNativeCompleteness. HCFlow imports and uses its official object. Thus
raw boundary ODE existence is not the final obstruction once the required
smooth tangent field is supplied. Its transitive dependencies are audited.

The old `exists_compact_native_regular_slab_field` cannot be applied to an
arbitrary NeatFrontier directly: it requires bottomForm/topForm product-germ
equalities, compact entire slabs and a compact exhaustion, none supplied by
this frozen target. HCFlow adds none of these assumptions to the frozen type.

Still missing: construct compatible smoothly varying normalized tangent
fields/local level coordinates from N, obtain uniform local exact ρ control,
and construct the injective inward bottom/top collars preserving ρ.
The three-map compact-level germ remains the explicit open analytic supplier.

## Audits and provenance

HCAudit-001/002/003 receipts all exit 0, following HCCompact, HCUniform and
HCCollar respectively. They check exact interfaces, frozen/open status, all
owned declarations and the transitive constant closure, throwing on a missing
constant or an axiom outside propext, Classical.choice, Quot.sound.
Final `build/HCAudit-004.json`: exit 0, 68 owned roots, 52,205 transitive
closure constants, exactly propext/Classical.choice/Quot.sound. Exact conditional
HA0a and compact-flow wrapper types pass. All four module interfaces are audited.

Frozen H1HandleTargetR21 source read from the assigned claude-q scope; SHA256:
`a4bba8b735ce59d0f2a89fe9e85262fe241791ae1442bd7bbb9ccf22144f434d`.
No frozen file, environment, toolchain, configuration, Git state, or other scope
was modified. No sub-agents, network, or installs were used.
