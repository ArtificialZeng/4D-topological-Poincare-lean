# Actual formal-model independence

Status: author verified. Exact original formal quotients; no `sorry`, new
mathematical axiom, assumed equivalence, filler, or realization. This package
closes model independence, not general-source B, smoothing, DET or Poincare.

## Public consumers

Prepend this directory's `objects` to LEAN_PATH.

- `import FormalModelIndependence`
- `LashofFormalModelIndependence.modelIso (E := E) (E' := E') (M := M) (Q := Q) X`
  is an actual isomorphism between the two original formal simplicial sets.
  Both valid original ChartedSpace structures are ordinary inputs. No
  compatibility between their chosen atlases is assumed or needed: the
  underlying tangent microbundle is the actual diagonal in M×M.
- `restriction_square` preserves the literal original restriction maps.
- `changeGerm_reparam` preserves every continuous parameter pullback.
- `import ModelDifferential`
- `LashofFormalModelIndependence.differential_square` identifies the actual
  differential followed by the iso with the actual differential for E'.
  M is metrizable as in the original differential API; no new target property.

## Data and semantic boundaries

`familyTotalIdentity` is kernel checked as the identity homeomorphism on the
same physical pullback type and topology. The explicit representative
constructor copies domain, base, map source and values unchanged. All bundle
conditions are the original conditions on projection and diagonal section.
The iso has actual inverse quotient maps; it covers all simplicial faces and
degeneracies. The differential proof intersects the independently chosen
sources and proves equality by actual evaluations at both physical points.
It never equates chosen sources or tangent bundles of different model types.

The target homeomorphism and construction of suitable charted-space instances
for specific model products are separate consumers. This package neither
constructs a global smooth structure nor supplies general-source B by itself.

## Validation

`author-verification.json` selects exact successful numbered receipts:
Contract-001 (typed target, not a theorem), FormalModelIndependence-001 and
ModelDifferential-002. The 21 proof/API queries have only propext,
Classical.choice, Quot.sound; zero final warnings. The earlier failed
ModelDifferential-001 is preserved and is excluded from acceptance. It
exposed only a definitional-transparency issue in rewriting an identity
inclusion; explicit original-domain typing repaired the tactic.

Build with this scope's `compile.py`, `environment.json`, and the existing
immutable dependency banks. No old source or bank was edited.
