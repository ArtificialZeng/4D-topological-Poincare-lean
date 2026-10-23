# Compact-piece exterior replacement

Author-compiled candidate, not full geometric cancellation.

`Poincare4D.CompactPieceReplacement.compactPieceReplacementTarget_holds`
and `compactPieceReplacement_raw` prove the exact pre-frozen raw contract:
for a Hausdorff X, compact Z, L⊆Z, an ambient-open O⊆Z, and J:Z≃ₜL fixing Z\O,
there is K:X≃ₜ(Zᶜ∪L) agreeing with J on Z and with the identity off Z.
No compactness of X, manifold structure, or extension-success input is assumed.

The forward map is J/identity; the inverse is J.symm/identity. Compactness of Z
makes Z closed and transfers through J to closed L. Both maps are proved
continuous by gluing on closed covers using O and its preimage in the target.
Both inverse laws and both pointwise markings are proved directly.

The source of this local topological gluing lemma is the closed pasting argument,
as implemented by Mathlib ContinuousOn.union_of_isClosed; the project consumer
is the actual CP3 transfer59e40b830 plus forthcoming original X1. This is a new
proved supplier for that consumer, not a new assumed form of Freedman's theorem.

Five final modules compile under Lean4.35.0, zero warnings. Audit checks ALL9
owned declarations including generated/private declarations, transitive axioms
limited to propext/Classical.choice/Quot.sound, no unsafe/partial/implementedBy
or custom axioms, and exact frozen target/raw type. See VERIFICATION.json and
build/AuditReplacement-001.json. Failed attempts are retained and not counted.

Still missing: actual X1 sublevel openness and concrete nested-subtype instantiation,
identification with the original lower sublevel, physical-end/deep-part laws,
supplied Whitney isotopy/normalization producers, actual proper infinite product,
DET and infinite Casson standardness. Independent milestone review remains pending.
No whole-library rebuild, public push, or global permission/account change.
