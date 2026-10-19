# Empty spatial initialization for the actual exhaustion

The module constructs a genuine regular family on the open spatial domain `⊥`, its representative at the empty carrier, and a genuine physical formal representative over the **whole** `unitInterval`. It supplies exactly the two endpoint germ equations needed by `exists_actual_perforated_compact_extension` and its iteration, using the given original global point-parameter formal representative `φ` on `univ`.

There is no global regular-family assumption. The parameter spaces remain `Parameter ⦋0⦌` and `unitInterval`; the existing empty-parameter lemma is neither imported for this purpose nor applied. The empty spatial source makes the local-homeomorphism condition legitimate by elimination of a nonexistent spatial point. Endpoints agree as spatial germs, using the existing `LashofEmptySpatialGermExt.formal_germ_empty_ext`; no equality of global representatives is claimed.

This is the zero stage of the already specified spatial-exhaustion construction. It proves no nonempty extension, open immersion, smoothing, DET, or Poincaré conclusion. The difficult nonempty extension and exhaustion steps remain in their own consumers.

## Deduplication and reuse

Bounded inspection: `original_low_handle_union_extension/EmptySpatialGermExt.lean`, actual global formal seed, `initial_carrier_representatives`, `RegularFamilyGerms`, `RegularDifferential`, `FormalSpatialGerms`, `FormalReparam`, `LashofHandleContract`, and the original finite extension terminal. Existing empty-spatial germs are unique, but no actual arbitrary-target empty-spatial regular representative plus whole-interval initialization producer was present in this direct closure. Existing `EmptyParameterGerm` concerns a different domain.

## Build

`python3 compile.py EmptySpatialInitialization.lean EmptySpatialInitialization`

`python3 compile.py ActualConsumer.lean ActualConsumer`

Use this directory as the working directory. The inherited official Lean 4.35 object banks are read-only. Only this directory's `objects` and `evidence` are written. `ActualConsumer.lean` checks the actual Euclidean4 target and original M topology, not a surrogate model. Six owned mathematical declarations are individually queried for transitive axioms in the main source.

Mathematical provenance: the empty-carrier base case of the local-to-global realization/exhaustion argument, consuming the actual representative types of the Lashof formalization. It is an elementary initialization lemma, not a separately attributed deep theorem.
