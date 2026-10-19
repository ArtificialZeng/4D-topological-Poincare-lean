# Conditional original-source restoration

The only new public theorem is

```lean
LashofOriginalCubicalHandleRestoration.cubicalIndexOneHandle_of_modelFamilyExtension
    (hmodel : ∀ k g f A hXA hAE hAC, hfront →
      ∃ N hMN hNE F, whole_original_front ∧ AgreeNear attaching F.eval g.eval) :
    LashofHandleContract.CubicalIndexOneHandleInput
```

This display is shorthand; the complete exact dependent Lean type is in
`OriginalCubicalHandleRestoration.lean`, lines22–37. Its `hmodel` type is the
complete statement in `finite_grid_handle_assembly/TARGET.md`: g has the
literal model collar as source, f has the literal expanded set as source,
A is one open physical attaching neighborhood with both real containments,
and hfront is the whole A formula. No injectivity/homeomorphism or extension
certificate beyond that explicit pending model producer is inserted.

The output is the **unchanged original definition**, including arbitrary U,
its displayed expanded/outerAttaching assumptions, original f on expanded,
original g on U, and original common `AgreeNear` input. The proof is a
CONDITIONAL reduction, not a proof of hmodel or full CX101. The model producer
is intentionally not imported, guessed, or asserted as an axiom.

1. `exists_straightened_front` reads the actual common open A from the original
   AgreeNear witness and obtains one actual e from `exists_collar_compression`.
   Its total-regular pulled-back families have equal fronts on the whole model
   collar; all these values are still the same original f/g at e(x).
2. Call hmodel with those families and **A=collar**, using its actual open
   containment and original attaching containment. Obtain one actual model N/F.
3. `restore_handle_extension` takes the physical open image e''N, pulling F
   back by e⁻¹. The actual equality e''handleCore=handleCore proves full-core
   containment; MapsTo e expanded expanded proves the physical source stays
   expanded; pointwise attaching fixing sends the model common germ to an
   original common attaching germ. Full-front equality is restored for every
   parameter and every physical source point, for the same original f.

The argument only needs MapsTo on expanded, **not** e onto expanded. The
original contract's extra U⊂expanded and outerAttaching⊂U hypotheses remain
in its exact output type, although this reduction does not need them once it
uses the common germ witness. It does not replace or redefine that contract.

Dependency identity is the single flat LashofHandleContract. The frozen
FlatSourceOpenTransport / FlatCollarGermCompression / FlatCollarGermTransport
are the previous import-only compatibility copies. Their source/main objects
are reused read-only from the earlier actual author fresh5 prefix and retain
that pending-peer status. No sample/CX001/model-grid theorem is needed by this
new proof's actual closure. New compile/audit output belongs only here.

Source: Lashof Aarhus1970 pp.312–317, actual common-germ source compression
and its inverse coordinate restoration. Existing old mathematical bodies and
all canonical sources remain read-only. This batch does not upgrade any old
source's peer/root acceptance and does not claim global B/S2/Poincare.
