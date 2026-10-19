# Exact original cubical index-one binding

Status: written while waiting for the model author's immutable formal receipt;
no development/old-shadow model object may be used to compile this target.

```lean
theorem LashofOriginalCubicalHandleBinding.cubicalIndexOneHandle :
    LashofHandleContract.CubicalIndexOneHandleInput :=
  LashofOriginalCubicalHandleRestoration.cubicalIndexOneHandle_of_modelFamilyExtension
    LashofFiniteGridAssembly.exists_model_family_extension
```

This is the actual binding of the real model producer, not another conditional
statement or an added assumption. The unchanged contract quantifies arbitrary
k and original U⊂expanded containing outerAttaching, original f on expanded,
original g on U, and their common AgreeNear attaching input. It outputs an
actual open N containing the whole original core, N⊂expanded, true total
RegularFamily F, the entire original f front and the same original g common
attaching germ.

The producer was read at FiniteGridHandleAssembly.lean:67–80. Its parameters
are exactly `k g f A hXA hAE hAC hfront`, with g on literal collar, f on literal
expanded, A open containing attaching and contained in both sources, whole-A
front equality, and the expected model N/F full-front/germ conclusion.
This matches the restoration theorem's explicit hmodel type, including the
same single flat Contract, with no apparent type mismatch. A formal source
compile is intentionally deferred until the model final freeze/object arrives.
Any actual mismatch will be reported rather than changing the contract.

The source imports only OriginalCubicalHandleRestoration and
FiniteGridHandleAssembly. It does not duplicate either proof or change the
restoration directory. Both source/object identities must be locked in the
new gate; all model target3 objects must come from its actual formal fresh
prefix, not development or a previous shadow. New target source and outputs
remain within this directory. The earlier sample/CX001, compatibility copies
and producer proof dependencies retain their actual pending reciprocal/root
acceptance state. AUTHOR closure is not accepted full B/S2/Poincare.

Source: Lashof Aarhus1970 pp.312–317; the frozen original cubical contract,
real finite-grid incoming-face assembly, and actual compression/inverse
coordinate restoration. No Git, Claude, canonical edit or old-cache write.
