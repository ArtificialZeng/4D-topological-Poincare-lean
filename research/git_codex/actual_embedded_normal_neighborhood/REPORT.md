# Actual embedded normal neighborhood — compiled packet

Dispatch: `f78731f5d`, task snapshot pinned in `environment/task.json`.
All writes for this packet are inside `actual_embedded_normal_neighborhood/`.
The sealed immersed predecessor remains unchanged: all 514 entries of its
manifest were checked, as were nine source/object/success-receipt supplier pins.
No Git, model dispatch, other-author edits, or CLI1 plumbing work was performed.

The frozen full generic raw contract is proved. From the same native smooth
`d : ℂ → X`, compact contractible `S`, injective native differential and target
interiority along `S`, and genuine `InjOn d S`, the producer constructs open
`Ω ⊇ S`, positive `ρ`, and the internally constructed actual normal family `H`.
The conclusion retains the same zero section, genuine smooth quotient frame,
horizontal/vertical first-jet formulas and full rank, and proves both
`IsLocalDiffeomorphOn ... ∞ H (Ω ×ˢ ball 0 ρ)` and `IsOpenEmbedding` of its
restriction into the SAME native target `X`.

There are no raw family, inverse, frame, or tube-success inputs. The target
retains its physical half-space model; no assumption that the whole target is
compact or has empty boundary is introduced.

## Actual proof and consumers

1. `CompactInjectionRoom.lean` proves a stronger topological supplier than the
   finite-dimensional frozen CP1 target. For compact `K`, continuity and local
   injection along `K`, and injection on `K`, it produces one open injective
   neighborhood. At diagonal pairs, local injection excludes unequal points
   with equal images; at distinct pairs of `K`, continuity and the Hausdorff
   target separate the images. Thus `K × K` avoids the closure of the bad-pair
   set. The generalized compact tube lemma then gives a single room. This
   proof needs no additional precompact source hypothesis and covers empty `K`.
2. `NativeLocalInverse.lean` constructs a real native partial diffeomorphism
   from the actual differential of `H` at an interior target point. It uses
   the actual interior chart, native chain rule, coordinate inverse-function
   supplier, an explicit restriction of the coordinate inverse to its valid
   room, source translation, and the inverse target chart. Both directions
   are native smooth. A local inverse is never treated as global injection.
3. `EmbeddedNormalNeighborhoodCore.lean` internally obtains the sealed full
   immersed family. On `K = S × {0}`, its first jet supplies the actual local
   inverses, and **the raw `InjOn d S` supplies injection of `H` on `K`**.
   CP1 gives a single injective room. Intersecting with the smooth-family and
   local-diffeomorphism rooms and applying the compact source/normal tube
   supplier yields one `Ω` and positive `ρ`. Local openness and the independently
   established injection prove the open embedding of the entire product.
4. `RawEmbeddedNormalNeighborhoodConsumer.lean` literally repeats the frozen
   raw contract. Public entry point:
   `Poincare4D.ActualEmbeddedNormalNeighborhood.actualEmbeddedNormalNeighborhoodFinal`.
   `EmbeddedImageInverseConsumer.lean` supplies, under the same raw inputs and
   for the same resulting `H`, an explicit homeomorphism from the product onto
   its full image, with forward map exactly `H`. Its image is open by the
   accompanying open embedding. The local native smooth inverses are explicit
   partial diffeomorphisms in the local-diffeomorphism conclusion.
5. `OriginalEmbeddedNeighborhoodCore.lean` preserves the existing actual A/D
   disk `β`, signed boundary/collar packet, isolated double-point packet,
   protected compact collar and relative homotopy. It inserts only the
   explicitly conditional conclusion
   `InjOn β (planeCoordinates ⁻¹' lens) →` the full embedded-neighborhood output.
   `RawOriginalEmbeddedNeighborhoodConsumer.lean` literally repeats this second
   frozen target. Public entry point:
   `Poincare4D.ActualEmbeddedNormalNeighborhood.originalEmbeddedNeighborhoodConditionalFinal`.

`EmptyCore.lean` handles the edge case explicitly: a contractible subtype is
nonempty, proved using its equivalence with `Unit`, so the generic target never
silently installs a false contractibility instance for the empty set. Independently,
the empty-product restriction of any `H` is proved to be an open embedding.

## Compiled checkpoints and reproducibility

| Checkpoint | Actual all-owned declarations | Receipt |
| --- | ---: | --- |
| Compact injection supplier | 7 | `CP1_COMPACT_INJECTION.json` |
| Native local inverse producer | 35 | `CP2_NATIVE_LOCAL_INVERSES.json` |
| Full generic embedded neighborhood | 41 | `CP2B_FULL_EMBEDDED_NEIGHBORHOOD.json` |
| Same original A/D conditional consumer | 48 | `CP3_ORIGINAL_CONDITIONAL_CONSUMER.json` |

The final gate covers all 16 owned non-gate modules, including private and
generated declarations, and all four declaration-free audit modules. Every
owned declaration has only `propext`, `Classical.choice`, and `Quot.sound` as
transitive axioms; owned axioms, unsafe/partial declarations and implementation
substitutions are rejected. Both Targets compiled before their Cores and remain
byte-identical to their freezes. Three exact expanded raw consumers were
text-compared against the corresponding frozen propositions.

Official Lean 4.35.0 Release `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` was used.
The binary SHA is in `environment/toolchain.json`. Every one of the 24 attempts
has an exact source snapshot, log, archived environment and source-bound JSON
receipt. Twenty attempts succeeded. Four failures are preserved: native tangent
coercion/simplification errors, a partial-diffeomorphism coercion rewrite,
an import attempted before its object existed, and an unknown empty-set lemma
name. Their successful replacements are separately receipted. No watchdog
failure occurred; the wrapper retains its 240-second/5-GiB limits.

Run `python3 environment/verify.py` from this scope to recheck the receipts,
objects, target freezes, supplier pins, predecessor manifest, all-owned gate
coverage and literal consumers. It updates only this scope's `VERIFICATION.json`.
`RECEIPTS.json` indexes the complete attempt history. `MANIFEST.json` hashes every
packet file except itself.

## Exact remaining scoped DAG

The generic contract and the task's conditional original connection are complete.
The following mathematical inputs/constructions are not supplied by this packet:

* **Original application:** genuine injection of that very `β` on
  `planeCoordinates ⁻¹' lens` → this packet's conditional consumer → an embedded
  native normal neighborhood of that disk. The first node is unsupplied and is
  not implied by finite double points or absence of triple points. It can fail
  for a genuinely self-intersecting original disk.
* **Double-point route:** compatibility of an immersed global family with the
  actual finite double-point plumbing is CLI1's separate allocation. No result
  about that compatibility is asserted here.
* **Framed Whitney route:** an embedded neighborhood/free quotient frame does
  not supply a prescribed boundary-compatible Whitney framing, its obstruction
  calculation/correction, or the geometric Whitney move. Those remain separate
  inputs/constructions before any associated cancellation claim.
* **DET/original goal:** no new embedded DET core, locally-flat-to-smooth upgrade,
  actual all-pair geometric cancellation, or original 4D Poincare theorem is
  produced. This packet does not resolve those downstream nodes.

In particular, the generic theorem is an actual raw producer under its required
embedding hypothesis; it is not a conditional success wrapper assuming the
desired normal family or inverse. Only the original A/D application retains the
explicit, genuine disk-injection condition required by the task.
