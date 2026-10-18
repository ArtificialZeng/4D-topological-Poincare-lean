# Joint three-stratum handles on the unchanged actual W

The substantive producer is `Poincare4D.ProperJointHandles.exists_joint_family` in `JointHandleSeparation.lean`. The same-witness terminal is `exists_actual_joint_slab_handles` in `ActualJointSlabHandles.lean`.

The source-level gap described by `proper_morse_slab_crossing/HANDOFF.md` was real: the previous terminal supplied three separately separated families but did not separate the interior handles from the end boxes. This deliverable closes that joint-separation gap. Full slab crossing and the original Poincare formalization remain incomplete.

## Construction and retained conclusions

The bottom and top index sets are exactly all native critical points of the complete end restrictions in `[a,b]`. Properness and Morse nondegeneracy prove their finiteness; endpoint regularity puts their critical values in `(a,b)`. The native finite-handle producer selects charts and complete disjoint base handles. Compactness then chooses positive thickness, uniform over each entire closed base handle, inside the intersection of the original product-form neighborhood and the genuine noncritical boundary neighborhood N. No separated collection, desired thickness, or containment certificate is an assumption.

The complete end boxes form a finite closed union `endRegion`. Their membership in N proves that this union contains no ambient native critical point. The exact finite ambient critical set in `[a,b]` is then supplied to `exists_finite_disjoint_handle_charts`, using the open set `g ⁻¹' Ioo a b ∩ endRegionᶜ`. Thus even the interior chart targets avoid every end box. Native interior-point control is retained; no boundaryless instance on W is introduced.

`JointFamily` records all three families at once. Each family has pairwise disjoint complete images. Its `opposite` field proves every bottom box disjoint from every top box, using their actual height regions. `interior_disjoint_bottom` and `interior_disjoint_top` expose the remaining cross-stratum disjointness. Bent half-handles are literal compositions into these same boxes, so avoiding the complete boxes also avoids all bent attaching regions.

The complete maps and equations are retained:

- Interior: actual native five-dimensional `MorseChart`, complete closed embedding, strict original band, native chart interior, and the full lower-preimage equation `g(H(u,v)) ≤ g(p)-handleHeight D ↔ ‖u‖=1`. The unchanged `closedHandle_value` theorem still gives the full normal form for each stored chart.
- Each end: actual native four-dimensional chart, positive thickness less than one, complete closed embedding, strict original band, exact original-function product value, and the whole zero-time slice in the actual corresponding end.
- Each normalized end half-handle: the existing literal `bentParameters`, a closed embedding, complete `halfNormalForm` equation, and full lower-preimage iff for all disk and time parameters. Its strict-band control follows directly by applying the stored box `band` field to `bentParameters`.
- `uniform_scale` proves one positive lower bound simultaneously for both finite end-thickness families and every interior handle height and radius. This accommodates empty strata and equal critical values without assuming either.

The `interiorAdjunction` definition actually invokes the existing `ProperMorseHandleAttachment.handleAdjunctionHomeomorph` on each newly selected interior chart. Its codomain is the same original lower sublevel union that entire closed handle. This is the concrete existing local attachment consumer; it does not identify that union with the entire higher sublevel.

## Same actual witness and assumptions

`exists_actual_joint_slab_handles h p c hc` obtains `ProperMorseSlabCrossing.exists_actual_three_stratum_handles h p c hc` once, retains its entire original tuple, and appends `HasJointSlabHandles U g f₀ f₁ ℓ` to it. The actual U/W/g/f₀/f₁/ℓ/D/K/R/S, cap, proper end maps, end-relative proper SDRs, contractibility/SC/SCI, all five StepControl controls, regular levels, and previous handle conclusions are unchanged. The appended certificate uses one genuine noncritical boundary neighborhood for every original adjacent slab. Its jointly selected charts may be smaller than the old separate certificates; no claim equates the two selections.

The only original top-level geometric assumption beyond h and p is the same explicitly compatible puncture smoothing c/hc. At the local producer level, smooth Morse data, proper end functions, compact sublevels/finite ambient critical sets, real product neighborhoods, the actual noncritical boundary neighborhood, and endpoint regularity are inputs. All are existing outputs of the preserved same-W producer. None assumes the intended joint collection or a slab-crossing homeomorphism.

## Integration and remaining work

Root can import `ActualJointSlabHandles` using the two frozen mathematics sources in order: `JointHandleSeparation`, then `ActualJointSlabHandles`. The selected read-only native/frozen prerequisite prefixes and complete resolved-source/object provenance are recorded under `evidence/`. Only this assigned directory was written. Canonical integration belongs to root.

The next unresolved map remains a full crossing of the unchanged original slab, with actual regular-region dynamics/attachment and end control. The local adjunction target is only the lower sublevel union the selected handle. No full-slab flow, whole-slab attachment, global handle decomposition, cancellation/trading, Freedman product/DET, Euclidean puncture, or original sphere recognition is claimed.

Verification details and final hashes are in `verification.json`, `source-sha256.json`, and `source-sha256.txt`. The failed first fresh gate is retained separately as `evidence-failed-001`; it was a syntax error introduced during warning cleanup, not a mathematical premise failure. The completed successful gate is `evidence/`.

## Completed verification

Official Lean 4.35.0 rebuilt both whole mathematics sources from absent local evidence objects with exit code 0, zero warnings, and zero diagnostics. The native `collectAxioms` audit enumerated every compiled declaration owned by the two mathematics modules, without excluding private or internal names: **127 total (126 + 1)**. This includes the private local charted instance, private helper proofs, structure constructors, projections, recursors, generated size functions and other generated declarations. Every axiom set is contained in `{propext, Classical.choice, Quot.sound}`. The audit also rejected any own axiomatic or unsafe declaration and completed successfully.

The gate resolved **7140** source headers and reused **7137** imported objects read-only. All **61187** tracked source/object/companion/configuration hashes were unchanged across the fresh build. Development objects were excluded from the evidence loader path. `evidence/spec-preservation.json` independently checks that the original terminal statement is preserved verbatim with only the new conjunct added.

This is an author verification, not an independent peer review. The model/effort recorded for the resumed worker is gpt-6-astra / ultra, matching `process.json`. Root alone integrates the frozen result.
