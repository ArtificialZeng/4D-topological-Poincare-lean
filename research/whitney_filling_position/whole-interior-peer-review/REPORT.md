# Whole-interior filling — independent review

FINAL PASS under official Lean 4.35.0. All three final sources were read completely and freshly compiled to an independent empty object directory. No author source, original environment, canonical file or frozen prerequisite was modified.

| Reviewed source | Public theorems | Frozen SHA256 |
| --- | ---: | --- |
| `FamilyBoundaryCapture.lean` | 2 | `986c50370e0cee2a39753db516be59d53c0ff4ef164c16680e3edf91b45b1abd` |
| `HalfDiskInteriorPositionTransport.lean` | 1 | `e9dfc1137c9f5349fb94a0792258b72e8a59ca0fb7251be9c11c0348553fbdf8` |
| `HalfDiskWholeInteriorFilling.lean` | 1 | `9219a62eb7e5a857cc7eed4ec1e262585ed5fa8ae86eafaa5a50e3d339cfea5d` |

## Mixed-family capture

The disjoint-boundary case constructs `B = Jd ∩ σ ⁻¹' (range f)ᶜ`. Closedness of the actual whole stationary range makes this open; disjointness of that range from the actual complete boundary image puts the whole boundary inside `B`. Since `d = σ` on `Jd`, no strict-interior point in `B` can be a hit. The actual set `closedHalfDisk \ B` is compact, lies in the strict half-disk, and captures every interior hit. No capture hypothesis is smuggled into this case.

The finite-family theorem treats each member either by the actual raw-band constructor or by this actual disjoint-boundary constructor, then takes the finite union of the constructed compact cores. It accepts `Nonempty PreClearingBandData` as original geometric data, not a compact-capture field. The empty family is included.

This genuinely weakens the earlier condition that **every** family member contains the same upper boundary arc. It still does not cover arbitrary boundary-intersecting obstacles: each member must either satisfy the full raw stationary-band contract or avoid the **entire** prescribed boundary image. A moving sheet meeting the diameter generally satisfies neither alternative, because the band contract requires diameter avoidance. Therefore the final construction applies to the stationary side plus genuinely boundary-disjoint extra obstacles, not automatically to every sheet involved in an arbitrary Whitney configuration.

## Actual unit-disk derivative and fiber transport

The transport source acts on the literal same map `g ∘ phi`.

- An open-unit-disk source point cannot be either corner. If it were in `psi '' E`, the proved `phi (psi w) = w` on the actual half-disk, using `E ⊆ closedHalfDisk`, would contradict the original interior-hit avoidance of `E`.
- The entire new coincidence-pair set is contained in the image of the entire old finite coincidence-pair set under `(z,u) ↦ (psi z,u)`. The inverse formula is invoked only on the closed disk where it is actually proved. No whole-plane injectivity of `phi` is assumed.
- The proof forms the **actual derivative** of `Prod.map phi id`. Its first block is the actual injective `Dphi`, and its second block is the identity. Finite-dimensional linear algebra supplies bijectivity of that block endomorphism. The genuine chain rule then writes the new difference derivative as the old bijective difference derivative composed with this bijective block. Thus transversality is transported, not supplied as a desired input.
- External-source fiber uniqueness is transferred at the actual half-disk point `phi z`. The external second parameter is unrestricted in every statement.

## Same-map whole-interior construction

The terminal constructs a self-transverse immersed half-disk from the merely continuous filling and its prescribed smooth embedded immersed boundary. It then obtains a genuine initial capture from the mixed-family raw geometry. Its invocation of `CompactCapturedOrdinaryPosition` uses nested compact cores, a smaller allowed modification region and a common small bound. The underlying stable-capture argument excludes new hits in the compact transition region and retains the old map outside the allowed region. Consequently **all** new strict-interior hits lie in the compact core on which ordinary position was arranged. This is not an unjustified substitution of an open region for a theorem's compact first-source restriction.

The same final `g` and the same final finite `E` supply every conclusion. The theorem actually invokes both `parameterized_filling_data` and `parameterized_interior_position`; it does not merely import them. It outputs:

- global smoothness of `g`, immersion on the complete closed half-disk, arbitrary C0 closeness there, and equality to `σ` on an actual open neighborhood of the complete boundary;
- a genuine finite exceptional set controlling all closed-half-disk fibers, and ordinary transverse intersections on the **entire** open half-disk against every whole external source;
- finite exception/regularity/full-closed-fiber data for the literal `g ∘ phi`, exact boundary and interior images, and finiteness of all its open-disk hit parameters;
- on the **entire** open unit disk, exception avoidance at every hit, finite full coincidence pairs, bijective actual difference derivatives, and full external-source fiber uniqueness.

The original interior is not assumed immersed, self-transverse, externally transverse, ordinary, finite, or captured. No desired final map or compact capture is stored in the new input type. The actual initial geometric requirements remain substantial: the globally smooth boundary parametrization, its immersion and embedding on the boundary, proper smooth immersed self-transverse external maps, and the stated per-member boundary alternative. These have not been derived from a bare nullhomotopy or arbitrary manifold Whitney loop by this source.

This is a filling/position producer. It does not perform finite disk clearing, produce a selected ordinary boundary exit, assert `FamilyPosition` or `BoundaryData` outright, or establish arbitrary Whitney cancellation, a framing theorem or DET. Global smoothness at the two corner parameters of `g ∘ phi` is correctly not asserted. The theorem's limits match its actual statement.

## Independent execution and provenance

Session `22346` completed with exit code zero. All three source logs are empty, all four public axiom queries pass, and their axioms are confined to `propext`, `Classical.choice`, and `Quot.sound`. All 38 explicit source/object/config/freeze/checker/query hashes are unchanged. No warning, forbidden proof token or unresolved import was found. All three source SHAs match the declared final freeze exactly.

Every search-path directory containing an author object for any of the three reviewed modules was excluded, as were their author normal directories. The reviewed modules were rebuilt in their proper dependency order. Independently checked family/pre-clearing, self-filling, captured-ordinary and parameter prerequisites were reused with their exact recorded paths. Normal older caches retained the documented legacy `RelativeSmoothGerm` priority. This focused gate does not claim a full recursive import-closure rebuild.

This reviewer authored the separate boundary-germ installation and self-filling modules. They remain prerequisites only; this is not a self-review of those proofs. The independent result concerns precisely the three non-authored sources in the table.

Evidence: `evidence/verification.json`. Reproduction: `python3 research/whitney_filling_position/whole-interior-peer-review/verify.py`. No mathematical repair is requested.
