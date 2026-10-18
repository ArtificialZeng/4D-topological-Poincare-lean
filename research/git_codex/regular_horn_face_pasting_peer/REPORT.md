# Regular horn face pasting — independent nonauthor PASS

Both complete frozen bodies were read: `HornFaceCoordinates` 137 lines and `RegularHornFacePasting` 122 lines, including the private empty-simplex argument. No mathematical or API blocker was found. Ordinary two-deletion compatibility really gives equality on every actual face overlap; the output is a genuine total `RegularFamily` on the **same entire M**. This is internal Codex nonauthor review, not Claude reciprocal acceptance.

The author FINAL SHA `cf026080941b0a75ee059fb599a664c6013764cd0857dc9d6ccd202f427bc954` and all **55** frozen artifacts were checked. The unchanged source hashes are:

| source | SHA256 |
|---|---|
| HornFaceCoordinates.lean | `4f7b61bf5420b349bc5a0e5f17fc4c1fcb9dcc76cfc131d3c9ab650c0f8cc6b6` |
| RegularHornFacePasting.lean | `58bdc9ddf7b57da75cb801502010b66b1aafa242683e3730720ee548effbe736` |

## Why the stated compatibility covers every intersection

The parameter spaces are the real `Convexity.StdSimplex.coordinateSet` subtypes with nonnegative coordinates summing to one, not merely named abstract faces. The coface inserts zero at the selected vertex and preserves each other coordinate. `coface_range_iff` reconstructs a preimage by literally deleting that zero coordinate and proving the remaining sum is one. `coface_injective` recovers all those coordinates.

For an actual equality `coface j z = coface k w`, the case j=k uses injectivity. Otherwise write k=j.succAbove b. Comparing the k-coordinate gives z_b=0. Zero-coordinate deletion produces an actual `u : DoubleFace m` with z=coface b u. The exact native Fin two-deletion identity makes `coface j (coface b u)` equal `coface k (coface (b.predAbove j) u)`; injectivity of the k-coface then identifies the original w. The supplied ordinary double-face equality therefore applies at the **same original x : M**. This is a proof of whole-overlap equality, not a compatible-cover certificate taken as input. A higher codimension point still belongs to each pair of faces under comparison, so no separate unproved higher-overlap condition is required.

`faceHomeomorph` has standard coface forward map and literal coordinate-deletion inverse, with both inverse equations and both continuity directions proved. Actual horn membership gives the finite face-carrier cover; each carrier is closed by continuous coordinate evaluation. Proof arguments j≠i are propositions, so different proof witnesses do not change the face family.

At m=0, Face0 is the true one-vertex simplex, DoubleFace0 is the true empty zero-vertex sum-one subtype, and the horn of the one-simplex contains exactly the non-omitted vertex. The private `no_zero_vertex_simplex` uses the actual impossible sum equation. Thus compatibility over the empty double face is correctly vacuous; no m>0 assumption or spurious intersection is inserted. The independent reader additionally typechecked the producer's actual identity witness at m=0, i=0, M=ℝ.

## Why this is total regularity, on unchanged M

Each face family is reparameterized along its explicit inverse face homeomorphism using the accepted actual parameter-base-change operation. `exists_regular_horn_of_face_subtypes` invokes `LashofFiniteParameterPasting.exists_paste_finite` on the finite actual closed face carriers. I read that complete 208-line prerequisite and the exact old base-change/closed-target-descent sources. The finite producer first pastes continuous evaluations, then proves the **total** map `(p,x) ↦ (p,F.eval(p,x))` is a local homeomorphism. It uses closed TARGET carriers S×Q and their actual preimages S×M; the restrictions are conjugate to the supplied regular total maps. This prevents confusing source-only closed descent or spatial-fiber regularity with total regularity.

The final theorem preserves every original whole-face evaluation for every original x. There is no shrinking of M, no target chart, no spatial/global injectivity assumption, and no Hausdorff or compactness hypothesis on M or Q. `exists_identity_horn_from_standard_faces` genuinely invokes the producer on identity face families and proves the entire resulting evaluation equals x, for every m/i. No desired horn family or desired regularity is hidden as an input.

The flat `LashofHandleContract` definition was read: `RegularFamily.regular` is exactly local-homeomorphism regularity of the total product. The actual loader contains this one flat identity and no canonical-qualified duplicate. Lashof printed p294's actual local OCR page was read: it pastes compatible regular face maps on the all-but-one-face A before applying a parameter retraction. This package supplies that raw-face step only; it neither supplies a filler nor the choice of common spatial representatives of germ classes.

## Independent mechanical result and exact dependency limits

Official Lean 4.35.0 freshly compiled the two whole frozen sources into an initially empty independent `evidence/objects/`. Both logs are empty. The independent native reader used module ownership with `setExporting false`; all **34=27+7** declarations were checked, including the private helper and generated/internal declarations. There are 22 ordinary public declarations, 1 private, and 12 internal including that private name. Owned axioms, unsafe, partial, and implemented_by declarations were rejected; recursive axioms were only propext/Classical.choice/Quot.sound. There was no author/development target fallback. No failed proof or mechanical attempt occurred in this review.

The actual loader is **5911 = 2 fresh + 5909 reused**. All 5909 old source/selected-object/physical-object/SHA bindings exactly match the author's fixed choices, verified first by a separate prior-loader run and again after target compilation. Of these, **5906** also exactly match the existing horn-peer source/main bank. CubeSimplex resolves to its nonauthor peer object; FiniteParameterFamilyPasting resolves to its nonauthor peer object. Those prerequisite freezes (23 and 5 artifacts) were checked. Historical pending reciprocal/root statuses are unchanged: a bank match is not a new opposite-engineer approval of every ancestor.

The other **three** modules are LegacySingularInterface, Singular.SimplexHorn, Singular.SimplexHornFilling. They are existing native reference-build source/main snapshots absent from that earlier peer bank. Their exact original source and actual physical main-object hashes are locked before/after. The used face-zero/coordinate-preservation proofs in SimplexHornFilling were source-read; the read Codex copy was hash-compared with the actual selected legacy source. **These three were not freshly rebuilt or newly wholly semantically accepted.** The reader's transitive axiom check covers the declarations actually used by the two new targets. No unrelated horn-filler theorem is being counted as a reviewed prerequisite result.

All **11910** tracked source, physical main-object, tool and control-file hashes remain fixed. The old closure was not rebuilt, and all old companion/sidecar files were not exhaustively rehashed.

I did not author either target. I authored CubeSimplex and older ParameterBaseChange/ClosedCoverLocalHomeomorph prerequisites; those existing independent objects were reused with those roles disclosed. FiniteParameterFamilyPasting is the other agent's earlier source, reused through its distinct nonauthor peer. This review does not claim that its ancestors were all independently authored from this reviewer or newly accepted.

Not established here: choosing common representatives from germ classes, deriving whole-value equality from mere germ compatibility, a simplex filler/full Kan theorem, general relative B, S2 or Poincaré. This bounded raw-face producer passes at its stated dependency boundary. Only this peer directory was written; no author source/evidence, old cache, shared/canonical source or Git state was modified.

Verification SHA256: `bbd815f07b2f0a7a3d2f6eed28a36ce9c2744b4cf3d29c1ded07ff93ecd0391a`.
