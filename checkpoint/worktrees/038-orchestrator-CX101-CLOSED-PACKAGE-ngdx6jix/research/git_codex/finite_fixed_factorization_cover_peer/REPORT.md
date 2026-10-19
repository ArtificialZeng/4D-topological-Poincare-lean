# Finite fixed factorization cover — internal nonauthor review

**PASS for this exact producer.** The complete158-line source and all structure/
private proof fields were independently read. Official Lean4.35.0 fresh1
recompiled the frozen actual Codex-worktree source into an empty peer prefix,
zero diagnostics; native all51 owned declarations/std3/safety PASS.
This is a separate Codex internal proof-body review, not Claude reciprocal
acceptance or a root receipt. Mathematical author: proper_joint_review.
The reviewer wrote adjacent model-compression/local-extension consumers but
not this target source. Old factorization proofs are explicitly reused.

## Exact source and actual terminal

Source `FiniteFixedFactorizationCover.lean`,158lines, SHA256:
`99219bf34b71d4cdd18f591dee0b453c4592d2855873be94dcebacc7fd1a8c59`.
It matches SOURCE_FREEZE and all31 regular files of FINAL_FREEZE before and
after the review. No author source/evidence, old cache, Git or task file was
modified. Review writes are confined to this peer directory.

The concrete final theorem is:

```lean
LashofFiniteFixedFactorization.exists_finite_attaching_factorization_cover
    [T2Space P] [CompactSpace P]
    (g : RegularFamily P collar Euclidean4) :
  ∃ (s : Finset P) (c : s → FixedChart g attachingWindow),
    (∀ j, (c j).center = j.val) ∧
    (∀ p : P, ∃ j : s, p ∈ (c j).V)
```

Only the SAME original g and topology on P are inputs. No desired chart,
finite cover, immersion inverse, extension, prescribed support, window
certificate or future f/D/A/k/a is added as an input.

## Mathematical statement/proof review

1. `FixedChart g C` is an output data structure, not a theorem masquerading
   as a premise. `exists_centered_chart` fills EVERY field from the accepted
   actual `exists_local_regular_ambient_factorization`, called on the SAME
   original collar, g, original center and fixed C. Finite-dimensionality4
   is discharged for the actual Euclidean4. No global injectivity of g or
   its center fiber is assumed.

2. For each produced chart, R is genuinely a homeomorphism of the WHOLE
   original collar, not only of L or an unspecified image. Joint forward
   and inverse continuity are retained. Its center identity holds on the
   whole collar. Both R and R.symm fix each point off the same actual
   compact support subset of collar. Per-chart supports are not incorrectly
   identified with a single common support.

3. `FixedChart.tau` is literally `g.eval (center,·)` on the whole collar.
   Its local-homeomorphism property follows from the TRUE parameter-
   preserving total regularity of g via `fiber_of_prod`. This is not a
   deduction from joint continuity or pointwise injectivity. The equation
   `tau(R_p x)=g(p,x)` holds on the actual E-open L⊂collar containing C.
   R_p x need not remain in L: tau is defined on the entire collar. There
   is no assumption that extension images lie in an initial immersion image.

4. Finite selection is real: choose the actual produced centered chart at
   each p; center equality and center_mem prove p lies in that chart's open
   V. Compactness of univ gives an actual finite subcover. The selected
   data retain their original centers and cover EVERY p∈P. If P is empty,
   the empty finite subcover is valid and no arbitrary center is invented.
   For the actual nonempty parameter cubes, coverage entails a selected
   chart. No metric/manifold structure is assumed on P.

5. The whole window is exactly
   `3/4≤|x₀|≤5/4 ∧ ‖transverse x‖≤5/4`. Compactness is proved afresh by an
   explicit coordinate-splitting homeomorphism, image of a compact real
   interval times an actual finite-dimensional closed ball, and a closed
   subset restriction. This is a genuine closed band, not the compactness
   of the open collar. Its lower bound3/4 is STRICTLY above collar's1/2;
   both upper bounds5/4 are STRICTLY below expanded's2. The strict collar
   inclusion is therefore proved despite the window's nonstrict endpoints.

6. The ENTIRE original attaching set lies in the window: its axial
   absolute value is1 and transverse norm is≤1. All boundaries of that
   closed transverse disk are retained. The old actual attachingPoint is
   in attaching and hence in the window, so no empty-window/vacuity
   shortcut is involved.

7. Generic finite selection depends only on g and the previously fixed
   compact C. The concrete theorem discharges C, compactness and source
   containment itself. All V, tau, R, L and support choices precede every
   later incoming front, D, A, cubical dimension and cell parameter map.
   A downstream shrinking of A/D cannot require this theorem to reselect
   its charts. This is the precise quantifier order needed by the fixed-
   chart extension consumer.

The coordinate proof template is attributed to old sample/window arguments,
but those provisional modules are NOT imports. The geometry was rebuilt in
this source, not silently imported through a sample assumption.

## Precise dependency/import audit

The single `LashofHandleContract` identity is the accepted FLAT module.
The qualified duplicate canonical Contract is absent from recursive source
headers and the ACTUAL loader. NormalizedHandleExtension, SampleCollarRegions,
ParameterLocalGermExtension, ModelWindowSelfCompression and
UniformParameterTimeFactorization are absent. No sample extension, uniform-
time factorization or unproved B/C Input proposition is used as a theorem.

The direct `local_regular_ambient_factorization_review` ROOT_ACCEPTED receipt
was independently rechecked: its report, verification, final freeze and
complete frozen inventory match. For all6104 inherited modules, the selected
source SHA, selected main-object SHA and PHYSICAL object path match that
accepted evidence. Old source imports are actually recursively traversed;
these are not merely title-level dependency labels. Direct status is
`DIRECT_ROOT_RECEIPT_RECONFIRMED_EXACT_PAIRS`, with no new pending mathematical
prerequisite for this producer itself.

The old closure was NOT rebuilt or recensused. Inherited native companion
artifact families were NOT independently rehashed in this particular gate;
this is explicitly source/main-object provenance plus exact real-loader
checking. It is not an entire old proof-library review. Prior authorship of
old source adapters is not reported as fresh independent work.

## Independent official validation

`verify.py` is a separate peer-scoped mechanical adaptation of the transparent
author verifier. It uses only an empty peer target prefix plus the old
accepted factorization/native/reference paths. The author's new target
objects are excluded from LEAN_PATH. Both the source root and actual target
object path are checked, so this is not a cached-target compilation.

- Official4.35.0 release commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
- Fresh whole1, exit0, ZERO diagnostics.
- All51 compiled owned constants, public36, internal15 and private8; the
  latter categories overlap. Public count includes structure/mk/projection
  machinery, not36 distinct mathematical theorems.
- Native nonexporting owner census includes private/generated constants,
  matches the full author owner/name/axiom rows exactly, rejects own axioms,
  unsafe/partial and implemented_by, and permits only propext,
  Classical.choice and Quot.sound transitively.
- Actual loader6105 = one exact fresh peer target +6104 exact inherited
  source/main-object pairs. No target/development fallback.
- 12281 scoped source/main-object/tool/control/author-freeze hashes fixed
  before/after. All31 author frozen regular artifacts rechecked unchanged.

Exact environment, real headers, prerequisite pairs, actual loader, ownership
census, signature output and hash snapshots are under evidence/. No compiler
or metadata failure was hidden or corrected by changing a mathematical body.

## What remains open

This producer has no unclosed mathematical premise beyond its explicit compact
Hausdorff parameter and actual regular-family input. Peer/root acceptance of
THIS new result is separate from the old accepted dependency chain.

It does not itself compress an arbitrary original U/germ to the model collar,
construct a subordinate grid, identify grid incoming faces, supply incoming
regular families, or paste cell extensions. Adjacent sources address parts of
that chain with their own recorded statuses. Importing/composing them is not
claimed checked here. The full CubicalIndexOneHandleInput, retained common
germ through the entire finite assembly, Lashof B, S2 and Poincare remain
outside this review. No Claude cross-agent or root acceptance is asserted.
