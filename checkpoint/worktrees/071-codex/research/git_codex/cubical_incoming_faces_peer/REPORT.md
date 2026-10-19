# Cubical incoming facets — Codex internal nonauthor review

**PASS for the exact two-source producer.** Both complete target bodies were
read independently and rebuilt from their actual frozen source into an empty
peer object prefix. This is an internal Codex review, not Claude cross-agent
acceptance or a coordinator acceptance receipt. The reviewer proposed the
producer's target in an earlier design but did not author either target body.

## Exact scope and source identities

- `SquareIncomingFaces.lean`, 223 lines:
  `27d140cf43963a379257a3df80a8f7ae1c181a92ca418548d7f2693a167450f4`.
- `CubicalIncomingFaces.lean`, 138 lines:
  `e7168c06e20f7ba5cf8cad95438adcc905e10978c64a4418812bcc6c44159995`.

Both source hashes match SOURCE_FREEZE and the author's full artifact freeze
before and after the review. No target, author evidence, old source/object,
Git or task file was edited. Only this peer directory was written.

The final statement is the actual existing target, without an existence or
pair-equivalence input:

```lean
LashofCubicalIncoming.exists_front_to_lower_face_union
    (k : ℕ) (J : Finset (Fin k)) :
  ∃ e : (LashofHandleContract.Cube k × unitInterval) ≃ₜ
        (LashofHandleContract.Cube k × unitInterval),
    e '' Set.range (LashofHandleContract.front k) =
      {z | z.2 = 0 ∨ ∃ j ∈ J, z.1 j = 0}
```

## Full mathematical audit

All 361 target lines, including the private helpers and construction fields,
were read. No semantic defect or requested source change was found.

1. The plane bend A(x,y)=(y+|x|+x,y+|x|−x) has the explicit actual inverse
   ((u−v)/2,(u+v−|u−v|)/2). Both inverse equations and continuity are proved.
   Its positive homogeneity is proved, and is also correctly transferred to
   its inverse. The radial normalization is continuous at zero because its
   norm is exactly the original norm; away from zero the denominator is
   genuinely nonzero by the homeomorphism's injectivity and A(0)=0.
   Invertibility of the normalized map uses positive homogeneity, rather than
   assuming radial normalization of an arbitrary homeomorphism is invertible.

2. Plane here is the native product R×R, whose norm is the max norm. The
   centered I×I map lands exactly in its closed unit ball. Thus no Euclidean
   round disk is confused with a square. The actual normalized plane
   homeomorphism restricts to that whole closed ball and is transported back
   to the original two unit-interval subtypes.

3. The complete bottom-edge formula reads, in real coordinates,
   squareBend(u,0)=(max(2u−1,0),max(1−2u,0)). It includes u=0,1/2,1 and gives
   the ENTIRE left-and-bottom union. The reverse image inclusion is supplied
   by the explicit preimages u=(1−y)/2 for (0,y), and u=(x+1)/2 for (x,0).
   The shared corner is therefore retained, not omitted by a strict-face
   argument. The inverse bottom criterion follows from this whole-set
   image equality, with no assumed fiber equation.

4. coordinateBend changes exactly coordinate j and time. Its inverse uses
   squareBend.symm and Function.update at the same coordinate. Both inverse
   equations and joint continuities are proved. All other coordinates i≠j
   are unchanged in BOTH directions. This gives preservation of their
   entire zero facets as sets. It does not assert pointwise fixation of
   each facet in its other coordinates or time.

5. The private induction step proves the exact whole-set equation
   coordinateBend(j)''lowerFaces(J)=lowerFaces(insert j J), using j∉J and the
   inverse bottom criterion. Existing selected facets are retained via the
   inverse unchanged-coordinate equation. It does not only compare the
   front or facet interiors. Finset induction composes in the correct
   order: e.trans(coordinateBend) acts as coordinateBend∘e, so its image is
   coordinateBend''(e''front).

6. Empty J uses the identity homeomorphism and literal front range. No
   dimension-positivity, Nonempty(Fin k), or selected-coordinate premise is
   present. Consequently k=0 is covered by the actual empty case. Every
   partial J and J=univ are covered by the same finite induction; there is
   no bound restricting J to one facet.

**Consumer caution:** squareBend(0,0)=(0,1), so this producer does not preserve
the zero vertex or a distinguished coordinate parameter on the incoming
union. No such assertion is made. A later caller requiring vertex-normalized
sample data must normalize at the actual mapped vertex. The newly authored
fixed-factorization-chart consumer was designed to use R(a(0,0)) for exactly
this reason; it is not a dependency of either reviewed source.

## Independent mechanical check

Official Lean4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
`verify.py` in this peer directory is an independently scoped adaptation of
the author's transparent gate. It creates empty `evidence/objects`; both
actual frozen target sources are freshly compiled there, in dependency order.
Each whole-source exit is0, with no diagnostics.

Native ownership census and transitive collectAxioms cover **all50** target
constants: SquareIncomingFaces37 and CubicalIncomingFaces13, public10. Private
and generated/internal constants are included by disabling environment
exporting. The full owner/name/axiom census exactly matches the separately
loaded author census. Every target constant is safe and nonpartial, has no
own axiom or implemented_by replacement, and has only propext,
Classical.choice and Quot.sound as possible transitive axioms.

The actual loader has5899 modules: two exact fresh peer target objects plus
5897 reused old modules. Every old module retains its original selected
path. 23201 scoped hashes of tool, environment, sources, selected prior main
objects and their present compiler sidecars are identical before and after.
All frozen author artifacts were also rechecked unchanged. This does not
rebuild or re-review the old native/reference closure.

The target's sole research import identity is the accepted FLAT
`LashofHandleContract`, loaded from
`research/parallel_codex/lashof_handle_contract_independent/evidence/objects`.
Its actual source SHA is abc8751dd332d9ec9586713d84cd4364f3c7a476952672e42a8ed0e13aa38258;
its selected object SHA is 575f8cc703d9c363a874157bc03d70b292d4f06902e021b242f08db66060ff44.
The old ROOT_ACCEPTED_BOUNDED_CONTRACT_AND_PROVED_OPERATIONS receipt exists
and was read; its unproved B/C Input definitions are not treated as proofs.
The qualified duplicate Contract is absent from the actual loader.

No provisional SampleCollarRegions, NormalizedHandleExtension, TwoStage,
parameter-local extension, model compression or local factorization module
is imported. The underlying accepted Contract imports native Microbundle
parametric openness, but the new geometry itself takes no proof of B/C or
sample extension as an argument. Author development LEAN_PATH was not used:
only this peer prefix, the accepted flat Contract peer prefix, toolchain,
native formal/package and reference cache are selected. Both author new
object directories are excluded; actual loader identities verify no fallback.

Evidence: `evidence/verification.json`, `evidence/all-owned.json`,
`evidence/actual-loader.json`, before/after hashes and both empty source logs.
The full proof text has semantic review as above, not merely a kernel check.

## Completion and remaining dependencies

This proves exactly the finite parameter-pair homeomorphism producer. No
mathematical premise of this specific producer remains open. It does not
produce an actual cubical subdivision, its lexicographic incoming-overlap
identity, previous-face RegularFamily or its finite closed-cover pasting.
It does not close CX-101, the full recorded CubicalIndexOneHandleInput or
Lashof B. Those downstream obligations and the separately provisional
sample/extension chain retain their prior status. Canonical promotion and
any import-identity migration also remain separate tasks.
