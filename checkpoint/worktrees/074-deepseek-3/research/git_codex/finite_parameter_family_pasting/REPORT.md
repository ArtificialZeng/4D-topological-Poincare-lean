# Finite closed-parameter regular-family pasting — AUTHOR_VERIFIED

The new 208-line `FiniteParameterFamilyPasting.lean` proves finite closed-parameter pasting for the original flat `LashofHandleContract.RegularFamily`. It constructs a genuinely regular total family, with the whole evaluation of every input piece preserved. Official Lean 4.35.0 freshly compiled the actual worktree source into an initially empty object directory with zero diagnostics. All 21 owned constants passed native axiom and safety checks. This is author verification, not independent/Claude/root acceptance.

## Exact result

For arbitrary independently universe-polymorphic topological spaces P, M, Q, finite ι, closed Sᵢ⊂P covering P, and genuine regular families fᵢ on Sᵢ×M, assume

```lean
∀ i j p (hi : p ∈ S i) (hj : p ∈ S j) (x : M),
  (f i).eval (⟨p,hi⟩,x) = (f j).eval (⟨p,hj⟩,x)
```

`LashofFiniteParameterPasting.exists_paste_finite` produces

```lean
∃ F : LashofHandleContract.RegularFamily P M Q,
  ∀ i (p : S i) (x : M), F.eval (p.val,x) = (f i).eval (p,x)
```

`pasteFinite` returns a chosen such actual family, and `pasteFinite_eval` gives the displayed whole-piece equality. `exists_paste_on_union` instead constructs the family on the actual finite parameter union `⋃ i, S i`; no cover of ambient P is required there. Its evaluation at the inclusion of every Sᵢ is exactly fᵢ. The empty index/empty union case is explicitly handled. `exists_paste_pair` is the binary producer.

There are no compactness, Hausdorff, manifold, source global-injectivity, parameter interior, or desired-global-regularity hypotheses. M is the same physical space for all pieces; it can literally be an open neighborhood N with its subtype topology. Each input's **total** map must already be locally a homeomorphism. Fiberwise local homeomorphisms plus joint continuity are not substituted for that condition.

## Why the total map is regular

Lines28–96 construct the binary evaluation by choosing the S branch and using the actual supplied whole-overlap equality for the T branch. Each branch is continuously identified with its existing piece family by an explicit subtype/product homeomorphism. The two closed source carriers cover P×M, so closed pasting proves joint continuity.

For total regularity, the two closed **target** carriers are S×Q and T×Q. Since the total map preserves the parameter, their exact preimages are S×M and T×M. The restrictions are explicitly conjugate to the original regular total maps. Lines72–95 then call the existing `LashofRegularTimePasting.localHomeomorph_of_closed_cover`. This is actual closed-target descent; it does not treat arbitrary closed source pieces as if cross-piece inverse ambiguity were impossible.

Lines98–154 induct on finite index types. The tail parameter space is its actual closed union. Input pieces are pulled back to the appropriate relative subsets using the proved `RegularFamily.reparam`, and the induction conclusion supplies whole-tail overlap equality for the binary step. The empty cover implies P is empty; continuity and local regularity are constructed by elimination there. The union theorem repeats this actual relative-subset pullback, not a global extension of any individual input family.

## Consumer and remaining obligations

For a finite processed collection of closed grid cells/front faces, take these actual sets for Sᵢ and a single current open spatial N for M. The union theorem produces a regular family on the cumulative closed union and preserves every whole previous face. For a cover of the full parameter cube, use `exists_paste_finite`. Exact original front values or common-germ formulas pass through the returned whole-piece equalities wherever a piece supplies them.

The theorem does not construct a rectangular subdivision, its incoming-facet geometry or pair homeomorphism, the whole-overlap equality supplied by an incoming extension, a common physical neighborhood, or a common attaching germ. Those remain inputs to the actual finite assembly invariant described in `cx101_global_assembly_design/REPORT.md` §3. The empty and nonempty identities are consistent: for any nonempty parameter P and any finite closed cover, the genuine piece families `RegularFamily.identity (S i) M` satisfy whole-overlap compatibility by reflexivity. Thus the input is inhabited on actual finite closed covers; no missing desired global extension is encoded in a premise. This package does not close `CubicalIndexOneHandleInput`, Lashof B, S2 or Poincare.

## Mechanical evidence and provenance

Source SHA-256: `e3ea3485684fcef8f21e89a05decb59a0674627a27c5bed6c8fa4e044f39cd5a`.

- Actual compiler: Lean4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, official arm64 release. Whole-source log is empty; fresh output main SHA `eebca83d5142d667ea734f49c534039bb68393fb4f5ebfe56df2edece086147f`.
- Native ownership census:21 constants;5 noninternal/nonprivate public,16 internal,14 private (the last two categories overlap). `setExporting false` includes private and generated names. All transitive axioms are among `propext`, `Classical.choice`, `Quot.sound`; own axioms, unsafe, partial and implemented_by are rejected.
- The actual5179-module loader equals the recursively parsed source-header closure. All5178 inherited selected source/main-object pairs match the prior recorded evidence and physical object paths.10403 tracked source/object/compiler/control hashes are unchanged before and after. All fresh output artifacts are separately fixed. The new target is absent from every inherited prefix; no author/development target fallback exists.
- Exact physical paths, hashes and statuses are in `evidence/{real-headers,actual-loader,prerequisite-pairs,provenance-checks}.json`; commands and actual logs are in `evidence/runs.json` and the three compiler logs. Old proof libraries and old declaration sets were not rebuilt or recounted. Old native companion families were inherited, not independently rehashed in this gate.
- `ParameterBaseChange` and `ClosedCoverLocalHomeomorph` are the actual worktree sources/objects fixed by the previous Codex internal nonauthor fresh3/all48 review, `time_pasting_prerequisite_review/`. Its frozen artifact inventory was rechecked. These two prerequisites remain pending Claude reciprocal/root acceptance. The older accepted regular-operations peer's verification/report/final-freeze hashes also match its actual root receipt in this run. Provenance status is `EXACT_RECORDED_PAIRS_PENDING_CLAUDE_ROOT`; it is not a new acceptance of the full closure.
- Only the flat `LashofHandleContract` identity is loaded, matching CX001. The canonical Contract identity and the author's UniformParameterTimeFactorization are absent. No Git operation, Claude invocation, prior-source edit, or write outside this new task directory was performed. Earlier unsuccessful development attempts are retained in `development/`; they are not used as the formal fresh gate.
