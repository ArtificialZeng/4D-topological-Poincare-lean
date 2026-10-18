# Actual finite parameter pasting — AUTHOR FINAL PASS

`FiniteParameterPasting.lean` is frozen at310 lines, SHA `c5cad7943b78e057bebf0a5f2644dcfd5c7022a032316e4dda6f0ee446c5982a`.

The source directly constructs the two-piece and arbitrary finite-piece ambient homeomorphism family used on Lashof's printed pp.320–321. It is a genuine producer from actual local homeomorphisms and their local reference equations, not an assumed entire cubical extension. The reference embeddings may depend on both the piece and all other cube parameters. The exact correction is R_t∘R_s⁻¹∘L_s; it agrees as an ENTIRE ambient map at each seam and preserves the original h on the fixed original source. Monotone cuts allow repeated times, and finalcut=1 yields agreement throughout the whole cylinder. Joint continuity in both directions is proved and used to build `finiteTotal` as an actual total homeomorphism. Compact common support and origin normalization are proved, not entered as conclusions disguised as certificates.

The exact next full Theorem C signature, complete published finite-pasting/parameter-induction argument, original hypothesis audit, why only one finite spatial intersection is needed, and the actual interfaces still to instantiate are in PLAN.md. In particular, only the original vertex is normalized: an actual base-path extension must first normalize h(0,s) along every slice before lower-dimensional induction. The final restoration generally does NOT fix the whole face. An arbitrary intermediate embedding is only used as an open local reference image and is never assumed globally ambient extendible.

## Exact code consumers

- `pasteTotal`, `continuous_paste`, `continuous_paste_symm` construct the two-piece total family and its inverse.
- `paste_agrees` allows two different actual reference maps j₀(p,y), j₁(p,y).
- `finiteTotal`, `continuous_finitePaste` provide the complete finite-cylinder homeomorphism.
- `finitePaste_agrees_all` proves exact original-family agreement for all p,t,y from the local closed-subinterval equations and final cut1.
- `finiteSupport`, `isCompact_finiteSupport`, `finitePaste_fixed` prove one finite compact support.
- `finitePaste_initial` needs only the original vertex. `finitePaste_parameter_identity` preserves the stronger all-times zero-parameter identity if provided by slice normalization.
- `pasted_translations_move_zero` is an actual nonconstant computation with nontrivial seam correction (0 at t0,3/2 at t1). These translations are not claimed compactly supported. PLAN.md also specifies a nonconstant compactly supported rotation example of the final C contract analytically, clearly distinguished from the compiled example.

For native interval subdivision t with t0=0 and t_m=1 eventually, put cut_i=t_(i+1), take final indexn=m, and use local family A_i on [t_i,t_(i+1)]. Then cut_n=t_(m+1)=1 even if the last interval degenerates. No strict-increase or positive m assumption is needed. Continuous clamping of each closed segment into its local time domain is the next cover-assembly consumer, owned by root, not duplicated here.

## Official author verification

Session77137 DONE0. Empty fresh target-object directory, complete source compile0 and empty diagnostic log. Native all-owned scan with exporting disabled checks **36 actual compiled constants:22 public,14 internal/generated,0 private**. All use only propext/Classical.choice/Quot.sound; own axioms, unsafe/partial and implemented_by are rejected in every category. Exactly **3,020 actual modules =1 fresh source +3,019 old native Mathlib/package/toolchain prerequisites**. There are no project/canonical/reference Lean imports in this source and no research prerequisite objects. Actual recursive source headers equal the actual loader inventory, every reused native source/object/cache family matches accepted provenance,63 accepted upstream artifacts are checked, and **28,341 hashes remain unchanged**. This bounded author check is not a nonauthor review, default Lake build or old-library rebuild.

The first equation-style recursive version was whole-source compile0 but failed the stricter all-generated safety scan on Lean's generated `_unsafe_rec`. That complete historical attempt is preserved. The same recursion was expressed using explicit native Nat.rec, preserving zero/successor equations, and one proof was adjusted not to unfold away its induction hypothesis. No generated name is filtered out and no safety rule is weakened. The intermediate unfolding failure and failed gate are also preserved. Only the final Nat.rec source and its fresh object are on the passing target path. These are own new-source implementation changes before final acceptance; no frozen external mathematical source was changed.

## Scope not claimed

The whole original parameter family has NOT yet been instantiated from the local section open-time cover in Lean here, and outer cube-dimension induction is not proved here. Root's normalization/restore, root's actual finite-cover assembly, SolMax's recentered-local extension and supported's open-ambient restriction are the precise coordinated remaining producers/consumers. Nothing is supplied as an unproved geometric field in this Lean module. No complete Theorem C, handle Theorem B, open immersion, smoothing or Poincare completion is claimed.

Primary printed319–321 scans and exact existing root/contract/native source hashes are recorded in SOURCE_AUDIT.json. This author report records source-grounded published proof interpretation and an actual checked finite-pasting component; it does not relabel the unsupplied outer assembly as proved.
