# Spatial omission, strict horn recovery, and the actual absolute consumer

The source-omission observation is correct but has two different consumers. Lashof's Section2 pp304–309 constructs a punctured-source immersion and then composes with a source isotopy to prove realization **on homotopy groups**. That paragraph does not claim literal preservation of an arbitrary given whole horn. Printed p313's relative reduction cites it briefly; the exact same-horn/same-g recovery should remain a separate implementation obligation, rather than interpreting that sentence as a finished Lean interface. This is a specification/implementation distinction, not a claim that the published theorem fails.

For the actual puncture smoothing consumer, the root's narrowed **X=∅ / π0 existence** objective avoids this strict relative recovery issue. A genuine local homeomorphism on the perforated source, composed with the endpoint open embedding M→perforated source, is a genuine local homeomorphism of all M. No inverse of the nononto source embedding is required.

## What the paper actually supplies here

I exchanged read-only source locations with the spatial-globalization author and independently read OCR pp304–313, neighbouring pp291–292,296,314–315, and visually checked the original scans p296,305,309,313. Exact source/page hashes and four image snapshots are retained in PRIMARY_AND_SOURCE_LOCK.json/primary/.

- p304 constructs f_i on increasing source neighbourhoods with a homotopy of their formal differentials to the prescribed formal family, and a common fixed germ near X. The limit is defined off the omitted top-dimensional discs.
- p305 chooses finite PL neighbourhoods **inside individual Euclidean coordinate charts**, extends over handles of index<n using local A/B and their boundary versions, and leaves small discs around top-handle centers. This is not a PL structure or handle decomposition assumed on the entire topological4-manifold.
- p306(5) obtains one common source neighbourhood through the locally finite “no further shrinking outside this chart” property. The nearby fibration/homotopy-equivalence lemma carries formal homotopy data; it is not an automatic strict-fibration theorem for an arbitrary map between Kan complexes.
- pp307–309 route those omitted centers to infinity by locally finite disjoint paths/tubes; simultaneous isotopies give Ψ_t:M↪M and Ψ_1(M) in an open set missing the discs. The p309 scan explicitly ends with epimorphism on homotopy (monomorphism similarly). It does not assert Ψ_1 is onto M.
- p296's TheoremB is a genuine restriction Kan-fibration assertion. p313 formulates exact relative extension on a full horn and cites Section2 for the spatial handle reduction. Neither displayed source grants an inverse Ψ_1 on every original spatial point or an identity action on arbitrary original horn data.

Thus merely writing F(p,Ψ_1x) changes its horn value from f(p,x) to f(p,Ψ_1x). No accepted definition of RegularFamily identifies these two values. The existing germ relation identifies families only on one genuine common open spatial neighbourhood; it is not homotopy modulo a source isotopy.

## A concrete proved empty-X whole-front repair

The new64-line `EmptyGermFrontRecovery.lean` proves

```lean
LashofSpatialHornRecovery.exists_original_front_after_omission
  (f : RegularFamily P M Q) (ψ : RegularFamily I M M)
  (hψ0 : ∀ x, ψ.eval (0,x) = x)
  (hψ1 : IsOpenEmbedding (fun x => ψ.eval (1,x)))
  (U : Opens M) (hU : ∀ x, ψ.eval (1,x) ∈ U)
  (F : RegularFamily (P × I) U Q)
  (hfront : ∀ p x, F.eval ((p,0),x) = f.eval (p,x.val)) :
  ∃ H : RegularFamily (P × I) M Q,
    (∀ p x, H.eval ((p,0),x) = f.eval (p,x)) ∧
    (∀ p x, H.eval ((p,1),x) = F.eval ((p,1),⟨ψ.eval (1,x),hU x⟩))
```

Here I=unitInterval. This retains explicit genuine upstream obligations ψ and F; it does not assume or package the wanted whole-M H. The actual witness is:

- first half: f(p,ψ_(2t)(x));
- second half: F(p,2t−1,ψ_1(x)).

At the seam both are f(p,Ψ_1x). Composition of the two parameter-preserving regular total maps gives actual total regularity for the first piece. Actual spatial open precomposition gives it for the second piece. The already audited `concatAt` proves total local-homeomorphism regularity across the seam. The front at t=0 is exactly the original f. The actual `AgreeNear ∅` relation is separately proved vacuous using the empty open neighbourhood. Through the already accepted cube/front–simplex/horn pair this is the corresponding empty-germ whole-horn repair; that reparameterization is not reimplemented here.

This lemma requires total regularity of ψ, not just jointly continuous spatial slices. The proposed geometric omission contract already asks for an actual parameter-preserving total open embedding; that is stronger and supplies this requirement. ψ_1's actual open-embedding and range-in-U conditions must likewise come from the geometry, not be inferred from non-surjectivity alone.

A nontrivial explicit instance exists: M=Q=ℝ, U=(3,∞), ψ_t(x)=(1−t)x+t(exp(x)+3), f=id, and F(p,t,u)=u. Each ψ_t is strictly increasing with derivative 1−t+t exp(x)>0, and native parametric IoD gives the total open embedding. At t=1 the entire image is (3,∞); the constructed H goes from id to exp(x)+3 and really changes the source image. This mathematical example is **not separately formalized** in this bounded package. The new formal theorem itself is conditional only on actual upstream regular isotopy/perforated filler data, which remain explicit.

## Why this does not repair arbitrary same-g relative data

The prefix is constant near X when Ψ fixes a neighbourhood of X, whereas the original g need not be constant in parameter time. The suffix uses g(p,2t−1), rather than g(p,t). For example, even with Ψ=id and g_t(x)=x+t, the concatenation is x on its initial half and therefore fails to equal the original g at positive small t near a nonempty X. This only rules out that naive same-g argument; it is not a counterexample to TheoremB.

A precise compact-X implementation route, if needed later, is to produce an actual **short-time global initial patch** L:RegularFamily(P×I) M Q with L_0=f and L_s agreeing near X with the original g_(a s), for one0<a<1. Then construct the perforated extension for the **remaining original-time** family g_(a+(1−a)s), with front L_1 restricted to the perforated domain. Prefix L_s∘Ψ_s and suffix F_s∘Ψ_1 can be concatenated at a; if Ψ fixes a common neighbourhood of X, intersecting the actual three witness neighbourhoods gives equality to the same original g in both pieces. The affine identities a(t/a)=t and a+(1−a)((t−a)/(1−a))=t give original-time agreement. This is the exact extra interface; it has **not** been proved by this review. For compact X it is a bounded small-isotopy/extension problem using uniform factorization and ambient TheoremC on the source. It should not be assumed for arbitrary noncompact X or replaced by merely continuous slices.

There is also no general rule that a homotopy-class realization automatically upgrades an arbitrary restriction map to a strict Kan fibration. Such a strictification would need a proved relative lifting hypothesis/lemma at the actual regular-family level.

## Current S2 consumer and the remaining actual bridge

The real `PunctureSmoothing.ActualPunctureOpenImmersionInput` accepts the actual tangent germ isomorphism over a continuous map f and returns only ∃g,IsLocalHomeomorph g. It does not require g=f or a prescribed horn. The established `noncompact_smoothing_of_open_immersion` uses the constant-zero f and the actual formal representative/pullback-germ constructors. Therefore the published Section2 **absolute π0-surjectivity with X=∅** is sufficient for this consumer; full relativeB and noncompact locally-flat-X recovery need not be finished first.

The missing substantive producers are still real: coordinate-chart finite lower-index handle extension from the **actual formal seed** (including the localA/formal homotopy compatibilities used on p305), locally finite source neighbourhood coherence, actual top-disc/path/tube omission and its total regularity, and their actual formal-to-immersion assembly. Once a perforated immersion i:U→ℝ4 and actual j:M→U open embedding are constructed, i∘j is locally homeomorphic by composition. That last composition is small; the construction of i and j is not supplied by merely naming a “Lees realization certificate”. No theorem compactB⇒Lees or ActualPunctureOpenImmersionInput is claimed proved here.

## Evidence and limits

Official Lean4.35.0 AUTHOR emptyfresh1/all5 passed with no diagnostics, standard three recursive axioms and strict safety (2 public,3 private/generated). The actual loader has5904=1fresh+5903exact inherited source/main pairs;11851tracked hashes stay fixed. The old generic-index-one peer36freeze was checked; old provisional/opposite statuses were not upgraded and no old library was rebuilt. The new proof remains pending independent review. Source SHA `d2952a1a59cf34f1f57de363735b31a3aa803a814ae31e1fdc698574b8569de1`; v SHA `2c661c653d80a3cae53e1779b4e5ced76bc71522882401f903e860ec751df4db`. One copied **descriptive** environment scope label still contained previous neighbourhood/model words; SCOPE_ANNOTATION.json corrects that prose while preserving the pinned environment, verifier, commands, source hashes, actual ownership census and mathematical flags unchanged. No proof rerun for a label change occurred.

Only this scope was written. The proper/root/Claude sources, old caches, canonical source and Git state remain untouched. This bounded result does not establish full B, Lees realization, S2 or Poincaré.
