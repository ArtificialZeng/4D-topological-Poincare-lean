# Next actual relative lifting consumer: original-source check

This is a specification review, not an additional theorem or an implementation claim. The four initial-face proof bodies remain frozen.

## Original input is a neighbourhood germ

Primary source: R. Lashof, *The immersion approach to triangulation*, Aarhus1970 volumeII, printed pp294–296 (internal21.12–21.14). Download URL: https://www.maths.gla.ac.uk/~mpowell/aarhus-algebraic%20topology-volume%20ii-ocr.djvu . Original DjVu SHA256 `5985d428dbff212c78db1fba0422d42d15b282ee610cd9ab1297d9f198c18214`. The corresponding complete74-page article and OCR are retained under `open_smoothing_source/sources`; the three original page images were visually checked, including the displayed restriction maps that OCR loses.

On p295, M and Q are boundaryless manifolds of equal dimension and M is open. M′ is a closed locally flat submanifold of M of the same dimension. The proof explicitly uses its collar neighbourhood. The paper distinguishes:

* `R(τM|M′, τQ)`: maps on the restricted base M′;
* `R(τM′, τQ)`: germs of maps defined over an actual open neighbourhood U of M′ in M, identified after shrinking U.

Theorem A is the Kan-fibration assertion for restriction `R(τM,τQ) → R(τM′,τQ)`, targeting the second object. It does not take only maps on an arbitrary closed set as sufficient neighbourhood data. Immediately preceding it, a different restriction between the two displayed objects is shown to be a homotopy equivalence, using a collar deformation and microbundle covering homotopy; those objects must not be silently identified definitionally.

On p296, the extension problem gives a Δ-family over U, and a family over the horn Λ on all of M, agreeing over Λ×U. The output is a Δ-family over all M agreeing with the first family on a smaller neighbourhood of M′. The stated deformation is into `(Λ×M) ∪ (Δ×U)` and is the identity on Λ×M and on Δ×U₁ for a closed collar neighbourhood U₁⊂U. The next theorem, Theorem B for genuine immersions, separately introduces a closed X that is compact or locally flat and requires noncompact closures of complement components. Those B hypotheses are not the statement of A.

## What the accepted four sources still do not produce

`exists_initialFace_homotopyLift` fixes the original representative germ over time zero. Its construction does not assert that transport is stationary on spatial regions where H happens to be stationary, nor that it agrees with an independently prescribed family on U×I. A value at the section is also insufficient: the required agreement is on a genuine open total-space neighbourhood containing the relevant entire section. Full A additionally has all parameter-horn faces, not just the one initial time face.

## Minimal next actual one-parameter consumer

For the next useful step retain the present genuine data ξ over A, η over B, H:A×I→B, and F₀ over H₀. Add closed C⊂A and open U⊃C, together with a **given local whole family**

```text
G : BundleMapRepresentative
      (pullback ξ (fun (a,t):U×I => a.val))
      η (fun (a,t):U×I => H(a.val,t)).
```

This input is original relative data, not the desired global output. Require its initial representative to agree with F₀ on a produced-or-given common open neighbourhood of the entire initial section over U. A sufficient explicit representative condition is: on G.source at time zero, the physical total point lies in F₀.source and the two maps agree. If only a germ equality is supplied, first shrink to an actual common representative domain; do not turn equality at the section into germ equality.

The target producer returns a global F over the same H, the existing exact initial-face control, and some open V with C⊂V⊂U on which F and G agree on a common actual open representative domain over V×I. One can demand, after legitimately shrinking F.source, that every F-source point with base in V localizes into G.source and has exactly G's value there. This last formulation is directly usable by a later collar/horn assembly and does not merely compare endpoint equivalence classes.

No hypothesis of a final global lift, desired spatially relative transport, or desired germ equivalence is allowed in this consumer. No arbitrary compactness of C is needed just to state it; the proof must really construct its locally finite control. Arbitrary open subspaces of paracompact spaces should not be assumed paracompact without proof; the proposed construction can instead refine the cover on the original Hausdorff paracompact A.

## Concrete producer route and first unproved step

Root's proposed stage construction is mathematically compatible with the actual neighbourhood input and avoids treating local bundles as products. Controlled6.4 applied to G makes an equivalence from the constant ξ-family to H's target pullback on U×I. Its fibrewise formula provides stage transport from s to t as `e_t ∘ e_s⁻¹`, on the actual intersection where both operations are defined. Thus the existing stage primitive can be generalized from a product trivialization to a germ equivalence from a constant, possibly nontrivial, family. The reference total point is retained unchanged when time is raised; no trivialization of ξ|U is necessary.

The **first actual missing lemma** is this constant-family-equivalence stage producer, with three controls: correct raising base map; exact `e_t e_s⁻¹` value on its true source; identity whenever the raising threshold is no larger than the original time. Source and image restrictions must be constructed as open sets containing every section point. An opaque untracked `toGermEquivOfIdentityBase` choice is insufficient; the new controlled6.4 lemma is available specifically for that issue.

Then choose a distinguished subordinate stage supported in U and with threshold1 near C. All other stage supports can be arranged to avoid a smaller neighbourhood of C, using normality and a subordinate locally finite cover on A. Near C their representatives are genuinely identity; the distinguished stage uses the prescribed equivalence. Finite words therefore telescope to the prescribed local transport, and the same actual common-section-neighbourhood/pasting restriction used in FixedFace must preserve that equality. This is a plausible proof plan, not a proved support cover or proved telescoping theorem. It needs an explicit relative source-control invariant through every word and through pasting.

An alternative time-cutoff formula G(a,χ(a)t) alone is adequate only if the base homotopy may be changed accordingly. It generally changes a prescribed H and therefore is not a replacement for the same-H consumer above. A defect correction could preserve H, but also needs controlled inverses and common representative domains; no such correction has yet been proved.

## What is still required for full Theorem A

After the one-parameter spatially relative producer, one must construct the actual collar/horn deformation of p296 and its pullback bundle identifications, preserve the full horn's given representatives, and produce a smaller common neighbourhood of M′ uniform in compact simplex parameters. Compactness of Δ can supply a neighbourhood shrinking argument; it does not supply the deformation or compatibility of transported representatives by itself. These remain explicit proof obligations. Conversely, merely adding a field saying that such a deformation or relative lift exists would not discharge Theorem A.

The concrete current consumer is microbundle-map restriction extension near a full-dimensional handle/collar, before any genuine immersion extension. Theorem B's geometric immersion step and Lees' global open-immersion theorem are separate. No claim that open rank4 smoothing is proved is made here.

## Visual source evidence

- `research/parallel_codex/open_smoothing_source/sources/aarhus_p294.png` SHA256 `ddbe69ccb2faec9818837f263b9348132ac5a000dc6a0828475b0048a0c776cd`.
- `research/parallel_codex/open_smoothing_source/sources/aarhus_p295.png` SHA256 `b5250e1b05742667f8db5d62343db18227dfbd5d69e2c76351e157ccda315fd9`.
- `research/parallel_codex/open_smoothing_source/sources/aarhus_p296.png` SHA256 `3661df05001347315d26d76da5bc686c7dbea03e6349aa73ef1cbcfa9db7087a`.
