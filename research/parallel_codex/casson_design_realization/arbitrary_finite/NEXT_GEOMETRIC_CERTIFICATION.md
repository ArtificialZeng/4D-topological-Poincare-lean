# Next geometric certification: a relative smooth Whitehead block

Bounded source/contract review, 2026-10-18. This file proposes one next producer; it proves no new theorem. No frozen Lean source, canonical file, or main status was changed. The already proved arbitrary-finite pair and infinite corrected quotient are retained as proved results.

## Decision

The next geometric target should be **one signed plumbing block, with its retained corrected attaching torus and its complete generator tube, identified with an independently specified smooth Whitehead/dotted-handle pair**. The output must include the actual relative smooth recognition, not merely a homeomorphism to an unmarked ball, an integer normal index, or a new nested family.

There is an important qualification: the present literal tubes and localization maps were constructed as topological maps. Some formulas are piecewise linear in radial/phase variables. Thus the next theorem should allow a **constructed relative ambient isotopy to smooth representative tubes**, tracking every original normal parameter. It should not assert without proof that the existing literal parameterization is already smooth. Nor should smoothness be manufactured by transporting an arbitrary smooth structure through the existing final homeomorphism.

## Original statement and diagrams checked

Read the complete local text of printed pp.394–395 (`freedman1982.txt`, lines1572–1661), and visually checked these PDF pages. Also checked the necessary original diagrams: 2.2 on p.376, 2.4–2.5 on p.378, and 2.7 on p.380. The PDF itself really labels the pair-identification statement on p.395 **Theorem 2.2**; that label is not being silently corrected from the OCR.

* On p.394 the first-level circles form the signed ramified Whitehead link in the **other boundary solid torus** of the standard handle. Their whole solid-torus thickenings have a preferred normal framing, specified by nullhomotopy/zero linking in the ambient standard boundary. Subsequent ramification uses this framing.
* Footnote8 characterizes zero framing by filling all standard generators with standard handles and obtaining the **whole standard ball pair with unknotted retained attaching solid torus**.
* On p.395 the relative handles `W_n` are chosen isotopic to standard slices for the **whole unlink**, in the preceding handle. The proof then retains the original attaching torus while performing cancellation. Its conclusion is a **diffeomorphism of pairs** to the finite tower, not just a matching tree or a quotient of nested sets.
* Diagram2.5 displays both the clasped retained component and the zero-framed generator; Diagram2.7 explicitly transports all material passing through the cancellation disks, including framings and marked regions. Identifying just the generator centre misses precisely this extra material.

These observations do not require equality to a historical weakly chosen tube. The route here continues to use the actual explicit/corrected model.

## Actual results available now

| Existing result | Exact usable content | What it does not assert |
|---|---|---|
| `ArbitraryFinite.finitePair`, `finitePair_outer` in `FiniteMarkedPair.lean:286,309` | For every finite count/sign, the **literal corrected filling quotient** is homeomorphic to `CompactHandle n`; every original closed outer-torus parameter is sent to `(p.1,p.2)`, including normal zero and rim. | No smoothness of this homeomorphism, no independently drawn Whitehead pattern. |
| `ActualFiniteCaps.cap`, `cap_trace`, `block_mem_cap_iff`, `block_caps_cover` | Actual zero-child cap embeddings, disjointness, complete original traces, exact parent/cap intersections, and whole-parent/caps coverage. | No smooth embedding of these particular transported cap images; no relative standard-slice isotopy. |
| `ExplicitFiniteGeneratorTubes.coordinateLift_re_im`, `coreCircle_eq_original`, closed embeddings/disjoint tubes | The full finite tube has literal periodic-family coordinates, not an unspecified normal gauge; all complex normal parameters survive. | Not a smooth tube or a smooth framed-link classification theorem. |
| `FiniteKinkTubeGenerators.centerCircle_homotopic_canonicalCircle` | The original tube centre is freely homotopic in the actual parent to the specified positively parameterized canonical kink circle. | Free homotopy alone is not a framed isotopy or a full based free-basis computation. |
| `SingleKinkCancellation.parentComparison_restrictedTube` / `CoreExplicitCancellation.parentHomeomorph_periodicTube` | A genuine homeomorphism from the actual single parent to the independent `StandardDottedComplement.Space (1/2)`; on the entire restricted tube it gives `referenceTube (theta-3/4,w)`. | The map is not declared a diffeomorphism; no independent Whitehead formula for its retained outer marking is supplied. |
| `GeneratorHopfBand.actual_local_hopfProduct`, `full_port_hopfProduct`; `GeneratorSeifertSurface.restrictedTube_mem_surfaceSet_iff` | Actual signed Hopf-phase identities at both whole ports; the full small tube meets the descended global surface exactly at `Im w=0`. | Not by itself a smooth embedded Seifert surface with the required global boundary/linking identification. |
| `KinkyPlumbing.contDiff_leftBranch`, `contDiff_rightBranch`, `derivatives_transverse`, `det_crossingFrame` | Genuine smooth linear signed crossing, including the actual orientation sign. | Not a smooth global atlas for the compact quotient or a smooth cancellation theorem. |

Accordingly, **the topological finite-pair calibration suggested by footnote8 is no longer an unfilled input**. The actual all-count theorem supplies it with a stronger whole-parameter outer formula. This is distinct from claiming the paper's smooth standard-generator/Whitehead construction has already been identified.

The older centre-circle and index statements should be used as checks on this already stronger result, not presented as the only zero-framing evidence.

## Why a smooth upgrade is a real obligation

`FiniteKinkBoundaryAtlas.isManifold_zero` supplies `IsManifold (R-halfspace 4) 0`; its native boundary is identified exactly with the physical boundary. It does **not** supply `IsManifold ... infinity` or smooth transitions compatible with the original plumbing coordinates.

There are concrete reasons not to infer that missing assertion:

1. `BoundaryPeriodicLocal.weight sigma = min 1 (max 0 ((gap/2-sigma)/gap))`. In `angleMap`, a transverse parameter `v` multiplies this weight. For nonzero `v` its break points matter. A homeomorphism with this formula is not automatically a smooth normal framing in the literal Euclidean boundary coordinates. Boundary rounding must also be handled; smoothing only the weight does not by itself smooth the whole physical corner.
2. `LocalizedKinkBlocks.smallRadial` is identity for radius at most `3/2`; above that radius its norm is `(radius+15/2)/6`. The one-sided radial slopes are `1` and `1/6`. This localization is perfectly valid for the proved topological decomposition, but its existing proof is not a smooth boundary-connected-sum construction.
3. Parts of the phase/surface comparison use extension theorems for `C(Plane,R)`, not smooth extension. Brown/Schoenflies/Alexander constructions used in the ball recognition also produce homeomorphisms. A later composition might have additional properties, but those properties have not been proved by the present signatures.

There is no established obstruction here to constructing a **different**, compatible smooth model and a relative isotopy to these attaching maps. There is an obstruction to simply relabelling the current `Homeomorph` chain as smooth. In particular, a smooth structure pulled back through `finitePair` would not certify compatibility with the literal signed plumbing and the generator germs used by the paper.

## One exact next consumer

Propose **relative smooth recognition of the signed one-kink boundary pair**, with input only `b : Bool` and a positive radius strictly below the existing protected radius. Use the actual single plumbing parent, not a space defined to be standard. Use `K := StandardDottedComplement.Space (1/2)` as the independent absolute reference. Its complete `referenceTube` already has the explicit formula

```
referenceTube(theta,w) = (height(w) * phaseCoordinate(theta), w).
```

Before stating a Lean smooth theorem, construct an independent, smoothly parameterized retained solid torus `Whitehead_b` in the standard boundary of `K`, by the Hopf-surgery/cancellation construction in Diagrams2.4–2.5. Its mirror convention and preferred normal parallel must be computed there. **Do not define `Whitehead_b` as the image of the actual outer torus under the desired comparison**; that would erase the link-recognition obligation.

The proposed producer's precise mathematical output is:

1. An actual ambient isotopy `J_t` of the original single parent, with `J_0=id`, fixed on the complete retained corrected outer torus and near both complete plumbing ports. It carries the original restricted generator tube pointwise to a smooth representative `tau_sm`:
   `J_1(tau_original(theta,w)) = tau_sm(theta,w)` for **every** closed normal parameter. Smoothness of `tau_sm` is proved in a genuine rounded plumbing atlas agreeing with the original smooth signed crossing and ordinary outside-product germs. The isotopy is not required to be smooth in the old nonsmooth tube coordinates.
2. A relative smooth identification `F` from that rounded actual parent to the independent dotted complement `K`, with a smooth inverse. It satisfies the two full-torus identities

   ```
   F(tau_sm(theta,w)) = referenceTube(theta-3/4,w),
   F(retainedCorrected_b(a)) = Whitehead_b(a).
   ```

   Here `retainedCorrected_b(a)` is literally
   `GlobalSelfPlumbing.outerMark b
      (FiniteSingleCancellation.outerCoordinates
        (FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => b) a))`.
   No desired comparison, zero-framing assertion, or existence of this isotopy is an input. All longitude and normal signs, the `-3/4` shift, and the possible mirror are part of the output equations.
3. The normal parallel of `Whitehead_b` is the preferred zero-linking parallel in the **independently constructed standard handle boundary**. This can be proved by an actual spanning surface/normal extension there. A normal-index computation in the old core complement is a consistency check, not a replacement for this identification.

This is one relative block-recognition consumer: original pair -> independently specified framed Whitehead pair. The three clauses prevent separating an absolute diffeomorphism from its missing marked geometric content. They are proposed outputs to construct, not fields assumed in a new input record. At present there is no honest ready-to-compile smooth Lean signature using the existing quotient atlas alone: the independent `Whitehead_b` parameterization and compatible rounded smooth atlas still need construction. Recording that absence is preferable to a fake theorem whose structure input already contains them.

### Nonempty actual starting instance and first construction

The domain is not vacuous: `b=false` and `b=true`, `r=ExplicitProtectedTube.radius b / 2` give genuine positive-radius actual tubes. The existing `parentComparison` and its whole-tube equation give the **proved topological shadow** of the proposed recognition, with the exact longitude/normal calibration. They are not witnesses for its unproved smooth clauses.

The first concrete work is the **relative rounding/gauge correction on the actual local Hopf band**, extended by identity over the outside parent. Replace the piecewise phase weight by a smooth endpoint-constant weight while proving actual whole-port agreement and tracking the full disk. The angle formulas have explicit inverses and preserve the Hopf-phase combination, so they give a direct starting calculation; there is no need to search for a new abstract nested-set theorem. At the same time round the physical corner using a genuine smooth local model, retaining the prescribed port germs. This must result in the actual isotopy in clause1, rather than just a new tube definition. The existing compact-support extension tools can only be used after the required true open neighbourhood map has been constructed.

Once the one-block **relative smooth** statement is proved, the arbitrary finite case must use smooth, relative boundary-connected sums along the retained attaching region, as p.378 describes. The existing separated local blocks, whole-trace equations, and arbitrary-finite quotient proof provide the exact incidence/parameter checks to reuse. They do not make that smooth gluing automatic; in particular the old nonsmooth `smallRadial` should be replaced in this new smooth construction, without editing or invalidating the already accepted topological theorem.

## What this would discharge, and what remains

This target supplies the missing local signed Whitehead/full-framing recognition needed to justify applying the p.394 recursive link construction to our explicit/corrected edges. It gives a concrete route from the proved finite marked topology to a genuine geometric standard-generator model. It does not assert that the particular old `cap` images are already smooth standard slices; a compatible smooth standard-slice defining sequence must still be produced and related by the new relative comparisons.

Even after the finite smooth recognition and its arbitrary-finite gluing, separate obligations remain: compatible standard slices at every depth; the mapping-cylinder arrangement of whole branch continua; physical-boundary deletion with the open attaching normal disk; the actual six-stage reembedding/mitosis and engulfing used by Theorem5.1; and the later design/shrinking argument. Neither finite ball pairs nor nesting certifies Whitehead continua or a final ball quotient. Nondegenerate branch intersections remain allowed. No historical weak-tube equality is required by this proposal.

Review scope: bounded semantic/source/figure inspection only. No new Lean proof or compilation is claimed by this report.
