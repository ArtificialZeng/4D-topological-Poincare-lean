**PASS — independent fresh4/all19 acceptance of the actual finite parameter-preserving pair.**

The decisive result is [the independent gate](evidence-independent-fresh4-r3/verification.json),
SHA-256 `210817fd7f94b9c442859c27790f69f39cae863765309664317ffec6cf00e94b`. All four complete frozen originals were freshly compiled
with official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Every source exited 0 with zero diagnostic bytes. This is this reviewer's execution;
the author's verification was read as an index and was not relabeled.

The accepted endpoint is `Poincare4D.CassonFiniteStandardPair.exists_actual_finite_marked_pair`:

```lean
(sign : Fin 1 → Bool) →
  ∃ H : FiniteSingleCancellation.Filled sign ≃ₜ OriginalCompactHandle,
    ∀ p : FiniteKinkPorts.OuterTorus 1,
      H (correctedInclusion sign p) =
        (⟨p.1, sphere_subset_closedBall p.1.property⟩, p.2)
```

The same H works for every original solid-torus parameter, including its whole normal rim.
`OriginalCompactHandle` is literally the complex bidisk of radii `FiniteKinkPorts.outerRadius 1 = 8`
and `GlobalSelfPlumbing.normalRadius = 1/8`. `Filled sign` is literally
`CoreFramedTubeBridge.CorrectedNext sign zeroCount childSigns`, with zero-kink children.
The source marking is the actual `parentInclusion` after `FiniteCorrectedOuterMark.correctedMark`.
[ElaboratedInputs.log](evidence-independent-fresh4-r3/ElaboratedInputs.log) confirms that both the marked
and setwise endpoints have exactly one elaborated binder, of type `Fin 1 → Bool`, and no universe parameters.
There is no hidden standardness, framing, ambient-homeomorphism or surjectivity input.

I read all 281 lines of the four complete sources, including every proof body. There are no private
source helpers. I also inspected the exact inherited quotient, zero-child, original marking,
`finiteBallCoordinates`, whole original corrected-mark equality, disk scaling, circle coordinates,
standard marked-ball formulas and radial sphere-extension bodies used by this consumer.
The semantic review found no blocker:

- `FinitePairFromSphere` uses the original `finiteBallCoordinates sign`, with the exact whole-torus
  formula `finiteBallCoordinates_corrected`. It extends the actual same-sphere homeomorphism radially
  over the ball and uses `closedBallHomeomorphExtension_apply_sphere` on the entire actual sphere boundary.
  The ball comparison therefore has an explicit marking formula. Its standard parameter map is onto
  by the circle inverse and inverse radius scaling, for the complete closed normal disk. Both inclusions
  of the claimed setwise attaching-region equality are proved.
- `ActualFiniteStandardPair` supplies the conditional consumer's B and hB from the independently
  accepted whole-torus producer at `sqrt(1/2)`. The endpoint itself takes only sign.
- `StandardNormalComparison` defines the actual inverse marked-ball normal read and proves its formula
  `w / height(w)` on the whole radius-`sqrt(1/2)` closed disk. Independence from longitude is explicit.
  Continuity follows by composition; injectivity follows from the marked-ball and tube embeddings.
  Surjectivity onto the full closed unit disk follows by taking an arbitrary lateral-face point `(1,w)`
  and using the proved full attaching-face image. Compactness and the Hausdorff target then yield the
  genuine closed-disk homeomorphism. No inverse-profile certificate is assumed.
- `ActualFiniteMarkedPair` composes this normal homeomorphism with the original positive radius scaling,
  then uses its inverse in the final H. The normal equality reduces to the two explicit formulas.
  The first-coordinate proof uses `circleCoordinate_symm_coe` and its inverse law, preserving the literal
  original longitude and radius, with no leftover reflection or reparameterization. No ambient orientation
  claim is needed. [EndpointContract.lean](evidence-independent-fresh4-r3/EndpointContract.lean) independently
  elaborates the literal original quotient, radii and corrected inclusion, checks full normal surjectivity
  and denominator positivity on the entire closed disk, and constructs an actual rim parameter.

The compiled census has **24 entries, including 19 public and 5 internal**.
The public counts are 5 / 2 / 8 / 4 in the four source-file order below.
All 18 written declarations and the extra generated public `Poincare4D.StandardKirbyReference.tube.congr_simp`
were audited. I printed the generated proof: it is `fun r _hr hr1 => Eq.refl (...)`.
Every one of the 19 transitive axiom queries corresponds exactly to the compiled inventory and uses
only `propext`, `Classical.choice`, `Quot.sound`. The complete fresh sources contain no uncommented
`sorry`, `admit`, `sorryAx`, `axiom`, `unsafe` or `implemented_by`.
See [public-census.json](evidence-independent-fresh4-r3/public-census.json),
[compiled-declarations.json](evidence-independent-fresh4-r3/compiled-declarations.json),
[axioms-by-declaration.json](evidence-independent-fresh4-r3/axioms-by-declaration.json),
and [AxiomAudit.log](evidence-independent-fresh4-r3/AxiomAudit.log).

Cache reuse was exact and read-only. **6,828 modules** came from the accepted independent
[torus r4 closure](../casson_torus_pair_peer_review/evidence-independent-fresh9-r4/verification.json),
plus **one** from the accepted independent
[StandardMarkedBall closure](../casson_standard_handle_peer_review/evidence/verification.json).
The prior torus closure consists of nine independently built frozen modules, 89 accepted historical
selected caches, 44 author-built pinned reference prerequisites and 6,686 pinned library modules.
Those prerequisites and libraries were reused here, not freshly rebuilt. The current actual source,
resolved object and every selected loader sidecar were required to match their prior accepted hashes.
The torus actual freeze was checked against r4, and StandardMarkedBall's exact accepted source/object
were checked. No object from any finite-pair author target/development directory was loaded.

The sole explicit LEAN_PATH is this review's fresh complete object overlay; Lean's builtin toolchain
path remains its normal implicit suffix. All **6,833** real recursively resolved headers,
including implicit Init, match the actual compiled loader inventory, and every loaded module resolves
inside the independent overlay. Its **50,875** selected object/sidecar links are unchanged.
All **57,797** tracked source, chosen object, sidecar, package configuration, executable,
runner and provenance hashes agree before and after. Fresh object hashes are recorded separately.
The evidence includes [runs.json](evidence-independent-fresh4-r3/runs.json), complete per-stage logs,
[cache-reuse.json](evidence-independent-fresh4-r3/cache-reuse.json),
[actual-loader-paths.json](evidence-independent-fresh4-r3/actual-loader-paths.json),
[environment.json](evidence-independent-fresh4-r3/environment.json),
[hashes-before.json](evidence-independent-fresh4-r3/hashes-before.json),
[hashes-after.json](evidence-independent-fresh4-r3/hashes-after.json),
[fresh-object-hashes.json](evidence-independent-fresh4-r3/fresh-object-hashes.json), and both overlay maps.
Each executed Lean input also has a per-run before/after source hash.

Frozen source SHA-256 values, with byte-identical copies in `evidence-independent-fresh4-r3/frozen-sources/`:

| Complete source | SHA-256 |
| --- | --- |
| `FinitePairFromSphere.lean` | `93d96025ee535d66d48ef96aecb9ed0d6dfbd6bb9f496c214c503911ad05a613` |
| `ActualFiniteStandardPair.lean` | `d46a4a49809b3ec0a3b1a6bb87cd95faf833ccea1986b2cfbfbddb94e50bb32b` |
| `StandardNormalComparison.lean` | `a9de571e32685de29edb16ccea24efb04f3bdd7403f05caf7ce35d1f912b463c` |
| `ActualFiniteMarkedPair.lean` | `cb1629745a56b25993740b22bb84f91870a02c6fc3cb708660ad310bb32e0e89` |

The independent [verify.py](verify.py) and its successful archived copy describe the executable gate.
Earlier attempts are preserved: r1 stopped before compilation on a reviewer inventory filename assumption;
r2 passed all complete builds and all 19 axiom queries but its additional reviewer endpoint file lacked
source elaboration options for the quotient topology. The corrected extra file passed preflight; r3 then
repeated all four complete builds and all checks from a new empty object directory. No mathematical
source was edited. [DELIVERY-SHA256.json](DELIVERY-SHA256.json) freezes all delivered regular audit
artifacts and logs; mutable terminal orchestration logs and symlinks are excluded, with symlink targets
covered by the explicit object/sidecar manifests.

Accepted scope: the actual one-kink CorrectedNext finite filling, its full setwise attaching pair,
the actual full closed normal-disk homeomorphism and the exact original pointwise marked pair.
This does not identify older chosen raw parent tubes, prove arbitrary finite-parent cancellation,
or standardize infinite geometric Casson handles. It does not complete the original four-dimensional theorem.
All writes were confined to this peer directory; other workers' directories, author artifacts, sources,
stable435, toolchains and caches were left untouched. This audit is complete; no further task was undertaken.
