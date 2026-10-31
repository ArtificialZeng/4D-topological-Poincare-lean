# Independent review: protected marked whole-cut transport

Verdict: **PASS_WITH_SCOPE**. No concrete mathematical or source-binding defect was found in the assigned thirteen new modules. The accepted endpoint is the actual anisotropic inverse-normal marking. This verdict does not identify it with a round prescribed marking or prove the original theorem.

Task: `CX-REVIEW-MARKED-WHOLE-CUT-20261101`, registered at integration `fd40c363`. Reviewer: `/root/review_unit_whole_cut_20261031`, independent of these proof authors. Source baseline: `6b498cfab17e5e4bfc09ef2c0a534542d51f0e0e`. Earlier 10/28/21/49-module acceptances are inherited, not counted as new coverage. Frozen checkpoints were not edited.

| New packet | Fixed proof | Frozen raw | Final modules | Actual owned gate |
|---|---|---|---:|---|
| Literal inverse-normal disk control | `5b612aee34e62ea81c06d1e34a101b4c6db9751a` | `0ff54644e95ebb56129a3e08ceeec3acb44261bc` | 4 | ALL31 / private0 / generated4 / closure30830 / std3; 12 suppliers, 1 raw |
| Protected marked whole-cut factory | `99390218288d7c9a7782511abdeddf832c33e454` | `c2e94d16269af9987438e780173964d15e4b33bd` | 4 | ALL31 / private0 / generated5 / closure51884 / std3; 14 suppliers, 2 raws |
| Original-only whole-cut consumer | `7f47d78ce48905139d6f027484d4343bce64220d` | `d66d4807cc019d6cbd61b4b28b135f158e0283a3` | 5 | ALL28 / private0 / generated8 / closure100217 / std3; 10 suppliers, 4 raws |

## Actual inverse family and entire disks

The operator in `InverseNormalDiskTarget` is literally `circleNormalBlock Dov theta`, whose existing definition is `normalBlock Dov.coordinates theta.val`. Its `.inverse` is the real continuous-linear-map inverse, not a new selected frame or a radial disk map.

`InverseNormalDiskCore.lean:26–44` derives continuity of this inverse family from the accepted actual continuity/invertibility producers, proves joint continuous evaluation including normal zero, and proves both inverse identities through the actual continuous linear equivalence. No successful inverse or norm bound is an input.

At lines 48–76, the continuous image of the original compact Circle in the operator-norm space is compact, hence bounded. This supplies a genuine uniform `M > 0`. For arbitrary caller `rho > 0`, the produced input radius is `rho/M > 0`. For **every** original circle parameter and **every** point in its entire closed input disk, the proof uses

```
norm(A(theta).inverse w)
  <= norm(A(theta).inverse) * norm(w)
  <= M * norm(w)
  <= M * (rho/M)
  = rho.
```

Thus this is closed-disk control with a derived uniform constant, not a pointwise smallness assertion or a chosen successful control premise. The actual anisotropy and normal loop remain unchanged. No differentiability claim for a radial normalization is involved.

## Genuine common-radius cut selection

`ProtectedMarkedWholeCutTarget.lean:23–29` records `WholeOuterCutSupply` explicitly as the prior whole-cut callback: for each positive upper bound it returns a real cut radius, `CutRadius`, the actual `RealizedCut`, image containment in `U`, and all old `UnitWholeOuterMarkData`. The generic factory genuinely requires that callback; it does not purport to eliminate it until the separate original consumer.

`ProtectedMarkedWholeCutCore.lean:40–58` obtains inverse control with `rho = B.sigma`, requests the old callback at `min(rmax,K.radius)`, and keeps the actual returned `aCut/rCut/haCut/Rc/D`. It proves the requested old upper bounds and `rCut/2 <= K.radius`. Consequently every point of the full old outer closed normal disk is sent by the literal inverse into the same protected collar's closed tracking core.

The proof does not change the radius attached to an existing cut, merely relabel an old larger cut as small, or rebuild a cut with unrelated comparison data. `toUnitWholeOuterMarkData := D` retains the exact returned comparison, planar normalization, chi, outside/local/trace formulas, original numbering and signs. Those inherited equations describe the old untransported realization; the new map is explicitly its composition with the ambient motion, not a claim that all old physical equations remain unchanged after transport.

There is no nonempty-label or positive-kink-count premise in the new factory. The finite-model statements quantify over all natural `n`, including zero; none of the new selection or inverse-bound arguments enumerates a first label or takes a minimum over an assumed nonempty label set.

## Entire model, all real times, same U

`protected_ambient_maps_U` at lines 30–37 proves actual invariance of the same `U`. If `H_t x` were outside `U`, it would be outside support since support is contained in `U`. The **inverse** outside-support identity then gives `x = H_t x`, contradicting `x ∈ U`. This uses actual diffeomorphism inverse laws and does not assume `IsOpen U` or successful invariant-set data.

The whole transported map has domain the entire `FiniteKinkPlumbing.Space sign`:

```
q |-> B.H t (realizedMap Rc D.comparison.equiv q).
```

For every real `t`, its closed embedding is the composition of the original entire-model closed embedding and the homeomorphism underlying the same `B.H t`. Its entire image is in the same `U`, by the original `Rc.realization` range bound and the proved U invariance. At time zero it is exactly the original realized map. These statements are not restricted to a boundary torus, to a core subset, or to `[0,1]`.

The supplied protected collar `B` is retained by the factory, so its previously accepted all-real-time forward/inverse fixation of the full cap over `disk` and of `g '' C` is retained as data. In the original consumer `C` is the same chosen closed source disk, not all of the complex plane.

## Exact full outer formula and its scope

At lines 72–82, the old literal `D.outer_eq` turns the whole standard outer mark into `G.H(theta,w)`. The actual inverse identity proves

```
fibreNormalJet Xi (theta,A(theta).inverse w) = (theta,w).
```

The same `B.terminal`, applied on the complete inverse-controlled disk, therefore yields exactly

```
H_1(realizedMap Rc E
  (outerMark sign (reflectedStandardOuter n chi normal_radius theta w)))
  = markedBoundaryPhysical c beta (theta,A(theta).inverse w).
```

The `reflectedStandardOuter` definition retains the actual exterior source conjugation `outerRadius n • star(theta)` and the same chi transport of the entire normal disk. No base conjugation, chi, sign or label is silently changed in this proof. I inspected these decisive accepted definitions and their old outer formula to check the interface; the old whole-cut baseline was not re-audited.

The endpoint is **Gamma(theta,A_actual(theta)^(-1) w)**. It is not Gamma(theta,w), not Gamma composed with a norm-radial inverse, and not an assertion that a round normal disk or the prescribed framing has been made standard. Keeping that distinction is necessary even though the new equation is pointwise over all original outer parameters.

## Same original witnesses and genuine callback discharge

An independent complete-source comparison found that the entire new Ready body equals the immediate previous protected Ready body after changing only the normalized predicate name and whitespace. The normalized body's prefix and final old `hwhole` callback are unchanged byte-for-byte apart from its declared name. Its only changed part is the declared overlap callback: the old nonempty protected object becomes a selected `B` with an additional whole-cut callback on that exact `B`.

`OriginalProtectedMarkedWholeCutCore.lean:28–40` extracts the original epsilon/N/Z/G-prime and every prior field, then extracts **the old selected Dov, old hJ and old B**. It calls the arbitrary-supplied-B factory, rather than the root theorem which chooses a fresh protected collar. The unchanged `hwhole` is passed directly as `WholeOuterCutSupply`.

The original enumeration is still the cardinal/equivFin of `P.representatives`. The sign is read from the pre-normalized original `G.jets.left (kappa.symm k)`; the actual cut uses normalized `G'`. This is the same old expression, not a determinant recomputation on the normalized data. The old hwhole remains separately retained in the strengthened ledger.

Main retains the same original `F/g`, full `OriginalImmersionWitness`, cap/d0/a, normalization witnesses, open set, all old nested packages and cut callbacks. Consumer supplies the actual root factory explicitly; the final literal original Pair has only the original `T/hT/w` inputs. The conditional `_of_factory` intermediates are not mistaken for final unconditional producers.

The normalized forget returns the selected same `B` as the old Nonempty witness, together with the same Dov/hJ and all original fields. Ready and Pair forget return the **immediate old protected original package**, preserving the selected F/g and witnesses, rather than a weaker historical endpoint.

## Independent evidence checks

Read all thirteen assigned mathematical and audit source files, the three manifests and successful gates, plus the decisive accepted definitions needed to interpret A, the whole-model map and the literal exterior marking. Independently recomputed the following without running author verifiers which rewrite manifests:

- All 13 current sources equal their fixed proof Git bytes, successful before/after hashes and archived source snapshots. All three raw target sources equal their earlier frozen Git bytes.
- All 13 final receipts have actual/raw exit zero, no timeout/watchdog/error, and zero warnings or error/sorryAx diagnostics. Logs, objects, environment archives/current environments and wrappers match receipt hashes. Each first effective object on the actual packet LEAN_PATH matches the successful object.
- All 23 direct provider-binding rows match fixed accepted/new Git source, successful source snapshots, archived environments, logs and first effective consumer objects. These are scoped bindings of actual imported providers, not a claim of a new whole-library rebuild.
- Actual audit logs contain the displayed owned/private/generated and closure counts, every owned module, 12/14/10 real supplier USES rows, and 1/2/4 exact raw SUPPLIED rows. Their audited axiom lists contain only propext, Classical.choice and Quot.sound.
- Audit source checks every owned declaration, rejects owned axioms/unsafe/partial/implementedBy substitutions, checks literal frozen raw types, and traverses actual theorem/definition/opaque values and types for required supplier membership. The actual inverse-control producer and U-invariance proof occur in the final original closure.

Binding digest over the thirteen independently checked final module rows: `fcc63198c200525e58d2ccc9cdded3c5e481a6de342362318b3e205902417b7d`. Detailed per-module/provider bindings are in `REVIEW.json`. Official Lean 4.35 environments retain the 240-second / 8-GiB / 8,000,000-heartbeat guards and explicit aliases. This reviewer did not recompile a library, rerun old gates, mutate proof sources, launch an author, or create a commit.

## Remaining boundary

This accepts a common-radius **actual whole-model ambient transport with the exact anisotropic prescribed-coordinate endpoint**. It does not settle radial-shape/angular-framing identification, prescribed Whitney framing zero or valid repair, a relatively round fully marked standard block, Euler/push-off/signed accounting, embedded Whitney/DET, infinite Casson standardness/controlled shrinking, actual handle cancellation, same-W proper product, smoothing, or the full original theorem. Module counts are not a progress percentage for those missing theorems.

The bounded review is complete. Only this REVIEW.md and REVIEW.json were written in the exclusive new review scope. Root owns host commits, integration and any subsequent work.
