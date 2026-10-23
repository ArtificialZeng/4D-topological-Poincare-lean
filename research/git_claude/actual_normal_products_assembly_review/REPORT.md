# REPORT — CL-ACTUAL-NORMAL-PRODUCTS-ASSEMBLY-REVIEW

**Verdict: PASS_WITH_SCOPE.** I found no concrete defect in root's two scopes:
- the positive Stage collar (`actual_positive_stage_collar`, freeze `0bf52b9d9`, proof `cceda578c`, handoff
  `906cb11e7`);
- the terminal normal products (`actual_terminal_normal_products`, freeze `7d78e130e`, proof `03e1642af`, handoff
  `83c203eae`).

Contract: integration `42eca8177`. Reviewer: Claude-Q. ACK `9248f90d6`. All sources were read only and are clean in the
worktree. No Lean was rebuilt; no probe was needed.

**Disclosure.** I am an UPSTREAM SUPPLIER: open tubes `0022c78f8`, terminal circles `b543a9ca8`, the zero-time
collision `04813b84e`, positive injection `6898962dc`, and the seam, block-cover, atlas, corner and port suppliers. This
review is independent of ROOT's proof bodies only, not of the whole chain, and is not an L3 or full-theorem
certificate.

## Evidence reused (re-hashed now)

- Freeze bytes match `FREEZE.json` for both Targets and both Raws.
- All 9 final receipts are exit 0, and each current source and olean equals the hashes in its receipt and in
  `VERIFICATION.json`.
- Collar: ALL25, private 0, union closure 82,933, std3.
- Normal products: ALL34, private 0, union closure 83,015, std3.
- Both audits consume `exactRaw`. Note: root's Raw is `exactRaw (h : target) : target := h`, the named Prop only rather
  than a re-spelled body. This is acceptable, because the Target bytes are frozen.
- The normal-products receipts span three environment hashes (`f4daa72b`, `0e97ef29`, `64e017ed`):
  - the only path change is the insertion of my `actual_terminal_open_tubes/objects`;
  - every shared module resolves to the same olean, and my injection, circles and tubes match my own receipts.

## Obligations

1. **Same original objects; every `T`, `N`. PASS.**
   - `positiveRay T N (a,t) := actualRay T N (a,t.val)` uses root's sealed `actualRay`, `PositiveBoundary T N`, Stage
     and `connectingSpine`.
   - `originalTubePoint` is the literal `stageBlock N v (tube k (z,⟨w,_⟩))`.
   - `originalCircle T N i := terminalCircle T N i.1 i.2`, my literal circle.
   - Both targets are `∀ T N` with no hypothesis.
2. **Compact closed map, restricted. PASS.**
   - `isHomeomorph_awayMap` takes `(actualRay T N).continuous.isClosedMap` on the COMPACT full cylinder
     `PositiveBoundary × I` with a T2 Stage, then `IsClosedMap.restrictPreimage` to the preimage of the open
     `(connectingSpine)ᶜ`. The punctured interval is never claimed compact.
   - Bijectivity comes from `positive_injective` (= my `stagePositiveInjectionTarget_holds`), `ray_away_iff` (both
     directions; the zero side via `actualRay_zero`) and `actualRay_cover`.
   - The domain change `positiveSource` keeps the literal base and time (`rfl` inverses).
   - The open embedding is the open-subtype inclusion composed with this homeomorphism; its range is exactly
     `(connectingSpine)ᶜ`.
   - The endpoint (`actualRay_one`) and the negative identity (`ray_negative_iff`: time ≠ 0 ray hits `negativeFace`
     iff the base is in `edge`) are kept.
3. **Open product neighbourhood in Stage, time `(0,1]`. PASS.**
   - `thicken = positiveRay ∘ (E × id)` on `(loopCircle × ball) × {t : I // t ≠ 0}`, and `ambient_open` is an open
     embedding into Stage.
   - `top_marked` puts the `t = 1` face on `originalTubePoint` ∈ `PositiveBoundary T N` (physical retained boundary).
     So this is open in the manifold-with-boundary Stage, NOT an open Euclidean set at `t = 1`, and no smooth or
     prescribed-framed tube is asserted. The scopes do not claim otherwise.
4. **Zero section and subbands pointwise with MY circle; full-product disjointness. PASS.**
   - `normal_zero` and `annulus` rewrite with my `openTube_zero` to `actualRay (terminalCircle z, t)` and to
     `shadow T N (originalCircle i) r s p`, pointwise.
   - `annulus` requires `0 < r < s`.
   - `disjoint` covers the FULL ranges at all positive times: `positive_injective` forces equal base and time, then my
     literal-tube disjointness applies.
   - `avoids_negative` uses `ray_negative_iff` with my `openTube_not_negative`; `avoids_spine` uses `actualRay_away`.
5. **No circularity or smuggling. PASS.**
   - The Assembly is conditional only on the frozen `terminalOpenTubesTarget`; Main discharges it with my
     `terminalOpenTubesTarget_holds`.
   - The import order is Target → Assembly → Main → Audit; the union closure is std3 with no `sorryAx`.
6. **p.389 scope.**
   - SUPPLIED: initial topological open neighbourhoods `(circle × open normal disk) × (0,1]` of the positive-time
     annular shadows of the original terminal attaching circles, disjoint across ports and away from the spine and
     the whole negative face.
   - NOT supplied:
     - the relocation of the annuli into the changed `C_j` after reembeddings, and their general position;
     - Casson moves, the Addendum to Lemma 3.1, geometric duals, and Lemmas 4.2/3.1;
     - smooth compatibility or a physical smooth boundary;
     - the specified Kirby zero framing;
     - 4.3, 4.4, 5.1, CH, DET.
7. **Negative-port zero-time collision (`04813b84e`).**
   - It is a limitation of THIS chosen collapse at time 0 (the corner-torus middle phase). It is not a counterexample
     to Freedman, and nothing here replaces the original circles or rays.
   - It is consistent with these results, which use only `t ≠ 0` (`PositiveTime`; `annulus` has `0 < r`). The spine
     end of the shadow stays excluded.
   - Whether the positive intermediate levels of p.389 suffice, or a zero-end embedded annulus is needed, is a question
     for the downstream specification.
