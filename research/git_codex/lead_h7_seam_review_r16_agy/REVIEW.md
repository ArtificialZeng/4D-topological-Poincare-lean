# Independent Review — LEAD-R16-H7-SEAM (`lead_h7_first_seam_r16`)

Reviewed: `codex-2/research/git_codex/lead_h7_first_seam_r16` (`LANE_STATUS.md`, `H7SStatements.lean` freeze OK, `H7SSeam.lean`, `H7SCounter.lean`, `H7SLive.lean`, `NEXT.md`, `HANDOFF.md`; receipts `H7SStatements-001`, `H7SSeam-002`, `H7SCounter-001`, `H7SLive-001`, `H7SAudit-002` exit 0).
Compiled checks (standard 3 axioms only, exit 0): `probe_scope/dev/probe/RevH7SCheck.lean` (`run=002-RevH7SCheck`).
**Verdict: ADOPT A DIFFERENT FIELD** (`ExchangedSeamIncidence`, paired with a parity-flipped `ChunkSystem` projection).

## 1. Is `transferEquations_counterexample` genuine?

**Only for the bare set-closure equations; NOT genuine for `Itinerary.continuation`, and it exploits three hypotheses actual exchanged chunks never violate.**
`H7SCounter.lean:42–79` takes two identical copies of `Z := Sanity.triad Sphere4` (`carrier = univ`, `side = ∅`, 0 handles), `transfer = middleSlice = {t = 1/2}`, and `x = (p, 1/2)` to get `¬ FaceIncidence Z Z`.
1. **Identical pre-exchange chunks (`Z₀ = Z₁ = univ`, `i = j`):** `Itinerary.faces` (`OneChunkTarget.lean:99`) requires `i ≠ j`, and actual pre-exchange chunks `z₀, z₁` have disjoint interiors. **COMPILED** (`counter_already_fails_empty_transfer`): the same `Z` and `x` already satisfy `Z.carrier = exchangedCarrier Z.carrier ∅ ∅` and `¬ FaceIncidence Z Z` with **`transfer = ∅`**.
2. **Codimension-1 empty-interior transfer:** `closure (univ \ middleSlice) = univ` restores `middleSlice` only because `middleSlice` has empty interior, whereas actual moved 3-handles `I.removed 1` are 5D embedded `Handle 3 = D³ × D²` balls (`BhandleTrace`), whose interiors are not restored by `closure`.
3. **Wrong consumer and no action record:** `H7SCounter` instantiates no `Blueprint`, `WhitneyActionR3`, `ExchangedChunk`, or `CertifiedChunks`. `Itinerary.continuation` (`OneChunkTarget.lean:96–98`) already assumes `hi : x ∈ Z_i.upper` and `hj : x ∈ Z_j.lower` (`continuationPasting_holds`, `H7SSeam.lean:63–92`, never uses `FirstExchangeOwnership`); face incidence belongs to `Itinerary.faces` and `forward`/`backward`.
- **Genuine underlying gap (sharper check):** Even for disjoint-interior pre-exchange half-cylinders `lowerHalfTriad`/`upperHalfTriad` satisfying `FaceIncidence`, `Blueprint`/`BlueprintR21` omits Spec 0 (`H2R5/SPEC.md:114`) and `ExchangedChunk` leaves `triad.lower`/`upper` unpinned (`lead_review_h6/REVIEW.md:110–112`), so flipping one triad preserves `carrier`, `TriadProduct`, and `exchangedCarrier` yet breaks `FaceIncidence` (**COMPILED**: `disjoint_pre_chunks_flip_breaks_faces`).

## 2. Assessment of `FirstExchangeOwnership`

- **(a) True for actual H1–H5 chunks? Producer?** **FALSE on the actual handle-oriented `ExchangedChunk`s, and NO PRODUCER in H1–H5.**
  - **Handle-orientation clash:** `ExchangedChunk I i` (`OneChunkTarget.lean:168–176`, `H456H6.lean:348–358`) puts `X_i.three` (`movedDescending`) in `presentation.three` (exiting `triad.upper`) and `AIndex T i` — including `B_{i+1}`'s upside-down 3-handles `I.added i = I.removed (i+1)` — in `presentation.two` (attached on the `triad.lower` side, `TopChunkTarget.lean:83–125`). By Freedman (`F:3637–3639, 3766–3767, 3864–3866, 3897–3899`) and H3 (`EvenConvention`, `KFlow.minus_dir`, `XFlow.pushMinus_dir`, `H3TargetR2.lean:104–114, 237, 282`; `FlowExportR3`, `H3TargetR3.lean:66–72`), consecutive chunks have opposite handle directions (`dir i = (-1)^{i+1}`), so `K⁻_{i+1}` flows from `(B_{i+1}).lower` into `(X_i).lower`. Thus handle-oriented `C₀, C₁` meet off shared sides in **`C₀.triad.lower ∩ C₁.triad.lower`**, never `C₀.triad.upper ∩ C₁.triad.lower`. **COMPILED** (`lower_lower_refutes_ownership_and_faces`): any off-side `x ∈ C₀.triad.lower ∩ C₁.triad.lower` refutes BOTH `FirstExchangeOwnership C₀ C₁` AND `FaceIncidence C₀.triad C₁.triad` via `TopCertificate.ends_disjoint`.
  - **`CertifiedChunks.system` & `tailLower` clash:** `CertifiedChunks.system` (`OneChunkTarget.lean:213–219`) forwards `(Cc.chunk i).triad` unflipped to `Itinerary`, whereas global `bottom → top` alignment requires flipping one parity (`flipTriad`/`flipProduct`). Also H2/H3's `tailLower` (`H2R5Target.lean:275–277`, `H3TargetR4.lean:91–95`) puts `bottom` on even `n` and `top` on odd `n` (`V = bottom, V' = top`), so flipping odd chunks orients the first seam `1 → 0`, opposite to `0 → 1`.
  - **Producer:** **NO PRODUCER.** H1 gives tails only; `H2TargetR21`/`H2F` omit Spec 0 (`H2R5/SPEC.md:114`); H3–H5 (`H456Gate`) give flows, belts, `removed 0 = ∅`, and `added = removed (i+1)` without `ExchangedChunk` faces; `oneChunkExchangeTarget` is OPEN.
- **(b) Minimal?** **NO.** **COMPILED** (`firstExchangeOwnership_iff_directed`): modulo `exchange`, `added_eq_removed_succ`, and `side_eq`, `FirstExchangeOwnership C₀ C₁` is logically equivalent to the directed `(0, 1)` incidence conclusion `C₀.carrier ∩ C₁.carrier ⊆ (C₀.upper ∩ C₁.lower) ∪ (C₀.side ∩ C₁.side)`; `firstSeamAdapter_holds`'s `PairContinuation` half (`H7SSeam.lean:192`) does not even use it.
- **(c) All seams or only the first?** **ONLY THE FIRST (`0 → 1`).** Hardcodes indices `0, 1` and one direction; misses reversed seams `2k+2 → 2k+1`, higher forward seams `2k → 2k+1` (`I.removed (2k) ≠ ∅`), non-consecutive pairs `|i-j| ≥ 2` (`Itinerary.faces`), shared-side corners, and physical bottom/top ends (`rooted`, `two_legs`, `forward`, `backward`).

## 3. What Freedman §10 actually uses to match consecutive chunks

- **Single middle level (`F:3568–3585`, p. 443, Diagram 10.5):** `z_n = W_n \ W_{n+1}` with `∂⁻ z_even = z_even ∩ V'`, `∂⁺ z_odd = z_odd ∩ V`, redrawn so `∂⁻ z_odd` and `∂⁺ z_even` form ONE horizontal middle level separating the even (bottom) layer from the odd (top) layer, with vertical boundaries `(3-manifold) × I`.
- **Diagram 10.6 Specs 0–2 (`F:3587–3613`, pp. 443–444):** **Spec 0** (exact region incidence), **Spec 1** (slab shadings = `pt × I` in relative collars), **Spec 2** (vertical sides carry an `I`-product with natural `∂⁺, ∂⁻`).
- **Inverted exchange + cancellation (`F:3637–3639, 3766–3767, 3863–3866, 3889–3901`, pp. 445–451):** Handle structures of `B_i, X_i` are inverted for even `i`; after Whitney isotopy `ι`, 3-handles `{ιX_i}` are off 2-handles in `B_i` and exchanged across the shared middle-level face (5D handle surgery replacing `S² × D²` by `D³ × S¹` on the shared face, preserving vertical-side products). Topological Morse cancellation gives products on `(Z_i; ∂⁻ Z_i, ∂⁺ Z_i)` extending the side product (`F:3271–3275`, Thm 10.3).
- **Itinerary (`F:3902–3904`, p. 451):** Follow the chunk products from `V'` to `V` (reversing the inverted parity back to `V' → V`), `"never through more than two Z_i's"`. Consecutive chunks match via **exact face surgery on the single middle level (Spec 0 + Spec 2)** and **preserved vertical-side products (Spec 1–2)** — never bare set-closure equations.

## 4. Verdict and three next briefs for the H6–H7 lane

**Verdict: ADOPT A DIFFERENT FIELD** on `C : ∀ i, ExchangedChunk I i` (or `CertifiedChunks` / `CertifiedChunksR4`), paired with a parity-flipped `ChunkSystem` projection `orientedSystem (flipEven : Bool)` built via `flipTriad` + `flipCertificate` + `flipProduct` (feeding the already-proved `chunkTrajectoryBridgeTarget_holds` unchanged):
```lean
def ExchangedSeamIncidence (C : ∀ i, ExchangedChunk I i) : Prop :=
  ∀ i j (x : W U), i ≠ j →
    x ∈ (C i).triad.carrier → x ∈ (C j).triad.carrier →
    x ∉ (C i).triad.side ∩ (C j).triad.side →
    i % 2 ≠ j % 2 ∧ x ∈ (C i).triad.lower ∧ x ∈ (C j).triad.lower
```
**COMPILED** (`flipProduct`, `oriented_faceIncidence_all`): reversing `lower ↔ upper` and `t ↦ 1 - t` on one parity preserves `TriadProduct` (including `side`) and turns this single field into `FaceIncidence` for **ALL `i ≠ j`** (forward, reversed, non-consecutive), for either `V' = bottom` (`flipEven = true`) or `H2R5Target.tailLower` (`flipEven = false`).

**Three most useful next briefs (H6–H7 lane, 3 lines each):**
1. **Parity-aligned `orientedSystem` & all-seams adapter (`H7P`):** Define `flipTriad`, `flipCertificate`, `flipProduct`, and `CertifiedChunks.orientedSystem (flipEven : Bool)` feeding `chunkTrajectoryBridgeTarget_holds` unchanged, and settle `flipEven` against `H2R5Target.tailLower` vs Diagram 10.6.
   Replace `FirstExchangeOwnership` by `ExchangedSeamIncidence` on both `OneChunkTarget` and live `H456.PortH6.CertifiedChunksR4`, proving `Itinerary.faces` for all `i ≠ j` and directed `PairContinuation` pasting on every consecutive pair (`even → odd` and `odd ← even`).
   Deliver official audited builds verifying zero changes to `ChunkTrajectoryBridge.lean` or `cancellationProductTarget_holds`.
2. **Full `Itinerary` assembly & multi-chunk sanity (`H7I`):** Assemble `Itinerary (Cc.orientedSystem flipEven)` from `ExchangedSeamIncidence`, physical end placement (`upper ⊆ bottom` on flipped parity, `upper ⊆ top` on unflipped parity), and oriented side clocks, discharging `rooted`, `start_zero`, `two_legs`, `bottom_cover`, `forward`, `backward`, `continuation`, `faces`, `side_agree`.
   Reduce global `Itinerary.unique` (`OneChunkTarget.lean:103–104`) to local injectivity on two-layer branches plus side-line non-collision, naming any residual geometric premise explicitly.
   Compile a non-vacuous multi-chunk sanity inhabitant (≥ 3 chunks, nonempty side, both seam directions) exercising every `Itinerary` field.
3. **Actual `ExchangedChunkR4` & `ExchangedSeamIncidence` producer bridge (`H6E`, H2/H5→H6):** Freeze H2 Spec 0 pre-exchange triad incidence (`z_i ∩ z_j` off sides = `lower_i ∩ lower_j` for `|i-j|=1`, empty otherwise) and collared 5D handle-surgery laws pinning `triad.lower`, `triad.upper`, and `side_eq` of `ExchangedChunkR4` to `z_i`, `I.removed i`, `I.added i`.
   Derive `ExchangedSeamIncidence`, `cover`, and `locallyFinite` conditionally from H2 Spec 0 plus H5 support/isotopy bounds, and reduce tube-level `CancellingPresentation` crossing (leaf N1) to `ActionR4.final_delta` plus identity near kept points.
   Compile an audited conditional reduction on the anchored realization from H2 Spec 0 + H5 final-belt action + local exchange leaves to `CertifiedChunksR4` and `ExchangedSeamIncidence`.
