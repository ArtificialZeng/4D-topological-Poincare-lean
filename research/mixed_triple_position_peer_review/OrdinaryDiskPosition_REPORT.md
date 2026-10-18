# OrdinaryDiskPosition — independent semantic and kernel review

**FINAL PASS**. Entire final 141-line source and its only public theorem were read, together with the exact `SelfCoincidenceStability` input it consumes. Official Lean 4.35.0 freshly compiled the complete reviewed source to own objects with empty diagnostics and queried its public theorem with only `propext`, `Classical.choice`, `Quot.sound`. No author, frozen, canonical or reference source was changed. No mathematical blocker or repair recommendation was found.

- Source: [OrdinaryDiskPosition.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/OrdinaryDiskPosition.lean)
- SHA256: **`16e15d4602d80811a8c5e098ac0113b7344dfb63bb2e529ee18131dd148613c4`**
- Evidence: [verification.json](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mixed_triple_position_peer_review/ordinary-evidence/verification.json), [public query](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mixed_triple_position_peer_review/ordinary-evidence/AxiomAudit.lean), [before](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mixed_triple_position_peer_review/ordinary-evidence/scope-hashes-before.json), [after](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mixed_triple_position_peer_review/ordinary-evidence/scope-hashes-after.json).
- Reproduce: `python3 research/mixed_triple_position_peer_review/verify_ordinary.py`.

## The actual input and resulting progress

`exists_relative_disk_ordinary_position` (23–52) starts with an **already smooth immersed** disk on the whole closed ball `S`, with self-transverse distinct coincidences there, and with transverse intersections on the compact core `K` against each globally smooth **proper Euclidean** external surface `f_i`. These are legitimate earlier-position inputs, not proved from a merely continuous initial disk by this theorem. It also needs the initial protected mixed-triple avoidance condition described below.

The theorem really constructs **one final map `g`** preserving those properties, having finite actual self-fibre exceptions, and such that **every external hit on `K` is outside that exceptional set**, with the external source parameter completely unrestricted. It removes the compact-`L_i` restriction from the earlier MixedTriple output by an actual properness argument; it does not simply omit the restriction from the final statement.

## Full proof check

1. **Capture every new self-pair before perturbing.** From original immersion on compact convex `S=closedBall(0,R)`, the actual separation theorem selects a derivative-error bound `η₀` and radius `r>0` (53–63). The compact pair region `Q=(S×S)∩{r≤dist(z,w)}` is fixed independently of the future map. The self-coincidence stability theorem gives `η₁` on that fixed `Q` (64–67). Its own factor-two bounds for changing both evaluations have already been incorporated in its returned threshold; this consumer does not lose or silently omit that factor.

2. **Capture every new external source, using original data.** Before choosing `g`, define `L_i=f_i⁻¹(cthickening(1,δ''K))` (68–70). The original compact disk image has a compact radius-one closed thickening in the actual finite-dimensional ambient, and properness of `f_i` makes `L_i` compact. The external C¹ stability threshold `η₂` is selected on `K×L_i` (71–73).

3. **One actual perturbation meets every threshold.** Set `T=(K×S)∩{r≤dist(z,w)}` (74–76). The positive minimum `b=min(ε,η₀,η₁,η₂,1)` (77–86) simultaneously controls all subsequent operations. The actual MixedTriple construction is invoked once with this `b`, not with an independent or already-ordinary final-map witness (87–91). Both supports and their transitions are accounted for by that construction.

4. **The same final `g` retains all self/external regularity.** Derivative closeness below `η₀` confines every new distinct self-pair to `Q`; small value and derivative errors below `η₁` preserve injectivity of its actual self-difference derivative there (92–102). In equal real source/target dimension four, native linear injective/surjective equivalence gives the claimed bijectivity. For any `z∈K` and *any* `u` with `gz=f_i u`, `‖gz-δz‖<1` places that value in the original fixed closed thickening, so `u∈L_i` (103–107). External stability now applies to all such `u` (108–112). This controls **new**, not just original, coincidences.

5. **Actual exceptional set, not an arbitrary finite superset.** `P` is exactly the set of distinct coincident ordered source pairs of this final `g` on all of `S` (113). Actual compact immersion plus the proved self-difference injectivity gives `P.Finite` (114–115). Take `E=Prod.fst''P` (118), giving `E.Finite`, `E⊆S`, and whole-closed-disk fibre uniqueness off `E` (119–123).

6. **Every external hit on `K` is genuinely ordinary on the disk side.** If a hit `z∈K` lay in `E`, its witnessing pair in `P` would have first coordinate in `K`, second coordinate in `S`, separation at least `r`, and both final evaluations equal the same `f_i u`. Proper capture puts this `u` in `L_i`. This contradicts the actual `AvoidOn g f T L` produced for the same map (124–130). This is the crucial missing consumer from just “finite self-pairs + finite external coincidences.”

7. **All external coincidences on `K` are finite.** The regular-zero finite-fibre theorem is applied to the actual compact `K×L_i` and actual difference map. The capture lemma includes *every* coincidence with first parameter in `K` in this finite set (131–139). Neither finiteness nor desired ordinary position of the final map is assumed.

## Protected-boundary contract and remaining limits

The explicit original-data condition (35–36) says: for `z∈K⊆W`, any distinct `w∈S` **outside `W`**, and any external parameter `u`, the original values cannot both equal `f_i u`. When MixedTriple asks for “at least one protected source,” the first-coordinate alternative is impossible because `K⊆W`; hence exactly this hypothesis supplies the second-coordinate protected case (90–91). This is a genuine use of the stated input, not an argument that an arbitrary Whitney boundary automatically has it.

All output fibre-uniqueness conditions involving a hit are on `K`, although its rival source ranges over the **whole closed disk `S`**. A separate initial collar/protection argument must put every relevant interior hit in such a compact core or handle the remaining collar/transition source region. This module does not claim it covers the whole open disk.

Likewise **“disk-side ordinary” does not mean the external surface has unique fibres**. It has not excluded `g(z)=f_i(u)=f_j(v)` across two external sheets, nor proved `f_i(u)=f_i(v)→u=v`. The `hordinary` field of the eventual whole-family clearing consumer includes the latter separate surface-side condition. Actual boundary lifts, ordinary exit points, endpoint tangent conditions, whole Whitney normal collars, family-level auxiliary-disk intersections and arbitrary ambient-manifold filling also remain separate geometric obligations. Compact support/germ fixing in `W` preserves supplied protected data; it does not create it.

The uniform separation and compactness arguments require no extra `R>0` condition in this statement: the actual foundation handles degenerate/empty compact closed balls; `K⊆W⊆S` is preserved literally. No hidden source nonemptiness or target desired-position field is present.

## Independent evidence scope

Own fresh `OrdinaryDiskPosition.olean` was used for the query. **18** explicit source/config/direct prerequisite artifact hashes are unchanged; final SHA agrees with the independently captured source snapshot. No forbidden proof tokens or warnings occurred. Cached large geometry was reused; this is not a recursive rebuild or complete fresh hash audit of its historical closure. The newly peer-checked MixedTriple object was used directly; the current checked `verification-435-triple/objects` bundle supplies `SelfCoincidenceStability` and its Mathlib foundation objects. The new independent review scope is this one source/one theorem on **4.35 only**, not a new self-review of every prerequisite. All exact selected direct objects and commands are recorded in the evidence.
