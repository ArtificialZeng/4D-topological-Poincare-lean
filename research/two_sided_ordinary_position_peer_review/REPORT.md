# TwoSidedOrdinaryPosition — independent review

**FINAL PASS**, official Lean **4.35.0**. All 236 lines, both public theorem proofs, and the exact 57-line `ProperSelfIntersections` prerequisite were read. A fresh complete source compilation to own objects has exit 0 and empty diagnostics; all **2** public axiom queries have exit 0 and only `propext`, `Classical.choice`, `Quot.sound`. No mathematical blocker or source repair recommendation was found. No author/canonical/reference file was edited.

- Source: [TwoSidedOrdinaryPosition.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/TwoSidedOrdinaryPosition.lean).
- SHA256: **`ef02db5aaf99cf5aaaf891c238bf273738508455c258e399a84a7f7c2ce56163`**.
- Reviewer: `cell_stretching`, independent of author root.
- Reproduce: `python3 research/two_sided_ordinary_position_peer_review/verify.py`.
- Evidence: [verification.json](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/two_sided_ordinary_position_peer_review/evidence/verification.json), [both public queries](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/two_sided_ordinary_position_peer_review/evidence/AxiomAudit.lean), [before](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/two_sided_ordinary_position_peer_review/evidence/scope-hashes-before.json), [after](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/two_sided_ordinary_position_peer_review/evidence/scope-hashes-after.json).

## 1. Quantitative preservation theorem (21–110)

The first theorem assumes actual original disk immersion and self-transversality on `S=closedBall(0,R)`, external transversality on the compact core K, and **actual disk-fibre uniqueness at those original external hits**. It is correctly a stability result rather than a claim that all these starting properties have already been derived from arbitrary boundary data.

The proof selects a uniform self-separation radius before perturbing, fixes the compact off-diagonal `Q⊂S×S`, and obtains self-difference derivative stability there (45–59). Properness fixes actual compact external source sets `L_i=f_i⁻¹(cthickening(1,δ''K))` and external-transversality thresholds (60–65). Original disk-side uniqueness implies actual mixed-triple avoidance on `T=(K×S)∩{dist≥r}` (66–72), so the compact triple-stability result supplies a C⁰ threshold (73–75).

The positive minimum includes all three thresholds, the immersion/separation threshold, and 1. For any future smooth g satisfying the prescribed **global value and derivative** bounds, every new self-pair lies in Q, every external coincidence from K has its entire second source captured in L_i, and T-avoidance rules out any rival disk source. Thus the original disk-side ordinary property persists even when the particular intersections or self-pairs move. It does not incorrectly use the old finite exceptional set as the final one. Near-diagonal pairs and the full cutoff transitions are included via the actual uniform immersion/separation result.

## 2. Actual two-sided construction (117–234)

The second theorem really constructs a final g from original differential input. It does not assume the final map is ordinary.

1. **First construct disk-side ordinary d.** `OrdinaryDiskPosition` supplies d, its actual finite exceptional set, finite external coincidences and the relative compact support. Using `K⊆W⊆S`, its hit-outside-exception property gives the strong whole-disk uniqueness hypothesis needed by the preceding stability theorem (151–158).
2. **Select one preservation bound for the next change.** Apply the first theorem to that actual d (159–160). This simultaneously preserves immersion, self-transversality, external transversality, and disk-side ordinary intersections during the subsequent target-point avoidance step.
3. **Find every relevant external bad target value, not just a list of known intersections.** Let `A=cthickening(1,d''K)` (161–162). For each fixed `f_i`, B_i is literally the set of all values in A with at least two distinct source preimages (163–164). Global properness, C¹ immersion and injectivity of the self-difference derivative imply B_i is finite, by the actual `ProperSelfIntersections` theorem (165–168). Its proof captures both source preimages in the compact full preimage of A, applies the finite-self-pair theorem, and identifies B_i with the actual image of those pairs. No desired finite bad set or ordinary final fibre is given as an input.
4. **Actually avoid all these values while retaining d's good properties.** The finite union of B_i is countable (169). `FinitePointAvoidance` constructs one C∞ g avoiding it on K with value/derivative error below `min(ε/2,η,1)` and genuine compact relative support (170–177). All old geometric conditions are transferred using the preselected bound. The potentially non-stable general *countable* avoidance result is used only as the final exact avoidance operation here; no later arbitrary perturbation of that newly obtained avoidance is assumed.
5. **Capture all new target values.** Every new g(z), z∈K, lies in the original fixed A by the unit error bound (178–182). Thus if g(z)=f_i(u), its avoidance of B_i forces that value to have a unique preimage among **all** u/v in the entire source of that fixed f_i (225–231), with no compact-L restriction in the conclusion.
6. **Rebuild the final disk exceptional set.** P is exactly the actual final g's distinct coincident source pairs on S (185); E is its first projection (204). Finite self-pairs give E finite, with whole-S fibre uniqueness off E. Preserved disk-side ordinary intersections show every hit on K is outside this **new actual E**, rather than reusing d's old E₀ (204–214).
7. **Finite all-source external coincidences.** Properness makes `f_i⁻¹A` compact. The regular-zero finite-fibre theorem applies to `K×f_i⁻¹A`; the capture statement places every new external coincidence on K there, so the finite set in the output has unrestricted external source (215–224). Two half-error estimates add to the promised global error, and compact support/germ equality compose on `C₀∪C₁⊆W` (188–203,232–234).

All stages refer to this same actual final g, with both its derivative and value controlled. No curvature sign, intersection number, framing, ambient isotopy, or desired result is introduced as a field or extra axiom.

## 3. Exact scope, especially “both sides”

The initial data still include a globally smooth immersed/self-transverse δ on the closed disk and transverse external intersections on K. Each external `f_i:ℂ→Ambient` is **globally proper**, immersed on its entire ℂ source, and self-transverse at all distinct self-coincidences. These conditions are not inferred here for arbitrary local nonproper surface-chart extensions or for a topological ambient four-manifold.

The initial protected condition (132–133) remains explicit: for z∈K and a distinct rival source w∈S outside W, the original two disk values cannot both equal one external value. The preceding modules have not proved this condition automatically from an arbitrary Whitney boundary. The current construction preserves protected germs; it does not manufacture those initial marked boundary hypotheses.

The final **disk-side** uniqueness compares a hit z∈K with any rival source on the **whole closed disk S**. The final **external-side** uniqueness compares **all** u/v in the entire source of the **same fixed f_i**, because the finite bad-value set includes every preimage in that source.

For a family, this is **not** uniqueness of the combined map `Σ_i ℂ → Ambient`: it does not rule out `f_i(u)=f_j(v)` when i≠j. The code's quantifiers state exactly the per-i conclusion. A future consumer treating several distinct f_i as components of a single immersed surface must also handle cross-index multiple values, or apply this theorem to a genuinely single global source parametrization. This is a scope limit, not a flaw in either proved statement.

Ordinary hits and finite external coincidence sets are asserted only on compact core K. Initial boundary/transition control must still place every relevant open-disk hit in that core or separately handle its complement. The theorem does not give whole-open-disk capture, source exit curves, endpoint conditions, a full Whitney boundary normal collar, arbitrary initial filling existence, or a completed Lemma 3.1. It produces endpoint maps and estimates, not an asserted global ambient isotopy.

## 4. Independent kernel/evidence scope

Fresh own whole source: exit 0, empty diagnostics. All 2 public queries: only the standard three axioms. The source snapshot SHA is unchanged and **20** explicit reviewed-source/environment/checker/direct-source/object/audit hashes stayed fixed. Forbidden proof tokens and warnings are zero. All selected object paths and complete commands are recorded in the evidence.

As requested, the large geometric closure was cached, not globally rebuilt or rehashed. Previously peer-checked Ordinary/Mixed objects were used. This reviewer's `FinitePointAvoidance` is only a dependency here, **not a newly independently self-reviewed contribution**. The actual ProperSelfIntersections object is selected from its successful 4.35 bundle and its complete mathematical proof was read; this report does not relabel it as a new fresh independent whole-source audit. New independent scope: one root-authored source/two public declarations, official 4.35 only. No 4.36 claim is made.
