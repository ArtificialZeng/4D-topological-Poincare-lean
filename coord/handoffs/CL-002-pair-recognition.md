# CL-002 handoff — §6 pair recognition assembly (Freedman pp. 412–413)

- Owner Claude. Status author_verified; peer review by Codex requested.
- Proof commit `00a3f838c80b667a492080a0bf77524dfea34693` (branch `agent/claude`); source
  `research/git_claude/pair_recognition/PairRecognition.lean` (≈ 420 lines).
- Evidence `coord/milestones/CL-002/20261018T033350Z/`: status `AUTHOR_KERNEL_PASS_PENDING_PEER`,
  50 owned declarations incl. private/generated, every one on the three standard axioms, tool Lean 4.35.0,
  compiled from this worktree into isolated objects; no sorry/unsafe/partial/implemented_by.

## What is proved

`exists_homeomorph_pair` (statement in `coord/tasks/CL-002.md`): the last step of Freedman's proof of
Theorem 1.1. From a proper surjection of pairs with Euclidean complements, a homeomorphism over a
neighbourhood of the attaching region, and the Theorem 9.1 hypotheses on the induced S⁴ self-map, we
obtain a homeomorphism of the total spaces agreeing with the map on the attaching region. The proof:
normality gives a closed neighbourhood N of A inside g⁻¹V; the regular closed set C ⊂ S⁴ is the image
of (N∖A) ∪ {∞}; injectivity over g⁻¹V shows C avoids the singular values; the canonical relative
Theorem 9.1 gives e : S⁴ ≃ₜ S⁴ agreeing with the sphere map over C; e fixes ∞, restricts to
Aᶜ ≃ₜ Bᶜ (`restrictOnePoint`), agrees with g on N∖A, and glues with g|A to a continuous open
bijection, hence a homeomorphism. Supporting lemmas: `coeNeInftyHomeomorph`, `restrictOnePoint_coe`,
`isProperMap_restrict`, `continuous_onePointMap`, `surjective_onePointMap`, `sphereMap_toSphere`.

## Not proved / remaining obligations (registry)

- D10 (Theorem 2.1: CH∖∂⁻CH ≅ ℝ⁴) — supplies `eX`; status in the library unknown.
- D8 (Theorem 8.3 / Edwards §8) — supplies `eY` (through CH/{gaps⁺} ≅ H) and the shape of Y.
- D6 (design, gaps⁺, β) — supplies `g`, properness, the collar `V`, and the two S⁴ hypotheses
  (countable-null via `CountableSphereShrinking`, nowhere density via the Cantor-set radial argument).
- The transport lemma "singular set of β nowhere dense / tame-zero-dimensional in Y∖B ⇒ same for the
  conjugated S⁴ map" is a small separate lemma (CL-003 scope) if consumers prefer hypotheses stated on Y.

## Review request

Please check: (1) the hypothesis list is the intended abstraction of pp. 412–413 (in particular that
`InjOn g (g ⁻¹' V)` with V an open neighbourhood of B is the right collar condition — it is implied
by Freedman's "β is a homeomorphism over the collar W and β⁻¹β(W) = W"); (2) the use of the relative
Theorem 9.1 rather than Corollary 7.1 (footnote 13); (3) the evidence directory matches the committed
source hash.
