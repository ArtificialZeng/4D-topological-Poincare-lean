# SPEC — §10 H1: the five improved-end invariants and protected exchanges

LEAD-CL-H1-DESIGN, 2026-11-13. Design and statement freeze. The original theorem is INCOMPLETE; nothing here
proves that any improvement exists.

References: `F:n` is a line of `freedman1982.txt`; `G:n` a line of `Section10Geometry.lean`; `C2:n` of
`Section10ControlR2.lean`; `T3:n` of `Section10SkeletonTargetR3.lean` (all in
`codex-4/research/git_codex/lead_section10_skeleton/source`).

## 1. H1 in Freedman (proof of Theorem 10.3, pp. 440–442)

| Item | Freedman | Text |
|---|---|---|
| Setup: W_n = f⁻¹[n,∞), V_n, V'_n; conditions y1–y4 between n and n+1 | p. 440, F:3447–3461 | proper retractions r_t, r'_t; loops deep in W, V, V' contract one level shallower |
| Progressive / "use up neighborhoods" | p. 440, F:3462–3473 | "nothing gained will later be given up"; improved information holds on "some infinite but proper subset" of the indices; "indexing the indexes ... We will not do this"; y1–y4 still hold afterwards |
| Improvement 1 | p. 440, F:3474–3475 | delete all compact components of W_n |
| Improvement 2 | pp. 440–441, F:3476–3500 | π0(V_n) → π0(W_n) and π0(V'_n) → π0(W_n) isomorphisms; back-and-forth 1-handle exchanges along r_1(γ) ⊂ V_{n−1}; handle pairs in (W,V) of index 1 |
| Improvement 3 | p. 441, F:3501–3509 | π1(W_n, V_n) = 0 = π1(W_n, V'_n); 2-handle exchanges along sub-disks of the homotopy Δ; finitely many by compactness of Fr(W_n) |
| Asymmetry | p. 441, F:3510–3512 | ∂⁻W_n = Fr(W_n) ∪ V'_n for n odd, Fr(W_n) ∪ V_n for n even |
| Improvement 4 | pp. 441–442, F:3514–3529 | H2(W_n, ∂⁻W_n; ℤ) = 0 by subtracting finitely many 2-handles |
| Improvement 5 | p. 442, F:3530–3536 | π1(Fr W_n) = 0 (each component) by trading 2-handles in int(W) attached in Fr(W_n); "This will not affect the first four improvements" |
| Starting point of the blueprint | p. 443, F:3560 | "Taking our first five improvements as a starting point" |

The protected/progressive exchange is F:3462–3473 together with the three places where Freedman localizes a
modification of W_n: inside V_{n−1} (F:3481), finitely many operations by compactness of Fr(W_n) (F:3507–3509,
F:3535), and no effect on earlier improvements (F:3532). Freedman does not carry out the reindexing.

## 2. What the skeleton says now

`ImprovedEnds R` (G:61–95) is a record on the same `W U`: `tail : ℕ → Set (W U)` with `zero`, `closed`, `nested`,
`compact_complement`, `cofinal`, `original_comparison`, `frontier_smooth`, `frontier_compact`, the five
invariants (`no_compact_components`; `bottom_components`, `top_components`; `bottom_relative_pi1`,
`top_relative_pi1`; `alternating_h2`; `frontier_pi1`) and `control` (y1–y4 as `StepControl` on the closures of the
complements of consecutive tails).

`ImprovedEndsR2 R` (C2:41–44) adds `selected : BufferedControlsR2 raw`: a parity-preserving subsequence with
closed-tail control. `bufferedControlsR2` (proved, `Section10SkeletonR2`) builds it from any `ImprovedEnds R`.

`H1TargetR3 R D := ∃ E : ImprovedEndsR2 R, D.protected_exchanges E` (T3:38–39), where `D.protected_exchanges` is
a field of the external parameter `RemainingGeometryR3 R` with no definition.

Consumers: `BlueprintR4 E` and `ChunkProvenanceR4 E raw i C` read `E.raw.tail`, `E.selected.index`, and
`R.exhaustion`; H6 T2 reads `ImprovedEnds.cofinal`. No consumer reads `protected_exchanges`.

## 3. Gaps

| # | Gap | Kind | Resolution in this packet |
|---|---|---|---|
| G1 | `protected_exchanges` is an arbitrary relation. With the constant-true relation H1 is `Nonempty (ImprovedEndsR2 R)`; with the constant-false one it is unprovable. The target has no fixed meaning. | undefined relation | `H1.protectedExchanges R E := ∃ O : H1Output R, O.ends = E`, a concrete relation; `h1TargetR3_of` instantiates the schema. |
| G2 | No provenance from `R`. The only tie is `original_comparison` (∀ n ∃ m, one inclusion). Tails need not be related to `R.function`, its levels, or `R.realization`, so H2 cannot read the chunks' handle structure from the Morse realization. | missing provenance | `BandProvenance R tail`: outside a band `level (lo n) < f < level (hi n)`, `tail n` equals the original superlevel set `{level (src n) ≤ f}`. |
| G3 | No protection. Nothing says the exchanges for different n do not interfere, or that a later improvement keeps an earlier one. As one final record the conjunction suffices, but there is no intermediate statement that a prover can induct on, and Freedman's reindexing is absent. | missing protection | Bands are pairwise separated (`hi n < lo (n+1)`); stages carry cumulative invariants (`InvUpTo k`); each improvement modifies `T.tail (sel n)` only inside a band containing the old band; the reindexing is the proved lemma `thin`. |
| G4 | Six fields are conclusions in disguise: `nested`, `compact_complement`, `cofinal`, `original_comparison`, `frontier_compact`, `control` all follow from band provenance plus closedness. A producer of `ImprovedEnds` would have to re-prove them after every exchange. | redundant fields | Proved once in `H1Band`; they are not sub-targets. |
| G5 | `selected` is derivable (`bufferedControlsR2`). It is not H1 content. | redundant field | Assembly uses `bufferedControlsR2`. |
| G6 | `frontier_smooth : SmoothFourPiece` gives charts on the frontier and a smooth inclusion only. It does not say the frontier is an embedded, two-sided, neat hypersurface; H2 needs that to make chunks compact smooth triads. G:51 says neatness is "still in MissingDefinitions". | too weak | `NeatFrontier U A`: a smooth `ρ : W U → ℝ` and `c` with `A = {c ≤ ρ}`, regular on `{ρ = c}` in W and after restriction to the bottom and to the top. `SmoothFourPiece` from `NeatFrontier` is the separate leaf `neatPieceTarget` (regular level set theorem). |
| G7 | Parity. `alternating_h2` depends on `n % 2`. Any reindexing during or after improvement 4 must preserve parity. R2 handles this only for the final selection (factor 3). | hidden constraint | `thin` produces a parity-preserving reindexing at every stage. |
| G8 | The handles themselves are not recorded. | NOT resolved | See §5. |

Checked and found consistent with Freedman: the five invariants are stated per tail for n > 0, with V_n read as
`tail n ∩ range bottom` and V'_n as `tail n ∩ range top`; odd n uses the top in ∂⁻ (F:3510). I did not find a
wrong invariant.

## 4. Frozen design (module `H1Target`)

- `originalTail R k = {x | level k ≤ f x}`, `band R a b = {x | level a < f x ∧ f x < level b}`.
- `BandProvenance R T`: `src lo hi : ℕ → ℕ`, `lo n < src n < hi n < lo (n+1)`, and for n > 0
  `T n \ band (lo n) (hi n) = originalTail (src n) \ band (lo n) (hi n)`.
- `NeatFrontier U A` as in G6.
- `Inv1 … Inv5`: the five invariants of one tail, definitionally the `ImprovedEnds` fields.
  `InvUpTo k n A`: the first k of them.
- `ProtectedTails R`: `tail`, `zero`, `closed`, `provenance`, `neat`.
- `LocalImprovement T`: a parity-preserving subsequence `sel` and new tails with
  `tail n \ band (a n) (b n) = T.tail (sel n) \ band (a n) (b n)`, `a n ≤ lo (sel n)`, `hi (sel n) ≤ b n`,
  `a` unbounded, closed and neat. The subsequence is needed: the first tail has no predecessor to contain its
  exchanges (F:3481 puts them in V_{n−1}).
- Sub-targets: `improveTarget R k` for k = 0..4 (improvement k+1: every `T` with `InvUpTo k` has a
  `LocalImprovement` with `InvUpTo (k+1)`), and `neatPieceTarget U`, reduced in `H1NeatPiece` to
  `neatLevelTarget U` (frontier of `{c ≤ ρ}` is `{ρ = c}`).
- Output `H1Output R`: `ends : ImprovedEndsR2 R`, `provenance : BandProvenance R ends.raw.tail`,
  `neat`. `H1Target R := Nonempty (H1Output R)`.

## 5. What is deliberately not frozen

The individual handles (index, embedding, attaching region, position relative to V and V') are not part of the
output. I tried a move relation (drop compact components / add a handle / remove a handle, using
`CompactTriadInterface.Handle`, `Foot`) and did not freeze it: in improvement 4 the attaching region of a
subtracted 2-handle may meet V'_n as well as Fr(W_n) (∂⁻W_n = Fr ∪ V'_n), and I could not determine from the text
which incidence condition is true. No consumer reads a handle trace. If H2 turns out to need the handles inside
the bands (for the relative Morse structure of a chunk whose ends lie in bands), that is a new field of
`LocalImprovement` and of `H1Output`, to be designed with H2.
