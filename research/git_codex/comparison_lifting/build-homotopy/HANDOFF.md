# Simplicial homotopy to fundamental-groupoid equivalence

AUTHOR_VERIFIED with official Lean 4.35.0. Whole source compile `attempt04` exited 0 with empty diagnostics. The independent reader `PublicAudit.lean` exited 0; all six public results use only `propext`, `Classical.choice`, and `Quot.sound`. Earlier elaboration attempts are retained. No inherited all-owned audit was repeated and no new reference source was required.

Source: `SimplicialHomotopyGroupoid.lean`, 146 lines, SHA256 `18062c00596b003380154cdd3b809d502fb7eac7a05849ecedc7aabf8476de7d`. Compiled prefix: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/comparison_lifting/build-homotopy/objects`. Prepend the official toolchain `lib/lean` to `LEAN_PATH` as in `RESULT.json`.

Public namespace `LashofSimplicialHomotopy`:

- `mapFundamentalGroupoid_id X` and `mapFundamentalGroupoid_comp f g`: actual functor laws, derived from the truncated functor laws.
- `ofCombinatorialHomotopy H`: actual natural isomorphism on fundamental groupoids.
- `ofHomotopy H`: same result for the genuine simplicial interval homotopy `SSet.Homotopy f g`.
- `equivalenceOfHomotopies f g Hfg Hgf`: actual equivalence with forward functor `SSet.mapFundamentalGroupoid f`, from homotopies `f ≫ g ~ id` and `g ≫ f ~ id`.
- `isEquivalence_map_of_homotopies f g Hfg Hgf`: the corresponding `IsEquivalence` instance proposition.

The naturality proof uses the two actual triangles supplied by the combinatorial homotopy on every edge. Fundamental-groupoid induction extends it to inverse and composite arrows. There is no Kan condition, desired naturality certificate, or supplied categorical equivalence. This does not construct the underlying Lashof comparison homotopies or prove remaining spatial/global hypotheses.

This is author verification, not a nonauthor or opposite-engine peer acceptance. No Git or shared cache changes.
