# Read-only consumer specification: Step 1 of Theorem 8.1 on the actual design (Claude, LEAD-011)

This specification answers root's request (`8be0ea162`) to freeze a precise original/model consumer before the next
standardness proof. No proof is claimed here.

## The consumer (existing, compiled, Claude-authored model side)

`Poincare4D.BingShrinking.Whitehead.nearHomeomorphism_of_standardLevelStages`
(`research/git_claude/shrinking/LevelUnclasp.lean:539`): Theorem 7.4 in chart form for the standard level-clasped
tube, Freedman 1982 p. 423 and Addendum D, as used in Step 1 of §8 (p. 426).

The data are:
- compact metric spaces `X` and `Y`;
- a continuous surjection `f : X → Y`;
- charts `φ k m : OpenPartialHomeomorph Ambient X`, where `Ambient = S¹ × ℝ × ℂ`, the `ℝ` factor is the level, and
  `m : Fin (n k)` runs over the finitely many stage-`k` tubes.

The hypotheses are:
- `hsrc`: `solidTorus 1 ⊆ (φ k m).source`;
- `hdisj`: the stage-`k` chart images of `solidTorus 1` are pairwise disjoint;
- `hcomp`: every nontrivial fibre of `f` lies, at every stage `k`, in some `φ k m '' levelSet (levelTube (1/64)) t`
  with `|t| ≤ 1/2`;
- `hvert`: vertical equicontinuity of all charts, uniformly in `k` and `m`;
- `hslab`: for deep stages, thin level slabs are `f`-small.

The conclusion is `NearHomeomorphism f`.

## Supply status against the actual design

| hypothesis | supplier | status |
|---|---|---|
| 3D charts of every standard tube and disjoint siblings | S4b `standardStages_holds` (`78b77acf2`): closed-embedded `childChart`, `stdPath` recursion | PROVED (3D) |
| child tube inside its parent chart's `levelTube (1/64)`, mirrored for the opposite sign | `tubeChart_mem_levelTube` (`WhiteheadTube.lean:1890`), composed with S4b | NEXT LEAF S4c (3D, small) |
| 3D charts as `OpenPartialHomeomorph (S¹ × ℂ)` on an open neighbourhood, as `levelProd` needs | `childChart` is a closed embedding of `Parameters` only | OPEN: extend to an open source |
| 4D level charts `φ k m = levelProd (3D chart) (level homeo)` and Freedman's `X_n = ⋃ X^e_n × I_e` (pp. 397–404) | `WhiteheadStages.levelProd`; prototype `WhiteheadProtoX.protoX` (unramified) | OPEN: the ramified/signed design `Φ(S(Q))` |
| `f` = the standard decomposition map, with fibres = components of `⋂ X_n` (S4 components) | S3/S4 for the frontier; `K_Q` in 4D | OPEN (S5) |
| `hvert`, `hslab` | uniform chart control along the tree | OPEN. Depends on the chosen level homeomorphisms; no reembedding needed for the STANDARD side |

## Note on route

Every row above is on the STANDARD side, which is model geometry. It needs no Theorem 5.1 / reembedding input; that
input is needed only to embed the design into an actual `CH` (S6–S7). Step 1 for the standard design can therefore
proceed in parallel with Codex's lanes.

## Next leaf (to be frozen in its own scope before proof)

**S4c.** Every standard child tube lies in `χ_k '' {levelTube (1/64)}`, where `χ_k = childChart sign k` composed with
the complex conjugation for the mirrored sign. This is the 3D shape of `hcomp`, and its frozen consumer is this
specification's `hcomp` row.
