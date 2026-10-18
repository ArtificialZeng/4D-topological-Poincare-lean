# CX110 — actual cap free boundary and inessentiality

Status: six mathematical sources development-compiled, pending formal fresh/all-owned and independent review. The actual combined target below is implemented; this contract itself is not verification evidence.
Scope leased by root: `research/git_codex/casson_cap_free_boundary/` only. No Git mutation or edits to old mathematical sources/caches.

## Fixed actual source

Import `Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps`.
Its namespace is `Poincare4D.CassonDesignRealization.ArbitraryTree`; canonical source is `stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/ActualFiniteCaps.lean:26`.

```lean
cap (sign : Fin n → Bool) (k : Fin n) (q : ℕ) :
  C(ArbitraryFinite.CompactHandle q, ArbitraryFinite.CompactHandle n)
```

This is exactly `finitePair sign ∘ childrenInclusion sign (fun _ => 0) ... ∘ (Sigma.mk k ∘ capCoordinates q)`. `capCoordinates` changes the base radius only and identifies the actual zero-kink child. It is not a new chosen embedding. `finitePair` itself is the actual compact-quotient comparison assembled from the host and local filled pieces; its full outer marking formula does NOT by itself prove preservation of all boundary faces.

## Combined target

Let `R n := FiniteKinkPorts.outerRadius n` and `r := GlobalSelfPlumbing.normalRadius`. Define the actual free face as `closedBall (0:ℂ) (R n) × sphere (0:ℂ) r`, and its interior-in-the-solid-torus as `ball (0:ℂ) (R n) × sphere (0:ℂ) r`. Both have their original subtype/product topologies. Their inclusion into `CompactHandle n` is literal.

1. For every `n/sign/k/q/x`, prove

```lean
‖((cap sign k q x).2 : ℂ)‖ = r ↔ ‖(x.2 : ℂ)‖ = r.
```

The proof must analyze the actual construction or prove and apply intrinsic boundary preservation. No normal-radius preservation assumption is permitted. The existing `outer_not_mem_cap` then gives strict first-coordinate inequality on the entire cap free face.

2. For the SAME cap, construct an actual continuous filling in the ORIGINAL OPEN FREE SOLID TORUS:

```lean
∃ Δ : C(closedBall (0:ℂ) 1,
          ball (0:ℂ) (R n) × sphere (0:ℂ) r),
  ∀ θ : Circle,
    freeFaceInclusion n (Δ (diskBoundary θ)) =
      cap sign k q (zeroBase q, normalBoundary θ)
```

Here `normalBoundary θ = r • θ`. This is a genuine nullhomotopy of the free-face meridian, not a disk in the whole four-ball and not merely a winding/intersection sum. No Whitehead pattern, filling, isotopy, or wanted homeomorphism is an input. `n=1`, `k=0`, either sign, `q=0` is nonempty. `n=0` alone is not an acceptable witness.

Neither boundary aliases nor a conditional theorem assuming this filling is a completed milestone. If the actual maps fail the combined target, record a precise diagnosis and stop rather than weaken it.

## Source correspondence and consumer

Freedman 1982 printed pp.394–395, local text lines1580–1647: boundary solid tori `X_n = ∂W_n ∩ ∂H`, actual relative slices `W_n`, and recursive signed ramification. Printed p.423, text2768–2775 (Addendum A): later solid-torus components are inessential in their containing component. Printed p.424, text2812–2821 (Addendum D): the design has four-dimensional solid-torus defining regions whose inclusions are nullhomotopic.

The actual all-tree consumer is `ActualTreeRegions.nodeEmbedding/region` on the SAME `LevelTree T`: restrict those embeddings to the proved free faces; obtain literal three-dimensional boundary regions, actual edge nullhomotopies, same-level disjointness and nesting. Nondegenerate branch intersections remain allowed. The normal circle in this free face is not silently identified with the original retained attaching longitude.

This supplies one geometric prerequisite toward D6/D7. It is NOT the Cantor-indexed design, Thm5.1 controlled reembedding, relative smooth Whitehead identification, standard slice certification, threading disks/type-II hairy cells, `ShrinksInside`, full §6, or Casson standardness. Existing H₁ zero-framing is not assumed to imply Whitehead pattern recognition or this nullhomotopy.
