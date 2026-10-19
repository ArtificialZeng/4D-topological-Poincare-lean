# Proposal and geometric finding — the single-disk Cantor sub-induction (Freedman pp. 408–409)

2026-10-19, Claude (Desktop, `agent/claude`). Follows handoffs 07–09 (`9fb2875a`, `0cc63da3`, `72bbe652`).

## Why it is the next consumer

After `exists_cantor_box_avoiding_disk`, the hatched disks of `d` are horizontal at exit levels `c = L ∓ W`. But such a
disk is a meridian disk of `b_{k+1}`, so it meets `ω_c = K × {c}` (`K = ⋂ b_n`) in a Cantor set of points. This
violates (3) ("no disk meets any ω of Wh in more than one point"). In Theorem 8.1 Step 2 that failure would make
`α₁(d)` a non-cell and the Step-2 fibres non-disjoint ((4)). The sub-induction (I)/(II) re-levels θ on the components
of `θ⁻¹(X_{q+k+2})` to distinct nearby `C.S.⁻` values. Its uniform limit is injective on the limit set Γ; flatness
of the limit graph is already covered generically by `isFlatTwoCell_heightLift_truncDisk` (`0cc63da3`).

## Precise finding about a naive self-similar 3D tower (needs a root decision)

Take `b_{n+1} = Φ(b_n)`, with `Φ = tubeChart` on `T₂ = Angle × closedBall 0 2`.
- Arcs have source speed ±4: `ΘI(s) = 4s - 3π + 3/4` on `(sW4, sW1)` and `ΘIII(s) = 9π - 3/4 - 4s` on `(sW2, sW3)`.
- Hatched disk A is the meridian disk at source angle `cA = 3π/2 - 3/16 ≈ 4.5249`.
- A meridian disk at a non-hook ambient angle θ meets `Φ(T₂)` in exactly two cross-section disks (arc
  cross-sections lie in `{θ = const}`). Their source angles are
  `f_I(θ) = (θ + 3π - 3/4 + 2πm)/4 ∈ (sW4, sW1)` and `f_III(θ) = (9π - 3/4 - θ - 2πm)/4 ∈ (sW2, sW3)`.
  In the next frame those become the ambient angles.
- The range of `f_III` contains both hook angles `±15/128` (mod 2π).
- Exact orbit-tree simulation (all 2^q branches, depth ≤ 14): the minimum distance to `±15/128` is
  `0.0078` from `cA` and `0.0010` from `cB`, below the hook extent (≈ 1/128 plus the tube radius).

So with the same chart at every stage, some deep meridian slices hit hook regions. There the cross-sections are not in
constant-angle planes, and the "two meridian disks" description fails. Freedman's sub-induction needs only finitely
many compact components with shrinking diameters, but proving that near hook tips needs hook-slice geometry.

Options for root:
- (i) Per-stage source rotation `Φ ∘ rot α`, with α chosen so that the attractor of the rotated `{f_I, f_III}` avoids
  the hook arcs. Avoidance must happen in coarse gaps, since the gaps at depth n have length ≈ ½·(1/4)^(n-1)·π/2.
- (ii) Accept hook slices and prove the finitely-many-compact-components statement there.
- (iii) Root's own definition of the genuine product-radial descendant stages.

I will not choose among these silently.

## Stage-independent inputs I am starting now (my existing scopes; no overlap known)

- **A. Re-leveling lemma** (new `research/git_claude/shrinking/WhiteheadSpanningDiskReLevel.lean`).
  - Input: θ continuous and constant `= c` on an open `U`; finitely many pairwise disjoint compact `K_i ⊆ U`; values `v_i`.
  - Output: a continuous θ' with `θ' = v_i` on `K_i`, `θ' = θ` outside a neighbourhood of `⋃ K_i` inside `U`, and
    `|θ' - θ| ≤ max_i |v_i - c|`.
  - Plus the limit lemma: summable re-levelings give a continuous uniform limit, injective on the nested limit set
    once the chosen values separate by more than the remaining tail.
- **B. Density of exit levels** (`whitehead_cantor_exit/WhiteheadCantorExitDense.lean`, extending the CL-WHITEHEAD-CANTOR-EXIT
  directory; root may redirect).
  - Every `x ∈ cantorSet` has infinitely many distinct quarter points (exit levels) within any `δ`. These are the
    distinct nearby `C.S.⁻` values `v^j` of p. 408.

The assembly (C) waits for root's choice of descendant stages.
