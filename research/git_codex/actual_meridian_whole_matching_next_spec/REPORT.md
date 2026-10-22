# N4d successor: actual full marked tube germ and measured normal frame

Documentation-only bounded successor specification. No proof source changed, no Lean build or model launched. Existing author N4c proof is `c6ba72716d6e90ec30fd9715d0bfadfb5b6b58d1`, report `f6f096daf2c80ad1efbfa214a4f1a124eb64ba9d`, frozen target `a45302ce3753253d65554575851303ad7d06e2ab`; author GateStr-001 reports ALL128/std3. This note does not repeat its mathematical audit.

## Immediate dispatch decision

Continue the SAME Claude W11 author with **N4d.1: actual attaching-tube germ, exact inverse, and original normal-frame derivative**. N4c straightens only the attaching SPHERE. It deliberately does not identify the nonzero ORIGINAL attaching normal parameter with the belt-sphere chart coordinate. Closing that first real gap requires the genuine 4D transition and its derivative, rather than a second statement of the sphere graph.

The next result must preserve the existing smooth structure and SAME original N3 witnesses. It must output the actual GL(2,R) normal block; it must not assume this block is the identity, positive, null-homotopic, or already matched. Whole old fixed-radius matching is still not a consequence. There is a constructive bounded proof from the existing two native tube diffeomorphisms, N4b local inverse, and N4c isotopy; no further geometric success premise is needed.

## Fixed original data and exact consumer

Keep the original `A₀,F,c₂,c₃,G,p₂,hk2,p₃,hk3,η₂,η₃`, actual crossings `C₂,C₃`, actual level

```
s := c₂ + (handleRadius (indexTwoChart F p₂ hk2))^2 / 2
X := FullLevel U g s
```

with `bandLevelChartedSpace R₃ A₀.smooth s hs`. Retain SAME `H₂,L,B₃,Θ₂,Θ₃` from `twoCriticalMarkedCompositionTarget_holds`. Let

```
r₂ := handleRadius (indexTwoChart F p₂ hk2)
r₃ := (9/8) * handleRadius (indexThreeChart F p₃ hk3)
κ₂ := sqrt (3*C₂.scales.b/4)
κ₃ := handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s
T₂ := actualIndexTwoBeltTubeDiffeomorph ...
Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os
σ m := (Ts (0,m)).val
```

`Ts` is the actual N4a tube at CUT height `c₃-C₃.scales.cut.δ`, transported DOWN by SAME `B₃`; it is not `bandAttachingTube` at the old fixed chart height. N4a proves `κ₃<r₃`.

Use exactly the existing local meeting `β y₀=σ m₀` and `MeetTransverseAt β σ y₀ m₀ h₀`. GLOBAL singleton N5 is neither assumed nor supplied for this first leaf. Obtain and retain N4c's `R,ξ,a,b,Ψ,Q` from its generic producer, together with all its output laws. The convenience raw N4c theorem drops some generic graph/chart data and only exports the N3 zero-normal readout. Therefore the new original-data proof must reuse the underlying N3/N4a/generic N4c construction and retain its fields; do not call convenience existentials independently and identify their newly chosen `Ts` or `Ψ`.

For `n∈R.target`, put `m(n):=(R.symm n).val`. The desired full ORIGINAL-parameter equation, for ALL small `n,z`, is

```
(H₂ (L.symm ⟨C₃.scales.cut.allCellMap
    ⟨.inl p₃, (Θ₃.symm (m(n), ⟨z,hzκ₃⟩)).val⟩, hLower⟩)).val
  = (Ts (⟨z,hzr₃⟩,m(n))).val.val.
```

This is N3's full incoming marking, already available from N4a, including its subtype membership. It is not a statement about the FINAL upper-cut image under `Φ`.

## Proposed precise finite output contract (author freezes Lean binders)

These are proposed obligations, not new established Lean declarations. No wrapper record may replace the displayed actual formulas.

Define the native belt-coordinate patch using the existing `ActualSupportedMeridianStraightening.patch`:

```
c : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ,E2×E2) X (E2×E2) ∞
c x = ((T₂.symm x).1.val, ξ ((T₂.symm x).2))
c.symm (N,Y) = (T₂ (N,ξ.symm Y)).val
```

All subtypes and chart memberships must be actual output proofs. Define on the actual open domain

```
A(n,z) := (Ts (⟨z,_⟩,m(n))).val
N(n,z) := (T₂.symm ⟨A(n,z),_⟩).1.val
Y(n,z) := ξ ((T₂.symm ⟨A(n,z),_⟩).2)
q(n) := ξ (meridianGraph O₂ T₂ σ hσ R n)
```

Produce positive `a₁,δ,ε` and

```
Γ : PartialDiffeomorph 𝓘(ℝ,E2×E2) 𝓘(ℝ,E2×E2) (E2×E2) (E2×E2) ∞
```

such that:

1. `a₁<a`, `a₁<κ₂`, `0<δ<κ₃`, `δ<r₃`; closedBall 0 a₁ × closedBall 0 δ is contained in Γ.source, with all literal incoming and belt coordinates defined. A positive closed target product (or closed Euclidean ball) of radius ε is contained in Γ.target. A may also be required to lie in the original chart domain and the exact N4c tracking region; these containments are PROVED by continuity and shrinking OUTPUT radii.
2. On Γ.source, Γ is the actual composite `c ∘ Ψ 1 ∘ A`, with source restricted exactly enough for every component. It is built from partial diffeomorphisms, not assumed invertible.
3. On the chosen closed source product, for every `t∈[0,1]`,

```
c (Ψ t (A(n,z))) = (N(n,z), Y(n,z) - t • q(N(n,z))).
Γ(n,z) = (N(n,z),Y(n,z)-q(N(n,z))).
Γ(n,0) = (n,0).
```

Produce the source memberships needed to apply c. The bound `‖N(n,z)‖≤a` and `‖Y(n,z)-q(N(n,z))‖≤b` is established by continuity near `(0,0)`; this applies the ALREADY EXPORTED exact N4c tracking law. There is no need to expose the private `hconj2` local proof variable.
4. Exact inverse: for `w∈Γ.target`, set `x=(Ψ 1).symm(c.symm w)` and `(z,m)=Ts.symm ⟨x,hxOs⟩`. Prove that `m` belongs to `normalDomain O₂ σ hσ`, lies in R.source, and

```
Γ.symm w = (R ⟨m,hm⟩, z.val).
A(Γ.symm w) = (Ψ 1).symm (c.symm w).
```

Both inverse identities, on source and target, must be retained. This recovers the literal original normal coordinate z, not an arbitrary normal parameter.
5. Measure the actual normal frame. For `‖n‖<a₁`, put `D(n)=fderiv ℝ Γ (n,0)` and define continuous-linear maps

```
A₁(n) := fst.comp (D(n).comp inr)
B(n)  := snd.comp (D(n).comp inr).
```

Prove `D(n)` invertible and, for ALL `u,v:E2`,

```
D(n)(u,v) = (u + A₁(n)v, B(n)v).
```

The horizontal identities come by differentiating `Γ(n,0)=(n,0)` on an OPEN disk. Produce `B(n).IsInvertible`, or `Blin(n):E2≃L[ℝ]E2` with `(Blin(n):E2→L[ℝ]E2)=B(n)`, plus smoothness/continuity of the actual block over the open disk. One explicit inverse is the lower-right block of `fderiv ℝ Γ.symm (n,0)`; verify both identities instead of assuming a basis identification.
6. Retain the sign: `det(B(n))≠0`, and optionally prove `det(B(n))*det(B(0))>0` throughout the connected disk. Do NOT assert either determinant positive, B=id, or an old prescribed normal framing already extended. The entire map Γ fixes the horizontal core, but its normal 2×2 derivative can still have either orientation.
7. Original consumer: substitute the full N3 readout above and output for every small original `(m(n),z)`

```
Ψ 1 (Ts(z,m(n))) = (T₂(Γ(n,z).1, ξ.symm Γ(n,z).2)).val
```

with exact reverse formula and both original markings retained. `Θ₂` is not modified by silently relabeling the belt chart; when a belt point lies in the original outgoing full face, use the existing N1 `Θ₂` equation with its actual `(normal,sphere)` coordinates.

This closes a genuine normal-parameter producer: full 4D inverse and a native measured GL₂ normal frame. It does not close the full N4d matching theorem.

## Constructive API reuse, no duplicate graph or tube reconstruction

- `ActualSupportedMeridianStraightening.patch0`, `patch` (`Straightening.lean:75,82`), `patch_apply` (:100), `patch_symm_apply` (:108), `mem_patch_source` (:115), `patch_source_sub` (:125), `patch_target` (:135) already construct the exact native belt chart and bridge product/self model instances.
- `supportedStraighteningTarget_holds` (:193) supplies graph, chart, full exact tracking law and smooth inverse; use it once with the SAME original Ts. `supportedStraighteningRawTarget_holds` (:452) is the actual reconstruction pattern but only exports zero-normal N3 readout.
- `ActualMeridianLocalNormalForm.cutLevelTubeTarget_holds` (`CutTube.lean:360`) supplies the native original Ts and inverse; `cutTubeRawTarget_holds` (:417) preserves full incoming Θ₃ normal parameters. `twoCriticalMarkedCompositionTarget_holds` (`Composition.lean:49`) carries the full N3 witness package and both original markings.
- `DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal`, `restrict`, `prod` (DG `Topology/Manifold/PartialDiffeomorph.lean:31,45,57`), together with `PartialDiffeomorph.trans`, suffice to build A as an actual native partial diffeomorphism: swap `(n,z)` to `(z,n)`, apply the normal-ball inclusion inverse and `R.symm`, include the actual open normal-domain sphere, apply Ts, and include Os into X. Compose with `Ψ 1` and c. Restrict the actual domains; do not claim partial maps globally smooth.
- The first derivative inverse can be obtained from the actual local diffeomorphism via Mathlib `IsLocalDiffeomorphAt.isInvertible_mfderiv` (`Mathlib/Geometry/Manifold/LocalDiffeomorph.lean:441`), or directly differentiate both local inverse identities in Euclidean coordinates. `Diffeomorph.isInvertible_mfderiv` (:455) applies after conversion to open-domain diffeomorphisms. DG `PartialDiffeomorph.toOpensDiffeo` in `PartialDiffeomorph/Opens.lean` provides that conversion. Do not apply the global Diffeomorph theorem directly to a PartialDiffeomorph without the open restriction.
- `ContDiff`/`ContMDiff` smooth derivative APIs and finite-dimensional block linear algebra handle B. No new Riemannian metric, global orientation, Whitney disk or framing-zero hypothesis is needed for THIS measured-frame result.

## Exact later whole-matching obstruction and next independent leaf

An arbitrary transverse local meeting does not exclude other intersections elsewhere, nor control the given κ₂ and κ₃. Even GLOBAL geometric singleton only gives small OUTPUT radii: an embedded sphere can return close to the belt away from the unique zero intersection, while a chosen fat normal tube can overlap far from that point. N4c's support and local chart do not cover those old radii.

The next global geometric leaf can be stated with the honest explicit N5 assumption

```
∀ y m, β y = σ m → y=y₀ ∧ m=m₀
```

in addition to the real transverse meeting. From compactness of BOTH actual core S²s and injectivity of their tubes, prove output positive shrinking radii so every intersection of the two *complete shrunken tubes* lies in the one original marked patch. A precise useful intermediate form, for prescribed open parameter neighborhoods V₂∋y₀ and V₃∋m₀, is:

```
∃ e₂ e₃>0, e₂<r₂ ∧ e₃<r₃ ∧
  ∀ (n₂:NormalBall r₂) y (n₃:NormalBall r₃) m,
    ‖n₂.val‖≤e₂ → ‖n₃.val‖≤e₃ →
    (T₂(n₂,y)).val = (Ts(n₃,m)).val → y∈V₂ ∧ m∈V₃.
```

Finite-dimensional compact closed normal disks and compact S²s, mapped continuously to Hausdorff X, supply this uniform separation. A compactness/closed-intersection proof needs no metric on X and produces the radii rather than assuming them. This is conditional on N5, not a producer of N5; it protects only the selected two tubes, not other original cells. It may be dispatched as a successor after the measured-frame packet, with no new model.

Remaining producer chain:

| Leaf | Honest status / consumer |
|---|---|
| N4c local supported sphere straightening | Author proved c6ba72716; local transverse premise explicit |
| N4d.1 full actual tube transition + GL₂ normal block | Immediate proposed bounded task above; not yet proved |
| N4d.2 whole shrunken selected-tube isolation | Actual compactness geometry under explicit GLOBAL N5; old radii not preserved |
| N4d.3 relative normal-framing comparison and selected-handle reparametrization | Must convert measured B and actual nonlinear Γ into permitted full handle parameter changes; extension over the original handles and all boundary marks is not supplied by local B invertibility |
| N4d.4 actual collar reinsertion / other cells | Extend correction from X through original W band, match N3 Φ, and protect every other original cell; N3 includes all cells, not a two-cell-only space |
| N5 global singleton | Still requires actual Whitney/DET / handle-slide producer; local transversality or algebraic ±1 is insufficient |
| N6 cancellation and proper product | Still needs whole marked reference-pair identification, actual cancellation, iteration/local finiteness/end control |

No assertion that global smooth framing positivity alone substitutes for the prescribed Whitney boundary integer. No source-radius decrease is silently applied to the old N3 handles: every new radius remains an output until an explicit original-handle shrinking/reparametrization producer carries all old Θ marks.

## Acceptance for the immediate task

Freeze and compile the raw target, prove the native transition and inverse on actual output products, prove its block derivative from actual original marks, compile the expanded original N3 full-normal consumer, and run the established owned std3/private/generated/safety gate. Keep old frozen modules unchanged. Author compiled results may feed subsequent development; full N4d/N5/N6 remain separately open.
