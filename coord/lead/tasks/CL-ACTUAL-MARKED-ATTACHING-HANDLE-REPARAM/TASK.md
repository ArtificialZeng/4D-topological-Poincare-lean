Current explicitly authorized successor. Start in the existing author session; no additional permission wait.

Owner worktree: /Users/zeng/Lean4D-worktrees/claude-q
Exclusive NEW scope: research/git_claude/actual_marked_attaching_handle_reparam
Sealed specification: 56d9b343bee1fddad1420a27741c3f21804aa918
Read specification source/environment only from /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_annular_pair_next_spec; preserve it read-only.

# Actual nonlinear attaching-handle reparametrization

Implement in a NEW exclusive Claude-Q scope `research/git_claude/actual_marked_attaching_handle_reparam/`. Do not change the sealed annular, correction, germ, radius, collar, or reference-model packets. No additional models, no UI, no push. Reuse the accepted official 4.35 environment, bounded 240-second/5-GiB individual builds, source-bound receipts, and standard-three-axiom/all-owned private/generated safety gate. Preserve failed attempts.

## Exact frozen contract

Copy `source/AttachingHandleReparamTarget.lean` unchanged into the new scope. Its official `AttachingHandleReparamTarget-001` build exited 0 with zero warnings. Prove both:

- `Poincare4D.ActualAttachingHandleReparam.attachingHandleReparamTarget`;
- `Poincare4D.ActualAttachingHandleReparam.actualCorrectionHandleReparamTarget`.

These are OPEN proof obligations, not theorems already proved by this specification. The second target is mandatory: derive the local conditions from the SAME actual `germLaws` and `correctionLaws` witnesses and the existing overlap radii. No desired global homeomorphism, isotopy, orientation, normalized pair, or cancellation is a premise.

The output is a homeomorphism `F : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2)` preserving the second coordinate, fixing the whole zero-normal sphere, supported in a compact subset of the actual chart domain times `E2`, together with `E : StandardHandle 3 2 ≃ₜ StandardHandle 3 2`. `E` preserves the normal disk coordinate, fixes the entire core and cocore pointwise, and extends `F` on the ENTIRE attaching region, including its normal rim. The exact old-radius law is

```
F ((R.symm ((e₂ / κ₂) • N)).val, z)
  = ((R.symm (H.symm ((e₂ / κ₂) • N, (e₃ / κ₃) • z)).1).val, z)
```

for every `‖N‖ ≤ κ₂`, `‖z‖ ≤ κ₃`. This is the nonlinear sphere coordinate occurring in the accepted annular comparison. Do not replace it by the identity or a radial rescaling.

## Concrete proof route

1. Extract the local hypotheses from `CorrectionTarget.correctionLaws` and `GermTarget.germLaws`. On the closed η-box, `H.symm` lands in the closed ρ-box; `ρ < a₁`; its second coordinate is unchanged; its first coordinate lies in `R.target`. For `z=0`, write `H.symm (N,0)=(n,0)`. The genuine equation `Γ(n,0)=(n,0)` at `‖n‖≤ρ<a₁`, together with `H(n,0)=(Γ(n,0).1,0)` and the actual inverse law, gives `n=N`. This proves the required zero-fibre identity, rather than assuming it in the original-data adapter.

2. Build an explicit time-preserving local partial diffeomorphism on `ℝ × (E2 × E2)`:

```
φ(t,N,z) = (t, (H.symm (N,t • z)).1, z).
φ⁻¹(t,n,z) = (t, (H (n,t • z)).1, z).
```

Use a genuine open source/target restricted to the η-box and the corresponding inverse image; verify both inverse laws, smoothness, and time-zero identity. There is no division by time. Take `K = closedBall 0 e₂ ×ˢ closedBall 0 e₃`, time `[0,1]`, and `O = R.target ×ˢ univ`. The strict inequalities `e₂,e₃<η` and the actual H image laws supply the whole compact track. Do not replace track containment by endpoint containment.

3. Apply the ALREADY COMPILED `PartialDiffeomorph.exists_contDiff_compact_isotopy_eqOn_fibers_preserving_linear_map`, with `L = ContinuousLinearMap.snd ℝ E2 E2` and fixed set `A = univ ×ˢ {0}`. Its actual source is the `CompactLocalIsotopy.lean` overlay listed in `PROVENANCE.json`, theorem line 12. This supplies a global Euclidean isotopy preserving z, fixing z=0, with compact support inside the actual chart. Transfer to `CellBoundary 3 × E2` through `R.symm`, the open inclusion of `D`, and identity on z using the existing `PartialDiffeomorph.exists_isotopy_extension_of_isCompact`. Existing usage: `actual_supported_meridian_straightening/source/Straightening.lean:294` and `:311`. Conjugate the normal parameter by the positive factor `e₃/κ₃` so the resulting `F` has the literal OLD physical z law above.

4. Extend each sphere map radially over `ClosedCell 3`, jointly in `w : ClosedCell 2`, by the Alexander/cone formula: centre maps to centre; for nonzero x, apply the sphere map at physical normal parameter `κ₃ • w.val` to `x/‖x‖`, then multiply by `‖x‖`. Build the inverse using `F.symm`. Prove joint continuity at x=0 from preservation of the radial norm; no smoothness at the cone centre is claimed. Prove all frozen core/cocore/full-attaching-region equations.

5. Supply an exact consumer on the SAME witnesses of `annularComparisonTarget_holds` / `annularComparisonRawTarget_holds`. Apply the second target without rechoosing R, H, e₂, or e₃. Reparametrize the incoming source by F. For all old closed z,N and all sphere m,y, the annular equivalence becomes

```
A 1 (Ts(z, (F(m,z)).1)) = T₂(N,y)
  ↔ y = ξ.symm (normalBlock Γ 0 ((e₃/κ₃) • z))
      ∧ m = (R.symm ((e₂/κ₂) • N)).val.
```

Use `F`'s genuine injectivity and second-coordinate law for both directions. Then use `E`'s attaching-region law and the exact original `IncomingParameter` equations to identify this as reparametrization of the WHOLE original index-three handle, including nonzero normal markings. Do not replace the original cell by a new selected handle without this adapter. A generic leaf alone is useful partial progress, but does not close this original-data consumer.

## Boundaries that must stay explicit

- N5 (the global singleton intersection of the two zero spheres) is still a premise of the upstream annular branch. Do not claim to produce it.
- The signed belt-side map remains `z ↦ ξ.symm (B₀ ((e₃/κ₃) • z))`, with the actual invertible `B₀ = normalBlock Γ 0` of EITHER determinant sign. This task preserves z; it does not normalize B₀ or assert its sign positive.
- This is a source reparametrization extending over one whole handle, not a new ambient isotopy of W or the marked reference pair equivalence. Existing A/Hc and all original marks remain the ambient suppliers.
- The annular support includes BOTH tube radial regions. It fixes remote other cells only when their relevant images are proved disjoint from that support. No such avoidance is added silently.
- Full M3/N6 still requires the signed belt-side disk normalization and a literal relative adjunction/reference-pair transfer with lower boundary, vertical side, other-cell data and both original Θ marks. Do not claim cancellation, DET, or the full theorem.

Return exact targets proved, expanded original consumer status, all-owned gate counts/warnings, source/object/receipt pins, and remaining leaves. If the cone extension or original adapter remains open, report that precise leaf; do not replace it by a successful-extension certificate input.
