# DS task: finite supported radial patches in the standard port rooms

**SPEC_READY; no new Lean theorem compiled here.** This task is independent of C4's active lens-room proof. It consumes root's actual `TwoRadiusBoundary` witness and constructs one ambient complex homeomorphism with exact formulas on all standard closed port disks. No desired finite extension, isotopy, successful disk map, or quotient equivalence is an input. Suggested new exclusive proof scope: `actual_finite_radial_patch`.

The bounded API check found an exact **single-disk** producer, not an already-specialized finite radial producer. DG `Homeomorph.extendById` and its four public laws supply the actual continuous extension. Only the finite disjoint composition and explicit standard-center consumer remain. Do not rebuild a flow, an isotopy, finite point transport, or a smoothing theorem.

## Exact inputs already proved by root

Import `TwoRadiusBoundary`. Its namespace is `Poincare4D.TwoRadiusRadial`; the actual theorem `exists_original_plumbing_radial_with_boundary (r a) (hr : 0<r) (hra : r/2<a)` returns ONE `ψ : ℂ ≃ₜ ℂ` with

```
ψ 0 = 0,
ψ '' closedBall 0 a = closedBall 0 (1/4),
ψ '' closedBall 0 (r/2) = closedBall 0 (1/8),
ψ (star z) = star (ψ z),
‖z‖ ≤ r/2 → ψ z = ((1/8)/(r/2)) • z,
‖z‖ = a → ψ z = ((1/4)/a) • z.
```

The last equation is now genuinely in the same returned witness, unlike the earlier weaker public target. `twoRadiusBoundaryTarget_holds` is also available for general positive ordered source and target radii. Root reported an actual successful compile; this spec inspected the exact source and did not repeat its gate. No arbitrary map preserving two disks may be substituted for this pointwise boundary information.

Write `A=GlobalSelfPlumbing.portRadius=1/4`, `B=normalRadius=1/8`, `c_l=FiniteKinkPorts.center l`, `R=FiniteKinkPorts.outerRadius n`. Labels are exactly `FiniteKinkPorts.Label n = Fin n × Bool`; preserve them. Set

```
U_n = ⋃ l : Label n, ball (c_l) A,
K_n = ⋃ l : Label n, closedBall (c_l) A.
```

`center_separation` proves distance at least 2 for distinct labels, so these closed disks are pairwise disjoint. `norm_center_le`, `outerRadius_pos`, and the explicit constants put K_n strictly inside the outer open disk, including n=0. These are existing theorems, not raw geometric-success inputs.

## Frozen core target and exact unconditional raw consumer

First freeze a small core target with the genuine ψ input. The displayed signature is a template requiring target elaboration before proof; no declaration below has been compiled by this audit. Open `Set`, `Function`, `Metric`, `Poincare4D.GlobalSelfPlumbing`, and `Poincare4D.FiniteKinkPorts`, qualifying ambiguous names.

```lean
∀ (n : ℕ) (a : ℝ), 0 < a →
  ∀ (ψ : ℂ ≃ₜ ℂ),
  ψ 0 = 0 →
  ψ '' Metric.closedBall 0 a =
    Metric.closedBall 0 GlobalSelfPlumbing.portRadius →
  (∀ z : ℂ, ‖z‖ = a →
    ψ z = (GlobalSelfPlumbing.portRadius / a) • z) →
  ∃ H : ℂ ≃ₜ ℂ,
    (∀ (l : FiniteKinkPorts.Label n) (v : ℂ),
      ‖v‖ ≤ GlobalSelfPlumbing.portRadius →
      H (FiniteKinkPorts.center l + v) =
        FiniteKinkPorts.center l +
          ψ ((a / GlobalSelfPlumbing.portRadius) • v)) ∧
    (∀ (l : FiniteKinkPorts.Label n) (v : ℂ),
      ‖v‖ ≤ GlobalSelfPlumbing.portRadius →
      H.symm (FiniteKinkPorts.center l + v) =
        FiniteKinkPorts.center l +
          (GlobalSelfPlumbing.portRadius / a) • ψ.symm v) ∧
    Set.EqOn H id
      (⋃ l : FiniteKinkPorts.Label n,
        Metric.ball (FiniteKinkPorts.center l) GlobalSelfPlumbing.portRadius)ᶜ ∧
    Set.EqOn H.symm id
      (⋃ l : FiniteKinkPorts.Label n,
        Metric.ball (FiniteKinkPorts.center l) GlobalSelfPlumbing.portRadius)ᶜ ∧
    (∀ l : FiniteKinkPorts.Label n,
      H '' Metric.closedBall (FiniteKinkPorts.center l)
        GlobalSelfPlumbing.portRadius =
        Metric.closedBall (FiniteKinkPorts.center l)
          GlobalSelfPlumbing.portRadius) ∧
    IsCompact (⋃ l : FiniteKinkPorts.Label n,
      Metric.closedBall (FiniteKinkPorts.center l) GlobalSelfPlumbing.portRadius) ∧
    (⋃ l : FiniteKinkPorts.Label n,
      Metric.closedBall (FiniteKinkPorts.center l) GlobalSelfPlumbing.portRadius)
      ⊆ Metric.ball 0 (FiniteKinkPorts.outerRadius n)
```

The two inner-radius/conjugation properties are not needed by this minimal extension core. **Do retain them in the actual raw consumer** rather than dropping the radial witness and choosing a different ψ:

```
∀ n r a, 0<r → r/2<a →
  ∃ ψ H : ℂ ≃ₜ ℂ,
    [all SIX actual ψ conclusions displayed above] ∧
    [all actual H conclusions in the frozen core] ∧
    EqOn H id (FiniteKinkPorts.outsideBase n) ∧
    EqOn H.symm id (FiniteKinkPorts.outsideBase n) ∧
    EqOn H id (sphere 0 R) ∧ EqOn H.symm id (sphere 0 R) ∧
    H '' closedBall 0 R = closedBall 0 R.
```

In the raw file expand the brackets as literal propositions, or use a transparent OUTPUT-only record with exactly those fields. This final raw producer internally calls `exists_original_plumbing_radial_with_boundary` and then the proved finite extension core. It accepts no successful ψ, H, chart correction, or finite-pair map as raw input. Empty labels must give the literal identity H (prefer a separately checked `n=0` consumer), with K_n=∅. Positivity of a follows from `0<r` and `r/2<a`.

## Actual construction and finite invariant

Define the genuine plane homeomorphism

```
k(v) = ψ((a/A) • v),
k⁻¹(v) = (A/a) • ψ⁻¹(v).
```

Its closed A-disk image is itself. If ‖v‖=A, then ‖(a/A)•v‖=a, so the actual outer-sphere formula gives k(v)=v. Restrict k to a homeomorphism of the closed disk and apply

- `Homeomorph.extendById`, `ClosedExtension.lean:61`;
- `extendById_apply_of_mem`, line72;
- `extendById_eqOn_compl_interior`, line80;
- `extendById_image_self`, line89.

The ordinary `interior_closedBall` and `frontier_closedBall` laws apply since A>0. This already constructs BOTH continuous directions; do not assume continuity of an ad hoc piecewise function. Alternatively `Homeomorph.exists_pasting_of_image_eq` at `ClosedPasting.lean:14` directly pastes the plane homeomorphism k with `Homeomorph.refl ℂ` on the closed A-ball. Either is sufficient; do not prove both as separate milestones.

Translate the one disk extension to center c_l by the literal formula

```
H_l(z)=c_l + extension(z-c_l).
```

Conjugation order matters: subtract center, apply extension, add center. It is not translation of the output alone. Each H_l preserves its closed disk and fixes the complement of its OPEN disk, including the entire rim. Its inverse has the corresponding properties. By disjointness it fixes every other closed port disk pointwise.

Use a `Finset` induction, not a new success record. For each finite s of labels keep one H_s with:

1. the exact k formula on every closed disk whose label lies in s;
2. identity on the complement of the union of OPEN disks indexed by s;
3. every closed port disk, whether processed or not, maps to itself.

For insertion i use `H_s.trans H_i`, whose value is H_i(H_s z). On an old disk j, H_s z stays in that disk, where H_i is identity; on the new disk i, H_s was identity. This proves the full map equation, not only the center equation. The inverse laws can be derived from those equations and image preservation using injectivity, or tracked in the same induction. The inverse is `(H_s.trans H_i).symm = H_i.symm.trans H_s.symm`; preserve this order.

DG `FiniteDiskReplacement.lean:43–86` gives a compact finite-disjoint induction pattern, but its actual theorem is a smoothing theorem requiring an already-supplied map and charts. It does **not** provide the present exact prescribed radial extension and should not be imported as if it did. Existing `RoundTransportGerms.Supported.trans` is for smooth diffeomorphisms; ψ is only a homeomorphism, so reusing that record would silently add unsupported smoothness. The simple homeomorphism induction above is the necessary small adapter.

K_n is an actual compact support carrier for H and H⁻¹ because they are identity outside U_n⊆K_n. If desired, derive `tsupport (fun z => H z-z) ⊆ K_n` using closedness of K_n; an extra topological-support definition is unnecessary for the raw target. Both maps fix the standard outsideBase pointwise because outsideBase is literally the outer closed disk minus U_n. Thus the whole outer circle and retained outer band are fixed, and H restricts to a self-homeomorphism of the same outer closed disk. Do not claim a global smooth map or an ambient isotopy: neither is needed here.

## Exact consumer for the current gluing chain

For `χ(z)=ψ(star z)` and every original offset ‖u‖≤a, the SAME witness H satisfies

```
H (c_l + (A/a) • star u) = c_l + χ(u).
```

This is a direct scalar cancellation from the full closed-room formula. Include it as an expanded consumer; it does not depend on C4's proof. For every w in the WHOLE original closed normal disk of radius r/2, the product formula is

```
(H.prodCongr χ) (c_l+(A/a)•star u, w) = (c_l+χ(u), χ(w)).
```

Here χ is the actual homeomorphism obtained by composing complex conjugation with ψ, not merely a function. It retains zero, both closed-disk images, and conjugation commutation. Hence it is admissible as CLI1's radial input in both plumbing coordinates. All parameters on both rims are included.

Once C4 supplies `h(p_l+u)=c_l+(A/a)•star u`, root may postcompose h with the restriction of H to the standard outer disk, obtaining `hψ(p_l+u)=c_l+χ(u)` while retaining the whole original outer boundary map. No desired h is an input to this DS raw producer; this paragraph is the later composition consumer only.

A useful scope reduction for root: H is identity on the ENTIRE standard outsideBase. Therefore the outside restriction itself need not be changed by this patch. Its trace compatibility already follows from ψ's outer-sphere formula; the patch is needed when exporting a single whole source-disk map with the nonlinear radial formula on every full room. Do not count it as an independently required geometric surgery or a change to the outside map.

This packet proves no local plumbing quotient (CLI1 owns it), lens-room producer (C4 owns it), full adjunction equivalence (root consumer), corrected Casson attaching-mark identity, framing-zero result, shrinking, DET, or cancellation.

## Acceptance

Freeze the core and unconditional raw consumer before proof; prove exact source-bound consumers on the full disks and rim, including n=0. Use the official scoped compiler and ordinary all-owned standard3/private/generated safety checks, preserving failures. Reuse existing supplier objects and named receipts; no whole-bank rebuild is justified. This spec performed only source reads and wrote these two documentation files.
