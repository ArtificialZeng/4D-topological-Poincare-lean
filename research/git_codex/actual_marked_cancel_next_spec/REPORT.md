# N4d.3: relative marked normal-germ correction and whole small-tube overlap

**READY FOR ROOT TO READ; NOT DISPATCHED.** This is a source-bound proposed proof contract, not a proved theorem or a new acceptance of N4d.1. No Lean build, model call, author edit, or whole-bank scan was made. The earliest useful next producer is an actual supported correction of the nonlinear normal germ, followed by an exact overlap formula for both entire **output-shrunken** tubes. It does not identify the original full marked handles.

N4d.1 is now sealed: target `98363ff76`, proof `3114e6a68`, final report `ad7b2768c`. The literal final target/proof/gate bytes match GermTarget-001, Germ-001 and GateGerm-001 (all exit 0; Gate ALL175, zero warnings). N4c is `c6ba72716`/report `f6f096daf`; compact isolation is `a729c10f9`. Selected exact hashes and receipts are in SPEC.json. These are supplier facts, not a repeated semantic audit.

## Exact original objects and the gap

Use ONE existing N4d.1 witness package, retaining its SAME `C₂,C₃,H₂,L,R₃,B₃,Θ₂,Θ₃,Ts,R,ξ,Ψ,c,Γ` and all `straighteningLaws`/`germLaws`. In the actual raw application:

```
s = c₂ + (handleRadius (indexTwoChart F p₂ hk2))^2 / 2
X = FullLevel U g s                 -- SAME bandLevelChartedSpace and actual IsManifold
r₂ = handleRadius (indexTwoChart F p₂ hk2)
r₃ = (9/8) * handleRadius (indexThreeChart F p₃ hk3)
κ₂ = sqrt (3*C₂.scales.b/4)
κ₃ = handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s
T₂ = actualIndexTwoBeltTubeDiffeomorph ... : NormalSphereProduct r₂ ≃ₘ O₂
Ts : NormalSphereProduct r₃ ≃ₘ Os   -- actual cut-height tube, transported by SAME B₃
β(y) = (T₂(0,y)).val
σ(m) = (Ts(0,m)).val
x₀ = β(y₀) = σ(m₀)
m(n) = (R.symm n).val
A(n,z) = (Ts(z,m(n))).val
Γ(n,z) = c(Ψ 1 (A(n,z)))
B₀ = normalBlock Γ 0
```

The existing theorem proves `Γ(n,0)=(n,0)` and the derivative `[[I,A₁(n)],[0,B(n)]]`. It does **not** prove `Γ(n,z).1=n` when z is nonzero. `det B₀` can have either sign. See final GermTarget.lean:120–126, 150–209, 212–230; original raw marks:238–347. Germ.lean:614–774 supplies the SAME witnesses and nonvacuous full incoming-face membership.

A proposed correction `Γ(n,z)↦(n,B₀z)` while preserving the original belt-normal coordinate is generally false: even the linear example `Γ(n,z)=(n+A z,B₀z)` has a nonzero coupling A. The source coordinate change must be retained and inverted explicitly. No requirement `det B₀>0`, B₀=id, or original-normal z=ξ(y) is permitted.

## Constructive correction, with no desired isotopy input

On the ACTUAL open target of Γ near 0 define

```
K(w) = (w.1, B₀ ((Γ.symm w).2))
f(w) = K(w) - w.
```

This formula uses the actual inverse recovering the original normal coordinate, not a chosen frame. The existing measured inverse block gives

```
K(0)=0,   DK(0)=id,   Df(0)=0;
K(n,0)=(n,0) on a genuine neighborhood of 0;
(K(w)).1=w.1.
```

Indeed `DΓ⁻¹(0)=[[I,A₁'(0)],[0,B₀⁻¹]]`, so `DK(0)(u,v)=(u,B₀B₀⁻¹v)=(u,v)`. Thus the correction is tangent to identity regardless of the sign of B₀. No contraction of all GL₂ into its positive component is involved.

The executable analytic leaf is a **relative** small-displacement cutoff: construct a smooth compactly supported g agreeing with f near 0, of Lipschitz constant <1, preserving the constraints `fst g=0` and `g(n,0)=0`. Use the actual cutoff formula `g=ψ•f`, not an existential extension whose stated outputs omit these constraints. Then

```
D_t(w) = w + Real.smoothTransition(t) • g(w)
```

has an actual jointly smooth inverse by the existing small-Lipschitz-displacement theorem. It fixes the WHOLE horizontal plane, preserves fst at all real times, is identity off one compact set, starts at identity, and agrees with K at time 1 near 0. Source and target room memberships must be established by shrinking OUTPUT neighborhoods.

Important norm detail: Lean's ordinary product `E2 × E2` has the product norm, not a declared Euclidean inner-product structure. The cutoff theorem needs a finite-dimensional real inner-product domain. Transfer through an explicit continuous linear equivalence with `EuclideanSpace ℝ (Fin 4)` (or the genuine L² product), carry the horizontal subspace and fst constraints through it, perform the small-displacement construction there, and conjugate the resulting genuine diffeomorphisms back. If instead transferring a Lipschitz estimate back to the product, account for both operator norms. Do not assign an incompatible inner product to the existing product model.

## Exact next raw contract

Freeze a NEW Lean target before proof. Keep the full generic telescope of `markedTubeGermTarget` (GermTarget.lean:212–230): native smooth X with T2, actual O₂,T₂,Os,Ts, positive original normal radii, smooth σ, the actual meeting and local transversality, positive κ₂,κ₃. Retain all existing witnesses and laws in the output. **No Γ, B₀, successful correction, full matching, or framing certificate is an extra raw input.** An internal lemma may consume the already-proved SAME germ package; the raw theorem must obtain it internally once.

For that SAME witness package produce:

1. A genuine native isotopy `J : ℝ → (X ≃ₘ⟮𝓡∂4,𝓡∂4⟯ X)`, joint C∞ forward/inverse, `J 0=id`, and a compact P contained in an actual open room V with

   `x₀∈V ⊆ c.source ∩ (Os:Set X)`.

   Both J and its inverse are identity off P for all real time. The room must additionally be chosen so every point of the compact straightened attaching core `α=Ψ 1 ∘ σ` inside V lies on the horizontal germ. This is derived from the actual embedding of σ, compact S², and Hausdorff X: remove the compact image of the complement of a small R-parameter neighborhood. It is not a global-singleton assumption.

2. `J_t(α(m))=α(m)` for EVERY original m and all t, and the inverse law. It preserves O₂ and its literal first T₂-normal coordinate in both directions, hence preserves each entire normal-radius belt tube and its zero sphere as a SET. It need not fix every point of the belt sphere. Keep that distinction in the raw target. In the original application P⊂Os proves both physical ends fixed. For an optional prescribed open room containing x₀, shrink V inside that room; do not assume a successful supported map.

3. Positive output ρ and η, with `ρ<min a₁ δ`, and actual closed source/target room containments. On `‖n‖≤ρ`, `‖z‖≤ρ`, prove the exact native formula and reverse:

   ```
   J 1 (Ψ 1 (Ts(z,m(n))).val)
      = (T₂(Γ(n,z).1, ξ.symm (B₀ z))).val.
   ```

   Output all normal-ball/chart memberships, including `‖Γ(n,z).1‖<r₂`, `Γ(n,z).1` inside the original κ₂ marking disk, `B₀ z∈ξ.target`, and `‖z‖<r₃,κ₃`. Retain B₀ and its actual inverse, `det B₀≠0`, and the already proved sign product. Do not replace B₀ by a sign-free identity.

4. A real local source reparametrization `H : PartialDiffeomorph I₄ I₄ (E2×E2) (E2×E2) ∞`, built near 0 by

   `H = diag(id,B₀⁻¹) ∘ D₁ ∘ Γ`.

   On H.source require `H(n,z)=(Γ(n,z).1,z)`; its source lies in the original Γ source and relevant R chart. Require the source closed product of radius ρ to be included, a closed target product of radius η included, and the inverse of that target product to lie in the region of the exact endpoint law (shrink ρ/η separately if necessary). Both inverse laws are exported. In particular `(H.symm(N,z)).2=z`: the ORIGINAL normal parameter survives. This construction needs no separately assumed invertibility of `(n,z)↦(Γ₁(n,z),z)`; it follows from the genuine global D₁, constant B₀ equivalence, and Γ, after restricting to the exact-germ room.

5. **Conditional whole selected-tube overlap**, with N5 visibly separate AFTER these local outputs:

   ```
   hUnique : ∀ y m, β y = σ m → y=y₀ ∧ m=m₀
   ```

   Under this premise produce `0<e₂<min r₂ κ₂`, `0<e₃<min r₃ κ₃`, also below η and all actual room bounds, such that for EVERY y,m on the full S²s and all original normal parameters `‖N‖≤e₂`, `‖z‖≤e₃`,

   ```
   (T₂(N,y)).val = J 1 (Ψ 1 (Ts(z,m)).val)
     ↔ y = ξ.symm (B₀ z)
       ∧ m = (R.symm ((H.symm (N,z)).1)).val.
   ```

   All subtype witnesses and source/target memberships must be explicit output proofs. The reverse direction holds for every such (N,z), so the conclusion describes a genuine full small product of overlaps, not only containment or a vacuous implication. The forward direction uses compact isolation ONCE with the already-selected transformed tube `Ts'=(J 1)∘(Ψ 1)∘Ts`. Derive its zero-section uniqueness from hUnique, the belt-set invariance, the fact x₀ is fixed, and injectivity. Choose actual open parameter neighborhoods in ξ.source and the R source/endpoint-law room. Apply `nativeTubeIsolationTarget_holds` directly; do not call a second raw existential and identify its Ts with the first. Shrink further for η and the original κ bounds.

6. An expanded original-data consumer with SAME `H₂,L,Θ₂,Θ₃,B₃` and ALL original N4d.1 mark equations retained. For every small (N,z), set `n=(H.symm(N,z)).1`, `m=(R.symm n).val`. It must output the literal underlying-W equality

   ```
   J₁ Ψ₁ [H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m,z)),hLower⟩)]
       = H₂(cellCopy⟨inl p₂, Θ₂⁻¹(N,ξ.symm(B₀z))⟩).
   ```

   Square brackets mean the actual FullLevel subtype lift, with its level proof, NOT an arbitrary coercion; final equality is after `Subtype.val`. Reuse N4d.1's proved lower-set membership at nonzero z. Derive the outgoing κ₂ membership from e₂. The inverse recovers EXACT m,z. This is the actual consumer toward marked 2/3 comparison.

## Available suppliers and the genuinely missing finite leaf

- N4d.1 `Germ.lean:208` `measuredFrame`, `:348` generic proof, `:635` raw proof. Existing target's inverse blocks are at :192–205; exact inverse at :155–169. No new normal-frame existence argument is needed.
- N4c `Straightening.lean:294,311` already applies the compact local isotopy and native chart extension. Its DG `PartialDiffeomorph.exists_isotopy_extension_of_isCompact` gives conjugation, source preservation, compact inverse-image support and both outside equations. It is already compiled on the W11 path. Use c restricted to V, with proved room containments.
- DG `Analysis/Calculus/Cutoff/SmallGermCutoff.lean:14` proves `exists_small_compact_extension_of_zero_derivative`; proof at :60 defines the cutoff as ψ•f. Its PUBLIC conclusion does not export zero-set/subspace preservation. The next scope must prove the narrowly strengthened relative version from this actual construction, retaining source provenance. It cannot infer those properties from the current existential theorem alone.
- DG `Analysis/Calculus/Interpolation/SmallPerturbation.lean:30` proves `exists_diffeomorphs_of_small_lipschitz_displacement`, including joint smooth inverse. It accepts the actual small displacement, no isotopy-success input.
- Both preceding modules are ACTUALLY COMPILED in `codex-desk/research/git_codex/actual_lens_isotopy_supplier/dependency_objects` (supplier commit `1e4cddf2193d72342739d2a57e0d895b82db840e`). They are absent from W11's current first-resolution path. Import only their precise available dependency view with W11 objects first; preserve the old environment. Do not compile a new broad bank. SPEC.json records selected receipt/source/object bindings.
- DG `Topology/Manifold/FiberPreservingGerm.lean:18` is a useful source pattern but is specifically ℂ preserving its ONE real imaginary coordinate. It is not the required E2×E2 theorem, is not currently compiled on either named path, and is not an exact reusable proof of this leaf. It also fixes only 0 in its stated conclusion, not the whole horizontal plane.
- Compact isolation `IsolationCore.lean:63`, frozen literal type `IsolationTarget.lean:29–41`, is already proved and supplies uniform radii for whole sphere parameters. Reuse; do not reprove compactness or attribute N5 to it.

A bounded author may first seal the genuinely constructed relative cutoff + actual native correction (items 1–4), then close the exact whole-overlap consumer (items 5–6). The original whole-overlap raw target remains frozen and OPEN until done. An unused general diffeomorphism wrapper alone is not an acceptable checkpoint.

## Protection, old radii, and exact remaining obligations

- New J can have support in an arbitrarily small actual neighborhood of x₀ inside c.source∩Os. This fixes physical ends on X. It does NOT prove the earlier Ψ avoided an arbitrary other-cell set; the composite is supported in Q∪P. Fixing another set requires actual disjointness from BOTH supports or a separate support-controlled reconstruction. No successful protection premise is silently added to the raw target.
- J fixes the entire straightened attaching sphere pointwise but generally only preserves the belt sphere as a set. It preserves the literal belt-normal coordinate; sphere coordinates move and are tracked by the original Θ₂ equation. Do not claim original free-face pointwise fixing.
- e₂,e₃ are OUTPUT small radii. The original κ₂,κ₃ may have remote overlaps. Neither N5 nor compactness identifies the entire old fixed-radius marked faces with these restricted ones.
- A homeomorphism of a compact handle fixing its attaching face as a designated boundary component cannot simply send that ENTIRE component onto a proper smaller face. Actual old-handle resizing requires an explicit changed embedding/annular or collar comparison with all old marks, not renaming a smaller normal ball as the old face.
- The result would give a signed, fully nonzero-normal overlap formula, not extension of the permitted source reparametrization across the entire original 3-handle or belt 2-handle. Whole old Θ markings, all-W collar reinsertion, other original cells, and reference handle-pair comparison remain real N4d successors.
- GLOBAL hUnique remains the actual geometric singleton/Whitney/DET obligation. The local transverse premise and det B₀≠0 do not produce it. No global prescribed-frame extension, framing obstruction zero, marked cancellation, proper product or full Freedman theorem is asserted. Human original-Freedman semantic certification: NOT_REVIEWED.

Validation requested for the future task: official 4.35; freeze raw target first; exact and expanded original consumer; own/private/generated std3 and safety; preserve failed attempts; pin the selected supplier sources/objects/receipts; no unchanged-bank rebuild. Root must read this spec before any dispatch.
