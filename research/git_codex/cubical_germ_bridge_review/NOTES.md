# CX-101 bounded germ-to-sample consumer review

Read-only review of the current Codex worktree, 2026-10-18. This note proposes precise consumers; it contains no new proved/compiled theorem and no Git operation. The canonical `CubicalIndexOneHandleInput` remains the unweakened target. CX-001 supplies the actual normalized sample result in its source, with the prerequisite/peer limitations in its handoff; this note does not upgrade its acceptance status.

The reviewer previously authored retained-J/initial-patch/two-stage prerequisites. This is an independent check of the present contract and consumer domains, not a new nonauthor certification of those earlier proofs.

## 1. Primary text and existing statements

Primary local source: [Lashof Aarhus text](/Users/zeng/Lean4D-worktrees/codex/research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt).

| Printed page / local text lines | Actual use |
|---|---|
| pp.310–311, 874–943 | Nearby regular maps factor through a fixed immersion; the compact-source corollary produces an injective local isotopy after restricting parameters and source. This is not a global inverse for the immersion. |
| p.312, 948–961 | Theorem C extends an actual isotopy; unnormalized agreement is `G ∘ h₀`, not an arbitrary embedding's global extension. Canonical C is now proved. |
| pp.313–314, 976–1040 | Handle/front-face reduction, local parameter factorization, sufficiently small parameter cubes, and previously prescribed incoming faces. The union of incoming faces must actually be identified with a front disk. |
| pp.315–316, 1044–1099 | Good-position data and the adjusted ambient-family gluing formula preserve the prescribed front and the attaching germ. |
| pp.316–317, 1100–1139 | The sample construction uses a larger spatial neighborhood, then actual J and q. A normalization to these domains must be supplied; it is not implied by a pointwise boundary equality. |

Current source anchors:

- [RegularFamily / AgreeNear / original Input](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/Lashof/LashofHandleContract.lean:27).
- [Canonical C producer](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/Lashof/TheoremC.lean:19).
- [CX-001 normalized sample](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/normalized_handle_extension/NormalizedHandleExtension.lean:32).
- [Accepted local regular ambient factorization](/Users/zeng/Lean4D-worktrees/codex/research/terminal_codex_wave_20261018/parametric_compactification/resume-017/LocalRegularAmbientFactorization.lean:33), [its root receipt](/Users/zeng/Lean4D-worktrees/codex/research/parallel_codex/local_regular_ambient_factorization_review/root-acceptance.json).
- [CX-101 exact contract](/Users/zeng/Lean4D-worktrees/codex/coord/tasks/CX-101.md).

`RegularFamily P M Q` asserts that `(p,x) ↦ (p,g(p,x))` is an actual local homeomorphism. `AgreeNear` gives one physical open A, containing the **whole** attaching set, with A⊆both original sources and literal equality for all front parameters. In particular, unpacking the original premise supplies

```text
A : Opens E4,
attaching ⊆ A,  A ≤ expanded,  A ≤ U,
∀ q (x:A), f(q,x) = g((q,0),x).
```

The actual subtype embeddings in these formulas are essential. The mere extra condition `outerAttaching ⊆ U` does not give `closure D₂ ⊆ U`, nor a fixed-width attaching collar in A.

## 2. What the accepted factorization gives—and where

For the SAME open source Ω⊆E4, original `G : RegularFamily P Ω E4`, p₀:P and compact C⊆Ω, the accepted theorem produces:

```text
V : Opens P, hp₀ : p₀∈V,
R : V → (Ω ≃ₜ Ω), joint forward AND inverse continuity,
R(⟨p₀,hp₀⟩)=id, one compact common support S⊆Ω,
N : Opens E4, C⊆N⊆Ω,
∀ v:V, x:N, G(p₀,R_v x)=G(v.val,x).
```

Neither G nor its p₀ fiber is required globally injective. The relation holds on N, not automatically on all Ω. One cannot apply this theorem on original U and silently regard `R_v : U≃ₜU` as a homeomorphism of the model `collar`; invariance of that smaller set was not proved. Nor can one set W=N and assert the fixed `closure D₂⊆W`.

The old theorem itself is already accepted. Re-proving it, extracting only its continuous h, or redoing CX-001's time concatenation is not the next missing mathematical producer.

## 3. Correct spatial entry and a fixed compact source

Root has assigned the actual spatial producer to geometry_replacement. Its relevant output from the extracted A is an ambient homeomorphism e:E4≃ₜE4 with

```text
e '' handleCore = handleCore,
∀ x∈attaching, e x=x,
e '' expanded ⊆ expanded,
e '' collar ⊆ A.
```

The inclusion for expanded is sufficient; equality `e '' expanded = expanded` is unnecessary and can obstruct a simple compression. The homeomorphism and all four controls are outputs to be proved, not new inputs to the final `CubicalIndexOneHandleInput` theorem. This review does not implement or duplicate that geometry.

Use a fixed precompact model source, independent of parameters and of G:

```lean
-- Proposed local auxiliary definition, not a compiled declaration in this note.
def W₀ : TopologicalSpace.Opens Euclidean4 :=
  ⟨{x | (9/16 : ℝ) < |x 0| ∧ |x 0| < 15/8 ∧
          ‖LashofHandleContract.transverse x‖ < 7/4}, by ...⟩
```

Its elementary numeric obligations are:

```text
W₀ ≤ collar,
IsCompact (closure (W₀:Set E4)),
closure (W₀:Set E4) ⊆ collar,
closure (D₂:Set E4) ⊆ W₀.
```

The last inclusion uses `5/8 ≤ |x₀| ≤ 7/4` and transverse norm≤3/2 on closure D₂. Thus **choose C=closure W₀**, not merely attaching and not merely closure D₂: we need factorization on the WHOLE W₀, including all M₁∩W₀. Since `W₀⊆C⊆N`, that whole-source equality follows from the actual factorization conclusion. The tight lower/upper numerical margins also keep C inside the model collar.

## 4. Exact normalization data the transport bridge should produce

Let P be Hausdorff (the actual cube-product qualifies), and pull original g back spatially:

```text
ιe : collar → U,          ιe(x)=⟨e(x.val), e(collar)⊆A⊆U⟩,
G : RegularFamily P collar E4,
G.eval(p,x)=g.eval(p,ιe(x)).
```

**Prove G's total regularity.** The spatial map ιe is a genuine open embedding/local homeomorphism, because it is a restriction of the actual ambient homeomorphism e and lands in the original open U. Compose `g.regular` with the actual product local homeomorphism `idP × ιe`. Joint continuity or pointwise regularity alone is insufficient. Existing `localHomeomorph_prodMap` can provide the product step; this is source precomposition, whereas existing `postcompose` changes the target.

Apply accepted factorization to **this G on model collar**, p₀ and C=closure W₀. It gives V,R,N as in §2, now with Ω literally `collar`.

For any actual parameter map

```text
a : C(Cube k × I, V),  (a(0,0)).val=p₀,
```

produce the following CX-001 inputs by formulas, rather than accepting them as certificates:

```text
τ : collar → E4,  τ(x)=G.eval(p₀,x),
IsLocalHomeomorph τ,
h : C((Cube k × I) × W₀,E4),
h(u,x)=(R(a u)(⟨x.val,W₀≤collar⟩)).val,
∀ u, Injective (fun x:W₀ => h(u,x)),
∀ u x:W₀, h(u,x)∈collar,
∀ x:W₀, h((0,0),x)=x.val,
∀ u x:W₀,
  τ(⟨h(u,x),hland(u,x)⟩)=G.eval((a u).val,⟨x.val,W₀≤collar⟩).
```

- τ is an actual fiber local homeomorphism via the already proved `IsLocalHomeomorph.fiber_of_prod G.regular p₀`; do not assume τ injective.
- Continuity and injectivity of h come from the genuine R family. Its values lie in collar because R is a WHOLE-collar homeomorphism, not a source branch whose image control was omitted.
- Literal zero-vertex normalization follows from `a(0,0)=p₀` and Rₚ₀=id. It is **not** whole-front inclusion.
- For the last equation, put x into the actual N using `W₀⊆closure W₀⊆N`. The equation is not being extrapolated from a smaller attaching germ.

For a supplied actual front family `f_a : RegularFamily (Cube k) expanded E4` which agrees with `g∘a_front` on the same A, pull it back to

```text
f_e : RegularFamily (Cube k) M₁ E4,
f_e.eval(q,x)=f_a.eval(q,⟨e(x.val),e(M₁)⊆expanded⟩).
```

Again prove total regularity by actual spatial source precomposition. On every x∈M₁∩W₀,

```text
f_e(q,x) = f_a(q,e x) = g((a(q,0)).val,e x)
         = G((a(q,0)).val,x) = τ(h((q,0),x)).
```

The middle equality is available because **e(collar)⊆A**, and W₀≤collar. This proves the precise whole-overlap premise of CX-001; no desired factorization is appended to the final goal.

## 5. The new useful consumer signature

The following is a proposed precise Lean target shape, **not elaborated in this review**. All names on the right refer to existing data; the parameter map into V is the genuinely small-cell hypothesis. A is the witness extracted from original `AgreeNear` (or the current finite-assembly invariant).

```lean
theorem exists_parameter_local_germ_handle_extension
    {P : Type*} [TopologicalSpace P] [T2Space P]
    (k : ℕ) (U A : TopologicalSpace.Opens Euclidean4)
    (hUE : (U : Set Euclidean4) ⊆ expanded)
    (houter : outerAttaching ⊆ U)
    (hA : attaching ⊆ A) (hAE : A ≤ expanded) (hAU : A ≤ U)
    (g : RegularFamily P U Euclidean4) (p₀ : P) :
    ∃ V : TopologicalSpace.Opens P, ∃ hp₀ : p₀ ∈ V,
      ∀ (a : C(Cube k × unitInterval, V)),
        (a (0,0)).val = p₀ →
        ∀ (f_a : RegularFamily (Cube k) expanded Euclidean4),
          (∀ q (x : A),
            f_a.eval (q, ⟨x.val,hAE x.property⟩) =
              g.eval ((a (q,0)).val, ⟨x.val,hAU x.property⟩)) →
          ∃ (N : TopologicalSpace.Opens Euclidean4)
            (_hcore : handleCore ⊆ N)
            (hNE : (N : Set Euclidean4) ⊆ expanded)
            (F : RegularFamily (Cube k × unitInterval) N Euclidean4),
            (∀ q (x : N), F.eval ((q,0),x) =
              f_a.eval (q,⟨x.val,hNE x.property⟩)) ∧
            AgreeNear attaching F.eval
              (g.along ⟨fun u => (a u).val,
                continuous_subtype_val.comp a.continuous⟩)
```

Construction: produce e; use §4 and CX-001; let physical N be the open image e(M₁); transport the resulting family through the inverse source homeomorphism. `e '' handleCore=handleCore` gives WHOLE-core containment. The CX-001 common attaching neighborhood maps to one physical common open neighborhood because e fixes attaching pointwise; its image lies in original U. All front equalities transport to original `f_a` on WHOLE physical N. The regular total map is a composition with a genuine inverse source homeomorphism, not merely a reinterpreted continuous family.

This consumer is useful beyond CX-001: it takes actual unnormalized g and genuine front germ, and produces the local original-space extension. It does not take τ,h,whole-overlap,desired F,or regularity as extra final premises. Its only staged premise is the current actual front family plus its proven common-A agreement, exactly the invariant a finite parameter assembly must supply.

## 6. Do not silently replace the original front

For the initial layer of the ORIGINAL target, P=`Cube m×I` and the original front family is f:`RegularFamily (Cube m) expanded E4`. To derive the §4 `f_a` from it, one needs an actual continuous b:`Cube k→Cube m` with

```text
(a(q,0)).val = (b q,0)  for every q.
```

Then `f_a=f.reparam b`; arbitrary continuous parameter base change retains genuine total regularity by existing `ParameterBaseChange.reparam`. Its current acceptance/provenance must still be tracked separately. The original `AgreeNear` witness gives precisely the required equality on A.

If a later cell's incoming face is at original time>0 or is a union of previously treated faces, the displayed front identity need not hold. It is invalid to continue using original f there. The current incoming family must be constructed from the previous actual extensions, with total regularity, exact whole-face equalities, and a common attaching germ. The union-of-incoming-faces/front-disk homeomorphism and compatible finite assembly on pp.313–314 remain real obligations (the contract's GAP-KAN).

The neighborhood V above can depend on A and g. A finite assembly can shrink its common germ after a stage; one cannot assert that a cover/subdivision selected before that shrink automatically remains adequate. A controlled invariant or a proven compatible finite construction is still needed. This note supplies a correct **parameter-local** next consumer, not a proof of the full `CubicalIndexOneHandleInput`, full B, S2, or Poincaré.

## Read snapshot hashes

The complete cited contract, C endpoint, CX-001 source, factorization body, CX-101 contract and relevant primary text were read. No new Lean gate was run here. Frozen sources were not edited.

- `stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/Lashof/LashofHandleContract.lean`: `abc8751dd332d9ec9586713d84cd4364f3c7a476952672e42a8ed0e13aa38258`.
- `stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/Lashof/TheoremC.lean`: `4c90928bd45325a0f3575fe3c54c4ec6f39069269cfb3207323e24249c7a89a4`.
- `research/git_codex/normalized_handle_extension/NormalizedHandleExtension.lean`: `eb4b2ad71d3dda85d061ae8673f80d21ab1fd99dcf25ce67031b914ed6934b54`.
- `research/terminal_codex_wave_20261018/parametric_compactification/resume-017/LocalRegularAmbientFactorization.lean`: `9f5b30025bb371866e84b8ab4d029fb692ede6584cd96e609f97e4e4a54b12d1`.
- `coord/tasks/CX-101.md`: `d4a3dc44d4067d91730a740b78215e00ba47c81797ad50cc8e29d22986936519`.
- `research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`: `f3e37c2640501ac0d03814e5c5d5ed99c42d36879883ebd2f5ee3966cd47c1b5`.
