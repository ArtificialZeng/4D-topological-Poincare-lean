# Compact-parameter time extension: bounded consumer review

2026-10-18. Read-only mathematical/API review; no new Lean theorem, compilation, Git operation,
Claude operation, or modification of frozen source. This is a Codex internal review, not reciprocal
Claude acceptance. Some reused ambient-restriction tools were originally written by this reviewer.

**Decision:** a genuinely uniform short-time factorization over the **entire compact parameter P**
can be constructed from the accepted nearby-factorization and near-inclusion operator. It requires
neither a single distinguished p₀ nor a boundaryless-manifold structure on P. However, finite
iteration of that source-reparametrization step does **not** by itself prove the original
`CubicalIndexOneHandleInput`. It imposes an image invariant absent from the original contract;
compactness of time does not supply the missing continuation/space-control invariant. This does
not establish that every time-only proof is impossible. It identifies precisely what the proposed
shortcut does and does not discharge.

## 1. Exact existing target and source

The target is the unchanged definition at
`stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/Lashof/LashofHandleContract.lean:206`.
Its inputs are original regular total families

```text
f : RegularFamily (Cube k) expanded E4,
g : RegularFamily (Cube k × I) U E4,
U ⊆ expanded, outerAttaching ⊆ U,
AgreeNear attaching f.eval (g.along (front k)).
```

It asks for a regular F on some actual open N containing the entire handleCore, its whole t=0
slice equal to original f, and one common open attaching germ equal to original g for all parameters.
It does not ask F to be a source reparametrization of original f, or g to remain in f's original image.

Primary source read: Lashof, Aarhus, printed pp.310–317, local text
`research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`:

| Printed page; text lines | Relevant precise scope |
|---|---|
| 310–311; 874–943 | Near a fixed immersion and a compact source, construct the nearby inverse branch and restrict it to an actual isotopy; the chosen base map need not be globally injective. |
| 312; 948–966 | Theorem C extends an actual isotopy, with agreement `G_t ∘ h₀ = h_t` near the compact set and compact support. It is not an ambient extension theorem for arbitrary immersions. |
| 313–314; 977–1040 | The published reduction selects small parameter cubes and deals with previously prescribed incoming faces. That is the paper's proof of its reduction, not a consequence of time compactness alone. |
| 315–316; 1044–1099 | The good-position formula uses a fixed local immersion τ and ambient maps, with a real overlap-avoidance condition. |
| 316–317; 1100–1139 | The J/q construction produces good position. The vertical displacement explicitly uses p<n, at 1120–1126. |

The current `cubical_germ_bridge_review/NOTES.md` correctly marks its earlier producer as
parameter-local and its common-source/finite assembly as unresolved. The following whole-P
construction improves the first point, but does not erase the second.

## 2. Uniform local factorization over P is actually derivable

Let P be compact Hausdorff, A an actual Euclidean open source, C⊆A compact, s∈I, and
`g : RegularFamily (P × I) A E4`. The following is a precise **proposed, unelaborated** Lean signature:

```lean
theorem exists_uniform_slice_source_factorization
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (A : TopologicalSpace.Opens Euclidean4)
    (g : RegularFamily (P × unitInterval) A Euclidean4)
    (s : unitInterval) (C : Set Euclidean4)
    (hC : IsCompact C) (hCA : C ⊆ A) :
    ∃ V : TopologicalSpace.Opens unitInterval, ∃ hs : s ∈ V,
      ∃ T : Set Euclidean4, IsCompact T ∧ T ⊆ A ∧
      ∃ R : P × V → A ≃ₜ A,
        Continuous (fun z : (P × V) × A => R z.1 z.2) ∧
        Continuous (fun z : (P × V) × A => (R z.1).symm z.2) ∧
        (∀ p, R (p,⟨s,hs⟩) = Homeomorph.refl A) ∧
        (∀ q (x : A), x.val ∉ T →
          R q x = x ∧ (R q).symm x = x) ∧
        ∃ N : TopologicalSpace.Opens Euclidean4,
          C ⊆ N ∧ ∃ hNA : N ≤ A,
          ∀ p (t : V) (x : N),
            g.eval ((p,s),R (p,t) ⟨x.val,hNA x.property⟩) =
              g.eval ((p,t.val),⟨x.val,hNA x.property⟩)
```

Here C can be the literal attaching set. There is no global injectivity, properness, chosen lift,
ambient extension of g_s, parameter chart, or desired R among the hypotheses. The common compact
T is produced, independent of p and t, inside the actual original A.

The construction is not an application of the old p₀-local theorem followed by an unjustified
finite choice of its incompatible inverses. Its exact substitutions are:

1. Regard **M=P×A as the source**, **N=P×E4 as the target**, and **I alone as the nearby parameter**.
   Put

   ```text
   L_s(p,x) = (p,g((p,s),x)),
   G(t,(p,x)) = (p,g((p,t),x)),
   K = univ_P × {x:A | x.val∈C}.
   ```

   K is compact. `L_s` is a genuine local homeomorphism by actual parameter pullback/atTime,
   not a claim that a mere jointly continuous family is regular. G's regular total map is original
   g.regular conjugated by product-order homeomorphisms. P's corners cause no problem: neither
   `NearbyRegularImmersion` nor the compact local-injectivity theorem assumes M is a manifold.

2. Apply canonical
   `NearbyImmersionFactorization.exists_nearby_regular_factorization` at time s, with this M,N,K.
   Its output is a branch `H(t,(p,x)) : P×A` on V×L, where L is open around K, equal to (p,x) at s.
   From `L_s(H(t,(p,x))) = G(t,(p,x))`, the **first projection proves** H's P-coordinate equals p.
   This is actual preservation of P, not an additional fibrewise inverse hypothesis.

3. The generalized tube lemma for `univ_P × C` selects a single physical open W containing C
   with P×W⊆L. Restrict H to V×P×W. Its second coordinate is jointly continuous, takes values in A,
   and is injective on each spatial fibre by the output total open embedding. All its (p,s)
   embeddings are the **same literal inclusion**, even though g((p,s),·) varies with p.

4. Apply the **one actual near-inclusion operator**
   `EdwardsKirbyLocalAmbientExtension.exists_local_ambient_extension_in_open` with ambient A,
   source W and compact C. The map `(p,t) ↦ H(t,(p,·)).snd` into its compact-open embedding space
   is continuous because W is locally compact. It equals the inclusion for every p at s.
   A second compact-P tube argument puts every p and sufficiently near time into the operator's
   one open neighbourhood of inclusion. Extract the fibres of that same operator. This constructs
   R with both joint continuities, all-p normalization and its actual compact support T⊆W⊆A.
   On the operator's actual common agreement neighbourhood the branch equation gives the displayed
   factorization. Both inverse fixing and normalization come from the actual homeomorphisms.

This is a sharp compact-source consumer of pp.310–312. Merely setting P to the cube and invoking
`LocalRegularAmbientFactorization` at one (p₀,s) does not prove it. Conversely there is no need to
re-prove the underlying compact diagonal inverse theorem or impose local Euclidean charts on P.

## 3. The strongest immediate local handle consequence

For original `f : RegularFamily P expanded E4`, `g : RegularFamily (P×I) U E4` and any s, suppose
the **actual input front** f agrees with g_s on a common physical open A around attaching. Restrict
g to A and use §2 with C=attaching. Since A⊆expanded, T is a closed ambient carrier inside A.
`OpenSubsetHomeomorph.identityExtension` extends each R by identity to expanded, with both joint
continuities. Denote that actual total homeomorphism family by Rbar. Then

```text
F((p,t),x) := f(p,Rbar(p,t)(x))
```

is regular by composition of its actual total source homeomorphism with
`addParameter (T := V) f`. It has F((p,s),x)=f(p,x) for **all x:expanded and all p**, and agrees
with g on the actual common N⊆A produced in §2. No fixed τ, reference p₀, J/q or face pasting is
needed for this local step. The precise output is

```text
∃ V open in I, hs:s∈V,
  ∃ F : RegularFamily (P×V) expanded E4,
    (∀p,x, F((p,⟨s,hs⟩),x)=f(p,x)) ∧
    ∃N open, attaching⊆N, N⊆expanded, N⊆U,
      ∀p,t:V,x:N, F((p,t),x)=g((p,t.val),x).
```

The input agreement is an actual stage invariant, not a wanted F/extension certificate. This
signature would discharge a uniform local time step from genuine original data. It is still a
local theorem, not the original all-time contract.

## 4. Why finite time does not automatically finish the target

There are two different errors to avoid.

**The cover depends on the evolving front.** Section 2 gives V_s after choosing a fixed compact
source and source open A. Section 3 must choose A inside the agreement germ of the current front
with g_s. After one step only a new smaller N is guaranteed. A future local interval chosen for
the previous A is not automatically valid for this new front. Consequently a sequence of local
continuations is not yet an open cover of the entire I with all its needed data chosen in advance;
compactness cannot be used to assert a finite terminating subdivision. Passing to closures or
calling the finite intersection open does not repair this quantifier issue.

**The produced maps are source reparametrizations.** A finite sequence of the literal step in §3
remains `F_t = f_initial ∘ Rtotal_t` on expanded, for source homeomorphisms Rtotal_t. For each p its
entire image is therefore `range(f_initial,p)`. The original Cubical input has no such image bound.
Restricting the eventual source to a smaller N only changes equality of images to containment in
that initial image; it does not remove the obstruction at the retained attaching point.
This is an actual restriction of the method, not a suspected defect of Lashof's theorem.

For a concrete admissible check, let f be the inclusion of expanded and let g on collar be the
restriction of the translations `x ↦ x + 4t·e₀`, independent of p. At t=0 they agree on collar;
the families are genuinely total regular, U=collar has every required source containment, and
the original desired extension is simply that same translation on expanded. But its attaching
point `(1,0,0,0)` reaches `(5,0,0,0)`, outside expanded. No global source homeomorphism of expanded
(or collar) followed by the original inclusion can give that value. This supplies a nonempty
**positive example of the original target** while showing that the proposed finite composition
invariant is too strong. It is not a counterexample to the original theorem and is not new Lean code.

The same issue is visible in exact existing APIs:

- `TimeCoverAssembly.exists_family_of_open_cover` assumes actual ambient **homeomorphisms** A_i
  with `A_i(t)(j_i(x)) = prescribed(t,x)` on the chosen common source. The source-factorization
  equation here instead reads `g_s(A_i(t)(x))=g_t(x)`. There is no common ambient target map to
  cancel. The seam formula `R(t) ∘ R(s)⁻¹ ∘ L(s)` in `FiniteParameterPasting` cannot invert or
  cancel a noninjective regular g_s. Setting j_i=g_s changes its codomain to E4 whereas A_i acts
  on the source collar; the types do not match.
- `UniformLocalTimeExtension.exists_uniform_local_time_extension` already assumes each spatial
  fibre is injective **and** an actual ambient extension B_p of the whole base-time slice near
  C. Raw regular g supplies neither. Its relative-support variant does not remove these inputs.
- The normalized CX-001 sample and `GoodPositionGluing` use a fixed τ, whereas the whole-P slice
  gives τ_p=g((p,s),·). Regular parameter-dependent postcomposition can be proved on total spaces,
  but changing that interface alone does not supply the global spatial continuation invariant.

## 5. Route choice and exact remaining producer

For the recorded front-face contract, a whole-P time construction would indeed avoid subdividing
P and the associated incoming-face bookkeeping: there are no other prescribed faces in that
particular Lean input. The current argument does **not** yet supply that construction. The cornered
topology of P is not its obstruction; neither is lack of a globally normalized p₀.

The next genuinely stronger producer, if pursuing this route, must be a **continuable uniform
handle local operator**: for a time cover selected from the same original g and fixed spatial
model, extend every actual incoming whole-P front satisfying a specified physical collar invariant,
and prove that the outgoing front satisfies the **same invariant needed by the next interval**.
It must allow image changes, not only precomposition of the original f, and derive its collar and
support controls from the actual J/q/good-position geometry. A desired continuation, prechosen
compatible cover, or global factorization is not an admissible new hypothesis of CX-101.

In the present library this remains an actual new proof obligation. The already available
J/q/sample construction is the relevant geometric supplier (printed pp.315–317); it must be
adapted to the varying regular slice τ_p and supplied with a proved stable collar invariant before
claiming finite **time-only** assembly. No such producer was found in the exact sources listed
below. Thus §2–3 is an executable positive consumer, but the safer present route decision is:
**do not replace GAP-KAN with “compact time finishes it.”** Either prove this stronger spatial
continuation operator, or retain the paper's controlled finite parameter-cell assembly. Full B,
S2, and the original Poincaré target remain open in this review.

## Read scope and verification status

Complete relevant bodies read: canonical LashofHandleContract, NearbyRegularImmersion,
CompactLocalHomeomorph, LocalAmbientExtensionInOpen, OpenSubsetIdentityExtension, TheoremC,
UniformLocalTimeExtension, TimeCoverAssembly and FiniteParameterPasting; research
RegularFamilyOperations, ParameterBaseChange, LocalRegularAmbientFactorization,
UniformLocalTimeRelativeSupport, GoodPositionGluing, SeamGoodPosition, TwoStageHandleExtension,
NormalizedHandleExtension; the current NOTES, CX-101/CX-101-SPATIAL contracts and primary pp.310–317.
The source-hash manifest records this actual read snapshot. This review reuses earlier accepted
proof statements and records a mathematical derivation; it runs no Lean/#check and adds no proved
declaration, axiom audit or new acceptance claim.
