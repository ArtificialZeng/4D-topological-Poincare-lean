# Lashof local ambient section → full cubical Theorem C

Scope: an exact source-to-consumer construction, plus the actual finite parameter-pasting proof. It is not a proof that the full TheoremCOpenEuclideanInput has already been assembled in Lean. Existing frozen bodies are not modified.

## Primary source and exact target

Read the complete root `FiniteSourceChange.lean` and `LocalAmbientExtension.lean`, the complete `LashofHandleContract.lean`, the original Aarhus 1970 Chapter 5 text pp.318–321, and the actual scans of printed pp.320–321. Source PDF: `research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.pdf`; PDF page = printed page−281. The source section is *The Isotopy Extension Theorem*. The p.319 Proposition is the local section normalized at inclusion, with one common compact support; its corollary gives agreement on a common open neighborhood, rather than only on C. Pp.320–321 use finite interval pasting and induction on parameter dimension. OCR formula order is not authoritative; the scan and direct evaluation determine the composition below.

The exact next endpoint is the following (the RegularFamily adapter in the existing contract then makes this imply `LashofHandleContract.TheoremCOpenEuclideanInput`):

```lean
-- Proposed NEXT theorem; not declared as an axiom or as a proved theorem.
theorem exists_cube_interval_ambient_extension
    (k : ℕ) (Ω : TopologicalSpace.Opens Poincare4D.Euclidean4)
    (C : Set Ω) (hC : IsCompact C)
    (U : TopologicalSpace.Opens Ω) (hCU : C ⊆ U)
    (h : C((LashofHandleContract.Cube k × unitInterval) × U, Ω))
    (hinj : ∀ p, Function.Injective (fun x : U => h (p,x)))
    (hzero : ∀ x : U, h ((0,0),x) = x.val) :
    ∃ G : ((LashofHandleContract.Cube k × unitInterval) × Ω) ≃ₜ
        ((LashofHandleContract.Cube k × unitInterval) × Ω),
      (∀ z, (G z).1 = z.1) ∧
      (∀ x : Ω, (G ((0,0),x)).2 = x) ∧
      (∃ K : Set Ω, IsCompact K ∧
        ∀ p x, x ∉ K → (G (p,x)).2 = x) ∧
      ∃ (V : TopologicalSpace.Opens Ω) (hCV : C ⊆ V) (hVU : V ≤ U),
        ∀ p (x : V), (G (p,x.val)).2 = h (p,⟨x.val,hVU x.property⟩)
```

This has exactly the original parameter cube×interval, only zero-VERTEX normalization, the same Ω/U/C/h, one compact support and one agreement neighborhood. Fiberwise injection is enough; the existing contract's injective total supplies it. No extra extension, global homeomorphism, openness, or final common-domain certificate is input.

## Published construction, with the actual missing normalization made explicit

Use right-to-left function composition throughout.

1. **One time parameter.** For each s, the actual embedding h_s identifies U with the open image h_s(U), via actual IoD and its inverse. Apply the inclusion local section to `h_t ∘ h_s⁻¹` on this image for t near s. It produces an actual transition A_s(t), with A_s(s)=id, and
   `A_s(t)(h_s(x)) = h_t(x)` for x in one open N_s containing C. It does NOT assume h_s itself extends to an ambient homeomorphism. This is the exact interpretation of p.320's temporary identification of U with h_s(U). SolMax's recentered local-extension producer supplies this bridge; an arbitrary embedding is never globally extended merely by naming it.
2. **Finite interval subdivision.** The actual time neighborhoods J_s cover I. Use native `exists_monotone_Icc_subset_open_cover_unitInterval` (Mathlib/Topology/UnitInterval.lean:485), not a new subdivision theorem. It gives monotone cuts, eventually equal to1, with each closed consecutive interval contained in a selected J_s. Choose a finite final index. Duplicate cuts are allowed. Restrict the selected local family to each compact interval; reparametrize it to all I by continuous clamping to that interval if needed. Only these finitely many selected local families are used.
3. **Initial piece.** If its local reference time is r rather than0, replace its ambient family by A_r(t)∘A_r(0)⁻¹. Since A_r(0)(h_r(x))=h_0(x)=x on the common source neighborhood, the new family extends h_t on the ORIGINAL source and is globally id at0. This avoids silently requiring the subdivision's first cover tag to be0.
4. **The real seam operation.** If L is the ambient family already constructed up to s, and R is the next local family, set
   `G_t=L_t` for t≤s and `G_t=R_t ∘ R_s⁻¹ ∘ L_s` for t≥s.
   At s the ENTIRE ambient maps agree. If L_s(j₀(y))=R_s(j₁(y))=h_s(y), then R_s⁻¹L_s(j₀(y))=j₁(y), and therefore the new branch maps j₀(y) to h_t(y). The reference j₁ may be the nontrivial embedding h_r, and may depend on all other cube parameters. This is not a spurious assumed image equality. The printed p.321 order must not be copied using Lean's ordinary right-to-left convention; the reverse product generally gives the wrong extension.
5. **Only finite source shrinkage.** After the finite family has been selected, intersect its finitely many actual open N_i (and any initial compact-enlargement/source domain). The intersection is open and contains C. On this ONE source, the seam equality in step4 is exact, hence no new image-containment shrinkage is needed at each correction. The proof in the new file fixes an arbitrary source Y once and for all and never shrinks it during its finite recursion. Supports form a finite union of the selected common compact supports: every factor and inverse fixes the complement of that union. The union stays compact and inside Ω.
6. **Additional cube parameters.** Suppose the lower-dimensional theorem has been proved. For h(q,s), q∈I^k, first apply the one-parameter theorem to the actual BASE PATH s↦h(0,s). Let B_s be its ambient extension, normalized at0, agreeing on one common N_B for all s. Replace h by `h̃(q,s)=B_s⁻¹∘h(q,s)` on N_B. Then h̃(0,s)=incl on the ENTIRE selected source for EVERY s. This step is necessary: h(0,s) need not be inclusion, and induction cannot be applied to the unnormalized slices.
7. **Slice induction and tube.** For each fixed s, apply the lower-dimensional theorem to q↦h̃(q,s), obtaining F_s(q), with F_s(0)=id, a common compact support and a common agreement neighborhood N_s. On a smaller common neighborhood define `e_s(q,t)=F_s(q)⁻¹ h̃(q,t)`. It equals inclusion for ALL q at t=s. Joint continuity into the compact-open embedding space, plus compactness of I^k, gives an actual time neighborhood J_s on which every e_s(q,t) lies in the inclusion local section's open domain. Apply that section to obtain L_s(q,t), and put R_s(q,t)=F_s(q)∘L_s(q,t). These are actual local ambient extensions of h̃. Both factors are id when q=0. No partition of the spatial parameter into separate unglued choices is made.
8. Apply steps2–5 uniformly in q to these finitely many R_s. The new finite theorem proves both joint forward/inverse continuity, all-time q=0 identity, compact support and common-germ agreement. Finally restore `G(q,t)=B_t∘G̃(q,t)`. It extends the ORIGINAL h and is id at the single vertex (0,0); it is not falsely claimed id on the entire face q=0. The extra support is just the one compact support of B.

This is the published finite-pasting/parameter-induction proof with the origin normalization and composition convention supplied explicitly, not a new route or an arbitrary filling assumption. Finite parameter induction has finitely many levels; at each level only a finite family of spatial neighborhoods is intersected. There is no infinite shrinking domain.

## Proven Lean contribution in this directory

`FiniteParameterPasting.lean` constructs `correctedRight`, `paste`, `pasteTotal`, and an arbitrary finite recursion `finitePaste`/`finiteTotal`. Its agreement theorem `finitePaste_agrees_all` consumes actual local reference formulas on the native monotone closed subdivision (final cut=1); references `j_i(p,y)` can vary with the piece and other parameters. It proves literal agreement on the whole original source for the entire parameter cylinder. Joint forward and inverse continuity, initial-vertex normalization, stronger normalized-slice identity, compactness of `finiteSupport` and pointwise fixed complement are all proved. No total-family homeomorphism/continuity/inverse/support conclusion is assumed for the pasted family.

This is the direct finite algebra/topology consumer of the actual local sections, not a theorem that assumes the desired entire Theorem C. It does not yet instantiate the local neighborhoods from h or perform the outer cube-dimension induction. Root owns base-slice normalization/restore; another assigned producer owns recentering; supported owns restriction from an E-homeomorphism supported inside Ω to an Ω-homeomorphism. They are not supplied as unproved fields in this file.

Native finite-cover usage is already exemplified in Mathlib.Topology.Homotopy.Lifting.lean:53–60 and219–232. That lifting theorem concerns local homeomorphisms/covering maps and is NOT falsely used as an isotopy-extension theorem. Only its finite-subdivision pattern is reusable. Arbitrary topological cube parameters are handled by the actual parametric openness and compact-open tube, not by asserting the cube boundaryless.

## Nonempty actual examples and exact scope

The Lean theorem `pasted_translations_move_zero` computes an actual nonconstant two-piece homeomorphism family: L_t(x)=x+t, R_t(x)=x+2t, seam1/2, whose pasted time1 sends0 to3/2. This detects the correct order and a nontrivial seam correction. Translations are NOT claimed compactly supported.

A genuine nonconstant compactly supported example for the final C contract is available analytically: Ω=R4, U=ball0(2), C=closedBall0(1/2). Let ψ:[0,∞)→[0,1] be continuous, equal1 on[0,1] and0 on[3,∞). Rotate the first two coordinates of x through angle a(q,t)ψ(‖x‖), leaving the other two fixed, with a continuous scalar a vanishing at(0,0), e.g. (sum q_i+t)/(k+1). Norm is preserved, so the inverse rotates through the opposite angle using the SAME radius; the forward and inverse are jointly continuous and fixed outside closedBall0(3). Restriction to U is an actual injective regular family and gives a nontrivial original family satisfying exactly the vertex hypothesis. This analytic example is not misreported as a separately formalized Lean instance; the compiled nonconstant witness here is the translation-pasting calculation.

The original Poincare, open immersion theorem, C-to-handle-B construction and full Theorem C remain unclaimed by this bounded deliverable.

## Implementation audit note

The first fresh all-owned attempt compiled the whole mathematical source but rejected compiler-generated `finiteSupport._unsafe_rec` from equation-style recursive definitions. Its exact source, runner, freeze and complete evidence are preserved under `attempts/generated-recursion-001/`. The two recursive definitions were expressed instead using explicit native `Nat.rec`, with exactly the same zero/successor equations and mathematical proofs. No unsafe declaration was simply omitted from the final census and no safety check was relaxed. Final all-owned evidence must include every resulting generated declaration.
