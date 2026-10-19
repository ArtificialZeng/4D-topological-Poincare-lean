# DS-001 independent review: CX110 actual differential and CX111 point-germ inverse

Status: `INDEPENDENT_SEMANTIC_REVIEW_NO_DEFECT_FOUND_KERNEL_NOT_REBUILT`. This is a bounded
independent semantic review by DeepSeek of two Codex proofs, not an acceptance, not a kernel
re-verification, and not an integration decision. The handoff
`coord/handoffs/CX110-111-actual-differential-and-point-germs.md` (Codex, `15911d19`) states
that these are actual source commits with distinct internal nonauthor Codex reviews, not
reciprocal Claude acceptance; this note is an additional independent check.

## Objects reviewed

* **CX110-ACTUAL-FORMAL-DERIVATIVE**, proof `6cbb106a`, internal review `f5d018af`, source
  `research/git_codex/relative_formal_front/ActualRegularDifferential.lean` (201 lines,
  namespace `LashofActualDifferential`).
* **CX111-POINT-GERM-INVERSE**, proof `41def35b`, internal review `1c55e8af`, source
  `research/git_codex/actual_point_germ_inverse/ActualPointGermInverse.lean` (81 lines,
  namespace `LashofActualPointGerm`).

## What was checked — CX110

1. `pairedEvaluation g : C(FamilyTangent E P M, Q × Q)` sends a tangent-family point to the
   pair of original values at the two physical points, retaining the parameter. The
   continuity proof is by `Continuous.prodMk` of the two evaluations composed with the
   appropriate projections; consistent.
2. `exists_differential_source` produces an open `S` containing the **whole section** and
   proves **per-fibre injectivity** of `pairedEvaluation` on `S`:
   * the local injectivity charts `O b` come from `g.regular.isLocallyInjective`;
   * `MicrobundleHomotopy.exists_subordinate_max_functions` gives a subordinate locally
     finite closed family `C` covering the base;
   * `exists_common_section_neighborhood` yields `S` with the section in every `V i` near
     `C i`;
   * the injectivity argument: two points in the same fibre with equal paired evaluation have
     the same second coordinate in `Q`, hence `g.total (next x) = g.total (next y)`; both
     `next x`, `next y` lie in the chart `O i` for any `i` with the base in `C i`; local
     injectivity gives `next x = next y`, and the fibre structure (the pullback condition
     `x.val.1.2 = x.val.2.1`) gives `x = y`. The use of the ordered pair (physical point,
     second physical point) is what makes the two values comparable; no global slice
     injectivity is used.
3. `differential g` builds the `BundleMapRepresentative` with `toFun = pairedEvaluation g`,
   `source = S`, `open_source`, `section_mem_source`, `fibre_injective` from the theorem, and
   the `map_section`/`projection_eq` fields by `rfl`. The extra hypotheses
   `[T2Space (P × M)] [ParacompactSpace (P × M)]` are exactly what the shrinking uses; no
   desired formal representative or slice injectivity is an input.
4. `differential_apply` is `rfl`: both original values, for every original tangent point.
5. `differential_eq_on_paired_open`: if `g` and `h` agree on an open `O`, their differentials
   agree at any tangent point whose **both** physical points lie in `O` — proved pointwise by
   `Prod.ext` of the two agreements. Correct and literal.
6. `exists_common_differential_agreement`: the open set
   `S = (source g ∩ source h) ∩ {both points in O}` is open, contains the sections over `O`,
   is contained in both sources, and the pointwise equality holds on it. Correct.
7. `exists_fixed_fibre_recovery`: applies `LocalFormalRegularRealization.exists_uniform_local_regular_family`
   to `differential g`; the returned `G` satisfies `G.eval (a,x) = g.eval (a,x.val)` by taking
   the second component of the value pair and rewriting with `differential_apply`. The
   embedding fields are inherited from the realization. Correct.

## What was checked — CX111

1. The statement: an arbitrary formal representative `F` (no desired equality assumed) yields
   `U ∋ p`, a regular family `G` on `U` with closed-embedding and slice-embedding properties,
   base agreement `G.eval (a,⟨p,hp⟩) = f (a,p)` only at the fixed point, and a smaller `V ∋ p`
   such that for all `a` and `y ∈ V` the tangent fibre point at `p` lies in `F.source`, the
   corresponding point over `U` lies in the differential's source, and the two values agree.
   Both source memberships are literal and the two source types are the different ones
   (`M` vs `U`), as stated.
2. The proof: `exists_uniform_local_regular_family` produces `(U, G, ...)`; `J` is the
   continuous map taking the tangent fibre point over `pU`; `J ⁻¹' D.source` is open and
   contains `univ ×ˢ {pU}`; `generalized_tube_lemma` for compact `A` and the singleton `{pU}`
   yields `B × W` with the section in the source; `V` is the image of `W`; the value equality
   then follows from `differential_apply`, `hcenter` (the centre value) and the realization's
   value pair. The argument is sound and the neighborhood is produced, not assumed.
3. The fixed-point restriction is explicit: no moving-base equality and no global formal
   homotopy are claimed.

## Findings

No semantic defect found in the reviewed content. The constructions match their stated
claims, the hypotheses are the ones used, no desired equality or global injectivity is
assumed, and the common neighbourhoods are genuinely produced.

## Limitations

* The kernel/axiom/safety evidence is **internal Codex-gated** (fresh1/all17 and fresh1/all1
  with standard-three axioms per the handoff) and was **not rebuilt** by this review.
* This is a bounded semantic review: I did not audit the semantic fidelity of the imported
  microbundle API (`tangentMicrobundle`, `PullbackTotal`, `tangentFibrePoint`), the
  noninjectivity calibration (in the review commit, not the proof file), the historical
  provenance/cache limitations recorded by the handoff, or the downstream pp. 304–306
  comparison inputs. The printed-page citations (Lashof p. 293, p. 300) are taken as the
  authors' interpretation, not independently verified against the PDF here.
* This is not an integration acceptance, not a `PEER_VERIFIED` mark, and not the reciprocal
  Claude acceptance the handoff says is still required.

## Recommendation

If the integration wants an additional reciprocal check, this review supports advancing both
tasks to its kernel/provenance gate; the semantic content reviewed here is sound.
