# CX-101: fixed factorization charts and finite incoming-face assembly

Read-only design, 2026-10-18. No Lean statement below is claimed proved or elaborated in this note. No source, cache, task contract or Git state was changed. The target remains exactly `LashofHandleContract.CubicalIndexOneHandleInput`.

## Finding and recommended next producer

The two new local results do **not** yet give a finite continuation proof. `exists_uniform_slice_source_factorization` gives a common time neighborhood for all compact spatial parameters, but its factorization holds only on its output physical neighborhood. A current extension is defined only near the core and its agreement with the original g may have shrunk. Repeatedly shrinking time after each extension does not establish termination or preserve a previously chosen subdivision. proper_joint_review confirmed that no fixed-time-partition/common-germ continuation theorem is part of that source.

The next useful producer is a **local extension in a fixed factorization chart, accepting a front on any current core neighborhood**. Its parameter chart is chosen once from the original g; later shrinking of the front's germ must not change that chart. This is stronger in precisely the required direction than re-running the existing parameter-local theorem. It requires a new, concrete model self-homeomorphism described below, followed by a direct consumption of CX-001. It is not a new desired-extension certificate.

The incoming-face pair homeomorphism and true regular-family finite pasting then remain explicit, finite obligations. They cannot be replaced by pointwise fiber regularity or an arbitrary assumed compatible cover.

## 1. Exact proposed next consumer

The following is a full proposed Lean type, using the existing `RegularFamily`, `AgreeNear`, `Cube`, `collar`, `handleCore` and `expanded` identities. It has not been compiled here. The factorization data are actual outputs of the existing local ambient/factorization theorems, not extra final hypotheses of CX-101.

```lean
-- Proposed new theorem; NOT an existing/verified declaration.
theorem exists_extension_in_fixed_factorization_chart
    {P : Type*} [TopologicalSpace P]
    (g : RegularFamily P collar Euclidean4)
    (V : TopologicalSpace.Opens P)
    (τ : collar → Euclidean4) (hτ : IsLocalHomeomorph τ)
    (R : V → (collar ≃ₜ collar))
    (hR : Continuous (fun z : V × collar => R z.1 z.2))
    (hRi : Continuous (fun z : V × collar => (R z.1).symm z.2))
    (L : TopologicalSpace.Opens Euclidean4)
    (hXL : attaching ⊆ L) (hLC : L ≤ collar)
    (hfactor : ∀ (v : V) (x : L),
      τ (R v ⟨x.val, hLC x.property⟩) =
        g.eval (v.val, ⟨x.val, hLC x.property⟩))
    (k : ℕ) (a : C(Cube k × unitInterval, V))
    (D A : TopologicalSpace.Opens Euclidean4)
    (hMD : handleCore ⊆ D) (hDE : D ≤ expanded)
    (hXA : attaching ⊆ A) (hAD : A ≤ D) (hAC : A ≤ collar)
    (f : RegularFamily (Cube k) D Euclidean4)
    (hfront : ∀ (p : Cube k) (x : A),
      f.eval (p, ⟨x.val, hAD x.property⟩) =
        g.eval ((a (p, 0)).val, ⟨x.val, hAC x.property⟩)) :
    ∃ (N : TopologicalSpace.Opens Euclidean4) (_hMN : handleCore ⊆ N)
      (hND : N ≤ D)
      (F : RegularFamily (Cube k × unitInterval) N Euclidean4),
      (∀ (p : Cube k) (x : N), F.eval ((p, 0), x) =
        f.eval (p, ⟨x.val, hND x.property⟩)) ∧
      AgreeNear attaching F.eval
        (g.along ⟨fun u => (a u).val,
          continuous_subtype_val.comp a.continuous⟩)
```

Important differences from the existing theorem:

- The prescribed front is on **D**, the current actual core neighborhood, rather than silently on all `expanded`.
- A can be the actual smaller common germ left by previous cells. The chosen `V,τ,R,L` do not change when A or D shrinks.
- There is no assumption `a (0,0) =` the center of V. Normalize by the actual `R (a (0,0))` instead.
- No range containment in an initial immersion image is assumed. τ need only be locally a homeomorphism, and g need not be globally injective.

### The genuinely new geometric lemma

With `M₁` and `W₀` the exact existing sample/window sets, prove:

```lean
-- Proposed auxiliary; NOT yet proved in the current sources.
theorem exists_model_window_self_compression
    (D B : TopologicalSpace.Opens Euclidean4)
    (hMD : handleCore ⊆ D) (hXB : attaching ⊆ B) :
    ∃ d : Euclidean4 ≃ₜ Euclidean4,
      d '' handleCore = handleCore ∧
      (∀ x ∈ attaching, d x = x) ∧
      d '' (expanded : Set Euclidean4) = expanded ∧
      d '' (collar : Set Euclidean4) = collar ∧
      MapsTo d (closure (M₁ : Set Euclidean4)) D ∧
      MapsTo d (closure (W₀ : Set Euclidean4)) B
```

This is **different** from the proved `exists_collar_compression`: that result sends the whole collar into a thin germ and need not preserve collar onto itself. Here only the two precompact windows are compressed; the entire collar remains invariant, so the original whole-collar R can be conjugated without a new parameter-smallness premise.

An explicit construction is available. Choose 0<η<1/16 so the rectangle `|x₀|≤1+η, ‖y‖≤1+η` lies in D and the band `1−η≤|x₀|≤1+η, ‖y‖≤1+η` lies in B. These follow from compact core/attaching and open neighborhoods (or distance to their closed complements). On the positive axis use the increasing piecewise affine homeomorphism through

```text
(0,0), (1/2,1/2), (9/16,1−η), (1,1), (15/8,1+η), (2,2),
```

extend by the identity above 2 and oddly below 0. On the transverse factor use the actual `exists_radial_compression_supported` with δ=1, ε=1+η, R=7/4, S=2. It fixes the entire radius-one ball and all points of norm≥2. The product therefore preserves core, expanded and collar exactly, fixes attaching pointwise, sends closure M₁ into D and closure W₀ into B. The axis remains strictly increasing because 0<η<1/16. This is a finite coordinate construction, with no triangulation or collar-existence assumption.

### Actual sample witness and restoration

Use the auxiliary with B=A∩L. Let d_C be d restricted to its **invariant whole collar**, and put `v₀=a(0,0)`. Construct

```text
τnew(y) = τ(R(v₀)(d_C(y))),
h(u,x) = d_C⁻¹(R(v₀)⁻¹(R(a(u))(d_C(x)))),  x∈W₀,
fmodel(p,x) = f(p,d(x)),                    x∈M₁.
```

Every h fiber is injective, h lands in collar, h((0,0),x)=x, and τnew is locally a homeomorphism. The **actual** original factorization on L gives `τnew(h(u,x))=g(a(u),d(x))`; on M₁∩W₀ the original front equation on A gives the complete sample overlap. `fmodel` is genuinely regular by open source precomposition. CX-001 then produces the sample H on M₁. Restore through d⁻¹ to the physical source N=d(M₁)⊆D. Its core containment, entire-front equality and common original attaching germ follow respectively from d(core)=core, the sample front, and d fixing attaching. This directly proves the proposed consumer once the geometric auxiliary is implemented; no new regularity or extension witness is an input.

The fixed-vertex normalization uses composition in the displayed order. In particular τnew is not an inverse branch of g and no arbitrary embedding is globally extended.

## 2. How the uniform time theorem can supply fixed charts

First use the existing global spatial compression once, from the ORIGINAL front `AgreeNear` witness. It puts the original g on the literal model collar, while preserving original core and allowing final source restoration. This is already proved, not the new step above.

For a time s, proper_joint_review's actual theorem supplies R(p,t):collar≃collar, R(p,s)=id for every compact p, and `g(p,s,R(p,t)x)=g(p,t,x)` on one physical neighborhood. On the slice g_s, accepted parameter-local factorization supplies finitely many fixed-τ charts

```text
τ_j(S_j(p)y)=g(p,s,y),  p∈V_j, y∈L_j,
```

covering compact P. Choose a compact physical window around attaching inside the finitely many L_j; apply/shrink the uniform-time producer on that window. Joint continuity, compact P, and R(p,s)=id then give a **derived** smaller time interval and smaller physical window M with R(p,t)(M)⊆L_j for all p and all j. This is a source compact-tube argument, not a statement about arbitrary extension images. On M the genuine composite

```text
T_j(p,t)=S_j(p) ∘ R(p,t)
```

has `τ_j(T_j(p,t)x)=g(p,t,x)`. Each T_j is still a whole-collar homeomorphism, with joint inverse. These are the fixed factorization charts used in §1. Compact time gives finitely many such bands; a finite product grid can be chosen subordinate to the resulting open rectangles before any incoming extension is built.

Alternatively, direct accepted parameter-local factorization on compact `P×I` gives fixed charts without the uniform-time theorem. This is mathematically shorter if no product-band control is needed. The uniform theorem is compatible and useful, but forcing it as an extra prerequisite is unnecessary for the cubical argument. Neither version, by itself, supplies incoming-face compatibility.

After choosing the finite charts, the §1 self-compression absorbs all later choices of D/A without altering the cover. This is the missing quantifier order that an adaptive sequence of short-time precompositions did not establish.

## 3. Exact finite parameter-face geometry still to prove

For a rectangular subdivision of `Cube m×I`, order cells by time layer and then lexicographically in the m coordinates. For each cell, its intersection with original front plus earlier cells is **exactly** its bottom face together with those coordinate lower facets whose grid index is positive. A lower-dimensional intersection with an earlier diagonal cell is contained in one of those facets. This elementary intersection equation must be proved, not appended as a generic 'compatible incoming cover' hypothesis.

The independent parameter geometry target can be stated without g or extensions:

```lean
-- Proposed concrete pair-homeomorphism producer, not an assumption of CX-101.
theorem exists_front_to_lower_face_union (k : ℕ) (J : Finset (Fin k)) :
    ∃ e : (Cube k × unitInterval) ≃ₜ (Cube k × unitInterval),
      e '' Set.range (front k) =
        {u | u.2 = 0 ∨ ∃ j ∈ J, u.1 j = 0}
```

There is a direct finite construction: build a square homeomorphism carrying its bottom edge onto its bottom-and-left edge by a piecewise linear boundary map and radial/conical extension; apply it in the last coordinate and one selected coordinate at a time. All already selected other lower facets remain entire facets because their coordinates are untouched. Thus finite composition gives exactly the displayed union, including J=∅ (identity) and J=univ. No arbitrary topological-manifold triangulation is involved. Targeted searches of the existing cubical/time sources did not locate this pair theorem; no exhaustive reference-library nonexistence claim is made.

Using this actual pair homeomorphism, the existing previously glued family on the incoming union pulls back to a genuine `RegularFamily (Cube m) D E4`; true arbitrary base change is needed. The §1 theorem applies to the cell and agrees on its **whole** incoming front, so it agrees with every previous cell on the entire overlap, not only on attaching. Restrict previous cells to the new N. For parameter-closed finite pasting, the total target pieces are exactly `cell × E4`; their preimages are `cell × N`. The already proved `LashofRegularTimePasting.localHomeomorph_of_closed_cover` therefore applies iteratively after the finite closed-pasting continuity proof. This prevents cross-piece inverse ambiguity. Merely knowing spatial fibers are local homeomorphisms is not enough.

Maintain the actual invariant: one open D containing the whole core, one regular family on the closed union of processed cells plus the original front, literal original front values, and one common physical attaching germ with original g on that union. Each stage makes finitely many actual restrictions; the final finite intersections remain open and contain the compact attaching/core sets. The key is that no stage reselects the already fixed factorization cover. Original `U⊆expanded`/`outerAttaching⊆U` are retained in the final original-input theorem; the model construction obtains its collar source by the proved initial spatial pullback, not by declaring the original U to contain collar.

## 4. Evidence and honest completion boundary

This report proves no new Lean theorem and runs no compiler. The §1 self-compression/fixed-chart consumer, the concrete lower-facet pair theorem, the actual grid-intersection equation, and finite parameter-closed descent are **remaining implementation obligations**. The report gives explicit finite witnesses and the exact consumer chain; it does not mark global CX-101 complete.

Read/source status:

- ParameterLocalGermExtension: author fresh5/all81, nineteen public; actual local original-germ→sample→restoration theorem. Sample/CX001 and other old prerequisites retain their recorded provisional/author-only statuses; no new peer/root acceptance is asserted here.
- UniformParameterTimeFactorization: author fresh1/all8, one public, zero diagnostics/std3/safe; verification explicitly says `DEPENDENCY_PROVENANCE_NOT_RECONFIRMED`, no peer/root acceptance, no finite iteration. Full body (216 lines), status file and target note were read.
- Existing sample, source compression, time/base-change/closed-cover sources, exact original contract, NOTES and primary Lashof pp.313–314 text were read at the recorded hashes.
- The proposed signatures use one Contract identity. Current local/sample chain is flat while uniform-time is canonical-only; a future actual combined proof needs an audited import-only migration or a single consistent chain. Loading both current Contract modules is invalid and is not a mathematical workaround.

Recommended next implementation scope: **model-window self-compression plus its fixed-chart local extension consumer**. The separate lower-facet pair construction is suitable for another bounded task. No new short-time source precomposition, desired global extension hypothesis or initial-image invariance is proposed.
