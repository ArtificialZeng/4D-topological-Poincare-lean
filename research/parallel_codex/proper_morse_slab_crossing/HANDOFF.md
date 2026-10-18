# Actual three-stratum Morse models for the unchanged capped function

Five new frozen sources are listed in `source-order.json` and hashed in `source-freeze.json`. The source specification audit is `SOURCE_CONTRACT.md`. This batch supplies actual end half-handles, not a whole-slab crossing theorem. Old reference, canonical, author and independently reviewed sources/caches were kept read-only.

## Actual terminal and one witness

`Poincare4D.ProperMorseSlabCrossing.exists_actual_three_stratum_handles h p c hc`

starts with the original homotopy equivalence and puncture and the still-explicit compatible puncture smoothing. It uses one actual controlled-Morse witness, retaining exactly U/W/g/f₀/f₁/ℓ/D/K/R/S, both end proper SDRs, cap geometry, contractible/SC/SCI W, all five controls and common regular sublevels. No caller-supplied flow, chart, half-handle, critical set or resulting attachment certificate is assumed.

For each actual adjacent closed band `[ℓ j,ℓ(j+1)]`, it retains the existing finite INTERIOR native-critical handle data and now proves `BottomMorseHalves` and `TopMorseHalves` for the two COMPLETE end restrictions. Each end's indexed set is exactly `{p | fᵢ(p)∈Icc a b ∧ nativeCritical fᵢ p}`. Properness supplies compactness of the whole preimage, Morse nondegeneracy supplies finiteness, and genuine endpoint regularity puts each critical value strictly between a and b.

The native four-dimensional Morse charts are constructed by the existing proven normal-form producer after a fixed linear reindexing to MorseModel4. Whole closed disk/core/attaching parameters are retained, including index0/index4. These are actual constructions from fᵢ, not a HasCharts premise.

## Full original-function inward boxes

`CappedHalfHandles` constructs literal bottom/top rays in the SAME capped W, using time t/2 and 1−t/2. Compactness of each complete closed base handle selects a positive thickness e<1 whose full inward box lies in the actual previously constructed product-form neighborhood AND the strict ORIGINAL g-layer band. It does not assume the desired thickness or target containment. It proves a closed embedding on the complete closed D4×I source, preserves all zero-time base points in the actual end, and reads the unchanged g exactly as `fᵢ(base)+e*t/2`.

For each end, the whole box images are pairwise disjoint by the proved disjoint base handle images. Bottom versus top boxes lie in disjoint height regions (<1/2 and >1/2); `disjoint_opposite_halves` proves this directly. These statements include complete closed disks and interval edges.

## Attaching-face-normalized half-handles actually consumed

A plain inward box does not place its entire attaching face at one lower level. `BentHalfHandle` explicitly corrects this, INSIDE the already valid box.

For its native chart D, set E=handleHeight D>0, r=handleRadius D, d=min(e,E)>0. Given `(u,v,t)∈Dᵏ×D^(4−k)×I`, write

`α²=(E+r²‖v‖²+d*t)/(2E+r²‖v‖²)`.

The new parameters in the old box are `(α*u,v,(d/e)*t)`. The proof establishes 0<α≤1, a valid full closed source, continuity and a genuine closed embedding; time, positive scaling and the untouched normal v recover all original parameters. The actual map into W is the old box composed with these new parameters.

On the WHOLE normalized half-handle, for the original g,

`g = c−E/2 + 1/2*(E+r²‖v‖²+d*t)*(1−‖u‖²)`.

Thus its full lower-sublevel preimage at c−E/2 is EXACTLY `‖u‖=1`: the entire attaching face, including all normal and inward-time parameters, has that exact value. This is not merely a statement about an attaching sphere or the zero-time slice. `BoundaryMorseHalves` actually consumes this normalized map: it returns its closed embedding, whole strict original-slab inclusion, full `halfNormalForm` value and full attaching-face iff for every indexed actual end critical point.

The normalized map's image is a subset of the already disjoint full box images. Its zero-time slice lies in the original complete boundary end and is a smaller explicit disk in the SAME native end chart; it is not asserted equal to the whole original larger base box at zero time. Its positive inward coordinate is d*t/2.

## Exact remaining limits

The new full end half-handles and old interior handles have NOT yet been simultaneously reselected so that interior images are disjoint from all end boxes. Disjointness within each family, and bottom-versus-top separation, are established. The next joint choice can use finite compact end-box images, which contain no original native critical point, then shrink interior charts in their complement; that step is not silently claimed here.

These are topological closed embeddings carrying actual native smooth four-dimensional Morse data and exact original-function formulas. This batch does not assert a new native smooth-corners handle-atlas instance or supply a whole-sublevel flow/attachment map. It does not prove a global handle decomposition, boundary critical-point trading, original whole-slab crossing, a proper h-cobordism product, or the original theorem. Native W is never made Boundaryless. The published theorem itself is not being re-questioned; the audit isolates the actual Lean consumer premises needed next.

## Completed author gate

Official Lean 4.35, session 10706, exited 0. All five frozen sources were rebuilt from absent new objects and each source log is empty. Compiled public census is exactly 26 (2/11/6/6/1), with no extra public declaration; all public transitive axiom queries are standard three. The source parser counts 10 private helpers; the additional private local `chartedCap` instance is present in the complete source/compiled census and does not add a public query. The gate resolved 6416 actual imported source headers including Init, reused 6411 old objects from the accepted independent closed-handle closure, and held 56890 source/cache/config/tool/control hashes unchanged. These old sources are not claimed rebuilt here. Target development objects are excluded from every fallback path.

Exact evidence: `evidence/verification.json`; new reusable objects: `evidence/objects/`; actual cache/source provenance: `evidence/cache-provenance.json` and `resolved-header-sources.json`. This is an author integration check, awaiting independent review of these five new sources.
