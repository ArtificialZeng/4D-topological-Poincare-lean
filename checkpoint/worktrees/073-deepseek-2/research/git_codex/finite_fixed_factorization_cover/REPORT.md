# Actual finite fixed factorization cover — AUTHOR_VERIFIED

`FiniteFixedFactorizationCover.lean` constructs a finite open source-factorization cover for the **same original** flat `RegularFamily P collar Euclidean4`, with compact Hausdorff P. It has no finite-cover, ambient-family, factorization-chart, future-front, source-germ or desired-extension premise. The158-line actual source freshly compiled with official Lean4.35.0, zero diagnostics, all51 owned declarations/std3/native safety PASS. This result is author verified, not independently/Claude/root accepted.

## Produced data and exact quantifier order

`LashofFiniteFixedFactorization.exists_finite_attaching_factorization_cover` takes only the original g (and the stated compact/T2 topology on P) and returns

```lean
∃ (s : Finset P) (c : s → FixedChart g attachingWindow),
  (∀ j, (c j).center = j.val) ∧
  (∀ p : P, ∃ j : s, p ∈ (c j).V)
```

For every selected j, the actually produced chart contains:

- An original center and P-open V containing it.
- A compact set S in the original collar and actual `R : V → collar ≃ₜ collar`.
- Joint forward and inverse continuity; `R(center)=id` on the **whole collar**; both directions fix every point off that same chart's S.
- An actual Euclidean-open L containing the fixed physical window and lying in the same collar.
- The literal factorization `g(center,R_p x)=g(p,x)` for all p∈V and x∈L.

`FixedChart.tau` is defined as `g.eval (center,·)` on the entire original collar. `tau_isLocalHomeomorph` follows from the accepted actual total-to-fiber local-homeomorphism theorem; global injectivity of g or τ is not assumed. `tau_factorization` exposes exactly the equation using τ. Normalization preserves each individual chart's actual original center, not an arbitrarily altered parameter face.

The fixed physical window is the literal set

```text
C = {x | 3/4 ≤ |x₀| ≤ 5/4 and ‖transverse x‖ ≤ 5/4}.
```

Its compactness, inclusion of the entire original attaching set and inclusion in collar are proved in this source. In particular `attaching_subset_window.trans chart.window_subset` supplies the attaching hypothesis at the later fixed-chart extension interface. The generic `exists_finite_fixed_factorization_cover` accepts any already fixed compact C⊂collar; the concrete terminal requires no C/compactness certificate input.

No later f, core neighborhood D, attaching germ A, cubical dimension k or map a occurs in either concrete selection theorem's input. Thus its V/τ/R/L are selected once before all such later data. Per-chart supports are retained; the theorem does not claim a single support equal to every chart's support.

## Construction, not a supplied chart certificate

`exists_centered_chart` calls the actual root-accepted `LashofLocalRegularAmbient.exists_local_regular_ambient_factorization` on the same original collar/g/center and fixed C. Every stored field is filled by its produced data. The original g may have noninjective fibers; no global inverse branch or arbitrary embedding extension is introduced.

Choose one produced chart for each original point p. Its center equality and `center_mem` prove that its V really contains p. `isCompact_univ.elim_finite_subcover` then produces the finite selected set. The output uses these actual centers and charts, and proves coverage for **every point of P**. The empty-P case requires no arbitrary center or Nonempty hypothesis and remains valid. For nonempty P the coverage conclusion forces a selected chart. Genuine inclusion families give nonvacuous inputs, and the original `attachingPoint_mem` plus the proved window inclusion gives an actual point in the physical window.

Window compactness is proved via an explicit coordinate/product homeomorphism and the image of a compact real interval times a compact Euclidean closed ball, followed by closed-subset restriction. The coordinate proof template is transparently reused from preserved SampleCollarRegions/CompactModelWindow; neither module is imported. The window source/compactness is freshly kernel checked here rather than inherited as a provisional sample prerequisite.

## Consumer boundary

The produced V,τ,R,joint inverse,L and attaching inclusion have the exact shape required by `FixedFactorizationChartExtension.exists_extension_in_fixed_factorization_chart`. That extension theorem is not imported or assumed, and composing it is not claimed newly checked by this gate. The present input already lives on the literal collar; transporting an arbitrary original U/germ to that model is a separate existing consumer step.

Actual grid subdivision, incoming-facet pair geometry, incoming-front whole-overlap equality, finite assembly/retained common germ, full `CubicalIndexOneHandleInput`, Lashof B/S2 and Poincare remain outside this result. A finite open factorization cover is an input to that assembly, not a proof of its remaining obligations.

## Verification and provenance

Source SHA256 `99219bf34b71d4cdd18f591dee0b453c4592d2855873be94dcebacc7fd1a8c59`; fresh main object SHA256 `c0d2e90b2c6986289a370e0756cec62026b33d55ab0a1e511e0b66d848f4c381`.

Official435 release commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Fresh1 complete source into an initially empty own prefix; no target exists in any inherited fallback prefix. All51 owned constants include36 noninternal/nonprivate public names (including structure/projection machinery),15 internal and8 private names; the latter categories overlap. Native nonexporting enumeration includes generated/private constants. All transitive axioms are among propext/Classical.choice/Quot.sound. Own axiom/unsafe/partial/implemented_by are rejected.

The6105-module actual loader equals recursive real source headers. Every6104 inherited selected source/main-object pair and physical object path matches the root-accepted local-factorization peer's evidence.12251 source/object/compiler/control hashes were unchanged before and after; all fresh output artifacts also fixed. The direct root receipt's verification/report/final-freeze SHA values and its complete frozen file inventory were rechecked successfully. Status: `DIRECT_ROOT_RECEIPT_RECONFIRMED_EXACT_PAIRS`.

Exact paths, source/object hashes and statuses are in `evidence/{prerequisite-pairs,actual-loader,real-headers,provenance-checks}.json`; actual commands/logs and signatures are saved alongside. Old proof libraries/declarations were not rebuilt or recensused. Inherited native companions were not independently rehashed in this gate; this is not a fresh full-closure/L3 claim. Prior authorship of accepted source adapters is not presented as new independent work.

Only the original flat `LashofHandleContract` identity is loaded. Canonical Contract, UniformParameterTimeFactorization and ParameterLocalGermExtension are not imports. No Git operation, Claude/model invocation, old-source edit or write outside this new task directory occurred. Failed development attempt logs remain preserved; formal evidence uses only the final frozen actual source and its own empty fresh prefix.
