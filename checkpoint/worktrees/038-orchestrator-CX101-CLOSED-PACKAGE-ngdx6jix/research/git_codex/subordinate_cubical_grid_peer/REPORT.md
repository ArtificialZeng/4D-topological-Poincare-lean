# Subordinate closed cubical grid — independent review PASS

The reviewer read the complete frozen84-line `SubordinateCubicalGrid.lean`, author TARGET/HANDOFF/freeze/evidence, the concrete Grid2 definitions and named range/parameterization consumers, the prior nonauthor Grid2 report, and the native Lebesgue-number theorem at the actual invoked signature. The reviewer authored neither this target nor Grid2. No mathematical blocker or source correction was identified. This is Codex internal nonauthor review, not Claude reciprocal or root acceptance.

Source SHA256 remains `905159d75d0f3d248232b42e6662743062eb36d57598be7e691ce9929832e45e`. All16 author-frozen artifacts were checked unchanged. The author's status remains `AUTHOR_VERIFIED_PENDING_PEER` in its frozen handoff; this review does not edit that historical record.

## Actual theorem and complete closed-cell control

The input is any natural k, any index type ι, any indexed family of opens of the **whole original** `Cube k × unitInterval`, and its actual pointwise covering property. No finite cover, mesh N, cell-assignment c, subordination certificate or appropriate parameterization is assumed.

`exists_subordinate_grid` produces N>0 and `c : GridIndex k N → ι` such that **every whole closed** `parameterCell a` is contained in `U (c a)`. The index set is the original `Fin(k+1)→Fin N`. `parameterCell` is transported through the actual `timeFirst` homeomorphism, with literal original time at coordinate0 and original spatial coordinate i at i.succ. It is not a cell of centers or a newly substituted cover object.

Lines12–22 prove the coordinate distance estimate from the two non-strict closed bounds `a_i≤N*x_i,N*y_i≤a_i+1`. When x_i≤y_i, the lower bound for x and upper bound for y give `N*(y_i−x_i)≤1`; the reverse case uses the opposite two bounds. Positivity of real N is derived from hN and permits division. Endpoints and shared faces remain included.

Lines25–35 use the actual product max metric and finite Pi sup metric to prove `dist(x,y)≤1/N` on the **whole original parameter cell**. The required nonnegative radius is supplied to `dist_pi_le_iff`; this matters for the empty spatial coordinate type k=0. The time estimate uses coordinate0, so time is not silently omitted.

The native `lebesgue_number_lemma_of_metric` has exactly the used conclusion: from compact s and an indexed open cover, it gives δ>0 and, for every x∈s, a cover member containing the whole δ-ball at x. The proof applies it to the actual compact whole cube product. `exists_nat_one_div_lt` gives n with `1/(n+1)<δ`; setting N=n+1 proves N>0 and the strict radius bound.

For each cell the chosen point is literally `parameterization hN a (0,0)` — its lower grid vertex; the local name `center` does not assert that it is a midpoint. The genuine `range_parameterization` theorem proves that point belongs to its cell. Choose the covering member containing its δ-ball. For **any** point of the closed cell, the proved `≤1/N<δ` estimate gives membership in that ball, hence the same cover member. Thus whole-cell inclusion is actually proved and does not follow merely from the selected vertex lying in an open.

## Literal parameter maps and boundary cases

`exists_subordinate_cell_maps` keeps the same N and c and constructs actual continuous subtype maps

```lean
b a : C(Cube k × unitInterval, U (c a))
∀ a z, (b a z).val = parameterization hN a z
```

Membership comes from whole-cell inclusion and the actual range theorem, continuity from the original affine parameterization followed by subtype construction, and the displayed value equality is literally rfl. There is no hidden re-centering, changed source point, immersion-image containment or extra dimension hypothesis.

The quantified estimates allow N=1 and k=0. Independent native consumer checks specialized the distance theorem to both cases. At k=0 there is still the original time coordinate; at N=1 the underlying Grid2 parameterization and cell remain the genuine unique whole unit cell. N=0 is precisely excluded by hN. Arbitrary cover indices remain supported; no Finite/Fintype instance for ι appears.

## Actual independent gate and provenance

Official Lean4.35.0 freshly compiled the **entire actual author file** into this review's initially empty `evidence/objects/`. Whole-source exit0/log empty. All5 owned constants (4 public,1 internal/generated,0 private measured) passed native nonexporting enumeration, standard-three-axiom checking and rejection of own axiom/unsafe/partial/implemented_by. The complete owned census exactly matches the author's. Signatures and k0/N1 specializations also compile without warnings.

Actual loader:5177 modules, exactly matching recursively parsed mathematical source headers, comprising the new target and5176 inherited source/main-object pairs. The author5900-module audit additionally imports the umbrella `Lean`; the723 extra audit-only modules are listed in `evidence/author-audit-only-modules.json`. Our audit needs no extra Lean import and does not omit any owned declaration.25544 scoped source/compiler/object/present-native-family/control hashes are unchanged before/after; fresh target outputs are separately fixed.

The two Grid2 prerequisites are reused from `cubical_grid_incoming_peer/evidence/objects/`, **not** their author/development prefix. Both fresh peer object hashes equal the frozen author bytes, but physical selected paths are the nonauthor peer paths. The exact Grid2 peer freeze and its separately bound author-input/source locks were checked. At the gate's snapshot it is `CODEX_INTERNAL_NONAUTHOR_GRID2_PASS_PENDING_ROOT`; this is not silently upgraded to root acceptance.

Native source/header hashes are checked using an existing accepted source manifest; that manifest's verification/report/final-freeze root-receipt hashes were reconfirmed. Its extra research factorization modules are **not imported**. The actual mathematical research closure is only the single flat Contract and the two Grid2 prerequisites. No qualified duplicate Contract, sample, normalized extension, local-factorization or Uniform-time proof is loaded. Old proof libraries were not rebuilt or recensused.

The first preparation script omitted the indirect source binding location in Grid2's peer artifacts and stopped before any Lean run or fresh evidence directory existed. Its script/error record is preserved in `attempts/01-preparation-source-binding/`. The corrected runner checks the peer verification and hash-bound author-input locks explicitly; no mathematical source or premise changed.

Exact commands, actual logs, all-owned census, loader/source map, physical prerequisite pairs, before/after locks and tool version are in `evidence/`. No Git/model/Claude operation or target/old-source/cache write was performed; all new writes are confined to this review directory. Prior reviewer-authored accepted adapters are not presented as new work here.

## Completion boundary

This proves actual closed-grid subordination and literal small parameter maps into a preselected cover. It does not construct the incoming regular front, its pair homeomorphism, finite extension fold, retained common physical germ, full CX101/B/S2 or Poincare. These limits agree with the frozen author's claims. Root/integration disposition remains separate.
