# DS-055 COMPLETE — buffered actual-manifold cell selection

**Scope**: `research/git_deepseek/DS-055-buffered-manifold-selection/BufferedManifoldSelection.lean`,
namespace `DS055BufferedManifoldSelection`, with the packet's `environment.json`/`compile.py` and own
objects.  Imports `AmbientCellSelection`, `RelativeFaceOrder`, `Poincare4D.BasicTopology`; the
selection, the order and the cell/star connection are used, not re-proved.

## Actual compiler result

```
python3 …/DS-055-buffered-manifold-selection/compile.py …/BufferedManifoldSelection.lean BufferedManifoldSelection
→ exit_code 0, source SHA256 b8ef807ce3306c76478b818bfe4ee03692cb7b53d03010155420866bda62c999
```
No errors, no warnings.

## Delivered

```lean
theorem exists_buffered_manifold_cell_selection
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (c : OpenPartialHomeomorph Euclidean4 M)
    (D VM : Set M) (B C U : Set Euclidean4)
    (hD : IsClosed D) (hVM : IsOpen VM) (hDV : D ⊆ VM)
    (hB : IsCompact B) (hBS : B ⊆ c.source)
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) (hUB : U ⊆ B) :
    ∃ R S L : Geometry.SimplicialComplex ℝ Euclidean4,
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 4 R ∧
      S.faces ⊆ R.faces ∧ L.faces ⊆ S.faces ∧
      C ⊆ ⋃ s ∈ S.faces, cell R s ∧
      (∀ s ∈ S.faces, cell R s ⊆ c.source ∩ B ∧
        s ∉ (boundaryComplex 4 R).faces ∧ 1 ≤ s.card ∧ s.card ≤ 5) ∧
      c '' (⋃ s ∈ L.faces, cell R s) ⊆ VM ∧
      (∀ s ∈ S.faces, s ∉ L.faces → Disjoint (c '' cell R s) D) ∧
      c '' C ⊆ c '' (⋃ s ∈ S.faces, cell R s) ∧
      ∃ (n : ℕ) (order : Fin n ≃ ↥(S.faces \ L.faces)),
        Monotone (fun i => (order i).val.card)
```

The upper cardinality bound is **5**, not 4; the whole actual core/image and the original `D` are kept.

## Axiom audit (`#print axioms`, same run)

`DS055BufferedManifoldSelection.exists_buffered_manifold_cell_selection` depends on
`[propext, Classical.choice, Quot.sound]` — no sorry/admit/sorryAx, no custom axioms, no assumed
containment or disjointness.

## Proof method

* `D_E := B ∩ c ⁻¹' D` is closed in the **whole** `Euclidean4`:
  `ContinuousOn.preimage_isClosed_of_isClosed` applied to `c.continuousOn.mono hBS`, `hB.isClosed`
  and `hD`.  No claim is made that `c.source ∩ c⁻¹'D` alone is closed — that is exactly the closed-set
  trap and it is avoided.
* `V_E := c.source ∩ c ⁻¹' VM` is open by `ContinuousOn.isOpen_inter_preimage c.continuousOn
  c.open_source hVM`, and `D_E ⊆ V_E` follows from `hBS` and `hDV`.
* The existing protected selection is called with `C, U, D_E, V_E` (and `Module.finrank ℝ Euclidean4 = 4`
  from `Euclidean4 = EuclideanSpace ℝ (Fin 4)`), so all its original inputs are literally the given ones.
* Each selected cell lies in `U` hence in `B` (via `hUB`) and in `c.source` (via `hBS`); the
  non-boundary and `1..5` cardinality facts are the selection's.
* For `s ∈ L.faces`, `cell R s ⊆ stars R s ⊆ V_E` by `cell_subset_stars` and the selection's initial-star
  containment, so the actual chart image of the whole `L`-union lies in `VM`.
* For a new selected `s`, `c x ∈ D` with `x` in the cell puts `x` in `D_E` (cell ⊆ B), contradicting the
  selection's disjointness `Disjoint (cell R s) D_E`; no global chart injectivity is used.
* The actual finite relative order is `exists_relative_face_order` with `Finite ↥S.faces` derived from
  `R.faces.Finite` and `S.faces ⊆ R.faces`.

The only non-geometric friction was a `DecidableEq`-instance mismatch on `boundaryComplex` between the
selection's `open Classical` elaboration and this statement's default elaboration; it is bridged once
by an explicit instance-equality `congrArg` (`Subsingleton (Decidable p)`), leaving the statement in the
default elaboration that root's consumers use.

## Consumer and boundaries

Supplies root's finite original-manifold comparison (with the initial-carrier producer `6a209cde`,
DS053 `95a01ee5` and DS054's low-index prefix `20742720`): `R`'s manifold structure, non-boundary
selected faces and actual whole-cell chart membership, plus `A0 = D ∪ c''(⋃ L-cells) ⊆ VM`.  No new
selection, order, chart, comparison or recognition theorem; no S2/Poincaré claim; no full rebuild, new
worker, reinstall, restart or push.

## Attribution

`exists_ambient_protected_cell_selection`, `exists_relative_face_order`, `cell`, `stars`,
`cell_subset_stars`: the pinned Codex/Edwards–Kirby modules, imported unchanged.  The relative preimage
facts are Mathlib's.  This task is the buffered manifold passage only.
