# Generic source-neighbourhood lifting transport

Status: **AUTHOR fresh1 / all10 PASS**, pending nonauthor review. The proof body is frozen at 101 lines (the earlier progress message's 104-line estimate was inaccurate). It imports only `FlatSourceOpenTransport`; parameter base change is unnecessary because every transformation here is an actual spatial open embedding.

Namespace `LashofNeighborhoodLiftTransport` provides the two exact contracts and the requested actual transport theorem:

```lean
of_compression {E : Opens M} {K X : Set M}
  (hc : CubicalLiftOn M Q E K X) (hKE : K ⊆ E) (hXK : X ⊆ K)
  (hcomp : ∀ V : Opens M, K ⊆ V →
    ∃ e : M ≃ₜ M, (∀ x ∈ K, e x = x) ∧ MapsTo e E V) :
  NeighborhoodLiftOn M Q K X
```

Only `TopologicalSpace M` and `TopologicalSpace Q` are needed. `CubicalLiftOn` quantifies all k, all open U, the original regular front f on E, and original regular time family g on U. It requires only the literal existing `AgreeNear X f.eval (g.along (front k))`; its result has one open N containing K, N≤E, an actual total RegularFamily, every front value of the same f, and the common germ of the same g. No U≤E or outer-side hypothesis is present. `NeighborhoodLiftOn` is exactly this contract for every open V containing K.

## Actual proof and witness

For the given original V, f and g, choose the real e supplied by hcomp. The actual pulled source for g is U'=e⁻¹U. The pulled families are `pullOpen e E V ... f` and `pullOpen e U' U ... g`. If A witnesses the original common front germ, the open set E∩e⁻¹A witnesses the new one. X⊆K⊆E and pointwise fixation of K prove it contains all of X, uniformly in every cube parameter.

Call hc on these actual families. If it returns N and F, use the **actual image open** N'=e''N, not a presumed invariant model domain. Every x∈K is in N' because e x=x, and N'≤V follows from N≤E and MapsTo e E V. Restore the family by `pullOpen e.symm N' N ... F`. The homeomorphism inverse identities prove equality with every original f front value. If A' is the model output's common germ, its actual image e''A' contains X and lies in both N' and the original U; the same inverse identities restore equality with the original g at all parameters. No assumption that e maps E onto itself or that U⊆E is used.

Total regularity throughout is supplied by the existing `precomposeOpen` proof: product of the identity on the parameter with an actual spatial open embedding, composed with the original regular total map. This is not a replacement of total regularity by joint continuity or regular individual fibers. The original k, spatial coordinates, full front and same g are preserved; k=0 and empty sets require no exception.

## Compiler and exact inherited identities

Official Lean4.35.0 compiled the complete frozen source once in development and once into an initially empty final prefix, both with exit0 and empty logs. A separate native ownership reader checked **all10** constants, including5 private constants/proof auxiliaries and all other generated declarations; all are safe, nonpartial, have no owned axiom/implemented_by, and transitive axioms are only propext/Classical.choice/Quot.sound. Three intended public names are the contracts and of_compression; native ownership also attributes the generated `LashofSourceTransport.pullOpen.congr_simp` to this new module, and it is included rather than filtered out by namespace. No failed attempt occurred.

The actual loader is **5899=1 fresh+5898 old**. Every old source, selected main object, physical path and SHA matches the existing `generic_index_one_handle_peer` exact bank. Its36-artifact freeze was checked, and all **11841** tracked controls/source/main hashes stayed fixed. The flat Contract is the sole loaded identity; no canonical-qualified duplicate is present. The actual selected FlatSourceOpenTransport source was read in full and is the existing import-compatible copy at `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/parameter_local_germ/compat/FlatSourceOpenTransport.lean`, SHA `d7949ab4a60ca242c66cbffa4f99d16e476b2d7e90dc3ded49dfecdc19eebea9`. Its historical physical object path and status are retained in the bank, not promoted to a new peer rebuild. Old library sources and companion artifacts were not all rebuilt/rehashed, and no prior reciprocal/root status is upgraded.

This is a proved transport implication with **explicit hc and real geometric compression inputs**. It does not claim that arbitrary K/E admit the compression, or that the four actual model lifting properties have been supplied here. Root's four geometric/model terminals are the immediate consumers. No full B/S2/Poincaré or independent/Claude acceptance is asserted. Only this new directory was written; no old/frozen/shared source/cache or Git state changed.

Source SHA: `11232e5d82c207ce66405b7f20a3ab89bb1e742ecd3faea87e767b1343a97baf`.
Verification SHA: `32ae30e9b2faa04fb0187899af3891fb909f6e7b891a6b7c687daad34565a1e6`.
Formal object/environment: `evidence/objects/NeighborhoodLiftTransport.olean` and `evidence/environment.json`.
