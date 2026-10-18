# CL-003-LOCALIZE — Localization: compact relative shrinking of a saturated piece ⇒ global near-homeomorphism

- Owner: Claude (Desktop session, `agent/claude`). Children of **CL-003** (MERGED) and **CL-003-RELATIVE** (MERGED). §7 toolbox: the "compact-to-global extension" that Codex's review of CL-003-RELNULL-2 lists among the open obligations for Lemma 8.1.
- Dependencies: `CL-003` (`BingShrinking`; canonical `NearHomeomorphism`, which is the uniform notion `∀ ε, ∃ e : X ≃ₜ Y, ∀ x, dist (f x) (e x) < ε` and needs no compactness), `CL-003-RELATIVE` (`RelativeBing`: `NearHomeomorphismRel`). Mathlib: `ContinuousOn.piecewise`, `IsClosedMap`, `IsClosed.closure_subset_iff`, `frontier_eq_closure_inter_closure`, `IsCompact.image_of_continuousOn`, `Equiv.toHomeomorphOfContinuousOpen`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-LOCALIZE/`, `coord/tasks/CL-003-LOCALIZE.md` (+ `coord/handoffs/CL-003-LOCALIZE-*.md`).
- Source: Freedman 1982 §7–§8. The shrinking statements are applied in the noncompact `Y = D² × S¹ × (0,1)` (Theorem 7.4 Addenda A–D, pp. 423–424; Lemma 8.1 and Step 1 of §8, pp. 426–427) with shrinking homeomorphisms supported in compact sets ("an ambient isotopy which may be taken to be the identity near `d`", "agree with `α_{1/3}` on `d` and near `∂d`"). The passage from a compact saturated piece to the whole space is the standard gluing argument of decomposition-space topology; no page of Freedman states it separately.

## Exact Lean targets (namespace `Poincare4D.BingShrinking`, file `Localization.lean`)

```lean
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The decomposition into fibres of `π` is supported in the compact set `K`. -/
structure SupportedIn (π : X → Y) (K : Set X) : Prop where
  isCompact : IsCompact K
  saturated : ∀ x ∈ K, π ⁻¹' {π x} ⊆ K
  singleton_of_notMem : ∀ x, x ∉ K → ∀ x', π x' = π x → x' = x

theorem SupportedIn.notMem_image {π : X → Y} {K : Set X} (hK : SupportedIn π K) {x : X} (hx : x ∉ K) :
    π x ∉ π '' K

/-- Gluing: `h` on `K`, `π` off `K`, is a homeomorphism. -/
theorem glue_homeomorph (π : X → Y) (hπ : Continuous π) (hsurj : Surjective π) (hclosed : IsClosedMap π)
    {K : Set X} (hK : SupportedIn π K) (h : X → Y) (hcont : ContinuousOn h K) (hinj : InjOn h K)
    (himg : h '' K = π '' K) (hfr : ∀ x ∈ frontier K, h x = π x) :
    ∃ e : X ≃ₜ Y, (∀ x ∈ K, e x = h x) ∧ ∀ x, x ∉ K → e x = π x

theorem nearHomeomorphism_of_supportedIn (π : X → Y) (hπ : Continuous π) (hsurj : Surjective π)
    (hclosed : IsClosedMap π) {K : Set X} (hK : SupportedIn π K)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ h : X → Y, ContinuousOn h K ∧ InjOn h K ∧ h '' K = π '' K ∧
      (∀ x ∈ frontier K, h x = π x) ∧ ∀ x ∈ K, dist (π x) (h x) < ε) :
    NearHomeomorphism π

def restrictPiece (π : X → Y) (K : Set X) (x : K) : π '' K := ⟨π x, mem_image_of_mem π x.2⟩

/-- Compact relative shrinking of the piece (relative to its frontier) ⇒ global near-homeomorphism. -/
theorem nearHomeomorphism_of_nearHomeomorphismRel_subtype (π : X → Y) (hπ : Continuous π)
    (hsurj : Surjective π) (hclosed : IsClosedMap π) {K : Set X} (hK : SupportedIn π K)
    (hrel : NearHomeomorphismRel (restrictPiece π K) {x : K | (x : X) ∈ frontier K}) :
    NearHomeomorphism π
```

## Faithfulness notes

- The approximating homeomorphisms coincide with `π` off `K`, so uniform closeness on all of `X` is automatic; a majorant (variable-`ε`) version is not needed for decompositions supported in a compact set. The full majorant criterion (placeholder `CL-003-MAJORANT`) is a different statement and is **not** claimed.
- `IsClosedMap π` is the only global hypothesis; it holds for proper maps (`IsProperMap.isClosedMap`), in particular for quotient maps of upper-semicontinuous decompositions of locally compact spaces onto Hausdorff quotients.
- Proof of `glue_homeomorph`: `H := K.piecewise h π` is continuous (frontier agreement, `ContinuousOn.piecewise`), bijective (`K` saturated, singleton fibres off `K`, `h '' K = π '' K`, injectivity on each side), and a closed map: for closed `C`, a limit point `y` of `π '' (C \ K)` lying in `π '' K` has its fibre inside `K`; since `π` is a closed map and `π ⁻¹' {y}` is disjoint from nothing closed containing `C \ K` unless it meets `closure (C \ K) ⊆ C ∩ closure Kᶜ`, the fibre meets `C ∩ frontier K`, where `H = π`. A continuous closed bijection is open, hence a homeomorphism.
- `nearHomeomorphism_of_nearHomeomorphismRel_subtype` is the bridge from the compact relative criteria (`RelativeBing`, `NullShrinkingRel`, `DefiningSequence`, applied to the compact piece `K → π '' K` with the frontier inside the fixed set) to the global statement.

## Nonvacuity and consumers

- `SupportedIn π ∅` holds for injective `π`; `SupportedIn π univ` holds for compact `X`.
- Consumers: Lemma 8.1 — `K` a compact sub-slab `D² × S¹ × [a, b]` containing the subdecomposition `S`, `π` the quotient by `S`, the compact relative conclusion from `nearHomeomorphismRel_of_definingSequence` on the piece with `A ⊇ frontier K ∪ d ∪ N` (CL-003-RELNULL-2); Theorem 7.4 Addenda B/D and §8 Step 1 on `Y` via `nearHomeomorphism_of_definingSequence` on a compact sub-slab containing the defining sequence. The geometric inputs (`ShrinksInside`, the defining-sequence properties of `{S_n}`) remain open.

## Completion criteria

`tools/lean_check.py --task CL-003-LOCALIZE` on `BingShrinking`, `RelativeBing`, `Localization` (dependency order); all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`; Codex semantic review (in particular of `SupportedIn` and the closed-map hypothesis); handoff.
