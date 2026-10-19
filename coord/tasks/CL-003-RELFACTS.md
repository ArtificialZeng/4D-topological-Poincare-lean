# CL-003-RELFACTS — Facts 7.1 and 7.2 with relative control (compact form)

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003-RELATIVE** (submitted). §7 toolbox for the three-stage factoring of §8 with control on the disks (Stages 1–4, Addenda C/E).
- Dependencies: `CL-003-RELATIVE` (imports `RelativeBing`: `NearHomeomorphismRel`).
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-RELFACTS/`, `coord/tasks/CL-003-RELFACTS.md` (+ `coord/handoffs/CL-003-RELFACTS-*.md`).
- Source: Freedman 1982 §7, pp. 421–422 (Fact 7.1: compositions of ABH maps are ABH; Fact 7.2 with its proof `q' ∘ p'⁻¹`), Corollary 7.1 (p. 421, approximations agreeing with the map over a closed set), §8 Stages 1–4 and Theorem 7.4 Addenda C/E (pp. 424–425, 429–431), where the three-stage factoring is combined with "the approximations may be taken to be the identity on …".

## Exact Lean targets (namespace `Poincare4D.BingShrinking`, file `RelativeFacts.lean`)

```lean
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- Fact 7.1 with relative control (compact `Y`). -/
theorem NearHomeomorphismRel.comp [CompactSpace Y] {f : X → Y} {g : Y → Z} {A : Set X}
    (hg : NearHomeomorphismRel g (f '' A)) (hf : NearHomeomorphismRel f A) :
    NearHomeomorphismRel (g ∘ f) A

/-- Fact 7.2 with relative control (compact `Y`). -/
theorem nearHomeomorphismRel_of_comp_eq [CompactSpace Y] {p : X → Y} {q : X → Z} {r : Y → Z}
    {A : Set X} (hr : Continuous r) (hq : q = r ∘ p) (hp : NearHomeomorphismRel p A)
    (hqn : NearHomeomorphismRel q A) : NearHomeomorphismRel r (p '' A)
```

`NearHomeomorphismRel f A` (CL-003-RELATIVE): for every `ε > 0` a homeomorphism `e` with `dist (f x) (e x) < ε` and `e = f` on `A`.

## Faithfulness notes

- Freedman's proofs (uniform continuity of `e` resp. `r` on the compact `Y`, then `e ∘ e'` resp. `q' ∘ p'⁻¹`) carry the agreement condition through: `e (e' a) = e (f a) = g (f a)` and `q' (p'⁻¹ (p a)) = q' a = q a = r (p a)` for `a ∈ A`. `X` need not be compact.
- With `A = ∅` these are the canonical `NearHomeomorphism.comp` and CL-003-RELATIVE's `nearHomeomorphism_of_comp_eq`.
- Compact constant-ε setting (majorant form: `CL-003-MAJORANT`).

## Nonvacuity and consumers

- `f = id`, `g = id`, any `A`.
- Consumers: §8 factoring `α = α₃ ∘ α₂ ∘ α₁` with control on the disks `dᵢ` (Lemma 8.1, Stages 1–4); Theorem 7.4 Addenda C/E.

## Completion criteria

`tools/lean_check.py --task CL-003-RELFACTS` on `BingShrinking`, `RelativeBing`, `RelativeFacts`; all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`; Codex semantic review; handoff with page references.
