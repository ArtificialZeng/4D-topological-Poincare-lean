# Actual small torus lift — complete bounded deliverable

`SmallTorusLift.lean` compiles in official Lean 4.35.0 with **no warnings or errors**. The native `Lean.collectAxioms` audit passes **all 77 declarations owned by the compiled module**, including generated declarations, with only `propext`, `Classical.choice`, and `Quot.sound`. No frozen/native/shared file was modified; no additional research-object prefix is needed.

The main theorem is:

```lean
EdwardsKirbyPeriodization.SmallTorusLift.exists_small_lift
```

It starts with exactly an arbitrary topological parameter space `P`, a family `H : P → (T4 ≃ₜ T4)`, joint forward and inverse continuity, and a parameter `p₀` satisfying `H p₀ = Homeomorph.refl T4`. Here `T4 := Fin 4 → AddCircle (8 : ℝ)` and `E4 := Fin 4 → ℝ` with the native sup norm. There is no separation assumption on `P`, no Euclidean lift input, and no real displacement representative input.

The result constructs an open set `U` containing `p₀` and actual `F : U → (E4 ≃ₜ E4)` with:

- Joint forward and inverse continuity.
- `cover (F p x) = H p.1 (cover x)` and the corresponding inverse agreement.
- `‖F p x - x‖ < 1` and `‖(F p).symm x - x‖ < 1` for every parameter and every Euclidean point.
- `F ⟨p₀, hp₀⟩ = Homeomorph.refl E4`.
- Forward and inverse equivariance under every integer period-eight lattice vector.

## Construction and exact identities

`smallChart` is the actual `AddCircle.openPartialHomeomorphCoe 8 (-4)` restricted to `(-1,1)`. Its target is open and contains zero. The explicit set

```lean
parameterSet H = {p | ∀ z i, H p z i - z i ∈ smallChart.target}
```

is proved open in `isOpen_parameterSet`, using compactness of the whole native four-torus and joint continuity. `base_mem_parameterSet` proves it contains `p₀` from the identity hypothesis. Thus the uniform small-chart condition is produced, not assumed.

`displacement H p z i := smallChart.symm (H p.1 z i - z i)` is jointly continuous and has coordinate absolute values, hence sup norm, strictly below 1. The explicit formulas are:

```lean
forward H p x  = x + displacement H p (cover x)
backward H p y = y - displacement H p ((H p.1).symm (cover y))
```

`backward_forward` and `forward_backward` prove the two exact identities on all of `E4`. `lift` uses these identities and the established continuities to construct the homeomorphism. `lift_apply` and `lift_symm_apply` retain the formulas literally.

The separate theorem `forward_eq_of_small_representative` proves equality with another real point `y` when its covering agrees and `|y i - x i| < 1`. It is only a downstream comparison lemma for central agreement with the original Euclidean embedding. The lift producer does not use that lemma or its small-representative hypothesis.

## Concrete existing consumer

The read source `research/parallel_codex/edwards_kirby_periodization/CylinderTorusHomeomorph.lean` supplies `cylinderTorusHomeomorph` with `m = 3` on `Circle8 × (Fin 3 → Circle8)`; its source already supplies both joint directions and the identity parameter.

This deliverable includes `ProductTorus`, `torusSplit : T4 ≃ₜ ProductTorus`, and `reindexFamily`. The coordinate split is explicitly `(z 0, fun i => z i.succ)` with inverse `Fin.cases`; both continuities are proved. For the actual cylinder family `K`, use:

```lean
exists_small_lift (reindexFamily K)
  (continuous_reindexFamily K hK)
  (continuous_reindexFamily_symm K hKInv)
  p₀ (reindexFamily_base K p₀ hK₀)
```

Here `hK` is obtained from the existing `cylinderTorusMap.continuous` and `cylinderTorusHomeomorph_apply`; `hKInv` from `cylinderTorusInverse.continuous` and `cylinderTorusInverse_eq_symm`; and `hK₀` from `cylinderTorusHomeomorph_eq_refl_at`. The root owns that integration. No cylinder, alpha, or canonical theorem was edited or re-proved here.

The next supported-extension step can use the constructed `lift` and uniform bound directly. Its compactification seam continuity, support, and the original embedding's central agreement remain parent-project work. This result does not claim the full Edwards–Kirby deformation theorem or the topological four-dimensional Poincaré formalization is complete.

## Reproduction and evidence

From this directory:

```sh
python3 compile.py SmallTorusLift.lean
python3 compile.py Audit.lean
```

`compile.py` uses the exact official compiler, the recorded native `LEAN_PATH` plus only this directory's `objects` prefix, and an explicit local `-o` path. `Audit.lean` imports the compiled module, enumerates declarations by owning module (not namespace), calls native `collectAxioms` on every one, rejects unapproved axioms/unsafe declarations, and writes `axiom_audit.json`.

- `environment.json`: exact compiler, path, and build directory.
- `SmallTorusLift.log`: clean whole-source compilation log.
- `Audit.log` and `axiom_audit.json`: complete audit outcome and per-declaration dependencies.
- `SmallTorusLift.lean.sha256`: final source hash.
- `verification.json`: source/object hashes, assumptions, outputs, provenance, and verification record.

There are no remaining obligations within the assigned small-lift statement.

## Resume verification

The same task resumed under `gpt-6.1-sol` with `model_reasoning_effort=max`, as recorded in `process.json`. The completed source and object hashes match the saved verification record, and the clean compiler log and complete 77-declaration native audit remain consistent. All Lean sources and original build evidence were preserved. `resume_verification.json` records these checks; root retains canonical integration. The original Poincaré formalization remains incomplete.
