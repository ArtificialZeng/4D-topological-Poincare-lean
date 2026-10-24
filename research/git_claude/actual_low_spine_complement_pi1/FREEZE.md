# Freeze — CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1

Built by `environment/build.py`: Target-001 and Raw-001, both exit 0, zero warnings, std3.
- Command: `TARGET_FREEZE.json`. Generator: `spec/gen_target.py`.
- The official Target is byte-identical to probe run `001-TargetProbe`.
- Imports:
  - claude `fc2b4231c` `ThreeStageMeridianTarget` (`threeStagePrefix`, `lowSpine`, `coreImage`,
    `ThreeStageLowSpineComplement`);
  - `CandidateTargets` (`CoreCassonTarget.NoTerminalVertices`).
- Namespace: `Poincare4D.ActualLowSpinePi1Next`, which opens `ThreeStageMeridian`.

## Frozen objects

- `rootCore_subset_lowSpine T : coreImage T 0 (rootVertex T) ⊆ lowSpine T`. It is proved in the Target: the root core
  is the `rootVertex` member of the depth-0 union in the literal `lowSpine`.
- `lowSpineRootInclusion T : C(ThreeStageLowSpineComplement T, ↥(threeStagePrefix T \ coreImage T 0 (rootVertex T)))`,
  defined as `x ↦ ⟨x.val, x.2.1, _⟩`: the IDENTITY on quotient points (`lowSpineRootInclusion_val`, by `rfl`).
- `lowSpineNonemptyTarget`: `∀ T, NoTerminalVertices T → (threeStagePrefix T \ lowSpine T).Nonempty`.
- `lowSpineSurjectivityTarget`: `∀ T, NoTerminalVertices T → ∀ x, Surjective (FundamentalGroup.map (lowSpineRootInclusion T) x)`.
- `lowSpineInjectivityTarget`: `∀ T, NoTerminalVertices T → ∀ x, Injective (FundamentalGroup.map (lowSpineRootInclusion T) x)`.
- **`lowSpineComplementPi1Target`**:
  `∀ T, NoTerminalVertices T → (threeStagePrefix T \ lowSpine T).Nonempty ∧ ∀ x, Bijective (FundamentalGroup.map (lowSpineRootInclusion T) x)`.

Raw: `exactRaw`, `exactNonemptyRaw`, `exactSurjRaw`, `exactInjRaw` are the literal restatements.

There is no target-π₁, free-basis, homotopy, dual, framing or complement-equivalence premise.
