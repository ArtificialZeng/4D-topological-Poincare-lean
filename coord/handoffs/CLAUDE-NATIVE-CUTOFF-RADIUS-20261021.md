# CLAUDE handoff — CL-NATIVE-CUTOFF-RADIUS (root dispatch `0c4e981160a1d612751dd1da1ae59a7557470929`)

**Proof commit `23dc99271664521a7370b8139bcccab6c68780a0`.** Scope `research/git_claude/native_cutoff_radius/`; ACK `ded2f17b6`.
- **Source.** `NativeTrajectoryCutoffRadius.lean`.
- **Receipt.** `build/RECEIPT-NCR.md`.
- **Gate.** `build/gate-NCR.txt`: COUNT 7, std3 only, HYPOTHESES-EQUAL across all 29 binders.
- **Build.** `compile-ncr.sh`: own objects : the native `environment.json` `LEAN_PATH`.
- **To consume.** `import NativeTrajectoryCutoffRadius`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.CutoffRadius.exists_native_trajectoryCutoff_with_radius`.

**Inputs.** EXACTLY the hypotheses of `exists_native_trajectoryCutoff`, checked mechanically:
- `[SigmaCompactSpace W]`, `hf`, `F`, `hint`;
- the partition `P₀`/`P₁` of `crit` and `hdisj`;
- `hc`, `hcU`, `hε`, `hεr`, `hcε`;
- `r'` and `hr'`;
- `hnocommon`, no-common-orbit between `P₀`/`P₁` model `r'`-balls for the actual `F`.

**Output.**
```lean
∃ μ : W → ℝ, ∃ ρ : ∀ p ∈ crit, ℝ,
  (∀ p hp, (D.chart p hp).r₀ < ρ p hp ∧ ρ p hp ≤ r' p hp ∧ ρ p hp ^ 2 ≤ 2 * ε) ∧
  ContMDiffOn fiveModel 𝓘(ℝ, ℝ) ∞ μ (g ⁻¹' Ioo a b) ∧ (∀ x, μ x ∈ Icc 0 1) ∧
  (∀ x ∈ g ⁻¹' Ioo a b, (mfderiv fiveModel 𝓘(ℝ, ℝ) μ x) (D.V x) = 0) ∧
  (∀ p hp, p ∈ P₀ → ∀ x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < ρ p hp}, μ x = 0) ∧
  (∀ p hp, p ∈ P₁ → ∀ x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < ρ p hp}, μ x = 1) ∧
  (∀ x ∈ nativeModel.boundary W, g x ∈ Ioo a b → ∀ᶠ y in 𝓝 x, μ y = 0) ∧
  (∀ p hp, p ∈ P₀ → ∀ x ∈ F.throughBall p hp (ρ p hp) c, μ x = 0) ∧
  (∀ p hp, p ∈ P₁ → ∀ x ∈ F.throughBall p hp (ρ p hp) c, μ x = 1)
```

## Notes

- **Proof.** The original proof, verbatim, except that it RETURNS its already-chosen `ρ` (`choose ρ hρ₀ hρr' hρε …`).
  The ball clauses apply `mem_throughBall_of_mem_ball` to the ACTUAL `ρ`-ball directly. The whole-`throughBall`
  clauses come from `hmemA₀`/`hmemA₁` and `hμA₀`/`hμA₁`. `build/diff-vs-original.txt` has the full diff.
- **Honest dependency.** The result still needs the actual `hnocommon`, which the all-pairs geometry supplies when
  specialized.
- **Not claimed.** Lowering or cancellation of critical points, admissible Morse data, collars, Whitney/DET, a
  product, Poincaré. No push.

## Update — the BAND checkpoint (amendment `3b6375e8c`; proof commit `c9dbc5c1453532d93693e6cf1687708e0cc9684b`)

**This is the PRIMARY lowering input.** The global theorem `23dc99271` above is a preliminary checkpoint only.

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.CutoffRadius.exists_native_band_trajectoryCutoff_with_radius`.
`import NativeBandTrajectoryCutoffRadius`; build `compile-ncr.sh`.

**Inputs.** The reference `exists_trajectoryCutoff'` hypotheses, natively:
- `[SigmaCompactSpace W]`, `hf`, `F`, `hint`;
- `{a₂ b₂}`, `ha₂ : a ≤ a₂`, `hb₂ : b₂ ≤ b`;
- `P₀`, `P₁`, `hP` (in-band partition), `hdisj`;
- `hc : c ∈ Ioo a₂ b₂`, `hε`, `hεr`;
- `hsep`, plus the band-qualified `hcε` and `hcne`;
- `r'`, `hr'`;
- the band-qualified `hnocommon`.

**Output.**
```lean
∃ μ ρ, (∀ p hp, r₀ < ρ p hp ∧ ρ p hp ≤ r' p hp ∧ ρ p hp ^ 2 ≤ 2 * ε) ∧
  ContMDiffOn fiveModel 𝓘(ℝ, ℝ) ∞ μ (g ⁻¹' Ioo a₂ b₂) ∧ (∀ x, μ x ∈ Icc 0 1) ∧
  (∀ x ∈ g ⁻¹' Ioo a₂ b₂, (mfderiv fiveModel 𝓘(ℝ, ℝ) μ x) (D.V x) = 0) ∧
  (in-band P₀ ρ-balls: μ = 0) ∧ (in-band P₁ ρ-balls: μ = 1) ∧
  (∀ x ∈ nativeModel.boundary W, g x ∈ Ioo a₂ b₂ → ∀ᶠ y in 𝓝 x, μ y = 0) ∧
  (in-band P₀ throughBalls: μ = 0) ∧ (in-band P₁ throughBalls: μ = 1)
```

**Gate.** `build/gate-NCRB.txt`: COUNT 8, std3 only.

There is no global orbit exclusion outside the band: the outside-band index-0 → `q` good-pair connection is
untouched. Not claimed: lowering or cancellation, admissible Morse data, collars, Whitney/DET, a product, Poincaré.
No push.
