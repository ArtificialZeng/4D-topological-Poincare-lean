# DS-157 actual finite physical collar cover

DeepSeek mathematical author (`deepseek-flash/max`). Task
`DS-157-ACTUAL-FINITE-COLLAR-COVER` owns only this directory and branch
`agent/deepseek-4`. This is the exact continuation after the confirmed terminal
`STEP_LIMIT`: all 41 prior steps and counters are retained, no counter was
reset, and the prior runners `85872`/`dsh85873` are confirmed stopped. There is
no overlapping writer. The root copied the successful `/tmp/DS157Test4.lean`
unchanged to `source/ActualFinitePhysicalCollarCover.lean` and preserved all
four scratch versions under `preserved-scratch/`. The root's `LEAN_PATH` repair
merged the actual supplier's missing object paths; it was a setup omission, not
a mathematical failure.

## Inputs preserved

* The actual source is CP1 and CP2 from the root-copied Test4, with no statement
  or proof change. The only permitted non-proof edit is the file-level
  `set_option linter.style.haveILetI false`, which removes the already-known
  `letI` style warning. CP3 is appended after CP2.
* The exact same `F : CofinalFamily R` and original index `n` are retained.
  CP1, CP2 and CP3 keep the same `physicalTail`, `physicalTail_closed`,
  `actualBand`, `frontierInA`, `bottom` and `top` physical markers. No new
  global `G`, cover premise, collar premise or replacement family is selected.
* The only cutoff producer consumed is the supplied, already compiled
  `Poincare4D.ConnellyFiniteCoverLowering.exists_peaked_cutoffs_of_compact_finite_cover`
  from `ConnellyPeakedCutoffs`. Its exact finite cover `(d i).inner` is used
  without adding a desired cutoff family or normalization assumption.

## CP1 and CP2

CP1 `exists_physical_closed_collar_patch` proves, for each actual frontier
point, a `ClosedCollarPatch` into the same actual band with the frontier,
bottom and top marker equivalences.

CP2 `exists_finite_physical_collar_cover` proves the finite same-`F`/same-`n`
cover: `m`, `centers`, `d`, the open-inner cover, and the frontier, bottom and
top marker properties. The real first build (`-001`) returned exit 0 with only
the known `letI` style warning at CP2 line 65; after the permitted linter
setting and CP3, the final real build (`-002`) is exit 0 with an empty log.

## CP3

`exists_actual_finite_physical_collar_cover` repeats the CP2 package and adds
one same-index cutoff family. The exact final result order is:

1. `m : ℕ`
2. `centers : Fin m → frontier (physicalTail F (n+1))`
3. `d : ∀ i, ClosedCollarPatch (physicalTail F (n+1))
   (physicalTail_closed F (n+1)) (actualBand F n) (centers i)`
4. `∀ b, ∃ i, b ∈ (d i).inner`
5. frontier marker equivalence for every `i`, `z`
6. bottom marker equivalence for every `i`, `z`
7. top marker equivalence for every `i`, `z`
8. `∃ l : Fin m → C(frontier (physicalTail F (n+1)), ℝ)`, with
   `∀ i, tsupport (l i) ⊆ (d i).inner`,
   `∀ i b, l i b ∈ Icc (0:ℝ) 1`, and
   `∀ b, ∃ i, l i b = 1`.

The proof obtains the CP2 witnesses, installs the true compactness of the
actual frontier from `physicalFrontier_isCompact`, and applies the supplied
peaked-cutoff producer to `(fun i => (d i).inner)` with
`(fun i => (d i).inner_open)` and the CP2 cover. The producer's eventual-one
witness is not needed in the final statement; the three stated cutoff
properties are exposed. This is the complete CP3 work; no predecessor math was
redone.

## Build and audit evidence

* Official Lean 4.35.0, `autoImplicit=false`, `maxHeartbeats=8000000`.
* Final real main build `build/ActualFinitePhysicalCollarCover-002.json`:
  exit 0, empty log
  `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`,
  source sha256
  `d96819e6d7863f91a665d093a174f3a5ffc0a5a256158e7b0cb69245db59b133`,
  olean sha256
  `695db7bd24e120ea1e748e3aa22f21a123512c4a00b1a33b7fbae52ef568d9d0`.
* ONE final all-owned audit `build/Audit-001.json`: exit 0, source sha256
  `f5bd8a2c00ebf3de487a525cf2af97de87f6a7eddca3cf4716e2208236844678`,
  log sha256
  `e7cd7fb1bfec09d07c86077fe4f967b1530993224c8b2f577818bd30b017bafe`.
  The all-owned scan reports `MODULE ActualFinitePhysicalCollarCover 8`,
  `COUNT 8`, `STD3 #[propext, Classical.choice, Quot.sound]`, and no owned
  axiom declaration, `sorry`/`admit`, `unsafe`, `partial` or
  `implementedBy`. The eight module constants are the three named source
  theorems plus five compiler-generated auxiliary declarations; the audit
  log records every name and its standard-three dependency set. Three
  critical `#print axioms` (CP1, CP2, CP3) all return
  `[propext, Classical.choice, Quot.sound]`; the exact final `#print` confirms
  the result order above.
* Source hashes are recorded in `READY_FOR_COMMIT.json`. No object or cache
  files are part of the handoff list.

## Scope

This packet asserts only the actual finite physical collar cover and its
same-index peaked cutoffs on the same original `F`, `n` and actual band. It does
not assert a global collar, a product homeomorphism, shell-manifold or rounding
structure, relative exchange, Whitney/DET, or the original Poincare theorem.
Root owns Git handling, integration and independent semantic acceptance; no
root acceptance is claimed here. The original Poincare theorem remains
incomplete.

Status: AUTHOR_COMPILED. Root host Git handles the exact commit.
