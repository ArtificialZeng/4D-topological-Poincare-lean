# LEAD-CX-PCOLL-A2 R2 — partial result; construction blocked

Date: 2026-11-13. Lead: Claude. All writes stayed in this scope. No network, sub-agents, Git mutations, environment edits, toolchain changes, or dependency builds. Every Lean run used the authorized official/probe wrapper. No module exceeded three official attempts.

## Exact status

`Poincare4D.ParentCollarLead.pcollA2TargetR2_of_junction` is **NOT PROVED and is not declared**. No `ParentCollarR2` was constructed. The original `poincare_4d_topological` remains INCOMPLETE.

Four support modules compile and pass a throwing transitive audit. There are 18 hand-written support theorems; the audit counts 59 owned declarations and 40 theorems including generated structure declarations. The failed candidate is explicitly excluded from this accepted set.

## Proven statements and hypotheses

1. `PCA2.exists_profile_small (δ L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ)` gives `∃ lam, IsProfile lam δ L κ`. It uses the accepted `RevPC.exists_profile` and positive scaling. No junction assumption.
2. `PCA2.exists_small_data` requires exactly `0 < δ`, `δ < 1/16`, `0 < η`, `0 < c`, `0 < ε₀`. It chooses a profile with `0 < L ≤ 1/4`, `L ≤ c`, positive bound κ with `κ ≤ c*η` and `κ/η < 1/8`, and a positive ε with `ε ≤ ε₀`, `ε < δ`, `δ+ε ≤ 1/16`, `ε+κ ≤ η`.
3. `PCA2.target_iff_nonempty` is unconditional:
   `pcollA2TargetR2 ↔ ∀ n sign k N, Nonempty (ParentCollarR2 sign k N)`.
   `PCA2.exists_width_le` assumes an existing actual collar P and `0 < ε₀`; the restricted collar has width ≤ ε₀ and exactly the same G. This does not produce the first collar.
4. **Final conditional preparation theorem:**

```lean
PCA2.prepare_junctions
  (hJ : pcollA3JunctionTargetR2) (negative : Bool)
  (δ ρ ε₀ : ℝ) (hδ : 0 < δ) (hδρ : δ < ρ)
  (hρ : ρ < 1 / 16) (hε₀ : 0 < ε₀) :
  Nonempty (PCA2.JunctionPreparation negative δ ρ ε₀)
```

Its hypothesis list is exactly the junction target plus the four displayed numerical inequalities. There is no collar-existence assumption hidden in this preparation. It supplies a shared scalar η₀ < 9/1000, all the scalar/profile bounds above, and both analytic junction certificates at their separately chosen scales `box j`. It does **not** assert those certificates at the common scale on the full box.

5. `PCA2.shared_half_inj` assumes a `JunctionPreparation P`. The cone with cutoff parameter P.η₀ is injective on `jBoxR2 j δ ρ (P.η₀/2) ∩ {q | q.1.im ≤ 0}`. Scale equality holds there because both cutoffs equal one. It does not cover the cutoff transition annulus.
6. `PCA2Formula` proves the profile nonnegativity/depth bound, the inner-half cutoff equality, and exact equality of the redesigned cone with `jOut` on the nonlocal side and `jLocalR` sufficiently far on the local side. All are explicit formula statements, not block embedding claims.

## Official builds

Receipt exit codes, not shell pipeline exit codes:

| Module | Attempt: official exit | Lines | Latest receipt | Latest source matches receipt |
| --- | --- | --- | --- | --- |
| `PCA2Profile` | 001: 1, 002: 0 | 82 | `build/PCA2Profile-002.json` | True |
| `PCA2Formula` | 001: 1, 002: 0 | 100 | `build/PCA2Formula-002.json` | True |
| `PCA2Width` | 001: 0 | 39 | `build/PCA2Width-001.json` | True |
| `PCA2Junction` | 001: 1, 002: 1, 003: 0 | 116 | `build/PCA2Junction-003.json` | True |
| `PCA2Candidate` | 001: 1, 002: 1, 003: 1 | 99 | `build/PCA2Candidate-003.json` | True |
| `PCA2Audit` | 001: 1, 002: 0 | 71 | `build/PCA2Audit-002.json` | True |

No watchdog kills. Successful receipts match the current exact source bytes. Earlier attempts and their exact source snapshots remain in build/. Probe runs are diagnostic only.

`PCA2Audit-002.log` reports:

```
PCA2_PARTIAL_AUDIT_PASS modules=4 owned=59 theorems=40 closure=42753 axioms=[propext, Quot.sound, Classical.choice]
```

The throwing audit checks all owned declarations (including private/generated declarations) from the four successful modules, rejects nonstandard axioms and disallowed implementation mechanisms, traverses the full constant closure, verifies the source-input hash manifest, and type-checks the exact preparation/restriction statements. It intentionally does not claim an A2 audit pass. `INPUTS.sha256` records the accepted sources read by this task.

## Why the candidate stopped

`PCA2Candidate` failed official attempts 001/002/003 and is frozen at its third-attempt source. Latest error: line 37 references nonexistent `Metric.mem_closedBall_zero_iff.mpr`. The likely local repair is the unqualified `mem_closedBall_zero_iff.mpr` used in accepted dependency sources; it has NOT been compiled here. No fourth attempt was made.

The candidate is a phase-reduced piecewise map with the intended core/local/cone/outside branches, totalized by a fallback at membership failures. The periodicity and attaching-trace scripts are present but have no successful module receipt, and therefore are NOT counted as proved deliverables.

Even after repairing that name, all fallbacks must be excluded on the parent domain. Full pinned formula proofs, transition-annulus control at one common scale, global separation/injectivity, boundary and tube/outer separation, phase-window open embeddings, and canonical smooth compatibility remain open. The accepted local analytic results do not by themselves provide these global statements. No counterexample to A2 or A3 has been established.
