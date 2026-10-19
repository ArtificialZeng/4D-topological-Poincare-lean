# DS-074 COMPLETE (CP1 + CP2 + CP3) — actual interior Morse correction

**Scope**: `research/git_deepseek/DS-074-interior-morse-correction/InteriorMorseCorrection.lean`,
namespace `Poincare4D.ActualInteriorMorseCorrection`.  Packet: integration `2f2678cf`.

## Actual compiler result (official Lean 4.35)

```
python3 …/DS-074-interior-morse-correction/compile.py InteriorMorseCorrection
→ InteriorMorseCorrection EXIT 0
→ build/InteriorMorseCorrection-002.json: exit_code 0,
  source_sha256 = eb4c30b560583b1d4097fec2e4da30bb9b65c1bef96ef6ab244e00c7a0924e41
```
(The scope `environment.json` prepends
`research/git_codex/actual_end_rounding_finite_patch/objects`, needed by CP3 only.)

All owned declarations audited: `contMDiff_interiorCorrection`, `interiorCorrection_eq`,
`isCompact_correctionBall`, `tsupport_subset_correctionBall`, `correctionBall_subset_closedHandle_range`
— each on `[propext, Classical.choice, Quot.sound]` only.

## CP1 — definition, algebra, joint smoothness

```lean
def interiorCorrection (z : X × ℝ) : ℝ :=
  morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D z.2 z.1 -
    (f z.1 - c + q.ε * (1 - 2 * z.2))

theorem interiorCorrection_eq (z) :
    interiorCorrection z = (1 - z.2) *
      (morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ D z.1 - f z.1 - q.ε)
theorem interiorCorrection_at_one (x) : interiorCorrection (x, 1) = 0
theorem contMDiff_interiorCorrection [T2Space X] (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (fun z : X × ℝ => interiorCorrection z)
```
The key reduction `(1-s)·(morseRoundedFunction − f − ε)` is proved by `ring`; joint smoothness follows
from `contMDiff_morseRoundedFunction` with `R₁' := q.R₂` (`q.R₀_R₁`, `q.R₀_nonneg`, `q.R₁_R₂`,
`q.R₂_le`, `q.R₂_smooth`) composed with `contMDiff_fst`.  No boundaryless or new chart input;
`morseSublevelIsotopyFamily`/`morseRoundedFunction` are at universe `Type 0`, matching the actual
`CappedCylinder U`.

## CP2 — compact original chart-ball support

```lean
def correctionBall (D) (q) : Set X := D.χ '' {y | morseNorm (m+1) y ≤ q.R₁}
theorem isCompact_correctionBall : IsCompact (correctionBall D q)
theorem interiorCorrection_eq_zero_of_not_mem (z) (hz : z.1 ∉ correctionBall D q) :
    interiorCorrection z = 0
theorem support_subset_correctionBall (s) : Function.support (fun x => interiorCorrection (x,s)) ⊆ correctionBall D q
theorem joint_support_subset : Function.support (fun z => interiorCorrection z) ⊆ correctionBall D q ×ˢ univ
theorem tsupport_subset_correctionBall [T2Space X] :
    tsupport (fun z => interiorCorrection z) ⊆ correctionBall D q ×ˢ univ
```
Compacntess is the image of `isCompact_morseCollarClosedBall` under `D.χ.continuousOn` (the closed ball
`R₁ < D.R` lies in the chart source); the outside formula is
`morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall`; the topological support is the closure of the
support inside the closed set `K × univ` (`K` compact in a T2 space).

## CP3 — containment in the ORIGINAL closed handle range

```lean
theorem correctionBall_subset_closedHandle_range (A : JointRoundings F c η) (p : InteriorAt c) :
    correctionBall (D := A.DI p) (q := A.qI p) ⊆ range (closedHandle (F.interior.D p.val))
```
Proof: `y ∈` ball ⟹ `morseNorm 5 y ≤ (A.qI p).R₁ < (A.qI p).R₂ < handleRadius (F.interior.D p.val)`
(`q.R₁_R₂`, `A.boundI p.1`), then
`ActualEndRoundingPatch.small_model_mem_closedHandle` gives the statement for the ORIGINAL chart, and
`A.sameI p` rewrites `(A.DI p).χ` to `(F.interior.D p.val).χ`.  This is exactly the input root needs for
disjointness from the original bottom/top boxes; global separation is not rebuilt.  Empty strata are
quantified normally.

## DS073 prose correction (as required)

The actual common cut is `A.cut.δ = A.b/4 = (A.qI/B/T p).ε`, **not** `A.b`; DS073's compiled code and
receipts are unaffected.

## Boundaries

This is the interior local Morse rounding/correction input for the finite same-critical-level three-stratum
smooth patching; it does not prove handle cancellation, the proper product or the original Poincaré theorem.
