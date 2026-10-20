# DS-154: thinned physical kernels

Mathematical author DeepSeek (deepseek-flash), consuming the root geometry,
producer API and proof route. The actual physical-tail and one-step-kernel
inputs are the already compiled `CofinalPhysicalHalfhandles` results of Codex
commit `1cb323e4af1420e0460fa9f961f2d49fe3cee43b`; the same `F`/`f`/`E`
compact-exhaustion terminal is the already host-committed DS153
`ActualPhysicalCompactCuts` of commit
`a45b075241dd5180dddf67109c5d1751bf4dc478`. Neither producer source was
rebuilt, and no project topology was reproved here.

Freedman 1982, pp. 440-441 (`research/sources/freedman1982.txt` lines
3465-3510) records that protected nested end neighborhoods allow level
thinning. The present narrow theorem is the honest component-kernel
consequence of that picture under a cofinal subsequence: it preserves the
already existing physical end-kernel controls when the compact-exhaustion
reindexing replaces the adjacent original levels `n, n+1` by the actual
thinned adjacent levels `f n, f (n+1)`. It is not a new end-neighborhood or
frontier construction; the root owns the full physical frontier atlas and
relative exchange in disjoint active scopes.

## Result

The module `ThinnedPhysicalKernels` (namespace
`Poincare4D.ThinnedPhysicalKernels`) imports only
`CofinalPhysicalHalfhandles` and DS153 `ActualPhysicalCompactCuts`. It uses
the ordinary helpers `physicalTail`, `endTrace`, `endToTail` and
`componentMap` by explicit application; they are not `F`-record fields.

* **CP1.** `physicalTailInclusion F hmn` is the actual monotone physical-tail
  inclusion with the point literally preserved. For ANY `F : CofinalFamily R`,
  ANY `f : ℕ → ℕ` and ANY `hf : StrictMono f`,
  `thinnedEndToPrevious F f hf e n` is a genuine map
  `C(endTrace F e (f(n+1)), endTrace F e (f n))` with value `x.val`
  preserved; its membership proof is exactly
  `physicalTail_antitone F (hf.monotone (Nat.le_succ n)) x.property`.
  `ThinnedKernelControl F f hf e n` is the same component-kernel implication
  as the physical one-step predicate, with the same `endToTail` at
  `f(n+1)` and the thinned predecessor map at `f n`.
* **CP2.** `bottom_thinned_kernel F f hf n` and `top_thinned_kernel F f hf n`
  prove the kernel control for the bottom and top protected ends. Given
  classes with equal images under `endToTail` at level `f(n+1)`, strict
  monotonicity gives `f n + 1 ≤ f(n+1)`; the actual inclusion
  `physicalTail F (f(n+1)) -> physicalTail F (f n + 1)` pushes the component
  equality covariantly. Actual representatives are rebuilt in
  `endTrace F e (f n + 1)`, and the existing
  `bottom_next_kernel_joined`/`top_next_kernel_joined` at the single original
  level `f n` yields `JoinedIn (endTrace F e (f n)) x.val y.val`. The desired
  thinned predecessor component equality then follows from
  `CofinalFamily.component_eq_of_joinedIn`. No equality is reflected into a
  smaller space, and no local path connectedness or pi0 injectivity is
  assumed. The map square closes by definitional equality of subtype values
  through the existing `componentMap_mk` reduction.
* **CP3.** `exists_original_thinned_physical_compact_control R` returns the
  SAME `F : CofinalFamily R`, the SAME strictly increasing `f` with `f 0 = 0`
  and the SAME actual `CompactExhaustion E` selected by DS153, with
  `E n = closure ((physicalTail F (f n))ᶜ)` and compact actual shells
  `actualShell F (f m) (f n)`. At every `n` it adds the two genuine thinned
  physical kernels `bottom_thinned_kernel` and `top_thinned_kernel`, together
  with the original `physical_compact_proper_collapse F (f n)`. No extra
  premise is added on `R`, and `f 0 = 0` and `hf` remain outputs.

## Compilation and audit evidence

`build/ThinnedPhysicalKernels-001.json` is the root's import-only scaffold: it
is successful but is NOT a mathematical result.
`build/ThinnedPhysicalKernels-002.json` and
`build/ThinnedPhysicalKernels-003.json` are the first two real compile
attempts at CP1/CP2; both exited `1` on a localized presentation mismatch in
the covariant map square and are not results.
`build/ThinnedPhysicalKernels-004.json` is the first successful real
full-module compile of CP1, CP2 and CP3.
`build/ThinnedPhysicalKernels-005.json` is the FINAL real primary
full-module build: exit `0`, source hash before = after =
`4940761b079f9e23800cc944f3332bb34eb136a2b9f8b67497bac41d7ed779d2`, and an
empty log (SHA-256 of the empty file). It is not import-only.

ONE final all-owned audit, `build/Audit-001.json`: exit `0`. It scanned ALL
12 owned constants of module `ThinnedPhysicalKernels` (6 public declarations
plus the 6 internal proof helpers generated for the two structure-valued
definitions). Every owned constant has transitive axiom set exactly
`[propext, Classical.choice, Quot.sound]`; there is no private owned
declaration, no owned axiom declaration, and no `unsafe`, `partial` or
`implementedBy` declaration. The audit log also contains `#print axioms` for
`physicalTailInclusion`, `thinnedEndToPrevious`, `ThinnedKernelControl`,
`bottom_thinned_kernel`, `top_thinned_kernel` and
`exists_original_thinned_physical_compact_control`, all reporting the same
standard three axioms.

## Scope

This is component-kernel preservation for actual adjacent thinned physical
levels, feeding the protected-shell/cofinal-exchange input. It is not
individual-level pi0 injectivity, not a new geometric supplier or
independent exhaustion, not a shell-manifold, rounding, collar or relative
handle exchange, not Whitney/DET, not a proper product and not the original
Poincare theorem. The full original Poincare theorem remains incomplete and
root owns the actual frontier geometry.
