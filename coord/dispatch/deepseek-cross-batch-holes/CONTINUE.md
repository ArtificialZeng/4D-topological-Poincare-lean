# DS059 checkpoint 3 continuation — same authorized module goal

Root has received actual compiled checkpoints 1 and 2 at 821c267a / 1f0e91ad.
Continue checkpoint 3 now in the same scope. No repeat review of checkpoints1/2.
The unfinished compiler repairs are ordinary authorized work. Do not stop with
another status-only response while the exact repair route is available.

1. At the start of the proof introduce `let I := Σ n : ℕ, TopFaces (g n).S (g n).L`.
   Use `Set I`, `i : I`, and `Sigma.mk n s : I` in set-builders instead of nesting
   the dependent sigma binder repeatedly. Define the predicate with an explicit
   type annotation if the parser still finds the inner binder ambiguous.
2. Destructure `i` and `j` before comparing their first projections:
   `rintro ⟨ni, si⟩ ⟨nj, sj⟩ hij`; split `h : ni = nj`, then `subst nj`.
   In the equal-index branch use `(d ni).separated2` and derive `si ≠ sj`
   by `intro hs; subst sj; exact hij rfl`. No cast-heavy Sigma.ext is needed.
3. For local finiteness, use the actual `hlf x` finite set of batch indices.
   Each finite fiber contributes the IMAGE of its finite univ under Sigma.mk:
   `(Set.finite_univ : (Set.univ : Set (TopFaces ...)).Finite).image
     (fun s => (Sigma.mk n s : I))`.
   The draft's final `finite_univ.subset` does not prove finiteness of that image.
   Install `Finite (TopFaces ...)` from `(d n).finiteFaces.to_subtype` first.
4. A point `(n,s)` whose carrier meets u witnesses the batch union T n meets u:
   choose the SAME point y, show y∈T n via `mem_iUnion.mpr ⟨s,hy⟩`, retain hyu.
   The draft's nested tuple mixing s and y must follow this actual membership type.

Keep the exact sigma-family statement. Compile the repaired module and inspect
actual remaining errors; none of these repairs changes a mathematical premise.
Record final proof SHA and handoff after all three checkpoints are complete.
The existing whole-goal history stays intact; no reinstall, restart or permission
change is needed. Root checks actual activity at the five-minute cadence.
