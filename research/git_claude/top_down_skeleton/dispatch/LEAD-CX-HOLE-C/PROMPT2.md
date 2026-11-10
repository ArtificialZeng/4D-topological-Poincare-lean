# LEAD-CX-HOLE-C, follow-up 1 from the lead (2026-11-11)

Your handoff and report are read: the infrastructure (11 modules, audit 0) is accepted as the basis. The run ended
without `idealHoleC_holds` and without an exhausted strike rule. That is not a finished task. Continue now and do the
assembly; all boundaries of `TASK.md` stay in force. Do not end the run before `idealHoleC_holds` has the exact frozen
type and `AuditIdealHoleC` exits 0, unless a three-strikes rule applies or you can state a concrete mathematical
obstruction (a false step of the plan, with the reason). "Long" is not an obstruction: split it.

Do the seven remaining obligations of your own `REPORT.md` as SEPARATE modules, one officially compiled before the
next, and update `HANDOFF.md` after each (so a later resume continues from the last finished one):

1. `HoleCData` — a structure (or a plain list of hypotheses used verbatim by every later lemma) holding: `r₀`, `δ₀`,
   `Λ` with `lam₁ < Λ`, `Λ < 1 + (2 − r₀)/4`, `(Λ − 1)·gapHalfWidth e < δ₀`, `Λ ≤ 2`; the factor `a`; the chart `k`;
   `ε`; the moduli `η_c`, `η_m` (for `ε/3`); the depth `K` (both faces, both smallness lemmas, tolerance `ε/3`);
   `λlo`, `δ`, `γ`, `s` exactly as in `TASK.md` step 5 and the two node quadruples. One lemma `exists_holeCData`
   produces it for every `ε > 0`. Prove here all numerical facts once: nodes strictly increasing, all nodes in
   `(0, Λ]`, `1` not in either window, slopes `≤ 2`, `4s < η_c`, `γ + 2s < η_m`, `2s ≤ λlo`, `2s ≤ δ`, `2λlo < η_c`,
   `2δ < η_c`, `1 + 2δ ≤ lam₁`.
2. `HoleCFamily` — the chart `Φ i` of an index `i` of `holeCLevelIdx … K` (your `exists_holeCLevelChart` with the
   window of the side of `i`), with: `solidTorus 1 ⊆ (Φ i).source`; the formula `Φ i q = Gc (h q.2.1) (face point)`;
   for `q ∈ solidTorus 1`: the face point is in `faceModel e`, at the level of the face of `i`, of norm `≤ r₀`, its
   spatial part in the model tube of `i`; `h q.2.1` in the window. Convert the finite index set to `Fin n` with
   `Finite.equivFin` exactly as in `idealStageShrink_holds` (`ideal_step_one/source/IdealStageShrink.lean`, last
   theorem).
3. `HoleCDisjoint` — pairwise disjointness of the `Φ i '' solidTorus 1` (injectivity of the parametrization, then:
   different faces → different levels of the face points; different sides → disjoint windows; different tubes →
   disjoint pieces of the model system; same tube, different first steps → `first_step_anti`, `outer_unit_ne`,
   `pathMap_injOn`, as in `chartOf_disjoint` of `IdealStageShrink.lean`), and disjointness from `frontier C`
   (your `HoleCFrontier` lemmas: inside side → interior of `C`; outside side → not in `C`, and `C` is closed).
4. `HoleCEstimates` — the vertical estimate (same face point, ratios `4s`-close, modulus `η_c`) and the slab
   estimate in `Xm` (three steps through `μ := min lam lam₁`, see `TASK.md` step 6), and the two smallness facts in
   `Xc` used below: (apex) ratios `≤ 2λlo` ⇒ any two points `Gc lam X`, `Gc lam' X'` are `< ε` apart (both within `ε/3`
   of the class of the disk); (face) ratios within `2δ` of `1` and face points in one model tube of depth `K` ⇒
   `< ε` apart (`ε/3` three times).
5. `HoleCAlternatives` — for a nontrivial fibre of `a`: by `holeCFactor_radial_fibre` it is
   `{Gc lam Z₀ | Z₀ in the class of X₀}` with `0 < lam ≤ lam₁`, `lam ≠ 1`. Find the face `d` of `X₀`, the model tube
   `r` of depth `K` and the tube `r ++ st :: v` of depth `K + 1` containing the class (model relation at depths `K`,
   `K + 1`; disjointness of pieces), hence the index `i = (d, σ, r, st)` for either side `σ`. Then split on `lam`
   against the two windows: in `[a₁, a₂]` of the inside or outside window → first alternative (`t` from
   `exists_plFun_level`; each class point is `pathMap r (outer st w)`, `w ∈ levelTube (1/64)`, as in
   `piece_subset_chart`); in `[a₀, a₁) ∪ (a₂, a₃]` → second alternative with `S := {q ∈ solidTorus 1 | q.2.1 = t}` and
   the smallness facts of item 4 (ratios of the `s`-slab are within `2s` of `lam`); otherwise (`lam < λlo/2`, or
   `1 − δ/2 < lam < 1 + δ/2`) → third alternative (no chart contains a point of the fibre, by injectivity and the
   windows; diameter `< ε` by item 4). There is no fibre with `lam > lam₁`.
6. `IdealHoleC` — build `HoleCLevelCriterion` from items 2–5, apply your `holeC_pair_of_levelCriterion`, and state
   `theorem idealHoleC_holds : idealHoleCTarget`. Then make `AuditIdealHoleC` pass and update `REPORT.md`,
   `HANDOFF.md`.

If one item fails three official builds, stop that item, but finish every other item first, each under the missing
item as an explicit hypothesis, so that exactly one named statement remains.
