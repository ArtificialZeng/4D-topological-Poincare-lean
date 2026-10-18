# Independent peer review: chart-local extension

**PASS.** Frozen source `research/topological_chart_extension/ChartLocalExtension.lean`,
SHA-256 `525b965775b0596a13bd765831573e8ad9a338336f27db0ac1d7ebac7f28e796`.
I did not author this source or its Tietze/closed-trace construction, and made
no source edits. Official Lean 4.35 fresh full-source checking and all five
public axiom queries succeed with no warnings; only the three standard axioms
occur. Seven source/pin hashes are unchanged. The independent commands,
environment and raw logs are in this dedicated peer directory.

The full contract was checked against the proof:

1. The actual homeomorphism `e : Rⁿ ≃ₜ range φ` is obtained from the open
   embedding. The map from the closed set is first codomain-restricted to that
   actual range and then composed with **`e.symm`**, giving its Euclidean
   coordinates. Tietze for the finite real product is transported to the
   Euclidean `PiLp` model in the correct direction by `PiLp.homeomorph`.
2. Tietze extends the coordinate map on the whole normal ambient `Z`.
   Composing with the original `φ` constructs the actual whole-ambient target
   map. Its entire image lies in `range φ`. The exact restriction equation
   recovers the original target map using `e.apply_symm_apply`; there is no
   assumed extension or inverse coordinate map.
3. In the arbitrary target-neighborhood lemma, the canonical local chart is
   chosen with **its whole range inside the prescribed open `U`**. The open
   inverse image of that range under the original closed-domain map is lifted
   to an ambient open `O`. Normality, plus T1 for the closed singleton, produces
   an open `V` with `a∈V` and `closure V⊆O`.
4. The extension domain is precisely the **closed ambient set**
   `K=A∩closure V`, not the usually nonclosed trace `A∩V`. Restricting the
   original map to this subtype is continuous, and its values lie in the
   chart by the exact induced-topology equation for `O`. Applying the first
   theorem therefore gives equality on every point of this closed trace.
5. The result is stronger than agreement just on `A∩V`: it agrees on
   `A∩closure V`. The shorter local lemma uses `V⊆closure V`. The puncture
   consumer provides its actual open-subset Euclidean atlas; normality/T1
   concern only the extension-test ambient `Z`.

These statements assert an actual (potentially different) ambient map near
**each individual closed-domain point**. They do not supply a single extension
on a neighborhood of all of `A`, agreement between different local extensions,
or a global ANE/CW-domination theorem. The source documentation preserves this
boundary. No mathematical repair was identified.
