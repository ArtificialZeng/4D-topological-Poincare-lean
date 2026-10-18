import Poincare4D.BasicTopology
import Poincare4D.PunctureContractibility
import Poincare4D.EndNeighborhoods
import Poincare4D.Endpoints

/-!
# Critical-path skeleton (advisory, 2026-10-17)

**NOT FOR SUBMISSION. THIS FILE CONTAINS `sorry` ON PURPOSE.**

This module is an *accounting device*, not a proof. It exists so that the
distance between the current canonical library and the benchmark statement is a
checkable Lean fact rather than a prose estimate.

What is proved here with no gap:

* `poincare_4d_topological_of_recognition` — the **entire** benchmark statement,
  assuming only `recognition_R4`.

What is assumed here (`sorry`):

* `recognition_R4` — Freedman 1982, Corollary 1.2 (printed p. 366):
  a contractible topological 4-manifold which is simply connected at infinity is
  homeomorphic to `ℝ⁴`.

Consequence, mechanically checkable: **`recognition_R4` is the unique remaining
gap of the outer chain.** Every other step of the outer chain is already a real
theorem of the canonical library (`BasicTopology`, `PunctureContractibility`,
`EndNeighborhoods`, `Endpoints`). Any new module that cannot be traced to a
hypothesis of `recognition_R4` (or of its Layer-2 refinement below) is not on
the critical path.

Layer 2 refines `recognition_R4` into two independent statements, exactly one of
which is classical and finishable today (`brown_monotone_union`), the other
being the genuine 4-dimensional content (`engulfing_R4`).

Verified: `lake env lean` on Lean 4.35.0 / Mathlib 56a0058, see
`verification.json` next to this file. Diagnostics are exactly three
`declaration uses 'sorry'` warnings (`recognition_R4`,
`brown_monotone_union`, `engulfing_R4`) and nothing else.

Because of those three, every theorem here depends on `sorryAx`. This file must
never be imported by `Poincare4D.lean` or by any submission build.
-/

noncomputable section
set_option autoImplicit false

open Set Metric TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D
namespace CriticalPath

universe u

/-! ## Layer 1 — the outer chain -/

/-- Freedman 1982, Corollary 1.2 (printed p. 366). The only gap of Layer 1.

Hypotheses are exactly what the canonical library already produces for the
puncture of the benchmark manifold: Hausdorff, second countable, charted over
`EuclideanSpace ℝ (Fin 4)`, contractible, simply connected at infinity. No
smooth structure, no handle decomposition, no compactness, and no engulfing
property may be added here: each would have to be derived from these five. -/
theorem recognition_R4
    (P : Type u) [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Euclidean4 P] [ContractibleSpace P]
    (hinf : SimplyConnectedAtInfinity P) :
    Nonempty (P ≃ₜ Euclidean4) := by
  sorry

/-- The complement of a point in a charted space is charted. This is the
bridge instance the canonical library is missing: without it `recognition_R4`
cannot even be *applied* to the puncture. -/
instance punctureChartedSpace {M : Type u} [TopologicalSpace M] [T1Space M]
    [ChartedSpace Euclidean4 M] (p : M) :
    ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
  TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩)

/-- **The benchmark statement, modulo `recognition_R4` alone.**

Nothing else is assumed. Compare `problem.md`: the hypotheses and the
conclusion are the frozen ones, with `_h` renamed `h`. -/
theorem poincare_4d_topological_of_recognition
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) :
    Nonempty (M ≃ₜ Sphere4) := by
  have : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  have : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  -- `M` is nonempty because `S⁴` is, so a puncture point exists.
  let q : Sphere4 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let p : M := h.symm q
  have : ContractibleSpace ({p}ᶜ : Set M) :=
    contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  obtain ⟨e⟩ := recognition_R4 ({p}ᶜ : Set M)
    (simplyConnectedAtInfinity_compl_singleton_of_homotopyEquiv_sphere4 h p)
  exact nonempty_homeomorph_sphere_of_euclidean_puncture p e

/-! ## Layer 2 — refinement of `recognition_R4`

Layer 2 is a *restructuring*, not a weakening: `engulfing_R4` in dimension four
is as deep as the disc embedding theorem. Its value is that it isolates all the
four-dimensional content in one statement about open embeddings of `ℝ⁴`, and
leaves a classical, self-contained, already-finishable theorem
(`brown_monotone_union`) as the only other ingredient. -/

/-- An open subset homeomorphic to `ℝ⁴`. -/
def IsOpenCell {P : Type u} [TopologicalSpace P] (U : Set P) : Prop :=
  IsOpen U ∧ Nonempty (U ≃ₜ Euclidean4)

/-- M. Brown, *The monotone union of open n-cells is an open n-cell*,
Proc. Amer. Math. Soc. **12** (1961), 812–814.

Three printed pages, dimension-free, no four-dimensional input. Proved from
Brown's own inverse-limit approximation theorem, for which the canonical
library already has the matching machinery (`ClosedRelation`,
`FiniteShrinking.NearHomeomorphism`, `AlternatingShrinking`). **This is the
recommended immediate target: it is on the critical path of Layer 2 and needs
nothing that does not already exist.** -/
theorem brown_monotone_union
    {P : Type u} [TopologicalSpace P] (U : ℕ → Set P)
    (hmono : Monotone U) (hcell : ∀ n, IsOpenCell (U n))
    (hcover : ⋃ n, U n = Set.univ) :
    Nonempty (P ≃ₜ Euclidean4) := by
  sorry

/-- Nested four-dimensional engulfing. **This is the real gap.**

Note the shape: `U ∪ K ⊆ V`, not `K ⊆ V`. The un-nested form
`∀ K, IsCompact K → ∃ V, IsOpenCell V ∧ K ⊆ V`
does *not* chain into `brown_monotone_union`: the closure of an open cell in `P`
need not be compact, so there is no way to absorb the previous cell into the
next compact set. See `GUIDANCE.md` §2.1.

In dimension ≥ 5 this is Stallings/Newman engulfing by general position. In
dimension four the set to be engulfed carries a 2-dimensional spine, the
relevant general position is codimension two, and the Whitney trick is exactly
what fails — so a proof of `engulfing_R4` *is* a proof of a disc embedding
theorem. It must not be assumed as a structure field or an extra hypothesis of
the benchmark. -/
theorem engulfing_R4
    (P : Type u) [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Euclidean4 P] [ContractibleSpace P]
    (hinf : SimplyConnectedAtInfinity P)
    (U : Set P) (hU : IsOpenCell U) (K : Set P) (hK : IsCompact K) :
    ∃ V : Set P, IsOpenCell V ∧ U ∪ K ⊆ V := by
  sorry

/-!
### Routine side conditions for Layer 2

Two further facts are needed to run the Layer-2 recursion. Both are routine and
are deliberately *not* stated as gaps here, to keep the gap count honest:

* every point of a charted 4-manifold lies in an open cell (take a chart ball
  and `OpenPartialHomeomorph.univBall`);
* `P` admits a `CompactExhaustion` (`ChartedSpace` gives
  `LocallyCompactSpace`, which with `SecondCountableTopology` gives
  `SigmaCompactSpace`, then `CompactExhaustion.choice`).

Given those, `recognition_R4` follows from `engulfing_R4` and
`brown_monotone_union` by the recursion `U 0 :=` a cell around a basepoint,
`U (n+1) :=` the cell engulfing `U n ∪ exhaustion n`.
-/

end CriticalPath
end Poincare4D

#print axioms Poincare4D.CriticalPath.recognition_R4
#print axioms Poincare4D.CriticalPath.punctureChartedSpace
#print axioms Poincare4D.CriticalPath.poincare_4d_topological_of_recognition
#print axioms Poincare4D.CriticalPath.IsOpenCell
#print axioms Poincare4D.CriticalPath.brown_monotone_union
#print axioms Poincare4D.CriticalPath.engulfing_R4
