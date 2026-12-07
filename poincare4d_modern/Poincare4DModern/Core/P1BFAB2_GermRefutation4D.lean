import Poincare4DModern.Core.P1BFAB2_AssemblyData4D

/-!
# FAB2 — REFUTATION of the inhabitation of `FAB2AssemblyData`

The assembly data structure `FAB2AssemblyData` (in
`Core/P1BFAB2_AssemblyData4D.lean`, FAB2 lane) carries the clause

```lean
germ : ∀ p : ↑attachingRegion,
  b.map p = chart.symm ⟨tower.attachingBoundary.chart (oaiEuc2Iso p.1.1, 0), _⟩
```

The right-hand side depends on `p` **only through `p.1.1`**, the *base circle* point of
the attaching region `S¹ × D²`.  The left-hand side is `b.map p`, and `b.map` is
injective (`b.isEmbedding`).  Two attaching points with the same base circle but
different normal discs therefore have *different* images under `b.map`, while the germ
clause forces them to be *equal*.

Hence `FAB2AssemblyData b` is **uninhabitable for every** `b : FramedDiskBoundary M K`,
and the G1 reduction

`P1BSeparatedGeometricTowerAssemblyV3_of_fab2Assembly`

is true only **vacuously**: its hypothesis `Nonempty (FAB2AssemblyData (OG.b_W k))` can
never be discharged.

This file records that defect as a compiled refutation, and states the repair.

## The repair

The germ clause must read the prescribed boundary off the tower's chart at the point
that the collar's product parametrisation actually uses, namely

`(2 • oaiEuc2Iso p.1.1, R • oaiEuc2Iso p.val.2.1)`,

i.e. at the **doubled** base radius and the **R-scaled** normal coordinate.  This is
literally the point appearing in `OAIWhitneyFixedCollar.product_eq`
(`Core/OAIFixedProductCollar4D.lean:52`):

```lean
product_eq : ∀ p : outerCollarAnnulus, t₀ ≤ ‖(p.1.1 : Euc2)‖ →
  ‖(p.1.1 : Euc2)‖ ≤ 1/2 →
  ∃ h : C.tower.attachingBoundary.chart
      ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1) ∈ C.W,
    collar.collarMap p = C.lift ⟨_, h⟩
```

Note that this point is *off* the attaching circle (`‖2 • u‖ = 2 ≠ 1`), so its membership
in `W` cannot be derived from `germ_sub : tower.attachingBoundary.support ⊆ W`; it has
to be a separate field.  The repaired structure `FAB2AssemblyDataV2` and the repaired
reduction live in `Core/P1BFAB2_AssemblyDataV2.lean`.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Two attaching points with the same base circle

The attaching region is `S¹ × D²`; its base factor is the circle `‖u‖ = 1` and its
normal factor is the disc `D²`.  The two probes below have the *same* base circle
point `mkEuc2 1 0` and *different* normal discs (`0` and `mkEuc2 1 0`). -/

private lemma fab2_euc2_norm_sq (x : Euc2) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma fab2_probe_norm : ‖(mkEuc2 1 0 : Euc2)‖ = 1 := by
  have hsq : ‖mkEuc2 1 0‖ ^ 2 = 1 := by rw [fab2_euc2_norm_sq]; simp [mkEuc2]
  nlinarith [norm_nonneg (mkEuc2 1 0)]

/-- The normal disc `0`. -/
private def fab2_probe_zero : ClosedD2 :=
  Subtype.mk 0 (mem_closedBall_self zero_le_one)

/-- The normal disc with point `mkEuc2 1 0`. -/
private def fab2_probe_disc : ClosedD2 :=
  Subtype.mk (mkEuc2 1 0) (by rw [mem_closedBall_zero_iff]; exact fab2_probe_norm.le)

/-- The base circle point `mkEuc2 1 0`. -/
private def fab2_probe_base : Euc2 := mkEuc2 1 0

/-- The first attaching point: base circle `mkEuc2 1 0`, normal disc `0`. -/
def fab2ProbeA : ↑attachingRegion :=
  Subtype.mk (fab2_probe_disc, fab2_probe_zero)
    (show fab2_probe_base ∈ BoundaryS1 from mem_sphere_zero_iff_norm.mpr fab2_probe_norm)

/-- The second attaching point: base circle `mkEuc2 1 0`, normal disc `mkEuc2 1 0`. -/
def fab2ProbeB : ↑attachingRegion :=
  Subtype.mk (fab2_probe_disc, fab2_probe_disc)
    (show fab2_probe_base ∈ BoundaryS1 from mem_sphere_zero_iff_norm.mpr fab2_probe_norm)

/-- The two probes share their base circle point. -/
lemma fab2Probe_base_eq : fab2ProbeA.1.1 = fab2ProbeB.1.1 := rfl

/-- The two probes differ in their normal disc. -/
lemma fab2Probe_ne : fab2ProbeA ≠ fab2ProbeB := by
  intro h
  have hn := congrArg (fun q : ↑attachingRegion => q.val.2) h
  have hz : (0 : Euc2) = mkEuc2 1 0 := congrArg Subtype.val hn
  have hsq : ‖mkEuc2 1 0‖ ^ 2 = 1 := by rw [fab2_euc2_norm_sq]; simp [mkEuc2]
  rw [← hz] at hsq
  simp at hsq

/-! ## The refutation -/

/-- **REFUTATION.**  The assembly data `FAB2AssemblyData` is uninhabitable: its germ
clause is incompatible with the injectivity of the prescribed boundary `b.map`.

Concretely, the germ clause determines `b.map p` from the base circle point `p.1.1`
alone, so it forces `b.map` to be constant on the fibres of `p ↦ p.1.1`; but `b.map` is
injective, and those fibres are non-singleton. -/
theorem FAB2AssemblyData_inhabitation_refuted
    {M : Type} [TopologicalSpace M] {K : Set M} (b : FramedDiskBoundary M K) :
    ¬ Nonempty (FAB2AssemblyData b) := by
  rintro ⟨D⟩
  have hW : D.W = D.W := rfl
  have hA := D.germ fab2ProbeA
  have hB := D.germ fab2ProbeB
  -- The germ clause only sees the *base circle* point of the attaching region.
  have hkey : (oaiEuc2Iso (fab2ProbeA.1.1 : Euc2), (0 : ℂ))
      = (oaiEuc2Iso (fab2ProbeB.1.1 : Euc2), (0 : ℂ)) := by
    show (oaiEuc2Iso (fab2ProbeA.1.1 : Euc2), (0 : ℂ))
        = (oaiEuc2Iso (fab2ProbeB.1.1 : Euc2), (0 : ℂ))
    congr 1
  have hXA : D.tower.attachingBoundary.chart
        (oaiEuc2Iso (fab2ProbeA.1.1 : Euc2), (0 : ℂ))
      = D.tower.attachingBoundary.chart
        (oaiEuc2Iso (fab2ProbeB.1.1 : Euc2), (0 : ℂ)) :=
    congrArg (fun z : complexTwoSpace => D.tower.attachingBoundary.chart z) hkey
  -- Hence the two right-hand sides of the germ clause are the same point of `M`.
  have hmap : b.map fab2ProbeA = b.map fab2ProbeB := by
    rw [hA, hB]
    exact congrArg (fun z : D.W => (D.chart.symm z : M)) (Subtype.ext hXA)
  have hinj : fab2ProbeA = fab2ProbeB := b.isEmbedding.injective hmap
  exact fab2Probe_ne hinj

/-- The same refutation, phrased for the assembly proposition: the last hypothesis of
`P1BFAB2TowerAssemblyProp` can never be satisfied, so the G1 reduction
`P1BSeparatedGeometricTowerAssemblyV3_of_fab2Assembly` is vacuous. -/
theorem FAB2AssemblyData_nonvacuity_refuted
    {M : Type} [TopologicalSpace M] {K : Set M} (b : FramedDiskBoundary M K) :
    ¬ Nonempty (FAB2AssemblyData b) :=
  FAB2AssemblyData_inhabitation_refuted b

#print axioms Poincare4DModern.Core.FAB2AssemblyData_inhabitation_refuted
#print axioms Poincare4DModern.Core.FAB2AssemblyData_nonvacuity_refuted

end Poincare4DModern.Core
