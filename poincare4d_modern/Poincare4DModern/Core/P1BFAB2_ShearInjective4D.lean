import Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D
import Poincare4DModern.Core.P1BFAB2_Balance4D

/-!
# FAB2 — a normal shear of an injective-core disc has an injective core (G4)

## The claim

`V3BalancedCoreCaps.cap_balance` asks for

```lean
∀ k i, discSelfInterSignSum P.orient (cap k i).disc = 0
```

The *prepared* caps are obtained from the original height-2 caps by the compiled
preparation pipeline, whose two engines are **normal shears**
(`normalShearDisc D r₀ φ`, which replaces the core by the graph image
`u ↦ D.extMap (u, φ u)`) followed by a **core-fixed** normal thinning
(`CInfFramedDisc.exists_coreFixed_strictNormalThinning`, which satisfies
`discCoreMap4D D' = discCoreMap4D D` and hence changes nothing about the double
points).

So the balance question for the prepared caps reduces to the balance question
for the *original* caps — **provided the shear preserves the balance**.

## Why the shear preserves the balance

This is the content of the compiled `disc_pert_transverse_stability_self`:

> If `D` is already self-transverse with finitely many double points, then for
> every sufficiently small shear `φ` there is a bijection
> `e_self : S ≃ S'` between the old and the new *ordered* double-point sets,
> carrying the transverse **sign** of each old double point to the new one.

Crucially, `S'` is **covered by boxes around the old points** (`hcov` in the
compiled proof).  Consequently:

> **If the old double-point set `S` is empty, the new one `S'` is empty.**

That is: *a sufficiently small normal shear of a disc with injective core has
injective core*.  This file compiles that statement, and its corollary that the
algebraic self-intersection number stays `0`.

## Why this matters for G4

The original height-2 caps of the height-2 grope are the A3 Euclidean model's
caps, whose double-point sets are **empty**
(`BKKPR15_16_A3_Height2Model4D.lean:1128-1131`:
`∀ j l, ((G.childA j).childA l).disc.doublePoints = ∅`, and the three siblings).
Hence their balance is `0` by `Core/P1BFAB2_Balance4D.lean`, and by this file
the balance survives the preparation's shears.

## What is NOT proved here

This file proves the *one-step* transfer for a shear that is small enough in the
sense of `disc_pert_transverse_stability_self` (namely
`‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε` for the `ε` produced there).  It does **not**
prove that the perturbation used by the compiled preparation
`exists_transverse_cap_perturbation` is small enough in that sense — that engine
uses its own local transversality argument
(`local_manifold_transverse_stability_normal_pert`) and its own margins, which
are *not* the `ε` of `disc_pert_transverse_stability_self`.  Closing that gap is
the remaining G4 obligation; see `coord_lead/W2/FAB2/HANDOVER.md`.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K : Set M} {b : FramedDiskBoundary M K}

/-- The chart-sign local-constancy hypothesis used by the stability theorem. -/
def fab2ChartSignLocallyConstant (orient : SmoothOrientation4D M) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M,
    ∀ p ∈ e.source, ∀ᶠ q in 𝓝 p, orient.chartSign e q = orient.chartSign e p

/-- **A sufficiently small normal shear of a disc with injective core has injective
core.**

The compiled `disc_pert_transverse_stability_self` produces, for every
sufficiently small shear, a sign-preserving bijection `e_self` between the old
and new *ordered* double-point sets, and covers the new set by boxes around the
old points.  When the old set is empty the cover is empty, hence the new set is
empty. -/
theorem fab2_shear_of_injective_core_has_injective_core
    (orient : SmoothOrientation4D M)
    (horient_loc : fab2ChartSignLocallyConstant orient)
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_core_inj : Function.Injective (fun x : ClosedD2 => D.core x)) :
    ∃ (ε : ℝ), 0 < ε ∧
      ∀ {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt1 : r₀ < 1) (φ : Euc 2 → Euc 2)
        (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
        (_hφ_small : ∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε),
        Function.Injective (fun x : ClosedD2 =>
          (normalShearDisc D hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij).core x) := by
  classical
  -- The old ordered double-point set is empty.
  have hS_empty : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ h
    exact h.1 (hD_core_inj h.2)
  -- The `hint` and `htransv` hypotheses of the stability theorem are vacuous.
  have hHint : ∀ (x y : ClosedD2), x ≠ y → D.core x = D.core y →
      ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1 := by
    intro x y hne heq
    exact absurd heq (hD_core_inj.ne hne)
  have hTransv : ∀ (x y : ClosedD2), x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0 := by
    intro x y hne heq
    exact absurd heq (hD_core_inj.ne hne)
  obtain ⟨_hS_fin, ε, hε_pos, hspec⟩ :=
    disc_pert_transverse_stability_self orient horient_loc D hD_bij hHint hTransv
  refine ⟨ε, hε_pos, ?_⟩
  intro r₀ hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hφ_small
  obtain ⟨e, _he⟩ := hspec hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hφ_small
  -- The new ordered double-point set is empty, because `e.symm` lands in the
  -- (empty) old set.
  have hS'_empty : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (normalShearDisc D hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij).core p.1 =
        (normalShearDisc D hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij).core p.2} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ h
    have hp := (e.symm ⟨(x, y), h⟩).property
    exact hp.1 (hD_core_inj hp.2)
  -- Hence the new core is injective.
  intro x y hxy
  by_contra hne
  have hmem : (x, y) ∈
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (normalShearDisc D hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij).core p.1 =
          (normalShearDisc D hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij).core p.2} :=
    ⟨hne, hxy⟩
  rw [hS'_empty] at hmem
  simp at hmem

/-- **Corollary: the algebraic self-intersection number of a sufficiently small
normal shear of an injective-core disc is still `0`.**

This is the one-step *balance transfer* that G4's `cap_balance` needs: the
balance of the prepared cap equals the balance of the cap it was sheared from. -/
theorem fab2_selfInterSignSum_zero_of_shear_of_injective_core
    (orient : SmoothOrientation4D M)
    (horient_loc : fab2ChartSignLocallyConstant orient)
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_core_inj : Function.Injective (fun x : ClosedD2 => D.core x)) :
    ∃ (ε : ℝ), 0 < ε ∧
      ∀ {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt1 : r₀ < 1) (φ : Euc 2 → Euc 2)
        (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
        (_hφ_small : ∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε),
        discSelfInterSignSum orient
          (normalShearDisc D hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij) = 0 := by
  classical
  obtain ⟨ε, hε_pos, h⟩ :=
    fab2_shear_of_injective_core_has_injective_core orient horient_loc D hD_bij hD_core_inj
  refine ⟨ε, hε_pos, ?_⟩
  intro r₀ hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hφ_small
  exact fab2_selfInterSignSum_zero_of_injective_core
    (normalShearDisc D hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij) orient
      (h hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_bd hφ_small)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2_shear_of_injective_core_has_injective_core
#print axioms Poincare4DModern.Core.fab2_selfInterSignSum_zero_of_shear_of_injective_core
