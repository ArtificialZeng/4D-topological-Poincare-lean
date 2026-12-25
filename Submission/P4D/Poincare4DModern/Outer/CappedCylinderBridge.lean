import Submission.P4D.Port436
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homotopy.Basic
import Submission.P4D.Poincare4DModern.Outer.ProperControlMap
import Submission.P4D.Poincare4DModern.Core.DiscEmbeddingInterface

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Capped Cylinder Bridge to Controlled Proper Maps (Layer A ↔ Layer D)

This module defines the literal Freedman capped cylinder
`CappedCylinder U = {z : P × unitInterval // z.2 < 1 ∨ z.1 ∈ U}`
directly inside `Poincare4DModern` (matching `Poincare4D.ProperCobordism.CappedCylinder`
verbatim!) and proves that whenever `(CappedCylinder U; bottom U, top U)` carries the
proper end equivalences (`CappedEndEquivalences U`) with `U ≃ₜ Euc4`, it directly
instantiates `SingleEndProperHCobordism (CappedCylinder U)` and therefore inherits
`exists_proper_control_map` (Freedman–Quinn Lemma 7.7.1) for EVERY continuous control
radius `δ : ControlRadius`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology unitInterval
open Poincare4DModern.Core

section CappedCylinder

variable {P : Type*} [TopologicalSpace P]

/-- The literal Freedman capped cylinder `(P × [0, 1)) ∪ (U × {1}) ⊆ P × [0, 1]`. -/
def CappedCylinder (U : Set P) : Set (P × unitInterval) :=
  {z | z.2 < 1 ∨ z.1 ∈ U}

lemma isOpen_cappedCylinder {U : Set P} (hU : IsOpen U) : IsOpen (CappedCylinder U) :=
  ((isOpen_Iio (a := (1 : unitInterval))).preimage continuous_snd).union (hU.preimage continuous_fst)

/-- Bottom boundary inclusion `P → CappedCylinder U`, `x ↦ (x, 0)`. -/
def cappedBottom (U : Set P) : C(P, CappedCylinder U) where
  toFun x := ⟨(x, 0), Or.inl zero_lt_one⟩
  continuous_toFun :=
    (continuous_id.prodMk continuous_const).subtype_mk fun _ => Or.inl zero_lt_one

/-- Top boundary inclusion `U → CappedCylinder U`, `u ↦ (u, 1)`. -/
def cappedTop (U : Set P) : C(U, CappedCylinder U) where
  toFun u := ⟨(u.1, 1), Or.inr u.2⟩
  continuous_toFun :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk fun u => Or.inr u.2

lemma range_cappedBottom (U : Set P) :
    Set.range (cappedBottom U) = {w : CappedCylinder U | w.1.2 = 0} := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩; rfl
  · intro hw
    refine ⟨w.1.1, Subtype.ext (Prod.ext rfl hw.symm)⟩

lemma range_cappedTop (U : Set P) :
    Set.range (cappedTop U) = {w : CappedCylinder U | w.1.2 = 1} := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩; rfl
  · intro hw
    have hu : w.1.1 ∈ U := w.2.resolve_left (by rw [hw]; exact lt_irrefl _)
    exact ⟨⟨w.1.1, hu⟩, Subtype.ext (Prod.ext rfl hw.symm)⟩

lemma isClosed_range_cappedBottom (U : Set P) :
    IsClosed (Set.range (cappedBottom U)) := by
  rw [range_cappedBottom]
  exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

lemma isClosed_range_cappedTop (U : Set P) :
    IsClosed (Set.range (cappedTop U)) := by
  rw [range_cappedTop]
  exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

lemma mem_U_of_mem_range_cappedTop {U : Set P} {w : CappedCylinder U}
    (hw : w ∈ Set.range (cappedTop U)) : w.1.1 ∈ U := by
  rcases hw with ⟨u, rfl⟩
  exact u.2

lemma snd_eq_one_of_mem_range_cappedTop {U : Set P} {w : CappedCylinder U}
    (hw : w ∈ Set.range (cappedTop U)) : w.1.2 = 1 := by
  rcases hw with ⟨u, rfl⟩
  rfl

/-- Canonical homeomorphism `U ≃ₜ Set.range (cappedTop U)`! -/
def cappedTopHomeoRange (U : Set P) : U ≃ₜ Set.range (cappedTop U) where
  toFun u := ⟨cappedTop U u, ⟨u, rfl⟩⟩
  invFun w := ⟨w.1.1.1, mem_U_of_mem_range_cappedTop w.2⟩
  left_inv u := Subtype.ext rfl
  right_inv w := Subtype.ext (Subtype.ext (Prod.ext rfl (snd_eq_one_of_mem_range_cappedTop w.2).symm))
  continuous_toFun := (cappedTop U).continuous.subtype_mk fun u => ⟨u, rfl⟩
  continuous_invFun :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

/-- Proper end-equivalence data on `CappedCylinder U` (matching `CappedEndEquivalences U` in
`stable435/formal/Poincare4D/Freedman/Proper/ActualWPackage.lean` verbatim!). -/
structure CappedProperEndData (U : Set P) where
  r₀ : C(CappedCylinder U, P)
  R₀ : ((cappedBottom U).comp r₀).Homotopy (ContinuousMap.id (CappedCylinder U))
  hR₀_proper : IsProperMap R₀
  r₁ : C(CappedCylinder U, U)
  R₁ : ((cappedTop U).comp r₁).Homotopy (ContinuousMap.id (CappedCylinder U))
  hR₁_proper : IsProperMap R₁

/-- Construct the `SingleEndProperHCobordism` structure on `CappedCylinder U` directly from
`CappedProperEndData U` and `eU : U ≃ₜ Euc4`! -/
def singleEndProperHCobordismOfCapped
    [T2Space P] [LocallyCompactSpace P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4) :
    SingleEndProperHCobordism (CappedCylinder U) := by
  letI : LocallyCompactSpace (CappedCylinder U) := (isOpen_cappedCylinder hU).locallyCompactSpace
  -- Reverse time `t ↦ 1 - t` so `H_i (x, 0) = x` and `H_i (x, 1) = (end ∘ r_i) x`!
  let rev : C(CappedCylinder U × unitInterval, unitInterval × CappedCylinder U) :=
    ⟨fun p => (unitInterval.symm p.2, p.1),
      (unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst⟩
  let hrev_homeo : (CappedCylinder U × unitInterval) ≃ₜ (unitInterval × CappedCylinder U) :=
    { toFun := rev
      invFun := fun q => (q.2, unitInterval.symm q.1)
      left_inv := fun p => Prod.ext rfl (unitInterval.symm_symm p.2)
      right_inv := fun q => Prod.ext (unitInterval.symm_symm q.1) rfl
      continuous_toFun := rev.continuous
      continuous_invFun := continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst) }
  let H₀ : C(CappedCylinder U × unitInterval, CappedCylinder U) :=
    D.R₀.toContinuousMap.comp rev
  let H₁ : C(CappedCylinder U × unitInterval, CappedCylinder U) :=
    D.R₁.toContinuousMap.comp rev
  refine
    { M₁ := Set.range (cappedTop U)
      isClosed_M₁ := isClosed_range_cappedTop U
      endHomeo := (cappedTopHomeoRange U).symm.trans eU
      H₀ := H₀
      H₁ := H₁
      H₀_zero := fun x => by
        change D.R₀ (unitInterval.symm 0, x) = x
        rw [unitInterval.symm_zero, D.R₀.apply_one]
        rfl
      H₁_zero := fun x => by
        change D.R₁ (unitInterval.symm 0, x) = x
        rw [unitInterval.symm_zero, D.R₁.apply_one]
        rfl
      H₁_one_mem := fun x => by
        change D.R₁ (unitInterval.symm 1, x) ∈ Set.range (cappedTop U)
        rw [unitInterval.symm_one, D.R₁.apply_zero]
        exact ⟨D.r₁ x, rfl⟩
      H₀_proper := fun K hK => by
        simpa [H₀, rev, hrev_homeo] using
          (D.hR₀_proper.comp hrev_homeo.isProperMap).isCompact_preimage hK
      H₁_proper := fun K hK => by
        simpa [H₁, rev, hrev_homeo] using
          (D.hR₁_proper.comp hrev_homeo.isProperMap).isCompact_preimage hK }

/-- **Controlled Proper Map Existence on the Literal Freedman Capped Cylinder**:
Whenever `P` is a second-countable, locally compact, `T2` space (in particular `P = ({p}ᶜ : Set M)`
for a homotopy 4-sphere `M`), `U ⊆ P` is an open subset homeomorphic to `ℝ⁴`, and
`CappedCylinder U` has proper end equivalences `D : CappedProperEndData U`, then for EVERY
continuous positive control radius `δ : ControlRadius` there exists a continuous proper map
`r : CappedCylinder U → [0, ∞)` with `< δ` deformation tracks for BOTH ends and universal
`< δ` loop-filling! -/
theorem exists_proper_control_map_cappedCylinder
    [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    (δ : ControlRadius) :
    let W := CappedCylinder U
    let S := singleEndProperHCobordismOfCapped hU D eU
    ∃ r : W → HalfLine,
      Continuous r ∧
      Filter.Tendsto r (Filter.cocompact W) (Filter.cocompact HalfLine) ∧
      (∀ (x : W) (s₁ s₂ : unitInterval),
        dist (r (S.H₀ (x, s₁))) (r (S.H₀ (x, s₂))) < δ (r (S.H₀ (x, s₁)))) ∧
      (∀ (x : W) (s₁ s₂ : unitInterval),
        dist (r (S.H₁ (x, s₁))) (r (S.H₁ (x, s₂))) < δ (r (S.H₁ (x, s₁)))) ∧
      (∀ γ : C(BoundaryS1, W),
        ∃ F : C(ClosedD2, W),
          (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧
          ∀ x : ClosedD2, ∃ z : BoundaryS1, dist (r (F x)) (r (γ z)) < δ (r (F x))) := by
  let : LocallyCompactSpace (CappedCylinder U) := (isOpen_cappedCylinder hU).locallyCompactSpace
  have : RegularSpace (CappedCylinder U) := inferInstance
  have : NormalSpace (CappedCylinder U) := inferInstance
  exact exists_proper_control_map (singleEndProperHCobordismOfCapped hU D eU) δ

end CappedCylinder

end Poincare4DModern.Outer
