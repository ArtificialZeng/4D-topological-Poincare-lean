import A2XPush

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.A2X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism

variable {P : Type} [TopologicalSpace P] {U : Opens P}
variable {l h : ℝ}

/-- Vertical motion in the closed band is supported in the literal capped
subspace because the band stays strictly below level one. -/
private def bandLine (p : P) (hl : 0 ≤ l) (hlh : l < h) (hh : h < 1) :
    C(ℝ, W U) where
  toFun t := by
    let a := projIcc l h hlh.le t
    exact ⟨(p,⟨a.val,hl.trans a.property.1,a.property.2.trans hh.le⟩),
      Or.inl (a.property.2.trans_lt hh)⟩
  continuous_toFun :=
    (continuous_const.prodMk ((continuous_subtype_val.comp continuous_projIcc).subtype_mk _)
      ).subtype_mk _

private theorem bandLine_level (p : P) (hl : 0 ≤ l) (hlh : l < h) (hh : h < 1)
    {r : ℝ} (hr : r ∈ Icc l h) :
    level U (bandLine (U := U) p hl hlh hh r) = r := by
  change (projIcc l h hlh.le r : ℝ) = r
  rw [projIcc_of_mem hlh.le hr]

/-- Closed outer strips have no interior on the middle band, including its
two endpoint levels. This allows slab faces to meet time-one shell faces. -/
theorem band_disjoint_interior {A : Set (W U)} (hl : 0 ≤ l) (hlh : l < h) (hh : h < 1)
    (hA : A ⊆ (level U) ⁻¹' (Iic l ∪ Ici h)) :
    Disjoint ((level U) ⁻¹' Icc l h) (interior A) := by
  apply disjoint_left.mpr
  intro x hx hxA
  let g := bandLine (U := U) x.val.1 hl hlh hh
  have hgx : g (level U x) = x :=
    Subtype.ext (Prod.ext rfl (Subtype.ext (bandLine_level x.val.1 hl hlh hh hx)))
  let V := g ⁻¹' interior A
  have hVo : IsOpen V := isOpen_interior.preimage g.continuous
  have hxV : level U x ∈ V := by
    change g (level U x) ∈ interior A
    rwa [hgx]
  have hclosure : level U x ∈ closure (Ioo l h) := by
    rw [closure_Ioo (ne_of_lt hlh)]
    exact hx
  obtain ⟨r,hrV,hr⟩ := mem_closure_iff.mp hclosure V hVo hxV
  have hgr := bandLine_level (U := U) x.val.1 hl hlh hh (Ioo_subset_Icc_self hr)
  have hmem : level U (g r) ∈ Iic l ∪ Ici h := hA (interior_subset hrV)
  rw [hgr] at hmem
  rcases hmem with hrl | hrh
  · exact (not_le_of_gt hr.1) hrl
  · exact (not_le_of_gt hr.2) hrh

end Poincare4D.A2X
