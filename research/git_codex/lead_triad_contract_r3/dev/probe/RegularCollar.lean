import InstanceNoHandles
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Poincare4D Poincare4D.TriadContractR3.NoHandles
namespace Poincare4D.TriadContractR3.ProductInstance

def intervalInterior : OpenPartialHomeomorph unitInterval ℝ where
  toFun := Subtype.val
  invFun := projIcc 0 1 (by norm_num)
  source := {t | (0 : ℝ) < t ∧ (t : ℝ) < 1}
  target := Ioo 0 1
  map_source' := by intro t ht; exact ht
  map_target' := by
    intro t ht
    change (0 : ℝ) < (projIcc 0 1 (by norm_num) t : ℝ) ∧
      (projIcc 0 1 (by norm_num) t : ℝ) < 1
    have he := congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) (Ioo_subset_Icc_self ht))
    dsimp only at he
    rw [he]
    exact ht
  left_inv' := by intro t ht; exact projIcc_of_mem _ t.property
  right_inv' := by intro t ht; simp [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
  open_source := (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)
  open_target := isOpen_Ioo
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by fun_prop

def levelCollar : OpenPartialHomeomorph X (Sphere4 × ℝ) :=
  (Homeomorph.refl Sphere4).toOpenPartialHomeomorph.prod intervalInterior

theorem levelCollar_smooth :
    ContMDiffOn I ((𝓡 4).prod 𝓘(ℝ,ℝ)) ∞ levelCollar levelCollar.source := by
  apply ContMDiffOn.congr (f := Prod.map (id : Sphere4 → Sphere4) (Subtype.val : unitInterval → ℝ))
    ((contMDiff_id (I := 𝓡 4) (M := Sphere4)).contMDiffOn.prodMap
      contMDiff_subtypeVal_Icc.contMDiffOn)
  intro x hx; rfl

theorem levelCollar_inverse_smooth :
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ,ℝ)) I ∞ levelCollar.symm levelCollar.target := by
  apply ContMDiffOn.congr (f := Prod.map (id : Sphere4 → Sphere4) (projIcc 0 1 (by norm_num)))
    ((contMDiff_id (I := 𝓡 4) (M := Sphere4)).contMDiffOn.prodMap
      (contMDiffOn_projIcc.mono Ioo_subset_Icc_self))
  intro x hx; rfl
end Poincare4D.TriadContractR3.ProductInstance
