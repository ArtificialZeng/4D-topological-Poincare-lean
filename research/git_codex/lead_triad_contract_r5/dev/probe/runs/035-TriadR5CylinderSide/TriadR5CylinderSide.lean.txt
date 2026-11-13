import TriadR5CylinderCharts
import TriadR5ProductSides
import TriadR5ModelTransfer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5.Cylinder
open CompactTriadInterface
abbrev X := P × unitInterval

def baseBoundary : Set P := {p | p.1 = 0 ∨ p.1 = 1}
def side : Set X := {x | x.1 ∈ baseBoundary}

theorem boundary_eq : (𝓡∂ 4).boundary P = baseBoundary := by
  have he := modelDiffeomorph.preimage_boundary (by simp)
  change (𝓡∂ 4).boundary P = I0.boundary P at he
  rw [he,ModelWithCorners.boundary_prod]
  have h0 : (⊥ : unitInterval) = 0 := Subtype.ext rfl
  have h1 : (⊤ : unitInterval) = 1 := Subtype.ext rfl
  ext p
  simp only [baseBoundary,boundary_Icc,h0,h1,ModelWithCorners.Boundaryless.boundary_eq_empty]
  change (True ∧ False) ∨ ((p.1 = 0 ∨ p.1 = 1) ∧ True) ↔ p.1 = 0 ∨ p.1 = 1
  simp

def sideEquiv : (P ⊕ P) ≃ side where
  toFun := Sum.elim (fun p => ⟨((0,p.2),p.1),Or.inl rfl⟩)
    (fun p => ⟨((1,p.2),p.1),Or.inr rfl⟩)
  invFun := fun x => if x.val.1.1 = 0 then Sum.inl (x.val.2,x.val.1.2)
    else Sum.inr (x.val.2,x.val.1.2)
  left_inv := by intro p; cases p <;> simp
  right_inv := by
    intro x
    apply Subtype.ext
    dsimp only
    split_ifs with h
    · apply Prod.ext
      · apply Prod.ext
        · exact h.symm
        · rfl
      · rfl
    · have h1 : x.val.1.1 = 1 := x.property.resolve_left h
      apply Prod.ext
      · apply Prod.ext
        · exact h1.symm
        · rfl
      · rfl

theorem sideEquiv_continuous : Continuous sideEquiv := by
  apply continuous_sum_dom.mpr
  constructor
  · change Continuous (fun p : P => (⟨((0,p.2),p.1),Or.inl rfl⟩ : side))
    fun_prop
  · change Continuous (fun p : P => (⟨((1,p.2),p.1),Or.inr rfl⟩ : side))
    fun_prop

def sideHomeo : (P ⊕ P) ≃ₜ side := sideEquiv_continuous.homeoOfEquivCompactToT2

instance sideCharts : ChartedSpace (EuclideanHalfSpace 4) side :=
  carrierCharts (H := EuclideanHalfSpace 4) sideHomeo
instance sideManifold : IsManifold (𝓡∂ 4) ∞ side := carrier_manifold (𝓡∂ 4) sideHomeo

def sideDiffeomorph : (P ⊕ P) ≃ₘ^∞⟮𝓡∂ 4,𝓡∂ 4⟯ side :=
  carrierDiffeomorph (𝓡∂ 4) sideHomeo

theorem side_left_smooth : ContMDiff (𝓡∂ 4) triadModel ∞
    (fun p : P => ((0,p.2),p.1) : P → X) := by
  have h : ContMDiff I0 triadModel ∞ (fun p : P => ((0,p.2),p.1) : P → X) :=
    (modelDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_snd)).prodMk contMDiff_fst
  exact h.comp modelDiffeomorph.symm.contMDiff

theorem side_right_smooth : ContMDiff (𝓡∂ 4) triadModel ∞
    (fun p : P => ((1,p.2),p.1) : P → X) := by
  have h : ContMDiff I0 triadModel ∞ (fun p : P => ((1,p.2),p.1) : P → X) :=
    (modelDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_snd)).prodMk contMDiff_fst
  exact h.comp modelDiffeomorph.symm.contMDiff

theorem side_val_smooth : ContMDiff (𝓡∂ 4) triadModel ∞ (Subtype.val : side → X) := by
  have h := (side_left_smooth.sumElim side_right_smooth).comp sideDiffeomorph.symm.contMDiff
  apply h.congr
  intro x
  have he := congrArg Subtype.val (sideHomeo.apply_symm_apply x)
  have hv (p : P ⊕ P) : (sideHomeo p).val =
      Sum.elim (fun p : P => ((0,p.2),p.1)) (fun p : P => ((1,p.2),p.1)) p := by
    cases p <;> rfl
  change x.val = Sum.elim (fun p : P => ((0,p.2),p.1))
    (fun p : P => ((1,p.2),p.1)) (sideHomeo.symm x)
  rw [← hv]
  exact he.symm

end Poincare4D.TriadContractR5.Cylinder
