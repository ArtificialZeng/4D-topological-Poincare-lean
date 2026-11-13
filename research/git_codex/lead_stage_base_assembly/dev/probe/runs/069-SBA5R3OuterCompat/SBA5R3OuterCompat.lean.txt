import SBA5R3ChartTools
import SBaseBlockChartsOuter
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R3
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead
variable {n : ℕ}

theorem outside_formula_eqOnSource (sign : Fin n → Bool) (e f : SBase.Chart sign)
    (V : Set H4) (F : H4 → Ambient)
    (he : SBase.Formula sign V F (SBase.OutsideRep sign) e)
    (hf : SBase.Formula sign V F (SBase.OutsideRep sign) f) : e ≈ f := by
  have hs : e.symm ≈ f.symm := by
    constructor
    · rw [OpenPartialHomeomorph.symm_source,OpenPartialHomeomorph.symm_source,he.1,hf.1]
    · intro u hu
      change u ∈ e.target at hu
      rw [he.1] at hu
      exact outsideRep_unique sign (he.2.1 u hu) (hf.2.1 u hu)
  simpa only [OpenPartialHomeomorph.symm_symm] using hs.symm'

theorem child_outer_formula_compat (sign : Fin n → Bool) {δ ε : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16) (τ θ : ℝ)
    (η α : ℝ) (hp : 0 < η) (hl : η < 1/16) (e : SBase.Chart sign)
    (he : SBase.Formula sign (SBase.outerDomain η) (SBase.outerCoord n α) (SBase.OutsideRep sign) e) :
    Compat (SBase.childChart sign hδ hε0 hε τ θ) e := by
  have ht := SBase.rootOuterChart_topology sign η α hp hl
  have hf : SBase.Formula sign (SBase.outerDomain η) (SBase.outerCoord n α) (SBase.OutsideRep sign)
      (SBase.rootOuterChart sign η α hp hl) := ⟨ht.1,ht.2,SBase.rootOuterChart_good sign η α hp hl⟩
  have heq := outside_formula_eqOnSource sign e _ _ _ he hf
  have hc := SBase.outside_coordinates_compat sign (SBase.childOutsideCoordinates sign hδ hε0 hε τ θ)
    (SBase.rootOuterCoordinates sign η α hp hl)
  exact (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource hc
    (OpenPartialHomeomorph.EqOnSource.trans' (refl _) heq)
end Poincare4D.SBA5.R3
