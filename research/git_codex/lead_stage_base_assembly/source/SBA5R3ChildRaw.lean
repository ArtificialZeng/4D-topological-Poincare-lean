import SBA5R3RimCompat
import SBA5R3OuterCompat
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.SBA5.R3
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open SmoothStageLead

theorem child_compat_A1Shape {n : ℕ} (sign : Fin n → Bool) {δ ε : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16) (τ θ : ℝ)
    (e : SBase.Chart sign) (he : R2.A1Shape sign e) :
    Compat (SBase.childChart sign hδ hε0 hε τ θ) e := by
  rcases he with hN | hP | hO | hR | hPort
  · obtain ⟨c,α,η,_,hl,hN⟩ := hN
    exact SBase.childChart_normal_compat sign hδ hε0 hε τ θ α η c e hl hN
  · obtain ⟨k,σ,α,β,η,_,hP⟩ := hP
    exact child_local_formula_disjoint sign hδ hε0 hε τ θ k _ _ e hP
  · obtain ⟨α,η,hp,hl,hO⟩ := hO
    exact child_outer_formula_compat sign hδ hε0 hε τ θ η α hp hl e hO
  · obtain ⟨α,β,η,_,hl,hR⟩ := hR
    exact child_rim_formula_compat sign hδ hε0 hε τ θ η α β hl e hR
  · obtain ⟨a,c,α,η,_,_,hPort⟩ := hPort
    exact child_port_formula_disjoint sign hδ hε0 hε τ θ a c α η e hPort

theorem raw_child_compat_certified (hA1 : SBase.A1) (T : LevelTree) (d : ℕ) (v : Vertex T d)
    {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16) (τ θ : ℝ)
    (i : (BaseR3.rawFamily T hA1 d v).I) :
    Compat (SBase.childChart (T.sign d v) hδ hε0 hε τ θ) ((BaseR3.rawFamily T hA1 d v).chart i) := by
  rcases BaseR3.rawFamily_literal T hA1 d v i with hShape | ⟨b,hb⟩
  · exact child_compat_A1Shape (T.sign d v) hδ hε0 hε τ θ _ hShape
  · rw [hb]
    exact (SBase.childChart_good (T.sign d v) hδ hε0 hε τ θ).2 b
end Poincare4D.SBA5.R3
