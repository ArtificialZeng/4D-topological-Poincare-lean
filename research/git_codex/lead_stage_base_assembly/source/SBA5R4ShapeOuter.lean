import SBA5R4ShapeWindows
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.SBA5.R4
open SmoothStageLead
variable {n : ℕ} {sign : Fin n → Bool}

theorem outer_standard (e : SBase.Chart sign) (α η : ℝ) (hp : 0 < η) (hs : η < 1/16)
    (he : SBase.Formula sign (SBase.outerDomain η) (SBase.outerCoord n α) (SBase.OutsideRep sign) e)
    (x : SBase.Block sign) (hx : x ∈ e.source) :
    ∃ i : SBase.BaseIndex sign, x ∈ (SBase.baseChart sign i).source ∧ Compat e (SBase.baseChart sign i) := by
  let f := SBase.rootOuterChart sign η α hp hs
  have ht := SBase.rootOuterChart_topology sign η α hp hs
  have hf : SBase.Formula sign (SBase.outerDomain η) (SBase.outerCoord n α) (SBase.OutsideRep sign) f :=
    ⟨ht.1,ht.2,SBase.rootOuterChart_good sign η α hp hs⟩
  have hu : e x ∈ SBase.outerDomain η := he.1 ▸ e.map_source hx
  have huniq : ∀ u ∈ SBase.outerDomain η, ∀ y y',
      SBase.OutsideRep sign (SBase.outerCoord n α u) y → SBase.OutsideRep sign (SBase.outerCoord n α u) y' → y = y' := by
    intro u hu y y' hy hy'
    exact outsideRep_unique hy hy'
  refine ⟨.outer η α hp hs,?_,?_⟩
  · exact formula_nested_source _ _ _ _ e f he hf (Set.Subset.refl _) huniq x hx hu
  · exact formula_nested_compat _ _ _ _ e f he hf (Set.Subset.refl _) huniq
end Poincare4D.SBA5.R4
