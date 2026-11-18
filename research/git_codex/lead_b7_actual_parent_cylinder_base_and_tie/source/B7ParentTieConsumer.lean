import B7ParentTieRounded

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function
open scoped Manifold
open DifferentialGeometry.Topology
namespace Poincare4D.B7ParentTie

open InteriorHalfSpace (E4)
open B7CylinderRim (interiorWindow)
open B7Thinning B7RetainedScale B7IdentityScale
open B7AngularRepair (Rooms)
open B7OuterCollar (CylinderCoords OuterRooms cylinderPoint)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open SSRimCharts (rimChart)

variable {Q : LevelTree} {J : Rooms Q} {W : OuterRooms J} {k : RootPort Q} {E : Extension Q k}
  {A : Band W k E} {G : GeometricTower Q 3} {τ d c : ℝ} {hc : 0 < c}
  {hc' : c < 1} {t : unitInterval}

/-- Recovering the unscaled original time from the actual patch image
would also recover its literal pinned height after multiplication by c. -/
theorem ActualTie.no_original_time_inverse_on_image (v : ActualTie A G τ d c hc hc' t)
    (pin : BlockPin G) (hd : d ≤ windowSize A) (g : E4 → CylinderCoords)
    (read : ∀ (b : baseWindow A τ) (s : unitInterval), (b,s) ∈ interiorWindow A τ d →
      (g ((rimChart (collar Q k) τ 0)
        (rootMap A hc hc' G (cylinderPoint G (pointOf A τ b) s))).val).2 = s.val) :
    ¬ DifferentiableAt ℝ g ((rimChart (collar Q k) τ 0)
      (rootMap A hc hc' G (cylinderPoint G (pointOf A τ (centerBase A τ)) t))).val := by
  let g' := fun z => ((g z).1,c*(g z).2)
  have hread : ReadsRoundedHeightOn (A := A) (G := G) τ d c g' := by
    intro b s hs
    obtain ⟨r,hr,he⟩ := parameterWindow_unscale A τ d c hc hc' (b,s) hs
    have hf := native_formula A G τ b r hc hc'
    rw [he] at hf
    change c * (g ((rimChart (collar Q k) τ 0) (nativePoint A G τ (b,s))).val).2 = s.val
    rw [← hf,read b r hr]
    exact congrArg (fun u : unitInterval => u.val) he
  have h := v.no_rounded_window_inverse pin hd c hc hc'.le v.image_mem g' hread
  rw [← native_formula A G τ (centerBase A τ) t hc hc'] at h
  intro hg
  exact h (hg.fst.prodMk (hg.snd.const_mul c))

/-- A witness and the obstruction for the actual rescaled root map,
expressed directly in the original parent phase and time variables. -/
theorem actual_rescaled_inverse_obstruction (A : Band W k E) (G : GeometricTower Q 3)
    (pin : BlockPin G) :
    ∃ (τ d c : ℝ) (hc : 0 < c) (hc' : c < 1) (t : unitInterval)
        (_ : ActualTie A G τ d c hc hc' t),
      ∀ g : E4 → CylinderCoords,
        (∀ (b : baseWindow A τ) (s : unitInterval), (b,s) ∈ interiorWindow A τ d →
          (g ((rimChart (collar Q k) τ 0)
            (rootMap A hc hc' G (cylinderPoint G (pointOf A τ b) s))).val).2 = s.val) →
        ¬ DifferentiableAt ℝ g ((rimChart (collar Q k) τ 0)
          (rootMap A hc hc' G (cylinderPoint G (pointOf A τ (centerBase A τ)) t))).val := by
  obtain ⟨τ,d,c,hc,hc',t,_,hd,⟨v⟩⟩ := actual_patch_tie A G
  exact ⟨τ,d,c,hc,hc',t,v,v.no_original_time_inverse_on_image pin hd⟩

end Poincare4D.B7ParentTie
