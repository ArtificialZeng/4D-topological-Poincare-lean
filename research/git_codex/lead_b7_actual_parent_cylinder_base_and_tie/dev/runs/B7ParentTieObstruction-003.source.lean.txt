import B7ParentTieOpenPatch

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped ContDiff Manifold
open DifferentialGeometry.Topology unitInterval
namespace Poincare4D.B7ParentTie

open GlobalSelfPlumbing (Ambient)
open BlockSpineConstruction (localCoordinates localRun)
open B7CylinderRim
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open B7Thinning B7RetainedScale B7IdentityScale
open B7AngularRepair (Rooms)
open B7OuterCollar (CylinderCoords OuterRooms cylinderPoint)

variable {Q : LevelTree} {J : Rooms Q} {W : OuterRooms J} {k : RootPort Q} {E : Extension Q k}
  {A : Band W k E} {G : GeometricTower Q 3} {τ d c : ℝ} {hc : 0 < c}
  {hc' : c < 1} {t : unitInterval}

/-- The claimed read is only evaluated on the actual positive-time
window. The variable `s` is the time of that representative, so a reader
at the image uses `c*t` before undoing the constant rescaling. -/
def ReadsHeightOn (τ d scale : ℝ) (g : Ambient → CylinderCoords) : Prop :=
  ∀ (b : baseWindow A τ) (s : unitInterval), (b,s) ∈ parameterWindow A τ d scale →
    ∀ p : GlobalSelfPlumbing.LocalPatch (RootSign Q k),
      (localCoordinates (RootSign Q k) p : Ambient) ∈ smallCross →
      cylinderPoint G (pointOf A τ b) s = FiniteKinkPlumbing.localInclusion (RootSign Q) k p →
      (g (localCoordinates (RootSign Q k) p : Ambient)).2 = s.val

/-- The accepted pointwise obstruction applies on a genuine
neighborhood in the source or rescaled image, because the pinned
cylinder window occupies an open set of the actual root block. -/
theorem ActualTie.no_window_inverse (v : ActualTie A G τ d c hc hc' t) (pin : BlockPin G)
    (hd : d ≤ windowSize A) (scale : ℝ) (hscale : 0 < scale) (hscale' : scale ≤ 1)
    (g : Ambient → CylinderCoords) (read : ReadsHeightOn (A := A) (G := G) τ d scale g) :
    ¬ DifferentiableAt ℝ g (runPoint v.base (constTime scale hscale.le hscale' t)) := by
  let s := constTime scale hscale.le hscale' t
  let p := (localRun (RootSign Q) s (localBase v.base)).2
  let U := timePatch A G τ d scale
  have hs : 0 < s.val := mul_pos hscale v.time_pos
  have hs' : s.val < 1 := (mul_lt_of_lt_one_right hscale v.time_lt).trans_le hscale'
  have hbt : (centerBase A τ,s) ∈ parameterWindow A τ d scale :=
    ⟨v.time_mem.1,mul_lt_mul_of_pos_left v.time_mem.2.1 hscale,mul_lt_of_lt_one_right hscale v.time_lt⟩
  have hrun : cylinderPoint G (pointOf A τ (centerBase A τ)) s =
      FiniteKinkPlumbing.localInclusion (RootSign Q) k p :=
    local_flow G pin _ s (localBase v.base) v.base_eq
  have hp : FiniteKinkPlumbing.localInclusion (RootSign Q) k p ∈ U :=
    hrun ▸ (show overlapBlock A G τ (centerBase A τ,s) ∈ U from ⟨_,hbt,rfl⟩)
  have hz := local_tie_persists s (localBase v.base) v.base_rim v.base_tie
  have hr₁ : ‖(localCoordinates (RootSign Q k) p : Ambient).1‖ = s.val*N := hz.1
  have hr₂ : ‖(localCoordinates (RootSign Q k) p : Ambient).2‖ = s.val*N := hz.2
  have hlt : s.val*N < N := mul_lt_of_lt_one_left N_pos hs'
  have hsmall : (localCoordinates (RootSign Q k) p : Ambient) ∈ smallCross :=
    ⟨hr₁.symm ▸ hlt,hr₂.symm ▸ hlt⟩
  have hU : IsOpen U := timePatch_open A G τ d scale hd hscale
  have he := eventually_local_in_open U hU p hsmall hp
  apply local_inverse_obstruction (Q := Q) g (hr₁.trans hr₂.symm) (hr₁.symm ▸ mul_pos hs N_pos)
  filter_upwards [he] with z hz
  obtain ⟨hsmall',p',hp',hu⟩ := hz
  obtain ⟨⟨b,q⟩,hb,hr⟩ := hu
  refine ⟨localBase p',hp',?_⟩
  change cylinderPoint G (pointOf A τ b) q = FiniteKinkPlumbing.localInclusion (RootSign Q) k p' at hr
  have hq := read b q hb p' (hp'.symm ▸ hsmall') hr
  have hheight := pinned_height G pin (pointOf A τ b) q
  rw [hr] at hheight
  exact (congrArg (fun w : Ambient => (g w).2) hp'.symm).trans (hq.trans hheight.symm)

/-- An inverse supplying the original positive height fails at both
the actual source and actual constant-scale image in native local
coordinates. -/
theorem ActualTie.no_source_or_image_inverse (v : ActualTie A G τ d c hc hc' t) (pin : BlockPin G)
    (hd : d ≤ windowSize A) (g₀ g₁ : Ambient → CylinderCoords)
    (r₀ : ReadsHeightOn (A := A) (G := G) τ d 1 g₀)
    (r₁ : ReadsHeightOn (A := A) (G := G) τ d c g₁) :
    (¬ DifferentiableAt ℝ g₀ (runPoint v.base t)) ∧
    (¬ DifferentiableAt ℝ g₁ (runPoint v.base (constTime c hc.le hc'.le t))) := by
  have he : constTime 1 zero_le_one le_rfl t = t := Subtype.ext (one_mul _)
  have h := v.no_window_inverse pin hd 1 zero_lt_one le_rfl g₀ r₀
  rw [he] at h
  exact ⟨h,v.no_window_inverse pin hd c hc hc'.le g₁ r₁⟩

end Poincare4D.B7ParentTie
