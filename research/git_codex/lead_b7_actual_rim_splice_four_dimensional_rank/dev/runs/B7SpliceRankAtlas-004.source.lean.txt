import B7SpliceRankManifold
import ActualExplicitSeamAtlas

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped ContDiff Manifold
namespace Poincare4D.B7SpliceRank

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower SmoothStage physicalBoundary)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead SSRimCharts
open B7RimGerm (graftPortSeam originalPortSeam)
open GlobalSelfPlumbing (Ambient)
open B7FullRim (placedRadius placementHostCollar)
open B7Theorem42Actual (ChildTree)
open SSLeafCrossing (crossingPatch)
open B7SectorSplice (Scale Fits domain formula)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}
variable {P : Scale} {r η : ℝ}

/-- The model formulas agree through the actual host crossing transition
on any overlap of their source chart domains. -/
theorem hostOut_transition (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ υ φ : ℝ) {x : Stage S n}
    (hx : x ∈ patch C' η τ θ) (hy : x ∈ patch C' η υ φ) :
    let f := ((crossingPatch C τ).half).extend (𝓡∂ 4)
    let g := ((crossingPatch C υ).half).extend (𝓡∂ 4)
    g (f.symm (hostOut P r (rimChart C' τ θ x).val)) =
      hostOut P r (rimChart C' υ φ x).val := by
  dsimp only
  let f := ((crossingPatch C τ).half).extend (𝓡∂ 4)
  let g := ((crossingPatch C υ).half).extend (𝓡∂ 4)
  have h := host_read C' C F τ θ hx
  have h' := host_read C' C F υ φ hy
  have hRead : f (formula C' C P r η x) = hostOut P r (rimChart C' τ θ x).val := h.2
  have hleft := f.left_inv (show formula C' C P r η x ∈ f.source by simpa [f] using h.1)
  change g (f.symm (hostOut P r (rimChart C' τ θ x).val)) =
      hostOut P r (rimChart C' υ φ x).val
  rw [← hRead,hleft]
  exact h'.2

/-- The source half-space boundary is the original physical boundary.
The same output lies in the physical interior of the original host. -/
theorem physicalBoundary_read (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ : ℝ) {x : Stage S n} (hx : x ∈ patch C' η τ θ) :
    (x ∈ physicalBoundary S n ↔ (rimChart C' τ θ x).val 0 = 0) ∧
      formula C' C P r η x ∉ physicalBoundary Q m := by
  obtain ⟨q,hq,hw,rfl⟩ := patch_rep C' τ θ hx
  exact ⟨(C'.boundary q hq.1).trans (SSRimRounding.rim_height C' τ θ hw),
    B7SectorSplice.spliceMap_avoids_boundary C' C F hq⟩

/-- A pointwise atlas cover suffices. Each point needs only the two
displayed charts belonging to its actual splice window. -/
theorem rank_of_pointwise_atlas (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (A' : SmoothStage S n) (A : SmoothStage Q m)
    (h : ∀ x ∈ domain C' η, ∃ τ θ, x ∈ patch C' η τ θ ∧
      rimChart C' τ θ ∈ A'.charts.atlas ∧ (crossingPatch C τ).half ∈ A.charts.atlas) :
    letI := A'.charts
    letI := A.charts
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (formula C' C P r η) (domain C' η) ∧
      ∀ x ∈ domain C' η, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (formula C' C P r η) x) := by
  let := A'.charts
  let := A.charts
  have hAt (x : Stage S n) (hx : x ∈ domain C' η) :
      ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (formula C' C P r η) x ∧
        Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (formula C' C P r η) x) := by
    obtain ⟨τ,θ,hp,hs,ht⟩ := h x hx
    exact point_on_patch C' C F τ θ A' A hs ht hp
  exact ⟨fun x hx => (hAt x hx).1.contMDiffWithinAt, fun x hx => (hAt x hx).2⟩

/-- Membership is supplied directly by the explicit stage construction
when the input collars are its own actual chart collars. -/
theorem canonicalRank (s' : SeamIndex S n) (s : SeamIndex Q m)
    (F : Fits P (ActualExplicitSeam.collar s') (ActualExplicitSeam.collar s) r η) :
    let C' := ActualExplicitSeam.collar s'
    let C := ActualExplicitSeam.collar s
    letI := (ActualExplicitSeam.smoothStage S n).charts
    letI := (ActualExplicitSeam.smoothStage Q m).charts
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (formula C' C P r η) (domain C' η) ∧
      ∀ x ∈ domain C' η, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (formula C' C P r η) x) :=
  rankTarget_holds _ _ F (ActualExplicitSeam.smoothStage S n)
    (ActualExplicitSeam.smoothStage Q m) (ActualExplicitSeam.rim_mem_atlas s')
    (ActualExplicitSeam.crossing_mem_atlas s)

/-- The explicit chart construction on the same original graft and host
stage types at the selected original port. -/
theorem canonicalOriginalRank (h41 : theorem41Strong) (G : GeometricTower Q 3)
    (pin : BlockPin G) (p : PortIndex Q 0)
    (F : Fits P (ActualExplicitSeam.collar (graftPortSeam Q (ChildTree h41 G pin) 2 p))
      (ActualExplicitSeam.collar (originalPortSeam Q 2 p)) ((originalPortSeam Q 2 p).delta / 2) η) :
    let C' := ActualExplicitSeam.collar (graftPortSeam Q (ChildTree h41 G pin) 2 p)
    let C := ActualExplicitSeam.collar (originalPortSeam Q 2 p)
    let r := (originalPortSeam Q 2 p).delta / 2
    letI := (ActualExplicitSeam.smoothStage (B7GraftSource.tree Q (ChildTree h41 G pin)) 3).charts
    letI := (ActualExplicitSeam.smoothStage Q 3).charts
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (formula C' C P r η) (domain C' η) ∧
      ∀ x ∈ domain C' η, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (formula C' C P r η) x) :=
  canonicalRank _ _ F

/-- The depth-zero collar read is fixed by the original mark, independently
of which certified collar supplies the local smooth coordinates. -/
theorem collars_agree_on_mark {D : StageBase Q m} (C : SeamCollar B s) (E : SeamCollar D s)
    {q : Ambient} (hσ : q.1.im = 0) (hρ : ‖q.2‖ ≤ s.delta) :
    C.Γ q = E.Γ q := by
  have model {J : StageBase Q m} (V : SeamCollar J s) : q ∈ seamModel s.delta V.ε := by
    refine ⟨?_,hρ.trans_lt (lt_add_of_pos_right _ V.ε_pos),Or.inr hρ⟩
    simpa [hσ] using V.ε_pos
  obtain ⟨t,hphase,hnorm,ht⟩ := C.seam q (model C) hσ hρ
  obtain ⟨v,hphase',hnorm',hv⟩ := E.seam q (model E) hσ hρ
  have he : t = v := Prod.ext (hphase.trans hphase'.symm) (Subtype.ext (hnorm.trans hnorm'.symm))
  rw [ht,hv,he]

/-- The explicit canonical atlas option and the accepted placement have
the same value at every original marked rim point. -/
theorem canonicalOriginal_eq_on_rim (h41 : theorem41Strong) (G : GeometricTower Q 3)
    (pin : BlockPin G) (p : PortIndex Q 0)
    (F : Fits P (ActualExplicitSeam.collar (graftPortSeam Q (ChildTree h41 G pin) 2 p))
      (ActualExplicitSeam.collar (originalPortSeam Q 2 p)) (placedRadius p) η)
    (τ θ : ℝ) :
    let C' := ActualExplicitSeam.collar (graftPortSeam Q (ChildTree h41 G pin) 2 p)
    let C := ActualExplicitSeam.collar (originalPortSeam Q 2 p)
    let x := C'.Γ (B7RimGerm.rimPoint (graftPortSeam Q (ChildTree h41 G pin) 2 p).delta τ θ)
    formula C' C P (placedRadius p) η x = (B7Theorem42Actual.actualPlacement h41 G pin).I.into x := by
  dsimp only
  let C' := ActualExplicitSeam.collar (graftPortSeam Q (ChildTree h41 G pin) 2 p)
  let C := ActualExplicitSeam.collar (originalPortSeam Q 2 p)
  let E := placementHostCollar Q p
  let r := placedRadius p
  let q := B7RimGerm.rimPoint r τ θ
  have hr := B7FullRim.placedRadius_pos p
  have hrl := B7FullRim.placedRadius_lt p
  rw [B7SectorSplice.formula_rim C' C F τ θ]
  have hc : C.Γ q = E.Γ q :=
    collars_agree_on_mark C E (Complex.ofReal_im τ) ((norm_polar hr.le θ).trans_le hrl.le)
  change C.Γ q = _
  rw [hc]
  have he := B7FullRim.placedFullMap_eq_placement_on_rim h41 G pin p C' τ θ
  dsimp only at he
  rw [B7FullRim.placedFullMap, B7FullRim.fullMap_center C' E τ θ r 1 hr hrl one_ne_zero] at he
  exact he

end Poincare4D.B7SpliceRank
