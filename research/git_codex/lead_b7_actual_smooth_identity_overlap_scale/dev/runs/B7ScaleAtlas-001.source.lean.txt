import B7ScaleOverlap
import ActualExplicitSeamAtlas

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContDiff Manifold
namespace Poincare4D.B7IdentityScale

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (GeometricTower SmoothStage)
open SmoothStageLead B7Thinning B7RetainedScale B7OuterCollar
open B7Theorem42Actual (certifiedCollars)
open B7AngularRepair (Rooms)
open SSRimCharts (rimChart)
open InteriorHalfSpace (E4)

variable {Q : LevelTree}

/-- Assemble the original stage atlas using the very collars that defined
the accepted angular rooms. This does not change either stage type. -/
def overlapAtlas (Q : LevelTree) : SmoothStage Q 3 :=
  smoothStageOf (certifiedCollars Q).base (fun s => SSRimRounding.roundedSeam ((certifiedCollars Q).seam s))

theorem rim_mem_overlapAtlas (k : RootPort Q) (τ θ : ℝ) :
    rimChart (collar Q k) τ θ ∈ (overlapAtlas Q).charts.atlas :=
  smoothStageOf_atlas (certifiedCollars Q).base
    (fun s => SSRimRounding.roundedSeam ((certifiedCollars Q).seam s))
    (Sum.inr (Sum.inr ⟨rootSeam Q k,Sum.inr (τ,θ)⟩))

variable {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
  (A : Band W k E)

theorem admitted_connected_overlap (G : GeometricTower Q 3) (τ : ℝ) :
    rimChart (collar Q k) τ 0 ∈ (overlapAtlas Q).charts.atlas ∧
      ∃ (d c : ℝ) (hc : 0 < c) (hc' : c < 1),
        0 < d ∧ IsConnected (overlapBlock A G τ '' nativeDomain A τ d) ∧
        ∀ x ∈ overlapBlock A G τ '' nativeDomain A τ d,
          rootIn Q x ∈ (rimChart (collar Q k) τ 0).source ∧
          rootMap A hc hc' G x ∈ (rimChart (collar Q k) τ 0).source := by
  obtain ⟨d,c,hc,hc',hd,_,_,hconn,hread⟩ := exists_connected_shared_overlap A G τ
  exact ⟨rim_mem_overlapAtlas k τ 0,d,c,hc,hc',hd,hconn,hread⟩

theorem scale_has_real_rim_read (τ : ℝ) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∃ ρ : E4 → ℝ, ContDiff ℝ ∞ ρ ∧
      ∀ b : baseWindow A τ,
        ρ ((rimChart (collar Q k) τ 0) (rootIn Q (pointOf A τ b).val)).val =
          (patchedScale A hc hc').scale (pointOf A τ b) :=
  ⟨fun _ => c,contDiff_const,fun b => (pointOf_scale A τ b hc hc').symm⟩

/-- A direct consumer in the admitted original rim atlas. Its remaining
input is the exact smooth chart transition for the pinned cylinder. -/
theorem overlap_in_rim_atlas (G : GeometricTower Q 3) (τ : ℝ) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    [ChartedSpace (EuclideanHalfSpace 4) (RootBlock Q)]
    (U : Set (RootBlock Q)) (V : Set CylinderCoords)
    (read : RootBlock Q → CylinderCoords) (targetCoords : CylinderCoords → EuclideanHalfSpace 4)
    (sourceSmooth : ContMDiffOn (𝓡∂ 4) (𝓘(ℝ,CylinderCoords)) ∞ read U)
    (targetSmooth : ContMDiffOn (𝓘(ℝ,CylinderCoords)) (𝓡∂ 4) ∞ targetCoords V)
    (target : MapsTo (verticalFormula (fun _ => c) ∘ read) U V)
    (targetMem : MapsTo targetCoords V (rimChart (collar Q k) τ 0).target)
    (sourceRead : ∀ x ∈ U, ∃ (b : baseWindow A τ) (t : unitInterval),
      x = cylinderPoint G (pointOf A τ b) t ∧ read x = (b.val,t.val))
    (targetRead : ∀ (b : baseWindow A τ) (t : unitInterval), (b.val,t.val) ∈ V →
      nativePoint A G τ (b,t) ∈ (rimChart (collar Q k) τ 0).source ∧
        targetCoords (b.val,t.val) = (rimChart (collar Q k) τ 0) (nativePoint A G τ (b,t))) :
    letI := (overlapAtlas Q).charts
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (rootMap A hc hc' G) U := by
  let := (overlapAtlas Q).charts
  let _ : IsManifold (𝓡∂ 4) ∞ (PlacementContractR3.Stage Q 3) := (overlapAtlas Q).manifold
  let e := rimChart (collar Q k) τ 0
  have he : e ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (PlacementContractR3.Stage Q 3) :=
    IsManifold.subset_maximalAtlas (rim_mem_overlapAtlas k τ 0)
  have hw := (contMDiffOn_symm_of_mem_maximalAtlas he).comp targetSmooth targetMem
  refine overlap_contMDiffOn A G τ hc hc' U V read (e.symm ∘ targetCoords)
    sourceSmooth hw target sourceRead ?_
  intro b t h
  obtain ⟨hs,hr⟩ := targetRead b t h
  exact congrArg e.symm hr |>.trans (e.left_inv hs)

end Poincare4D.B7IdentityScale
