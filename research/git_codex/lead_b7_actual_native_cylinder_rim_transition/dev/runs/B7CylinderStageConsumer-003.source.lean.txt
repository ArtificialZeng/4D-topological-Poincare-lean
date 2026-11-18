import B7CylinderInterior

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.B7CylinderRim

open InteriorHalfSpace (E4)
open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open PlacementContractR3 (Stage GeometricTower)
open SmoothStageLead B7Thinning B7RetainedScale B7IdentityScale
open B7AngularRepair (Rooms)
open B7OuterCollar (OuterRooms)
open SSRimCharts (rimChart)

variable {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q}
  {E : Extension Q k} (A : Band W k E)

def stageRootMap (G : GeometricTower Q 3) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Stage Q 3 → Stage Q 3 :=
  haveI : Nonempty (RootBlock Q) := ⟨(pointOf A 0 ⟨center k 0,center_mem A 0⟩).val⟩
  rootMap A hc hc' G ∘ invFun (rootIn Q)

theorem stageRootMap_root (G : GeometricTower Q 3) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (x : RootBlock Q) : stageRootMap A G hc hc' (rootIn Q x) = rootMap A hc hc' G x := by
  let : Nonempty (RootBlock Q) := ⟨x⟩
  have hi : Injective (rootIn Q) := blockIn_injective Q 3 0 (Nat.zero_le 3) (rootVertex Q)
  change rootMap A hc hc' G (invFun (rootIn Q) (rootIn Q x)) = _
  rw [leftInverse_invFun hi x]

/-- Turn the exact real formula of the actual patched root into the
manifold consumer in the atlas of the original supplied collars. -/
theorem stage_consumer (G : GeometricTower Q 3) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (τ : ℝ) (U : Set (RootBlock Q)) (F : E4 → E4)
    (hx : MapsTo (rootIn Q) U (rimChart (collar Q k) τ 0).source)
    (hy : MapsTo (rootMap A hc hc' G) U (rimChart (collar Q k) τ 0).source)
    (heq : ∀ x ∈ U,
      F ((rimChart (collar Q k) τ 0) (rootIn Q x)).val =
        ((rimChart (collar Q k) τ 0) (rootMap A hc hc' G x)).val)
    (hs : ContDiffOn ℝ ∞ F ((fun x : RootBlock Q =>
      ((rimChart (collar Q k) τ 0) (rootIn Q x)).val) '' U)) :
    letI := (overlapAtlas Q).charts
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (stageRootMap A G hc hc') (rootIn Q '' U) := by
  let := (overlapAtlas Q).charts
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage Q 3) := (overlapAtlas Q).manifold
  let e := rimChart (collar Q k) τ 0
  have hm : e ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (Stage Q 3) :=
    IsManifold.subset_maximalAtlas (rim_mem_overlapAtlas k τ 0)
  have hsrc : rootIn Q '' U ⊆ e.source := image_subset_iff.mpr hx
  have htar : MapsTo (stageRootMap A G hc hc') (rootIn Q '' U) e.source := by
    rintro _ ⟨x,hx',rfl⟩
    rw [stageRootMap_root]
    exact hy hx'
  apply (contMDiffOn_iff_of_mem_maximalAtlas' hm hm hsrc htar).2
  have hd : (e.extend (𝓡∂ 4)) '' (rootIn Q '' U) =
      (fun x : RootBlock Q => (e (rootIn Q x)).val) '' U := by
    rw [image_image]
    rfl
  rw [hd]
  apply hs.congr
  rintro _ ⟨x,hx',rfl⟩
  change (e.extend (𝓡∂ 4)) (stageRootMap A G hc hc' ((e.extend (𝓡∂ 4)).symm
    ((e.extend (𝓡∂ 4)) (rootIn Q x)))) = F (e (rootIn Q x)).val
  rw [OpenPartialHomeomorph.extend_left_inv _ (hx hx'),stageRootMap_root]
  exact (heq x hx').symm

end Poincare4D.B7CylinderRim
