import ThirdCoreTrackTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)

def crossTime : I := ⟨1 / 8, by norm_num⟩

/-- The literal physical-boundary torus whose actual SDR image is the existing inner torus. -/
def boundaryAmbient (u : Circle × Circle) : KinkyPlumbing.Ambient :=
  (normalRadius • (u.1 : ℂ), (7 / 36 : ℝ) • (u.2 : ℂ))

theorem boundary_norms (u : Circle × Circle) :
    ‖(boundaryAmbient u).1‖ = 1 / 8 ∧ ‖(boundaryAmbient u).2‖ = 7 / 36 := by
  simp [boundaryAmbient, normalRadius]

theorem boundary_mem (u : Circle × Circle) :
    boundaryAmbient u ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  right
  change ‖(boundaryAmbient u).1‖ ≤ normalRadius ∧ ‖(boundaryAmbient u).2‖ ≤ portRadius
  rw [(boundary_norms u).1, (boundary_norms u).2]
  norm_num [normalRadius, portRadius]

def boundaryPatch (negative : Bool) (u : Circle × Circle) : GlobalSelfPlumbing.LocalPatch negative :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm
    ⟨boundaryAmbient u, boundary_mem u⟩

theorem boundary_realization (negative : Bool) (u : Circle × Circle) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (boundaryPatch negative u) = boundaryAmbient u := by
  exact congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply ⟨boundaryAmbient u, boundary_mem u⟩)

theorem boundaryPatch_mem_boundary (negative : Bool) (u : Circle × Circle) :
    boundaryPatch negative u ∈ GlobalPlumbingBoundaryDefs.localBoundary negative := by
  change ¬ (‖(KinkyPlumbing.closedRealization negative _ (boundaryPatch negative u)).1‖ < normalRadius ∨
    ‖(KinkyPlumbing.closedRealization negative _ (boundaryPatch negative u)).2‖ < normalRadius)
  rw [boundary_realization, (boundary_norms u).1, (boundary_norms u).2]
  norm_num [normalRadius]

/-- The backward boundary radius is 7/36, not the old boundary-face radius 3/16. -/
theorem actual_boundary_ray (u : Circle × Circle) :
    LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C (crossTime, boundaryAmbient u) =
      TorusNeighborhood.collarAmbient u TorusNeighborhood.innerCentre := by
  have h1 := (boundary_norms u).1
  have h2 := (boundary_norms u).2
  have hc1 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C
      ‖(boundaryAmbient u).1‖ ‖(boundaryAmbient u).2‖ = 0 := by
    rw [h1,h2]
    norm_num [LocalPlumbingRetraction.coefficient, GlobalPlumbingRetraction.C, normalRadius, portRadius]
  have hc2 : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C
      ‖(boundaryAmbient u).2‖ ‖(boundaryAmbient u).1‖ = 5 / 7 := by
    rw [h1,h2]
    norm_num [LocalPlumbingRetraction.coefficient, GlobalPlumbingRetraction.C, normalRadius, portRadius]
  simp only [LocalPlumbingRetraction.homotopyAmbient, AffineMap.lineMap_apply_module,
    LocalPlumbingRetraction.retractionAmbient, LocalPlumbingRetraction.scaled,
    Prod.fst_swap, Prod.snd_swap, hc1, hc2]
  apply Prod.ext <;>
    simp [boundaryAmbient, crossTime, TorusNeighborhood.collarAmbient, TorusNeighborhood.innerCentre,
      TorusNeighborhood.collarWidth, ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap,
      normalRadius, portRadius] <;> ring

/-- Pointwise equality inside the original depth-one quotient block. -/
theorem original_inner_torus_as_track (T : LevelTree) (v : Vertex T 1)
    (j : Fin (T.kinkCount 1 v)) (u : Circle × Circle) :
    blockIn T 1 v (FiniteKinkRetraction.homotopyFun (T.sign 1 v)
      (crossTime, FiniteKinkPlumbing.localInclusion (T.sign 1 v) j
        (boundaryPatch (T.sign 1 v j) u))) = TorusNeighborhood.innerTorPoint T v j u := by
  rw [FiniteKinkRetraction.homotopyFun_local]
  unfold TorusNeighborhood.innerTorPoint TorusNeighborhood.collarPoint
  congr 2
  apply (KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 v j)
    (by norm_num : normalRadius ≤ portRadius)).injective
  rw [GlobalPlumbingRetraction.localHomotopy, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C
    (crossTime, KinkyPlumbing.closedRealization (T.sign 1 v j) _ (boundaryPatch (T.sign 1 v j) u)) = _
  rw [boundary_realization]
  exact actual_boundary_ray u

end Poincare4D.ActualThirdCoreTrack
