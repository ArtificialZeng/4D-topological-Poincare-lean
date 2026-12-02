import B7ParentTieCollar
import B7CylinderInterior

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped ContDiff Manifold
open DifferentialGeometry.Topology unitInterval
namespace Poincare4D.B7ParentTie

open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open BlockSpineConstruction (localCoordinates localRun localBoundary_iff_rim positive_local_iff localRim)
open B7CylinderRim
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open B7Thinning B7RetainedScale B7IdentityScale SmoothStageLead
open B7AngularRepair (Rooms)
open B7OuterCollar (CylinderCoords OuterRooms cylinderPoint)
open SSRimCharts (rimChart)

variable {Q : LevelTree} {J : Rooms Q} {W : OuterRooms J} {k : RootPort Q} {E : Extension Q k}

def centerBase (A : Band W k E) (τ : ℝ) : baseWindow A τ :=
  ⟨center k τ,center_mem A τ⟩

def localBase {Q : LevelTree} {k : RootPort Q}
    (u : GlobalSelfPlumbing.LocalPatch (RootSign Q k)) : FiniteKinkPlumbing.LocalPatches (RootSign Q) :=
  ⟨k,u⟩

def runPoint {Q : LevelTree} {k : RootPort Q}
    (u : GlobalSelfPlumbing.LocalPatch (RootSign Q k)) (t : unitInterval) : Ambient :=
  (localCoordinates (RootSign Q k) (localRun (RootSign Q) t (localBase u)).2 : Ambient)

structure ActualTie (A : Band W k E) (G : GeometricTower Q 3) (τ d c : ℝ)
    (hc : 0 < c) (hc' : c < 1) (t : unitInterval) where
  base : GlobalSelfPlumbing.LocalPatch (RootSign Q k)
  time_mem : (centerBase A τ,t) ∈ interiorWindow A τ d
  time_pos : 0 < t.val
  time_lt : t.val < 1
  base_eq : (pointOf A τ (centerBase A τ)).val =
    FiniteKinkPlumbing.localInclusion (RootSign Q) k base
  base_rim : (localCoordinates (RootSign Q k) base : Ambient) ∈ localRim
  base_tie : ‖(localCoordinates (RootSign Q k) base : Ambient).1‖ =
    ‖(localCoordinates (RootSign Q k) base : Ambient).2‖
  source_mem : nativePoint A G τ (centerBase A τ,t) ∈ (rimChart (collar Q k) τ 0).source
  image_mem : nativePoint A G τ (centerBase A τ,constTime c hc.le hc'.le t) ∈
    (rimChart (collar Q k) τ 0).source

/-- At the actual outer room radius the pinned cylinder meets the tie.
The source and the rescaled point fit a single admitted original rim chart. -/
theorem actual_patch_tie (A : Band W k E) (G : GeometricTower Q 3) :
    ∃ (τ d c : ℝ) (hc : 0 < c) (hc' : c < 1) (t : unitInterval),
      0 < d ∧ d ≤ windowSize A ∧ Nonempty (ActualTie A G τ d c hc hc' t) := by
  obtain ⟨τ,u,he,hr⟩ := pointOf_center_tie k A
  obtain ⟨d,c,hc,hc',hd,hdw,_,hread⟩ := exists_shared_rim_support A G τ
  have hd' : d ≤ 1/8 := hdw.trans ((min_le_right _ _).trans (min_le_left _ _))
  let t : unitInterval := ⟨1-d/2,by constructor <;> linarith⟩
  let b := centerBase A τ
  have hdist : dist b.val (center k τ) < d := by simpa [b,centerBase] using hd
  have hlow : 1-d < t.val := by change 1-d < 1-d/2; linarith
  have hlt : t.val < 1 := by change 1-d/2 < 1; linarith
  have hpos : 0 < t.val := by linarith
  have hp : FiniteKinkPlumbing.localInclusion (RootSign Q) k u ∈ PlacementContract.positiveFace (RootSign Q) :=
    he ▸ (pointOf A τ ⟨center k τ,center_mem A τ⟩).property
  have hlocal := (positive_local_iff (RootSign Q) (localBase u)).1 hp
  have hu : (localCoordinates (RootSign Q k) u : Ambient) ∈ localRim :=
    (localBoundary_iff_rim (RootSign Q k) u).1 hlocal
  obtain ⟨hs,hi⟩ := hread b t hdist hlow
  exact ⟨τ,d,c,hc,hc',t,hd,hdw,⟨⟨u,⟨hdist,hlow,hlt⟩,hpos,hlt,he,hu,hr,hs,hi⟩⟩⟩

variable {A : Band W k E} {G : GeometricTower Q 3} {τ d c : ℝ}
  {hc : 0 < c} {hc' : c < 1} {t : unitInterval}

theorem ActualTie.exact_reads (v : ActualTie A G τ d c hc hc' t) (pin : BlockPin G) :
    let p := pointOf A τ (centerBase A τ)
    let u := localBase v.base
    let t' := constTime c hc.le hc'.le t
    nativePoint A G τ (centerBase A τ,t) =
      rootIn Q (FiniteKinkPlumbing.localsInclusion (RootSign Q) (localRun (RootSign Q) t u)) ∧
    rootMap A hc hc' G (cylinderPoint G p t) =
      rootIn Q (FiniteKinkPlumbing.localsInclusion (RootSign Q) (localRun (RootSign Q) t' u)) ∧
    ‖(runPoint v.base t).1‖ = t.val*N ∧ ‖(runPoint v.base t).2‖ = t.val*N ∧
    ‖(runPoint v.base t').1‖ = c*t.val*N ∧ ‖(runPoint v.base t').2‖ = c*t.val*N := by
  let p := pointOf A τ (centerBase A τ)
  let u := localBase v.base
  let t' := constTime c hc.le hc'.le t
  have hs := congrArg (rootIn Q) (local_flow G pin p t u v.base_eq)
  have ht := congrArg (rootIn Q) (local_flow G pin p t' u v.base_eq)
  have hn := local_tie_persists t u v.base_rim v.base_tie
  have hn' := local_tie_persists t' u v.base_rim v.base_tie
  refine ⟨hs,?_,hn.1,hn.2,hn'.1,hn'.2⟩
  rw [native_formula]
  exact ht

/-- A real reader of the same local pinned height has no derivative
at either original patch point. The neighborhoods are in the actual
local plumbing realization of the selected root port. -/
theorem ActualTie.inverse_impossible (v : ActualTie A G τ d c hc hc' t)
    (s : unitInterval) (hs : s = t ∨ s = constTime c hc.le hc'.le t)
    (g : Ambient → CylinderCoords)
    (read : ∀ᶠ z in 𝓝 (runPoint v.base s),
      ∃ p : GlobalSelfPlumbing.LocalPatch (RootSign Q k),
        (localCoordinates (RootSign Q k) p : Ambient) = z ∧
        (g z).2 = BlockSpineConstruction.height (RootSign Q)
          (FiniteKinkPlumbing.localInclusion (RootSign Q) k p)) :
    ¬ DifferentiableAt ℝ g (runPoint v.base s) := by
  have ht : 0 < s.val := by
    rcases hs with rfl | rfl
    · exact v.time_pos
    · exact mul_pos hc v.time_pos
  have h := local_tie_persists s (localBase v.base) v.base_rim v.base_tie
  have he : ‖(runPoint v.base s).1‖ = ‖(runPoint v.base s).2‖ := h.1.trans h.2.symm
  have hp : 0 < ‖(runPoint v.base s).1‖ := h.1.symm ▸ mul_pos ht N_pos
  apply local_inverse_obstruction (Q := Q) g he hp
  filter_upwards [read] with z hz
  obtain ⟨p,hp,hg⟩ := hz
  exact ⟨localBase p,hp,hg⟩

end Poincare4D.B7ParentTie
