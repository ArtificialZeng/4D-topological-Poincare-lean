import HoleQuotientBase
import IdealStepThreeTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapHalfWidth gapHalfWidth_pos)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)
namespace HoleMGeometry
variable {P : List Bool → Set (List Step)} {theta : List Bool → List Step → ℝ × ℝ → ℝ}
    {e : List Bool} {p : List Step} (G : HoleMGeometry e p (theta e p))

def basePoint : G.Base := G.faceBase (0,leftEndpoint e,0) ⟨by norm_num,Or.inl rfl⟩

theorem basePoint_mem : G.basePoint ∈ holeTop (theta e p) (gapHalfWidth e)
    (Poincare4D.BingShrinking.Whitehead.CantorExit.gapCentre e) := G.faceBase_mem _ _

def edgeBundle : Bundle := bundlePolar (theta e p) (gapHalfWidth e) (G.basePoint,0)

theorem edge_hole : G.edgeBundle ∈ bundleHole (leftEndpoint e) (rightEndpoint e) := by
  rw [gap_left_eq,gap_right_eq]
  exact polar_holeTop (gapHalfWidth_pos e) G.edgeH G.basePoint_mem ⟨le_rfl,zero_le_one⟩

theorem edge_source : G.edgeBundle ∈ G.B := G.body (Or.inr G.edge_hole)

def edgeCore : ↥coreK := G.corePoint ⟨G.edgeBundle,G.edge_source⟩

theorem edgeCore_hole : G.edgeCore ∈ holeSet e p := by
  have him := placed_bundleHole G.q G.st e
  rw [← G.path_eq] at him
  change G.F G.edgeBundle ∈ closedHole e p
  rw [← him]
  exact ⟨G.edgeBundle,G.edge_hole,rfl⟩

theorem zero_value {Xm : Type} [MetricSpace Xm] {qm : ↥coreK → Xm} {lam1 : ℝ}
    (hqm : IsHoleModQuotient P theta e p lam1 qm) {b : Bundle} (hb : b ∈ G.B)
    (hzero : bundleRadius (theta e p) (gapHalfWidth e) b = 0) :
    qm (G.corePoint ⟨b,hb⟩) = qm G.edgeCore := by
  apply (hqm.2.2 _ _).mpr
  refine Or.inr (Or.inl ⟨(G.F_disk_iff hb).mpr hzero,(G.F_disk_iff G.edge_source).mpr ?_⟩)
  exact bundlePolar_zero_radius _ _ _

theorem image_hole_model {b : Bundle} (hb : b ∈ bundleHole (leftEndpoint e) (rightEndpoint e)) :
    G.corePoint ⟨b,G.body (Or.inr hb)⟩ ∈ holeSet e p := by
  have him := placed_bundleHole G.q G.st e
  rw [← G.path_eq] at him
  change G.F b ∈ closedHole e p
  rw [← him]
  exact ⟨b,hb,rfl⟩

end HoleMGeometry
end Poincare4D.IdealDesign.HoleParam
