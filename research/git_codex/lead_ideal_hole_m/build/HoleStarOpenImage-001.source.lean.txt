import HoleStarMap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapHalfWidth gapHalfWidth_pos)
namespace HoleMGeometry.SmallLevel.ChartRadius
variable {P : List Bool → Set (List Step)} {theta : List Bool → List Step → ℝ × ℝ → ℝ}
    {e : List Bool} {p : List Step} {G : HoleMGeometry e p (theta e p)} {S : G.SmallLevel}
    {Xm : Type} [MetricSpace Xm] {qm : ↥coreK → Xm} {lam1 : ℝ} (C : S.ChartRadius qm lam1)

def apexResolution : C.Resolution := ⟨(G.basePoint,0),le_rfl,(C.bounds _).1.le⟩

theorem value_apexResolution : C.value C.apexResolution = qm G.edgeCore := rfl

def openInClosed : Set ↥(closedStar C.r) := {w | w.val ∈ openStar C.r}

theorem resolution_open_model (a : C.Resolution)
    (ha : (resolutionMap (S.g qm) C.r a).val ∈ openStar C.r) : (C.model a).val ∈ C.modelStar := by
  have hat : a.val.2 < C.r (S.g qm a.val.1) := (mem_openStar_mk (fun z => (C.bounds z).1)).mp ha
  by_cases ha0 : a.val.2 = 0
  · left
    rw [bundleDisk_eq_zero _ (gapHalfWidth_pos e)]
    change bundleRadius (theta e p) (gapHalfWidth e) (bundlePolar (theta e p) (gapHalfWidth e) a.val) = 0
    have hc : a.val.2 < 9/8 := a.property.2.trans_lt (C.bounds _).2.2
    rw [radius_bundlePolar _ _ _ a.property.1 hc,ha0]
  · right
    exact ⟨a.val.1,a.val.2,lt_of_le_of_ne a.property.1 (Ne.symm ha0),hat,rfl⟩

theorem modelStar_resolution (hqm : IsHoleModQuotient P theta e p lam1 qm)
    {b : Bundle} (hb : b ∈ G.B) (hs : b ∈ C.modelStar) :
    ∃ a : C.Resolution, (resolutionMap (S.g qm) C.r a).val ∈ openStar C.r ∧
      C.value a = qm (G.corePoint ⟨b,hb⟩) := by
  rcases hs with hd | ⟨z,t,ht,hr,rfl⟩
  · refine ⟨C.apexResolution,mk_mem_openStar (C.bounds _).1,?_⟩
    rw [C.value_apexResolution]
    apply (G.zero_value hqm hb ?_).symm
    rw [bundleDisk_eq_zero _ (gapHalfWidth_pos e)] at hd
    exact hd
  · exact ⟨⟨(z,t),ht.le,hr.le⟩,mk_mem_openStar hr,rfl⟩

theorem starMap_open_image (h1 : 1 < lam1) (hL : lam1 < G.L) (hqm : IsHoleModQuotient P theta e p lam1 qm) :
    C.starMap '' C.openInClosed = qm '' {x : ↥coreK | x.val ∈ G.F '' C.modelStar} := by
  apply Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨a,rfl⟩ := surjective_resolutionMap (S.surjective_g qm) (fun z => (C.bounds z).1.le) w
    rw [C.starMap_resolution h1 hL hqm]
    refine ⟨G.corePoint (C.model a),?_,rfl⟩
    exact ⟨(C.model a).val,C.resolution_open_model a hw,rfl⟩
  · rintro _ ⟨x,⟨b,hb,he⟩,rfl⟩
    have hbB := C.modelStar_source hb
    obtain ⟨a,ha,hvalue⟩ := C.modelStar_resolution hqm hbB hb
    refine ⟨resolutionMap (S.g qm) C.r a,ha,?_⟩
    rw [C.starMap_resolution h1 hL hqm,hvalue]
    congr 1
    exact Subtype.ext he

end HoleMGeometry.SmallLevel.ChartRadius
end Poincare4D.IdealDesign.HoleParam
