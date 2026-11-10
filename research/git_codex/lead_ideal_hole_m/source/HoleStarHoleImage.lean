import HoleStarMap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth gapHalfWidth_pos)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)
namespace HoleMGeometry.SmallLevel.ChartRadius
variable {P : List Bool → Set (List Step)} {theta : List Bool → List Step → ℝ × ℝ → ℝ}
    {e : List Bool} {p : List Step} {G : HoleMGeometry e p (theta e p)} {S : G.SmallLevel}
    {Xm : Type} [MetricSpace Xm] {qm : ↥coreK → Xm} {lam1 : ℝ} (C : S.ChartRadius qm lam1)

def holeInClosed : Set ↥(closedStar C.r) := {w | w.val ∈ starLike (S.quotientHeight qm)}

theorem resolution_hole_value (h1 : 1 < lam1) (hL : lam1 < G.L) (hqm : IsHoleModQuotient P theta e p lam1 qm)
    (a : C.Resolution) (ha : (resolutionMap (S.g qm) C.r a).val ∈ starLike (S.quotientHeight qm)) :
    C.value a ∈ qm '' holeSet e p := by
  have hq := S.quotientHeight_spec h1 hL hqm
  have hat : a.val.2 ≤ S.quotientHeight qm (S.g qm a.val.1) :=
    (mem_closedStar_mk (fun z => (hq.2 z).1)).mp ha
  have hac : a.val.2 < 9/8 := a.property.2.trans_lt (C.bounds _).2.2
  by_cases ha0 : a.val.2 = 0
  · have hv : C.value a = qm G.edgeCore := G.zero_value hqm (C.model a).property (by
      change bundleRadius (theta e p) (gapHalfWidth e) (bundlePolar (theta e p) (gapHalfWidth e) a.val) = 0
      rw [radius_bundlePolar _ _ _ a.property.1 hac,ha0])
    rw [hv]
    exact ⟨G.edgeCore,G.edgeCore_hole,rfl⟩
  · have htq : a.val.2 ≤ bundleHoleHeight (theta e p) (gapHalfWidth e) (gapCentre e) a.val.1 :=
      hat.trans_eq (congrFun (S.quotientHeight_comp h1 hL hqm) a.val.1)
    have hs := ((bundleHoleHeight_spec G.contH (gapHalfWidth_pos e) G.edgeH).2.2 a.val.1 a.val.2).mpr ⟨a.property.1,htq⟩
    have hb : (C.model a).val ∈ bundleHole (leftEndpoint e) (rightEndpoint e) := by
      rw [gap_left_eq,gap_right_eq]
      exact hs.2.resolve_left ha0
    exact ⟨G.corePoint (C.model a),G.image_hole_model hb,rfl⟩

theorem hole_model_resolution (h1 : 1 < lam1) (hL : lam1 < G.L) (hqm : IsHoleModQuotient P theta e p lam1 qm)
    {b : Bundle} (hb : b ∈ bundleHole (leftEndpoint e) (rightEndpoint e)) :
    ∃ a : C.Resolution, (resolutionMap (S.g qm) C.r a).val ∈ starLike (S.quotientHeight qm) ∧
      C.value a = qm (G.corePoint ⟨b,G.body (Or.inr hb)⟩) := by
  have hbB := G.body (Or.inr hb)
  have hc : bundleRadius (theta e p) (gapHalfWidth e) b < 9/8 := G.cap hbB
  have hq := S.quotientHeight_spec h1 hL hqm
  by_cases hz : bundleRadius (theta e p) (gapHalfWidth e) b = 0
  · let a : C.Resolution := ⟨(G.basePoint,0),le_rfl,(C.bounds _).1.le⟩
    refine ⟨a,mk_mem_closedStar (hq.2 _).1,?_⟩
    change qm G.edgeCore = _
    exact (G.zero_value hqm hbB hz).symm
  · have hp : 0 < bundleRadius (theta e p) (gapHalfWidth e) b :=
      lt_of_le_of_ne (bundleRadius_nonneg _ _ b) (Ne.symm hz)
    let b' : BundleOff (theta e p) (gapHalfWidth e) := ⟨b,hp,hc⟩
    let a0 := bundleToCoordinates (theta e p) (gapHalfWidth e) b'
    have he : (bundleFromCoordinates (theta e p) (gapHalfWidth e) a0).val = b :=
      congrArg Subtype.val (from_to_bundle _ _ b')
    have htq0 : a0.2.val ≤ bundleHoleHeight (theta e p) (gapHalfWidth e) (gapCentre e) a0.1 := by
      apply (bundleHole_iff_height G.contH (gapHalfWidth_pos e) G.edgeH a0.1 a0.2).mp
      rw [he,← gap_left_eq,← gap_right_eq]
      exact hb
    have htq : a0.2.val ≤ S.quotientHeight qm (S.g qm a0.1) := by
      rw [show S.quotientHeight qm (S.g qm a0.1) = bundleHoleHeight (theta e p) (gapHalfWidth e) (gapCentre e) a0.1 from
        congrFun (S.quotientHeight_comp h1 hL hqm) a0.1]
      exact htq0
    let a : C.Resolution := ⟨(a0.1,a0.2.val),a0.2.property.1.le,htq.trans (C.above _).le⟩
    refine ⟨a,mk_mem_closedStar htq,?_⟩
    have hm : (C.model a).val = b := (bundlePolar_from _ _ a0.1 a0.2).trans he
    change qm (G.corePoint (C.model a)) = _
    congr 1
    exact Subtype.ext (congrArg G.F hm)

theorem starMap_hole_image (h1 : 1 < lam1) (hL : lam1 < G.L) (hqm : IsHoleModQuotient P theta e p lam1 qm) :
    C.starMap '' C.holeInClosed = qm '' holeSet e p := by
  apply Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨a,rfl⟩ := surjective_resolutionMap (S.surjective_g qm) (fun z => (C.bounds z).1.le) w
    rw [C.starMap_resolution h1 hL hqm]
    exact C.resolution_hole_value h1 hL hqm a hw
  · rintro _ ⟨x,hx,rfl⟩
    have him := placed_bundleHole G.q G.st e
    rw [← G.path_eq] at him
    have hxx : x.val ∈ placedBundle G.q G.st '' bundleHole (leftEndpoint e) (rightEndpoint e) := by
      rw [him]
      exact hx
    obtain ⟨b,hb,he⟩ := hxx
    obtain ⟨a,ha,hv⟩ := C.hole_model_resolution h1 hL hqm hb
    refine ⟨resolutionMap (S.g qm) C.r a,ha,?_⟩
    rw [C.starMap_resolution h1 hL hqm,hv]
    congr 1
    exact Subtype.ext he

end HoleMGeometry.SmallLevel.ChartRadius
end Poincare4D.IdealDesign.HoleParam
