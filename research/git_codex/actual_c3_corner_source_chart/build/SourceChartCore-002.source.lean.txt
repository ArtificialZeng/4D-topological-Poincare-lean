import SourceChartTarget
import C3LocalChart
import RadiusCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3CornerSourceChart
open Set Metric Function Filter Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualC3LocalSourceChart (timeOpen timeOpen_nonempty timeIncl timeOpen_le
  timeIncl_isOpenEmbedding isOpenEmbedding_of_val halfTime halfTimeHomeo halfTimeHomeo_apply)
open ActualC3CornerRadiusHomeomorph
open ActualThirdCoreTrack (radialSource)
open ActualTruncatedThirdCoreIncidence (ThirdCircle TruncatedC3Source truncC3Map t₁)

/-- Both sides of the corner are retained. -/
def cornerRadial : TopologicalSpace.Opens ℝ := ⟨Ioo 0 (1/4), isOpen_Ioo⟩
lemma cornerRadial_nonempty : Nonempty cornerRadial := ⟨⟨1/8,by norm_num [cornerRadial]⟩⟩
lemma halfTime_positive_mem (r : cornerRadial) : halfTime false r ∈ Ico (0:ℝ) (0+1) := by
  have hr : 0 < (r:ℝ) ∧ (r:ℝ) < 1/4 := r.2
  rw [halfTime, ActualC3CornerFormula.radialLocalTime_pos]
  constructor <;> linarith

def radialIncl (T : LevelTree) (w : Vertex T 2) (r : cornerRadial) : ThirdCircle T w :=
  radialSource (T.kinkCount 2 w) false r

lemma radialIncl_openEmbedding (T : LevelTree) (w : Vertex T 2) :
    IsOpenEmbedding (radialIncl T w) := by
  have hq : IsOpenMap (fun x : ℝ => (x : DifferentialGeometry.Topology.loopCircle)) :=
    QuotientAddGroup.isOpenMap_coe
  have hφ : IsOpenMap (halfTime false) := by
    rw [show halfTime false = halfTimeHomeo false from (funext (halfTimeHomeo_apply false)).symm]
    exact (halfTimeHomeo false).isOpenMap
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm.continuous.comp
      (continuous_quotient_mk'.comp
        (((funext (halfTimeHomeo_apply false)) ▸ (halfTimeHomeo false).continuous).comp continuous_subtype_val))
  · intro b b' h
    have h1 := (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm.injective h
    have h2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (halfTime_positive_mem b) (halfTime_positive_mem b')).1 h1
    rw [← halfTimeHomeo_apply, ← halfTimeHomeo_apply] at h2
    exact Subtype.ext ((halfTimeHomeo false).injective h2)
  · exact (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm.isOpenMap.comp
      (hq.comp (hφ.comp cornerRadial.2.isOpenMap_subtype_val))

def trackIncl (T : LevelTree) (w : Vertex T 2) (q : timeOpen × cornerRadial) :
    {p : I × ThirdCircle T w // (p.1:ℝ)≤t₁} :=
  ⟨(timeIncl q.1,radialIncl T w q.2),timeOpen_le q.1⟩
lemma trackIncl_openEmbedding (T : LevelTree) (w : Vertex T 2) :
    IsOpenEmbedding (trackIncl T w) := by
  have hρ := radialIncl_openEmbedding T w
  refine isOpenEmbedding_of_val _ ?_ ?_ ?_
  · exact ((timeIncl_isOpenEmbedding.continuous.comp continuous_fst).prodMk
      (hρ.continuous.comp continuous_snd)).subtype_mk _
  · exact timeIncl_isOpenEmbedding.injective.prodMap hρ.injective
  · exact timeIncl_isOpenEmbedding.isOpenMap.prodMap hρ.isOpenMap

def sourceIncl (T : LevelTree) (w : Vertex T 2) (q : timeOpen × cornerRadial) :
    TruncatedC3Source T w t₁ := Sum.inr (trackIncl T w q)
lemma sourceIncl_openEmbedding (T : LevelTree) (w : Vertex T 2) :
    IsOpenEmbedding (sourceIncl T w) :=
  IsOpenEmbedding.inr.comp (trackIncl_openEmbedding T w)

def boxCoords : OpenPartialHomeomorph (ℝ×ℝ) (timeOpen × cornerRadial) :=
  (timeOpen.openPartialHomeomorphSubtypeCoe timeOpen_nonempty).symm.prod
    (cornerRadial.openPartialHomeomorphSubtypeCoe cornerRadial_nonempty).symm
lemma boxCoords_source : boxCoords.source = radiusSource := by
  have h : boxCoords.source = (timeOpen : Set ℝ) ×ˢ (cornerRadial : Set ℝ) := by
    simp [boxCoords]
  rw [h]
  ext x
  simp [timeOpen, cornerRadial, radiusSource, and_assoc]
lemma boxCoords_val {x : ℝ×ℝ} (hx : x∈boxCoords.source) :
    ((boxCoords x).1:ℝ)=x.1 ∧ ((boxCoords x).2:ℝ)=x.2 := by
  rw [boxCoords_source] at hx
  constructor
  · exact (timeOpen.openPartialHomeomorphSubtypeCoe timeOpen_nonempty).right_inv (by simpa using (show x.1 ∈ timeOpen from ⟨hx.1,hx.2.1⟩))
  · exact (cornerRadial.openPartialHomeomorphSubtypeCoe cornerRadial_nonempty).right_inv (by simpa using (show x.2 ∈ cornerRadial from hx.2.2))

def originalCornerChart (T : LevelTree) (w : Vertex T 2) :
    OpenPartialHomeomorph (ℝ×ℝ) (TruncatedC3Source T w t₁) :=
  haveI : Nonempty timeOpen := timeOpen_nonempty
  haveI : Nonempty cornerRadial := cornerRadial_nonempty
  boxCoords.trans ((sourceIncl_openEmbedding T w).toOpenPartialHomeomorph (sourceIncl T w))
lemma originalCornerChart_source (T : LevelTree) (w : Vertex T 2) :
    (originalCornerChart T w).source = radiusSource := by
  simp [originalCornerChart, boxCoords_source]
lemma originalCornerChart_form (T : LevelTree) (w : Vertex T 2) (x : ℝ×ℝ)
    (hx : x∈(originalCornerChart T w).source) :
    ∃ (h0 : x.1∈I) (h1 : ((⟨x.1,h0⟩:I):ℝ)≤t₁),
      originalCornerChart T w x = Sum.inr ⟨(⟨x.1,h0⟩,radialSource (T.kinkCount 2 w) false x.2),h1⟩ := by
  have hb := boxCoords_val (boxCoords_source.symm ▸ originalCornerChart_source T w ▸ hx)
  rw [originalCornerChart_source] at hx
  refine ⟨⟨hx.1.le,hx.2.1.le.trans (by norm_num)⟩,hx.2.1.le,?_⟩
  change Sum.inr (trackIncl T w (boxCoords x)) = _
  apply congrArg Sum.inr
  apply Subtype.ext
  exact Prod.ext (Subtype.ext hb.1) (congrArg (radialSource (T.kinkCount 2 w) false) hb.2)

/-- Positive time gives singleton fibers in the WHOLE original gluing domain. -/
lemma corner_singleton_fibers (T : LevelTree) (w : Vertex T 2) :
    ∀ y∈(originalCornerChart T w).target, ∀ a,
      originalDiskGluing T w a=originalDiskGluing T w y → a=y := by
  intro y hy a he
  obtain ⟨x,hx,rfl⟩ := (originalCornerChart T w).surjOn hy
  obtain ⟨h0,h1,hχ⟩ := originalCornerChart_form T w x hx
  have ht : 0<x.1 := (originalCornerChart_source T w ▸ hx).1
  rw [hχ] at he ⊢
  rcases a with a|a
  · exact False.elim ((ne_of_gt ht) (diskGluing_cross T w a _ he).1)
  · exact congrArg Sum.inr (diskGluing_inr_injective T w he)

end Poincare4D.ActualC3CornerSourceChart
