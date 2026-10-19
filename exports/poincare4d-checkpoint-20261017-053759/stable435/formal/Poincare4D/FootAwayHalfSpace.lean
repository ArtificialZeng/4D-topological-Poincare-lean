import Poincare4D.UnitBallHalfSpace
import Poincare4D.CocoreBallNeighborhood
import Poincare4D.CutSeamLocalization

/-! Actual foot-boundary charts away from the complete closed attaching
disk, excluding the entire original tube and the entire other foot. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FootAwayHalfSpace
open Set Metric Topology
open ActualParentKirbyBridge
abbrev E3 := CocoreBall.E3
abbrev S3 := CocoreSphereChart.S3
abbrev Spatial := UnitBallHalfSpace.Spatial

def awayNeighborhood (negative b : Bool) : Set S3 :=
  (range (CutTubeBoundary.sphereTube negative))ᶜ ∩
    (range (CutParentCocore.sphereCocore negative (!b)))ᶜ

theorem isOpen_awayNeighborhood (negative b : Bool) : IsOpen (awayNeighborhood negative b) :=
  (CutTubeBoundary.isClosedEmbedding_sphereTube negative).isClosed_range.isOpen_compl.inter
    (CutParentCocore.isClosedEmbedding_sphereCocore negative (!b)).isClosed_range.isOpen_compl

theorem footPoint_not_mem_tube (negative b : Bool) (p : Cocore)
    (haway : p ∉ range (tubeCutDisk negative)) :
    CutParentCocore.sphereCocore negative b p ∉ range (CutTubeBoundary.sphereTube negative) := by
  intro ht
  have hm : CutParentCocore.sphereCocore negative b p ∈
      range (CutTubeBoundary.sphereTube negative) ∩
        range (CutParentCocore.sphereCocore negative b) := ⟨ht,mem_range_self p⟩
  rw [CutTubeBoundary.sphereTube_intersection_sphereCocore] at hm
  obtain ⟨w,hw⟩ := hm
  exact haway ⟨w,(CutParentCocore.isClosedEmbedding_sphereCocore negative b).injective hw⟩

theorem footPoint_mem_awayNeighborhood (negative b : Bool) (p : Cocore)
    (haway : p ∉ range (tubeCutDisk negative)) :
    CutParentCocore.sphereCocore negative b p ∈ awayNeighborhood negative b :=
  ⟨footPoint_not_mem_tube negative b p haway,
    disjoint_left.mp (CutSeamLocalization.disjoint_other_foot negative b) (mem_range_self p)⟩

theorem mem_sphereBall_iff_foot (negative b : Bool) {x : S3}
    (hx : x ∈ awayNeighborhood negative b) :
    x ∈ range (CutDumbbell.sphereBall negative) ↔ x ∈ CocoreBallNeighborhood.foot negative b := by
  rw [CutSeamLocalization.mem_range_sphereBall_iff]
  constructor
  · rintro (ht | ⟨c,hc⟩)
    · exact (hx.1 ht).elim
    · by_cases hcb : c = b
      · exact hcb ▸ hc
      · have hco : c = !b := by cases c <;> cases b <;> simp_all
        exact (hx.2 (hco ▸ hc)).elim
  · intro hf
    exact Or.inr ⟨b,hf⟩

def ambientInverse (negative b : Bool) : OpenPartialHomeomorph S3 E3 :=
  ((CocoreBallNeighborhood.isOpenEmbedding_ambientChart negative b).toOpenPartialHomeomorph
    (CocoreBallNeighborhood.ambientChart negative b)).symm

theorem ambientInverse_source (negative b : Bool) :
    (ambientInverse negative b).source = range (CocoreBallNeighborhood.ambientChart negative b) := by
  simp [ambientInverse]

theorem ambientInverse_apply (negative b : Bool) (x : E3) :
    ambientInverse negative b (CocoreBallNeighborhood.ambientChart negative b x) = x :=
  (CocoreBallNeighborhood.isOpenEmbedding_ambientChart negative b).toOpenPartialHomeomorph_left_inv _

theorem ambientInverse_right_inv (negative b : Bool) {x : S3}
    (hx : x ∈ range (CocoreBallNeighborhood.ambientChart negative b)) :
    CocoreBallNeighborhood.ambientChart negative b (ambientInverse negative b x) = x :=
  (CocoreBallNeighborhood.isOpenEmbedding_ambientChart negative b).toOpenPartialHomeomorph_right_inv _ hx

def chart (negative b : Bool) (q : sphere (0:E3) 1) : OpenPartialHomeomorph S3 Spatial :=
  ((ambientInverse negative b).trans (UnitBallHalfSpace.chart q)).restrOpen
    (awayNeighborhood negative b) (isOpen_awayNeighborhood negative b)

theorem chart_source (negative b : Bool) (q : sphere (0:E3) 1) :
    (chart negative b q).source =
      (range (CocoreBallNeighborhood.ambientChart negative b) ∩
        ambientInverse negative b ⁻¹' (UnitBallHalfSpace.chart q).source) ∩
          awayNeighborhood negative b := by
  rw [chart,OpenPartialHomeomorph.restrOpen_source,
    OpenPartialHomeomorph.trans_source,ambientInverse_source]

theorem mem_sphereBall_iff_chart_nonneg (negative b : Bool) (q : sphere (0:E3) 1)
    {x : S3} (hx : x ∈ (chart negative b q).source) :
    x ∈ range (CutDumbbell.sphereBall negative) ↔ 0 ≤ (chart negative b q x).1.2 := by
  rw [chart_source] at hx
  let y : E3 := ambientInverse negative b x
  have hy : y ∈ (UnitBallHalfSpace.chart q).source := hx.1.2
  have he : CocoreBallNeighborhood.ambientChart negative b y = x :=
    ambientInverse_right_inv negative b hx.1.1
  calc
    x ∈ range (CutDumbbell.sphereBall negative) ↔
        x ∈ CocoreBallNeighborhood.foot negative b := mem_sphereBall_iff_foot negative b hx.2
    _ ↔ y ∈ closedBall (0:E3) 1 := by
      rw [←he]
      change y ∈ CocoreBallNeighborhood.ambientChart negative b ⁻¹'
        CocoreBallNeighborhood.foot negative b ↔ _
      rw [CocoreBallNeighborhood.preimage_foot]
    _ ↔ 0 ≤ (chart negative b q x).1.2 := UnitBallHalfSpace.mem_closedBall_iff_chart_nonneg q hy

theorem ambientChart_homeomorph (negative b : Bool) (p : Cocore) :
    CocoreBallNeighborhood.ambientChart negative b (CocoreBall.homeomorph p:E3) =
      CutParentCocore.sphereCocore negative b p := by
  rw [CocoreBallNeighborhood.ambientChart_restrict,CocoreBall.parameterization_homeomorph]

/-- A genuine ambient S3 half-space chart at any original foot boundary
point outside its entire original closed attaching disk. -/
theorem exists_foot_away_halfSpace_chart (negative b : Bool) (p : Cocore)
    (hp : CocoreBall.boundaryPredicate p) (haway : p ∉ range (tubeCutDisk negative)) :
    ∃ e : OpenPartialHomeomorph S3 Spatial,
      CutParentCocore.sphereCocore negative b p ∈ e.source ∧
      e (CutParentCocore.sphereCocore negative b p) = ((0,0),0) ∧
      ∀ x ∈ e.source, x ∈ range (CutDumbbell.sphereBall negative) ↔ 0 ≤ (e x).1.2 := by
  let q : sphere (0:E3) 1 :=
    ⟨(CocoreBall.homeomorph p:E3),(CocoreBall.homeomorph_mem_sphere_iff p).mpr hp⟩
  refine ⟨chart negative b q,?_,?_,fun _ hx => mem_sphereBall_iff_chart_nonneg negative b q hx⟩
  · rw [chart_source]
    refine ⟨⟨⟨q,?_⟩,?_⟩,footPoint_mem_awayNeighborhood negative b p haway⟩
    · exact ambientChart_homeomorph negative b p
    · change ambientInverse negative b (CutParentCocore.sphereCocore negative b p) ∈
        (UnitBallHalfSpace.chart q).source
      rw [←ambientChart_homeomorph negative b p,ambientInverse_apply]
      exact UnitBallHalfSpace.center_mem_chart_source q
  · change UnitBallHalfSpace.chart q
      (ambientInverse negative b (CutParentCocore.sphereCocore negative b p)) = _
    rw [←ambientChart_homeomorph negative b p,ambientInverse_apply]
    exact UnitBallHalfSpace.chart_center q

end Poincare4D.FootAwayHalfSpace
