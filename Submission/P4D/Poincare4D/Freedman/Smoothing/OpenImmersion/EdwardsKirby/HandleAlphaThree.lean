import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.HandleCollarStraightening
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AlphaPlane

noncomputable section

/-! Actual three-dimensional alpha from two planar insertions, and its
product with the spatial attaching-side interval. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyRelativeHandle
open Set Topology Function EdwardsKirbyPeriodization
open scoped ContinuousMap
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

abbrev AlphaThreeTorus := Fin 2 → PeriodCircle
abbrev AlphaThreeSource := AlphaInterval × AlphaThreeTorus

private theorem alphaThreeAdvance_mem (p : AlphaInterval × PeriodCircle) :
    (alphaPlane p).1 ∈ alphaInterval := by
  have h := abs_lt.mp (alphaPlane_bounds p).1
  change -6 < (alphaPlane p).1 ∧ (alphaPlane p).1 < 6
  constructor <;> linarith [h.1, h.2]

private def alphaThreeAdvance : C(AlphaInterval × PeriodCircle, AlphaInterval) :=
  ⟨fun p => ⟨(alphaPlane p).1, alphaThreeAdvance_mem p⟩,
    (continuous_fst.comp alphaPlane.continuous).subtype_mk alphaThreeAdvance_mem⟩

private def alphaThreeInput₁ : C(AlphaThreeSource, AlphaInterval × PeriodCircle) :=
  ⟨fun p => (p.1, p.2 0), continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)⟩

private def alphaThreeInput₂ : C(AlphaThreeSource, AlphaInterval × PeriodCircle) :=
  ⟨fun p => (alphaThreeAdvance (alphaThreeInput₁ p), p.2 1),
    (alphaThreeAdvance.continuous.comp alphaThreeInput₁.continuous).prodMk
      ((continuous_apply 1).comp continuous_snd)⟩

def alphaThree : C(AlphaThreeSource, Spatial) :=
  ⟨fun p => ![(alphaPlane (alphaThreeInput₂ p)).1,
    (alphaPlane (alphaThreeInput₁ p)).2, (alphaPlane (alphaThreeInput₂ p)).2], by
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop⟩

theorem injective_alphaThree : Injective alphaThree := by
  intro p q he
  have h₂ : alphaPlane (alphaThreeInput₂ p) = alphaPlane (alphaThreeInput₂ q) :=
    Prod.ext (congrFun he 0) (congrFun he 2)
  have hi₂ := injective_alphaPlane h₂
  have hc₂ := congrArg (fun z : AlphaInterval × PeriodCircle => (z.1 : ℝ)) hi₂
  change (alphaPlane (alphaThreeInput₁ p)).1 = (alphaPlane (alphaThreeInput₁ q)).1 at hc₂
  have hi₁ := injective_alphaPlane (Prod.ext hc₂ (congrFun he 1))
  apply Prod.ext
  · exact congrArg (fun z : AlphaInterval × PeriodCircle => z.1) hi₁
  · funext i
    fin_cases i
    · exact congrArg Prod.snd hi₁
    · exact congrArg Prod.snd hi₂

theorem alphaThree_coordinate_bounds (p : AlphaThreeSource) (i : Fin 3) :
    |alphaThree p i| < 4 := by
  fin_cases i
  · exact (alphaPlane_bounds (alphaThreeInput₂ p)).1
  · exact (alphaPlane_bounds (alphaThreeInput₁ p)).2
  · exact (alphaPlane_bounds (alphaThreeInput₂ p)).2

theorem alphaThree_mem_cube (p : AlphaThreeSource) : alphaThree p ∈ SpatialCube := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).mpr
    (fun i => by simpa only [Real.norm_eq_abs] using (alphaThree_coordinate_bounds p i).le)

private theorem small_coordinate (x : Metric.closedBall (0 : Spatial) 3) (i : Fin 3) :
    |x.1 i| ≤ 3 := by
  have hn : ‖x.1‖ ≤ 3 := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
  have hi := norm_le_pi_norm x.1 i
  rw [Real.norm_eq_abs] at hi
  exact hi.trans hn

private theorem central_first_mem (x : Metric.closedBall (0 : Spatial) 3) :
    x.1 0 ∈ alphaInterval := by
  have h := abs_le.mp (small_coordinate x 0)
  change -6 < x.1 0 ∧ x.1 0 < 6
  constructor <;> linarith [h.1, h.2]

def alphaThreeCentralInput : C(Metric.closedBall (0 : Spatial) 3, AlphaThreeSource) :=
  ⟨fun x => (⟨x.1 0, central_first_mem x⟩, fun i => (x.1 i.succ : PeriodCircle)),
    (((continuous_apply 0).comp continuous_subtype_val).subtype_mk central_first_mem).prodMk
      (continuous_pi fun i => (AddCircle.continuous_mk' (8 : ℝ)).comp
        ((continuous_apply i.succ).comp continuous_subtype_val))⟩

theorem alphaThree_central (x : Metric.closedBall (0 : Spatial) 3) :
    alphaThree (alphaThreeCentralInput x) = x.1 := by
  let p := alphaThreeCentralInput x
  have h₁ : alphaPlane (alphaThreeInput₁ p) = (x.1 0, x.1 1) := by
    exact alphaPlane_central _ (small_coordinate x 0) (small_coordinate x 1)
  have hc₁ : ((alphaThreeInput₂ p).1 : ℝ) = x.1 0 := congrArg Prod.fst h₁
  have h₂ : alphaPlane (alphaThreeInput₂ p) = (x.1 0, x.1 2) := by
    change alphaPlane ((alphaThreeInput₂ p).1, (x.1 2 : PeriodCircle)) = _
    rw [alphaPlane_central _ (by rw [hc₁]; exact small_coordinate x 0)
      (small_coordinate x 2), hc₁]
  funext i
  fin_cases i
  · exact congrArg Prod.fst h₂
  · exact congrArg Prod.snd h₁
  · exact congrArg Prod.snd h₂

theorem isOpenEmbedding_alphaThree : IsOpenEmbedding alphaThree := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let E₂ := Fin 2 → E₁
  let H := EuclideanSpace ℝ (Fin 3)
  let eCircle : PeriodCircle ≃ₜ Circle := AddCircle.homeomorphCircle (by norm_num)
  let : ChartedSpace E₁ PeriodCircle := eCircle.symm.chartedSpace
  let : ChartedSpace E₂ AlphaThreeTorus :=
    inferInstanceAs (ChartedSpace (ModelPi (fun _ : Fin 2 => E₁)) AlphaThreeTorus)
  let : ChartedSpace ℝ AlphaInterval := inferInstanceAs (ChartedSpace ℝ alphaInterval)
  let : ChartedSpace (ModelProd ℝ E₂) AlphaThreeSource := inferInstance
  let eS : (ℝ × E₂) ≃L[ℝ] H :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E₁, E₂, H, Module.finrank_pi_fintype])
  let eSmodel : ModelProd ℝ E₂ ≃ₜ H := eS.toHomeomorph
  let eT : Spatial ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by simp [Spatial, H])
  let : ChartedSpace H AlphaThreeSource :=
    DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := AlphaThreeSource) eSmodel
  let : ChartedSpace H Spatial :=
    DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := Spatial) eT.toHomeomorph
  exact isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨alphaThree.continuous, injective_alphaThree,
      DifferentialGeometry.Topology.isOpenMap_of_continuous_injective
        (E := H) alphaThree.continuous injective_alphaThree⟩

/-- The side is a spatial product coordinate, not an embedding parameter. -/
def sideAlpha : C(Side × AlphaThreeSource, HandleSpace) :=
  ⟨fun p => (p.1, alphaThree p.2), continuous_fst.prodMk (alphaThree.continuous.comp continuous_snd)⟩

theorem injective_sideAlpha : Injective sideAlpha :=
  (injective_id : Injective (id : Side → Side)).prodMap injective_alphaThree

theorem isOpenEmbedding_sideAlpha : IsOpenEmbedding sideAlpha :=
  Topology.IsOpenEmbedding.prodMap
    (show IsOpenEmbedding (id : Side → Side) from Topology.IsOpenEmbedding.id)
    isOpenEmbedding_alphaThree

end EdwardsKirbyRelativeHandle
