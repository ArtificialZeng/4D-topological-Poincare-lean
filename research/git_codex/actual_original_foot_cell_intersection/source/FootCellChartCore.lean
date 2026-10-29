import FootCellStrictCutCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootCell
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualDoublePointPlumbing
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing ActualOriginalClosedMixedPairs
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {f g d : ℂ → X} {A B S : Set ℂ} {x y center : ℂ} {q : X}
  {F : FullDiskNormalFamily d S} {right : Bool}
  (P : IsolatedMixedPlumbing f g A B x y q)
  (E : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood
    center P.plumbing.radius P.plumbing.normalForm.radius right)
  (K : FootProductReparam E)

omit [T2Space X]

omit [IsManifold JFour ∞ X] in
lemma original_cell_isImage : P.plumbing.normalForm.chart.toOpenPartialHomeomorph.IsImage
    (mixedCell P) (closedPolydisk P.plumbing.radius) := by
  intro z hz
  constructor
  · intro hc
    rw [mixedCell_eq_inverse_image P]
    exact ⟨P.plumbing.normalForm.chart z,hc,
      P.plumbing.normalForm.chart.toOpenPartialHomeomorph.left_inv hz⟩
  · intro h;exact mixedCell_chart_mapsTo P h

lemma normalized_closedPolydisk (b : Bool) (r : ℝ) (v : ℂ × ℂ) :
    (outputNormalization b).symm v∈closedPolydisk r ↔ v∈closedPolydisk r := by
  cases b <;> simp [outputNormalization,closedPolydisk,and_comm]

lemma normalized_frontier_strict (b : Bool) {r : ℝ} (hr : 0<r) (v : ℂ × ℂ)
    (hn : ‖v.2‖<r) :
    (outputNormalization b).symm v∈frontier (closedPolydisk r) ↔ ‖v.1‖=r := by
  have hclosed : v.2∈closedBall (0:ℂ) r := mem_closedBall_zero_iff.mpr hn.le
  have hnot : v.2∉sphere (0:ℂ) r := by
    intro h;have hh := mem_sphere_zero_iff_norm.mp h;exact (ne_of_lt hn) hh
  have hFront : frontier (closedPolydisk r)=
      closedBall (0:ℂ) r ×ˢ sphere (0:ℂ) r ∪ sphere (0:ℂ) r ×ˢ closedBall (0:ℂ) r := by
    rw [closedPolydisk,frontier_prod_eq,isClosed_closedBall.closure_eq,
      frontier_closedBall (0:ℂ) hr.ne']
  cases b <;> simp_all [outputNormalization]

lemma product_point_in_chart (L : StrictNormalCut E K) (p : ℂ × ℂ)
    (hp : p∈cutSource K L.delta) :
    F.H (K.K p)∈P.plumbing.normalForm.chart.source :=
  E.room.image_chart (K.K_maps (L.domain hp))

lemma actual_cell_preimage (L : StrictNormalCut E K) :
    cutSource K L.delta ∩ (F.H ∘ K.K) ⁻¹' mixedCell P=
    closedBall center P.plumbing.radius ×ˢ closedBall (0:ℂ) L.delta := by
  ext p
  constructor
  · rintro ⟨hp,hc⟩
    have hcoord := (original_cell_isImage P (product_point_in_chart P E K L p hp)).mpr hc
    change P.plumbing.normalForm.chart (F.H (K.K p))∈closedPolydisk P.plumbing.radius at hcoord
    rw [K.chart_product p (L.domain hp),normalized_closedPolydisk] at hcoord
    exact ⟨by simpa [standardFootProduct,closedPolydisk,mem_closedBall,dist_eq_norm] using hcoord.1,hp.2⟩
  · intro hp
    have hdom : p∈cutSource K L.delta := ⟨K.foot_inside hp.1,hp.2⟩
    refine ⟨hdom,(original_cell_isImage P (product_point_in_chart P E K L p hdom)).mp ?_⟩
    change P.plumbing.normalForm.chart (F.H (K.K p))∈closedPolydisk P.plumbing.radius
    rw [K.chart_product p (L.domain hdom),normalized_closedPolydisk]
    exact ⟨by simpa [standardFootProduct,mem_closedBall,dist_eq_norm] using hp.1,
      mem_closedBall_zero_iff.mpr (L.bound p.2 hp.2).le⟩

lemma actual_frontier_preimage (L : StrictNormalCut E K) :
    cutSource K L.delta ∩ (F.H ∘ K.K) ⁻¹' frontier (mixedCell P)=
    sphere center P.plumbing.radius ×ˢ closedBall (0:ℂ) L.delta := by
  ext p
  constructor
  · rintro ⟨hp,hf⟩
    have hcoord := ((original_cell_isImage P).frontier
      (product_point_in_chart P E K L p hp)).mpr hf
    change P.plumbing.normalForm.chart (F.H (K.K p))∈frontier (closedPolydisk P.plumbing.radius) at hcoord
    rw [K.chart_product p (L.domain hp)] at hcoord
    have h := (normalized_frontier_strict right P.plumbing.radius_pos
      (standardFootProduct E p) (L.bound p.2 hp.2)).mp hcoord
    exact ⟨by simpa [standardFootProduct,mem_sphere,dist_eq_norm] using h,hp.2⟩
  · intro hp
    have hdom : p∈cutSource K L.delta := ⟨K.foot_inside (sphere_subset_closedBall hp.1),hp.2⟩
    refine ⟨hdom,((original_cell_isImage P).frontier
      (product_point_in_chart P E K L p hdom)).mp ?_⟩
    change P.plumbing.normalForm.chart (F.H (K.K p))∈frontier (closedPolydisk P.plumbing.radius)
    rw [K.chart_product p (L.domain hdom)]
    apply (normalized_frontier_strict right P.plumbing.radius_pos
      (standardFootProduct E p) (L.bound p.2 hp.2)).mpr
    simpa [standardFootProduct,mem_sphere,dist_eq_norm] using hp.1

end Poincare4D.ActualOriginalFootCell
