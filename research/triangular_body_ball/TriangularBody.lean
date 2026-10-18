import Poincare4D.SquareThreeSideStraightening
import Poincare4D.StandardKirbyReference
import Mathlib.Analysis.Convex.GaugeRescale

/-! The actual triangle times a closed complex disk, in genuine Euclidean
four-space. The first coordinate is the marked face's normal coordinate. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TriangularBodyBall
open Set Metric Topology
open scoped Pointwise

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Ordered coordinates `(v,u,re w,im w)` for the planar point `(u,v)`. -/
def coordinates : ((ℝ × ℝ) × ℂ) ≃ₜ E4 where
  toFun p := WithLp.toLp 2 ![p.1.2,p.1.1,p.2.re,p.2.im]
  invFun q := ((q 1,q 0),⟨q 2,q 3⟩)
  left_inv p := by rfl
  right_inv q := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
  continuous_invFun := by
    have h : Continuous (fun q : E4 => ((q 1,q 0),
        (q 2 : ℂ) + Complex.I * (q 3 : ℂ))) := by fun_prop
    convert h using 1
    funext q
    refine Prod.ext rfl ?_
    apply Complex.ext <;> simp

def coordinateLinearMap : ((ℝ × ℝ) × ℂ) →ₗ[ℝ] E4 where
  toFun := coordinates
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' a p := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change (a • p.2).re = a * p.2.re
      simp
    · change (a • p.2).im = a * p.2.im
      simp

def body (r : ℝ) : Set E4 :=
  coordinates '' (SquareThreeSideStraightening.triangle ×ˢ closedBall (0 : ℂ) r)

theorem coordinates_mem_body_iff (r : ℝ) (p : (ℝ × ℝ) × ℂ) :
    coordinates p ∈ body r ↔
      p ∈ SquareThreeSideStraightening.triangle ×ˢ closedBall (0 : ℂ) r :=
  coordinates.injective.mem_set_image

theorem body_mem_iff (r : ℝ) (q : E4) : q ∈ body r ↔
    q 0 ≤ 0 ∧ 0 ≤ q 1 + 3 * q 0 ∧ 2 * q 1 - 3 * q 0 ≤ 6 ∧
      ‖(⟨q 2,q 3⟩ : ℂ)‖ ≤ r := by
  rw [← coordinates.apply_symm_apply q, coordinates_mem_body_iff]
  change ((q 0 ≤ 0 ∧ 0 ≤ q 1 + 3 * q 0 ∧ 2 * q 1 - 3 * q 0 ≤ 6) ∧
    (⟨q 2,q 3⟩ : ℂ) ∈ closedBall 0 r) ↔ _
  rw [mem_closedBall_zero_iff]
  tauto

theorem convex_triangle : Convex ℝ SquareThreeSideStraightening.triangle := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0,hx1,hx2⟩
  rcases hy with ⟨hy0,hy1,hy2⟩
  change a * x.2 + b * y.2 ≤ 0 ∧
    0 ≤ a * x.1 + b * y.1 + 3 * (a * x.2 + b * y.2) ∧
    2 * (a * x.1 + b * y.1) - 3 * (a * x.2 + b * y.2) ≤ 6
  refine ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx0)
    (mul_nonpos_of_nonneg_of_nonpos hb hy0), ?_, ?_⟩
  · have h := add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1)
    nlinarith
  · have h := add_le_add (mul_le_mul_of_nonneg_left hx2 ha)
      (mul_le_mul_of_nonneg_left hy2 hb)
    nlinarith

theorem isCompact_triangle : IsCompact SquareThreeSideStraightening.triangle := by
  rw [← SquareThreeSideStraightening.image_square]
  exact (isCompact_Icc.prod isCompact_Icc).image
    SquareThreeSideStraightening.straighten.continuous

theorem convex_body (r : ℝ) : Convex ℝ (body r) :=
  (convex_triangle.prod (convex_closedBall (0 : ℂ) r)).linear_image coordinateLinearMap

theorem isCompact_body (r : ℝ) : IsCompact (body r) :=
  (isCompact_triangle.prod (isCompact_closedBall (0 : ℂ) r)).image coordinates.continuous

/-- Strictly inside all three planar inequalities, with normal point zero. -/
def center : E4 := coordinates (((3 / 2 : ℝ),(-1 / 3 : ℝ)),0)

theorem center_value : center = WithLp.toLp 2 ![(-1/3 : ℝ),(3/2 : ℝ),0,0] := rfl

theorem center_mem_interior {r : ℝ} (hr : 0 < r) : center ∈ interior (body r) := by
  have hs0 : IsOpen {p : ℝ × ℝ | p.2 < 0} :=
    isOpen_lt continuous_snd continuous_const
  have hs1 : IsOpen {p : ℝ × ℝ | 0 < p.1 + 3 * p.2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hs2 : IsOpen {p : ℝ × ℝ | 2 * p.1 - 3 * p.2 < 6} :=
    isOpen_lt (by fun_prop) continuous_const
  have hs : IsOpen {p : ℝ × ℝ |
      p.2 < 0 ∧ 0 < p.1 + 3 * p.2 ∧ 2 * p.1 - 3 * p.2 < 6} :=
    hs0.inter (hs1.inter hs2)
  have hsub : {p : ℝ × ℝ |
      p.2 < 0 ∧ 0 < p.1 + 3 * p.2 ∧ 2 * p.1 - 3 * p.2 < 6} ⊆
        SquareThreeSideStraightening.triangle := by
    intro p hp
    exact ⟨hp.1.le,hp.2.1.le,hp.2.2.le⟩
  have ht : ((3 / 2 : ℝ),(-1 / 3 : ℝ)) ∈
      interior SquareThreeSideStraightening.triangle :=
    interior_maximal hsub hs (by norm_num)
  have hp : (((3 / 2 : ℝ),(-1 / 3 : ℝ)),(0 : ℂ)) ∈
      interior (SquareThreeSideStraightening.triangle ×ˢ closedBall (0 : ℂ) r) := by
    rw [interior_prod_eq, interior_closedBall (0 : ℂ) hr.ne']
    exact ⟨ht, mem_ball_self hr⟩
  change coordinates _ ∈ interior (coordinates '' _)
  rw [← coordinates.image_interior]
  exact ⟨_,hp,rfl⟩

def facePoint (u : ℝ) (w : ℂ) : E4 := coordinates ((u,0),w)

theorem facePoint_value (u : ℝ) (w : ℂ) :
    facePoint u w = WithLp.toLp 2 ![0,u,w.re,w.im] := rfl

theorem facePoint_mem_body {r u : ℝ} {w : ℂ}
    (hu0 : 0 ≤ u) (hu3 : u ≤ 3) (hw : ‖w‖ ≤ r) : facePoint u w ∈ body r := by
  apply (coordinates_mem_body_iff r _).mpr
  refine ⟨?_,mem_closedBall_zero_iff.mpr hw⟩
  change (0 : ℝ) ≤ 0 ∧ 0 ≤ u + 3 * 0 ∧ 2 * u - 3 * 0 ≤ 6
  exact ⟨le_rfl,by linarith,by linarith⟩

/-- Every point of the whole closed marked face is on the actual frontier,
including all normal-disk edges and all three marked subintervals. -/
theorem facePoint_mem_frontier {r u : ℝ} {w : ℂ}
    (hu0 : 0 ≤ u) (hu3 : u ≤ 3) (hw : ‖w‖ ≤ r) :
    facePoint u w ∈ frontier (body r) := by
  have hclosed : IsClosed (SquareThreeSideStraightening.triangle ×ˢ closedBall (0 : ℂ) r) :=
    isCompact_triangle.isClosed.prod isClosed_closedBall
  have hnot : (u,(0 : ℝ)) ∉ interior SquareThreeSideStraightening.triangle := by
    intro hi
    have hsub : SquareThreeSideStraightening.triangle ⊆ (univ : Set ℝ) ×ˢ Iic (0 : ℝ) :=
      fun p hp => ⟨mem_univ _,hp.1⟩
    have h := interior_mono hsub hi
    rw [interior_prod_eq, interior_univ, interior_Iic] at h
    exact (lt_irrefl (0 : ℝ)) h.2
  have hp : ((u,0),w) ∈
      frontier (SquareThreeSideStraightening.triangle ×ˢ closedBall (0 : ℂ) r) := by
    rw [hclosed.frontier_eq]
    refine ⟨(coordinates_mem_body_iff r _).mp (facePoint_mem_body hu0 hu3 hw), ?_⟩
    rw [interior_prod_eq]
    exact fun hi => hnot hi.1
  change coordinates ((u,0),w) ∈ frontier (coordinates '' _)
  rw [← coordinates.image_frontier]
  exact ⟨_,hp,rfl⟩

end Poincare4D.TriangularBodyBall
