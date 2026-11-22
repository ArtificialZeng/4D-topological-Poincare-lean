import R11FEndpoint

noncomputable section

namespace Poincare4D.R11F

open Set Topology
open scoped Matrix
open ReferenceWhitneyIsotopy
open Section10SkeletonR2 (PlaneR2)
open ActualAdaptedWhitneyMove (standard_A_iff standard_B_iff)

private def branchSign (right : Bool) : ℝ := if right then 1 else -1

abbrev ReferenceEndpoint (right : Bool) := whitneyPt 4 (branchSign right)

private abbrev XY := (ℝ × ℝ) × (ℝ × ℝ)

private def flatten (x : Standard) : XY :=
  ((x 1,x 3),(x 0 ^ 2 + x 1 ^ 2 - 1,x 2))

private def radicand (p : XY) : ℝ := 1 + p.2.1 - p.1.1 ^ 2

private def unflatten (right : Bool) (p : XY) : Standard :=
  ![branchSign right * Real.sqrt (radicand p), p.1.1, p.2.2, p.1.2]

private theorem branchSign_sq (right : Bool) : branchSign right ^ 2 = 1 := by
  cases right <;> norm_num [branchSign]

private theorem radicand_flatten (x : Standard) : radicand (flatten x) = x 0 ^ 2 := by
  unfold radicand flatten
  ring

private def rawReferenceEndpoint (right : Bool) : OpenPartialHomeomorph Standard XY where
  toFun := flatten
  invFun := unflatten right
  source := {x | 0 < branchSign right * x 0}
  target := {p | 0 < radicand p}
  map_source' := by
    intro x hx
    change 0 < branchSign right * x 0 at hx
    change 0 < radicand (flatten x)
    rw [radicand_flatten]
    exact sq_pos_of_ne_zero (fun he => by rw [he,mul_zero] at hx; exact lt_irrefl _ hx)
  map_target' := by
    intro p hp
    change 0 < radicand p at hp
    change 0 < branchSign right * (branchSign right * √(radicand p))
    rw [← mul_assoc, ← pow_two, branchSign_sq,one_mul]
    exact Real.sqrt_pos.2 hp
  left_inv' := by
    intro x hx
    change 0 < branchSign right * x 0 at hx
    funext i
    fin_cases i <;> try rfl
    change branchSign right * √(radicand (flatten x)) = x 0
    rw [radicand_flatten,Real.sqrt_sq_eq_abs]
    cases right
    · have h : x 0 < 0 := by simp [branchSign] at hx; exact hx
      simp [branchSign,abs_of_neg h]
    · have h : 0 < x 0 := by simpa [branchSign] using hx
      simp [branchSign,abs_of_pos h]
  right_inv' := by
    intro p hp
    change 0 < radicand p at hp
    have hs : (branchSign right * √(radicand p))^2 = radicand p := by
      rw [mul_pow,branchSign_sq,one_mul,Real.sq_sqrt hp.le]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change (branchSign right * √(radicand p))^2 + p.1.1^2 - 1 = p.2.1
    rw [hs]
    unfold radicand
    ring
  open_source := isOpen_lt continuous_const (continuous_const.mul (continuous_apply 0))
  open_target := isOpen_lt continuous_const (by unfold radicand; fun_prop)
  continuousOn_toFun := by
    apply Continuous.continuousOn
    unfold flatten
    fun_prop
  continuousOn_invFun := by
    apply Continuous.continuousOn
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : XY => branchSign right * √(radicand p))
      unfold radicand
      fun_prop
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_snd
    · exact continuous_snd.comp continuous_fst

private def realPlane : (ℝ × ℝ) ≃ₜ PlaneR2 :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans (Homeomorph.piFinTwo (fun _ => ℝ))).symm

private theorem realPlane_zero : realPlane (0,0) = 0 := by
  apply realPlane.symm.injective
  rw [realPlane.symm_apply_apply]
  change (0,0) = Homeomorph.piFinTwo (fun _ => ℝ) ((EuclideanSpace.equiv (Fin 2) ℝ) 0)
  rw [map_zero]
  rfl

private theorem realPlane_eq_zero_iff (p : ℝ × ℝ) : realPlane p = 0 ↔ p = (0,0) :=
  ⟨fun h => realPlane.injective (h.trans realPlane_zero.symm),fun h => h.symm ▸ realPlane_zero⟩

private def referenceEndpointChart (right : Bool) : OpenPartialHomeomorph Standard (PlaneR2 × PlaneR2) :=
  (rawReferenceEndpoint right).trans (realPlane.prodCongr realPlane).toOpenPartialHomeomorph

private theorem referenceEndpoint_source (right : Bool) :
    ReferenceEndpoint right ∈ (referenceEndpointChart right).source := by
  rw [referenceEndpointChart,OpenPartialHomeomorph.trans_source]
  refine ⟨?_,mem_univ _⟩
  change 0 < branchSign right * (ReferenceEndpoint right) 0
  cases right <;> norm_num [branchSign,ReferenceEndpoint,whitneyPt]

private theorem referenceEndpoint_center (right : Bool) :
    referenceEndpointChart right (ReferenceEndpoint right) = (0,0) := by
  have h : flatten (ReferenceEndpoint right) = ((0,0),(0,0)) := by
    cases right <;> norm_num [flatten,ReferenceEndpoint,branchSign,whitneyPt]
  change (realPlane (flatten (ReferenceEndpoint right)).1, realPlane (flatten (ReferenceEndpoint right)).2) = _
  simp only [h,realPlane_zero]

private theorem reference_sheets (right : Bool) (y : Standard) :
    (y ∈ modelA ↔ (referenceEndpointChart right y).2 = 0) ∧
    (y ∈ modelD ↔ (referenceEndpointChart right y).1 = 0) := by
  change (y ∈ whitneyB 4 2 ↔ realPlane (flatten y).2 = 0) ∧
    (y ∈ whitneyA 4 2 ↔ realPlane (flatten y).1 = 0)
  rw [standard_A_iff,standard_B_iff,realPlane_eq_zero_iff,realPlane_eq_zero_iff]
  simp [flatten,Prod.mk.injEq,sub_eq_zero]

/-- A reference-sheet germ around the actual corner. Its model half-space
branch is fixed by the role of the hit in the original paired loop. -/
structure ReferenceCornerGerm (S : Type) [TopologicalSpace S] (D A : Set S) (p : S) (right : Bool) where
  chart : OpenPartialHomeomorph Standard S
  source : ReferenceEndpoint right ∈ chart.source
  center : chart (ReferenceEndpoint right) = p
  d_read : ∀ x ∈ chart.source, chart x ∈ D ↔ x ∈ modelD
  a_read : ∀ x ∈ chart.source, chart x ∈ A ↔ x ∈ modelA

def EndpointRead.referenceGerm {S : Type} [TopologicalSpace S] {D A : Set S} {p : S}
    (E : EndpointRead S D A p) (right : Bool) : ReferenceCornerGerm S D A p right where
  chart := (referenceEndpointChart right).trans E.chart.symm
  source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨referenceEndpoint_source right,?_⟩
    change referenceEndpointChart right (ReferenceEndpoint right) ∈ E.chart.target
    rw [referenceEndpoint_center,← E.center]
    exact E.chart.map_source E.source
  center := by
    rw [OpenPartialHomeomorph.trans_apply,referenceEndpoint_center,← E.center]
    exact E.chart.left_inv E.source
  d_read := by
    intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    have ht : referenceEndpointChart right y ∈ E.chart.target := hy.2
    rw [OpenPartialHomeomorph.trans_apply]
    have he := (E.sheets _ (E.chart.map_target ht)).2
    rw [E.chart.right_inv ht] at he
    exact he.trans (reference_sheets right y).2.symm
  a_read := by
    intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    have ht : referenceEndpointChart right y ∈ E.chart.target := hy.2
    rw [OpenPartialHomeomorph.trans_apply]
    have he := (E.sheets _ (E.chart.map_target ht)).1
    rw [E.chart.right_inv ht] at he
    exact he.trans (reference_sheets right y).1.symm

end Poincare4D.R11F
