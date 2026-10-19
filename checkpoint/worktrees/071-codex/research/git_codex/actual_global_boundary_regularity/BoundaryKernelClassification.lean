import JointBoundaryRegularity

/-! Exact classification of ORIGINAL joint correction kernels meeting either
actual end.  No assertion that W or an entire level is boundaryless is made. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualGlobalBoundaryRegularity

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleCharts
open AllStrataCommonCut ActualJointRoundingContract ActualThreeStratumJointPatch
open ActualEndRoundingPatch ActualInteriorMorseCorrection HCCommonEndCutContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- Every point of an actual interior kernel is a native interior point, from
the original F chart target and A's genuine radius and unchanged-chart data. -/
theorem interior_kernel_isInteriorPoint (A : JointRoundings F c η)
    (p : InteriorAt (g := g) (u := u) (v := v) c)
    {x : CappedCylinder (U : Set P)} (hx : x ∈ kernel A (.inl p)) :
    ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint x := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hyr : morseNorm 5 y ≤ (F.interior.D p.val).R :=
    hy.trans ((A.qI p).R₁_R₂.le.trans ((A.qI p).R₂_le.trans (A.sameI p).2.2.2))
  have hsrc := (F.interior.D p.val).closedBall_subset_source y hyr
  apply F.interior.interior p.val
  rw [(A.sameI p).1]
  exact (F.interior.D p.val).χ.map_source hsrc

/-- The literal top half has height at least one half, so no bottom endpoint
lies in ANY top kernel, independently of which old bottom boxes exist. -/
theorem bottom_not_mem_top_kernel {k : ℕ} {hk : k ≤ 4} {c₀ : ℝ} {f : U → ℝ}
    (D : MorseChart 4 k hk c₀ fourModel f) (e : unitInterval) (R : ℝ) (x : P) :
    bottom (U : Set P) x ∉ topKernel U D e R := by
  rintro ⟨a, _, ha⟩
  have htime := congrArg (fun z : CappedCylinder (U : Set P) => (z.val.2 : ℝ)) ha
  change 1 - (e : ℝ) * (a.2 : ℝ) / 2 = 0 at htime
  have hmul : (e : ℝ) * (a.2 : ℝ) ≤ 1 :=
    calc
      (e : ℝ) * (a.2 : ℝ) ≤ 1 * (a.2 : ℝ) := mul_le_mul_of_nonneg_right e.property.2 a.2.property.1
      _ ≤ 1 := by simpa only [one_mul] using a.2.property.2
  linarith

/-- The literal bottom half has height at most one half, excluding every top
endpoint from ANY bottom kernel. -/
theorem top_not_mem_bottom_kernel {k : ℕ} {hk : k ≤ 4} {c₀ : ℝ} {f : P → ℝ}
    (D : MorseChart 4 k hk c₀ fourModel f) (e : unitInterval) (R : ℝ) (x : U) :
    top (U : Set P) x ∉ bottomKernel U D e R := by
  rintro ⟨a, _, ha⟩
  have htime := congrArg (fun z : CappedCylinder (U : Set P) => (z.val.2 : ℝ)) ha
  change (e : ℝ) * (a.2 : ℝ) / 2 = 1 at htime
  have hmul : (e : ℝ) * (a.2 : ℝ) ≤ 1 :=
    calc
      (e : ℝ) * (a.2 : ℝ) ≤ 1 * (a.2 : ℝ) := mul_le_mul_of_nonneg_right e.property.2 a.2.property.1
      _ ≤ 1 := by simpa only [one_mul] using a.2.property.2
  linarith

theorem bottom_isBoundaryPoint (x : P) :
    ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)).IsBoundaryPoint (bottom (U : Set P) x) := by
  change bottom (U : Set P) x ∈ ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)).boundary _
  rw [CappedBoundary.boundary_eq_ends U]
  exact Or.inl ⟨x, rfl⟩

theorem top_isBoundaryPoint (x : U) :
    ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)).IsBoundaryPoint (top (U : Set P) x) := by
  change top (U : Set P) x ∈ ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)).boundary _
  rw [CappedBoundary.boundary_eq_ends U]
  exact Or.inr ⟨x, rfl⟩

/-- Every joint kernel encountered on the bottom is an actual BOTTOM kernel.
Interior kernels miss the native boundary; top kernels miss physical time 0. -/
theorem bottom_mem_allKernels_iff (A : JointRoundings F c η) (x : P) :
    bottom (U : Set P) x ∈ allKernels A ↔
      ∃ p : BottomAt (f₀ := f₀) (u := u) (v := v) c,
        bottom (U : Set P) x ∈ kernel A (.inr (.inl p)) := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rcases i with p | (p | p)
    · have hint := interior_kernel_isInteriorPoint A p hi
      exact False.elim (((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)).isInteriorPoint_iff_not_isBoundaryPoint
        (bottom (U : Set P) x) |>.mp hint <| bottom_isBoundaryPoint x)
    · exact ⟨p, hi⟩
    · exact False.elim (bottom_not_mem_top_kernel (F.top.D p.val) (F.top.e p.val) (A.qT p).R₁ x hi)
  · rintro ⟨p, hp⟩
    exact mem_iUnion.2 ⟨.inr (.inl p), hp⟩

/-- The symmetric exact classification at the top actual endpoint. -/
theorem top_mem_allKernels_iff (A : JointRoundings F c η) (x : U) :
    top (U : Set P) x ∈ allKernels A ↔
      ∃ p : TopAt (f₁ := f₁) (u := u) (v := v) c,
        top (U : Set P) x ∈ kernel A (.inr (.inr p)) := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rcases i with p | (p | p)
    · have hint := interior_kernel_isInteriorPoint A p hi
      exact False.elim (((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)).isInteriorPoint_iff_not_isBoundaryPoint
        (top (U : Set P) x) |>.mp hint <| top_isBoundaryPoint x)
    · exact False.elim (top_not_mem_bottom_kernel (F.bottom.D p.val) (F.bottom.e p.val) (A.qB p).R₁ x hi)
    · exact ⟨p, hi⟩
  · rintro ⟨p, hp⟩
    exact mem_iUnion.2 ⟨.inr (.inr p), hp⟩

end Poincare4D.ActualGlobalBoundaryRegularity

#print axioms Poincare4D.ActualGlobalBoundaryRegularity.bottom_mem_allKernels_iff
#print axioms Poincare4D.ActualGlobalBoundaryRegularity.top_mem_allKernels_iff
