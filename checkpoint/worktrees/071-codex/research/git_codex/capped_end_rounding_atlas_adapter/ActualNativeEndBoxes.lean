import NativeEndFamilies

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.CappedEndRounding
open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseSlabCrossing ProperMorseHandleAttachment ProperJointHandles
open EndLocalRounding

/-- The original complete closed handle lies strictly inside the original
smooth Morse-chart radius. No new half-box is chosen. -/
theorem original_handle_model_small {n k : ℕ} {hk : k≤n} {c : ℝ}
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}
    (D : MorseChart n k hk c I f) (q : StandardHandle k (n-k)) :
    morseNorm n (modelHandleMap hk (handleHeight D) (handleRadius D) q)<
      min D.R D.smoothRadius := by
  have hpos := lt_min D.radius_pos D.smoothRadius_pos
  have hs : Real.sqrt (2*handleHeight D+2*handleRadius D^2) ≤
      min D.R D.smoothRadius/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(half_pos hpos).le,?_⟩
    dsimp [handleHeight,handleRadius]
    nlinarith [sq_nonneg (min D.R D.smoothRadius)]
  have hheight : 0<handleHeight D := by
    dsimp [handleHeight]
    positivity
  exact ((modelHandleMap_norm_le hk _ _ hheight.le q).trans hs).trans_lt
    (half_lt_self hpos)

theorem original_handle_inverse {n k : ℕ} {hk : k≤n} {c : ℝ}
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}
    (D : MorseChart n k hk c I f) (q : StandardHandle k (n-k)) :
    D.χ.symm (closedHandle D q)=modelHandleMap hk (handleHeight D) (handleRadius D) q :=
  D.χ.left_inv (D.closedBall_subset_source _
    ((original_handle_model_small D q).trans_le (min_le_left _ _)).le)

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}

theorem bottom_native_box_value (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (q : StandardHandle (B.k p) (4-B.k p) × unitInterval) :
    bottomEndFamily U (B.D p) ε r δ R₀ R₁ s
      (bottomHalf U (closedHandle (B.D p)) (B.e p) q)=
      boxFamily (B.D p) (B.e p) ε r δ R₀ R₁ s q := by
  change endFamily _ _ _ _ _ _ _ _ ((B.D p).χ.symm (closedHandle (B.D p) q.1),_)=_
  rw [original_handle_inverse]
  rfl

theorem top_native_box_value (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (q : StandardHandle (T.k p) (4-T.k p) × unitInterval) :
    topEndFamily U (T.D p) ε r δ R₀ R₁ s
      (topHalf U (closedHandle (T.D p)) (T.e p) q)=
      boxFamily (T.D p) (T.e p) ε r δ R₀ R₁ s q := by
  dsimp only [topEndFamily,topHalf,topRay]
  rw [dite_eq_left (show (closedHandle (T.D p) q.1).val∈U from (closedHandle (T.D p) q.1).property)]
  change endFamily _ _ _ _ _ _ _ _ ((T.D p).χ.symm (closedHandle (T.D p) q.1),
    1-(1-(T.e p:ℝ)*(q.2:ℝ)/2))=_
  rw [original_handle_inverse]
  unfold boxFamily
  congr 2
  ring

theorem bottom_native_box_one (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (q : StandardHandle (B.k p) (4-B.k p) × unitInterval) :
    bottomEndFamily U (B.D p) ε r δ R₀ R₁ 1
      (bottomHalf U (closedHandle (B.D p)) (B.e p) q)=
      g (bottomHalf U (closedHandle (B.D p)) (B.e p) q)-f₀ p.val-ε := by
  rw [bottom_native_box_value,boxFamily_one,B.value]

theorem top_native_box_one (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (q : StandardHandle (T.k p) (4-T.k p) × unitInterval) :
    topEndFamily U (T.D p) ε r δ R₀ R₁ 1
      (topHalf U (closedHandle (T.D p)) (T.e p) q)=
      g (topHalf U (closedHandle (T.D p)) (T.e p) q)-f₁ p.val-ε := by
  rw [top_native_box_value,boxFamily_one,T.value]

theorem bottom_native_box_smooth (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (q : StandardHandle (B.k p) (4-B.k p) × unitInterval) :
    ContMDiffAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (bottomEndFamily U (B.D p) ε r δ R₀ R₁ s)
      (bottomHalf U (closedHandle (B.D p)) (B.e p) q) :=
  bottomEndFamily_smooth_at U (B.D p) ε r δ R₀ R₁ s _ _
    (original_handle_model_small (B.D p) q.1) rfl

theorem top_native_box_smooth (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (q : StandardHandle (T.k p) (4-T.k p) × unitInterval) :
    ContMDiffAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (topEndFamily U (T.D p) ε r δ R₀ R₁ s)
      (topHalf U (closedHandle (T.D p)) (T.e p) q) :=
  topEndFamily_smooth_at U (T.D p) ε r δ R₀ R₁ s _ (closedHandle (T.D p) q.1).property _
    (original_handle_model_small (T.D p) q.1) rfl

theorem bottom_native_box_regular (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (hδ : 0<δ) (hδR : 40*δ<R₁^2-R₀^2)
    (hs : s∈Icc (0:ℝ) 1) (q : StandardHandle (B.k p) (4-B.k p) × unitInterval) :
    ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (bottomEndFamily U (B.D p) ε r δ R₀ R₁ s)
      (bottomHalf U (closedHandle (B.D p)) (B.e p) q) :=
  bottomEndFamily_native_regular U (B.D p) ε r δ R₀ R₁ s hδ hδR hs _ _
    (original_handle_model_small (B.D p) q.1) rfl

theorem top_native_box_regular (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (hδ : 0<δ) (hδR : 40*δ<R₁^2-R₀^2)
    (hs : s∈Icc (0:ℝ) 1) (q : StandardHandle (T.k p) (4-T.k p) × unitInterval) :
    ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (topEndFamily U (T.D p) ε r δ R₀ R₁ s)
      (topHalf U (closedHandle (T.D p)) (T.e p) q) :=
  topEndFamily_native_regular U (T.D p) ε r δ R₀ R₁ s hδ hδR hs _
    (closedHandle (T.D p) q.1).property _ (original_handle_model_small (T.D p) q.1) rfl

end Poincare4D.CappedEndRounding
