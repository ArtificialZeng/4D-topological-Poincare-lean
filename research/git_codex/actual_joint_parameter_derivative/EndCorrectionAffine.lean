import NormalizedRegularFamily

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointParameterDerivative
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleCharts ProperMorseSlabCrossing
open EndLocalRounding CappedEndRounding ActualCappedLocalCorrection ActualEndRoundingPatch

/-- Exact parameter affine formula of the ORIGINAL end model, for every real
parameter and without geometric support or positivity assumptions. -/
theorem endFamily_affine {n k : ℕ} (hk : k ≤ n)
    (c ε r δ R₀ R₁ s : ℝ) (z : MorseModel n × ℝ) :
    endFamily hk c ε r δ R₀ R₁ s z =
      (1-s)*endFamily hk c ε r δ R₀ R₁ 0 z +
        s*endFamily hk c ε r δ R₀ R₁ 1 z := by
  simp only [endFamily]
  ring

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

/-- Original physical bottom coordinates do not depend on the parameter. -/
theorem bottomEndFamily_affine {k : ℕ} {hk : k≤4} {c : ℝ} {f : P→ℝ}
    (D : MorseChart 4 k hk c fourModel f) (ε r δ R₀ R₁ s : ℝ)
    (z : CappedCylinder (U : Set P)) :
    bottomEndFamily U D ε r δ R₀ R₁ s z =
      (1-s)*bottomEndFamily U D ε r δ R₀ R₁ 0 z +
        s*bottomEndFamily U D ε r δ R₀ R₁ 1 z :=
  endFamily_affine hk c ε r δ R₀ R₁ s _

/-- The original cap-base subtype test depends only on the spatial point,
so the actual top family's artificial zero branch preserves affinity too. -/
theorem topEndFamily_affine {k : ℕ} {hk : k≤4} {c : ℝ} {f : U→ℝ}
    (D : MorseChart 4 k hk c fourModel f) (ε r δ R₀ R₁ s : ℝ)
    (z : CappedCylinder (U : Set P)) :
    topEndFamily U D ε r δ R₀ R₁ s z =
      (1-s)*topEndFamily U D ε r δ R₀ R₁ 0 z +
        s*topEndFamily U D ε r δ R₀ R₁ 1 z := by
  by_cases hz : z.val.1 ∈ U
  · simp only [topEndFamily,hz,dite_eq_left]
    exact endFamily_affine hk c ε r δ R₀ R₁ s _
  · simp [topEndFamily,hz]

variable {g : CappedCylinder (U : Set P) → ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U : Set P))}

/-- Actual original bottom zero extension is affine in the real parameter;
the core membership if is spatial and is retained literally. -/
theorem bottomCorrection_affine (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (x : CappedCylinder (U : Set P)) :
    bottomCorrection U B p ε r δ R₀ R₁ (x,s) =
      (1-s)*bottomCorrection U B p ε r δ R₀ R₁ (x,0) +
        s*bottomCorrection U B p ε r δ R₀ R₁ (x,1) := by
  by_cases hx : x ∈ bottomBoxCore U (B.D p) (B.e p)
  · simp only [bottomCorrection,hx,ite_eq_left]
    rw [bottomEndFamily_affine U]
    ring
  · simp [bottomCorrection,hx]

/-- Exact original bottom correction scaling, using the already proved
vanishing at parameter one rather than a new geometric identity. -/
theorem bottomCorrection_scale (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (x : CappedCylinder (U : Set P)) :
    bottomCorrection U B p ε r δ R₀ R₁ (x,s) =
      (1-s)*bottomCorrection U B p ε r δ R₀ R₁ (x,0) := by
  rw [bottomCorrection_affine U,bottomCorrection_one U]
  ring

/-- The same exact affinity for the original top zero extension. -/
theorem topCorrection_affine (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (x : CappedCylinder (U : Set P)) :
    topCorrection U T p ε r δ R₀ R₁ (x,s) =
      (1-s)*topCorrection U T p ε r δ R₀ R₁ (x,0) +
        s*topCorrection U T p ε r δ R₀ R₁ (x,1) := by
  by_cases hx : x ∈ topBoxCore U (T.D p) (T.e p)
  · simp only [topCorrection,hx,ite_eq_left]
    rw [topEndFamily_affine U]
    ring
  · simp [topCorrection,hx]

/-- Exact original top correction scaling for all real parameters. -/
theorem topCorrection_scale (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (x : CappedCylinder (U : Set P)) :
    topCorrection U T p ε r δ R₀ R₁ (x,s) =
      (1-s)*topCorrection U T p ε r δ R₀ R₁ (x,0) := by
  rw [topCorrection_affine U,topCorrection_one U]
  ring

end Poincare4D.ActualJointParameterDerivative
