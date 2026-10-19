import EndModelSupport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.EndLocalRounding
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseSlabCrossing ProperJointHandles
open CommonEndCutProducer ProperCobordism
variable {n k : ℕ} {hk : k≤n} {c : ℝ}
  {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}

/-- Pullback of the new local family along the ORIGINAL closed base handle
and ORIGINAL inward-time extent. The box and its parameterization are retained. -/
def boxFamily (D : MorseChart n k hk c I f) (e : unitInterval)
    (ε r δ R₀ R₁ s : ℝ) (q : StandardHandle k (n-k) × unitInterval) : ℝ :=
  endFamily hk c ε r δ R₀ R₁ s
    (modelHandleMap hk (handleHeight D) (handleRadius D) q.1,(e:ℝ)*(q.2:ℝ)/2)

theorem box_model_original_value (D : MorseChart n k hk c I f)
    (q : StandardHandle k (n-k)) :
    morseNormalForm hk c (modelHandleMap hk (handleHeight D) (handleRadius D) q)=
      f (closedHandle D q) :=
  (modelHandleMap_f_value hk c (handleHeight D) (handleRadius D) (handleHeight_pos D).le q).trans
    (closedHandle_value D q).symm

theorem boxFamily_one (D : MorseChart n k hk c I f) (e : unitInterval)
    (ε r δ R₀ R₁ : ℝ) (q : StandardHandle k (n-k) × unitInterval) :
    boxFamily D e ε r δ R₀ R₁ 1 q=
      f (closedHandle D q.1)+(e:ℝ)*(q.2:ℝ)/2-c-ε := by
  rw [boxFamily,endFamily_one,box_model_original_value]

theorem boxFamily_outside (D : MorseChart n k hk c I f) (e : unitInterval)
    (ε r δ R₀ R₁ s : ℝ) (hR : R₀<R₁) (hR₀ : 0≤R₀)
    (q : StandardHandle k (n-k) × unitInterval)
    (hout : R₁^2≤morseNorm n (modelHandleMap hk (handleHeight D) (handleRadius D) q.1)^2+
      (e:ℝ)*(q.2:ℝ)) :
    boxFamily D e ε r δ R₀ R₁ s q=
      f (closedHandle D q.1)+(e:ℝ)*(q.2:ℝ)/2-c+ε*(1-2*s) := by
  rw [boxFamily,endFamily_outside hk c ε r δ R₀ R₁ s hR hR₀ _ (by convert hout using 1; ring),
    box_model_original_value]

section ActualOriginalBoxes
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}

theorem bottom_boxFamily_one (B : BottomFamily U g f₀ a b N)
    (p : {x | f₀ x∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x})
    (ε r δ R₀ R₁ : ℝ)
    (q : StandardHandle (B.k p) (4-B.k p) × unitInterval) :
    boxFamily (B.D p) (B.e p) ε r δ R₀ R₁ 1 q=
      g (bottomHalf U (closedHandle (B.D p)) (B.e p) q)-f₀ p.val-ε := by
  rw [boxFamily_one,B.value]

theorem top_boxFamily_one (T : TopFamily U g f₁ a b N)
    (p : {x : U | f₁ x∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x})
    (ε r δ R₀ R₁ : ℝ)
    (q : StandardHandle (T.k p) (4-T.k p) × unitInterval) :
    boxFamily (T.D p) (T.e p) ε r δ R₀ R₁ 1 q=
      g (topHalf U (closedHandle (T.D p)) (T.e p) q)-f₁ p.val-ε := by
  rw [boxFamily_one,T.value]

end ActualOriginalBoxes
#print axioms bottom_boxFamily_one
#print axioms top_boxFamily_one
end Poincare4D.EndLocalRounding
