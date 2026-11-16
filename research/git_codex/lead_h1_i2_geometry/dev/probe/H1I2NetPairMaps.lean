import H1I2Statements
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- EndComponents is preserved by pair maps whose composite is joined to the
identity in the ambient space and in the selected boundary subspace. -/
theorem endComponents_of_pair_maps {A B V : Set (W U)}
    (f : A → B) (hf : Continuous f) (g : B → A) (hg : Continuous g)
    (hfV : ∀ x : A, x.val ∈ V → (f x).val ∈ V)
    (hgV : ∀ y : B, y.val ∈ V → (g y).val ∈ V)
    (hjoin : ∀ y : B, Joined (f (g y)) y)
    (hjoinV : ∀ y : {w : B | w.val ∈ V},
      Joined (⟨f (g y.val), hfV (g y.val) (hgV y.val y.property)⟩ :
        {w : B | w.val ∈ V}) y)
    (h : EndComponents V A) : EndComponents V B := by
  let j : {w : A | w.val ∈ V} → {w : B | w.val ∈ V} :=
    fun x => ⟨f x.val, hfV x.val x.property⟩
  have hj : Continuous j := (hf.comp continuous_subtype_val).subtype_mk _
  constructor
  · intro y
    obtain ⟨x, hx⟩ := h.1 (g y)
    exact ⟨j x, (hx.map hf).trans (hjoin y)⟩
  · intro x y hxy
    let gx : {w : A | w.val ∈ V} := ⟨g x.val, hgV x.val x.property⟩
    let gy : {w : A | w.val ∈ V} := ⟨g y.val, hgV y.val y.property⟩
    have hback : Joined gx.val gy.val := hxy.map hg
    have hold : Joined gx gy := h.2 gx gy hback
    exact (hjoinV x).symm.trans ((hold.map hj).trans (hjoinV y))
end Poincare4D.H1.Handle.H1I2
