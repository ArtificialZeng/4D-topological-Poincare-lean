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

/-- Transfer EndComponents using a continuous map back to the old tail,
ambient joining paths, and joining paths inside each retained end. -/
theorem endComponents_of_pair_map {A B V : Set (W U)} (hAB : A ⊆ B)
    (r : B → A) (hr : Continuous r)
    (hV : ∀ y : B, y.val ∈ V → (r y).val ∈ V)
    (hjoin : ∀ y : B, Joined (⟨(r y).val, hAB (r y).property⟩ : B) y)
    (hjoinV : ∀ y : {w : B | w.val ∈ V},
      Joined (⟨⟨(r y.val).val, hAB (r y.val).property⟩, hV y.val y.property⟩ :
        {w : B | w.val ∈ V}) y)
    (h : EndComponents V A) : EndComponents V B := by
  let i : A → B := fun x => ⟨x.val, hAB x.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let j : {w : A | w.val ∈ V} → {w : B | w.val ∈ V} :=
    fun x => ⟨i x.val, x.property⟩
  have hj : Continuous j := (hi.comp continuous_subtype_val).subtype_mk _
  constructor
  · intro y
    obtain ⟨x, hx⟩ := h.1 (r y)
    exact ⟨j x, (hx.map hi).trans (hjoin y)⟩
  · intro x y hxy
    let rx : {w : A | w.val ∈ V} := ⟨r x.val, hV x.val x.property⟩
    let ry : {w : A | w.val ∈ V} := ⟨r y.val, hV y.val y.property⟩
    have hback : Joined rx.val ry.val := hxy.map hr
    have hold : Joined rx ry := h.2 rx ry hback
    exact (hjoinV x).symm.trans ((hold.map hj).trans (hjoinV y))
end Poincare4D.H1.Handle.H1I2
