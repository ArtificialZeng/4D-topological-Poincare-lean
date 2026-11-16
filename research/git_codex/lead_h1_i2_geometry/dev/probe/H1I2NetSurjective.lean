import H1I2NetComponents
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

/-- Inv1 supplies an escaping point joined to the chosen point; a controlled
whole-time homotopy then supplies an end point in that same path component. -/
theorem neat_end_surjective_of_control {X V : Set (W U)} (N : NeatFrontier U X)
    (hInv : Inv1 X) (L : Set (W U)) (hL : IsCompact L)
    (H : C(unitInterval × W U, W U)) (hzero : ∀ w, H (0,w) = w)
    (hone : ∀ w, H (1,w) ∈ V)
    (hstay : ∀ t w, w ∉ L → H (t,w) ∈ X) :
    ∀ y : X, ∃ x : {w : X | w.val ∈ V}, Joined x.val y := by
  intro y
  obtain ⟨b, hbL, hyb⟩ := neat_component_escapes_compact N hInv y L hL
  let x : {w : X | w.val ∈ V} := ⟨⟨H (1,b.val), hstay 1 b.val hbL⟩, hone b.val⟩
  let γ : Path b x.val :=
    ⟨⟨fun t => ⟨H (t,b.val), hstay t b.val hbL⟩,
      (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
      Subtype.ext (hzero b.val), rfl⟩
  exact ⟨x, (Joined.symm (show Joined b x.val from ⟨γ⟩)).trans hyb.symm⟩

/-- Automatic surjectivity for BOTH physical ends of the literal arbitrary
neat tail. No finite arc network is used for this part. -/
theorem neat_end_surjective (R : OriginalRealization U) {X : Set (W U)}
    (N : NeatFrontier U X) (hInv : Inv1 X) (h : ℕ)
    (htail : {w | R.inputs.level h ≤ R.function w} ⊆ X) (s : Side) :
    ∀ y : X, ∃ x : {w : X | w.val ∈ sideSet U s}, Joined x.val y := by
  cases s with
  | bottom =>
    apply neat_end_surjective_of_control N hInv (R.exhaustion (h+1))
      (R.exhaustion.isCompact (h+1)) R.bottom_deformation.toHomotopy.toContinuousMap
      R.bottom_deformation.map_zero_left
    · intro w
      change R.bottom_deformation (1,w) ∈ sideSet U .bottom
      have he : R.bottom_deformation (1,w) = bottom (U : Set P) (R.bottom_retraction w) :=
        R.bottom_deformation.map_one_left w
      exact ⟨R.bottom_retraction w, he.symm⟩
    · intro t w hw
      have hs := (R.control h).1 t w hw
      rw [R.exhaustion_eq h] at hs
      change ¬ R.function (R.bottom_deformation (t,w)) ≤ R.inputs.level h at hs
      apply htail
      change R.inputs.level h ≤ R.function (R.bottom_deformation (t,w))
      exact (not_le.mp hs).le
  | top =>
    apply neat_end_surjective_of_control N hInv (R.exhaustion (h+1))
      (R.exhaustion.isCompact (h+1)) R.top_deformation.toHomotopy.toContinuousMap
      R.top_deformation.map_zero_left
    · intro w
      change R.top_deformation (1,w) ∈ sideSet U .top
      have he : R.top_deformation (1,w) = top (U : Set P) (R.top_retraction w) :=
        R.top_deformation.map_one_left w
      exact ⟨R.top_retraction w, he.symm⟩
    · intro t w hw
      have hs := (R.control h).2.1 t w hw
      rw [R.exhaustion_eq h] at hs
      change ¬ R.function (R.top_deformation (t,w)) ≤ R.inputs.level h at hs
      apply htail
      change R.inputs.level h ≤ R.function (R.top_deformation (t,w))
      exact (not_le.mp hs).le
end Poincare4D.H1.Handle.H1I2
