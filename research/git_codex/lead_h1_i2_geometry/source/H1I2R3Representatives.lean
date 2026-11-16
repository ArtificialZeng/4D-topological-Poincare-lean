import H1I2R3SideFinite
import H1I2NetFrontier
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

/-- Finite representatives in the literal nested side-in-X subtype. -/
theorem finite_side_branches (R : OriginalRealization U) {X : Set (W U)}
    (N : NeatFrontier U X) (h : ℕ) (htail : {w | R.inputs.level h ≤ R.function w} ⊆ X)
    (s : Side) : ∃ t : Finset {w : X | w.val ∈ sideSet U s},
      ∀ x : {w : X | w.val ∈ sideSet U s}, ∃ y ∈ t, Joined x y := by
  classical
  cases s with
  | bottom =>
    obtain ⟨t,ht⟩ := finite_bottom_branches R N h htail
    let f : ((bottom (U : Set P)) ⁻¹' X) → {w : X | w.val ∈ sideSet U .bottom} :=
      fun u => ⟨⟨bottom (U : Set P) u.val,u.property⟩,⟨u.val,rfl⟩⟩
    have hf : Continuous f :=
      (((bottom (U : Set P)).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    refine ⟨t.image f,?_⟩
    intro x
    obtain ⟨p,hp⟩ := x.property
    let u : ((bottom (U : Set P)) ⁻¹' X) := ⟨p,by
      change bottom (U : Set P) p ∈ X
      exact hp.symm ▸ x.val.property⟩
    have hux : f u = x := Subtype.ext (Subtype.ext hp)
    obtain ⟨v,hv,huv⟩ := ht u
    refine ⟨f v,Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
    rw [← hux]
    exact huv.map hf
  | top =>
    obtain ⟨t,ht⟩ := finite_top_branches R N h htail
    let f : ((top (U : Set P)) ⁻¹' X) → {w : X | w.val ∈ sideSet U .top} :=
      fun u => ⟨⟨top (U : Set P) u.val,u.property⟩,⟨u.val,rfl⟩⟩
    have hf : Continuous f :=
      (((top (U : Set P)).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    refine ⟨t.image f,?_⟩
    intro x
    obtain ⟨p,hp⟩ := x.property
    let u : ((top (U : Set P)) ⁻¹' X) := ⟨p,by
      change top (U : Set P) p ∈ X
      exact hp.symm ▸ x.val.property⟩
    have hux : f u = x := Subtype.ext (Subtype.ext hp)
    obtain ⟨v,hv,huv⟩ := ht u
    refine ⟨f v,Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
    rw [← hux]
    exact huv.map hf
end Poincare4D.H1.Handle.H1I2
