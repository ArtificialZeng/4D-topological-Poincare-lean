import H2FC1SelectionR3

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open H2R5 Section10Skeleton OriginalCountableMorseDecomposition
open H1.Handle.H1F
open Poincare4D.NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {O : AnchoredOutput seed}

/-- The remaining fixed-window geometric check, independent of the choice of
finite basis. This is the actual inclusion of the frozen relative pairs. -/
def C1FixedShellSurjectiveSupplyR3 (w : Windows O) : Prop :=
  ∀ i, Surjective (C1ShellAtMapR3 O (w.first i) (w.middle i))

theorem c1Target_iff_fixed_shell_surjective_R3 {w : Windows O} (G : ∀ i, CarriedBasis w i) :
    C1Target w G ↔ C1FixedShellSurjectiveSupplyR3 w := by
  constructor
  · intro h i x
    let f := C1ShellAtMapR3 O (w.first i) (w.middle i)
    have hr : range (G i).basis ⊆ (LinearMap.range f : Set _) := by
      rintro _ ⟨k,rfl⟩
      exact h i k
    have htop := Submodule.span_le.mpr hr
    rw [(G i).basis.span_eq] at htop
    exact htop (Submodule.mem_top (x := x))
  · intro h i k
    exact h i ((G i).basis k)

end Poincare4D.H2F
