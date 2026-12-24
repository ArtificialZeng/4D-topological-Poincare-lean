import Submission.P4D.Port436
import Submission.P4D.InteriorCarrierRegularGluing

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual original-stage input: whole-old representative retention
already supplies the regular germ agreements needed by interior gluing. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap Simplicial
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofHandleContract (RegularFamily)
open LashofRegularGermSSet (Parameter)
namespace LashofInteriorCarrierRegularGluing

variable {E M Q : Type} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q]

/-- Genuine regular globalization on the union of interiors of actual
increasing stage carriers, directly from their original whole-old agreement.
This does not assert that the union equals a prescribed final manifold and
does not globalize the formal homotopies. -/
theorem exists_regular_family_of_whole_old_stage_agreement
    (D : ℕ → Set M) (hD : ∀ n, D n ⊆ D (n+1))
    (f : ∀ n, LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q (D n))
    (H : ∀ n, FormalRepresentative (E := E) unitInterval M Q (D n))
    (hOld : ∀ n, WholeOldRepresentativeAgreement (f n) (H n) (f (n+1)) (H (n+1))) :
    ∃ F : RegularFamily (Parameter ⦋0⦌) (interiorUnion D) Q,
      ∀ (n : ℕ) (p : Parameter ⦋0⦌) (x : M) (hx : x ∈ interior (D n)),
        F.eval (p,⟨x,mem_iUnion.mpr ⟨n,hx⟩⟩) =
          (f n).family.eval (p,⟨x,(f n).contains (interior_subset hx)⟩) := by
  apply exists_regular_family_on_interior_union D hD f
  intro n
  exact (LashofFiniteOriginalShellAssembly.restriction_germs_of_wholeOldRepresentativeAgreement
    (hD n) (f n) (H n) (f (n+1)) (H (n+1)) (hOld n)).1

#print axioms exists_regular_family_of_whole_old_stage_agreement
end LashofInteriorCarrierRegularGluing
