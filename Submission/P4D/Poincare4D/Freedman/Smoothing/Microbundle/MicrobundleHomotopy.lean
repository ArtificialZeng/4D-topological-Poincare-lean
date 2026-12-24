import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.GlobalIntervalLift

noncomputable section

/-! Milnor, Microbundles I, Theorem 3.1 and Corollary 3.2, for finite-dimensional
real normed fibres and paracompact Hausdorff bases. These results use the actual
interval lift producer, without a residual homotopy-lifting hypothesis. -/

noncomputable section
set_option autoImplicit false
namespace PunctureSmoothing.Microbundle
open scoped ContinuousMap

variable {E A B T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace T]

/-- Homotopic pullbacks over a paracompact Hausdorff base are equivalent as
actual microbundle germs. The equivalence is produced, not an input. -/
theorem nonempty_pullbackGermEquiv_of_homotopic [T2Space A] [ParacompactSpace A]
    (ξ : Microbundle E B T) {f g : C(A, B)} (h : f.Homotopic g) :
    Nonempty (GermEquiv (pullback ξ f) (pullback ξ g)) := by
  obtain ⟨H⟩ := h
  obtain ⟨L⟩ := exists_intervalRetractionLift (pullback ξ (homotopyFamily H))
  exact nonempty_pullbackGermEquiv_of_intervalLift ξ H L

/-- A microbundle with finite-dimensional real normed fibre over a contractible
paracompact Hausdorff base is trivial as a germ along its entire section. -/
theorem isTrivial_of_contractibleSpace [T2Space B] [ParacompactSpace B]
    [ContractibleSpace B] (ξ : Microbundle E B T) : ξ.IsTrivial := by
  apply isTrivial_of_contractibleSpace_and_intervalLifts ξ
  intro b H
  exact exists_intervalRetractionLift (pullback ξ (homotopyFamily H))

end PunctureSmoothing.Microbundle
