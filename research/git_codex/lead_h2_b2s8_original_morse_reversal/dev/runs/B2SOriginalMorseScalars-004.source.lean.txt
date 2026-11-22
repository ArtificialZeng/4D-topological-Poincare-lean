import B2SOriginalDualBoundary
import FiniteDimensionalIndexReversal
import DifferentialGeometry.Topology.Morse.Rearrangement.MonotoneShift

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

section Scalars

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

/-- Reflection of the height in the original real target. -/
def reflectedHeight {X : Type} (f : X → ℝ) : X → ℝ := fun x => 1 - f x

theorem reflectedHeight_smooth {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (reflectedHeight f) :=
  contMDiff_const.sub hf

theorem mfderiv_reflectedHeight {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f x) :
    mfderiv I 𝓘(ℝ,ℝ) (reflectedHeight f) x = -mfderiv I 𝓘(ℝ,ℝ) f x := by
  change mfderiv I 𝓘(ℝ,ℝ) ((fun _ => 1) - f) x = _
  rw [mfderiv_sub (mdifferentiableAt_const (c := (1 : ℝ))) hf, mfderiv_const]
  exact zero_sub (mfderiv I 𝓘(ℝ,ℝ) f x : TangentSpace I x →L[ℝ] ℝ)

theorem mfderiv_reflectedHeight_neg_apply {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f x) (v : TangentSpace I x) :
    (mfderiv I 𝓘(ℝ,ℝ) (reflectedHeight f) x) (-v) = (mfderiv I 𝓘(ℝ,ℝ) f x) v := by
  rw [mfderiv_reflectedHeight I hf]
  let A : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ,ℝ) f x
  change (-A) (-v) = A v
  rw [neg_apply, map_neg, neg_neg]

theorem isCriticalPointAt_reflectedHeight_iff {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f x) :
    IsCriticalPointAt I (reflectedHeight f) x ↔ IsCriticalPointAt I f x := by
  unfold IsCriticalPointAt
  rw [mfderiv_reflectedHeight I hf]
  exact neg_eq_zero

theorem hessianAt_reflectedHeight (f : M → ℝ) (x : M) :
    hessianAt I (reflectedHeight f) x = -hessianAt I f x := by
  rw [show reflectedHeight f = (fun y => -f y + 1) by
    funext y
    exact sub_eq_neg_add 1 (f y)]
  -- The chart Hessian is defined on the ambient normed coordinates.
  change chartHessianAt (fun y => -f ((extChartAt I x).symm y) + 1) (extChartAt I x x) = _
  rw [MonotoneShift.chartHessianAt_add_const]
  exact NegDual.hessianAt_neg I f x

theorem isNondegenerateCriticalPointAt_reflectedHeight_iff {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f x) :
    IsNondegenerateCriticalPointAt I (reflectedHeight f) x ↔
      IsNondegenerateCriticalPointAt I f x := by
  change (IsCriticalPointAt I (reflectedHeight f) x ∧
      (QuadraticMap.associated (R := ℝ) (hessianAt I (reflectedHeight f) x)).SeparatingLeft) ↔
    (IsCriticalPointAt I f x ∧ (QuadraticMap.associated (R := ℝ) (hessianAt I f x)).SeparatingLeft)
  rw [isCriticalPointAt_reflectedHeight_iff I hf, hessianAt_reflectedHeight,
    NegDual.separatingLeft_associated_neg_iff]

theorem morseIndex_reflectedHeight [FiniteDimensional ℝ E] {f : M → ℝ} {x : M}
    (hx : IsNondegenerateCriticalPointAt I f x) :
    morseIndex I (reflectedHeight f) x = Module.finrank ℝ E - morseIndex I f x := by
  have h := ActualMorseIndexReversal.morseIndex_neg_add_finrank hx
  have he : morseIndex I (reflectedHeight f) x = morseIndex I (fun y => -f y) x := by
    unfold morseIndex
    rw [hessianAt_reflectedHeight, NegDual.hessianAt_neg]
  rw [he]
  omega

theorem eqOn_reflectedHeight_iff {X : Type} {f g : X → ℝ} {K : Set X} :
    EqOn (reflectedHeight f) (reflectedHeight g) K ↔ EqOn f g K := by
  constructor
  · intro h x hx
    exact sub_right_inj.mp (h hx)
  · intro h x hx
    exact congrArg (fun a : ℝ => 1 - a) (h hx)

end Scalars

section OriginalState

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z} (S : MorseState D)

/-- The reflected height has exactly the original critical subset of the carrier. -/
theorem reflectedState_critical :
    {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel (reflectedHeight S.f) x} = Crit S := by
  ext x
  simp only [mem_ofPred_eq, isCriticalPointAt_reflectedHeight_iff nativeModel
    (S.smooth.mdifferentiableAt (by simp))]

theorem reflectedState_index (x : W U) (hx : x ∈ Crit S) :
    morseIndex nativeModel (reflectedHeight S.f) x = 5 - Index S x := by
  have hi := morseIndex_reflectedHeight nativeModel (S.nondegenerate x hx.1 hx.2)
  simpa [nativeModel, Euclidean4, Module.finrank_prod] using hi

theorem reflectedState_jointSupport :
    ∃ K, InteriorSupport (reversedTriad Z) (reversedBoundaryData D) K ∧
      EqOn (reflectedHeight S.f) (reversedBoundaryData D).base Kᶜ ∧
      ∀ x, x ∉ K → -S.V x = (reversedBoundaryData D).Vref x := by
  obtain ⟨K,hK,hf,hV⟩ := S.joint_support
  exact ⟨K,hK,eqOn_reflectedHeight_iff.mpr hf,fun x hx => congrArg Neg.neg (hV x hx)⟩

end OriginalState

end Poincare4D.B2S
