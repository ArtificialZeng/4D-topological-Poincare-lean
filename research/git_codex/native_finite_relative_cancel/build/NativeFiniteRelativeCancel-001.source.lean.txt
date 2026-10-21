import NativeFiniteRelativeCancelTarget
import NativeFiniteDisjointCancelCore
import NativeRelativeCancelPairStrip

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace BigOperators
namespace Poincare4D.NativeRelativeCriticalSwap.NativeFiniteRelativeCancel
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFiniteDisjointCancelTargets NativeFiniteDisjointCancelCore
open NativeFiniteRelativeCancelTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Existing finite assembly preserves equality on any fixed set S. -/
theorem assemble_eqOn {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : ι→CappedCylinder (U:Set P)→ℝ} {S : Set (CappedCylinder (U:Set P))}
    (hf : ∀ i, EqOn (f i) g S) : EqOn (assemble g f) g S := by
  intro x hx
  have hz : ∑ i, (f i x-g x)=0 :=
    Finset.sum_eq_zero fun i _ => by rw [hf i hx]; exact sub_self _
  simp only [assemble,hz,add_zero]

/-- Strong witness retained for the next critical-set checkpoint. Every
per-window function and its end equality is produced from original data. -/
theorem exists_relative_assembly
    (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ι→ℝ)
    (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))) :
    ∃ f : ι→CappedCylinder (U:Set P)→ℝ,
      (∀ i, ModifiedWithin g (a i) (b i) (f i)) ∧
      RelativeBatchConclusion (g:=g) a b (assemble g f) := by
  have single : ∀ i, ∃ f : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g (a i) (b i) f ∧ MorseStrip fiveModel f (a i) (b i) ∧
      (∀ x, f x∈Ioo (a i) (b i) → ¬ IsCriticalPointAt fiveModel f x) ∧
      EqOn f g (range (bottom (U:Set P))∪range (top (U:Set P))) := by
    intro i
    obtain ⟨f,hm,hs,_,_,hno,hends⟩ :=
      NativeRelativeCancelPairStrip.nativeRelativeCancelPairStripTarget_holds
        (data i).D (data i).F hg (data i).hp (data i).hq (data i).hε
        (data i).good (data i).chart (data i).gap
    exact ⟨f,hm,hs,hno,hends⟩
  choose f hm hs hno hends using single
  exact ⟨f,hm,assemble_conclusion hg hd hm hs hno,assemble_eqOn hends⟩

theorem nativeFiniteRelativeCancelTarget_holds :
    nativeFiniteRelativeCancelTarget (P:=P) (U:=U) (g:=g) := by
  intro ι _ _ a b data hg hd
  obtain ⟨f,_,hrel⟩ := exists_relative_assembly ι a b data hg hd
  exact ⟨assemble g f,hrel⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeFiniteRelativeCancel
