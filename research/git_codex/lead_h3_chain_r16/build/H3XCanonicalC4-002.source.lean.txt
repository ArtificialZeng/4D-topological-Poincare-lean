import H3XSelectedCleanPath
import H3XC4FromSignedHits

/-! C4 reads the same marked exports and physical signs as C3.
It retains the collar clearance verified on the selected presentations. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton
open H2F H2R5 H2R5PortBridge H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  {I : AnchoredH3Input seed labels} {T : RawMiddle I.read.blueprint.core}
  {M : CanonicalMiddleR5 I T} {f : PassBasis T}

def FinalNegligibleLeaf (S : FinalSignedFamily M.a f) : Prop :=
  ∀ i, Pi1Negligible (X := T.M2 i)
    {x | (∃ k, x ∈ range ((finalNorm S).descending i k)) ∨
      ∃ α, x ∈ range (ascending T i α)}

/-- C4 geometry on one chosen signed family. The word supplies off-collar
certificates on these very exports. The native charts and final complement remain open. -/
def canonicalPass_of_checked (S : FinalSignedFamily M.a f)
    (off : ∀ i, BeltsOffPushedCollars M (S i).exported)
    (chart : FinalTransverseChartLeaf S)
    (negligible : FinalNegligibleLeaf S) : CanonicalPassR5 I T M where
  toPassAtR5 := passAtR5_of_calibrated M.toMiddleAtR5 S chart
  pass_off_plus_collar i j st k := by
    rintro ⟨_,⟨x,rfl⟩,he⟩
    exact off i k x (Or.inl ⟨j,st,he.symm⟩)
  pass_off_minus_collar i j st k := by
    rintro ⟨_,⟨x,rfl⟩,he⟩
    exact off i k x (Or.inr ⟨j,st,he.symm⟩)
  pass_negligible := negligible

/-- The initial standard charts already cover the actual augmented hits
of the original same-triad presentation. -/
theorem initial_checked_transverse_chart (M : CanonicalMiddleR5 I T)
    (i : ℕ) (k : DIndex (B := I.read.blueprint) i) (α : AIndex T i)
    (p : InitialBeltHit (T := T) i k α) :
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
      (Subtype.val '' range (ascending T i α))
      (range ((initialPassPresentation (B := I.read.blueprint) i).descendingVal k))
      (((initialPassPresentation (B := I.read.blueprint) i).beltInM2 (T := T) k p.d).val)) := by
  let hp := initialHitEquiv M.a i k α p
  have hA : Subtype.val '' range (ascending T i α) =
      Subtype.val '' (T.Xsystem i).ascendingCarrier α := by
    rw [← Set.range_comp, Section10SkeletonR2.XSystemR2.ascendingCarrier, ← Set.range_comp]
    rfl
  have hD : range ((initialPassPresentation (B := I.read.blueprint) i).descendingVal k) =
      Subtype.val '' range ((T.Xsystem i).descending k) := by
    rw [← Set.range_comp]
    rfl
  rw [hA,hD]
  exact M.initial_charts i k α hp.val hp.property

theorem h3cFinalR5_of_chosen_calibration (M : CanonicalMiddleR5 I T)
    (ident : IdentOnR5 I T M.toMiddleAtR5)
    (S : FinalSignedFamily M.a (passBasis_of_nonsingular
      (nonsingular_of_ident_on I T M.toMiddleAtR5 ident)))
    (off : ∀ i, BeltsOffPushedCollars M (S i).exported)
    (chart : FinalTransverseChartLeaf S)
    (negligible : FinalNegligibleLeaf S) :
    H3cFinalR5 I T M ident :=
  ⟨canonicalPass_of_checked S off chart negligible⟩

#print axioms canonicalPass_of_checked
#print axioms initial_checked_transverse_chart
#print axioms h3cFinalR5_of_chosen_calibration
end Poincare4D.H3X
