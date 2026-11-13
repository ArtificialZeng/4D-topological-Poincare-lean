import H1Thinning

/-!
# H1: stage 0 for EVERY realization (honest instance)

PROVED. The original superlevel sets at levels `3n+1` form a protected stage with
no invariant. This is the starting point of the improvements, not an improvement.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The levels of `R` are regular on `W`, on the bottom and on the top. -/
def originalNeat (R : OriginalRealization U) (k : ℕ) : NeatFrontier U (originalTail R k) where
  ρ := R.function
  c := R.inputs.level k
  smooth := R.data.smooth
  eq := rfl
  regular x hx := R.inputs.regular k x (by rw [hx]; exact ⟨le_rfl, (R.inputs.lower k).le⟩)
  bottom_regular p hp := by
    have he : (fun q : P => R.function (bottom (U : Set P) q)) = R.bottom_function :=
      funext R.bottom_baseline
    rw [he]
    exact R.inputs.bottom_regular k p
      (by rw [← R.bottom_baseline p, hp]; exact ⟨le_rfl, (R.inputs.lower k).le⟩)
  top_regular u hu := by
    have he : (fun q : U => R.function (top (U : Set P) q)) = R.top_function :=
      funext R.top_baseline
    rw [he]
    exact R.inputs.top_regular k u
      (by rw [← R.top_baseline u, hu]; exact ⟨le_rfl, (R.inputs.lower k).le⟩)

/-- The stage-0 tails. -/
def stage0Tail (R : OriginalRealization U) : ℕ → Set (W U)
  | 0 => univ
  | n+1 => originalTail R (3*(n+1)+1)

theorem stage0Tail_pos (R : OriginalRealization U) {n : ℕ} (hn : 0 < n) :
    stage0Tail R n = originalTail R (3*n+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rfl

/-- Stage 0: tail `n` is the original tail `3n+1`, with band `(3n, 3n+2)`. -/
def stage0 (R : OriginalRealization U) : ProtectedTails R where
  tail := stage0Tail R
  zero := rfl
  closed n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact isClosed_univ
    · rw [stage0Tail_pos R hn]
      exact isClosed_le continuous_const (function_continuous R)
  provenance :=
    { src := fun n => 3*n+1
      lo := fun n => 3*n
      hi := fun n => 3*n+2
      lo_lt := fun n => by omega
      lt_hi := fun n => by omega
      hi_lt := fun n => by omega
      outside := fun n hn => by rw [stage0Tail_pos R hn] }
  neat n hn := by rw [stage0Tail_pos R hn]; exact originalNeat R _

theorem stage0_cumulative (R : OriginalRealization U) : (stage0 R).Cumulative 0 :=
  fun _ _ => ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

/-- Honest instance: protected stages exist for every realization. -/
theorem protectedTails_nonempty (R : OriginalRealization U) : Nonempty (ProtectedTails R) :=
  ⟨stage0 R⟩

end Poincare4D.H1
