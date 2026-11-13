import H1Assembly

/-!
# H1 sanity: honest instance, positive consequences, rejected false variants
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

namespace Sanity

/-- Honest instance for EVERY realization: stage 0 exists with its (empty) invariants.
The library has no realization without critical points; this is the trivial case that
can be built without constructing any improvement. -/
theorem stage0_instance (R : OriginalRealization U) :
    ∃ T : ProtectedTails R, T.Cumulative 0 ∧ ∀ n, 0 < n → T.tail n = originalTail R (3*n+1) :=
  ⟨stage0 R, stage0_cumulative R, fun _ hn => stage0Tail_pos R hn⟩

/-- Stage 0 already has every point-set field of `ImprovedEnds`, e.g. y1–y4. -/
theorem stage0_control (R : OriginalRealization U) (n : ℕ) :
    ProperEndExhaustion.StepControl (bottom (U : Set P)) (top (U : Set P))
      R.bottom_deformation.toHomotopy.toContinuousMap R.top_deformation.toHomotopy.toContinuousMap
      (closure ((stage0 R).tail n)ᶜ) (closure ((stage0 R).tail (n+1))ᶜ) :=
  (stage0 R).provenance.control (stage0 R).zero n

/-- The identity local improvement: the exchange step is inhabited without exchanges. -/
def idImprovement {R : OriginalRealization U} (T : ProtectedTails R) : LocalImprovement T where
  sel := id
  sel_strict := strictMono_id
  sel_parity _ := rfl
  tail := T.tail
  a := T.provenance.lo
  b := T.provenance.hi
  a_le _ := le_rfl
  le_b _ := le_rfl
  a_unbounded c := ⟨c, fun n hn => hn.trans (T.provenance.le_lo n)⟩
  closed n _ := T.closed n
  neat := T.neat
  outside _ _ := rfl

theorem W_nonempty (R : OriginalRealization U) : Nonempty (W U) := by
  obtain ⟨p,hp⟩ := R.cap_nonempty
  exact ⟨top (U : Set P) ⟨p,hp⟩⟩

/-- REJECTED false variant 1: the constant system `tail n = univ` (no exchange, no
exhaustion) is not a system of improved ends. -/
def trivialEndsVariant (R : OriginalRealization U) : Prop :=
  ∃ E : ImprovedEnds R, ∀ n, E.tail n = univ

theorem trivialEndsVariant_false (R : OriginalRealization U) : ¬ trivialEndsVariant R := by
  rintro ⟨E,hE⟩
  obtain ⟨x⟩ := W_nonempty R
  obtain ⟨n,hn⟩ := E.cofinal {x} isCompact_singleton
  exact disjoint_left.mp hn rfl (by rw [hE n]; exact mem_univ x)

/-- REJECTED false variant 2: band provenance for a constant tail system. Protection
forces the tails to move to infinity along the levels of the same `R`. -/
def constantProvenanceVariant (R : OriginalRealization U) : Prop :=
  ∃ A : Set (W U), A.Nonempty ∧ Nonempty (BandProvenance R fun _ => A)

theorem constantProvenanceVariant_false (R : OriginalRealization U) :
    ¬ constantProvenanceVariant R := by
  rintro ⟨A,⟨x,hx⟩,⟨B⟩⟩
  obtain ⟨n,hn⟩ := R.inputs.cofinal (R.function x)
  have h1 : R.inputs.level (B.lo (n+1)) < R.function x := B.above (Nat.succ_pos n) hx
  have h2 : R.inputs.level n ≤ R.inputs.level (B.lo (n+1)) :=
    (level_strictMono R).monotone ((Nat.le_succ n).trans (B.le_lo (n+1)))
  exact lt_irrefl _ (hn.trans (lt_of_le_of_lt h2 h1))

/-- REJECTED false variant 3: an H1 output whose tails are all `univ`. -/
def trivialOutputVariant (R : OriginalRealization U) : Prop :=
  ∃ O : H1Output R, ∀ n, O.ends.raw.tail n = univ

theorem trivialOutputVariant_false (R : OriginalRealization U) : ¬ trivialOutputVariant R :=
  fun ⟨O,hO⟩ => trivialEndsVariant_false R ⟨O.ends.raw, hO⟩

/-- Gap G1 of SPEC.md, compiled: the R3 schema does not fix H1. For the constant-false
relation the R3 target is refutable, whatever the geometry. -/
theorem h1TargetR3_schema_refutable {R : OriginalRealization U}
    (D : Section10SkeletonR3.RemainingGeometryR3 R)
    (hD : ∀ E, ¬ D.protected_exchanges E) : ¬ Section10SkeletonR3.H1TargetR3 R D :=
  fun ⟨E,hE⟩ => hD E hE

end Sanity
end Poincare4D.H1
