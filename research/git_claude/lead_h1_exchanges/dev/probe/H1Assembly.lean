import H1Stage0

/-!
# H1: assembly reduction (PROVED) — sub-targets ⇒ `H1Target`

The five `improveTarget R k` (k < 5) and `neatPieceTarget U` are OPEN hypotheses.
This module proves only that they suffice. The original theorem is INCOMPLETE.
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

/-- A stage with all five invariants and frontier charts IS an `ImprovedEnds R`.
Six fields come from `H1Band`; the invariants are read off definitionally. -/
def ProtectedTails.toImprovedEnds {R : OriginalRealization U} (T : ProtectedTails R)
    (h : T.Cumulative 5) (piece : ∀ n, 0 < n → SmoothFourPiece U (frontier (T.tail n))) :
    ImprovedEnds R where
  tail := T.tail
  zero := T.zero
  closed := T.closed
  nested := T.provenance.nested T.zero
  compact_complement := T.provenance.compact_complement T.zero
  cofinal := T.provenance.cofinal
  original_comparison := T.provenance.original_comparison
  frontier_smooth := piece
  frontier_compact := T.provenance.frontier_compact T.zero
  no_compact_components n hn := (h n hn).1 (by omega)
  bottom_components n hn := ((h n hn).2.1 (by omega)).1
  top_components n hn := ((h n hn).2.1 (by omega)).2
  bottom_relative_pi1 n hn := ((h n hn).2.2.1 (by omega)).1
  top_relative_pi1 n hn := ((h n hn).2.2.1 (by omega)).2
  alternating_h2 n hn := (h n hn).2.2.2.1 (by omega)
  frontier_pi1 n hn := (h n hn).2.2.2.2 (by omega)
  control := T.provenance.control T.zero

/-- The H1 output of a fully improved stage; `selected` is `bufferedControlsR2`. -/
def ProtectedTails.toOutput {R : OriginalRealization U} (T : ProtectedTails R)
    (h : T.Cumulative 5) (piece : ∀ n, 0 < n → SmoothFourPiece U (frontier (T.tail n))) :
    H1Output R where
  ends := ⟨T.toImprovedEnds h piece, Section10SkeletonR2.bufferedControlsR2 _⟩
  provenance := T.provenance
  neat := T.neat

/-- Conversely every H1 output is a fully improved stage: the output record asks
nothing beyond what the sub-targets deliver. -/
def H1Output.toStage {R : OriginalRealization U} (O : H1Output R) : ProtectedTails R where
  tail := O.ends.raw.tail
  zero := O.ends.raw.zero
  closed := O.ends.raw.closed
  provenance := O.provenance
  neat := O.neat

theorem H1Output.toStage_cumulative {R : OriginalRealization U} (O : H1Output R) :
    O.toStage.Cumulative 5 := fun n hn =>
  ⟨fun _ => O.ends.raw.no_compact_components n hn,
   fun _ => ⟨O.ends.raw.bottom_components n hn, O.ends.raw.top_components n hn⟩,
   fun _ => ⟨O.ends.raw.bottom_relative_pi1 n hn, O.ends.raw.top_relative_pi1 n hn⟩,
   fun _ => O.ends.raw.alternating_h2 n hn,
   fun _ => O.ends.raw.frontier_pi1 n hn⟩

/-- One improvement followed by the protected reindexing. -/
theorem improve_step {R : OriginalRealization U} {k : ℕ} (hk : improveTarget R k)
    (T : ProtectedTails R) (hT : T.Cumulative k) :
    ∃ T' : ProtectedTails R, T'.Cumulative (k+1) := by
  obtain ⟨L,hL⟩ := hk T hT
  exact ⟨L.thin, L.thin_cumulative hL⟩

/-- All five improvements, in Freedman's order, starting from stage 0. -/
theorem exists_stage_of_improve {R : OriginalRealization U}
    (h : ∀ k, k < 5 → improveTarget R k) (k : ℕ) (hk : k ≤ 5) :
    ∃ T : ProtectedTails R, T.Cumulative k := by
  induction k with
  | zero => exact ⟨stage0 R, stage0_cumulative R⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih (by omega)
    exact improve_step (h k (by omega)) T hT

/-- ASSEMBLY REDUCTION. The six open sub-targets give the frozen H1 statement. -/
theorem h1Target_of_subtargets (R : OriginalRealization U)
    (h : ∀ k, k < 5 → improveTarget R k) (hN : neatPieceTarget U) : H1Target R := by
  obtain ⟨T,hT⟩ := exists_stage_of_improve h 5 le_rfl
  exact ⟨T.toOutput hT fun n hn => Classical.choice (hN _ (T.neat n hn))⟩

/-- `H1Target R` is exactly: a fully improved stage with frontier charts. -/
theorem h1Target_iff (R : OriginalRealization U) :
    H1Target R ↔ ∃ T : ProtectedTails R, T.Cumulative 5 ∧
      ∀ n, 0 < n → Nonempty (SmoothFourPiece U (frontier (T.tail n))) :=
  ⟨fun ⟨O⟩ => ⟨O.toStage, O.toStage_cumulative, fun n hn => ⟨O.ends.raw.frontier_smooth n hn⟩⟩,
   fun ⟨T,hT,hp⟩ => ⟨T.toOutput hT fun n hn => Classical.choice (hp n hn)⟩⟩

/-- Port to the R3 skeleton: `H1Target R` gives `H1TargetR3 R D` for every geometry
parameter whose protected-exchange relation is implied by the concrete one. -/
theorem h1TargetR3_of_h1Target {R : OriginalRealization U} (h : H1Target R)
    (D : Section10SkeletonR3.RemainingGeometryR3 R)
    (hD : ∀ E, protectedExchanges R E → D.protected_exchanges E) :
    Section10SkeletonR3.H1TargetR3 R D := by
  obtain ⟨O⟩ := h
  exact ⟨O.ends, hD _ ⟨O, rfl⟩⟩

/-- H6 T2 reads this: the improved tails leave every compact set. -/
theorem H1Output.cofinal {R : OriginalRealization U} (O : H1Output R)
    (K : Set (W U)) (hK : IsCompact K) : ∃ n, Disjoint K (O.ends.raw.tail n) :=
  O.ends.raw.cofinal K hK

/-- H2 reads this: a chunk between two improved tails lies between explicit levels
of the same realization. -/
theorem H1Output.chunk_between {R : OriginalRealization U} (O : H1Output R) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    O.ends.raw.tail m \ interior (O.ends.raw.tail n) ⊆
      {x | R.inputs.level (O.provenance.lo m) < R.function x ∧
        R.function x ≤ R.inputs.level (O.provenance.hi n)} := by
  rintro x ⟨hx,hni⟩
  refine ⟨O.provenance.above hm hx, ?_⟩
  by_contra hlt
  have hopen : IsOpen {y : W U | R.inputs.level (O.provenance.hi n) < R.function y} :=
    isOpen_lt continuous_const (function_continuous R)
  exact hni (interior_maximal (fun y hy => O.provenance.deep hn (le_of_lt hy)) hopen (not_le.mp hlt))

end Poincare4D.H1
