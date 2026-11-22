import I4XNonmixed
import I4XCoreBoundary
import I4XAdjudicate
import H1I2Status

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- The extra placement needed for tunnelling between frontier components. -/
def i4InteriorPreludeAllowed (m : Mode) (p : Placement) (k : ℕ) : Prop :=
  m = .subtract ∧ p = .interior ∧ k = 1

/-- Candidate repair. The prelude uses only interior index-one subtractions.
The subsequent degree-two phase is the original program. -/
def i4PreparedProgram : Program U := fun B X N Q =>
  seqProg (stepW i4InteriorPreludeAllowed) B X N
    (fun Y NY => seqProg (stepW i4Allowed) B Y NY Q)

def i4GeometryPrepared (R : OriginalRealization U) : Prop :=
  improvementGeometryIf R 3 (fun n X => ComponentsMeetFrontier U (minusSide n) X) i4PreparedProgram

theorem runs_i4PreparedProgram : Runs (i4PreparedProgram (U := U)) := by
  intro B X N Q h
  have hn := handleNeatTargetR2_holds (U := U) .attach
  have hpre := seqR2_of_seqW hn i4InteriorPreludeAllowed B X N _ h
  obtain ⟨Y, NY, _, hy, hnxt⟩ := runs_seqR2 i4InteriorPreludeAllowed B X N _ hpre
  have hfix := seqR2_of_seqW hn i4Allowed B Y NY Q hnxt
  obtain ⟨Z, NZ, hz, hZY, hq⟩ := runs_seqR2 i4Allowed B Y NY Q hfix
  exact ⟨Z, NZ, hz, hZY.trans hy, hq⟩

/-- The repair keeps the same stage predicate and parity conversion. -/
theorem improveTarget_three_of_prepared (R : OriginalRealization U) (hs : stagesMeetFrontier R)
    (hg : i4GeometryPrepared R) : improveTarget R 3 :=
  improveTarget_of_geometryIf R 3 _ _ runs_i4PreparedProgram
    (fun m n X h hx => by
      show ComponentsMeetFrontier U (minusSide n) X
      rw [← minusSide_congr h]
      exact hx) hs hg

theorem improveTargets_of_geometry_prepared (R : OriginalRealization U) :
    i2GeometryW R → i3GeometryW R → i4GeometryPrepared R → i5GeometryW R →
    stagesMeetFrontier R → ∀ k, k < 5 → improveTarget R k := by
  intro h2 h3 h4 h5 hs k hk
  have hneat := handleNeatTargetR2_holds (U := U) .attach
  match k, hk with
  | 0, _ => exact improveTarget_zero_holds R
  | 1, _ => exact improveTarget_one_of_W R hneat h2
  | 2, _ => exact improveTarget_two_of_W R hneat h3
  | 3, _ => exact improveTarget_three_of_prepared R hs h4
  | 4, _ => exact improveTarget_four_of_W R hneat h5

/-- The converse of Q4 excludes our isolated frontier component. -/
def FrontierComponentsMeetSide (s : Side) (X : Set (W U)) : Prop :=
  ∀ x : frontier X, ∃ y : frontier X, y ∈ connectedComponent x ∧ y.val ∈ sideSet U s

theorem not_frontierComponentsMeetSide_of_clopen_interior (s : Side) {X C : Set (W U)}
    (hne : C.Nonempty) (hsub : C ⊆ frontier X)
    (hcl : IsClopen {x : frontier X | x.val ∈ C}) (hint : C ⊆ interiorStratum U) :
    ¬ FrontierComponentsMeetSide s X := by
  intro h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hySide⟩ := h ⟨x, hsub hx⟩
  have hyC : y.val ∈ C := hcl.connectedComponent_subset hx hy
  exact interiorStratum_avoids_side s (hint hyC) hySide

end Poincare4D.H1.Handle.I4X
