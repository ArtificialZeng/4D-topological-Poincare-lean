import H1I3MiddleHomotopy
import DifferentialGeometry.Topology.Manifold.InteriorCoordinates

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.H1.Handle.I3Middle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3StrictLower
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem physical_interior_native :
    interiorStratum U = nativeModel.interior (W U) := by
  rw [← nativeModel.compl_boundary, CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
  rfl

/-- The exact open native region controlling the middle replacement. -/
def strictMiddleRegion (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) : Set (W U) :=
  interiorStratum U ∩ ({w | N.c < N.ρ w} ∩ H1.band R m b)

theorem strictMiddleRegion_open (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) : IsOpen (strictMiddleRegion R m b N) := by
  have hi : IsOpen (interiorStratum U) := by
    rw [physical_interior_native]
    exact nativeModel.isOpen_interior (n := ∞) (by simp)
  exact hi.inter ((isOpen_lt continuous_const N.smooth.continuous).inter
    (original_band_open R m b))

theorem native_middle_windows (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) {p q : W U} (L : Path p q) {a d : I}
    (ha : 0 < a) (hd : d < 1)
    (hstrict : ∀ t, L t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b)
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → L t ∈ interiorStratum U) :
    Nonempty (MiddleWindows L.toContinuousMap (strictMiddleRegion R m b N) (Icc a d)) := by
  apply exists_middle_windows isCompact_Icc
  intro t ht
  have h0 : t ≠ 0 := fun e => (not_le_of_gt ha) (e ▸ ht.1)
  have h1 : t ≠ 1 := fun e => (not_le_of_gt hd) (e ▸ ht.2)
  have hi : L t ∈ interiorStratum U := hint t h0 h1
  have hp : nativeModel.IsInteriorPoint (L t) := by
    change L t ∈ nativeModel.interior (W U)
    rwa [← physical_interior_native]
  obtain ⟨chart,hsource,_,_,_⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hp
  exact convex_window_from_chart chart.toOpenPartialHomeomorph
    (strictMiddleRegion_open R m b N) ⟨hi,hstrict t⟩ hsource

/-- The all-time track, with the two cut seams included in the fixed ends. -/
theorem controlled_middle_track (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) {p q : W U} (L L' : Path p q) {a d : I}
    (ha : 0 < a) (had : a < d) (hd : d < 1)
    (hstrict : ∀ t, L t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b)
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → L t ∈ interiorStratum U)
    (D : MiddleWindows L.toContinuousMap (strictMiddleRegion R m b N) (Icc a d))
    (hclose : L'.toContinuousMap ∈ D.neighborhood) (heq : EqOn L' L (Icc a d)ᶜ) :
    ∃ H : L.Homotopy L',
      (∀ u t, t ∉ Ioo a d → H (u,t) = L t) ∧
      (∀ z, H z ∈ X ∩ H1.band R m b) ∧
      (∀ z, H z ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
      (∀ u t, t ≠ 0 → t ≠ 1 → H (u,t) ∈ interiorStratum U) := by
  obtain ⟨H,hfix,hmem⟩ := MiddleWindows.relative_homotopy L L' ha had.le hd D hclose heq
  have hi (u t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) : H (u,t) ∈ strictMiddleRegion R m b N :=
    hmem u t ⟨hint t h0 h1,hstrict t⟩
  have ht (u t : I) : H (u,t) ∈ {w | N.c < N.ρ w} ∩ H1.band R m b := by
    by_cases h0 : t = 0
    · subst t
      rw [hfix u 0 (fun h => (not_lt_of_ge ha.le) h.1)]
      exact hstrict 0
    by_cases h1 : t = 1
    · subst t
      rw [hfix u 1 (fun h => (not_lt_of_ge hd.le) h.2)]
      exact hstrict 1
    exact (hi u t h0 h1).2
  refine ⟨H,hfix,?_,fun z => ht z.1 z.2,fun u t h0 h1 => (hi u t h0 h1).1⟩
  intro z
  have h := ht z.1 z.2
  have hs : N.c < N.ρ (H z) := h.1
  exact ⟨(Set.ext_iff.mp N.eq _).mpr hs.le,h.2⟩

end Poincare4D.H1.Handle.I3Middle
