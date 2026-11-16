import GPLDisk
import R4DStatements

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

/-- Finite oriented atlas on the regular locus of the SAME R34 ambient. -/
structure FiniteAtlas {X : Type*} [TopologicalSpace X] (M : IntersectionAmbient X) where
  count : ℕ
  anchor : Fin count → M.Space
  cover : ∀ x ∈ M.charts.regular, ∃ i, x ∈ (M.charts.chart (anchor i)).source

/-- Metric compatibility and properness are geometric inputs, not perturbation producers. -/
structure Geometry {X : Type*} [TopologicalSpace X] (M : IntersectionAmbient X) where
  atlas : FiniteAtlas M
  metric : MetricSpace M.Space
  compatible : metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = M.topology
  compact_balls : ∀ x r, IsCompact {y | metric.dist y x ≤ r}

/-- One compact source piece, with a smooth extension in actual R34 chart coordinates. -/
structure Piece {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {M : IntersectionAmbient X} (D : Geometry M) {f : C(A, X)} (S : ImmersedSurface M f) where
  center : A
  compactSet : Set A
  compact : IsCompact compactSet
  in_source : compactSet ⊆ (S.source.chart center).source
  slot : Fin D.atlas.count
  parameterOpen : Set ℂ
  open_parameter : IsOpen parameterOpen
  in_target : parameterOpen ⊆ (S.source.chart center).target
  parameter_cover : (S.source.chart center) '' compactSet ⊆ parameterOpen
  image_in_chart : ∀ z ∈ parameterOpen,
    M.into (f ((S.source.chart center).symm z)) ∈ (M.charts.chart (D.atlas.anchor slot)).source
  extension : ℂ → FourSpace
  smooth_extension : ContDiff ℝ ∞ extension
  coordinates : EqOn extension
    ((M.charts.chart (D.atlas.anchor slot)) ∘ M.into ∘ f ∘ (S.source.chart center).symm) parameterOpen

/-- Compact incidence window with a finite source-chart cover. A compact source
is the special case window=univ; proper noncompact cores can use windows. -/
structure Window {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {M : IntersectionAmbient X} (D : Geometry M) {f : C(A, X)} (S : ImmersedSurface M f) where
  window : Set A
  compact : IsCompact window
  regular : window ⊆ S.source.regular
  count : ℕ
  piece : Fin count → Piece D S
  cover : window ⊆ ⋃ i, interior (piece i).compactSet

/-- Smoothness of the actual ambient family in EVERY pair of R34 charts,
including the time parameter. -/
def SmoothCharts {X : Type*} [TopologicalSpace X] (M : IntersectionAmbient X)
    (H : ℝ → M.Space ≃ₜ M.Space) : Prop :=
  ∀ t i j x, x ∈ (M.charts.chart i).source → H t x ∈ (M.charts.chart j).source →
    ContDiffAt ℝ ∞
      (fun p : ℝ × FourSpace => M.charts.chart j (H p.1 ((M.charts.chart i).symm p.2)))
      (t, M.charts.chart i x)

/-- Every moved point has an atlas chart containing both endpoints in which
its displacement is <ε. Stationary points have zero displacement everywhere. -/
def ChartSmall {X : Type*} [TopologicalSpace X] {M : IntersectionAmbient X}
    (D : Geometry M) (H : ℝ → M.Space ≃ₜ M.Space) (ε : ℝ) : Prop :=
  ∀ t x, H t x = x ∨ ∃ i : Fin D.atlas.count,
    x ∈ (M.charts.chart (D.atlas.anchor i)).source ∧
    H t x ∈ (M.charts.chart (D.atlas.anchor i)).source ∧
    dist (M.charts.chart (D.atlas.anchor i) (H t x))
      (M.charts.chart (D.atlas.anchor i) x) < ε

/-- Ordinary input geometry. The explicit positive separation outside the
windows prevents infinitely many new pairs or nonregular boundary incidences. -/
structure Problem {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    {M : IntersectionAmbient X} (D : Geometry M) {f : C(A, X)} {g : C(B, X)}
    (S : ImmersedSurface M f) (T : ImmersedSurface M g) where
  first : Window D S
  second : Window D T
  normal : Nonempty (Row4Design.NormalCrossings T)
  fixedSet : Set M.Space
  closed_fixedSet : IsClosed fixedSet
  region : Set M.Space
  open_region : IsOpen region
  region_regular : region ⊆ M.charts.regular
  region_in_range : region ⊆ range M.into
  movable : ∀ a, M.into (f a) ∈ fixedSet ∪ region
  buffer : ℝ
  buffer_pos : 0 < buffer
  separated : ∀ a b, a ∉ first.window ∨ b ∉ second.window →
    buffer ≤ D.metric.dist (M.into (f a)) (M.into (g b))
  prepared : ∃ U : Set M.Space, IsOpen U ∧ fixedSet ⊆ U ∧
    ∀ a b, M.into (f a) ∈ U → f a = g b → TransverseAt S T a b

/-- Native moved map in X; it is not a new abstract replacement carrier. -/
def moved {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    (h : X ≃ₜ X) (f : C(A, X)) : C(A, X) := ⟨h ∘ f, h.continuous.comp f.continuous⟩

/-- The lift into X is an OUTPUT. An arbitrary IntersectionAmbient embedding
alone would not ensure that an ambient move stays in the original carrier. -/
structure Result {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
    {S : ImmersedSurface M f} {T : ImmersedSurface M g}
    (P : Problem D S T) (ε : ℝ) where
  H : ℝ → M.Space ≃ₜ M.Space
  lift : ℝ → X ≃ₜ X
  marking : ∀ t x, M.into (lift t x) = H t (M.into x)
  joint : Continuous (fun p : ℝ × M.Space => H p.1 p.2)
  joint_inverse : Continuous (fun p : ℝ × M.Space => (H p.1).symm p.2)
  lift_joint : Continuous (fun p : ℝ × X => lift p.1 p.2)
  lift_joint_inverse : Continuous (fun p : ℝ × X => (lift p.1).symm p.2)
  smooth : SmoothCharts M H
  smooth_inverse : SmoothCharts M (fun t => (H t).symm)
  initial : ∀ t ≤ 0, H t = Homeomorph.refl M.Space
  lift_initial : ∀ t ≤ 0, lift t = Homeomorph.refl X
  terminal : ∀ t, 1 ≤ t → H t = H 1
  lift_terminal : ∀ t, 1 ≤ t → lift t = lift 1
  support : Set M.Space
  compact_support : IsCompact support
  support_region : support ⊆ P.region
  disjoint_fixedSet : Disjoint support P.fixedSet
  fixed : ∀ t x, x ∉ support → H t x = x ∧ (H t).symm x = x
  fixed_near : ∃ U : Set M.Space, IsOpen U ∧ P.fixedSet ⊆ U ∧
    ∀ t x, x ∈ U → H t x = x ∧ (H t).symm x = x
  small : ∀ t x,
    D.metric.dist (H t x) x < min ε (P.buffer / 2) ∧
    D.metric.dist ((H t).symm x) x < min ε (P.buffer / 2)
  chart_small : ChartSmall D H ε
  chart_small_inverse : ChartSmall D (fun t => (H t).symm) ε
  immersion : ImmersedSurface M (moved (lift 1) f)
  same_source : immersion.source = S.source
  intersections : Nonempty (FiniteIntersections immersion T)

/-- Global existence requirement over the SAME R34 ambient, maps and charts.
No successful local isotopy, stability certificate or final immersion is an input. -/
def globalDiskTransversalityTarget : Prop :=
  ∀ (X A B : Type*) [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    (M : IntersectionAmbient X) (D : Geometry M) (f : C(A, X)) (g : C(B, X))
    (S : ImmersedSurface M f) (T : ImmersedSurface M g) (P : Problem D S T)
    (ε : ℝ), 0 < ε → Nonempty (Result P ε)

end Poincare4D.GPL.Global
