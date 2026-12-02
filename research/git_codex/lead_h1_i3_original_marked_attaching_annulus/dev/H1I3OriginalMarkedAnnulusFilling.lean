import H1I3OriginalMarkedAnnulus
import H1I3CollarFilling

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingAnnulus
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3Collar I3DiskSource
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}

theorem OriginalMarkedAnnulus.left_foot (M : OriginalMarkedAnnulus E K) :
    M.collar (lowerOnAnnulus M.r_lt_one.le 0) = p :=
  (M.lower_read E K 0).trans (longitudePath E.improved.lower).source

theorem OriginalMarkedAnnulus.right_foot (M : OriginalMarkedAnnulus E K) :
    M.collar (lowerOnAnnulus M.r_lt_one.le 1) = q :=
  (M.lower_read E K 1).trans (longitudePath E.improved.lower).target

theorem OriginalMarkedAnnulus.lower_path (M : OriginalMarkedAnnulus E K) :
    lowerBoundaryPath M.collar M.r_lt_one.le M.left_foot M.right_foot =
      longitudePath E.improved.lower := by
  apply Path.ext
  funext t
  exact M.lower_read E K t

theorem OriginalMarkedAnnulus.upper_path (M : OriginalMarkedAnnulus E K) :
    upperBoundaryPath M.collar M.r_lt_one.le M.left_foot M.right_foot =
      longitudePath K.upper := by
  apply Path.ext
  funext t
  exact M.upper_read E K t

theorem OriginalMarkedAnnulus.fill_original_marked_disk
    {p₀ q₀ : W U} {γ δ : Path p₀ q₀} (Δ : γ.Homotopy δ)
    (left : Path p p₀) (right : Path q₀ q)
    (ηL : ((left.trans γ).trans right).Homotopy L)
    (T₀ : PreparedTipPair R m b N s L ((left.trans δ).trans right))
    {D₀ : EmbeddedLowerMiddle T₀} (E₀ : FullLowerEmbedding D₀) (K₀ : FullUpperEmbedding T₀)
    (M : OriginalMarkedAnnulus E₀ K₀)
    (hηL : ∀ z, ηL z ∈ X ∩ H1.band R m b)
    (hleft : ∀ t, left t ∈ (X ∩ sideSet U s) ∩ H1.band R m b)
    (hright : ∀ t, right t ∈ (X ∩ sideSet U s) ∩ H1.band R m b)
    (hΔ : ∀ z, Δ z ∈ H1.band R m b) :
    ∃ (v : ℝ) (hv : M.r < v) (_hv₁ : v < 1) (F : C(ClosedDisk,W U)),
      (∀ z, F z ∈ H1.band R m b) ∧
      (∀ z (hz : v ≤ diskRadius z), F z = M.collar (diskInAnnulus z (hv.le.trans hz))) ∧
      IsEmbedding (fun z : outerRegion v => F z.val) ∧
      (∀ t, F (lowerSemicircle t) = longitudePath E₀.improved.lower t) ∧
      (∀ t, F (upperSemicircle t) = longitudePath K₀.upper t) := by
  obtain ⟨_,hL,hU,_⟩ := original_marked_circle_with_whiskers Δ left right ηL T₀ E₀ K₀ hηL
    (fun t => (hleft t).2) (fun t => (hright t).2) hΔ
  let l := (ηL.trans (T₀.lowerHom.trans E₀.improved.homotopy)).trans
    (longitudeHom E₀.improved.lower)
  let u := (T₀.upperHom.trans K₀.homotopy).trans (longitudeHom K₀.upper)
  let l' : ((left.trans γ).trans right).Homotopy
      (lowerBoundaryPath M.collar M.r_lt_one.le M.left_foot M.right_foot) :=
    l.cast rfl M.lower_path.symm
  let u' : ((left.trans δ).trans right).Homotopy
      (upperBoundaryPath M.collar M.r_lt_one.le M.left_foot M.right_foot) :=
    u.cast rfl M.upper_path.symm
  have hl : ∀ z, l' z ∈ X ∩ H1.band R m b := fun z => hL z
  have hu : ∀ z, u' z ∈ sideSet U s ∩ H1.band R m b := fun z => hU z
  obtain ⟨v,hv,hv₁,_,_,_,F,hBand,_,_,hShell,hEmbed,hLower,hUpper,_,_⟩ :=
    fill_original_side_disk_with_admitted_collar R m b X s γ δ Δ left right M.r_pos M.r_lt_one
      M.collar M.embedding M.left_foot M.right_foot l' u' hleft hright hΔ hl hu M.band
  exact ⟨v,hv,hv₁,F,hBand,hShell,hEmbed,fun t => (hLower t).trans (M.lower_read E₀ K₀ t),
    fun t => (hUpper t).trans (M.upper_read E₀ K₀ t)⟩

end Poincare4D.H1.Handle.I3AttachingAnnulus
