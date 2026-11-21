import I3CExchangeScheduler
import DGPConclusion

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3AttachingCircle
open scoped unitInterval
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

def diskFrontierPreimage {X : Set (W U)} (N : NeatFrontier U X) (f : Disk 2 → W U) : Set (Disk 2) :=
  closedBall 0 1 ∩ (N.ρ ∘ f) ⁻¹' {N.c}

def contourComponents {X : Set (W U)} (N : NeatFrontier U X) (f : Disk 2 → W U) :=
  {C : Set (Disk 2) // ∃ z ∈ diskFrontierPreimage N f, C = connectedComponentIn (diskFrontierPreimage N f) z}

/-- Boundary description for the actual marked disk. Its lower edge lies
strictly in the old tail and its upper edge is a regular crossing arc
on the specified physical side. -/
structure ExchangeBoundaryMark {X : Set (W U)} (N : NeatFrontier U X) (s : Side)
    (f : Disk 2 → W U) where
  lower_strict : ∀ t : unitInterval,
    N.c < N.ρ (f (Complex.orthonormalBasisOneI.repr (lowerSemicircle t).val))
  upper : ℝ → W U
  upper_smooth : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ upper
  upper_inj : InjOn upper (Icc 0 1)
  upper_rank : ∀ t ∈ Icc 0 1, mfderiv 𝓘(ℝ,ℝ) nativeModel upper t 1 ≠ 0
  upper_side : MapsTo upper (Icc 0 1) (sideSet U s)
  upper_regular : ∀ t ∈ Icc 0 1, N.ρ (upper t) = N.c → deriv (N.ρ ∘ upper) t ≠ 0
  upper_exact : ∀ t : unitInterval,
    f (Complex.orthonormalBasisOneI.repr (upperSemicircle t).val) = upper (longitude t).val

/-- A current family of actual embedded disk reads and their presentation in
the current tail. The final comparison is only used on retained reads. -/
structure ExchangeGeometry (B : Set (W U)) {X : Set (W U)} (N : NeatFrontier U X) where
  presentation : Presentation X
  V : Fin presentation.count → Set (W U)
  openV : ∀ i, IsOpen (V i)
  inV : ∀ i, V i ⊆ B ∩ interiorStratum U
  input : ∀ i, DGP.AdmittedDisk N B (V i) (Disk 2)
  disk : ∀ i, DGP.RelativeDiskResult (input i)
  disjoint : Pairwise (fun i j => Disjoint
    ((disk i).read '' closedBall 0 1) ((disk j).read '' closedBall 0 1))
  boundary : ∀ i, ExchangeBoundaryMark N (presentation.mark i).side (disk i).read
  retained : (∀ i, MapsTo (disk i).read (closedBall 0 1) X) →
    MarkedRelations (Subset.rfl : X ⊆ X) presentation

abbrev ExchangeGeometry.Components {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) :=
  Σ i : Fin E.presentation.count, contourComponents N (E.disk i).read

structure ExchangeState (B : Set (W U)) (n : ℕ) {X : Set (W U)} (N : NeatFrontier U X) where
  inv : InvUpTo 2 n X
  geometry : ExchangeGeometry B N
  finite_contours : Finite geometry.Components

def ExchangeState.complexity {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) : ℕ := Nat.card S.geometry.Components

def ExchangeStateAt (B : Set (W U)) (n : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (k : ℕ) : Prop :=
  ∃ S : ExchangeState B n N, S.complexity = k

private theorem retained_of_no_frontier {X : Set (W U)} {N : NeatFrontier U X}
    (f : Disk 2 → W U) (hf : ContinuousOn f (closedBall 0 1))
    (hBase : ∃ z ∈ closedBall (0 : Disk 2) 1, f z ∈ X) (hNo : ∀ z ∈ diskFrontierPreimage N f, False) :
    MapsTo f (closedBall 0 1) X := by
  let K := closedBall (0 : Disk 2) 1
  let g := N.ρ ∘ f
  have hg : ContinuousOn g K := N.smooth.continuous.comp_continuousOn hf
  have hConn : IsPreconnected (g '' K) := (convex_closedBall (0 : Disk 2) 1).isPreconnected.image _ hg
  have hSign : (g '' K) ⊆ Iio N.c ∨ (g '' K) ⊆ Ioi N.c :=
    hConn.subset_or_subset isOpen_Iio isOpen_Ioi
      (disjoint_left.mpr (fun a ha hb => lt_asymm (show a < N.c from ha) (show N.c < a from hb))) (by
        rintro _ ⟨z,hz,rfl⟩
        exact (lt_or_gt_of_ne fun h => hNo z ⟨hz,h⟩).elim Or.inl Or.inr)
  obtain ⟨z,hz,hzX⟩ := hBase
  have hcz : N.c ≤ g z := by
    rw [N.eq] at hzX
    exact hzX
  have hPos := hSign.resolve_left (fun h => (not_lt_of_ge hcz) (h (mem_image_of_mem _ hz)))
  intro w hw
  rw [N.eq]
  exact (show N.c < g w from hPos (mem_image_of_mem _ hw)).le

/-- Zero contour count on a finite actual family makes each entire
disk stay in the old side of the frontier. -/
theorem exchange_state_settled_of_zero {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (hS : S.complexity = 0) : SettledExchange n X := by
  let E := S.geometry
  have hNo (i : Fin E.presentation.count) (z : Disk 2) (hz : z ∈ diskFrontierPreimage N (E.disk i).read) :
      False := by
    have hn : Nonempty E.Components := ⟨⟨i, ⟨_,z,hz,rfl⟩⟩⟩
    have hp := Nat.card_pos_iff.mpr ⟨hn,S.finite_contours⟩
    exact (Nat.ne_of_gt hp) hS
  have hBase (i : Fin E.presentation.count) :
      ∃ z ∈ closedBall (0 : Disk 2) 1, (E.disk i).read z ∈ X := by
    refine ⟨_, DGP.diskMap Complex.orthonormalBasisOneI.repr (lowerSemicircle 0).property,?_⟩
    have h (w : W U) (hw : N.c ≤ N.ρ w) : w ∈ X := Eq.mpr (congrArg (fun S : Set (W U) => w ∈ S) N.eq) hw
    exact h _ ((E.boundary i).lower_strict 0).le
  exact ⟨S.inv,E.presentation,E.retained (fun i =>
    retained_of_no_frontier _ (E.disk i).smooth.continuousOn (hBase i) (hNo i))⟩

end Poincare4D.H1.Handle.I3C
