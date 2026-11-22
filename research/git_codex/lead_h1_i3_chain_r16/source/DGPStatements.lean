import I3CContinuation
import I5CDiskApproxReduce

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shell (E : Type) [NormedAddCommGroup E] (r : ℝ) : Set E :=
  closedBall 0 1 ∩ {z | r ≤ ‖z‖}

abbrev DiskDomain (E : Type) [NormedAddCommGroup E] := ↥(closedBall (0 : E) 1)

structure AdmittedDisk {X : Set (W U)} (N : NeatFrontier U X) (B V : Set (W U))
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  seed : E → W U
  continuous : ContinuousOn seed (closedBall 0 1)
  band : MapsTo seed (closedBall 0 1) B
  moving : MapsTo seed (ball 0 1) V
  r : ℝ
  r_pos : 0 < r
  r_lt_one : r < 1
  collar_smooth : ContMDiffOn 𝓘(ℝ,E) nativeModel ∞ seed (shell E r)
  collar_inj : InjOn seed (shell E r)
  collar_rank : ∀ z ∈ shell E r, Injective (mfderivWithin 𝓘(ℝ,E) nativeModel seed (shell E r) z)
  collar_regular : ∀ z ∈ shell E r, N.ρ (seed z) = N.c →
    fderivWithin ℝ (N.ρ ∘ seed) (shell E r) z ≠ 0

structure RelativeDiskResult {X : Set (W U)} {N : NeatFrontier U X} {B V : Set (W U)}
    (Q : AdmittedDisk N B V E) where
  read : E → W U
  smooth : ContMDiffOn 𝓘(ℝ,E) nativeModel ∞ read (closedBall 0 1)
  injOn : InjOn read (closedBall 0 1)
  rank : ∀ z ∈ closedBall 0 1, Injective (mfderivWithin 𝓘(ℝ,E) nativeModel read (closedBall 0 1) z)
  regular : ∀ z ∈ closedBall 0 1, N.ρ (read z) = N.c →
    fderivWithin ℝ (N.ρ ∘ read) (closedBall 0 1) z ≠ 0
  radius : ℝ
  thin : Q.r < radius
  radius_lt_one : radius < 1
  exact_shell : EqOn read Q.seed (shell E radius)
  phase : C(unitInterval × DiskDomain E, W U)
  phase_zero : ∀ z : DiskDomain E, phase (0,z) = Q.seed z.val
  phase_one : ∀ z : DiskDomain E, phase (1,z) = read z.val
  phase_rel : ∀ t (z : DiskDomain E), radius ≤ ‖z.val‖ → phase (t,z) = Q.seed z.val
  phase_band : ∀ z, phase z ∈ B
  phase_moving : ∀ t (z : DiskDomain E), z.val ∈ ball 0 1 → phase (t,z) ∈ V

theorem RelativeDiskResult.band {X : Set (W U)} {N : NeatFrontier U X} {B V : Set (W U)}
    {Q : AdmittedDisk N B V E} (G : RelativeDiskResult Q) :
    MapsTo G.read (closedBall 0 1) B := by
  intro z hz
  exact G.phase_one ⟨z,hz⟩ ▸ G.phase_band (1,⟨z,hz⟩)

theorem RelativeDiskResult.moving {X : Set (W U)} {N : NeatFrontier U X} {B V : Set (W U)}
    {Q : AdmittedDisk N B V E} (G : RelativeDiskResult Q) :
    MapsTo G.read (ball 0 1) V := by
  intro z hz
  exact G.phase_one ⟨z,ball_subset_closedBall hz⟩ ▸ G.phase_moving 1 ⟨z,ball_subset_closedBall hz⟩ hz

variable (U) in
/-- Relative disk general position in the five-dimensional native carrier.
Boundary contacts with physical sides are fixed within the given one-sided collar. -/
def DiskGeneralPosition : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (_ : ℂ ≃ₗᵢ[ℝ] E)
    {X : Set (W U)} (N : NeatFrontier U X) (B : Set (W U)) (_ : IsOpen B)
    {k : ℕ} (V : Fin k → Set (W U)), (∀ i, IsOpen (V i)) →
    (∀ i, V i ⊆ B ∩ interiorStratum U) →
    ∀ Q : ∀ i, AdmittedDisk N B (V i) E,
      Pairwise (fun i j => Disjoint ((Q i).seed '' shell E (Q i).r) ((Q j).seed '' shell E (Q j).r)) →
      ∃ G : ∀ i, RelativeDiskResult (Q i),
        Pairwise (fun i j => Disjoint ((G i).read '' closedBall 0 1) ((G j).read '' closedBall 0 1))

/-- Exact I5 input after replacing the original frontier generators and
attaching genuine regular collars. The outside read will be used at the seam. -/
structure I5CollaredGenerators {X : Set (W U)} (N : NeatFrontier U X)
    (B : Set (W U)) (k : ℕ) where
  collar : Fin k → AdmittedDisk N B (B ∩ interiorStratum U) (Disk 2)
  disjoint : Pairwise (fun i j =>
    Disjoint ((collar i).seed '' shell (Disk 2) (collar i).r)
      ((collar j).seed '' shell (Disk 2) (collar j).r))
  generator : Fin k → I5C.EmbeddedFrontierCircle X B
  generates : I5C.GeneratesPi1Normal (fun i => (generator i).base) (fun i => (generator i).loop)
  boundary : ∀ i, EqOn (collar i).seed (generator i).map (sphere 0 1)
  extend_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ (collar i).seed {z | (collar i).r < ‖z‖}
  radial : ∀ i, ∀ z ∈ sphere (0 : Disk 2) 1, fderiv ℝ (N.ρ ∘ (collar i).seed) z z ≠ 0

variable (U) in
def I5GeneratorCollarLeaf : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    ∀ (B : Set (W U)), IsOpen B →
    ∀ (k : ℕ) (base : Fin k → frontier X) (loop : ∀ i, Path (base i) (base i)),
      I5C.GeneratesPi1Normal base loop →
      (∀ i, ∃ F : ((loop i).map continuous_subtype_val).Homotopy (Path.refl (base i).val),
        ∀ z, F z ∈ B) →
      Nonempty (I5CollaredGenerators N B k)

end Poincare4D.H1.Handle.DGP
