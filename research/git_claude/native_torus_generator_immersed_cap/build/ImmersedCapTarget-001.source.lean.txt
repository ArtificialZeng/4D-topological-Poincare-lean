import ManifoldCompletionConsumer
import DifferentialGeometry.Topology.Homotopy.SphereFilling

/-!
# CL-NATIVE-TORUS-GENERATOR-IMMERSED-CAP: frozen target

Source: Freedman 1982 Lemma 4.2, p. 388, first surgery step: "use a null homotopy of one generator of τ to
surgery τ into an immersed sphere". Here we take the generator cap that is needed and make it a genuine
smooth immersion, relative to the literal annular germ of the torus chart.

**Native setting (raw inputs, all visible).**
- `X` is a native smooth 4-manifold with boundary: `ChartedSpace (EuclideanHalfSpace 4) X`,
  `IsManifold JFour ∞ X`, `T2Space X`.
- `Y : Opens X` is a working open set, every point of which is `JFour`-interior.
- `c : PartialDiffeomorph ICoord JFour Ambient X ∞` with `Ambient = ℂ × ℂ` is a smooth chart. On the annular
  product `annulus ε = {|‖z‖ − 1| < ε, |‖w‖ − 1| < ε}` (`ε > 0`), it is defined (`⊆ c.source`) and lands in
  `Y`.
- `β : Circle` is a cut angle. The literal cut circle `u ↦ c(u, β)` is built from the chart as a map
  `C(Circle, Y)` (`cutLoop`). Its NULLHOMOTOPY IN `Y` is a genuine topological input.

**Output (`immersedCapTarget`).**
- A map `d : ℂ → X` that is `ContMDiff IPlane JFour ∞` everywhere.
- `d` has injective native differential at EVERY point of the closed unit disk.
- For some `0 < ε' < ε`, `d z = c(z, β)` whenever `|‖z‖ − 1| < ε'`. This is the SAME cut circle with the same
  literal annular germ.
- A homotopy, fixed on that collar, from a map sending the closed unit disk into `Y` to `d`. So `d` is a
  relative smoothing of a cap in the working set.

No desired cap, immersion, frame or chart cover is an input. This is NOT the immersed compression sphere,
NOT a framing or pair separation, and NOT an algebraic dual. The actual `ThreeStageLowSpineComplement` has no
smooth atlas in the current model, so this native theorem is not yet applied to it; that atlas is an
explicit future obligation.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.NativeImmersedCap

open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open CoreReembedding.WhitneyGeneralPosition (Ambient)

/-- The open annular product around the unit torus of `ℂ × ℂ`. -/
def annulus (ε : ℝ) : Set Ambient := {p | |‖p.1‖ - 1| < ε ∧ |‖p.2‖ - 1| < ε}

theorem cut_mem_annulus {ε : ℝ} (hε : 0 < ε) (u β : Circle) : ((u : ℂ), (β : ℂ)) ∈ annulus ε := by
  constructor <;> simp [Circle.norm_coe, hε]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The literal cut circle `u ↦ c(u, β)` of the chart, as a loop in the working set `Y`. -/
def cutLoop (Y : Opens X) (c : PartialDiffeomorph ICoord JFour Ambient X ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : annulus ε ⊆ c.source) (himg : ∀ p ∈ annulus ε, c.toPartialEquiv p ∈ Y) (β : Circle) :
    C(Circle, Y) :=
  ⟨fun u => ⟨c.toPartialEquiv ((u : ℂ), (β : ℂ)), himg _ (cut_mem_annulus hε u β)⟩,
    (c.contMDiffOn.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_id).prodMk continuous_const)
      (fun u => hsrc (cut_mem_annulus hε u β))).subtype_mk _⟩

/-- **Frozen target.** -/
def immersedCapTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] (Y : Opens X) (_hY : ∀ x ∈ Y, JFour.IsInteriorPoint x)
    (c : PartialDiffeomorph ICoord JFour Ambient X ∞) (ε : ℝ) (hε : 0 < ε)
    (hsrc : annulus ε ⊆ c.source) (himg : ∀ p ∈ annulus ε, c.toPartialEquiv p ∈ Y) (β : Circle),
    (cutLoop Y c hε hsrc himg β).Nullhomotopic →
      ∃ d : ℂ → X, ContMDiff IPlane JFour ∞ d ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv IPlane JFour d z)) ∧
        ∃ ε' : ℝ, 0 < ε' ∧ ε' < ε ∧
          (∀ z : ℂ, |‖z‖ - 1| < ε' → d z = c.toPartialEquiv (z, (β : ℂ))) ∧
          ∃ H : C(unitInterval × ℂ, X), (∀ z, H (1, z) = d z) ∧
            (∀ z ∈ closedBall (0 : ℂ) 1, H (0, z) ∈ Y) ∧
            ∀ t z, |‖z‖ - 1| < ε' → H (t, z) = c.toPartialEquiv (z, (β : ℂ))

end Poincare4D.NativeImmersedCap

#print Poincare4D.NativeImmersedCap.cutLoop
#print Poincare4D.NativeImmersedCap.immersedCapTarget
