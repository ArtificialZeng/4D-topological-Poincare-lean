import DoublePointConsumers
import ChartDerivativeFrame

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualDoublePointPlumbing
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs

abbrev openPolydisk (r : ℝ) : Set Ambient := ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r
abbrev closedPolydisk (r : ℝ) : Set Ambient := closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {f g : ℂ → X} {x y : ℂ} {q : X}

/-- Literal inverse of the simultaneous original-branch chart. -/
def H0 (C : DoublePointNormalForm f g x y q) : Ambient → X := C.chart.symm

/-- Literal coordinate interchange in the SAME inverse chart. -/
def H1 (C : DoublePointNormalForm f g x y q) : Ambient → X :=
  fun z => C.chart.symm (z.2,z.1)

/-- Output only: actual local plumbing geometry, including native vertical
quotient bases on both original parametrized sheets. No orientation sign,
zero framing or global kinky-handle comparison is built into this output. -/
structure LocalPlumbing (f g : ℂ → X) (x y : ℂ) (q : X) where
  normalForm : DoublePointNormalForm f g x y q
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < normalForm.radius
  closed_compact : IsCompact (closedPolydisk radius)
  closed_target : closedPolydisk radius ⊆ normalForm.chart.target
  left_smooth : ContMDiffOn ICoord JFour ∞ (H0 normalForm) (openPolydisk radius)
  right_smooth : ContMDiffOn ICoord JFour ∞ (H1 normalForm) (openPolydisk radius)
  left_closed_embedding : IsEmbedding (fun z : closedPolydisk radius => H0 normalForm z.val)
  right_closed_embedding : IsEmbedding (fun z : closedPolydisk radius => H1 normalForm z.val)
  left_open_embedding : IsEmbedding (fun z : openPolydisk radius => H0 normalForm z.val)
  right_open_embedding : IsEmbedding (fun z : openPolydisk radius => H1 normalForm z.val)
  left_fullrank : ∀ z ∈ openPolydisk radius, Bijective (mfderiv ICoord JFour (H0 normalForm) z)
  right_fullrank : ∀ z ∈ openPolydisk radius, Bijective (mfderiv ICoord JFour (H1 normalForm) z)
  left_eq : ∀ u ∈ closedBall (0 : ℂ) radius, H0 normalForm (u,0) = f (x+u)
  right_eq : ∀ v ∈ closedBall (0 : ℂ) radius, H1 normalForm (v,0) = g (y+v)
  left_center : H0 normalForm (0,0) = q
  right_center : H1 normalForm (0,0) = q
  interchange : ∀ z ∈ closedPolydisk radius, H0 normalForm z = H1 normalForm (z.2,z.1)
  left_basis : ∀ (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) radius),
    ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient f (x+u)),
      ∀ i, b i = Submodule.Quotient.mk
        (tangentTransport (left_eq u hu)
          (mfderiv ICoord JFour (H0 normalForm) (u,0) (verticalColumn i)))
  right_basis : ∀ (v : ℂ) (hv : v ∈ closedBall (0 : ℂ) radius),
    ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient g (y+v)),
      ∀ i, b i = Submodule.Quotient.mk
        (tangentTransport (right_eq v hv)
          (mfderiv ICoord JFour (H1 normalForm) (v,0) (verticalColumn i)))

/-- Frozen original native raw target: the simultaneous chart, local plumbing
maps and both normal bases are produced from native double-point transversality. -/
def actualDoublePointPlumbingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X) (_hf : ContMDiff IPlane JFour ∞ f)
    (_hg : ContMDiff IPlane JFour ∞ g) (x y : ℂ) (q : X)
    (hx : f x = q) (hy : g y = q) (_hint : JFour.IsInteriorPoint q)
    (_htrans : Surjective (nativeDifference f g x y q hx hy)),
    Nonempty (LocalPlumbing f g x y q)

end Poincare4D.ActualDoublePointPlumbing
