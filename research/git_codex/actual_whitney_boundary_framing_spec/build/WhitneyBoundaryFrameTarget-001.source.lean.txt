import RawIntervalNormalFrame
import NormalBundleConsumers
import Mathlib.Topology.Homotopy.Contractible

noncomputable section
set_option autoImplicit false
open Set Function Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWhitneyBoundaryFraming
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open PrescribedLocalCornerPatch PrescribedCornerNormalFrame WholeWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- In the actual mixed corner, column ONE is tangent to the first sheet
on the first edge and complementary to the second sheet on the second edge.
This is a local representative of the Whitney boundary LINE, not a claim
that its choices have already been glued around the whole circle. -/
def cornerWhitneyVector {p : X} (C : ActualCornerChart O T Q S a b p)
    (A B : ℝ → X) {ε : ℝ} (H : Plane → X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : Plane // z ∈ openSquare ε}) : TangentSpace (𝓡∂ 4) (H z.val) :=
  actualNormalVector O T Q S a b C A B H hH z 1

def cornerWhitneyClass {p : X} (C : ActualCornerChart O T Q S a b p)
    (A B : ℝ → X) {ε : ℝ} (H : Plane → X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : Plane // z ∈ openSquare ε}) :
    TangentSpace (𝓡∂ 4) (H z.val) ⧸
      (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) H z.val).range :=
  Submodule.Quotient.mk (cornerWhitneyVector O T Q S a b C A B H hH z)

/-- Frozen local leaf: actual coordinate velocities only on the SAME open
source interval, never global real-line injectivity or regularity. -/
def localCornerWhitneyClassTarget : Prop :=
  ∀ (p : X) (C : ActualCornerChart O T Q S a b p) (A B : ℝ → X),
    ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A →
    ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B →
    ∀ (ε : ℝ) (H : Plane → X)
      (hH : PrescribedPatchData O T Q S a b C A B ε H),
    (∀ t ∈ Ioo (-2*ε) (2*ε), firstCoordinateVelocity O T Q S a b C A t ≠ 0) →
    (∀ t ∈ Ioo (-2*ε) (2*ε), secondCoordinateVelocity O T Q S a b C B t ≠ 0) →
    Continuous (fun z : {z : Plane // z ∈ openSquare ε} =>
      (⟨H z.val,cornerWhitneyVector O T Q S a b C A B H hH z⟩ : TangentBundle (𝓡∂ 4) X)) ∧
    (∀ z : {z : Plane // z ∈ openSquare ε}, cornerWhitneyClass O T Q S a b C A B H hH z ≠ 0) ∧
    (∀ z : {z : Plane // z ∈ openSquare ε},
      chartNormedDerivative O T Q S a b C (H z.val) (hH.image_source z.val z.property)
        (cornerWhitneyVector O T Q S a b C A B H hH z) =
      (0,Poincare4D.MixedCornerFrame.quarterTurn
        (firstCoordinateVelocity O T Q S a b C A z.val.1)))

/-- The ORIGINAL source K is retained; E is only a topological parameter
for its whole boundary. In the actual application K is the complex lens. -/
def boundaryBase {K : Set ℂ} (E : K ≃ₜ ActualWhitneyCircle.ClosedDisk)
    (u : Circle) : K :=
  E.symm ⟨u.val,sphere_subset_closedBall u.property⟩

/-- Data for an independently specified, nonzero boundary section of the
actual normal quotient. This is NOT a producer of the canonical Whitney
section: proving its actual sheet/corner prescription remains a separate
geometric obligation. In particular it is not chosen from a global frame. -/
structure ActualBoundarySection (d : ℂ → X) (K : Set ℂ)
    (E : K ≃ₜ ActualWhitneyCircle.ClosedDisk) where
  value : ∀ u : Circle, DiskNormalQuotient d (boundaryBase E u)
  continuous_value : Continuous (fun u : Circle =>
    (⟨boundaryBase E u,value u⟩ : NormalTotal d K))
  nonzero : ∀ u, value u ≠ 0

def HasNonzeroExtension {d : ℂ → X} {K : Set ℂ}
    {E : K ≃ₜ ActualWhitneyCircle.ClosedDisk} (σ : ActualBoundarySection d K E) : Prop :=
  ∃ τ : ∀ z : K, DiskNormalQuotient d z,
    Continuous (fun z : K => (⟨z,τ z⟩ : NormalTotal d K)) ∧
    (∀ z, τ z ≠ 0) ∧ ∀ u : Circle, τ (boundaryBase E u) = σ.value u

/-- Frozen CONDITIONAL obstruction target, not yet a theorem. The actual
free linear trivialization e is supplied by the separate genuine producer.
No nullhomotopy, winding-zero or successful relative frame is assumed.
The RHS asks whether the independently prescribed boundary coordinates in
the PUNCTURED plane are nullhomotopic; it does not confuse this with merely
triviality of the unrestricted normal bundle. -/
def boundaryExtensionObstructionTarget : Prop :=
  ∀ (d : ℂ → X) (K : Set ℂ) (E : K ≃ₜ ActualWhitneyCircle.ClosedDisk)
    (e : Trivialization ℂ (π ℂ (NormalFiber d K)))
    (_he : e.baseSet = univ) (_hl : e.IsLinear ℝ)
    (σ : ActualBoundarySection d K E),
    HasNonzeroExtension σ ↔
      ∃ c : C(Circle,{z : ℂ // z ≠ 0}),
        (∀ u, (c u).val = (e ⟨boundaryBase E u,σ.value u⟩).2) ∧ c.Nullhomotopic

end Poincare4D.ActualWhitneyBoundaryFraming
