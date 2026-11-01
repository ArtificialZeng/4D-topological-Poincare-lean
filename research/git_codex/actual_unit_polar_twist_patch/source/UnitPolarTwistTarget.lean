import UnitBoundaryPolarMain
import IntegerFitting
import FrequencyBottomReading

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitPolarTwistPatch
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualUnitBoundaryPolarRoom ActualIntegerFrequencyTwistPatch ActualImmersionSelfPairs
abbrev Four := ActualBoundaryTwistStrip.Four
abbrev Plane := ActualBoundaryTwistStrip.Plane
abbrev sourceModel := ActualNativeTwistRoom.sourceModel
abbrev planeModel := 𝓘(ℝ,Plane)

/-- Literal centred Four scaling, with OLD clock centre1/2 and order(u,x,v,y). -/
def centeredScale (epsilon : ℝ) (q : Four) : Four :=
  ActualNativeTwistRoom.center+epsilon • (q-ActualNativeTwistRoom.center)

def unitSource (theta0 : Circle) (epsilon : ℝ) (q : Plane) : ℂ :=
  (theta0 : ℂ)*Complex.exp (Complex.I*((epsilon*(q.1-1/2) : ℝ) : ℂ)) *
    (1-((epsilon*q.2 : ℝ) : ℂ))

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}

def physicalPatch (E : PolarRoom cap c theta0 beta a U) (epsilon : ℝ) (m : ℤ) (q : Plane) : X :=
  E.chart (centeredScale epsilon (multiPatch m q))
def physicalBaseline (E : PolarRoom cap c theta0 beta a U) (epsilon : ℝ) (q : Plane) : X :=
  E.chart (centeredScale epsilon (ClosedBoundaryTwistPatch.straightBaseline q))

/-- The OLD literal c first real-normal ray, not a freely chosen chart vector. -/
def oldPrescribedRay (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (epsilon u : ℝ) (r : ℝ) : X :=
  c (unitSource theta0 epsilon (u,0),beta+((epsilon*r : ℝ) : ℂ))

structure UnitPolarTwistData (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (bound : ℝ) where
  epsilon : ℝ
  positive : 0<epsilon
  below_caller : epsilon<bound
  below_quarter : epsilon<1/4
  V : Set Plane
  open_V : IsOpen V
  rectangle_in : ClosedBoundaryTwistPatch.rectangle⊆V
  fit : ∀ q∈V,
    centeredScale epsilon (ClosedBoundaryTwistPatch.straightBaseline q)∈E.chart.source ∧
    centeredScale epsilon (multiPatch m q)∈E.chart.source
  patch_smooth : ContMDiffOn planeModel JFour ∞ (physicalPatch E epsilon m) V
  baseline_smooth : ContMDiffOn planeModel JFour ∞ (physicalBaseline E epsilon) V
  patch_rank : ∀ q∈V,Injective (mfderiv planeModel JFour (physicalPatch E epsilon m) q)
  patch_injective : InjOn (physicalPatch E epsilon m) ClosedBoundaryTwistPatch.rectangle
  patch_embedding : IsEmbedding (fun q : ClosedBoundaryTwistPatch.rectangle => physicalPatch E epsilon m q)
  values_U : ∀ q∈V,physicalPatch E epsilon m q∈U ∧ physicalBaseline E epsilon q∈U
  baseline_formula : ∀ q∈V,physicalBaseline E epsilon q=cap (unitSource theta0 epsilon q)
  bottom : ∀ u∈Icc (0 : ℝ) 1,physicalPatch E epsilon m (u,0)=
    cap (unitSource theta0 epsilon (u,0))
  ray : ∀ u r,centeredScale epsilon ![u,r,0,0]∈E.chart.source →
    E.chart (centeredScale epsilon ![u,r,0,0])=oldPrescribedRay c theta0 beta epsilon u r
  chart_e1_not_tangent : ∀ u∈Icc (0 : ℝ) 1,
    mfderiv sourceModel JFour E.chart (centeredScale epsilon (multiPatch m (u,0)))
        ClosedBoundaryTwistPatch.e1 ∉
      (mfderiv planeModel JFour (physicalPatch E epsilon m) (u,0)).range
  prescribed_normal : ∀ u∈Icc (0 : ℝ) 1,
    ∃ he : oldPrescribedRay c theta0 beta epsilon u 0=physicalPatch E epsilon m (u,0),
      tangentTransport he (mfderiv 𝓘(ℝ,ℝ) JFour (oldPrescribedRay c theta0 beta epsilon u) 0 1)=
        epsilon • mfderiv sourceModel JFour E.chart
          (centeredScale epsilon (multiPatch m (u,0))) ClosedBoundaryTwistPatch.e1 ∧
      tangentTransport he (mfderiv 𝓘(ℝ,ℝ) JFour (oldPrescribedRay c theta0 beta epsilon u) 0 1) ∉
        (mfderiv planeModel JFour (physicalPatch E epsilon m) (u,0)).range
  source_in_disk : ∀ q∈ClosedBoundaryTwistPatch.rectangle,
    unitSource theta0 epsilon q∈closedBall (0 : ℂ) 1
  source_interior : ∀ q∈ClosedBoundaryTwistPatch.rectangle,0<q.2 →
    unitSource theta0 epsilon q∈interior (closedBall (0 : ℂ) 1)
  source_boundary : ∀ q∈ClosedBoundaryTwistPatch.rectangle,
    unitSource theta0 epsilon q∈sphere (0 : ℂ) 1 ↔ q.2=0

/-- Same actual E and literal integer patch. No fit/rank/injection or successful
normal-class premise. Root's local source chart/global paste are separate. -/
def unitPolarTwistTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (bound : ℝ),
    0<bound → Nonempty (UnitPolarTwistData E m bound)
end Poincare4D.ActualUnitPolarTwistPatch
#print axioms Poincare4D.ActualUnitPolarTwistPatch.unitPolarTwistTarget
