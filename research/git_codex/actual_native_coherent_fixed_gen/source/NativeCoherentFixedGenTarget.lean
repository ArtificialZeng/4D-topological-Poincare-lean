import NativeCoherentFamilyColumnSumMain
import NormalizedDiskReadCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeCoherentFixedGen
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalHomologicalIncidence
open ActualNativeTubeRoleSymmetry ActualSphereFiniteLocalDegree TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open DifferentialGeometry.Homology ActualNativeCoherentFamilySigns ActualNativeTubeRoleReadCoefficient
open ActualNativeTubeIntegralDegree
open ActualSphereHomologyOutwardComparison (integralCanonicalSphereClass)

open ActualOriginalTwoHandleCollapse ActualOriginalNormalTubeCollapse
open ActualOriginalTwoCoreRelativeRead ActualNativeCoherentFamilyIntegral

/-- Entire old coherent local/global/ANY-target/Finsupp body with SAME old
row and column units. A separate calibration is chosen after fixed-target eY,
before every column and normal, to the EXACT existing targetGenerator. -/
def nativeCoherentFixedGenTarget : Prop :=
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (I J : Type) (r : I → ℝ) (s : J → ℝ)
    (_hr : ∀ i,0<r i) (_hs : ∀ j,0<s j)
    (O : I → Opens X) (Q : J → Opens X)
    (T : ∀ i,NormalSphereProduct (r i) ≃ₘ⟮NormalProductModel,JFour⟯ O i)
    (S : ∀ j,NormalSphereProduct (s j) ≃ₘ⟮NormalProductModel,JFour⟯ Q j)
    (eT : ∀ i,OnePoint (NormalBall (r i)) ≃ₜ CleanSphereArcs.SphereTwo)
    (eS : ∀ j,OnePoint (NormalBall (s j)) ≃ₜ CleanSphereArcs.SphereTwo),
    ∃ (rowUnit : I → ℤ) (columnUnit : J → ℤ),
      (∀ i,rowUnit i=1 ∨ rowUnit i= -1) ∧
      (∀ j,columnUnit j=1 ∨ columnUnit j= -1) ∧
      (∀ (i : I) (j : J) (a : NormalBall (r i)) (b : NormalBall (s j))
        (hf : (nativeHits (O i) (T i) (Q j) (S j) a b).Finite)
        (hg : (nativeHits (Q j) (S j) (O i) (T i) b a).Finite)
        (_htrans : ∀ z w (h : normalSlice (O i) (T i) a z =
            normalSlice (Q j) (S j) b w),
          MeetTransverseAt (normalSlice (O i) (T i) a)
            (normalSlice (Q j) (S j) b) z w h)
        (p : nativeHits (O i) (T i) (Q j) (S j) a b)
        (q : nativeHits (Q j) (S j) (O i) (T i) b a)
        (_hphysical : sliceMap (O i) (T i) a p.val = sliceMap (Q j) (S j) b q.val),
        actualTubeSourceIndex (Q j) (S j) (eS j) (sliceMap (O i) (T i) a) b hf p =
          (rowUnit i*columnUnit j)*
            actualTubeSourceIndex (O i) (T i) (eT i) (sliceMap (Q j) (S j) b) a hg q ) ∧
      (∀ (i : I) (j : J) (a : NormalBall (r i)) (b : NormalBall (s j)),
        tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a) =
          (rowUnit i*columnUnit j)*
            tubeIncidenceDegree (O i) (T i) (eT i) (sliceMap (Q j) (S j) b)) ∧
      (∀ (Y : Type) [TopologicalSpace Y]
        (eY : ∀ i,OnePoint (NormalBall (r i)) ≃ₜ Y),
        (∀ i,Bijective (fun k : ℤ => k • targetCanonicalSphereClass (eT i) (eY i))) ∧
        ∀ (i : I) (j : J) (a : NormalBall (r i)) (b : NormalBall (s j)),
          integralSingularHomologyMap 2
              (tubeReadToTarget (O i) (T i) (eY i) (sliceMap (Q j) (S j) b))
              integralCanonicalSphereClass =
            ((rowUnit i*columnUnit j)*
              tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a)) •
              targetCanonicalSphereClass (eT i) (eY i) ) ∧
      (∀ (Y : Type) [TopologicalSpace Y]
        (eY : ∀ i,OnePoint (NormalBall (r i)) ≃ₜ Y)
        (i : I) (x : J →₀ ℤ) (a : NormalBall (r i)) (b : ∀ j,NormalBall (s j)),
        (∑ j ∈ x.support,x j •
          integralSingularHomologyMap 2
            (tubeReadToTarget (O i) (T i) (eY i) (sliceMap (Q j) (S j) (b j)))
            integralCanonicalSphereClass) =
          (rowUnit i *
            (∑ j ∈ x.support,x j*columnUnit j*
              tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a))) •
            targetCanonicalSphereClass (eT i) (eY i)) ∧
      ∀ (eY : ∀ i,OnePoint (NormalBall (r i)) ≃ₜ OnePoint OpenCore),
        ∃ rowCalibration : I → ℤ,
          (∀ i,rowCalibration i=1 ∨ rowCalibration i= -1) ∧
          (∀ i,integralAbsoluteToRelative 2 targetPoint
            (targetCanonicalSphereClass (eT i) (eY i))=
              rowCalibration i • ActualAllStrataLocalTwoPair.targetGenerator) ∧
          ∀ (i : I) (j : J) (a : NormalBall (r i)) (b : NormalBall (s j)),
            integralAbsoluteToRelative 2 targetPoint
              (integralSingularHomologyMap 2
                (tubeReadToTarget (O i) (T i) (eY i) (sliceMap (Q j) (S j) b))
                integralCanonicalSphereClass)=
              (((rowUnit i*rowCalibration i)*columnUnit j)*
                tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a)) •
                ActualAllStrataLocalTwoPair.targetGenerator

/-- Same entire target, SAME row calibration, and full actual relative
Finsupp class combination. No finite/nonempty index premise is added. -/
def nativeCoherentFixedGenColumnSumTarget : Prop :=
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (I J : Type) (r : I → ℝ) (s : J → ℝ)
    (_hr : ∀ i,0<r i) (_hs : ∀ j,0<s j)
    (O : I → Opens X) (Q : J → Opens X)
    (T : ∀ i,NormalSphereProduct (r i) ≃ₘ⟮NormalProductModel,JFour⟯ O i)
    (S : ∀ j,NormalSphereProduct (s j) ≃ₘ⟮NormalProductModel,JFour⟯ Q j)
    (eT : ∀ i,OnePoint (NormalBall (r i)) ≃ₜ CleanSphereArcs.SphereTwo)
    (eS : ∀ j,OnePoint (NormalBall (s j)) ≃ₜ CleanSphereArcs.SphereTwo),
    ∃ (rowUnit : I → ℤ) (columnUnit : J → ℤ),
      (∀ i,rowUnit i=1 ∨ rowUnit i= -1) ∧
      (∀ j,columnUnit j=1 ∨ columnUnit j= -1) ∧
      (∀ (i : I) (j : J) (a : NormalBall (r i)) (b : NormalBall (s j))
        (hf : (nativeHits (O i) (T i) (Q j) (S j) a b).Finite)
        (hg : (nativeHits (Q j) (S j) (O i) (T i) b a).Finite)
        (_htrans : ∀ z w (h : normalSlice (O i) (T i) a z =
            normalSlice (Q j) (S j) b w),
          MeetTransverseAt (normalSlice (O i) (T i) a)
            (normalSlice (Q j) (S j) b) z w h)
        (p : nativeHits (O i) (T i) (Q j) (S j) a b)
        (q : nativeHits (Q j) (S j) (O i) (T i) b a)
        (_hphysical : sliceMap (O i) (T i) a p.val = sliceMap (Q j) (S j) b q.val),
        actualTubeSourceIndex (Q j) (S j) (eS j) (sliceMap (O i) (T i) a) b hf p =
          (rowUnit i*columnUnit j)*
            actualTubeSourceIndex (O i) (T i) (eT i) (sliceMap (Q j) (S j) b) a hg q ) ∧
      (∀ (i : I) (j : J) (a : NormalBall (r i)) (b : NormalBall (s j)),
        tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a) =
          (rowUnit i*columnUnit j)*
            tubeIncidenceDegree (O i) (T i) (eT i) (sliceMap (Q j) (S j) b)) ∧
      (∀ (Y : Type) [TopologicalSpace Y]
        (eY : ∀ i,OnePoint (NormalBall (r i)) ≃ₜ Y),
        (∀ i,Bijective (fun k : ℤ => k • targetCanonicalSphereClass (eT i) (eY i))) ∧
        ∀ (i : I) (j : J) (a : NormalBall (r i)) (b : NormalBall (s j)),
          integralSingularHomologyMap 2
              (tubeReadToTarget (O i) (T i) (eY i) (sliceMap (Q j) (S j) b))
              integralCanonicalSphereClass =
            ((rowUnit i*columnUnit j)*
              tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a)) •
              targetCanonicalSphereClass (eT i) (eY i) ) ∧
      (∀ (Y : Type) [TopologicalSpace Y]
        (eY : ∀ i,OnePoint (NormalBall (r i)) ≃ₜ Y)
        (i : I) (x : J →₀ ℤ) (a : NormalBall (r i)) (b : ∀ j,NormalBall (s j)),
        (∑ j ∈ x.support,x j •
          integralSingularHomologyMap 2
            (tubeReadToTarget (O i) (T i) (eY i) (sliceMap (Q j) (S j) (b j)))
            integralCanonicalSphereClass) =
          (rowUnit i *
            (∑ j ∈ x.support,x j*columnUnit j*
              tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a))) •
            targetCanonicalSphereClass (eT i) (eY i)) ∧
      ∀ (eY : ∀ i,OnePoint (NormalBall (r i)) ≃ₜ OnePoint OpenCore),
        ∃ rowCalibration : I → ℤ,
          (∀ i,rowCalibration i=1 ∨ rowCalibration i= -1) ∧
          (∀ i,integralAbsoluteToRelative 2 targetPoint
            (targetCanonicalSphereClass (eT i) (eY i))=
              rowCalibration i • ActualAllStrataLocalTwoPair.targetGenerator) ∧
          (∀ (i : I) (j : J) (a : NormalBall (r i)) (b : NormalBall (s j)),
            integralAbsoluteToRelative 2 targetPoint
              (integralSingularHomologyMap 2
                (tubeReadToTarget (O i) (T i) (eY i) (sliceMap (Q j) (S j) b))
                integralCanonicalSphereClass)=
              (((rowUnit i*rowCalibration i)*columnUnit j)*
                tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a)) •
                ActualAllStrataLocalTwoPair.targetGenerator) ∧
          ∀ (i : I) (x : J →₀ ℤ) (a : NormalBall (r i)) (b : ∀ j,NormalBall (s j)),
            integralAbsoluteToRelative 2 targetPoint
              (∑ j ∈ x.support,x j •
                integralSingularHomologyMap 2
                  (tubeReadToTarget (O i) (T i) (eY i) (sliceMap (Q j) (S j) (b j)))
                  integralCanonicalSphereClass)=
              ((rowUnit i*rowCalibration i)*
                (∑ j ∈ x.support,x j*columnUnit j*
                  tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a))) •
                ActualAllStrataLocalTwoPair.targetGenerator

end Poincare4D.ActualNativeCoherentFixedGen
#print axioms Poincare4D.ActualNativeCoherentFixedGen.nativeCoherentFixedGenTarget
#print axioms Poincare4D.ActualNativeCoherentFixedGen.nativeCoherentFixedGenColumnSumTarget
