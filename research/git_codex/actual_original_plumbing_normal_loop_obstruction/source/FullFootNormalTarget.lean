import OriginalAnnularNormalForget
import AnnularNormalCircleLoop
import PuncturedWinding

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalPlumbingNormalLoop
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualImmersionNormalFrame ActualImmersedNormalThickening ActualNormalTransition
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualIntegerFramingObstruction
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- SAME full original family H/frame/jet, now on an open room containing the
ENTIRE original closed foot; the residual subcore alone did not contain its center. -/
structure FullFootRoom {d : ℂ → X} {S : Set ℂ} (F : FullDiskNormalFamily d S)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (N : Set X)
    (center : ℂ) (r coordRadius : ℝ) (right : Bool) where
  radius_pos : 0<r
  footTube : SubcoreTube F (closedBall center r) N
  base : Set ℂ
  base_open : IsOpen base
  foot_inside : closedBall center r⊆base
  base_tube : base⊆footTube.base
  base_coordinate : base⊆ball center coordRadius
  normalRadius : ℝ
  normalRadius_pos : 0<normalRadius
  normalRadius_lt : normalRadius<footTube.radius
  product_in_tube : base ×ˢ ball (0:ℂ) normalRadius⊆footTube.base ×ˢ ball (0:ℂ) footTube.radius
  image_neighborhood : MapsTo F.H (base ×ˢ ball (0:ℂ) normalRadius) N
  image_chart : MapsTo F.H (base ×ˢ ball (0:ℂ) normalRadius) e.source
  smooth_transition : ContMDiffOn (IPlane.prod IPlane) ICoord ∞ (e ∘ F.H)
    (base ×ˢ ball (0:ℂ) normalRadius)
  local_diffeomorph : IsLocalDiffeomorphOn (IPlane.prod IPlane) ICoord ∞ (e ∘ F.H)
    (base ×ˢ ball (0:ℂ) normalRadius)
  open_embedding : IsOpenEmbedding (fun p : base ×ˢ ball (0:ℂ) normalRadius => e (F.H p.val))
  zero_formula : ∀ z∈base,e (F.H (z,0))=axisValue right (z-center)

structure FullFootNormalData {d : ℂ → X} {S : Set ℂ} (F : FullDiskNormalFamily d S)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (N : Set X)
    (center : ℂ) (r coordRadius : ℝ) (right : Bool) where
  room : FullFootRoom F e N center r coordRadius right
  derivative : ∀ _z : room.base, (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)
  derivative_eq : ∀ z, (derivative z).toContinuousLinearMap=
    fderiv ℝ (actualAnnularCoordinate right e F.H) (z.val,0)
  horizontal : ∀ z (a : ℂ),derivative z (a,0)=(a,0)
  normal : ∀ _z : room.base,ℂ ≃L[ℝ] ℂ
  normal_eq : ∀ z (w : ℂ),normal z w=(derivative z (0,w)).2
  inverse_eq : ∀ z (w : ℂ),(normal z).symm w=((derivative z).symm (0,w)).2
  derivative_continuous : Continuous (fun z => (derivative z).toContinuousLinearMap)
  normal_continuous : Continuous (fun z => (normal z).toContinuousLinearMap)
  inverse_continuous : Continuous (fun z => (normal z).symm.toContinuousLinearMap)

/-- Actual native chart differential, with its PRODUCED inverse. -/
def actualChartDifferential (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (y : X) (hy : y∈e.source) : TangentSpace JFour y ≃L[ℝ] (ℂ × ℂ) :=
  (ActualImmersionNormalFrame.chartMDifferentiable e).mfderiv hy

/-- The actual local chart's normalized first normal vector in the SAME
original tangent fibre; output-swap and zero-section transport are explicit. -/
def nativeChartNormalVector {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
    {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
    {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
    (A : AnnularOverlap F T e N center r coordRadius right) (u : Circle) :
    TangentSpace JFour (d (annularCirclePoint A u).val) :=
  tangentTransport (T.zero _ (A.annulus_base (annularCirclePoint A u).property))
    ((actualChartDifferential e (F.H ((annularCirclePoint A u).val,0))
      (A.image_chart ⟨(annularCirclePoint A u).property,mem_ball_self A.normalRadius_pos⟩)).symm
      ((outputNormalization right).symm (0,1)))

/-- A concrete local inverse-normal loop, its ENTIRE-foot nonzero extension,
actual native quotient value, argument lift, and DERIVED zero integer. -/
structure FootLoopCertificate {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
    {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
    {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
    (A : AnnularOverlap F T e N center r coordRadius right)
    (D : AnnularNormalTransition center A)
    (E : FullFootNormalData F e N center r coordRadius right) where
  agreement : ∀ z : sourceAnnulus center r A.width, ∀ hz : z.val∈E.room.base,
    E.normal ⟨z.val,hz⟩=D.normal z
  loop : C(Circle,Punctured)
  loop_value : ∀ u,(loop u).val=(D.normal (annularCirclePoint A u)).symm 1
  extension : C(closedBall center r,Punctured)
  extension_value : ∀ z,(extension z).val=(E.normal ⟨z.val,E.room.foot_inside z.property⟩).symm 1
  boundary_value : ∀ u, ∀ hz : (annularCirclePoint A u).val∈closedBall center r,
    extension ⟨(annularCirclePoint A u).val,hz⟩=loop u
  native_quotient : ∀ u, ∃ (L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d (annularCirclePoint A u).val))
    (hTan : ∀ a : ℂ,L (a,0)=mfderiv IPlane JFour d (annularCirclePoint A u).val a),
    mfderiv (IPlane.prod IPlane) JFour F.H ((annularCirclePoint A u).val,0)=L.toContinuousLinearMap ∧
    (∀ w : ℂ,L (0,w)=frameColumn (fun i => F.frame i (annularCirclePoint A u).val) w) ∧
    trueNormalQuotientEquiv
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d (annularCirclePoint A u).val)
      (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from L) hTan
      (Submodule.Quotient.mk (nativeChartNormalVector A u))=(loop u).val
  nullhomotopic : loop.Nullhomotopic
  winding : IntegerLoopData loop
  winding_zero : winding.value=0

def fullFootNormalTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X) (A B : Set ℂ) (x y : ℂ) (q : X) (P : IsolatedMixedPlumbing f g A B x y q)
    (S : Set ℂ) (right : Bool)
    (F : FullDiskNormalFamily (if right then g else f) S),
    closedBall (if right then y else x) P.plumbing.radius⊆S →
    Nonempty (FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood
      (if right then y else x) P.plumbing.radius P.plumbing.normalForm.radius right)

def footLoopCertificateTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S R : Set ℂ) (U : Set X)
    (F : FullDiskNormalFamily d S) (T : SubcoreTube F R U)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (N : Set X) (center : ℂ) (r coordRadius : ℝ) (right : Bool)
    (A : AnnularOverlap F T e N center r coordRadius right)
    (D : AnnularNormalTransition center A),NativeNormalComparison A D →
    ∀ E : FullFootNormalData F e N center r coordRadius right,Nonempty (FootLoopCertificate A D E)

end Poincare4D.ActualOriginalPlumbingNormalLoop
#print axioms Poincare4D.ActualOriginalPlumbingNormalLoop.fullFootNormalTarget
#print axioms Poincare4D.ActualOriginalPlumbingNormalLoop.footLoopCertificateTarget
