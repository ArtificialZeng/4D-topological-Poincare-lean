import OriginalCellCrossForget
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFootProductIsotopy
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualNativeNormalLinearization
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}

def kNormal (k : ℂ × ℂ → ℂ × ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((fderiv ℝ k (z,0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
def kShear (k : ℂ × ℂ → ℂ × ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((fderiv ℝ k (z,0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
def gaugeTime (t : ℝ) : ℝ := Real.smoothTransition (2*t)
def nonlinearTime (t : ℝ) : ℝ := Real.smoothTransition (2*t-1)
def radialSource (c : ℂ) (t : ℝ) (z : ℂ) : ℂ := c+gaugeTime t • (z-c)
def kJetPath (k : ℂ × ℂ → ℂ × ℂ) (c : ℂ) (q : ℝ × (ℂ × ℂ)) : ℂ × ℂ :=
  (q.2.1+gaugeTime q.1 • (kShear k q.2.1 q.2.2),kNormal k (radialSource c q.1 q.2.1) q.2.2)
def kIsotopy (k : ℂ × ℂ → ℂ × ℂ) (c : ℂ) (q : ℝ × (ℂ × ℂ)) : ℂ × ℂ :=
  (1-nonlinearTime q.1) • kJetPath k c q + nonlinearTime q.1 • k q.2

/-- Actual zero jet of SAME K, with a genuinely expanded source ball supplied,
not convexity of the arbitrary pre-existing base. -/
structure KZeroJetData (E : FullFootNormalData F e N center r coordRadius right)
    (K : FootProductReparam E) where
  normal_formula : ∀ z (hz : z∈K.base) w,kNormal K.K z w=
    (E.normal ⟨z,K.base_subset hz⟩).symm (centerNormal E w)
  center_normal : kNormal K.K center=ContinuousLinearMap.id ℝ ℂ
  horizontal : ∀ z∈K.base,∀ a : ℂ,fderiv ℝ K.K (z,0) (a,0)=(a,0)
  invertible : ∀ z∈K.base,(fderiv ℝ K.K (z,0)).IsInvertible
  normal_smooth : ContDiffOn ℝ ∞ (kNormal K.K) K.base
  shear_smooth : ContDiffOn ℝ ∞ (kShear K.K) K.base
  expanded : ℝ
  expanded_gt : r<expanded
  expanded_in : ball center expanded⊆K.base
  radial_in : ∀ t z,z∈ball center expanded → radialSource center t z∈ball center expanded

/-- ONE all-time full-foot room, literal native family, exact endpoints and
all-time actual product embeddings; original E/K/maps remain parameters. -/
structure FootProductIsotopy (E : FullFootNormalData F e N center r coordRadius right)
    (K : FootProductReparam E) (V : Set (ℂ × ℂ)) where
  base : Set ℂ
  base_open : IsOpen base
  foot_inside : closedBall center r⊆base
  base_old : base⊆K.base
  radius : ℝ
  radius_pos : 0<radius
  radius_lt : radius<K.radius
  time : Set ℝ
  time_open : IsOpen time
  time_contains : Icc (0:ℝ) 1⊆time
  joint_smooth : ContDiffOn ℝ ∞ (kIsotopy K.K center) (time ×ˢ (base ×ˢ ball (0:ℂ) radius))
  zero : ∀ t∈time,∀ z∈base,kIsotopy K.K center (t,(z,0))=(z,0)
  start : ∀ p∈base ×ˢ ball (0:ℂ) radius,kIsotopy K.K center (0,p)=p
  finish : ∀ p∈base ×ˢ ball (0:ℂ) radius,kIsotopy K.K center (1,p)=K.K p
  horizontal : ∀ t∈time,∀ z∈base,∀ a : ℂ,
    fderiv ℝ (fun p => kIsotopy K.K center (t,p)) (z,0) (a,0)=(a,0)
  invertible : ∀ t∈time,∀ p∈base ×ˢ ball (0:ℂ) radius,
    (fderiv ℝ (fun p => kIsotopy K.K center (t,p)) p).IsInvertible
  open_embedding : ∀ t∈time,IsOpenEmbedding
    (fun p : base ×ˢ ball (0:ℂ) radius => kIsotopy K.K center (t,p.val))
  image_in : ∀ t∈time,MapsTo (fun p => kIsotopy K.K center (t,p))
    (base ×ˢ ball (0:ℂ) radius) V
  old_domain : ∀ t∈time,MapsTo (fun p => kIsotopy K.K center (t,p))
    (base ×ˢ ball (0:ℂ) radius) (footDomain E)
  physical_embedding : ∀ t∈time,IsOpenEmbedding
    (fun p : base ×ˢ ball (0:ℂ) radius => F.H (kIsotopy K.K center (t,p.val)))
  physical_zero : ∀ t∈time,∀ z∈base,F.H (kIsotopy K.K center (t,(z,0)))=d z

def kZeroJetTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (F : FullDiskNormalFamily d S)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (N : Set X)
    (center : ℂ) (r coordRadius : ℝ) (right : Bool)
    (E : FullFootNormalData F e N center r coordRadius right) (K : FootProductReparam E),
    Nonempty (KZeroJetData E K)

def footProductIsotopyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (F : FullDiskNormalFamily d S)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (N : Set X)
    (center : ℂ) (r coordRadius : ℝ) (right : Bool)
    (E : FullFootNormalData F e N center r coordRadius right) (K : FootProductReparam E)
    (V : Set (ℂ × ℂ)),IsOpen V → (fun z : ℂ => (z,(0:ℂ))) '' closedBall center r⊆V →
    Nonempty (FootProductIsotopy E K V)

end Poincare4D.ActualFootProductIsotopy
#print axioms Poincare4D.ActualFootProductIsotopy.kZeroJetTarget
#print axioms Poincare4D.ActualFootProductIsotopy.footProductIsotopyTarget
