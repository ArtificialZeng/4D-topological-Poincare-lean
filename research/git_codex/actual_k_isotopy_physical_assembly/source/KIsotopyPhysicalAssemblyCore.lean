import KIsotopyPhysicalAssemblyTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualKIsotopyPhysicalAssembly
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualFootProductIsotopy ActualUniformZeroFamilyRoom
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}

lemma actual_expanded_foot_contains (E : FullFootNormalData F e N center r coordRadius right)
    (K : FootProductReparam E) (J : KZeroJetData E K) :
    closedBall center r ⊆ ball center J.expanded := by
  intro z hz
  exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt J.expanded_gt)

lemma actual_physical_caller_open (E : FullFootNormalData F e N center r coordRadius right)
    (V : Set (ℂ × ℂ)) (hV : IsOpen V) : IsOpen (V ∩ footDomain E) :=
  hV.inter (footDomain_open E)

lemma actual_zero_foot_in_physical_caller (E : FullFootNormalData F e N center r coordRadius right)
    (V : Set (ℂ × ℂ))
    (hV : (fun z : ℂ => (z,(0:ℂ))) '' closedBall center r ⊆ V) :
    (fun z : ℂ => (z,(0:ℂ))) '' closedBall center r ⊆ V ∩ footDomain E := by
  rintro p ⟨z,hz,rfl⟩
  exact ⟨hV ⟨z,hz,rfl⟩,E.room.foot_inside hz,mem_ball_self E.room.normalRadius_pos⟩

/-- The actual old WHOLE foot tube embedding composes with the produced native
embedding. No physical embedding or residual-tube success is an input. -/
lemma actual_uniform_physical_embedding
    (E : FullFootNormalData F e N center r coordRadius right)
    (K : FootProductReparam E) (J : KZeroJetData E K) (V : Set (ℂ × ℂ))
    (R : UniformZeroFamilyRoom (kIsotopy K.K center) (ball center J.expanded) K.radius
      (closedBall center r) (V ∩ footDomain E))
    (t : ℝ) (ht : t ∈ R.time) :
    IsOpenEmbedding (fun p : R.base ×ˢ ball (0:ℂ) R.radius =>
      F.H (kIsotopy K.K center (t,p.val))) := by
  let f : (R.base ×ˢ ball (0:ℂ) R.radius) →
      (E.room.footTube.base ×ˢ ball (0:ℂ) E.room.footTube.radius) := fun p =>
    ⟨kIsotopy K.K center (t,p.val),E.room.product_in_tube (R.image_in t ht p.property).2⟩
  have hopen : IsOpen (E.room.footTube.base ×ˢ ball (0:ℂ) E.room.footTube.radius) :=
    E.room.footTube.base_open.prod isOpen_ball
  have hf : IsOpenEmbedding f :=
    IsOpenEmbedding.of_comp f hopen.isOpenEmbedding_subtypeVal (R.open_embedding t ht)
  exact E.room.footTube.open_embedding.comp hf

lemma actual_uniform_physical_zero
    (E : FullFootNormalData F e N center r coordRadius right)
    (K : FootProductReparam E) (J : KZeroJetData E K) (V : Set (ℂ × ℂ))
    (R : UniformZeroFamilyRoom (kIsotopy K.K center) (ball center J.expanded) K.radius
      (closedBall center r) (V ∩ footDomain E))
    (t : ℝ) (ht : t ∈ R.time) (z : ℂ) (hz : z ∈ R.base) :
    F.H (kIsotopy K.K center (t,(z,0))) = d z := by
  rw [R.zero t ht z hz]
  exact E.room.footTube.zero z (E.room.base_tube (K.base_subset (J.expanded_in (R.base_old hz))))

/-- Assemble every field of the exact frozen FootProductIsotopy from ONE actual
uniform product/time room and explicitly supplied literal native K properties. -/
theorem kIsotopyPhysicalAssemblyTarget_holds : kIsotopyPhysicalAssemblyTarget := by
  intro X _ _ _ _ d S F e N center r coordRadius right E K J V hV hFoot
    hSmooth hZero hInv hHorizontal hStart hFinish
  obtain ⟨R⟩ := uniformZeroFamilyRoomTarget_holds (kIsotopy K.K center)
    (ball center J.expanded) K.radius (closedBall center r) (V ∩ footDomain E)
    isOpen_ball K.radius_pos hSmooth hZero hInv (isCompact_closedBall center r)
    (actual_expanded_foot_contains E K J) (actual_physical_caller_open E V hV)
    (actual_zero_foot_in_physical_caller E V hFoot)
  have hSource : R.base ×ˢ ball (0:ℂ) R.radius ⊆
      ball center J.expanded ×ˢ ball (0:ℂ) K.radius := by
    intro p hp
    exact ⟨R.base_old hp.1,ball_subset_ball R.radius_lt.le hp.2⟩
  exact ⟨{
    base := R.base
    base_open := R.base_open
    foot_inside := R.source_contains
    base_old := fun z hz => J.expanded_in (R.base_old hz)
    radius := R.radius
    radius_pos := R.radius_pos
    radius_lt := R.radius_lt
    time := R.time
    time_open := R.time_open
    time_contains := R.time_contains
    joint_smooth := R.joint_smooth
    zero := R.zero
    start := fun p hp => hStart p (hSource hp)
    finish := fun p hp => hFinish p (hSource hp)
    horizontal := fun t _ z hz a => hHorizontal t z (R.base_old hz) a
    invertible := R.derivative_invertible
    open_embedding := R.open_embedding
    image_in := fun t ht p hp => (R.image_in t ht hp).1
    old_domain := fun t ht p hp => (R.image_in t ht hp).2
    physical_embedding := actual_uniform_physical_embedding E K J V R
    physical_zero := actual_uniform_physical_zero E K J V R
  }⟩

end Poincare4D.ActualKIsotopyPhysicalAssembly
#print axioms Poincare4D.ActualKIsotopyPhysicalAssembly.kIsotopyPhysicalAssemblyTarget_holds
