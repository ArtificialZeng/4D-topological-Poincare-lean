import PrescribedQuotientTarget
import Mathlib.Topology.Constructions
import LocalDiffeomorphRoom

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedOpenQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing
open ActualPrescribedGlobalCollisionNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}


open ActualPrescribedQuotientNextSpec ActualPrescribedGlobalCollisions ActualEmbeddedNormalNeighborhood
set_option linter.style.haveILetI false

/-- The actual prescribed map is a local diffeomorphism at each original zero point. -/
theorem native_zero_local_diffeomorph (Tn : PrescribedThickening d S O u)
    (hi : ∀ z∈S,JFour.IsInteriorPoint (d z)) (z : ℂ) (hz : z∈S) :
    IsLocalDiffeomorphAt (IPlane.prod IPlane) JFour ∞ Tn.H (z,0) := by
  have hp : (z,(0:ℂ))∈Tn.omega ×ˢ ball (0:ℂ) Tn.radius := ⟨Tn.contains hz,mem_ball_self Tn.radius_pos⟩
  let D : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv (IPlane.prod IPlane) JFour Tn.H (z,0)
  have hD : Injective D := Tn.rank (z,0) hp
  have hdim : Module.finrank ℝ Ambient=Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [Ambient,Module.finrank_prod]
  let L : Ambient ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (D.toLinearMap.linearEquivOfInjective hD hdim).toContinuousLinearEquiv
  have hL : mfderiv (IPlane.prod IPlane) JFour Tn.H (z,0)=L.toContinuousLinearMap := by
    ext v
    rfl
  have hint : JFour.IsInteriorPoint (Tn.H (z,0)) := by
    rw [Tn.zero z (Tn.contains hz)]
    exact hi z hz
  obtain ⟨C,hpC,hEq,_⟩ := native_local_inverse Tn.H _
    (Tn.omega_open.prod isOpen_ball) Tn.smooth (z,0) hp hint L hL
  exact ⟨C,hpC,hEq⟩

/-- Shrink the actual open collision product through the open local-diffeomorphism
locus. This changes only the domain of the supplied H. -/
theorem product_local_diffeomorph_room (Tn : PrescribedThickening d S O u)
    (hi : ∀ z∈S,JFour.IsInteriorPoint (d z)) (hS : IsCompact S)
    (Ω₀ : Set ℂ) (hΩ₀ : IsOpen Ω₀) (hSΩ₀ : S⊆Ω₀) (r₀ : ℝ) (hr₀ : 0<r₀) :
    ∃ Ω:Set ℂ,IsOpen Ω ∧ S⊆Ω ∧ Ω⊆Ω₀ ∧
      ∃ r:ℝ,0<r ∧ r<r₀ ∧ OpenParameters Ω r⊆OpenParameters Ω₀ r₀ ∧
        IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ Tn.H (OpenParameters Ω r) := by
  let D : Set Ambient := {p | IsLocalDiffeomorphAt (IPlane.prod IPlane) JFour ∞ Tn.H p}
  let V := OpenParameters Ω₀ r₀ ∩ D
  have hV : IsOpen V := (hΩ₀.prod isOpen_ball).inter (isOpen_local_diffeomorph_room Tn.H)
  obtain ⟨Ω,hΩ,hSΩ,a,ha,hprod⟩ := compact_source_normal_radius S hS V hV
    (fun z hz=>⟨⟨hSΩ₀ hz,mem_ball_self hr₀⟩,native_zero_local_diffeomorph Tn hi z hz⟩)
  let r := min a (r₀/2)
  have hr : 0<r := lt_min ha (half_pos hr₀)
  have hrr : r<r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  have hsub : OpenParameters Ω r⊆V :=
    (Set.prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _))).trans hprod
  have hΩsub : Ω⊆Ω₀ := by
    intro z hz
    exact (hsub (show (z,(0:ℂ))∈OpenParameters Ω r from ⟨hz,mem_ball_self hr⟩)).1.1
  exact ⟨Ω,hΩ,hSΩ,hΩsub,r,hr,hrr,(fun _ hp=>(hsub hp).1),fun p=>(hsub p.property).2⟩

end Poincare4D.ActualPrescribedOpenQuotient
