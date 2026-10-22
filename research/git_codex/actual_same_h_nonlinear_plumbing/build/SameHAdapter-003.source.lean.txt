import PrescribedPlumbingTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSameHNonlinearPlumbing
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPrescribedThickeningNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}

open ActualPrescribedPlumbingNextSpec ActualEmbeddedNormalNeighborhood
set_option linter.style.haveILetI false

/-- Rank of the original disk follows from the actual SAME-H zero jet and
full-rank thickening. No new normal frame or disk is chosen. -/
theorem prescribed_source_rank (Tn : PrescribedThickening d S O u) {z : ℂ}
    (hz : z∈Tn.omega) : Injective (mfderiv IPlane JFour d z) := by
  intro a b hab
  have he : mfderiv (IPlane.prod IPlane) JFour Tn.H (z,0) (a,0)=
      mfderiv (IPlane.prod IPlane) JFour Tn.H (z,0) (b,0) := by
    rw [Tn.jet z hz,Tn.jet z hz]
    simpa using hab
  exact congrArg Prod.fst (Tn.rank (z,0) ⟨hz,mem_ball_self Tn.radius_pos⟩ he)

/-- GIVEN-H interface only: H and both columns are definitionally the original
prescribed values. Restriction is confined to the original source interior. -/
def prescribedFreeImmersion
    (hi : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (hu : ContMDiffOn IPlane JFour.tangent ∞ (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d S O u) : FreeImmersion d (interior S) where
  Omega := interior S
  open_Omega := isOpen_interior
  source_sub := subset_rfl
  source_rank := fun z hz=>prescribed_source_rank Tn (Tn.contains (interior_subset hz))
  source_interior := fun z hz=>hi z (interior_subset hz)
  v := ![u,Tn.second]
  frame_smooth := by
    intro j
    fin_cases j
    · exact hu.mono (fun _ hz=>Tn.subset (Tn.contains (interior_subset hz)))
    · exact Tn.second_smooth.mono (fun _ hz=>Tn.contains (interior_subset hz))
  rho := Tn.radius
  rho_pos := Tn.radius_pos
  H := Tn.H
  smooth := Tn.smooth.mono (prod_mono (fun _ hz=>Tn.contains (interior_subset hz)) subset_rfl)
  zero := fun z hz=>Tn.zero z (Tn.contains (interior_subset hz))
  jets := by
    intro z hz
    have hz' := Tn.contains (interior_subset hz)
    obtain ⟨b,hb0,hb1⟩ := Tn.normal_basis z hz'
    have hb : ∀ j, b j=(Submodule.Quotient.mk (![u,Tn.second] j z) : DiskNormalQuotient d z) := by
      intro j
      fin_cases j
      · exact hb0
      · exact hb1
    obtain ⟨L,hLa,hLw⟩ := native_normal_block d z (prescribed_source_rank Tn hz')
      (fun j=>![u,Tn.second] j z) b hb
    refine ⟨b,hb,L,?_,hLa,hLw⟩
    change (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour Tn.H (z,0))=L.toContinuousLinearMap
    apply ContinuousLinearMap.ext
    intro p
    have hp : p=(p.1,0)+(0,p.2) := by simp
    have hLp : L p=mfderiv IPlane JFour d z p.1+p.2.re • u z+p.2.im • Tn.second z := by
      calc
        L p=L ((p.1,0)+(0,p.2)) := congrArg L hp
        _=L (p.1,0)+L (0,p.2) := map_add L _ _
        _=_ := by
          rw [hLa,hLw,frameColumn_re_im]
          change _+(_+_)=_
          exact (add_assoc _ _ _).symm
    exact (Tn.jet z hz' p.1 p.2).trans hLp.symm

  rank := fun p hp=>Tn.rank p ⟨Tn.contains (interior_subset hp.1),hp.2⟩

@[simp] theorem prescribedFreeImmersion_H (hi hu) (Tn : PrescribedThickening d S O u) :
    (prescribedFreeImmersion hi hu Tn).H=Tn.H := rfl

@[simp] theorem prescribedFreeImmersion_columns (hi hu) (Tn : PrescribedThickening d S O u) :
    (prescribedFreeImmersion hi hu Tn).v=![u,Tn.second] := rfl

end Poincare4D.ActualSameHNonlinearPlumbing
