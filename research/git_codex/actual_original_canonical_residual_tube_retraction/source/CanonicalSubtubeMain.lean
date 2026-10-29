import CanonicalSubtubeRestrictionCore
import CanonicalProductHomotopyCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalTubeWindows

/-- SAME actual H inverse transfers the literal product homotopy to the WHOLE
physical normalized subtube. Original two-source hole suppliers remain a distinct
obligation; this generic theorem does not conceal them as original assumptions. -/
theorem canonicalSubtubeTarget_holds : canonicalSubtubeTarget := by
  intro X _ _ _ _ d S R U F T outer ι P hR
  have hRT : planarResidual P⊆T.base := by
    intro z hz
    exact T.source_contains ((Set.ext_iff.mp hR z).mpr hz)
  obtain ⟨C⟩ := planarStrongCollarTargetV2_holds outer ι P T.base T.base_open hRT
  obtain ⟨E,hbase,hradius⟩ := canonical_refinement P T hR C
  let D : Set (ℂ × ℂ) := planarCollar P C.delta ×ˢ ball (0:ℂ) (T.radius/2)
  have hdom : D=actualTubeDomain E.tube := by
    unfold actualTubeDomain
    rw [hbase,hradius]
  have hemb : IsOpenEmbedding (fun p : D => F.H p.val) := by
    have h := E.tube.open_embedding
    change IsOpenEmbedding (fun p : actualTubeDomain E.tube => F.H p.val) at h
    rw [←hdom] at h
    exact h
  have hrange : range (fun p : D => F.H p.val)=F.H '' D := by
    apply Subset.antisymm
    · rintro x ⟨p,rfl⟩
      exact ⟨p.val,p.property,rfl⟩
    · rintro x ⟨p,hp,rfl⟩
      exact ⟨⟨p,hp⟩,rfl⟩
  let e : D ≃ₜ (F.H '' D) := hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have hev : ∀ p : D,(e p).val=F.H p.val := fun _ => rfl
  let phi : I × (F.H '' D) → (F.H '' D) := fun p =>
    e (collarProductHomotopy P C (T.radius/2) (p.1,e.symm p.2))
  have hc : Continuous phi := e.continuous.comp ((collar_product_continuous P C (T.radius/2)).comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  have hzero : d '' R⊆F.H '' D := by
    rintro x ⟨z,hz,rfl⟩
    have hza := (Set.ext_iff.mp hR z).mp hz
    have hzb := C.residual_in hza
    exact ⟨(z,0),⟨hzb,mem_ball_self (half_pos T.radius_pos)⟩,T.zero z (C.base_in hzb)⟩
  have hphiZero : ∀ x : F.H '' D,phi (0,x)=x := by
    intro x
    change e (collarProductHomotopy P C (T.radius/2) (0,e.symm x))=x
    rw [collar_product_zero,e.apply_symm_apply]
  have hphiOne : ∀ x : F.H '' D,(phi (1,x)).val∈d '' R := by
    intro x
    change (e (collarProductHomotopy P C (T.radius/2) (1,e.symm x))).val∈d '' R
    rw [hev,collar_product_one]
    let z := C.retract ⟨(e.symm x).val.1,(e.symm x).property.1⟩
    have hz : z.val∈R := (Set.ext_iff.mp hR z.val).mpr z.property
    change F.H (z.val,0)∈d '' R
    rw [T.zero z.val (C.base_in (C.residual_in z.property))]
    exact ⟨z.val,hz,rfl⟩
  have hphiFixed : ∀ (t : I) (x : F.H '' D),x.val∈d '' R → phi (t,x)=x := by
    intro t x hx
    obtain ⟨z,hz,hzx⟩ := hx
    have hza := (Set.ext_iff.mp hR z).mp hz
    have hzb := C.residual_in hza
    let p0 : D := ⟨(z,0),⟨hzb,mem_ball_self (half_pos T.radius_pos)⟩⟩
    have hep : e p0=x := by
      apply Subtype.ext
      exact (hev p0).trans ((T.zero z (C.base_in hzb)).trans hzx)
    have heinv : e.symm x=p0 := by rw [←hep,e.symm_apply_apply]
    change e (collarProductHomotopy P C (T.radius/2) (t,e.symm x))=x
    rw [heinv,collar_product_fixed P C (T.radius/2) t p0 hza rfl]
    exact hep
  have himOld : F.H '' D⊆actualTubeImage T := by
    rw [hdom]
    exact E.image_old
  refine ⟨{
    source_eq := hR
    collar := C
    refinement := E
    base_eq := hbase
    radius_eq := hradius
    coordinates := e
    coordinates_value := hev
    productHomotopy := collarProductHomotopy P C (T.radius/2)
    product_continuous := collar_product_continuous P C (T.radius/2)
    product_formula := fun _ => rfl
    product_zero := collar_product_zero P C (T.radius/2)
    product_one := collar_product_one P C (T.radius/2)
    product_fixed := ?_
    zero_in_image := hzero
    physicalHomotopy := phi
    physical_continuous := hc
    physical_coordinates := ?_
    physical_zero := hphiZero
    physical_one := hphiOne
    physical_fixed := hphiFixed
    whole_image_old := himOld
    whole_image_in := himOld.trans (actual_tube_image_in T)
  }⟩
  · intro t p hz hw
    exact collar_product_fixed P C (T.radius/2) t p ((Set.ext_iff.mp hR p.val.1).mp hz) hw
  · intro t p
    change e (collarProductHomotopy P C (T.radius/2) (t,e.symm (e p)))=
      e (collarProductHomotopy P C (T.radius/2) (t,p))
    rw [e.symm_apply_apply]

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.canonicalSubtubeTarget_holds
