import Poincare4D.Freedman.Casson.FiniteCancellation.ProfileCenterMove
import DifferentialGeometry.Topology.Homeomorph.PlanarGermIsotopy

/-! A supported POST-composition straightens the ACTUAL normal profile
germ. The reflection alternative is a single fixed real-linear map, not a
longitude-dependent twist. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonTorusPair
open Set Metric Filter Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)

def normalReflection (b : Bool) : Plane≃ₗᵢ[ℝ]Plane :=
  if b then Complex.conjLIE else LinearIsometryEquiv.refl ℝ Plane

/-- A genuine compactly supported ambient plane homeomorphism postcomposes
an actual normal profile to identity or conjugation on a true neighborhood.
The support can be confined to ANY prescribed positive-radius ball. -/
theorem exists_supported_post_profile_germ (e : OpenPartialHomeomorph Plane Plane)
    (h0 : (0:Plane)∈e.source) (he0 : e 0=0) {η : ℝ} (hη : 0<η) :
    ∃b : Bool, ∃K : Set Plane, IsCompact K ∧ K⊆ball (0:Plane) η ∧
      ∃B : Plane≃ₜPlane, B 0=0 ∧ EqOn B id Kᶜ ∧
        (fun z=>B (e z))=ᶠ[𝓝 (0:Plane)] normalReflection b := by
  let A := Complex.orthonormalBasisOneI.repr
  let e2 : OpenPartialHomeomorph Schoenflies.Plane Schoenflies.Plane :=
    A.symm.toHomeomorph.toOpenPartialHomeomorph.trans
      (e.trans A.toHomeomorph.toOpenPartialHomeomorph)
  have hs : (0:Schoenflies.Plane)∈e2.source := by simpa [e2] using h0
  have he2 : e2 0=0 := by
    change A (e (A.symm 0))=0
    simp [he0]
  have ht : (0:Schoenflies.Plane)∈e2.symm.source := he2 ▸ e2.map_source hs
  have hi0 : e2.symm 0=0 := by simpa only [he2] using e2.left_inv hs
  obtain ⟨L,hL,K,hK,hKη,H,hH,_hHi,_hH0,hHzero,hfix,hgerm⟩:=
    e2.symm.exists_isotopy_linearizing_germ_in_ball ht hi0 hη
  have hinv0 : (H 1).symm 0=0 := by
    apply (H 1).injective
    rw [(H 1).apply_symm_apply,hHzero]
  have hpost : (fun z=> (H 1).symm (e2 z))=ᶠ[𝓝 (0:Schoenflies.Plane)] L.symm := by
    have hc : ContinuousAt (fun z=>(H 1).symm (e2 z)) 0 :=
      (H 1).symm.continuous.continuousAt.comp (e2.continuousAt hs)
    have hc0 : (H 1).symm (e2 0)=0 := by rw [he2,hinv0]
    have hct : Tendsto (fun z=>(H 1).symm (e2 z)) (𝓝 0) (𝓝 0) := by simpa only [hc0] using hc.tendsto
    filter_upwards [hgerm.comp_tendsto hct,e2.open_source.mem_nhds hs] with z hz hzs
    dsimp only [Function.comp_apply] at hz
    rw [(H 1).apply_symm_apply,e2.left_inv hzs] at hz
    apply L.injective
    rw [L.apply_symm_apply]
    exact hz.symm
  let B : Plane≃ₜPlane := (A.toHomeomorph.trans (H 1).symm).trans A.symm.toHomeomorph
  let Lc : Plane≃ₗᵢ[ℝ]Plane := (A.trans L.symm).trans A.symm
  have hb0 : B 0=0 := by
    change A.symm ((H 1).symm (A 0))=0
    simp only [map_zero,hinv0]
  have hbc : EqOn B id (A.symm '' K)ᶜ := by
    intro z hz
    have hn : A z∉K := fun h=>hz ⟨A z,h,A.symm_apply_apply z⟩
    change A.symm ((H 1).symm (A z))=z
    rw [(hfix 1).2 hn,id_eq,A.symm_apply_apply]
  have hBg : (fun z=>B (e z))=ᶠ[𝓝 (0:Plane)] Lc := by
    have htA : Tendsto A (𝓝 (0:Plane)) (𝓝 (0:Schoenflies.Plane)) := by
      simpa only [ContinuousAt,map_zero] using A.continuous.continuousAt (x:=0)
    filter_upwards [hpost.comp_tendsto htA] with z hz
    have hh:=congrArg A.symm hz
    change A.symm ((H 1).symm (A (e (A.symm (A z)))))=_ at hh
    rw [A.symm_apply_apply] at hh
    exact hh
  have hKi : IsCompact (A.symm '' K) := hK.image A.symm.continuous
  have hKib : A.symm '' K⊆ball (0:Plane) η := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_ball_zero_iff,A.symm.norm_map]
    exact mem_ball_zero_iff.mp (hKη hx)
  rcases hL with hL|hL
  · have he : Lc=normalReflection false := by
      subst L
      apply LinearIsometryEquiv.ext
      intro z
      exact A.symm_apply_apply z
    exact ⟨false,A.symm '' K,hKi,hKib,B,hb0,hbc,he ▸ hBg⟩
  · have he : Lc=normalReflection true := by
      subst L
      apply LinearIsometryEquiv.ext
      intro z
      change A.symm (planarReflection.symm (A z))=star z
      apply A.injective
      rw [A.apply_symm_apply]
      apply planarReflection.injective
      rw [planarReflection.apply_symm_apply]
      change A z=planarReflection (Complex.orthonormalBasisOneI.repr (star z))
      rw [planarReflection_apply_repr]
      simp only [star_star]
      rfl
    exact ⟨true,A.symm '' K,hKi,hKib,B,hb0,hbc,he ▸ hBg⟩

end Poincare4D.CassonTorusPair
