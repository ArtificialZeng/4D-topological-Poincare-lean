import CapCoordHemisphereTarget
import CompressionHemisphereRankMain
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCapCoordHemisphereIdentification
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualCompressionCapPairing
open ActualCompactDiskSphereCover
open ActualCompressionHemisphereRank

theorem capCoord_lower_surjective :
    ∀ z∈disk,∃ p : CellBoundary 3,p∈lowerCap ∧ CompressionSphere.capCoord p=z := by
  intro z hz
  have hs : 0<Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 3 ^ 2=3 := Real.sq_sqrt (by norm_num)
  have hz1 : ‖z‖≤1 := mem_closedBall_zero_iff.mp hz
  have hw : (Real.sqrt 3/2:ℝ) • z∈closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity)]
    have hn := mul_le_mul_of_nonneg_left hz1 (by positivity : 0≤Real.sqrt 3/2)
    nlinarith
  obtain ⟨p,hp⟩ := sphere_projection_covers_closedBall hw
  have hscale : (2/Real.sqrt 3:ℝ)*(Real.sqrt 3/2)=1 := by field_simp
  have hcap : CompressionSphere.capCoord p=z := by
    change (2/Real.sqrt 3:ℝ) • CompressionSphere.sxy p=z
    rw [hp,smul_smul,hscale,one_smul]
  have hnorm := CompressionSphere.norm_capCoord_sq p
  rw [hcap] at hnorm
  have hzsq : ‖z‖^2≤1 := by nlinarith [norm_nonneg z]
  by_cases hlow : CompressionSphere.sh p≤-(1/2:ℝ)
  · exact ⟨p,hlow,hcap⟩
  · have hhigh : (1/2:ℝ)≤CompressionSphere.sh p := by nlinarith
    refine ⟨capReflect p,?_,?_⟩
    · change CompressionSphere.sh (capReflect p)≤-(1/2:ℝ)
      rw [reflect_height]
      linarith
    · rw [reflect_capCoord]
      exact hcap

theorem sxy_eq_of_capCoord_eq {p q : CellBoundary 3}
    (h : CompressionSphere.capCoord p=CompressionSphere.capCoord q) :
    CompressionSphere.sxy p=CompressionSphere.sxy q := by
  have hs : Real.sqrt 3≠0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hscale : (Real.sqrt 3/2:ℝ)*(2/Real.sqrt 3)=1 := by field_simp
  have he := congrArg (fun z : ℂ=>(Real.sqrt 3/2:ℝ) • z) h
  change (Real.sqrt 3/2:ℝ) • ((2/Real.sqrt 3:ℝ) • CompressionSphere.sxy p)=
    (Real.sqrt 3/2:ℝ) • ((2/Real.sqrt 3:ℝ) • CompressionSphere.sxy q) at he
  simpa only [smul_smul,hscale,one_smul] using he

theorem lower_capCoord_injective :
    Injective (fun p : lowerCap=>CompressionSphere.capCoord p.val) := by
  intro p q he
  have hxy := sxy_eq_of_capCoord_eq he
  have hnp := CompressionSphere.norm_sxy_sq p.val
  have hnq := CompressionSphere.norm_sxy_sq q.val
  rw [hxy] at hnp
  have hsq : CompressionSphere.sh p.val^2=CompressionSphere.sh q.val^2 := by linarith
  have hh : CompressionSphere.sh p.val=CompressionSphere.sh q.val := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · exact h
    · have hp := p.property
      have hq := q.property
      change CompressionSphere.sh p.val≤-(1/2:ℝ) at hp
      change CompressionSphere.sh q.val≤-(1/2:ℝ) at hq
      exfalso
      linarith
  apply Subtype.ext
  apply Subtype.ext
  ext i
  fin_cases i
  · exact congrArg Complex.re hxy
  · exact congrArg Complex.im hxy
  · exact hh

def lowerProjection (p : lowerCap) : disk :=
  ⟨CompressionSphere.capCoord p.val,CompressionSphere.capCoord_mem_low p.val (by
    have hp:=p.property
    change CompressionSphere.sh p.val≤-(1/2:ℝ) at hp
    linarith)⟩

theorem continuous_lowerProjection : Continuous lowerProjection :=
  (CompressionSphere.continuous_capCoord.comp continuous_subtype_val).subtype_mk _

theorem lowerProjection_bijective : Bijective lowerProjection := by
  constructor
  · intro p q he
    exact lower_capCoord_injective (congrArg Subtype.val he)
  · intro z
    obtain ⟨p,hp,hpz⟩ := capCoord_lower_surjective z.val z.property
    exact ⟨⟨p,hp⟩,Subtype.ext hpz⟩

theorem isClosed_lowerCap : IsClosed lowerCap :=
  isClosed_le CompressionSphere.continuous_sh continuous_const

/-- Compactness upgrades the actual restricted coordinate bijection; no
independently selected inverse function or source reparametrization is used. -/
def lowerHomeomorph : lowerCap ≃ₜ disk := by
  let : CompactSpace lowerCap := isCompact_iff_compactSpace.mp isClosed_lowerCap.isCompact
  exact IsHomeomorph.homeomorph lowerProjection
    (isHomeomorph_iff_continuous_bijective.mpr
      ⟨continuous_lowerProjection,lowerProjection_bijective⟩)

def capReflectionHomeomorph : lowerCap ≃ₜ upperCap where
  toFun p:=⟨capReflect p.val,by
    change (1/2:ℝ)≤CompressionSphere.sh (capReflect p.val)
    rw [reflect_height]
    have hp:=p.property
    change CompressionSphere.sh p.val≤-(1/2:ℝ) at hp
    linarith⟩
  invFun p:=⟨capReflect p.val,by
    change CompressionSphere.sh (capReflect p.val)≤-(1/2:ℝ)
    rw [reflect_height]
    have hp:=p.property
    change (1/2:ℝ)≤CompressionSphere.sh p.val at hp
    linarith⟩
  left_inv p:=Subtype.ext (reflect_involutive p.val)
  right_inv p:=Subtype.ext (reflect_involutive p.val)
  continuous_toFun:=(continuous_reflect.comp continuous_subtype_val).subtype_mk (by
    intro p
    change (1/2:ℝ)≤CompressionSphere.sh (capReflect p.val)
    rw [reflect_height]
    have hp:=p.property
    change CompressionSphere.sh p.val≤-(1/2:ℝ) at hp
    linarith)
  continuous_invFun:=(continuous_reflect.comp continuous_subtype_val).subtype_mk (by
    intro p
    change CompressionSphere.sh (capReflect p.val)≤-(1/2:ℝ)
    rw [reflect_height]
    have hp:=p.property
    change (1/2:ℝ)≤CompressionSphere.sh p.val at hp
    linarith)

def upperHomeomorph : upperCap ≃ₜ disk :=
  capReflectionHomeomorph.symm.trans lowerHomeomorph

theorem lowerHomeomorph_forward (p : lowerCap) :
    (lowerHomeomorph p).val=CompressionSphere.capCoord p.val := rfl

theorem upperHomeomorph_forward (p : upperCap) :
    (upperHomeomorph p).val=CompressionSphere.capCoord p.val := by
  change CompressionSphere.capCoord (capReflect p.val)=CompressionSphere.capCoord p.val
  exact reflect_capCoord p.val

theorem lowerHomeomorph_inverse_coordinate (z : disk) :
    CompressionSphere.capCoord (lowerHomeomorph.symm z).val=z.val := by
  rw [←lowerHomeomorph_forward,Homeomorph.apply_symm_apply]

theorem upperHomeomorph_inverse_coordinate (z : disk) :
    CompressionSphere.capCoord (upperHomeomorph.symm z).val=z.val := by
  rw [←upperHomeomorph_forward,Homeomorph.apply_symm_apply]

theorem hemisphere_inverse_reflection (z : disk) :
    capReflect (lowerHomeomorph.symm z).val=(upperHomeomorph.symm z).val := rfl

theorem hemisphere_inverse_strict (z : disk) (hz : z.val∈interior disk) :
    CompressionSphere.sh (lowerHomeomorph.symm z).val < -(1/2:ℝ) ∧
    (1/2:ℝ)<CompressionSphere.sh (upperHomeomorph.symm z).val := by
  have hzball : z.val∈ball (0:ℂ) 1 := by
    simpa only [disk,interior_closedBall (0:ℂ) one_ne_zero] using hz
  have hn : ‖z.val‖<1 := mem_ball_zero_iff.mp hzball
  have hL := CompressionSphere.norm_capCoord_sq (lowerHomeomorph.symm z).val
  have hU := CompressionSphere.norm_capCoord_sq (upperHomeomorph.symm z).val
  rw [lowerHomeomorph_inverse_coordinate] at hL
  rw [upperHomeomorph_inverse_coordinate] at hU
  have hp := (lowerHomeomorph.symm z).property
  have hq := (upperHomeomorph.symm z).property
  change CompressionSphere.sh (lowerHomeomorph.symm z).val≤-(1/2:ℝ) at hp
  change (1/2:ℝ)≤CompressionSphere.sh (upperHomeomorph.symm z).val at hq
  have hnsq : ‖z.val‖^2<1 := by nlinarith [norm_nonneg z.val]
  constructor <;> nlinarith

theorem hemisphere_inverse_native_rank (z : disk) :
    Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (lowerHomeomorph.symm z).val) ∧
    Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (upperHomeomorph.symm z).val) := by
  have hp := (lowerHomeomorph.symm z).property
  have hq := (upperHomeomorph.symm z).property
  change CompressionSphere.sh (lowerHomeomorph.symm z).val≤-(1/2:ℝ) at hp
  change (1/2:ℝ)≤CompressionSphere.sh (upperHomeomorph.symm z).val at hq
  exact ⟨original_capCoord_derivative_injective _ (by linarith),
    original_capCoord_derivative_injective _ (by linarith)⟩

theorem capCoordHemisphereTarget_holds : capCoordHemisphereTarget :=
  ⟨lowerHomeomorph,upperHomeomorph,lowerHomeomorph_forward,upperHomeomorph_forward,
    hemisphere_inverse_reflection,hemisphere_inverse_strict,hemisphere_inverse_native_rank⟩

end Poincare4D.ActualCapCoordHemisphereIdentification
#print axioms Poincare4D.ActualCapCoordHemisphereIdentification.capCoordHemisphereTarget_holds
