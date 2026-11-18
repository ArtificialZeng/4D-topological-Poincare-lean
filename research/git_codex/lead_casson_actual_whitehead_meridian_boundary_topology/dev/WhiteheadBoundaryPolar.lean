import WhiteheadBoundaryCylinder
import DifferentialGeometry.Topology.PlanarJordan.AmbientExtension

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Metric Real Topology
open ActualSignedRamifiedDesignBridge (Parameters)

abbrev PuncturedComplex := ↑(({0} : Set ℂ)ᶜ)
abbrev PuncturedPlane := ↑(({0} : Set Schoenflies.Plane)ᶜ)

private def normDirection (z : PuncturedComplex) : Circle :=
  ⟨(‖z.val‖⁻¹ : ℝ) • z.val,mem_sphere_zero_iff_norm.mpr (by
    have hp : 0 < ‖z.val‖ := norm_pos_iff.mpr z.property
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])⟩

private theorem continuous_normDirection : Continuous normDirection := by
  apply Continuous.subtype_mk
  have hv : Continuous (fun x : PuncturedComplex => (x : ℂ)) := continuous_subtype_val
  exact ((continuous_norm.comp hv).inv₀
    (fun z => norm_ne_zero_iff.mpr z.property)).smul hv

def complexPolar : Cylinder ≃ₜ PuncturedComplex where
  toFun q := ⟨(exp q.1) • (edgeCircle q.2).val,
    smul_ne_zero (exp_ne_zero _) (by
      have hz := mem_sphere_zero_iff_norm.mp (edgeCircle q.2).property
      exact norm_ne_zero_iff.mp (by rw [hz]; norm_num))⟩
  invFun z := (log ‖z.val‖,edgeCircle.symm (normDirection z))
  left_inv q := by
    have hn : ‖(exp q.1) • (edgeCircle q.2).val‖ = exp q.1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),
        mem_sphere_zero_iff_norm.mp (edgeCircle q.2).property,mul_one]
    refine Prod.ext ?_ ?_
    · change log ‖(exp q.1) • (edgeCircle q.2).val‖ = q.1
      rw [hn,log_exp]
    · apply edgeCircle.injective
      rw [edgeCircle.apply_symm_apply]
      apply Subtype.ext
      change (‖(exp q.1) • (edgeCircle q.2).val‖⁻¹ : ℝ) •
        ((exp q.1) • (edgeCircle q.2).val) = _
      rw [hn,smul_smul,inv_mul_cancel₀ (exp_ne_zero _),one_smul]
  right_inv z := by
    apply Subtype.ext
    have hz : 0 < ‖z.val‖ := norm_pos_iff.mpr z.property
    change exp (log ‖z.val‖) • (edgeCircle (edgeCircle.symm (normDirection z))).val = z.val
    rw [edgeCircle.apply_symm_apply,exp_log hz]
    change ‖z.val‖ • ((‖z.val‖⁻¹ : ℝ) • z.val) = z.val
    rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul]
  continuous_toFun :=
    ((continuous_exp.comp continuous_fst).smul
      (continuous_subtype_val.comp (edgeCircle.continuous.comp continuous_snd))).subtype_mk _
  continuous_invFun := by
    have hlog : Continuous (fun z : PuncturedComplex => log ‖z.val‖) :=
      Real.continuousOn_log.comp_continuous (continuous_norm.comp continuous_subtype_val)
        (fun z => norm_ne_zero_iff.mpr z.property)
    exact hlog.prodMk (edgeCircle.symm.continuous.comp continuous_normDirection)

private def planeLinear : ℂ ≃ₗᵢ[ℝ] Schoenflies.Plane := Complex.orthonormalBasisOneI.repr

def planePolar : Cylinder ≃ₜ PuncturedPlane :=
  complexPolar.trans (planeLinear.toHomeomorph.subtype (fun z => by
    simp only [mem_compl_iff,mem_singleton_iff]
    constructor
    · intro h hz
      exact h (planeLinear.injective (hz.trans planeLinear.map_zero.symm))
    · intro h hz
      exact h (hz ▸ planeLinear.map_zero)))

def deckFactor (n : ℤ) : ℝ := exp ((n : ℝ) * (2 * π))

theorem deckFactor_pos (n : ℤ) : 0 < deckFactor n := exp_pos _

theorem planePolar_shift (n : ℤ) (q : Cylinder) :
    (planePolar (cylinderShift n q)).val = deckFactor n • (planePolar q).val := by
  change planeLinear (exp (q.1 + (n : ℝ) * (2 * π)) • (edgeCircle q.2).val) =
    deckFactor n • planeLinear (exp q.1 • (edgeCircle q.2).val)
  rw [← planeLinear.map_smul, smul_smul, deckFactor, exp_add, mul_comm (exp q.1)]

variable {d : C(Disk, Parameters)} {c : BoundaryBicollar d} (a : EdgeCollarLift c)

def planarCollar (x : DiskEdge × CollarTime) : Schoenflies.Plane :=
  (planePolar (a.lift x)).val

theorem planarCollar_isOpenEmbedding : IsOpenEmbedding (planarCollar a) :=
  ((isOpen_compl_singleton (x := (0 : Schoenflies.Plane))).isOpenEmbedding_subtypeVal.comp
    planePolar.isOpenEmbedding).comp (liftedEdgeCollar_isOpenEmbedding a)

def planarCentre (z : DiskEdge) : Schoenflies.Plane := planarCollar a (z,middle)

theorem planarCentre_embedding : IsEmbedding (planarCentre a) :=
  (planarCollar_isOpenEmbedding a).isEmbedding.comp (isEmbedding_prodMkLeft middle)

def planarCurve : Set Schoenflies.Plane := range (planarCentre a)

theorem centre_isJordan : Schoenflies.IsJordanCurve (planarCurve a) := by
  let : Fact (0 < 2 * π) := ⟨by positivity⟩
  let e : Real.Angle ≃ₜ DiskEdge := AddCircle.homeomorphCircle'.trans edgeCircle.symm
  have h := DifferentialGeometry.Topology.PlanarJordan.isJordanCurve_range_of_isEmbedding_addCircle
    (by positivity : 2 * π ≠ 0) ((planarCentre_embedding a).comp e.isEmbedding)
  rwa [range_comp,e.surjective.range_eq,image_univ] at h

def planeProjection : C(PuncturedPlane, outerBoundary) :=
  ⟨fun x => cylinderProjection (planePolar.symm x),
    cylinderProjection.continuous.comp planePolar.symm.continuous⟩

theorem planeProjection_collar (q : DiskEdge × CollarTime) :
    planeProjection ⟨planarCollar a q,(planePolar (a.lift q)).property⟩ = edgeCollar c q := by
  exact (congrArg cylinderProjection (planePolar.symm_apply_apply (a.lift q))).trans (a.projects q)

theorem planeProjection_centre (z : DiskEdge) :
    planeProjection ⟨planarCentre a z,(planePolar (liftedCentre a z)).property⟩ = boundaryMap c z :=
  (planeProjection_collar a (z,middle)).trans (edgeCollar_center c z)

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
