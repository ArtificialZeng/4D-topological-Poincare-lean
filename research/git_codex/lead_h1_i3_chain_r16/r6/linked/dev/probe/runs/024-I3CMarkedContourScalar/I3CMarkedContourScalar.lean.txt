import I3CUpperLevelExtension
import I3CExchangeState

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3AttachingCircle I3AttachingAnnulus
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
variable {X : Set (W U)} {N : NeatFrontier U X} {s : Side} {f : Disk 2 → W U}

private abbrev diskCoord := Complex.orthonormalBasisOneI.repr

def longitudeHomeomorph : unitInterval ≃ₜ unitInterval :=
  let e : unitInterval ≃ unitInterval := Equiv.ofBijective longitude
    ⟨longitude_strictMono.injective,longitude_surjective⟩
  Continuous.homeoOfEquivCompactToT2 (f := e) (show Continuous e from longitude_continuous)

/-- The literal upper edge in the smooth read's own time coordinate. -/
def actualUpperEdge (t : unitInterval) : Disk 2 :=
  diskCoord (upperSemicircle (longitudeHomeomorph.symm t)).val

theorem actualUpperEdge_embedded : IsEmbedding actualUpperEdge := by
  have hc : Continuous actualUpperEdge :=
     diskCoord.continuous.comp (continuous_subtype_val.comp
      (upperSemicircle.continuous.comp longitudeHomeomorph.symm.continuous))
  apply (hc.isClosedEmbedding ?_).isEmbedding
  intro t u h
  apply longitudeHomeomorph.symm.injective
  apply Subtype.ext
  have he := congrArg Complex.re (diskCoord.injective h)
  rw [upperSemicircle_coe,upperSemicircle_coe] at he
  change 2*(longitudeHomeomorph.symm t).val-1 = 2*(longitudeHomeomorph.symm u).val-1 at he
  linarith

theorem actualUpperEdge_circle (t : unitInterval) : actualUpperEdge t ∈ cutCircle := by
  rw [mem_sphere_zero_iff_norm]
  have h := mem_range_self (longitudeHomeomorph.symm t) (f := upperSemicircle)
  have hh := range_upperSemicircle.subset h
  exact (diskCoord.norm_map _).trans hh.1

theorem actualUpperEdge_read (M : ExchangeBoundaryMark N s f) (t : unitInterval) :
    f (actualUpperEdge t) = M.upper t.val := by
  have ht : longitude (longitudeHomeomorph.symm t) = t :=
    longitudeHomeomorph.apply_symm_apply t
  exact (M.upper_exact _).trans (congrArg (fun u : unitInterval => M.upper u.val) ht)

theorem contour_on_upper_edge (M : ExchangeBoundaryMark N s f) {z : Disk 2}
    (hz : z ∈ diskFrontierPreimage N f) (hS : z ∈ cutCircle) :
    ∃ t : unitInterval, actualUpperEdge t = z ∧ t ≠ 0 ∧ t ≠ 1 := by
  let w := diskCoord.symm z
  have hwZ : diskCoord w = z := diskCoord.apply_symm_apply _
  have hwN : ‖w‖ = 1 := (diskCoord.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp hS)
  let x : ClosedDisk := ⟨w,mem_closedBall_zero_iff.mpr hwN.le⟩
  have him : 0 < w.im := by
    by_contra! hn
    obtain ⟨t,ht⟩ := show x ∈ range lowerSemicircle from range_lowerSemicircle.symm ▸ ⟨hwN,hn⟩
    have he := congrArg (fun x : ClosedDisk => diskCoord x.val) ht
    exact (M.lower_strict t).ne' ((congrArg (N.ρ ∘ f) (he.trans hwZ)).trans hz.2)
  obtain ⟨u,hu⟩ := show x ∈ range upperSemicircle from range_upperSemicircle.symm ▸ ⟨hwN,him.le⟩
  let t := longitude u
  have ht : longitudeHomeomorph.symm t = u := longitudeHomeomorph.symm_apply_apply u
  refine ⟨t,by rw [actualUpperEdge,ht]; exact (congrArg (fun z : ClosedDisk => diskCoord z.val) hu).trans hwZ,?_,?_⟩
  · intro e
    have hU : u = 0 := longitude_strictMono.injective (e.trans longitude_zero.symm)
    have hIm := congrArg (fun z : ClosedDisk => z.val.im) hu
    rw [hU] at hIm
    exact him.ne' (by norm_num [upperSemicircle_coe,x] at hIm ⊢; exact hIm.symm)
  · intro e
    have hU : u = 1 := longitude_strictMono.injective (e.trans longitude_one.symm)
    have hIm := congrArg (fun z : ClosedDisk => z.val.im) hu
    rw [hU] at hIm
    exact him.ne' (by norm_num [upperSemicircle_coe,x] at hIm ⊢; exact hIm.symm)

private def θ (t : ℝ) : ℝ := -Real.cos (Real.pi*t)
private def γ (t : ℝ) : Disk 2 := diskCoord (upperPolar (0,θ t))

private theorem theta_inside {t : ℝ} (ht : t ∈ Ioo 0 1) : θ t ∈ Ioo (-1) 1 := by
  have h : Real.pi*t ∈ Ioo 0 Real.pi := ⟨mul_pos Real.pi_pos ht.1,
    mul_lt_of_lt_one_right Real.pi_pos ht.2⟩
  have h0 := Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ (Ioo_subset_Icc_self h) h.1
  have h1 := Real.strictAntiOn_cos (Ioo_subset_Icc_self h) ⟨Real.pi_pos.le,le_rfl⟩ h.2
  constructor
  · simpa [θ] using neg_lt_neg h0
  · simpa [θ] using neg_lt_neg h1

private theorem gamma_edge {t : ℝ} (ht : t ∈ Ioo 0 1) :
    γ t = actualUpperEdge ⟨t,Ioo_subset_Icc_self ht⟩ := by
  let u : unitInterval := ⟨(θ t+1)/2,⟨by linarith [(theta_inside ht).1],by linarith [(theta_inside ht).2]⟩⟩
  have hEq : 2*u.val-1 = θ t := by dsimp [u]; ring
  have hL : longitudeHomeomorph u = (⟨t,Ioo_subset_Icc_self ht⟩ : unitInterval) := by
    apply Subtype.ext
    change Real.arccos (1-2*u.val)/Real.pi = t
    rw [show 1-2*u.val = Real.cos (Real.pi*t) by unfold θ at hEq; linarith [hEq],
      Real.arccos_cos (mul_nonneg Real.pi_pos.le ht.1.le)
        (by simpa using mul_le_mul_of_nonneg_left ht.2.le Real.pi_pos.le)]
    field_simp
  have hInv : longitudeHomeomorph.symm (⟨t,Ioo_subset_Icc_self ht⟩ : unitInterval) = u :=
    hL ▸ longitudeHomeomorph.symm_apply_apply u
  rw [actualUpperEdge,hInv]
  change diskCoord (upperPolar (0,θ t)) = diskCoord (upperSemicircle u).val
  rw [upperSemicircle_coe,hEq]
  simp [upperPolar,upperUnit]

theorem actual_contour_tangential_derivative (M : ExchangeBoundaryMark N s f)
    (hf : ContDiffOn ℝ ∞ (N.ρ ∘ f) cutDisk) {z : Disk 2}
    (hz : ‖z‖ = 1) (hLevel : (N.ρ ∘ f) z = N.c) :
    ∃ v, inner ℝ z v = 0 ∧ fderivWithin ℝ (N.ρ ∘ f) cutDisk z v ≠ 0 := by
  have hS := mem_sphere_zero_iff_norm.mpr hz
  obtain ⟨t,ht,h0,h1⟩ := contour_on_upper_edge M ⟨sphere_subset_closedBall hS,hLevel⟩ hS
  have htI : t.val ∈ Ioo 0 1 := ⟨lt_of_le_of_ne t.property.1
    (fun h => h0 (Subtype.ext h.symm)),lt_of_le_of_ne t.property.2 (fun h => h1 (Subtype.ext h))⟩
  have hzγ : γ t.val = z := (gamma_edge htI).trans ht
  have hG : ContDiffOn ℝ ∞ γ (Ioo 0 1) := by
    have hAng : ContDiff ℝ ∞ θ := (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg
    have hP : ContDiff ℝ ∞ (fun r : ℝ => ((0:ℝ),θ r)) := contDiff_const.prodMk hAng
    exact diskCoord.toContinuousLinearMap.contDiff.comp_contDiffOn
      (upperPolar_contDiffOn.comp hP.contDiffOn (fun _ h => ⟨by norm_num,theta_inside h⟩))
  have hDer := ((hG.contDiffAt (isOpen_Ioo.mem_nhds htI)).differentiableAt (by simp)).hasDerivAt
  let v := deriv γ t.val
  have hDisk : MapsTo γ (Ioo 0 1) cutDisk := fun r hr =>
    sphere_subset_closedBall (gamma_edge hr ▸ actualUpperEdge_circle ⟨r,Ioo_subset_Icc_self hr⟩)
  have hAmbient := (hf z (mem_closedBall_zero_iff.mpr hz.le)).differentiableWithinAt (by simp)
  have h' : HasFDerivWithinAt (N.ρ ∘ f) (fderivWithin ℝ (N.ρ ∘ f) cutDisk z)
      cutDisk (γ t.val) := hzγ.symm ▸ hAmbient.hasFDerivWithinAt
  have hComp := (h'.comp_hasDerivWithinAt t.val hDer.hasDerivWithinAt hDisk).hasDerivAt
    (isOpen_Ioo.mem_nhds htI)
  have heq : (N.ρ ∘ f) ∘ γ =ᶠ[𝓝 t.val] N.ρ ∘ M.upper := by
    filter_upwards [isOpen_Ioo.mem_nhds htI] with r hr
    exact congrArg (N.ρ ∘ f) (gamma_edge hr) |>.trans
      (congrArg N.ρ (actualUpperEdge_read M ⟨r,Ioo_subset_Icc_self hr⟩))
  have hDerNZ := M.upper_regular t.val t.property
    ((congrArg N.ρ (actualUpperEdge_read M t)).symm.trans (ht ▸ hLevel))
  have hNorm := (hasStrictFDerivAt_norm_sq (γ t.val)).hasFDerivAt.comp_hasDerivAt _ hDer
  have hConst : (fun q : Disk 2 => ‖q‖^2) ∘ γ =ᶠ[𝓝 t.val] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds htI] with r hr
    have hh := mem_sphere_zero_iff_norm.mp (actualUpperEdge_circle ⟨r,Ioo_subset_Icc_self hr⟩)
    change ‖γ r‖^2 = 1
    rw [gamma_edge hr,hh]
    norm_num
  have hNorm' := (hNorm.congr_of_eventuallyEq hConst.symm).deriv
  have hZero : 2 * inner ℝ z v = 0 := by
    simpa [v,hzγ,innerSL_apply_apply,smul_eq_mul] using hNorm'.symm
  exact ⟨v,(mul_eq_zero.mp hZero).resolve_left (by norm_num),
    fun h => hDerNZ ((hComp.congr_of_eventuallyEq heq.symm).deriv.trans h)⟩

end Poincare4D.H1.Handle.I3C
