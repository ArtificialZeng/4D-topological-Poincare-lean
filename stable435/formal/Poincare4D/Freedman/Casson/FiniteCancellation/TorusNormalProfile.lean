import Poincare4D.Freedman.Casson.FiniteCancellation.TorusWholeChart
import Mathlib.Topology.Order.IntermediateValue

/-! Whole closed normal-disk profile of the actual corrected outer torus.
The ambient map is the proved whole-cell straightening followed by a fixed
coordinate permutation; no product-neighborhood extension is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.CassonTorusProfile
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CassonTorusCell CassonNormalCell CassonDiskExtension CassonNormalProduct
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorFiniteSpanningDisk
open Round7FiniteOuterDiskRead Round7PageChartFromCoordinates
open FiniteOuterTorusTwist

private def reorder : StandardKirbyReference.E4 ≃ₜ StandardKirbyReference.E4 where
  toFun x := WithLp.toLp 2 ![x 1,x 2,x 0,x 3]
  invFun x := WithLp.toLp 2 ![x 2,x 0,x 1,x 3]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _:Fin 4=>ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> exact PiLp.continuous_apply 2 _ _
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (fun _:Fin 4=>ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> exact PiLp.continuous_apply 2 _ _

private theorem norm_reorder (x : StandardKirbyReference.E4) : ‖reorder x‖=‖x‖ := by
  have h : ‖reorder x‖^2=‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp [reorder,Fin.sum_univ_succ]
    ring
  nlinarith [norm_nonneg (reorder x),norm_nonneg x]

private def sphereReorder : S3 ≃ₜ S3 where
  toFun x := ⟨reorder x,by rw [mem_sphere_zero_iff_norm,norm_reorder];exact mem_sphere_zero_iff_norm.mp x.property⟩
  invFun x := ⟨reorder.symm x,by
    rw [mem_sphere_zero_iff_norm]
    have h:=norm_reorder (reorder.symm (x:StandardKirbyReference.E4))
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm.trans (mem_sphere_zero_iff_norm.mp x.property)⟩
  left_inv x := by apply Subtype.ext;exact reorder.symm_apply_apply x.val
  right_inv x := by apply Subtype.ext;exact reorder.apply_symm_apply x.val
  continuous_toFun := by
    apply Continuous.subtype_mk (reorder.continuous.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk (reorder.symm.continuous.comp continuous_subtype_val)

private theorem reordered_lower (x : Disk 3) :
    (StandardKirbyReference.sphereHomeomorph.symm (sphereReorder (lowerHemisphere 2 x))).val=
      ((CocoreBall.linearCoordinates.symm (x:E3)).2,
        (⟨(CocoreBall.linearCoordinates.symm (x:E3)).1,-diskHeight x⟩:Plane)) := by
  apply Prod.ext <;> apply Complex.ext <;> rfl

private theorem plane_inverse_formula {r : ℝ} (hr : 0<r) (c : Plane) :
    (OpenPartialHomeomorph.univBall (0:Plane) r).symm c=
      (Real.sqrt (1-‖r⁻¹ • c‖^2))⁻¹ • (r⁻¹ • c) := by
  rw [OpenPartialHomeomorph.univBall,dite_eq_left hr]
  change (Real.sqrt (1-‖r⁻¹ • (c-0)‖^2))⁻¹ • (r⁻¹ • (c-0))=_
  rw [sub_zero]

private theorem plane_inverse_rotation {r : ℝ} (hr : 0<r) (c : Plane) (q : Circle) :
    (OpenPartialHomeomorph.univBall (0:Plane) r).symm (c*(q:Plane))=
      (OpenPartialHomeomorph.univBall (0:Plane) r).symm c*(q:Plane) := by
  rw [plane_inverse_formula hr,plane_inverse_formula hr]
  have hn : ‖r⁻¹ • (c*(q:Plane))‖=‖r⁻¹ • c‖ := by
    rw [norm_smul,norm_mul,Circle.norm_coe,mul_one,norm_smul]
  rw [hn]
  simp only [Complex.real_smul]
  ring

private def longitudinalRadius (R : ℝ) (c : Plane) : ℝ :=
  (R⁻¹ • (OpenPartialHomeomorph.univBall (0:Plane) expandedRadius).symm
    ((1-c.re/4:ℝ):Plane)).re

private def transverseTime (τ R : ℝ) (c : Plane) : ℝ :=
  R⁻¹ * (OpenPartialHomeomorph.univBall (0:ℝ) τ).symm c.im

private def rawProfile (τ R : ℝ) (c : Plane) : Plane :=
  ⟨transverseTime τ R c,-Real.sqrt (1-(transverseTime τ R c)^2-(longitudinalRadius R c)^2)⟩

private theorem plane_inverse_real (R a : ℝ) :
    R⁻¹ • (OpenPartialHomeomorph.univBall (0:Plane) expandedRadius).symm (a:Plane)=
      ((R⁻¹ • (OpenPartialHomeomorph.univBall (0:Plane) expandedRadius).symm (a:Plane)).re:ℝ) := by
  apply Complex.ext
  · rfl
  · rw [plane_inverse_formula (by norm_num [expandedRadius])]
    simp [Complex.real_smul]

private theorem outer_phase (p : FiniteKinkPorts.OuterTorus 1) :
    ((FiniteSingleCancellation.outerCoordinates p).1:Plane)=
      (3:Plane)*(phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1):Plane) := by
  have h:=FiniteOuterCoordinates.circleCoordinate_symm_coe 1 (FiniteOuterCoordinates.circleCoordinate 1 p.1)
  rw [Homeomorph.symm_apply_apply] at h
  rw [FiniteSingleCancellation.outerCoordinates_base,h]
  norm_num [FiniteKinkPorts.outerRadius,Complex.real_smul,phaseCoordinate]
  ring

private theorem linearCoordinates_smul (a : ℝ) (p : ℝ × Plane) :
    a • CocoreBall.linearCoordinates p=CocoreBall.linearCoordinates (a*p.1,a • p.2) := by
  exact (CocoreBall.coordinatesLinearMap.map_smul a p).symm

private theorem cell_read (τ R : ℝ) (p : FiniteKinkPorts.OuterTorus 1) (c : Plane) :
    CocoreBall.linearCoordinates.symm
      (torusCellCoordinates τ R (FiniteSingleCancellation.outerCoordinates p).1 c)=
      (transverseTime τ R c,
        (longitudinalRadius R c:Plane)*(phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1):Plane)) := by
  have hraw : ((1-c.re/4)/3:ℝ) • ((FiniteSingleCancellation.outerCoordinates p).1:Plane)=
      ((1-c.re/4:ℝ):Plane)*(phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1):Plane) := by
    rw [outer_phase]
    simp only [Complex.real_smul]
    push_cast
    ring
  simp only [torusCellCoordinates,normalBoxInverse,torusRawCoordinates,Homeomorph.symm_apply_apply]
  rw [linearCoordinates_smul,Homeomorph.symm_apply_apply]
  apply Prod.ext
  · rfl
  · change R⁻¹ • (OpenPartialHomeomorph.univBall (0:Plane) expandedRadius).symm
        (((1-c.re/4)/3:ℝ) • ((FiniteSingleCancellation.outerCoordinates p).1:Plane))=_
    rw [hraw,plane_inverse_rotation (by norm_num [expandedRadius])]
    rw [show R⁻¹ • ((OpenPartialHomeomorph.univBall (0:Plane) expandedRadius).symm
      ((1-c.re/4:ℝ):Plane)*(phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1):Plane))=
      (R⁻¹ • (OpenPartialHomeomorph.univBall (0:Plane) expandedRadius).symm
      ((1-c.re/4:ℝ):Plane))*(phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1):Plane) by simp [Complex.real_smul,mul_assoc]]
    rw [plane_inverse_real]
    rfl


private theorem cell_norm (τ R : ℝ) (p : FiniteKinkPorts.OuterTorus 1) (c : Plane) :
    ‖torusCellCoordinates τ R (FiniteSingleCancellation.outerCoordinates p).1 c‖^2=
      (transverseTime τ R c)^2+(longitudinalRadius R c)^2 := by
  have he := CocoreBall.linearCoordinates.symm_apply_eq.mp (cell_read τ R p c)
  rw [he,CocoreBall.norm_linearCoordinates_sq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Circle.norm_coe,mul_one,sq_abs]

private theorem reordered_cell (τ R : ℝ) (p : FiniteKinkPorts.OuterTorus 1) (c : Plane)
    (hb : ‖torusCellCoordinates τ R (FiniteSingleCancellation.outerCoordinates p).1 c‖≤1) :
    (StandardKirbyReference.sphereHomeomorph.symm
      (sphereReorder (lowerHemisphere 2 ⟨torusCellCoordinates τ R
        (FiniteSingleCancellation.outerCoordinates p).1 c,mem_closedBall_zero_iff.mpr hb⟩))).val=
      ((longitudinalRadius R c:Plane)*(phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1):Plane),
        rawProfile τ R c) := by
  rw [reordered_lower,cell_read]
  apply Prod.ext
  · rfl
  · apply Complex.ext
    · rfl
    · change -Real.sqrt (1-‖torusCellCoordinates τ R
        (FiniteSingleCancellation.outerCoordinates p).1 c‖^2)=_
      rw [cell_norm]
      congr 2
      ring

private abbrev NormalDisk := closedBall (0:Plane) normalRadius
private def zeroNormal : NormalDisk := ⟨0,by norm_num [normalRadius]⟩
private def longitude (q : Circle) : sphere (0:Plane) (FiniteKinkPorts.outerRadius 1) :=
  (FiniteOuterCoordinates.circleCoordinate 1).symm (phaseCoordinate.symm q)
private theorem phase_longitude (q : Circle) :
    phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 (longitude q))=q := by
  simp [longitude]

private theorem profile_of_read
    (F : C(FiniteKinkPorts.OuterTorus 1,StandardKirbyReference.Sphere))
    (hF : Function.Injective F) (ρraw : NormalDisk→ℝ) (Qraw : NormalDisk→Plane)
    (hread : ∀p : FiniteKinkPorts.OuterTorus 1,(F p).val=
      ((ρraw p.2:Plane)*(phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1):Plane),Qraw p.2))
    (hpositive : 0<ρraw zeroNormal) :
    ∃Q : C(NormalDisk,Plane),Function.Injective Q ∧ (∀w,‖Q w‖<1) ∧
      ∀p : FiniteKinkPorts.OuterTorus 1,(F p).val=
        ((StandardKirbyReference.height (Q p.2):Plane)*
          (phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1):Plane),Q p.2) := by
  let point (q : Circle) (w : NormalDisk) : FiniteKinkPorts.OuterTorus 1 := (longitude q,w)
  have hpcont (q : Circle) : Continuous (point q) := continuous_const.prodMk continuous_id
  let ρ (w : NormalDisk) : ℝ := ((F (point 1 w)).val.1).re
  let Q : C(NormalDisk,Plane) :=
    ⟨fun w=>(F (point 1 w)).val.2,
      continuous_snd.comp (continuous_subtype_val.comp (F.continuous.comp (hpcont 1)))⟩
  have hρcont : Continuous ρ :=
    Complex.continuous_re.comp (continuous_fst.comp
      (continuous_subtype_val.comp (F.continuous.comp (hpcont 1))))
  have hρeq (w : NormalDisk) : ρ w=ρraw w := by
    dsimp [ρ]
    rw [hread]
    simp [point,phase_longitude]
  have hQeq (w : NormalDisk) : Q w=Qraw w := by
    change (F (point 1 w)).val.2=Qraw w
    rw [hread]
  have hslice (w : NormalDisk) : (F (point 1 w)).val=((ρ w:Plane),Q w) := by
    rw [hread,←hρeq,←hQeq]
    simp [point,phase_longitude]
  have hρne (w : NormalDisk) : ρ w≠0 := by
    intro hw
    let qm : Circle := -(1:Circle)
    have hneq : (1:Circle)≠qm := by
      intro h
      have hh:=congrArg (fun q : Circle=>(q:Plane).re) h
      norm_num [qm] at hh
    apply hneq
    have he : F (point 1 w)=F (point qm w) := by
      apply Subtype.ext
      rw [hread,hread,←hρeq,hw]
      simp [point]
    have hh:=congrArg (fun p : FiniteKinkPorts.OuterTorus 1=>
      phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1)) (hF he)
    simpa only [point,phase_longitude] using hh
  let : PreconnectedSpace NormalDisk := isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall (0:Plane) normalRadius).isPreconnected
  have hρpos (w : NormalDisk) : 0<ρ w := by
    by_contra hn
    have h0 : 0<ρ zeroNormal := by rw [hρeq];exact hpositive
    have hmem : (0:ℝ)∈range ρ := (isPreconnected_range hρcont).Icc_subset
      (mem_range_self w) (mem_range_self zeroNormal) ⟨le_of_not_gt hn,h0.le⟩
    obtain ⟨v,hv⟩:=hmem
    exact hρne v hv
  have hsq (w : NormalDisk) : (ρ w)^2+‖Q w‖^2=1 := by
    have hh:=(F (point 1 w)).property
    change ‖(F (point 1 w)).val.1‖^2+‖(F (point 1 w)).val.2‖^2=1 at hh
    rw [hslice] at hh
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hh
  have hnorm (w : NormalDisk) : ‖Q w‖<1 := by
    have hr:=sq_pos_of_pos (hρpos w)
    nlinarith [hsq w,norm_nonneg (Q w)]
  have hheight (w : NormalDisk) : StandardKirbyReference.height (Q w)=ρ w := by
    unfold StandardKirbyReference.height
    rw [show 1-‖Q w‖^2=(ρ w)^2 by linarith [hsq w]]
    exact Real.sqrt_sq (hρpos w).le
  refine ⟨Q,?_,hnorm,?_⟩
  · intro w v hwv
    apply congrArg Prod.snd (hF (a₁:=point 1 w) (a₂:=point 1 v) ?_)
    apply Subtype.ext
    rw [hslice,hslice,←hheight w,←hheight v,hwv]
  · intro p
    rw [hread,←hρeq p.2,←hQeq p.2,←hheight p.2]

private theorem longitudinalRadius_zero_pos (R : ℝ) (hR : 0<R) :
    0<longitudinalRadius R 0 := by
  unfold longitudinalRadius
  rw [plane_inverse_formula (by norm_num [expandedRadius])]
  simp only [Complex.zero_re,zero_div,sub_zero]
  have hs : 0<Real.sqrt (1-‖expandedRadius⁻¹ • (1:Plane)‖^2) := by
    apply Real.sqrt_pos.mpr
    norm_num [norm_smul,expandedRadius]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,mul_one]
  apply mul_pos (inv_pos.mpr hR)
  apply mul_pos
  · exact inv_pos.mpr hs
  · norm_num [expandedRadius]

/-- The original finite corrected marking with its full closed normal disk. -/
def actualCorrectedPoint (sign : Fin 1→Bool) : C(FiniteKinkPorts.OuterTorus 1,S3) :=
  ⟨fun p=>finiteOuter sign (FiniteSingleCancellation.outerCoordinates
    (FiniteCorrectedOuterMark.markingTwist sign p)),
    (finiteOuter sign).continuous.comp (FiniteSingleCancellation.outerCoordinates.continuous.comp
      (FiniteCorrectedOuterMark.markingTwist sign).continuous)⟩

/-- A same-sphere homeomorphism reads the ENTIRE original corrected torus in
standard product coordinates. The embedded normal profile need not be centered. -/
theorem exists_actual_torus_profile (sign : Fin 1→Bool) :
    ∃G : S3≃ₜS3, ∃Q : C(closedBall (0:Plane) normalRadius,Plane),
      Function.Injective Q ∧ (∀w,‖Q w‖<1) ∧
      ∀p : FiniteKinkPorts.OuterTorus 1,
        (StandardKirbyReference.sphereHomeomorph.symm
          (G (actualCorrectedPoint sign p))).val=
          ((StandardKirbyReference.height (Q p.2):Plane)*
            (phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1):Plane),Q p.2) := by
  obtain ⟨τ,R,_hτ,hR,C,_hCi,hC0,hbound,G,hG⟩:=
    exists_actual_whole_torus_in_cell sign
  let G' : S3≃ₜS3:=G.trans sphereReorder
  let F : C(FiniteKinkPorts.OuterTorus 1,StandardKirbyReference.Sphere):=
    ⟨fun p=>StandardKirbyReference.sphereHomeomorph.symm (G' (actualCorrectedPoint sign p)),
      StandardKirbyReference.sphereHomeomorph.symm.continuous.comp
        (G'.continuous.comp (actualCorrectedPoint sign).continuous)⟩
  have hFi : Function.Injective F := by
    exact StandardKirbyReference.sphereHomeomorph.symm.injective.comp
      (G'.injective.comp ((isEmbedding_finiteOuter sign).injective.comp
        (FiniteSingleCancellation.outerCoordinates.injective.comp
          (FiniteCorrectedOuterMark.markingTwist sign).injective)))
  have hread (p : FiniteKinkPorts.OuterTorus 1) : (F p).val=
      ((longitudinalRadius R (C p.2):Plane)*
        (phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1):Plane),
        rawProfile τ R (C p.2)) := by
    change (StandardKirbyReference.sphereHomeomorph.symm
      (sphereReorder (G (finiteOuter sign (FiniteSingleCancellation.outerCoordinates
        (FiniteCorrectedOuterMark.markingTwist sign p)))))).val=_
    rw [hG]
    exact reordered_cell τ R p (C p.2) (hbound p).le
  have hp : 0<longitudinalRadius R (C zeroNormal) := by
    change 0<longitudinalRadius R (C ⟨0,by norm_num [normalRadius]⟩)
    rw [hC0]
    exact longitudinalRadius_zero_pos R hR
  obtain ⟨Q,hQi,hQn,hformula⟩:=profile_of_read F hFi
    (fun w=>longitudinalRadius R (C w)) (fun w=>rawProfile τ R (C w)) hread hp
  exact ⟨G',Q,hQi,hQn,hformula⟩

end Poincare4D.CassonTorusProfile
