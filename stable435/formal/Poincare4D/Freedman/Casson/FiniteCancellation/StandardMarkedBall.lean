import Poincare4D.ClosedCrossBall

/-! An explicit standard two-handle/ball pair.  The radial homeomorphism
retains the entire attaching solid torus, including its normal boundary. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonStandardHandle
open Set Metric Topology
open StandardKirbyReference FiniteOuterTorusTwist
open DifferentialGeometry.Topology

abbrev Disk := closedBall (0:ℂ) 1
abbrev Ball := closedBall (0:E4) 1

def bidiskCross : Disk×Disk ≃ₜ KinkyPlumbing.closedCrossSet 1 1 :=
  (Homeomorph.Set.prod (closedBall (0:ℂ) 1) (closedBall (0:ℂ) 1)).symm.trans
    (Homeomorph.setCongr (by
      ext p
      simp [KinkyPlumbing.closedCrossSet,KinkyPlumbing.closedTube]))

def markedBall : Disk×Disk ≃ₜ Ball :=
  bidiskCross.trans (ClosedCrossBall.homeomorph zero_lt_one le_rfl)

theorem markedBall_apply (p : Disk×Disk) :
    (markedBall p:E4)=
      (max ‖(p.1:ℂ)‖ ‖(p.2:ℂ)‖/‖realCoordinates ((p.1:ℂ),(p.2:ℂ))‖) •
        realCoordinates ((p.1:ℂ),(p.2:ℂ)) := by
  change ClosedCrossBall.radialMap 1 1 ((p.1:ℂ),(p.2:ℂ))=_
  simp [ClosedCrossBall.radialMap,ClosedCrossBall.crossGauge]

theorem norm_markedBall (p : Disk×Disk) :
    ‖(markedBall p:E4)‖=max ‖(p.1:ℂ)‖ ‖(p.2:ℂ)‖ := by
  have h:=ClosedCrossBall.homeomorph_norm zero_lt_one (le_refl (1:ℝ)) (bidiskCross p)
  change ‖(markedBall p:E4)‖=ClosedCrossBall.crossGauge 1 1 ((p.1:ℂ),(p.2:ℂ)) at h
  simpa [ClosedCrossBall.crossGauge] using h

def canonicalRadius : ℝ := Real.sqrt (1/2)

theorem canonicalRadius_pos : 0<canonicalRadius := by
  exact Real.sqrt_pos.mpr (by norm_num)

theorem canonicalRadius_sq : canonicalRadius^2=1/2 :=
  Real.sq_sqrt (by norm_num)

theorem canonicalRadius_lt_one : canonicalRadius<1 := by
  have h:=canonicalRadius_sq
  have hp:=canonicalRadius_pos
  nlinarith

def tubeInBall {r:ℝ} (hr:0<r) (hr1:r<1)
    (p:loopCircle×closedBall (0:ℂ) r) : Ball :=
  ⟨sphereHomeomorph (tube r hr hr1 p),
    sphere_subset_closedBall (sphereHomeomorph (tube r hr hr1 p)).property⟩

/-- The independent standard sphere tube is its full normal-radius region. -/
theorem mem_range_tube_iff {r:ℝ} (hr:0<r) (hr1:r<1) (p:Sphere) :
    p∈range (tube r hr hr1) ↔ ‖p.val.2‖≤r := by
  constructor
  · rintro ⟨q,rfl⟩
    exact mem_closedBall_zero_iff.mp q.2.property
  · intro hp
    have hb:p.val.2∈ball (0:ℂ) 1:=mem_ball_zero_iff.mpr (hp.trans_lt hr1)
    have hs:=p.property
    change ‖p.val.1‖^2+‖p.val.2‖^2=1 at hs
    have hn:‖p.val.1‖=height p.val.2 := by
      have h:=height_sq hb
      have hpos:=height_pos hb
      nlinarith [norm_nonneg p.val.1]
    have hn0:p.val.1≠0:=norm_pos_iff.mp (hn.symm ▸ height_pos hb)
    let θ:=FramingInvariant.phase p.val.1 hn0
    refine ⟨(phaseCoordinate.symm θ,⟨p.val.2,mem_closedBall_zero_iff.mpr hp⟩),?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change (height p.val.2:ℂ)*(phaseCoordinate (phaseCoordinate.symm θ):ℂ)=p.val.1
      rw [phaseCoordinate.apply_symm_apply,←hn]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn0))
    · rfl

theorem markedBall_symm_tube_first
    (p:loopCircle×closedBall (0:ℂ) canonicalRadius) :
    ((markedBall.symm (tubeInBall canonicalRadius_pos canonicalRadius_lt_one p)).1:ℂ)=
      (phaseCoordinate p.1:ℂ) := by
  have hw:=mem_closedBall_zero_iff.mp p.2.property
  have hb:(p.2:ℂ)∈ball (0:ℂ) 1:=mem_ball_zero_iff.mpr (hw.trans_lt canonicalRadius_lt_one)
  have hh:=height_pos hb
  have hs:=height_sq hb
  have hr:=canonicalRadius_sq
  have hle:‖(p.2:ℂ)‖≤height p.2 := by
    nlinarith [norm_nonneg (p.2:ℂ),canonicalRadius_pos]
  change (ClosedCrossBall.radialInverse 1 1
    (realCoordinates (((height p.2:ℂ)*(phaseCoordinate p.1:ℂ)),(p.2:ℂ)))).1=_
  rw [ClosedCrossBall.radialInverse,Homeomorph.symm_apply_apply]
  have hn:‖realCoordinates (((height p.2:ℂ)*(phaseCoordinate p.1:ℂ)),(p.2:ℂ))‖=1 :=
    mem_sphere_zero_iff_norm.mp (sphereHomeomorph (tube _ canonicalRadius_pos canonicalRadius_lt_one p)).property
  rw [hn]
  simp only [ClosedCrossBall.crossGauge,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hh,Circle.norm_coe,mul_one,div_one,max_eq_left hle,min_self,
    Prod.smul_fst,Complex.real_smul]
  rw [Complex.ofReal_div,Complex.ofReal_one]
  field_simp [Complex.ofReal_ne_zero.mpr hh.ne']

/-- The complete normal parameter of the inverse is retained, including
the outer normal circle. -/
theorem markedBall_symm_tube_second
    (p:loopCircle×closedBall (0:ℂ) canonicalRadius) :
    ((markedBall.symm (tubeInBall canonicalRadius_pos canonicalRadius_lt_one p)).2:ℂ)=
      (height p.2)⁻¹ • (p.2:ℂ) := by
  have hw:=mem_closedBall_zero_iff.mp p.2.property
  have hb:(p.2:ℂ)∈ball (0:ℂ) 1:=mem_ball_zero_iff.mpr (hw.trans_lt canonicalRadius_lt_one)
  have hh:=height_pos hb
  have hs:=height_sq hb
  have hr:=canonicalRadius_sq
  have hle:‖(p.2:ℂ)‖≤height p.2 := by
    nlinarith [norm_nonneg (p.2:ℂ),canonicalRadius_pos]
  change (ClosedCrossBall.radialInverse 1 1
    (realCoordinates (((height p.2:ℂ)*(phaseCoordinate p.1:ℂ)),(p.2:ℂ)))).2=_
  rw [ClosedCrossBall.radialInverse,Homeomorph.symm_apply_apply]
  have hn:‖realCoordinates (((height p.2:ℂ)*(phaseCoordinate p.1:ℂ)),(p.2:ℂ))‖=1 :=
    mem_sphere_zero_iff_norm.mp (sphereHomeomorph (tube _ canonicalRadius_pos canonicalRadius_lt_one p)).property
  rw [hn]
  simp only [ClosedCrossBall.crossGauge,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hh,Circle.norm_coe,mul_one,div_one,max_eq_left hle,min_self,
    Prod.smul_snd,one_div]

/-- Every point of the entire lateral face lands in the standard solid torus. -/
theorem markedBall_face_mem_tube (q:Disk×Disk) (hq:‖(q.1:ℂ)‖=1) :
    markedBall q∈range (tubeInBall canonicalRadius_pos canonicalRadius_lt_one) := by
  have hw:=mem_closedBall_zero_iff.mp q.2.property
  have hn:‖(markedBall q:E4)‖=1 := by
    rw [norm_markedBall,hq,max_eq_left hw]
  let s:sphere (0:E4) 1:=⟨markedBall q,mem_sphere_zero_iff_norm.mpr hn⟩
  let p:Sphere:=sphereHomeomorph.symm s
  let z:E4:=realCoordinates ((q.1:ℂ),(q.2:ℂ))
  have hzn:‖z‖^2=1+‖(q.2:ℂ)‖^2 := by
    rw [norm_realCoordinates_sq,hq,one_pow]
  have hz:0<‖z‖ := by nlinarith [norm_nonneg z,sq_nonneg ‖(q.2:ℂ)‖]
  have hp2:p.val.2=‖z‖⁻¹ • (q.2:ℂ) := by
    change (realCoordinates.symm (markedBall q:E4)).2=_
    rw [markedBall_apply,hq,max_eq_left hw]
    change (realCoordinates.symm ((1/‖z‖) • realCoordinates ((q.1:ℂ),(q.2:ℂ)))).2=_
    rw [←ClosedCrossBall.coordinates_smul,Homeomorph.symm_apply_apply,one_div]
    rfl
  have hb:‖p.val.2‖≤canonicalRadius := by
    rw [hp2,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),inv_mul_eq_div]
    apply (div_le_iff₀ hz).mpr
    have hs:(canonicalRadius*‖z‖)^2≥‖(q.2:ℂ)‖^2 := by
      rw [mul_pow,canonicalRadius_sq,hzn]
      nlinarith [norm_nonneg (q.2:ℂ)]
    have hp:0≤canonicalRadius*‖z‖:=(mul_pos canonicalRadius_pos hz).le
    nlinarith [norm_nonneg (q.2:ℂ)]
  obtain ⟨a,ha⟩:=(mem_range_tube_iff canonicalRadius_pos canonicalRadius_lt_one p).mpr hb
  refine ⟨a,?_⟩
  apply Subtype.ext
  change (sphereHomeomorph (tube _ canonicalRadius_pos canonicalRadius_lt_one a):E4)=_
  rw [ha]
  exact congrArg Subtype.val (sphereHomeomorph.apply_symm_apply s)

/-- The actual attaching map of the standard product two-handle. -/
def standardAttaching (p:loopCircle×Disk) : Disk×Disk :=
  (⟨phaseCoordinate p.1,by simp⟩,p.2)

theorem mem_range_standardAttaching (q:Disk×Disk) :
    q∈range standardAttaching ↔ ‖(q.1:ℂ)‖=1 := by
  constructor
  · rintro ⟨p,rfl⟩
    exact Circle.norm_coe _
  · intro hq
    let θ:Circle:=⟨q.1,mem_sphere_zero_iff_norm.mpr hq⟩
    refine ⟨(phaseCoordinate.symm θ,q.2),?_⟩
    unfold standardAttaching
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun c:Circle=>(c:ℂ)) (phaseCoordinate.apply_symm_apply θ)
    · rfl

/-- A genuine standard pair identification: the WHOLE product-handle
attaching region maps onto the WHOLE independent standard sphere tube. -/
theorem markedBall_attaching_image :
    markedBall '' range standardAttaching =
      range (tubeInBall canonicalRadius_pos canonicalRadius_lt_one) := by
  apply Subset.antisymm
  · rintro y ⟨q,hq,rfl⟩
    exact markedBall_face_mem_tube q ((mem_range_standardAttaching q).mp hq)
  · rintro y ⟨a,rfl⟩
    refine ⟨markedBall.symm (tubeInBall canonicalRadius_pos canonicalRadius_lt_one a),?_,
      markedBall.apply_symm_apply _⟩
    rw [mem_range_standardAttaching,markedBall_symm_tube_first]
    exact Circle.norm_coe _

end Poincare4D.CassonStandardHandle
