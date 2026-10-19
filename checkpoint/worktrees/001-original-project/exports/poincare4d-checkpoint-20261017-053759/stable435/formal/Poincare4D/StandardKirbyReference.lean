import Poincare4D.PuncturedNormalWinding
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! An independent standard circle and its explicit product neighborhood in
the genuine unit three-sphere.  Constant nonzero normal parallels are proved
nullhomotopic in the actual complement of that circle.  No comparison with
the plumbing generator, and no preferred framing of that generator, is
asserted here. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.StandardKirbyReference

open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology
open FramingInvariant FiniteOuterTorusTwist

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The equation is the Euclidean sphere equation, not the product sup norm. -/
def SphereSet : Set (ℂ × ℂ) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}
abbrev Sphere := SphereSet

def realCoordinates : (ℂ × ℂ) ≃ₜ E4 where
  toFun p := WithLp.toLp 2 ![p.1.re,p.1.im,p.2.re,p.2.im]
  invFun x := (⟨x 0,x 1⟩,⟨x 2,x 3⟩)
  left_inv p := by rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _:Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
  continuous_invFun := by
    have h : Continuous (fun x:E4 => ((x 0:ℂ)+Complex.I*(x 1:ℂ), (x 2:ℂ)+Complex.I*(x 3:ℂ))) := by fun_prop
    convert h using 1
    funext x
    apply Prod.ext <;> apply Complex.ext <;> simp

theorem norm_realCoordinates_sq (p : ℂ × ℂ) :
    ‖realCoordinates p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i:Fin 4, (![p.1.re,p.1.im,p.2.re,p.2.im] i)^2)=_
  simp [Fin.sum_univ_succ,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

def sphereHomeomorph : Sphere ≃ₜ sphere (0:E4) 1 where
  toFun p := ⟨realCoordinates p,by
    rw [mem_sphere_zero_iff_norm]
    have h := norm_realCoordinates_sq (p:ℂ × ℂ)
    rw [p.property] at h
    nlinarith [norm_nonneg (realCoordinates (p:ℂ × ℂ))]⟩
  invFun x := ⟨realCoordinates.symm x,by
    have h := norm_realCoordinates_sq (realCoordinates.symm (x:E4))
    rw [Homeomorph.apply_symm_apply,mem_sphere_zero_iff_norm.mp x.property] at h
    simpa only [SphereSet,mem_ofPred_eq,one_pow] using h.symm⟩
  left_inv p := by apply Subtype.ext; exact realCoordinates.symm_apply_apply p.val
  right_inv x := by apply Subtype.ext; exact realCoordinates.apply_symm_apply x.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact realCoordinates.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact realCoordinates.symm.continuous.comp continuous_subtype_val

def core : C(loopCircle,Sphere) where
  toFun z := ⟨((phaseCoordinate z:ℂ),0),by simp [SphereSet]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp phaseCoordinate.continuous).prodMk continuous_const

theorem isClosedEmbedding_core : IsClosedEmbedding core := by
  apply core.continuous.isClosedEmbedding
  intro x y h
  apply phaseCoordinate.injective
  apply Subtype.ext
  exact congrArg (fun p : Sphere => (p.val.1:ℂ)) h

theorem mem_range_core_iff (p : Sphere) : p ∈ range core ↔ p.val.2 = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    rfl
  · intro h
    have hn : ‖p.val.1‖ = 1 := by
      have hp := p.property
      simp only [SphereSet,mem_ofPred_eq,h,norm_zero,zero_pow (by decide : 2≠0),add_zero] at hp
      nlinarith [norm_nonneg p.val.1]
    let c : Circle := ⟨p.val.1,mem_sphere_zero_iff_norm.mpr hn⟩
    refine ⟨phaseCoordinate.symm c,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun c : Circle => (c:ℂ)) (phaseCoordinate.apply_symm_apply c)
    · exact h.symm

abbrev Complement := {p:Sphere // p∉range core}

theorem second_ne_zero (p : Complement) : p.val.val.2 ≠ 0 := by
  exact fun h => p.property ((mem_range_core_iff p.val).mpr h)

def height (z : ℂ) : ℝ := Real.sqrt (1-‖z‖^2)

theorem height_pos {z:ℂ} (hz:z∈ball 0 1) : 0<height z := by
  have h := mem_ball_zero_iff.mp hz
  unfold height
  apply Real.sqrt_pos.mpr
  nlinarith [norm_nonneg z]

theorem height_sq {z:ℂ} (hz:z∈ball 0 1) : height z ^ 2=1-‖z‖^2 := by
  have h := mem_ball_zero_iff.mp hz
  exact Real.sq_sqrt (by nlinarith [norm_nonneg z])

/-- The complement of the actual standard circle is an open complex disk
times its actual second-coordinate phase circle. -/
def complementCoordinates : Complement ≃ₜ (ball (0:ℂ) 1 × Circle) where
  toFun p := (⟨p.val.val.1,by
    rw [mem_ball_zero_iff]
    have hs := p.val.property
    have hn := norm_pos_iff.mpr (second_ne_zero p)
    change ‖p.val.val.1‖^2+‖p.val.val.2‖^2=1 at hs
    nlinarith [norm_nonneg p.val.val.1]⟩,
    phase p.val.val.2 (second_ne_zero p))
  invFun p := ⟨⟨((p.1:ℂ),(height p.1:ℂ)*(p.2:ℂ)),by
    change ‖(p.1:ℂ)‖^2+‖(height p.1:ℂ)*(p.2:ℂ)‖^2=1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (height_pos p.1.property),
      Circle.norm_coe,mul_one,height_sq p.1.property]
    ring⟩,by
      rw [mem_range_core_iff]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (height_pos p.1.property).ne') p.2.coe_ne_zero⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    have hs := p.val.property
    have hh : height p.val.val.1=‖p.val.val.2‖ := by
      unfold height
      change ‖p.val.val.1‖^2+‖p.val.val.2‖^2=1 at hs
      rw [show 1-‖p.val.val.1‖^2=‖p.val.val.2‖^2 by linarith]
      exact Real.sqrt_sq (norm_nonneg _)
    change (height p.val.val.1:ℂ)*(p.val.val.2/(‖p.val.val.2‖:ℂ))=p.val.val.2
    rw [hh]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (second_ne_zero p)))
  right_inv p := by
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change ((height p.1:ℂ)*(p.2:ℂ))/(‖(height p.1:ℂ)*(p.2:ℂ)‖:ℂ)=(p.2:ℂ)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (height_pos p.1.property),
      Circle.norm_coe,mul_one]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (height_pos p.1.property).ne')
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    · apply Continuous.subtype_mk
      let g : Complement → ℂ := fun p => p.val.val.2
      have hg : Continuous g := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
      exact hg.div (Complex.continuous_ofReal.comp hg.norm)
        (fun p => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (second_ne_zero p)))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    unfold height
    fun_prop

def tube (r:ℝ) (_hr:0<r) (hr1:r<1) :
    C(loopCircle×closedBall (0:ℂ) r,Sphere) where
  toFun p := ⟨((height p.2:ℂ)*(phaseCoordinate p.1:ℂ),(p.2:ℂ)),by
    have hp : (p.2:ℂ)∈ball 0 1 := mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp p.2.property).trans_lt hr1)
    change ‖(height p.2:ℂ)*(phaseCoordinate p.1:ℂ)‖^2+‖(p.2:ℂ)‖^2=1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (height_pos hp),Circle.norm_coe,
      mul_one,height_sq hp]
    ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold height
    fun_prop

theorem tube_first (r:ℝ) (hr:0<r) (hr1:r<1)
    (p:loopCircle×closedBall (0:ℂ) r) :
    (tube r hr hr1 p).val.1=(height p.2:ℂ)*(phaseCoordinate p.1:ℂ) := rfl

theorem tube_second (r:ℝ) (hr:0<r) (hr1:r<1)
    (p:loopCircle×closedBall (0:ℂ) r) : (tube r hr hr1 p).val.2=(p.2:ℂ) := rfl

theorem isClosedEmbedding_tube (r:ℝ) (hr:0<r) (hr1:r<1) :
    IsClosedEmbedding (tube r hr hr1) := by
  apply (tube r hr hr1).continuous.isClosedEmbedding
  intro p q h
  have hw : p.2=q.2 := Subtype.ext (congrArg (fun x:Sphere => x.val.2) h)
  apply Prod.ext _ hw
  apply phaseCoordinate.injective
  apply Subtype.ext
  have hp : (p.2:ℂ)∈ball 0 1 := mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp p.2.property).trans_lt hr1)
  have he := congrArg (fun x:Sphere => x.val.1) h
  change (height p.2:ℂ)*(phaseCoordinate p.1:ℂ)=
    (height q.2:ℂ)*(phaseCoordinate q.1:ℂ) at he
  rw [←hw] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (height_pos hp).ne') he

theorem tube_center (r:ℝ) (hr:0<r) (hr1:r<1) (z:loopCircle) :
    tube r hr hr1 (z,⟨0,by simp [hr.le]⟩)=core z := by
  apply Subtype.ext
  simp [tube,core,height]

/-- This is a loop in the actual sphere complement, with no reference to a
plumbing tube or to a chosen integer framing. -/
def pushOff (r:ℝ) (hr:0<r) (hr1:r<1) (w:PuncturedDisk r) :
    C(loopCircle,Complement) where
  toFun z := ⟨tube r hr hr1 (z,w.val),by
    rw [mem_range_core_iff]
    exact w.property⟩
  continuous_toFun := ((tube r hr hr1).continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

def pushOffCoordinates (r:ℝ) (hr:0<r) (hr1:r<1) (w:PuncturedDisk r) :
    C(loopCircle,ball (0:ℂ) 1 × Circle) :=
  (complementCoordinates:C(Complement,ball (0:ℂ) 1 × Circle)).comp (pushOff r hr hr1 w)

theorem pushOffCoordinates_first (r:ℝ) (hr:0<r) (hr1:r<1) (w:PuncturedDisk r) (z:loopCircle) :
    ((pushOffCoordinates r hr hr1 w z).1:ℂ)=
      (height w.val:ℂ)*(phaseCoordinate z:ℂ) := rfl

theorem pushOffCoordinates_second (r:ℝ) (hr:0<r) (hr1:r<1) (w:PuncturedDisk r) (z:loopCircle) :
    (pushOffCoordinates r hr hr1 w z).2=phase (w.val:ℂ) w.property := rfl

def contraction (r:ℝ) (hr:0<r) (hr1:r<1) (w:PuncturedDisk r) :
    (pushOffCoordinates r hr hr1 w).Homotopy
      (ContinuousMap.const _ (⟨0,by simp⟩,phase (w.val:ℂ) w.property)) where
  toFun p := (⟨(1-(p.1:ℝ)) • ((pushOffCoordinates r hr hr1 w p.2).1:ℂ),by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
    have h := mem_ball_zero_iff.mp (pushOffCoordinates r hr hr1 w p.2).1.property
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [p.1.property.1])).trans_lt h⟩,
    phase (w.val:ℂ) w.property)
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (continuous_const.sub continuous_fst.subtype_val).smul
        (continuous_subtype_val.comp (continuous_fst.comp ((pushOffCoordinates r hr hr1 w).continuous.comp continuous_snd)))
    · exact continuous_const
  map_zero_left z := by
    apply Prod.ext
    · apply Subtype.ext; simp
    · exact (pushOffCoordinates_second r hr hr1 w z).symm
  map_one_left z := by apply Prod.ext <;> simp

/-- The constant normal parallel is actually nullhomotopic in S³ minus the
standard circle.  This is stronger than declaring a phase readout to be zero. -/
theorem pushOff_nullhomotopic (r:ℝ) (hr:0<r) (hr1:r<1) (w:PuncturedDisk r) :
    (pushOff r hr hr1 w).Nullhomotopic := by
  let p : ball (0:ℂ) 1 × Circle := (⟨0,by simp⟩,phase (w.val:ℂ) w.property)
  refine ⟨complementCoordinates.symm p,?_⟩
  let e : C(ball (0:ℂ) 1 × Circle, Complement) :=
    ⟨complementCoordinates.symm,complementCoordinates.symm.continuous⟩
  have h := (ContinuousMap.Homotopy.refl e).comp (contraction r hr hr1 w)
  have hleft : e.comp (pushOffCoordinates r hr hr1 w)=pushOff r hr hr1 w := by
    apply ContinuousMap.ext
    intro z
    exact complementCoordinates.symm_apply_apply (pushOff r hr hr1 w z)
  have hright : e.comp (ContinuousMap.const loopCircle p)=
      ContinuousMap.const loopCircle (complementCoordinates.symm p) := rfl
  exact ⟨hleft ▸ hright ▸ h⟩

/-- The actual polar projection of the second complex coordinate. -/
def complementAngle : C(Complement,loopCircle) :=
  (phaseCoordinate.symm:C(Circle,loopCircle)).comp
    (ContinuousMap.snd.comp (complementCoordinates:C(Complement,ball (0:ℂ) 1 × Circle)))

/-- The coordinate circle geometrically linked once with the removed circle. -/
def meridian : C(loopCircle,Complement) where
  toFun z := complementCoordinates.symm (⟨0,by simp⟩,phaseCoordinate z)
  continuous_toFun := complementCoordinates.symm.continuous.comp
    (continuous_const.prodMk phaseCoordinate.continuous)

theorem meridian_coordinates (z:loopCircle) :
    ((meridian z).val:ℂ × ℂ)=(0,(phaseCoordinate z:ℂ)) := by
  simp [meridian,complementCoordinates,height]

theorem complementAngle_meridian (z:loopCircle) : complementAngle (meridian z)=z := by
  change phaseCoordinate.symm ((complementCoordinates
    (complementCoordinates.symm (⟨0,by simp⟩,phaseCoordinate z))).2)=z
  rw [Homeomorph.apply_symm_apply,Homeomorph.symm_apply_apply]

def complementWinding {x:Complement} (p:Path x x) : ℤ := by
  let : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
  exact AddCircle.windingNumber
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map complementAngle.continuous)))

/-- The second coordinate circle is the independent dotted component in the
standard Hopf picture; its underlying sphere map is explicit. -/
def dottedCircle : C(loopCircle,Sphere) :=
  ⟨fun z => (meridian z).val,continuous_subtype_val.comp meridian.continuous⟩

theorem dottedCircle_coe (z:loopCircle) :
    (dottedCircle z:ℂ × ℂ)=(0,(phaseCoordinate z:ℂ)) := meridian_coordinates z

theorem tube_avoids_dottedCircle (r:ℝ) (hr:0<r) (hr1:r<1) :
    Disjoint (range (tube r hr hr1)) (range dottedCircle) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨z,hz⟩
  have h := congrArg (fun x:Sphere => x.val.1) hz
  have hp : (p.2:ℂ)∈ball 0 1 := mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp p.2.property).trans_lt hr1)
  have hn : (height p.2:ℂ)*(phaseCoordinate p.1:ℂ)≠0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (height_pos hp).ne')
      (phaseCoordinate p.1).coe_ne_zero
  have hzero : (dottedCircle z).val.1=0 := congrArg Prod.fst (dottedCircle_coe z)
  exact hn ((tube_first r hr hr1 p).symm.trans (h.symm.trans hzero))

def swap : Sphere ≃ₜ Sphere where
  toFun p := ⟨(p.val.2,p.val.1),by
    change ‖p.val.2‖^2+‖p.val.1‖^2=1
    rw [add_comm]
    exact p.property⟩
  invFun p := ⟨(p.val.2,p.val.1),by
    change ‖p.val.2‖^2+‖p.val.1‖^2=1
    rw [add_comm]
    exact p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

/-- The full open normal chart around the standard circle. -/
def openTube : C(loopCircle×ball (0:ℂ) 1,Sphere) :=
  ⟨fun p => swap (complementCoordinates.symm (p.2,phaseCoordinate p.1)).val,
    swap.continuous.comp (continuous_subtype_val.comp
      (complementCoordinates.symm.continuous.comp
        (continuous_snd.prodMk (phaseCoordinate.continuous.comp continuous_fst))))⟩

theorem openTube_coe (p:loopCircle×ball (0:ℂ) 1) :
    (openTube p:ℂ × ℂ)=((height p.2:ℂ)*(phaseCoordinate p.1:ℂ),(p.2:ℂ)) := rfl

theorem isOpenEmbedding_openTube : IsOpenEmbedding openTube := by
  have hj : IsOpenEmbedding (Subtype.val:Complement→Sphere) :=
    isClosedEmbedding_core.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  let e : (loopCircle×ball (0:ℂ) 1) ≃ₜ (ball (0:ℂ) 1×Circle) :=
    (Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr phaseCoordinate)
  exact swap.isOpenEmbedding.comp (hj.comp (complementCoordinates.symm.isOpenEmbedding.comp e.isOpenEmbedding))

def interiorTube (r:ℝ) (hr:0<r) (hr1:r<1) :
    loopCircle×ball (0:ℂ) r → Sphere :=
  fun p => tube r hr hr1 (p.1,⟨p.2,ball_subset_closedBall p.2.property⟩)

theorem isOpenEmbedding_interiorTube (r:ℝ) (hr:0<r) (hr1:r<1) :
    IsOpenEmbedding (interiorTube r hr hr1) := by
  let j : ball (0:ℂ) r → ball (0:ℂ) 1 := Set.inclusion (ball_subset_ball hr1.le)
  have hj : IsOpenEmbedding j := .of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal
    isOpen_ball.isOpenEmbedding_subtypeVal
  have h := isOpenEmbedding_openTube.comp ((Homeomorph.refl loopCircle).isOpenEmbedding.prodMap hj)
  convert h using 1
  funext p
  rfl

/-- This circle is obtained by the already established integer fiber rotation
of the standard sphere tube. -/
def twistedPushOff (r:ℝ) (hr:0<r) (hr1:r<1) (m:ℤ) (w:PuncturedDisk r) :
    C(loopCircle,Complement) where
  toFun z := pushOff r hr hr1 (rotatedNormal r m w z) z
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (tube r hr hr1).continuous.comp
      (continuous_id.prodMk (continuous_subtype_val.comp (rotatedNormal r m w).continuous))

theorem twistedPushOff_tube (r:ℝ) (hr:0<r) (hr1:r<1) (m:ℤ)
    (w:PuncturedDisk r) (z:loopCircle) :
    (twistedPushOff r hr hr1 m w z).val=tube r hr hr1 (productTwist r hr m (z,w.val)) := by
  change tube r hr hr1 (z,(rotatedNormal r m w z).val)=_
  congr 1
  apply Prod.ext
  · exact (productTwist_phase r hr m (z,w.val)).symm
  · apply Subtype.ext
    exact (productTwist_normal r hr m (z,w.val)).symm

theorem complementAngle_twistedPushOff (r:ℝ) (hr:0<r) (hr1:r<1) (m:ℤ)
    (w:PuncturedDisk r) (z:loopCircle) :
    complementAngle (twistedPushOff r hr hr1 m w z)=
      normalAngle r (rotatedNormal r m w z) := rfl

/-- A closed actual loop; its physical base point need not be fixed in advance. -/
def twistedPushOffLoop (r:ℝ) (hr:0<r) (hr1:r<1) (m:ℤ) (w:PuncturedDisk r) :
    Path (twistedPushOff r hr hr1 m w 0) (twistedPushOff r hr hr1 m w 0) :=
  baseCircleLoop.map (twistedPushOff r hr hr1 m w).continuous

/-- The sign is calibrated by the native period-one positive loop, rather than
by an arbitrary isomorphism between infinite cyclic groups. -/
theorem complementWinding_twistedPushOff (r a:ℝ) (hr:0<r) (hr1:r<1)
    (ha:0<a) (har:a≤r) (m:ℤ) :
    complementWinding (twistedPushOffLoop r hr hr1 m (positivePoint r a ha har))=m := by
  let : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
  let p:=twistedPushOffLoop r hr hr1 m (positivePoint r a ha har)
  let f:C(unitInterval,ℝ):=⟨fun t=>(m:ℝ)*(t:ℝ),continuous_const.mul continuous_subtype_val⟩
  have hf:((↑):ℝ→loopCircle) ∘ f=p.map complementAngle.continuous := by
    funext t
    change (((m:ℝ)*(t:ℝ):ℝ):loopCircle)=
      complementAngle (twistedPushOff r hr hr1 m (positivePoint r a ha har) (baseCircleLoop t))
    rw [complementAngle_twistedPushOff,normalAngle_rotatedPositive,baseCircleLoop_apply]
    rw [←AddCircle.coe_zsmul,zsmul_eq_mul]
  have h:=AddCircle.windingNumber_eq_div (p.map complementAngle.continuous) f hf
  have he:(complementWinding p:ℝ)=(m:ℝ):=by
    simpa [complementWinding,f] using h
  exact Int.cast_injective he

end Poincare4D.StandardKirbyReference
