import ClaspRelativeCutBands

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.ClaspRelativeCut
open Set Metric Topology ContinuousMap
open IndependentSignedClasp DifferentialGeometry.Topology

def pole (upper : Bool) : Circle :=
  ⟨if upper then Complex.I else -Complex.I,by
    change (if upper then Complex.I else -Complex.I)∈sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    cases upper <;> simp⟩

@[simp] theorem pole_re (upper : Bool) : (pole upper:ℂ).re=0 := by cases upper <;> simp [pole]
@[simp] theorem pole_im (upper : Bool) : (pole upper:ℂ).im=if upper then 1 else -1 := by
  cases upper <;> simp [pole]

def bandEnd (side upper : Bool) (v : Disk) : Band side :=
  (⟨pole upper,by cases side <;> simp [halfCircle,ActualParentKirbyBridge.sideCondition]⟩,v)

theorem bandTime_endpoint (side upper : Bool) (v : Disk) :
    bandTime side (bandEnd side upper v)=if side then 1 else 0 := by
  apply Subtype.ext
  cases side <;> simp [bandTime,bandParameters,bandEnd,base,radial]

def endNormal (upper : Bool) (v : Disk) : ℂ :=
  ⟨1/2+(if upper then 1 else -1)*(1+(v:ℂ).re)/8,-(v:ℂ).im/8⟩

theorem endNormal_value (b upper : Bool) (v : Disk) :
    tubeNormal b (orientedParameters (pole upper,v))=endNormal upper v := by
  apply Complex.ext <;> cases b <;> cases upper
  all_goals simp [tubeNormal,orientedParameters,diskReflection,mirrorDisk,base,radial,
    pole,endNormal,crossingHeight]

theorem orientedTube_endpoint_sign_independent (b upper : Bool) (v : Disk) :
    orientedTube b (pole upper,v)=orientedTube false (pole upper,v) := by
  apply Subtype.ext
  change tubeValue b (orientedParameters (pole upper,v))=
    tubeValue false (orientedParameters (pole upper,v))
  unfold tubeValue
  rw [endNormal_value,endNormal_value]

def endBody (upper : Bool) (v : Disk) : StandardDottedComplement.radialBody (1/2) :=
  (StandardDottedComplement.coordinates (by norm_num : (0:ℝ)<1/2)
    (orientedTube false (pole upper,v))).2

/-- Both signs meet each cut foot in the SAME two complete explicitly marked
disks. Their complex normal coordinate retains the original disk reflection. -/
theorem targetBand_endpoint (b side upper : Bool) (v : Disk) :
    targetBand b side (bandEnd side upper v)=StandardSliceCut.feet (1/2) side (endBody upper v) := by
  apply Prod.ext
  · exact bandTime_endpoint side upper v
  · change (StandardDottedComplement.coordinates (by norm_num : (0:ℝ)<1/2)
      (orientedTube b (pole upper,v))).2=_
    rw [orientedTube_endpoint_sign_independent]
    rfl

theorem endBody_value (upper : Bool) (v : Disk) :
    (endBody upper v).val=(StandardKirbyReference.height (endNormal upper v),endNormal upper v) := by
  rw [endBody,StandardDottedComplement.coordinates_radial]
  change (‖(tubeValue false (orientedParameters (pole upper,v))).1‖,
    (tubeValue false (orientedParameters (pole upper,v))).2)=_
  unfold tubeValue
  rw [endNormal_value]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Circle.norm_coe,mul_one]
  change (|StandardKirbyReference.height (endNormal upper v)|,endNormal upper v)=_
  rw [abs_of_nonneg (show 0≤StandardKirbyReference.height (endNormal upper v) from Real.sqrt_nonneg _)]

/-- The retained endpoint disk lies on the original spherical boundary face
of the cut radial body, not in the four-dimensional interior. -/
theorem endBody_spherical (upper : Bool) (v : Disk) :
    (endBody upper v).val.1^2+‖(endBody upper v).val.2‖^2=1 := by
  rw [endBody_value]
  have hh := StandardKirbyReference.height_sq
    (tubeNormal_mem_unit_ball false (orientedParameters (pole upper,v)))
  rw [endNormal_value] at hh
  linarith

def sourceEndCocore (upper : Bool) (v : Disk) : ActualParentKirbyBridge.Cocore :=
  (⟨if upper then 3 else -3,by cases upper <;> norm_num⟩,
    (FiniteSingleCancellation.outerCoordinates (parameterCoordinates.symm (pole upper,v))).2)

theorem sourceEndCocore_normal (upper : Bool) (v : Disk) :
    ((sourceEndCocore upper v).2:ℂ)=(25/2:ℂ)*(v:ℂ) := original_normal (pole upper,v)

/-- Literal whole original co-core end disks, with no discarded normal
parameter or ambient chart assumption. -/
theorem originalBand_endpoint (b side upper : Bool) (v : Disk) :
    originalBand b side (bandEnd side upper v)=
      ActualParentKirbyBridge.cutCocore b side (sourceEndCocore upper v) := by
  apply congrArg (ActualParentKirbyBridge.cutLower b)
  apply congrArg (Sigma.mk side)
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change ((FiniteSingleCancellation.outerCoordinates
      (parameterCoordinates.symm (pole upper,v))).1:ℂ)=_
    rw [original_base]
    cases upper <;> simp [sourceEndCocore,ActualParentKirbyBridge.cocoreOutside,
      ActualParentKirbyBridge.imaginaryPoint,pole] <;> ring
  · rfl

theorem circle_re_zero_iff (q : Circle) : (q:ℂ).re=0 ↔ q=pole false ∨ q=pole true := by
  constructor
  · intro h
    have he := circle_equation q
    rw [h] at he
    have him : (q:ℂ).im = -1 ∨ (q:ℂ).im=1 := by
      have hm : ((q:ℂ).im+1)*((q:ℂ).im-1)=0 := by nlinarith
      rcases mul_eq_zero.mp hm with hm|hm
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases him with hm|hm
    · left; apply Subtype.ext; apply Complex.ext <;> simp [pole,h,hm]
    · right; apply Subtype.ext; apply Complex.ext <;> simp [pole,h,hm]
  · rintro (rfl|rfl) <;> exact pole_re _

theorem targetBand_on_own_foot_iff (b side : Bool) (p : Band side) :
    targetBand b side p∈range (StandardSliceCut.feet (1/2) side) ↔
      p.1.val=pole false ∨ p.1.val=pole true := by
  rw [←circle_re_zero_iff]
  constructor
  · rintro ⟨u,hu⟩
    have ht := congrArg (fun p : StandardSliceCut.CutSpace (1/2) => (p.1:ℝ)) hu
    have he : (base (bandParameters side p)).re=
        radial (bandParameters side p)*(p.1.val:ℂ).re := by simp [base,bandParameters]
    have hp := radial_pos (bandParameters side p)
    have ht' : (if side then (1:ℝ) else 0)=(if side then 1 else 0)+(3/4:ℝ)*(base (bandParameters side p)).re := by
      cases side <;> simpa [StandardSliceCut.feet,targetBand,bandTime] using ht
    rw [he] at ht'
    have hz : radial (bandParameters side p)*(p.1.val:ℂ).re=0 := by linarith
    exact (mul_eq_zero.mp hz).resolve_left hp.ne'
  · intro hp
    refine ⟨(targetBand b side p).2,?_⟩
    apply Prod.ext
    · apply Subtype.ext
      cases side <;> simp [StandardSliceCut.feet,targetBand,bandTime,base,bandParameters,hp]
    · rfl

theorem targetBand_avoids_other_foot (b side : Bool) (p : Band side) :
    targetBand b side p∉range (StandardSliceCut.feet (1/2) (!side)) := by
  rintro ⟨u,hu⟩
  have ht := congrArg (fun p : StandardSliceCut.CutSpace (1/2) => (p.1:ℝ)) hu
  have hb := abs_le.mp (base_re_bound (bandParameters side p))
  have ht' : (if !side then (1:ℝ) else 0)=(if side then 1 else 0)+(3/4:ℝ)*(base (bandParameters side p)).re := by
    cases side <;> simpa [StandardSliceCut.feet,targetBand,bandTime] using ht
  cases side <;> norm_num at ht' <;> linarith [hb.1,hb.2]

theorem originalBand_on_own_foot_iff (b side : Bool) (p : Band side) :
    originalBand b side p∈range (ActualParentKirbyBridge.cutCocore b side) ↔
      p.1.val=pole false ∨ p.1.val=pole true := by
  constructor
  · rintro ⟨u,hu⟩
    have hh := congrArg (ActualParentKirbyBridge.fold b) hu
    rw [ActualParentKirbyBridge.fold_cutCocore,originalBand_fold] at hh
    have hm : rawOriginal b (bandParameters side p)∈ActualParentKirbyBridge.cutSet b := ⟨u,hh⟩
    have hr := (ActualParentKirbyBridge.outsideInclusion_mem_cutSet_iff b
      (GlobalSelfPlumbing.outerMarkOutside
        (FiniteSingleCancellation.outerCoordinates (parameterCoordinates.symm (bandParameters side p))))).mp hm
    change ((FiniteSingleCancellation.outerCoordinates
      (parameterCoordinates.symm (bandParameters side p))).1:ℂ).re=0 at hr
    rw [original_base] at hr
    apply (circle_re_zero_iff p.1.val).mp
    change (3*(p.1.val:ℂ)).re=0 at hr
    simpa using hr
  · rintro (h|h)
    · have he : p=bandEnd side false p.2 := Prod.ext (Subtype.ext h) rfl
      rw [he]
      exact ⟨sourceEndCocore false p.2,(originalBand_endpoint b side false p.2).symm⟩
    · have he : p=bandEnd side true p.2 := Prod.ext (Subtype.ext h) rfl
      rw [he]
      exact ⟨sourceEndCocore true p.2,(originalBand_endpoint b side true p.2).symm⟩

theorem originalBand_avoids_other_foot (b side : Bool) (p : Band side) :
    originalBand b side p∉range (ActualParentKirbyBridge.cutCocore b (!side)) := by
  rintro ⟨u,hu⟩
  have hi := (ActualParentKirbyBridge.isClosedEmbedding_cutLower b).injective hu
  have hh := congrArg (fun x : ActualParentKirbyBridge.CutOutside => x.1) hi
  change (!side)=side at hh
  cases side <;> cases hh

theorem originalBands_disjoint (b : Bool) :
    Disjoint (range (originalBand b false)) (range (originalBand b true)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
  have hi := (ActualParentKirbyBridge.isClosedEmbedding_cutLower b).injective hq
  have hh := congrArg (fun x : ActualParentKirbyBridge.CutOutside => x.1) hi
  change true=false at hh
  cases hh

theorem targetBands_disjoint (b : Bool) :
    Disjoint (range (targetBand b false)) (range (targetBand b true)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
  have hf := congrArg (StandardSliceCut.fold (by norm_num : (0:ℝ)<1/2)) hq
  rw [targetBand_fold,targetBand_fold] at hf
  have he := (isClosedEmbedding_orientedTube b).injective hf
  have hb := congrArg (fun z : Torus => (base z).re) he
  have ht := congrArg (fun z : StandardSliceCut.CutSpace (1/2) => (z.1:ℝ)) hq
  change 1+(3/4:ℝ)*(base (bandParameters true q)).re=
    0+(3/4:ℝ)*(base (bandParameters false p)).re at ht
  linarith

end Poincare4D.ClaspRelativeCut
