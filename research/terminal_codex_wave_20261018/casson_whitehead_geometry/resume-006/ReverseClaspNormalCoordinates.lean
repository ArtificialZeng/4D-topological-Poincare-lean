import ReverseClaspAssembly

/-! Actual normal parameters for the reverse disk near its core intersections.
These are recovered from the original coordinates, not from a desired model
comparison. The unchanged reflected tube is the geometric consumer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Poincare4D.ReverseClasp
open Set Metric Topology ContinuousMap
open IndependentSignedClasp ClaspSpanning ClaspHomology StandardKirbyReference

def phaseShift (k : Fin 4) : ℝ := (corePoint k:ℂ).re-level k

def liftBase (k : Fin 4) (z : ℂ) : ℂ :=
  ⟨xD z.re z.im+phaseShift k,yD z.re z.im⟩

/-- These are the parameters of orientedTube, including its disk reflection.
In particular the second component has the minus sign required by that tube. -/
def normalCoordinate (negative : Bool) (k : Fin 4) (z : ℂ) : ℂ :=
  ⟨‖liftBase k z‖-1,signedUnit negative*(phaseShift k*yD z.re z.im-z.re*z.im/100)⟩

theorem xD_root (k : Fin 4) : xD (root k) 0=level k := by
  calc
    _ = cubic (root k) := by simp [xD,rhoD,cubic]; ring
    _ = _ := cubic_root k

theorem liftBase_center (k : Fin 4) : liftBase k (root k)= (corePoint k:ℂ) := by
  apply Complex.ext
  · simp [liftBase,phaseShift,xD_root]
  · fin_cases k <;> simp [liftBase,yD,corePoint]

theorem normalCoordinate_center (negative : Bool) (k : Fin 4) :
    normalCoordinate negative k (root k)=0 := by
  apply Complex.ext <;> simp [normalCoordinate,liftBase_center,yD]

theorem liftBase_continuous (k : Fin 4) : Continuous (liftBase k) := by
  have he : liftBase k=fun z : ℂ => ((xD z.re z.im+phaseShift k:ℝ):ℂ)+(yD z.re z.im:ℂ)*Complex.I := by
    funext z; apply Complex.ext <;> simp [liftBase]
  rw [he]
  unfold xD yD rhoD
  fun_prop

theorem normalCoordinate_continuous (negative : Bool) (k : Fin 4) :
    Continuous (normalCoordinate negative k) := by
  have hl := liftBase_continuous k
  have he : normalCoordinate negative k=fun z : ℂ => ((‖liftBase k z‖-1:ℝ):ℂ)+
      ((signedUnit negative*(phaseShift k*yD z.re z.im-z.re*z.im/100):ℝ):ℂ)*Complex.I := by
    funext z; apply Complex.ext <;> simp [normalCoordinate]
  rw [he]
  unfold yD rhoD
  fun_prop

theorem shifted_phase (k : Fin 4) (x : ℝ) :
    Circle.exp (3*Real.pi/2*(x+phaseShift k))=Circle.exp (3*Real.pi/2*x) := by
  apply Circle.exp_eq_exp.mpr
  fin_cases k
  · exact ⟨0,by norm_num [phaseShift,level,corePoint]⟩
  · exact ⟨0,by norm_num [phaseShift,level,corePoint]⟩
  · exact ⟨1,by norm_num [phaseShift,level,corePoint]; ring⟩
  · exact ⟨-1,by norm_num [phaseShift,level,corePoint]; ring⟩

def parameters (negative : Bool) (k : Fin 4) (z : ℂ)
    (hn : liftBase k z≠0) (hw : ‖normalCoordinate negative k z‖≤1/100) : Torus :=
  (FramingInvariant.phase (liftBase k z) hn,
    ⟨normalCoordinate negative k z,mem_closedBall_zero_iff.mpr hw⟩)

theorem parameters_base (negative : Bool) (k : Fin 4) (z : ℂ)
    (hn : liftBase k z≠0) (hw : ‖normalCoordinate negative k z‖≤1/100) :
    base (parameters negative k z hn hw)=liftBase k z := by
  change ((1+(‖liftBase k z‖-1):ℝ):ℂ)*(liftBase k z/(‖liftBase k z‖:ℂ))=liftBase k z
  rw [add_sub_cancel]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))

theorem base_orientedParameters (p : Torus) : base (orientedParameters p)=base p := by
  change ((1+(star (p.2:ℂ)).re:ℝ):ℂ)*(p.1:ℂ)=((1+(p.2:ℂ).re:ℝ):ℂ)*(p.1:ℂ)
  simp

/-- Literal equality of the reverse disk to the FROZEN reflected tube at the
recovered parameters. No asserted tubular-neighborhood comparison is used. -/
theorem reverseDisk_in_tube (negative : Bool) (k : Fin 4) (p : UnitDisk)
    (hn : liftBase k p≠0) (hw : ‖normalCoordinate negative k p‖≤1/100) :
    (reverseDisk negative p).val=
      (orientedTube negative (parameters negative k p hn hw)).val := by
  let tp := parameters negative k p hn hw
  have hb : base (orientedParameters tp)=liftBase k p := by
    rw [base_orientedParameters]
    exact parameters_base negative k p hn hw
  have hm : tubeNormal negative (orientedParameters tp)=normalD negative (p:ℂ).re (p:ℂ).im := by
    change (orientedTube negative tp).val.2=_
    rw [orientedTube_normal_value,parameters_base]
    apply Complex.ext
    · rfl
    · dsimp [normalD,liftBase,parameters,normalCoordinate,tp]
      rw [crossingHeight_eq]
      ring
  change valueD negative p=tubeValue negative (orientedParameters tp)
  unfold valueD tubeValue tubeLongitude
  rw [hm,hb]
  change (_*(Circle.exp (3*Real.pi/2*xD (p:ℂ).re (p:ℂ).im):ℂ),_)=
    (_*(Circle.exp (3*Real.pi/2*(xD (p:ℂ).re (p:ℂ).im+phaseShift k)):ℂ),_)
  rw [shifted_phase]

/-- An explicit open domain on which the complete normal parameters fit the
unchanged tube, around the actual irrational intersection parameter. -/
def normalDomain (negative : Bool) (k : Fin 4) : Set ℂ :=
  {z | ‖z‖<1 ∧ dist z (root k:ℂ)<1/1000 ∧ liftBase k z≠0 ∧
    ‖normalCoordinate negative k z‖<1/100}

theorem normalDomain_open (negative : Bool) (k : Fin 4) : IsOpen (normalDomain negative k) := by
  exact (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
      ((isClosed_singleton.preimage (liftBase_continuous k)).isOpen_compl.inter
        (isOpen_lt (normalCoordinate_continuous negative k).norm continuous_const)))

theorem normalDomain_center (negative : Bool) (k : Fin 4) : (root k:ℂ)∈normalDomain negative k := by
  refine ⟨?_,by simp,?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact root_interior k
  · rw [liftBase_center]
    exact Circle.coe_ne_zero _
  · rw [normalCoordinate_center]
    norm_num

abbrev domainPoint (negative : Bool) (k : Fin 4) := normalDomain negative k

def domainDiskPoint (negative : Bool) (k : Fin 4) : C(domainPoint negative k,UnitDisk) :=
  ⟨fun z => ⟨z.val,mem_closedBall_zero_iff.mpr z.property.1.le⟩,
    continuous_subtype_val.subtype_mk _⟩

def domainParameters (negative : Bool) (k : Fin 4) : C(domainPoint negative k,Torus) :=
  ⟨fun z => parameters negative k z z.property.2.2.1 z.property.2.2.2.le,by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact ((liftBase_continuous k).comp continuous_subtype_val).div
        (Complex.continuous_ofReal.comp ((liftBase_continuous k).comp continuous_subtype_val).norm)
        (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property.2.2.1))
    · exact ((normalCoordinate_continuous negative k).comp continuous_subtype_val).subtype_mk _⟩

theorem domain_factorization (negative : Bool) (k : Fin 4) (z : domainPoint negative k) :
    (reverseDisk negative (domainDiskPoint negative k z)).val=
      (orientedTube negative (domainParameters negative k z)).val :=
by
  dsimp only [domainParameters,domainDiskPoint,ContinuousMap.coe_mk]
  exact reverseDisk_in_tube negative k ⟨z.val,mem_closedBall_zero_iff.mpr z.property.1.le⟩
    z.property.2.2.1 z.property.2.2.2.le

/-- The recovered normal parameter vanishes only at this actual puncture on
this explicit local domain. This is an actual pair-map condition. -/
theorem normalCoordinate_zero_iff (negative : Bool) (k : Fin 4) (z : domainPoint negative k) :
    normalCoordinate negative k z=0 ↔ (z:ℂ)=(root k:ℂ) := by
  constructor
  · intro hz
    have hdz : (domainParameters negative k z).2=normalZero := Subtype.ext hz
    have hcore : reverseDisk negative (domainDiskPoint negative k z)∈range (sphereCurve negative) := by
      refine ⟨(domainParameters negative k z).1,?_⟩
      apply Subtype.ext
      have h := domain_factorization negative k z
      have hp : domainParameters negative k z=((domainParameters negative k z).1,normalZero) := Prod.ext rfl hdz
      rw [hp,orientedTube_center] at h
      exact h.symm
    obtain ⟨j,hj⟩ := (disk_hits_core_iff negative _).mp hcore
    have hval : (root j:ℂ)=(z:ℂ) := congrArg (fun p : UnitDisk => (p:ℂ)) hj
    have hjk : j=k := by
      by_contra hne
      have hsep := puncture_separation hne
      change (1/2:ℝ)≤dist (root j:ℂ) (root k:ℂ) at hsep
      rw [hval] at hsep
      linarith [z.property.2.1]
    simpa [hjk] using hval.symm
  · intro hz
    rw [hz]
    exact normalCoordinate_center negative k

/-- All actual radius-1/200 oriented normal meridians carry the same H1 map
in the ORIGINAL core complement. This transports along the actual tube. -/
def meridianAt (negative : Bool) (q : Circle) : C(Circle,CurveComplement negative) :=
  (torusInComplement negative).comp (rightAxis q)

theorem meridianAt_homology (negative : Bool) (q : Circle) (c : H1 Circle) :
    Hmap (meridianAt negative q) c=Hmap (normalMeridian negative) c := by
  have hp : (rightAxis q : C(Circle,Circle×Circle))=
      pair (ContinuousMap.const Circle q) (ContinuousMap.id Circle) := rfl
  change Hmap ((torusInComplement negative).comp (rightAxis q)) c=_
  rw [Hmap_comp,hp,pair_homology (1:Circle) (1:Circle),Hmap_const,map_zero,zero_add,Hmap_id,
    ←Hmap_comp]
  rfl

end Poincare4D.ReverseClasp
