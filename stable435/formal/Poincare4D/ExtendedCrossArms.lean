import Poincare4D.CutParent

/-! Concrete long arms for absorbing the two cut-outside collars.
The actual signed physical coordinates are used on the right arm. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutParentCross
open Set Metric Topology
open GlobalSelfPlumbing KinkyPlumbing

abbrev Plane := KinkyPlumbing.Plane
abbrev Ambient := KinkyPlumbing.Ambient

abbrev Arm := Torus × unitInterval
abbrev Arms := Σ _ : Bool, Arm
abbrev ExtendedCross := closedCrossSet normalRadius 1

def straightArm (p : Arm) : Ambient :=
  ((1 + 3 * (p.2 : ℝ)) • (p.1.1 : Plane), (p.1.2 : Plane))

def armMap (negative : Bool) (p : Arms) : Ambient :=
  if p.1 then signedSwap negative (straightArm p.2) else straightArm p.2

theorem continuous_straightArm : Continuous straightArm := by
  unfold straightArm
  fun_prop

theorem continuous_armMap (negative : Bool) : Continuous (armMap negative) := by
  apply continuous_sigma
  intro b
  cases b
  · exact continuous_straightArm
  · exact (signedSwap negative).continuous.comp continuous_straightArm

theorem norm_straightArm_first (p : Arm) :
    ‖(straightArm p).1‖ = (1 + 3 * (p.2 : ℝ)) / 4 := by
  rw [straightArm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [p.2.property.1]),
    mem_sphere_zero_iff_norm.mp p.1.1.property]
  norm_num [portRadius]
  ring

theorem norm_straightArm_second (p : Arm) :
    ‖(straightArm p).2‖ ≤ normalRadius :=
  mem_closedBall_zero_iff.mp p.1.2.property

theorem straightArm_first_lower (p : Arm) : portRadius ≤ ‖(straightArm p).1‖ := by
  rw [norm_straightArm_first]
  norm_num [portRadius]
  linarith [p.2.property.1]

theorem straightArm_first_upper (p : Arm) : ‖(straightArm p).1‖ ≤ 1 := by
  rw [norm_straightArm_first]
  linarith [p.2.property.2]

theorem injective_straightArm : Function.Injective straightArm := by
  intro p q h
  have hn := congrArg (fun z : Ambient => ‖z.1‖) h
  rw [norm_straightArm_first, norm_straightArm_first] at hn
  have ht : p.2 = q.2 := Subtype.ext (by linarith)
  have hz : (p.1.1 : Plane) = (q.1.1 : Plane) := by
    have he := congrArg Prod.fst h
    change (1+3*(p.2:ℝ)) • (p.1.1:Plane) = (1+3*(q.2:ℝ)) • (q.1.1:Plane) at he
    rw [← ht] at he
    exact (smul_right_injective Plane (by linarith [p.2.property.1] : (1+3*(p.2:ℝ)) ≠ 0)) he
  exact Prod.ext (Prod.ext (Subtype.ext hz) (Subtype.ext (congrArg Prod.snd h))) ht

theorem disjoint_arm_ranges (negative : Bool) (p q : Arm) :
    straightArm p ≠ signedSwap negative (straightArm q) := by
  intro h
  have hn := congrArg (fun z : Ambient => ‖z.1‖) h
  simp only [signedSwap_apply, norm_planeTwist] at hn
  have hl := straightArm_first_lower p
  have hu := norm_straightArm_second q
  norm_num [portRadius, normalRadius] at *
  linarith

theorem injective_armMap (negative : Bool) : Function.Injective (armMap negative) := by
  rintro ⟨b,p⟩ ⟨c,q⟩ h
  cases b <;> cases c
  · exact congrArg (Sigma.mk false) (injective_straightArm h)
  · exact (disjoint_arm_ranges negative p q h).elim
  · exact (disjoint_arm_ranges negative q p h.symm).elim
  · exact congrArg (Sigma.mk true) (injective_straightArm ((signedSwap negative).injective h))

theorem armMap_mem_extended (negative : Bool) (p : Arms) : armMap negative p ∈ ExtendedCross := by
  rcases p with ⟨b,p⟩
  cases b
  · exact Or.inl ⟨straightArm_first_upper p,norm_straightArm_second p⟩
  · exact Or.inr ⟨by simpa [armMap] using norm_straightArm_second p,
      by simpa [armMap] using straightArm_first_upper p⟩

theorem straightArm_mem_old_iff (p : Arm) :
    straightArm p ∈ closedCrossSet normalRadius portRadius ↔ p.2 = 0 := by
  constructor
  · intro hp
    have hu : ‖(straightArm p).1‖ ≤ portRadius := by
      rcases hp with hp | hp
      · exact hp.1
      · exact hp.1.trans (by norm_num : normalRadius ≤ portRadius)
    rw [norm_straightArm_first] at hu
    apply Subtype.ext
    change (p.2 : ℝ) = 0
    norm_num [portRadius] at hu
    linarith [p.2.property.1]
  · intro hp
    exact Or.inl ⟨by rw [norm_straightArm_first,hp]; norm_num [portRadius],
      norm_straightArm_second p⟩

theorem signedSwap_mem_closedCross_iff (negative : Bool) (r R : ℝ) (p : Ambient) :
    signedSwap negative p ∈ closedCrossSet r R ↔ p ∈ closedCrossSet r R := by
  simp only [closedCrossSet,closedTube,mem_union,mem_ofPred_eq,signedSwap_apply,norm_planeTwist]
  tauto

theorem armMap_mem_old_iff (negative : Bool) (p : Arms) :
    armMap negative p ∈ closedCrossSet normalRadius portRadius ↔ p.2.2 = 0 := by
  rcases p with ⟨b,p⟩
  cases b
  · exact straightArm_mem_old_iff p
  · exact (signedSwap_mem_closedCross_iff negative _ _ _).trans (straightArm_mem_old_iff p)

def cylinderPorts (a : Ports) : Arms := ⟨a.1,(a.2,0)⟩

theorem continuous_cylinderPorts : Continuous cylinderPorts := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  exact continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)

theorem armMap_zero (negative : Bool) (a : Ports) :
    armMap negative (cylinderPorts a) =
      closedRealization negative (by norm_num : normalRadius ≤ portRadius) (localPorts negative a) := by
  rcases a with ⟨b,z,w⟩
  cases b <;> simp [armMap,cylinderPorts,straightArm,localPorts,leftOuter,
    realization_rightOuter,closedRealization_outerSolidTorus]

theorem arm_overlap_exhausted (negative : Bool) (p : Arms)
    (hp : armMap negative p ∈ closedCrossSet normalRadius portRadius) :
    p ∈ range cylinderPorts := by
  refine ⟨(p.1,p.2.1),?_⟩
  rcases p with ⟨b,p,t⟩
  have ht := (armMap_mem_old_iff negative ⟨b,p,t⟩).mp hp
  exact congrArg (Sigma.mk b) (Prod.ext rfl ht.symm)

theorem mem_range_straightArm {p : Ambient}
    (hl : portRadius ≤ ‖p.1‖) (hu : ‖p.1‖ ≤ 1) (hn : ‖p.2‖ ≤ normalRadius) :
    p ∈ range straightArm := by
  have ha : 0 < ‖p.1‖ := lt_of_lt_of_le (by norm_num : 0 < portRadius) hl
  let z : sphere (0 : Plane) portRadius := ⟨(1 / (4 * ‖p.1‖)) • p.1, by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1/(4*‖p.1‖))]
    norm_num [portRadius]
    field_simp⟩
  let t : unitInterval := ⟨(4*‖p.1‖-1)/3,by
    norm_num [portRadius] at hl
    constructor <;> linarith⟩
  refine ⟨((z,⟨p.2,mem_closedBall_zero_iff.mpr hn⟩),t),?_⟩
  apply Prod.ext
  · change (1+3*((4*‖p.1‖-1)/3)) • ((1/(4*‖p.1‖)) • p.1) = p.1
    rw [smul_smul]
    have he : (1+3*((4*‖p.1‖-1)/3))*(1/(4*‖p.1‖)) = 1 := by field_simp; ring
    rw [he,one_smul]
  · rfl

theorem extendedCross_eq_union (negative : Bool) :
    ExtendedCross = closedCrossSet normalRadius portRadius ∪ range (armMap negative) := by
  ext p
  constructor
  · intro hp
    rcases hp with hp | hp
    · by_cases h : ‖p.1‖ ≤ portRadius
      · exact Or.inl (Or.inl ⟨h,hp.2⟩)
      · obtain ⟨q,hq⟩ := mem_range_straightArm (le_of_not_ge h) hp.1 hp.2
        exact Or.inr ⟨⟨false,q⟩,hq⟩
    · by_cases h : ‖p.2‖ ≤ portRadius
      · exact Or.inl (Or.inr ⟨hp.1,h⟩)
      · have hm : signedSwap negative p ∈ range straightArm :=
          mem_range_straightArm (by simpa using le_of_not_ge h) (by simpa using hp.2)
            (by simpa using hp.1)
        obtain ⟨q,hq⟩ := hm
        refine Or.inr ⟨⟨true,q⟩,?_⟩
        change signedSwap negative (straightArm q) = p
        rw [hq,signedSwap_involutive]
  · rintro (hp | ⟨q,rfl⟩)
    · rcases hp with hp | hp
      · exact Or.inl ⟨hp.1.trans (by norm_num : portRadius ≤ 1),hp.2⟩
      · exact Or.inr ⟨hp.1,hp.2.trans (by norm_num : portRadius ≤ 1)⟩
    · exact armMap_mem_extended negative q

end Poincare4D.CutParentCross
