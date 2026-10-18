import Poincare4D.PlaneCompression

/-! An actual bounded common outside corridor containing the entire old
central outside arc. Its planar compressed images for the two kinks are
disjoint and miss all four actual holes. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkGeneratorTubes
open Set Metric Topology GlobalSelfPlumbing

def corridor : Set Plane := {z | |z.re|<11/8 ∧ |z.im|<1/2}

theorem isOpen_corridor : IsOpen corridor :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem squeeze_bound {x : ℝ} (hx : |x|<11/8) : |squeeze x|<7/8 := by
  have hh := abs_lt.mp hx
  apply abs_lt.mpr
  by_cases h₁:x≤-(3/4)
  · rw [squeeze_left h₁]
    constructor <;> linarith
  · by_cases h₂:3/4≤x
    · rw [squeeze_right h₂]
      constructor <;> linarith
    · rw [squeeze_middle (by linarith) (by linarith)]
      constructor <;> linarith

theorem shiftedCompression_re (k : Bool) (z : Plane) :
    (shiftedCompression k z).re=(groupCenter k).re+squeeze z.re := rfl

theorem shiftedCompression_im (k : Bool) (z : Plane) :
    (shiftedCompression k z).im=z.im := by
  change (groupCenter k+planeCompression z).im=z.im
  cases k <;> simp [groupCenter,planeCompression_im]

theorem shiftedCompression_mem_same_hole_iff (k b : Bool) (z : Plane) :
    shiftedCompression k z∈ball (TwoKinkPorts.center (k,!b)) portRadius ↔
      z∈ball (GlobalSelfPlumbing.center b) portRadius := by
  change dist (groupCenter k+planeCompression z) (TwoKinkPorts.center (k,!b))<portRadius ↔ _
  rw [←center_halfCenter,dist_add_left]
  exact planeCompression_mem_hole_iff b z

theorem old_not_mem_hole (b : Bool) {z : Plane} (hz : z∈GlobalSelfPlumbing.outsideBase) :
    z∉ball (GlobalSelfPlumbing.center b) portRadius := by
  intro h
  apply hz.2
  cases b
  · exact Or.inl (by simpa [GlobalSelfPlumbing.center] using h)
  · exact Or.inr (by simpa [GlobalSelfPlumbing.center] using h)

theorem shiftedCompression_other_hole (k j b : Bool) (hkj : k≠j) {z : Plane}
    (hz : z∈corridor) : shiftedCompression k z∉ball (TwoKinkPorts.center (j,b)) portRadius := by
  intro h
  have hd : |(shiftedCompression k z-TwoKinkPorts.center (j,b)).re|<portRadius :=
    (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using mem_ball.mp h)
  have hs := abs_lt.mp (squeeze_bound hz.1)
  have hh := abs_lt.mp hd
  rw [Complex.sub_re,shiftedCompression_re] at hh
  cases k <;> cases j <;> cases b
  all_goals first
    | exact (hkj rfl).elim
    | norm_num [groupCenter,TwoKinkPorts.center,portRadius] at hh
      linarith

theorem shiftedCompression_mem_base (k : Bool) {z : Plane}
    (hz : z∈GlobalSelfPlumbing.outsideBase) (hc : z∈corridor) :
    shiftedCompression k z∈TwoKinkPorts.outsideBase := by
  refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
  · have hn := Complex.norm_le_abs_re_add_abs_im (shiftedCompression k z)
    rw [shiftedCompression_re,shiftedCompression_im] at hn
    have ht := abs_add_le (groupCenter k).re (squeeze z.re)
    have hg : |(groupCenter k).re|=1 := by cases k <;> norm_num [groupCenter]
    rw [hg] at ht
    have hs := squeeze_bound hc.1
    linarith [hc.2]
  · intro h
    obtain ⟨⟨j,b⟩,hb⟩ := mem_iUnion.mp h
    by_cases hkj:k=j
    · subst j
      have hb' : shiftedCompression k z∈ball (TwoKinkPorts.center (k,!(!b))) portRadius := by
        simpa only [Bool.not_not] using hb
      exact old_not_mem_hole (!b) hz ((shiftedCompression_mem_same_hole_iff k (!b) z).mp hb')
    · exact shiftedCompression_other_hole k j b hkj hc hb

/-- A quantitative separation of the two whole planar corridor images. -/
theorem disjoint_shifted_corridors :
    Pairwise (fun k j=>Disjoint (shiftedCompression k '' corridor) (shiftedCompression j '' corridor)) := by
  intro k j hkj
  rw [disjoint_left]
  rintro p ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have hh := congrArg Complex.re he
  rw [shiftedCompression_re,shiftedCompression_re] at hh
  have hs := abs_lt.mp (squeeze_bound hz.1)
  have ht := abs_lt.mp (squeeze_bound hw.1)
  cases k <;> cases j
  all_goals first
    | exact (hkj rfl).elim
    | norm_num [groupCenter] at hh
      linarith

/-- The entire actual outside core arc lies strictly inside this corridor. -/
theorem gamma_core_mem_corridor (t : unitInterval) :
    BoundaryPeriodicOutside.gamma t 0∈corridor := by
  have hf := BoundaryPeriodicOutside.smoothstep_mem t.2
  have hh := BoundaryPeriodicOutside.hump_nonneg t.2
  have hb := BoundaryPeriodicOutside.hump_le_quarter (t:ℝ)
  constructor
  · rw [BoundaryPeriodicOutside.gamma_core_re]
    apply abs_lt.mpr
    constructor <;> linarith [hf.1,hf.2]
  · rw [BoundaryPeriodicOutside.gamma_core_im]
    apply abs_lt.mpr
    dsimp [BoundaryPeriodicOutside.hump] at hh hb
    norm_num [portRadius]
    constructor <;> nlinarith

end Poincare4D.TwoKinkGeneratorTubes
