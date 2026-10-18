import ClaspPhysicalPlacement

/-! A second explicit construction: bend signed band-time into the two faces
at a cut foot. The model map has a literal inverse, and gives a common foot
formula on both sides. The unchanged transverse formula nevertheless fails
surjectivity onto the actual complete foot; this limitation is proved. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Poincare4D.ClaspSimultaneousPlacement
open Set Metric Topology
open IndependentSignedClasp ClaspRelativeCut ClaspSourcePlacement ClaspBandShear

abbrev Corner := {p : ℝ × ℝ // 0≤p.1 ∧ p.2≤0 ∧ p.1*p.2=0}

def cornerForward (x : ℝ) : Corner :=
  ⟨(max x 0,min x 0),le_max_right _ _,min_le_right _ _,by
    by_cases hx : 0≤x
    · simp [max_eq_left hx,min_eq_right hx]
    · simp [max_eq_right (le_of_not_ge hx),min_eq_left (le_of_not_ge hx)]⟩

theorem cornerBackward_forward (x : ℝ) :
    (cornerForward x).val.1+(cornerForward x).val.2=x := by
  change max x 0+min x 0=x
  rw [max_add_min]
  ring

theorem cornerForward_backward (p : Corner) :
    cornerForward (p.val.1+p.val.2)=p := by
  apply Subtype.ext
  have hp:=p.property
  rcases mul_eq_zero.mp hp.2.2 with h | h
  · apply Prod.ext <;> simp [cornerForward,h,max_eq_right hp.2.1,min_eq_left hp.2.1]
  · apply Prod.ext <;> simp [cornerForward,h,max_eq_left hp.1,min_eq_right hp.1]

def corner : ℝ ≃ₜ Corner where
  toFun := cornerForward
  invFun p := p.val.1+p.val.2
  left_inv := cornerBackward_forward
  right_inv := cornerForward_backward
  continuous_toFun := by unfold cornerForward; fun_prop
  continuous_invFun := by fun_prop

def orientation (side : Bool) : ℝ := if side then -1 else 1

def cornerTime (side : Bool) (c : Corner) : ℝ :=
  sideValue side+orientation side*(3/4)*c.val.1

def cornerFiber (b side : Bool) : (Corner × ℂ) ≃ₜ (Corner × ℂ) where
  toFun p := (p.1,⟨1/2+p.2.re/8,(coefficient b side (cornerTime side p.1)*p.2.re-p.2.im)/8⟩)
  invFun p := (p.1,⟨8*p.2.re-4,coefficient b side (cornerTime side p.1)*(8*p.2.re-4)-8*p.2.im⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Complex.ext <;> dsimp <;> ring
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Complex.ext <;> dsimp <;> ring
  continuous_toFun := by
    have ht : Continuous (fun p : Corner × ℂ => cornerTime side p.1) := by
      unfold cornerTime; fun_prop
    have hc := (continuous_coefficient b side).comp ht
    exact continuous_fst.prodMk (continuous_complex_mk (by fun_prop) (by fun_prop))
  continuous_invFun := by
    have ht : Continuous (fun p : Corner × ℂ => cornerTime side p.1) := by
      unfold cornerTime; fun_prop
    have hc := (continuous_coefficient b side).comp ht
    exact continuous_fst.prodMk (continuous_complex_mk (by fun_prop) (by fun_prop))

/-- A true map with inverse across the abstract corner; it is not yet a map
of the entire cut boundary or a homeomorphism onto the actual radial body. -/
def bentPlacement (b side : Bool) : (ℝ × ℂ) ≃ₜ (Corner × ℂ) :=
  (corner.prodCongr (Homeomorph.refl ℂ)).trans (cornerFiber b side)

def bentInput (side : Bool) (p : Band side) : ℝ × ℂ :=
  (orientation side*(base (bandParameters side p)).re,
    ⟨(base (bandParameters side p)).im,(p.2:ℂ).im⟩)

theorem bentInput_nonnegative (side : Bool) (p : Band side) : 0≤(bentInput side p).1 := by
  have hr:=(radial_pos (bandParameters side p)).le
  have hs:=p.1.property
  have he : (base (bandParameters side p)).re=
      radial (bandParameters side p)*(p.1.val:ℂ).re := by simp [base,bandParameters]
  cases side
  · change 0≤(p.1.val:ℂ).re at hs
    change 0≤1*(base (bandParameters false p)).re
    rw [one_mul,he]
    exact mul_nonneg hr hs
  · change (p.1.val:ℂ).re≤0 at hs
    change 0≤(-1)*(base (bandParameters true p)).re
    rw [he]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hr hs]

/-- The new corner rule agrees with both WHOLE existing mixed bands, including
all normal rims. At the endpoints its zero-depth face is the actual cut foot. -/
theorem bentPlacement_band (b side : Bool) (p : Band side) :
    cornerTime side (bentPlacement b side (bentInput side p)).1=(bandTime side p:ℝ) ∧
    ((bentPlacement b side (bentInput side p)).1.val).2=0 ∧
    (bentPlacement b side (bentInput side p)).2=mixedNormal b side p := by
  have hx:=bentInput_nonnegative side p
  have ht : cornerTime side (corner (bentInput side p).1)=(bandTime side p:ℝ) := by
    change sideValue side+orientation side*(3/4)*max (bentInput side p).1 0=_
    rw [max_eq_left hx]
    cases side <;> dsimp [bentInput,orientation,sideValue,bandTime] <;> ring
  refine ⟨ht,?_,?_⟩
  · change min (bentInput side p).1 0=0
    exact min_eq_right hx
  · have h:=(congrArg Prod.snd (placement_band b side p))
    change (⟨1/2+(base (bandParameters side p)).im/8,
      (coefficient b side (cornerTime side (corner (bentInput side p).1))*
        (base (bandParameters side p)).im-(p.2:ℂ).im)/8⟩:ℂ)=_
    rw [ht]
    exact h

theorem coefficient_endpoint (b side : Bool) : coefficient b side (sideValue side)=0 := by
  cases b <;> cases side <;> norm_num [coefficient,sideValue,weightReal]

/-- Both negative half-spaces have literally the SAME whole transverse action;
this repairs the out-of-interval time defect of the first attempted formula. -/
theorem bentPlacement_foot_face (b side : Bool) (x : ℝ) (hx : x≤0) (z : ℂ) :
    cornerTime side (bentPlacement b side (x,z)).1=sideValue side ∧
    ((bentPlacement b side (x,z)).1.val).2=x ∧
    (bentPlacement b side (x,z)).2=(⟨1/2+z.re/8,-z.im/8⟩:ℂ) := by
  have ht : cornerTime side (corner x)=sideValue side := by
    change sideValue side+orientation side*(3/4)*max x 0=sideValue side
    rw [max_eq_right hx]
    ring
  refine ⟨ht,min_eq_left hx,?_⟩
  change (⟨1/2+z.re/8,(coefficient b side (cornerTime side (corner x))*z.re-z.im)/8⟩:ℂ)=_
  rw [ht,coefficient_endpoint]
  apply Complex.ext <;> simp

def footNormal (n : ClaspSourcePlacement.OriginalNormal) : Disk :=
  ⟨(2/25:ℝ) • (n:ℂ),mem_closedBall_zero_iff.mpr (by
    have hn:=mem_closedBall_zero_iff.mp n.property
    rw [norm_smul,Real.norm_eq_abs]
    norm_num [GlobalSelfPlumbing.normalRadius] at hn ⊢
    linarith)⟩

def footTorus (p : ActualParentKirbyBridge.Cocore) : Torus :=
  (commonFootPhase p.1,footNormal p.2)

def attemptedFootNormal (p : ActualParentKirbyBridge.Cocore) : ℂ :=
  ⟨1/2+(base (footTorus p)).im/8,-(footNormal p.2:ℂ).im/8⟩

def normalizedFootInput (b side : Bool) (p : ActualParentKirbyBridge.Cocore) : ℝ × ℂ :=
  let x := readAnnular (axisRead (unsigned b side (normalizedFoot b side p)))
  (orientation side*x.1,x.2)

/-- Both complete ORIGINAL co-core feet, with every normal parameter, give one
common annular input after the literal signedSwap is undone. -/
theorem normalizedFootInput_common (b side : Bool) (p : ActualParentKirbyBridge.Cocore) :
    normalizedFootInput b side p=annular (footTorus p) := by
  have hn : ‖(commonFootPhase p.1:ℂ)‖=1 := Circle.norm_coe _
  cases side
  · apply Prod.ext
    · simp [normalizedFootInput,normalizedFoot,unsigned,axisRead,readAnnular,
        orientation,hn,annular,footTorus,footNormal,base,radial,Complex.real_smul]
    · apply Complex.ext <;>
        simp [normalizedFootInput,normalizedFoot,unsigned,axisRead,readAnnular,
          orientation,hn,annular,footTorus,footNormal,base,radial,Complex.real_smul]
  · have hu : unsigned b true (normalizedFoot b true p)=
        (-star (commonFootPhase p.1:ℂ),(p.2:ℂ)) :=
      KinkyPlumbing.signedSwap_involutive b _
    unfold normalizedFootInput
    rw [hu]
    apply Prod.ext
    · simp [axisRead,readAnnular,orientation,annular,footTorus,footNormal,
        base,radial,Complex.real_smul]
    · apply Complex.ext <;>
        simp [axisRead,readAnnular,annular,footTorus,footNormal,
          base,radial,Complex.real_smul]

theorem bentPlacement_actual_full_foot (b side : Bool) (p : ActualParentKirbyBridge.Cocore) :
    cornerTime side (bentPlacement b side (normalizedFootInput b side p)).1=sideValue side ∧
    (bentPlacement b side (normalizedFootInput b side p)).2=attemptedFootNormal p := by
  rw [normalizedFootInput_common]
  have hx : (base (footTorus p)).re≤0 := by
    have hh:=commonFootPhase_half p.1
    have hr:=(radial_pos (footTorus p)).le
    have he : (base (footTorus p)).re=radial (footTorus p)*(commonFootPhase p.1:ℂ).re := by
      simp [base,footTorus]
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos hr hh
  have h:=bentPlacement_foot_face b side (base (footTorus p)).re hx
    (⟨(base (footTorus p)).im,(footNormal p.2:ℂ).im⟩:ℂ)
  exact ⟨h.1,h.2.2⟩

theorem attemptedFootNormal_lower (p : ActualParentKirbyBridge.Cocore) :
    37/100≤(attemptedFootNormal p).re := by
  have h:=abs_le.mp (base_im_bound (footTorus p))
  change 37/100≤1/2+(base (footTorus p)).im/8
  linarith

/-- An exact obstruction to globalizing the SECOND attempted formula unchanged:
it cannot even cover the reference generator's zero normal point in the whole
foot. This rejects this explicit formula, not the frozen geometric target. -/
theorem no_whole_foot_with_attempted_normal :
    ¬∃ T : ActualParentKirbyBridge.Cocore ≃ₜ RBody,
      ∀ p, ((T p).val).2=attemptedFootNormal p := by
  rintro ⟨T,hT⟩
  let pole : RBody := ⟨(1,0),by norm_num [StandardDottedComplement.radialBody]⟩
  obtain ⟨p,hp⟩:=T.surjective pole
  have he:=hT p
  rw [hp] at he
  have hz : (attemptedFootNormal p).re=0 := by
    have hh:=congrArg Complex.re he
    exact hh.symm
  have hb:=attemptedFootNormal_lower p
  rw [hz] at hb
  norm_num at hb

end Poincare4D.ClaspSimultaneousPlacement
