import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_18_SeamSafeCaseAFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_11_ExactShellExitCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Relative meridian shell exit at the actual wide Case-A B boundary

The initial annulus is formed in the shell's own model coordinates:
the complete framed B boundary is continued to normal radii just above
one. Applying the actual wide shell chart is smooth and injective on
this collar. On the core circle the physical Stage-1 radial coordinate
decreases by the prescribed amount, unchanged by the angular twist.
Because the entire open wide shell chart is already clear of fixed
obstacles, the relative annulus inherits the same strict control and
clearance. This is the shell-exit step, not the subsequent meridian
corridor through the other shells and the Stage-1 seam.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Complete positive normal collar of the B attaching region in the
unmodified shell input coordinates. -/
def cdxUltra25_wideExitRawSet (d : ℝ) : Set Euc4 :=
  {z | ∃ (u y : Euc 2) (t : ℝ), ‖u‖ = 1 ∧ ‖y‖ ≤ 1 ∧ 0 < t ∧ t ≤ d ∧
    z = torusThickMap (rotAngle2D ((1/8 : ℝ)*y 0) torusAntiE0) u
      ((1+t) • rotAngle2D ((1/8 : ℝ)*y 1) torusAntiE0)}

/-- Wide image of the same actual B attaching-region collar. -/
def cdxUltra25_wideShellExitSet (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (d : ℝ) : Set Euc4 :=
  cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' cdxUltra25_wideExitRawSet d

theorem cdxUltra25_wideShellExitSet_eq_twist_old
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (d : ℝ) :
    cdxUltra25_wideShellExitSet τ φ s ε_s ε_t0 ε_t1 sgn d =
      cdxUltra25_wideAngularTwist (Real.pi/2+1/8) ''
        s31cShellExitOpenSet false τ φ s ε_s ε_t0 ε_t1 sgn d := by
  unfold cdxUltra25_wideShellExitSet cdxUltra25_widePinchedA s31cShellExitOpenSet cdxUltra25_wideExitRawSet
  rw [Set.image_comp]

/-- Small positive shell-input radial exits are outside the full closed
shell and inside its existing regularity domain. -/
theorem cdxUltra25_wideExitRawSet_props
    {d : ℝ} (hd : d ≤ 1/16) :
    cdxUltra25_wideExitRawSet d ⊆ swarmParTorusOpenDom ∧
    Disjoint (cdxUltra25_wideExitRawSet d) swarmFullThickTorus4D := by
  have hrepr : ∀ z ∈ cdxUltra25_wideExitRawSet d,
      z ∈ swarmParTorusOpenDom ∧ 1 < ‖torusThickInvV z‖ := by
    rintro _ ⟨u,y,t,hu,_,ht,htd,rfl⟩
    let Θ := rotAngle2D ((1/8 : ℝ)*y 0) torusAntiE0
    let v := (1+t) • rotAngle2D ((1/8 : ℝ)*y 1) torusAntiE0
    have hΘ : ‖Θ‖ = 1 := by rw [norm_rotAngle2D,norm_torusAntiE0]
    have hv : ‖v‖ = 1+t := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D,norm_torusAntiE0,mul_one]
    have hvb (i : Fin 2) : |v i| < 5/4 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (by rw [hv]; linarith)
    obtain ⟨_,_,hv_eq,hdom⟩ := torusThickInv_leftInverse_open hΘ hu
      ((hvb 0).trans (by norm_num)) ((hvb 1).trans (by norm_num))
    refine ⟨⟨hdom,?_⟩,?_⟩
    · change |torusThickInvV (torusThickMap Θ u v) 0| < 5/4 ∧
        |torusThickInvV (torusThickMap Θ u v) 1| < 5/4
      rw [hv_eq]
      exact ⟨hvb 0,hvb 1⟩
    · change 1 < ‖torusThickInvV (torusThickMap Θ u v)‖
      rw [hv_eq,hv]
      linarith
  refine ⟨fun z hz => (hrepr z hz).1,?_⟩
  rw [Set.disjoint_left]
  rintro _ hz ⟨θ,φ,v,hθ,hφ,hv,rfl⟩
  have hi := (torusThickInv_leftInverse hθ hφ hv).2.2
  have hgt := (hrepr _ hz).2
  rw [hi] at hgt
  exact not_lt_of_ge hv hgt

/-- The actual exit annulus remains disjoint from its own full wide
shell, including when the model is lifted through any regular
injective chart. -/
theorem cdxUltra25_wideExit_disj_own_shell
    {M : Type*} (F : Euc4 → M) (hF : InjOn F swarmParTorusOpenDom)
    {d : ℝ} (hd : d ≤ 1/16) :
    Disjoint (F '' cdxUltra25_wideExitRawSet d) (F '' swarmFullThickTorus4D) := by
  obtain ⟨hdom,hdisj⟩ := cdxUltra25_wideExitRawSet_props hd
  rw [Set.disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,heq⟩
  have he := hF (hdom hz) (s2b_fullThick_sub_openDom hw) heq.symm
  exact Set.disjoint_left.mp hdisj hz (he ▸ hw)

/-- Parameterized positive normal exit of the B *core* circle. -/
def cdxUltra25_wideExitRawCore (d : ℝ) (p : unitInterval × BoundaryS1) : Euc4 :=
  torusThickMap torusAntiE0 p.2.1 ((1 + p.1.1*d) • torusAntiE0)

theorem cdxUltra25_wideExitRawCore_source (d : ℝ) (u : BoundaryS1) :
    cdxUltra25_wideExitRawCore d (0,u) =
      torusBasisBMap ⟨(boundaryS1ToD2 u, ⟨0,mem_closedBall_self zero_le_one⟩),u.2⟩ := by
  simp [cdxUltra25_wideExitRawCore,torusBasisBMap,rotAngle2D_zero,boundaryS1ToD2]

theorem cdxUltra25_wideExitRawCore_mem
    {d : ℝ} (hd0 : 0 < d) (p : unitInterval × BoundaryS1) (ht : 0 < (p.1 : ℝ)) :
    cdxUltra25_wideExitRawCore d p ∈ cdxUltra25_wideExitRawSet d := by
  refine ⟨p.2.1,0,p.1.1*d,norm_eq_one_of_boundaryS1 p.2,by simp,mul_pos ht hd0,
    mul_le_of_le_one_left hd0.le p.1.2.2,?_⟩
  simp [cdxUltra25_wideExitRawCore,rotAngle2D_zero]

theorem cdxUltra25_wideExitRawCore_continuous (d : ℝ) :
    Continuous (cdxUltra25_wideExitRawCore d) := by
  have ht : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun p : unitInterval × BoundaryS1 => p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hrad : Continuous (fun p : unitInterval × BoundaryS1 =>
      (1 + p.1.1*d) • torusAntiE0) :=
    (continuous_const.add (ht.mul continuous_const)).smul continuous_const
  exact s32c_torusThickMap_continuous.comp ((continuous_const.prodMk hu).prodMk hrad)

/-- The entire radial exit is exactly the common angular twist applied
to the known old meridian exit core, with target radius determined by
the positive collar parameter. -/
theorem cdxUltra25_wideExitCore_exact
    {τ φ s ε_s ε_t0 ε_t1 d : ℝ} (sgn : Bool)
    (hd0 : 0 ≤ d) (hd : d ≤ 1/16)
    (p : unitInterval × BoundaryS1) :
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
      (cdxUltra25_wideExitRawCore d p) =
      cdxUltra25_wideAngularTwist (Real.pi/2+1/8)
        (cdx25B_exitCore false τ φ s (1+ε_s-ε_t0) (1+ε_s-(1+d)*ε_t0) p) := by
  let R := 1 + p.1.1*d
  let w : Euc 2 := R • torusAntiE0
  have hR0 : 0 < R := by
    dsimp only [R]
    linarith [mul_nonneg p.1.2.1 hd0]
  have hRle : R ≤ 17/16 := by
    dsimp only [R]
    linarith [mul_le_of_le_one_left hd0 p.1.2.2]
  have hw0 : w 0 = -R := by simp [w,torusAntiE0]
  have hw1 : w 1 = 0 := by simp [w,torusAntiE0]
  have hw0b : |w 0| < 2 := by rw [hw0,abs_neg,abs_of_pos hR0]; linarith
  have hw1b : |w 1| < 2 := by rw [hw1]; norm_num
  have hwr0 : (tgReflY2D (!sgn) w) 0 = -R := by simpa [tgReflY2D] using hw0
  have hwr1 : (tgReflY2D (!sgn) w) 1 = 0 := by cases sgn <;> simp [tgReflY2D,hw1]
  have hp : ‖s2bPinch2D p.2.1‖ = 1 := by rw [norm_s2bPinch2D,norm_eq_one_of_boundaryS1]
  unfold cdxUltra25_widePinchedA
  simp only [Function.comp_apply]
  apply congrArg (cdxUltra25_wideAngularTwist (Real.pi/2+1/8))
  change s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap torusAntiE0 p.2.1 w) = _
  unfold s2bShellPinched
  rw [s2bPinchTorus_on_thick hw1b]
  change s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap torusAntiE0 (s2bPinch2D p.2.1) w) = _
  rw [s2bShellMidA_on_thick _ _ _ _ _ _ _ norm_torusAntiE0 hp hw0b hw1b, hwr0,hwr1]
  have hneg : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0,torusBaseE0]
  unfold cdx25B_exitCore cdx25B_exitDirection s31cMerTubeTorusPt
  simp only [Bool.false_eq_true,↓reduceIte,mul_zero,add_zero,hneg]
  rw [show 1+ε_s+ε_t0*(-R) =
    (1-p.1.1)*(1+ε_s-ε_t0)+p.1.1*(1+ε_s-(1+d)*ε_t0) by
      dsimp only [R]; ring]

/-- The twist preserves the exact radial norm along the complete
meridian collar. -/
theorem cdxUltra25_wideExitCore_radial
    {τ φ s ε_s ε_t0 ε_t1 d : ℝ} (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (sgn : Bool) (hd0 : 0 ≤ d) (hd : d ≤ 1/16)
    (p : unitInterval × BoundaryS1) :
    ‖torusThickInvV (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
      (cdxUltra25_wideExitRawCore d p))‖ = 1+ε_s-(1+p.1.1*d)*ε_t0 := by
  rw [cdxUltra25_wideExitCore_exact sgn hd0 hd p, cdxUltra25_wideAngularTwist_radial]
  let R := 1+ε_s-(1+p.1.1*d)*ε_t0
  let v := R • cdx25B_exitDirection false s p.2
  have hR' : 1 + p.1.1*d < (5/4 : ℝ) := by
    linarith [mul_le_of_le_one_left hd0 p.1.2.2]
  have harg0 : 0 ≤ 1 + p.1.1*d := by linarith [mul_nonneg p.1.2.1 hd0]
  have harg : |-(1+p.1.1*d)| < 5/4 := by
    rw [abs_neg,abs_of_nonneg harg0]
    exact hR'
  have hRpos : 0 < R := by
    have hr := hp.rad_bounds harg
    dsimp only [R]
    linarith [hr.1]
  have hRle : R < 2 := by
    dsimp only [R]
    nlinarith [hp.hεs_le,hp.hεt0_pos,mul_nonneg p.1.2.1 hd0]
  have hv : ‖v‖ = R := by
    rw [norm_smul,Real.norm_of_nonneg hRpos.le,cdx25B_exitDirection_norm,mul_one]
  have hvb (i : Fin 2) : |v i| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt
    (by rw [hv]; exact hRle)
  have heq : cdx25B_exitCore false τ φ s (1+ε_s-ε_t0) (1+ε_s-(1+d)*ε_t0) p =
      torusThickMap (rotAngle2D τ torusAntiE0) (rotAngle2D φ torusBaseE0) v := by
    unfold cdx25B_exitCore s31cMerTubeTorusPt
    simp only [Bool.false_eq_true,↓reduceIte]
    dsimp only [v,R]
    rw [show (1-p.1.1)*(1+ε_s-ε_t0)+p.1.1*(1+ε_s-(1+d)*ε_t0) =
      1+ε_s-(1+p.1.1*d)*ε_t0 by ring]
  rw [heq,(torusThickInv_leftInverse_open (by rw [norm_rotAngle2D,norm_torusAntiE0])
    (by rw [norm_rotAngle2D,norm_torusBaseE0]) (hvb 0) (hvb 1)).2.2.1,hv]


/-- The entire framed attaching region, not just its central circle,
extends by the ordinary positive normal-radius collar. -/
def cdxUltra25_wideExitRawFramed (d : ℝ) (p : unitInterval × attachingRegion) : Euc4 :=
  torusThickMap (rotAngle2D ((1/8 : ℝ)*(p.2.1.2 : Euc 2) 0) torusAntiE0)
    p.2.1.1.1
    ((1+p.1.1*d) • rotAngle2D ((1/8 : ℝ)*(p.2.1.2 : Euc 2) 1) torusAntiE0)

theorem cdxUltra25_wideExitRawFramed_source (d : ℝ) (q : attachingRegion) :
    cdxUltra25_wideExitRawFramed d (0,q) = torusBasisBMap q := by
  simp [cdxUltra25_wideExitRawFramed,torusBasisBMap]

theorem cdxUltra25_wideExitRawFramed_positive_mem
    {d : ℝ} (hd0 : 0 < d) (p : unitInterval × attachingRegion) (ht : 0 < (p.1 : ℝ)) :
    cdxUltra25_wideExitRawFramed d p ∈ cdxUltra25_wideExitRawSet d := by
  refine ⟨p.2.1.1.1,p.2.1.2.1,p.1.1*d,mem_sphere_zero_iff_norm.mp p.2.2,
    mem_closedBall_zero_iff.mp p.2.1.2.2,mul_pos ht hd0,
    mul_le_of_le_one_left hd0.le p.1.2.2,rfl⟩

theorem cdxUltra25_wideExitRawFramed_continuous (d : ℝ) :
    Continuous (cdxUltra25_wideExitRawFramed d) := by
  have ht : Continuous (fun p : unitInterval × attachingRegion => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun p : unitInterval × attachingRegion => (p.2.1.1 : Euc 2)) := by fun_prop
  have hw : Continuous (fun p : unitInterval × attachingRegion => (p.2.1.2 : Euc 2)) := by fun_prop
  have hrot : Continuous (fun a : ℝ => rotAngle2D a torusAntiE0) := by
    unfold rotAngle2D
    fun_prop
  have hdir (i : Fin 2) : Continuous (fun p : unitInterval × attachingRegion =>
      rotAngle2D ((1/8 : ℝ)*(p.2.1.2 : Euc 2) i) torusAntiE0) :=
    hrot.comp (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hw))
  have hrad : Continuous (fun p : unitInterval × attachingRegion =>
      (1+p.1.1*d) • rotAngle2D ((1/8 : ℝ)*(p.2.1.2 : Euc 2) 1) torusAntiE0) :=
    (continuous_const.add (ht.mul continuous_const)).smul (hdir 1)
  exact s32c_torusThickMap_continuous.comp (((hdir 0).prodMk hu).prodMk hrad)

/-- Radial projection recovering the original point on the shell
boundary from its framed collar. -/
def cdxUltra25_shellBoundaryProjection (z : Euc4) : Euc4 :=
  torusThickMap (torusThickInvTheta z) (torusThickInvPhi z)
    (‖torusThickInvV z‖⁻¹ • torusThickInvV z)

theorem cdxUltra25_wideExitRawFramed_radial_project
    {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1/16) (p : unitInterval × attachingRegion) :
    let z := cdxUltra25_wideExitRawFramed d p
    z ∈ swarmParTorusOpenDom ∧
    ‖torusThickInvV z‖ = 1+p.1.1*d ∧
    cdxUltra25_shellBoundaryProjection z = torusBasisBMap p.2 := by
  intro z
  let Θ := rotAngle2D ((1/8 : ℝ)*(p.2.1.2 : Euc 2) 0) torusAntiE0
  let v₀ := rotAngle2D ((1/8 : ℝ)*(p.2.1.2 : Euc 2) 1) torusAntiE0
  let R := 1+p.1.1*d
  let v := R • v₀
  have hR0 : 0 < R := by dsimp [R]; linarith [mul_nonneg p.1.2.1 hd0]
  have hRle : R ≤ 17/16 := by dsimp [R]; linarith [mul_le_of_le_one_left hd0 p.1.2.2]
  have hΘ : ‖Θ‖ = 1 := by rw [norm_rotAngle2D,norm_torusAntiE0]
  have hv₀ : ‖v₀‖ = 1 := by rw [norm_rotAngle2D,norm_torusAntiE0]
  have hu : ‖(p.2.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
  have hv : ‖v‖ = R := by rw [norm_smul,Real.norm_of_nonneg hR0.le,hv₀,mul_one]
  have hvb (i : Fin 2) : |v i| < 5/4 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (by rw [hv]; linarith)
  obtain ⟨hθ,hφ,hV,hdom⟩ := torusThickInv_leftInverse_open hΘ hu
    ((hvb 0).trans (by norm_num)) ((hvb 1).trans (by norm_num))
  change torusThickMap Θ p.2.1.1.1 v ∈ swarmParTorusOpenDom ∧
    ‖torusThickInvV (torusThickMap Θ p.2.1.1.1 v)‖ = R ∧
    cdxUltra25_shellBoundaryProjection (torusThickMap Θ p.2.1.1.1 v) = _
  refine ⟨⟨hdom,?_⟩,by rw [hV,hv],?_⟩
  · change |torusThickInvV (torusThickMap Θ p.2.1.1.1 v) 0| < 5/4 ∧
      |torusThickInvV (torusThickMap Θ p.2.1.1.1 v) 1| < 5/4
    rw [hV]
    exact ⟨hvb 0,hvb 1⟩
  · unfold cdxUltra25_shellBoundaryProjection
    rw [hθ,hφ,hV,hv]
    change torusThickMap Θ p.2.1.1.1 (R⁻¹ • (R • v₀)) = _
    rw [smul_smul,inv_mul_cancel₀ hR0.ne',one_smul]
    rfl


section Lift
variable {M : Type} [MetricSpace M]
  {r : M → HalfLine} {K : Set M}

/-- Relative wide B-core shell exit in an actual ambient regular chart,
with the literal source attaching circle, the entire positive-time
path clear of the own closed shell and every fixed obstacle already
cleared by the open chart, and both specified control bounds. -/
theorem cdxUltra25_lifted_wide_exit_core
    {b : FramedDiskBoundary M K}
    (F : Euc4 → M)
    (hFcont : ContinuousOn F swarmParTorusOpenDom)
    (hFinj : InjOn F swarmParTorusOpenDom)
    (hSeam : ∀ u : BoundaryS1,
      F (torusBasisBMap ⟨(boundaryS1ToD2 u,⟨0,mem_closedBall_self zero_le_one⟩),u.2⟩) =
      b.map ⟨(boundaryS1ToD2 u,⟨0,mem_closedBall_self zero_le_one⟩),u.2⟩)
    (Z : Set M) (hFclear : Disjoint (F '' swarmParTorusOpenDom) Z)
    (η₁ η₂ : ControlRadius)
    (hSmall₁ : HasControlDiameter r η₁ (F '' swarmParTorusOpenDom))
    (hSmall₂ : HasControlDiameter r η₂ (F '' swarmParTorusOpenDom))
    {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1/16) :
    ∃ H : C(unitInterval × BoundaryS1,M),
      (∀ p, H p = F (cdxUltra25_wideExitRawCore d p)) ∧
      (∀ u : BoundaryS1, H (0,u) = b.map
        ⟨(boundaryS1ToD2 u,⟨0,mem_closedBall_self zero_le_one⟩),u.2⟩) ∧
      (∀ p : unitInterval × BoundaryS1, 0 < (p.1 : ℝ) →
        H p ∉ F '' swarmFullThickTorus4D ∧ H p ∉ Z) ∧
      HasControlDiameter r η₁ (Set.range H) ∧ HasControlDiameter r η₂ (Set.range H) := by
  have hdom (p : unitInterval × BoundaryS1) :
      cdxUltra25_wideExitRawCore d p ∈ swarmParTorusOpenDom := by
    by_cases ht : 0 < (p.1 : ℝ)
    · exact (cdxUltra25_wideExitRawSet_props hd).1 (cdxUltra25_wideExitRawCore_mem hd0 p ht)
    · have h0 : p.1 = 0 := Subtype.ext (le_antisymm (le_of_not_gt ht) p.1.2.1)
      rcases p with ⟨t,u⟩
      dsimp only at h0
      subst t
      rw [cdxUltra25_wideExitRawCore_source]
      exact s2b_fullThick_sub_openDom
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (s2bCollarOutPt_mem_model true _))
  let H : C(unitInterval × BoundaryS1,M) :=
    ⟨F ∘ cdxUltra25_wideExitRawCore d, hFcont.comp_continuous
      (cdxUltra25_wideExitRawCore_continuous d) hdom⟩
  have hSub : Set.range H ⊆ F '' swarmParTorusOpenDom := by
    rintro _ ⟨p,rfl⟩
    exact ⟨_,hdom p,rfl⟩
  refine ⟨H,fun p => rfl,?_,?_,hSmall₁.mono hSub,hSmall₂.mono hSub⟩
  · intro u
    change F (cdxUltra25_wideExitRawCore d (0,u)) = _
    rw [cdxUltra25_wideExitRawCore_source]
    exact hSeam u
  · intro p ht
    have hmem : H p ∈ F '' cdxUltra25_wideExitRawSet d :=
      ⟨_,cdxUltra25_wideExitRawCore_mem hd0 p ht,rfl⟩
    exact ⟨Set.disjoint_left.mp (cdxUltra25_wideExit_disj_own_shell F hFinj hd) hmem,
      Set.disjoint_left.mp hFclear (hSub ⟨p,rfl⟩)⟩


/-- The entire attached framed collar, including its zero-time boundary,
has a genuine injective continuous realization in the wide shell
chart. At strictly positive time it misses the whole closed shell and
its fixed obstacle bundle, with no loss in either control radius. -/
theorem cdxUltra25_lifted_wide_framed_exit
    {b : FramedDiskBoundary M K}
    (F : Euc4 → M)
    (hFcont : ContinuousOn F swarmParTorusOpenDom)
    (hFinj : InjOn F swarmParTorusOpenDom)
    (hSeam : ∀ q : attachingRegion, F (torusBasisBMap q) = b.map q)
    (Z : Set M) (hFclear : Disjoint (F '' swarmParTorusOpenDom) Z)
    (η₁ η₂ : ControlRadius)
    (hSmall₁ : HasControlDiameter r η₁ (F '' swarmParTorusOpenDom))
    (hSmall₂ : HasControlDiameter r η₂ (F '' swarmParTorusOpenDom))
    {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1/16) :
    ∃ H : C(unitInterval × attachingRegion,M),
      Function.Injective H ∧
      (∀ p, H p = F (cdxUltra25_wideExitRawFramed d p)) ∧
      (∀ q : attachingRegion, H (0,q) = b.map q) ∧
      (∀ p : unitInterval × attachingRegion, 0 < (p.1 : ℝ) →
        H p ∉ F '' swarmFullThickTorus4D ∧ H p ∉ Z) ∧
      HasControlDiameter r η₁ (Set.range H) ∧ HasControlDiameter r η₂ (Set.range H) := by
  have hraw (p : unitInterval × attachingRegion) :=
    cdxUltra25_wideExitRawFramed_radial_project hd0.le hd p
  let H : C(unitInterval × attachingRegion,M) :=
    ⟨F ∘ cdxUltra25_wideExitRawFramed d,
      hFcont.comp_continuous (cdxUltra25_wideExitRawFramed_continuous d) (fun p => (hraw p).1)⟩
  have hSub : Set.range H ⊆ F '' swarmParTorusOpenDom := by
    rintro _ ⟨p,rfl⟩
    exact ⟨_,(hraw p).1,rfl⟩
  refine ⟨H,?_,fun p => rfl,?_,?_,hSmall₁.mono hSub,hSmall₂.mono hSub⟩
  · intro p q hpq
    have he := hFinj (hraw p).1 (hraw q).1 hpq
    have hr := congrArg (fun z : Euc4 => ‖torusThickInvV z‖) he
    rw [(hraw p).2.1,(hraw q).2.1] at hr
    have ht : p.1 = q.1 := by
      apply Subtype.ext
      have hmul : p.1.1*d = q.1.1*d := by linarith
      exact (mul_right_cancel₀ hd0.ne' hmul)
    have hm := congrArg cdxUltra25_shellBoundaryProjection he
    rw [(hraw p).2.2,(hraw q).2.2] at hm
    have hb := congrArg F hm
    rw [hSeam,hSeam] at hb
    exact Prod.ext ht (b.isEmbedding.injective hb)
  · intro q
    change F (cdxUltra25_wideExitRawFramed d (0,q)) = _
    rw [cdxUltra25_wideExitRawFramed_source,hSeam]
  · intro p ht
    have hmem : H p ∈ F '' cdxUltra25_wideExitRawSet d :=
      ⟨_,cdxUltra25_wideExitRawFramed_positive_mem hd0 p ht,rfl⟩
    exact ⟨Set.disjoint_left.mp (cdxUltra25_wideExit_disj_own_shell F hFinj hd) hmem,
      Set.disjoint_left.mp hFclear (hSub ⟨p,rfl⟩)⟩

end Lift

#print axioms cdxUltra25_wideShellExitSet_eq_twist_old
#print axioms cdxUltra25_wideExitRawSet_props
#print axioms cdxUltra25_wideExit_disj_own_shell
#print axioms cdxUltra25_wideExitRawCore_source
#print axioms cdxUltra25_wideExitRawCore_mem
#print axioms cdxUltra25_wideExitRawCore_continuous
#print axioms cdxUltra25_wideExitCore_exact
#print axioms cdxUltra25_wideExitCore_radial
#print axioms cdxUltra25_wideExitRawFramed_source
#print axioms cdxUltra25_wideExitRawFramed_positive_mem
#print axioms cdxUltra25_wideExitRawFramed_continuous
#print axioms cdxUltra25_wideExitRawFramed_radial_project
#print axioms cdxUltra25_lifted_wide_exit_core
#print axioms cdxUltra25_lifted_wide_framed_exit
end Poincare4DModern.Core
