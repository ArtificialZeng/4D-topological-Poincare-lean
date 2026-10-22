import RoundLensGeometry

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualRoundLensSource
open WholeWhitneyCollar

theorem roundLensFormula_surj :
    ∀ p∈lens, ∃ z∈closedBall (0:ℂ) 1, roundLensFormula z=p := by
  intro p hp
  rcases hp with ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
  let x := 2*p.1-1
  let t := 1-x^2
  have ht : 0≤t := by dsimp [t,x]; nlinarith
  by_cases ht0 : t=0
  · have hy : p.2=0 := by dsimp [t,x] at ht0; nlinarith
    let z : ℂ := ⟨x,0⟩
    refine ⟨z,(disk_iff_squares z).mpr ?_,?_⟩
    · change x^2+(0:ℝ)^2≤1
      dsimp [t] at ht0
      nlinarith
    · apply Prod.ext
      · change (1+x)/2=p.1
        dsimp [x]; ring
      · change (1-x^2+0*Real.sqrt (1-x^2))/8=p.2
        dsimp [t] at ht0
        rw [hy]
        nlinarith
  · have htp : 0<t := lt_of_le_of_ne ht (Ne.symm ht0)
    let s := Real.sqrt t
    have hs : 0< s := Real.sqrt_pos.mpr htp
    have hsq : s^2=t := Real.sq_sqrt ht
    let b := (8*p.2-t)/s
    have hb1 : -s≤b := by
      apply (le_div_iff₀ hs).mpr
      nlinarith
    have hb2 : b≤ s := by
      apply (div_le_iff₀ hs).mpr
      dsimp [t,x] at *
      nlinarith
    have hb : b^2≤t := by
      nlinarith [mul_nonneg (by linarith : 0≤ s-b) (by linarith : 0≤ s+b)]
    let z : ℂ := ⟨x,b⟩
    refine ⟨z,(disk_iff_squares z).mpr ?_,?_⟩
    · change x^2+b^2≤1
      dsimp [t] at hb
      linarith
    · apply Prod.ext
      · change (1+x)/2=p.1
        dsimp [x]; ring
      · change (t+b*s)/8=p.2
        have he : b*s=8*p.2-t := div_mul_cancel₀ _ hs.ne'
        linarith

theorem lens_mem_interior_iff (p : Plane) :
    p∈interior lens ↔ 0<p.2 ∧ p.2<p.1*(1-p.1) := by
  constructor
  · intro hp
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hup : (p.1,p.2+r/2)∈ball p r := by
      simp only [mem_ball, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
      rw [show p.2+r/2-p.2=r/2 by ring, abs_of_pos (half_pos hr), max_eq_right (le_of_lt (half_pos hr))]
      linarith
    have hdown : (p.1,p.2-r/2)∈ball p r := by
      simp only [mem_ball, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
      rw [show p.2-r/2-p.2= -(r/2) by ring, abs_neg, abs_of_pos (half_pos hr), max_eq_right (le_of_lt (half_pos hr))]
      linarith
    have hu := hball hup
    have hd := hball hdown
    exact ⟨by linarith [hd.2.1], by linarith [hu.2.2]⟩
  · intro hp
    let O : Set Plane := {q | 0<q.2 ∧ q.2<q.1*(1-q.1)}
    have hO : IsOpen O := (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_fst.mul (continuous_const.sub continuous_fst)))
    apply mem_interior.mpr
    refine ⟨O,?_,hO,hp⟩
    intro q hq
    change 0<q.2 ∧ q.2<q.1*(1-q.1) at hq
    exact ⟨⟨by nlinarith [sq_nonneg q.1, hq.1, hq.2],by nlinarith [sq_nonneg (q.1-1), hq.1, hq.2]⟩,hq.1.le,hq.2.le⟩

theorem roundLensFormula_interior_iff (z : ℂ) (hz : z∈closedBall (0:ℂ) 1) :
    z∈ball (0:ℂ) 1 ↔ roundLensFormula z∈interior lens := by
  rw [openDisk_iff_squares, lens_mem_interior_iff]
  have hb := (disk_iff_squares z).mp hz
  let s := Real.sqrt (1-z.re^2)
  have ht : 0≤1-z.re^2 := by nlinarith [sq_nonneg z.im]
  have hs0 : 0≤ s := Real.sqrt_nonneg _
  have hsq : s^2=1-z.re^2 := Real.sq_sqrt ht
  change z.re^2+z.im^2<1 ↔ 0<(1-z.re^2+z.im*s)/8 ∧
    (1-z.re^2+z.im*s)/8<((1+z.re)/2)*(1-(1+z.re)/2)
  constructor
  · intro h
    have hs : 0< s := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg z.im])
    have hl : -s<z.im := by nlinarith [sq_nonneg (z.im+s)]
    have hu : z.im< s := by nlinarith [sq_nonneg (z.im-s)]
    constructor
    · nlinarith [mul_pos (by linarith : 0<z.im+s) hs]
    · nlinarith [mul_pos (by linarith : 0< s-z.im) hs]
  · intro h
    have hs : 0< s := by
      by_contra hn
      have he : s=0 := by linarith
      rw [he] at hsq h
      nlinarith [h.1]
    have hl : -s<z.im := (mul_lt_mul_iff_right₀ hs).mp (by nlinarith [h.1])
    have hu : z.im< s := (mul_lt_mul_iff_right₀ hs).mp (by nlinarith [h.2])
    nlinarith [mul_pos (by linarith : 0< s-z.im) (by linarith : 0< s+z.im)]

/-- The compact-to-Hausdorff homeomorphism has exactly the original formula. -/
def roundLensHomeomorph : (closedBall (0:ℂ) 1) ≃ₜ Lens := by
  let f : (closedBall (0:ℂ) 1) → Lens := fun z => ⟨roundLensFormula z,roundLensFormula_mem_lens z z.property⟩
  have hf : Bijective f := by
    constructor
    · intro z w h
      apply Subtype.ext
      exact roundLensFormula_injOn z.property w.property (congrArg Subtype.val h)
    · intro p
      obtain ⟨z,hz,hval⟩ := roundLensFormula_surj p p.property
      exact ⟨⟨z,hz⟩,Subtype.ext hval⟩
  let e := Equiv.ofBijective f hf
  have hc : Continuous e := (roundLensFormula_continuous.comp continuous_subtype_val).subtype_mk _
  exact hc.homeoOfEquivCompactToT2

theorem roundLensHomeomorphTarget_holds : roundLensHomeomorphTarget := by
  refine ⟨roundLensFormula_continuous,roundLensHomeomorph,fun _ => rfl,?_⟩
  intro z
  exact roundLensFormula_interior_iff z z.property

end Poincare4D.ActualRoundLensSource
