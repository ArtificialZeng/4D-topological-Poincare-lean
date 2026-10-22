import WholeCollarTarget
import Mathlib.Topology.Maps.Basic

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped unitInterval
namespace Poincare4D.WholeWhitneyCollar
open WhiskeredWhitney ActualWhitneyCircle

abbrev Square := unitInterval×unitInterval

/-- Both vertical sides of this compact square collapse to the two vertices. -/
def squareLens (p : Square) : Lens :=
  ⟨(p.1,p.2.val*(p.1.val*(1-p.1.val))),p.1.property,
    mul_nonneg p.2.property.1 (mul_nonneg p.1.property.1 (sub_nonneg.mpr p.1.property.2)),
    mul_le_of_le_one_left (mul_nonneg p.1.property.1 (sub_nonneg.mpr p.1.property.2)) p.2.property.2⟩

theorem continuous_squareLens : Continuous squareLens := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_snd).mul
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))))

theorem squareLens_surjective : Surjective squareLens := by
  intro z
  let t : unitInterval := ⟨z.val.1,z.property.1⟩
  let w : ℝ := t.val*(1-t.val)
  have hw : 0≤w := mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
  by_cases hw0 : w=0
  · have hz0 : z.val.2=0 := by have hz:=z.property.2; change 0≤z.val.2 ∧ z.val.2≤w at hz; linarith
    refine ⟨(t,0),Subtype.ext (Prod.ext rfl ?_)⟩
    change (0:ℝ)*w=z.val.2
    rw [zero_mul,hz0]
  · have hp : 0<w := lt_of_le_of_ne hw (Ne.symm hw0)
    let u : unitInterval := ⟨z.val.2/w,div_nonneg z.property.2.1 hw,
      (div_le_one hp).mpr z.property.2.2⟩
    refine ⟨(t,u),Subtype.ext (Prod.ext rfl ?_)⟩
    change (z.val.2/w)*w=z.val.2
    exact div_mul_cancel₀ _ hw0

def squareDisk (p : Square) : ClosedDisk :=
  ⟨⟨2*p.1.val-1,(1-2*p.2.val)*Real.sqrt (1-(2*p.1.val-1)^2)⟩,by
    simp only [mem_closedBall,dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_mk]
    have hw : 0≤1-(2*p.1.val-1)^2 := by nlinarith [p.1.property.1,p.1.property.2]
    have hu : (1-2*p.2.val)^2≤1 := by nlinarith [p.2.property.1,p.2.property.2]
    have hm := mul_le_mul_of_nonneg_right hu (sq_nonneg (Real.sqrt (1-(2*p.1.val-1)^2)))
    nlinarith [Real.sq_sqrt hw]⟩

theorem continuous_squareDisk : Continuous squareDisk := by
  apply Continuous.subtype_mk
  change Continuous (fun p : Square => (⟨2*p.1.val-1,
    (1-2*p.2.val)*Real.sqrt (1-(2*p.1.val-1)^2)⟩ : ℂ))
  have hx : Continuous (fun p : Square=>2*p.1.val-1) := by fun_prop
  have hy : Continuous (fun p : Square=>(1-2*p.2.val)*Real.sqrt (1-(2*p.1.val-1)^2)) := by fun_prop
  have hh := (Complex.continuous_ofReal.comp hx).add
    ((Complex.continuous_ofReal.comp hy).mul (continuous_const (y:=Complex.I)))
  convert hh using 1
  funext p
  apply Complex.ext <;> simp

theorem squareDisk_surjective : Surjective squareDisk := by
  intro z
  have hn : ‖z.val‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using z.property
  have hxy : z.val.re^2+z.val.im^2≤1 := by
    have h := (sq_le_sq₀ (norm_nonneg z.val) zero_le_one).mpr hn
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h
    nlinarith
  have hx : -1≤z.val.re ∧ z.val.re≤1 := by
    have hh := (Complex.abs_re_le_norm z.val).trans hn
    exact abs_le.mp hh
  let t : unitInterval := ⟨(z.val.re+1)/2,by constructor <;> linarith [hx.1,hx.2]⟩
  have htx : 2*t.val-1=z.val.re := by dsimp [t]; ring
  let w : ℝ := Real.sqrt (1-z.val.re^2)
  have hw : 0≤w := Real.sqrt_nonneg _
  have hw2 : w^2=1-z.val.re^2 := Real.sq_sqrt (by nlinarith [sq_nonneg z.val.im])
  have hy : -w≤z.val.im ∧ z.val.im≤w := by constructor <;> nlinarith
  by_cases hw0 : w=0
  · have hy0 : z.val.im=0 := by rw [hw0] at hy; linarith [hy.1,hy.2]
    refine ⟨(t,0),Subtype.ext (Complex.ext htx ?_)⟩
    change (1-2*(0:unitInterval).val)*Real.sqrt (1-(2*t.val-1)^2)=z.val.im
    rw [htx]
    change (1-2*(0:unitInterval).val)*w=z.val.im
    rw [hw0,hy0,mul_zero]
  · have hp : 0<w := lt_of_le_of_ne hw (Ne.symm hw0)
    have hdiv : -1≤z.val.im/w ∧ z.val.im/w≤1 := by
      constructor
      · apply (le_div_iff₀ hp).mpr
        simpa only [neg_one_mul] using hy.1
      · apply (div_le_iff₀ hp).mpr
        simpa only [one_mul] using hy.2
    let u : unitInterval := ⟨(1-z.val.im/w)/2,by constructor <;> linarith [hdiv.1,hdiv.2]⟩
    refine ⟨(t,u),Subtype.ext (Complex.ext htx ?_)⟩
    change (1-2*u.val)*Real.sqrt (1-(2*t.val-1)^2)=z.val.im
    rw [htx]
    change (1-2*((1-z.val.im/w)/2))*w=z.val.im
    field_simp
    ring

/-- The two quotient parametrizations have EXACTLY the same fibers. This
proves the source comparison, including its singular vertex behavior. -/
theorem square_fibers (p q : Square) : squareLens p=squareLens q ↔ squareDisk p=squareDisk q := by
  have htL (h : squareLens p=squareLens q) : p.1=q.1 :=
    Subtype.ext (congrArg (fun z : Lens=>z.val.1) h)
  have htD (h : squareDisk p=squareDisk q) : p.1=q.1 := by
    apply Subtype.ext
    have he := congrArg (fun z : ClosedDisk=>z.val.re) h
    change 2*p.1.val-1=2*q.1.val-1 at he
    linarith
  suffices hs : ∀ (t u v : unitInterval), squareLens (t,u)=squareLens (t,v) ↔
      squareDisk (t,u)=squareDisk (t,v) by
    constructor
    · intro h
      rcases p with ⟨t,u⟩; rcases q with ⟨s,v⟩
      have he := htL h
      dsimp at he
      subst s
      exact (hs t u v).mp h
    · intro h
      rcases p with ⟨t,u⟩; rcases q with ⟨s,v⟩
      have he := htD h
      dsimp at he
      subst s
      exact (hs t u v).mpr h
  intro t u v
  let w : ℝ := t.val*(1-t.val)
  let k : ℝ := Real.sqrt (1-(2*t.val-1)^2)
  have hw : 0≤w := mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
  have hk2 : k^2=4*w := by
    have hs : 0≤1-(2*t.val-1)^2 := by nlinarith [t.property.1,t.property.2]
    dsimp [k,w]
    rw [Real.sq_sqrt hs]
    ring
  by_cases hw0 : w=0
  · have hk0 : k=0 := by rw [hw0,mul_zero] at hk2; exact sq_eq_zero_iff.mp hk2
    have hl : squareLens (t,u)=squareLens (t,v) := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      change u.val*w=v.val*w
      rw [hw0,mul_zero,mul_zero]
    have hd : squareDisk (t,u)=squareDisk (t,v) := by
      apply Subtype.ext
      apply Complex.ext
      · rfl
      change (1-2*u.val)*k=(1-2*v.val)*k
      rw [hk0,mul_zero,mul_zero]
    exact iff_of_true hl hd
  · have hk0 : k≠0 := by intro he; rw [he,zero_pow (by decide)] at hk2; exact hw0 (by linarith)
    constructor
    · intro h
      have he := congrArg (fun z : Lens=>z.val.2) h
      change u.val*w=v.val*w at he
      have huv : u=v := Subtype.ext (mul_right_cancel₀ hw0 he)
      rw [huv]
    · intro h
      have he := congrArg (fun z : ClosedDisk=>z.val.im) h
      change (1-2*u.val)*k=(1-2*v.val)*k at he
      have hh := mul_right_cancel₀ hk0 he
      have huv : u=v := Subtype.ext (by linarith)
      rw [huv]

instance lensCompactSpace : CompactSpace Lens := by
  have hr : range squareLens=univ := range_eq_univ.mpr squareLens_surjective
  rw [←isCompact_univ_iff,←hr]
  simpa only [image_univ] using isCompact_univ.image continuous_squareLens

/-- Explicit compact quotient descent; no unproved boundary reparametrization
or smoothness at the two vertices is used. -/
theorem exists_lens_disk_comparison :
    ∃ E : Lens ≃ₜ ClosedDisk, ∀ p : Square, E (squareLens p)=squareDisk p := by
  let f : Lens→ClosedDisk := fun z=>squareDisk (surjInv squareLens_surjective z)
  have he (p : Square) : f (squareLens p)=squareDisk p := by
    apply (square_fibers _ _).mp
    exact surjInv_eq squareLens_surjective (squareLens p)
  have hq : Topology.IsQuotientMap squareLens :=
    continuous_squareLens.isClosedMap.isQuotientMap continuous_squareLens squareLens_surjective
  have hc : Continuous f := hq.continuous_iff.mpr (by
    have hh : f ∘ squareLens=squareDisk := funext he
    rw [hh]
    exact continuous_squareDisk)
  have hi : Injective f := by
    intro z w hzw
    obtain ⟨p,rfl⟩ := squareLens_surjective z
    obtain ⟨q,rfl⟩ := squareLens_surjective w
    exact (square_fibers p q).mpr (by rwa [he,he] at hzw)
  have hs : Surjective f := by
    intro z
    obtain ⟨p,rfl⟩ := squareDisk_surjective z
    exact ⟨squareLens p,he p⟩
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=e) hc,he⟩

theorem sourceComparisonTarget_holds : sourceComparisonTarget := by
  obtain ⟨E,he⟩ := exists_lens_disk_comparison
  refine ⟨E,?_,?_⟩
  · intro t
    refine ⟨semicirclePoint t true,?_,circleTime_semicirclePoint t true,Real.sqrt_nonneg _⟩
    have hh : squareLens (t,0)=lensDiam t := by apply Subtype.ext; simp [squareLens,lensDiam,diam]
    rw [←hh,he]
    apply Subtype.ext
    norm_num [squareDisk,semicirclePoint]
  · intro t
    refine ⟨semicirclePoint t false,?_,circleTime_semicirclePoint t false,neg_nonpos.mpr (Real.sqrt_nonneg _)⟩
    have hh : squareLens (t,1)=lensUpper t := by apply Subtype.ext; simp [squareLens,lensUpper,upper]
    rw [←hh,he]
    apply Subtype.ext
    norm_num [squareDisk,semicirclePoint]

end Poincare4D.WholeWhitneyCollar
