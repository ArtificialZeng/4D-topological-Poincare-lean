import R11FSanity
import R11FGlue

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology
open scoped ContinuousMap unitInterval
open ReferenceWhitneyIsotopy

private abbrev r : ℝ := 1/2
private abbrev phase (t : unitInterval) := 2 * Real.pi * t.val

private def halfCircle : C(unitInterval,ℂ) :=
  ⟨fun t => (r : ℂ) * (Circle.exp (phase t) : ℂ),
    continuous_const.mul (continuous_subtype_val.comp
      (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)))⟩

private theorem circlePhase_surjective : Surjective (fun t : unitInterval => Circle.exp (phase t)) := by
  intro z
  let a := (z : ℂ).arg
  have hlo : -Real.pi < a := Complex.neg_pi_lt_arg _
  have hhi : a ≤ Real.pi := Complex.arg_le_pi _
  have hp : 0 < 2 * Real.pi := by positivity
  by_cases ha : 0 ≤ a
  · let t : unitInterval := ⟨a / (2 * Real.pi),div_nonneg ha hp.le,
      (div_le_iff₀ hp).2 (by nlinarith [Real.pi_pos])⟩
    refine ⟨t,?_⟩
    change Circle.exp (phase t) = z
    have ht : phase t = a := by change 2 * Real.pi * (a / (2 * Real.pi)) = a; field_simp
    rw [ht]
    exact Circle.exp_arg z
  · let t : unitInterval := ⟨(a + 2 * Real.pi) / (2 * Real.pi),
      div_nonneg (by linarith [Real.pi_pos]) hp.le,
      (div_le_iff₀ hp).2 (by linarith [le_of_not_ge ha])⟩
    refine ⟨t,?_⟩
    change Circle.exp (phase t) = z
    have ht : phase t = a + 2 * Real.pi := by
      change 2 * Real.pi * ((a + 2 * Real.pi) / (2 * Real.pi)) = _
      field_simp
    rw [ht,Circle.periodic_exp a]
    exact Circle.exp_arg z

/-- A genuine positive-radius, once-around root for the reference model. -/
def modelRoot : RootRead r where
  positive := by norm_num
  root := halfCircle
  norm_root := by
    intro t
    change ‖(r : ℂ) * (Circle.exp (phase t) : ℂ)‖ = r
    rw [norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
    ring
  covers := by
    intro z hz
    let q : Circle := ⟨2*z,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_mul, hz]
      norm_num [r])⟩
    obtain ⟨t,ht⟩ := circlePhase_surjective q
    refine ⟨t,?_⟩
    change (r : ℂ) * (Circle.exp (phase t) : ℂ) = z
    calc
      _ = (r : ℂ) * (q : ℂ) := congrArg (fun w : Circle => (r : ℂ) * (w : ℂ)) ht
      _ = z := by change (r : ℂ) * (2*z) = z; unfold r; push_cast; ring
  closed := by
    change (r : ℂ) * (Circle.exp (2 * Real.pi * 0) : ℂ) =
      (r : ℂ) * (Circle.exp (2 * Real.pi * 1) : ℂ)
    rw [mul_zero,mul_one, ← zero_add (2 * Real.pi),Circle.periodic_exp 0]
  simple := by
    intro t ht s hs h
    have hr : (r : ℂ) ≠ 0 := by norm_num
    have hphase : Circle.exp (phase t) = Circle.exp (phase s) :=
      Subtype.ext (mul_left_cancel₀ hr h)
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp hphase
    have hp : 0 < 2 * Real.pi := by positivity
    have he : t.val - s.val = (m : ℝ) := by
      change 2*Real.pi*t.val = 2*Real.pi*s.val + (m:ℝ)*(2*Real.pi) at hm
      apply mul_left_cancel₀ hp.ne'
      linarith only [hm]
    have hmlo : (-1 : ℤ) < m := by
      have hh : (-1 : ℝ) < (m : ℝ) := by linarith [t.property.1,show s.val < 1 from hs]
      exact_mod_cast hh
    have hmhi : m < 1 := by
      have hh : (m : ℝ) < 1 := by linarith [s.property.1,show t.val < 1 from ht]
      exact_mod_cast hh
    have hm0 : m = 0 := by omega
    apply Subtype.ext
    rw [hm0,Int.cast_zero,sub_eq_zero] at he
    exact he

/-- The model chart yields a compact product with two independent normal
coordinates. Its attached annulus is the image of the literal radial source. -/
structure ActiveMarkedModel where
  param : (ℂ × ℂ) ≃ₜ Standard
  coreShadow : CoreShadowInput Standard r
  exact_root : coreShadow.root = modelRoot
  core_read : ∀ z : disk r, coreShadow.core z = param (z.val,0)
  shadow_read : ∀ st, coreShadow.shadow st = param (modelRoot.radial st,0)
  body_read : (fun z : ℂ => param (z,0)) '' closedBall 0 1 = referenceDisk
  boundary_read : (fun z : ℂ => param (z,0)) '' sphere 0 1 = referenceDisk ∩ (modelD ∪ modelA)
  normal_read : ∀ z w : ℂ, coordN (param (z,w)) 2 = w.re ∧ coordN (param (z,w)) 3 = w.im
  returnedProduct : C(disk r × disk r,Standard)
  returned_read : ∀ z, returnedProduct z = param (z.1.val,z.2.val)
  returned_embedding : IsClosedEmbedding returnedProduct
  move : PairMove modelPair

private def modelShadow (e : (ℂ × ℂ) ≃ₜ Standard) : C(unitInterval × unitInterval,Standard) :=
  ⟨fun st => e (modelRoot.radial st,0),
    e.continuous.comp ((continuous_subtype_val.comp modelRoot.annulusMap.continuous).prodMk continuous_const)⟩

private def modelCore (e : (ℂ × ℂ) ≃ₜ Standard) : C(disk r,Standard) :=
  ⟨fun z => e (z.val,0),e.continuous.comp (continuous_subtype_val.prodMk continuous_const)⟩

private def modelCoreShadow (e : (ℂ × ℂ) ≃ₜ Standard) : CoreShadowInput Standard r where
  root := modelRoot
  core := modelCore e
  core_emb := (modelCore e).continuous.isClosedEmbedding (fun _ _ h =>
    Subtype.ext (congrArg Prod.fst (e.injective h)))
  shadow := modelShadow e
  shadow_closed := by
    intro s
    change e ((1 + (s.val : ℂ)) * modelRoot.root 0,0) =
      e ((1 + (s.val : ℂ)) * modelRoot.root 1,0)
    rw [modelRoot.closed]
  shadow_emb := by
    rintro ⟨s,t⟩ ht ⟨u,v⟩ hv h
    have hrad : modelRoot.radial (s,t) = modelRoot.radial (u,v) :=
      congrArg Prod.fst (e.injective h)
    have hnorm := congrArg norm hrad
    rw [modelRoot.radial_norm,modelRoot.radial_norm] at hnorm
    have hsu : s = u := Subtype.ext (by norm_num [r] at hnorm; linarith)
    have hs : (1 + (s.val : ℂ)) ≠ 0 := by
      have hpos : (0:ℝ) < 1 + s.val := by linarith [s.property.1]
      exact_mod_cast hpos.ne'
    change (1 + (s.val : ℂ)) * modelRoot.root t = (1 + (u.val : ℂ)) * modelRoot.root v at hrad
    rw [← hsu] at hrad
    exact Prod.ext hsu (modelRoot.simple ht hv (mul_left_cancel₀ hs hrad))
  attached := by
    intro t
    change e ((1 + (0 : ℂ)) * modelRoot.root t,0) = e (modelRoot.root t,0)
    simp
  shadow_off_core := by
    intro s t hs
    rintro ⟨z,hz⟩
    have he : z.val = modelRoot.radial (s,t) := congrArg Prod.fst (e.injective hz)
    have hn := mem_closedBall_zero_iff.mp z.property
    rw [he,modelRoot.radial_norm] at hn
    norm_num [r] at hn
    linarith

/-- The level model contains an actual cancelling pair, a whole normal product,
and the same core and shadow on one chosen chart. -/
theorem activeMarkedModel_nonempty : Nonempty ActiveMarkedModel := by
  obtain ⟨e,hbody,hboundary,hnormal⟩ := reference_disk_model
  obtain ⟨m⟩ := pairMove_nonempty modelPair
  let f : C(disk r × disk r,Standard) :=
    ⟨fun z => e (z.1.val,z.2.val),
      e.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
  have hf : IsClosedEmbedding f := f.continuous.isClosedEmbedding (fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst (e.injective h)))
      (Subtype.ext (congrArg Prod.snd (e.injective h))))
  exact ⟨⟨e,modelCoreShadow e,rfl,fun _ => rfl,fun _ => rfl,hbody,hboundary,hnormal,f,
    fun _ => rfl,hf,m⟩⟩

theorem ActiveMarkedModel.removes_both (M : ActiveMarkedModel) :
    M.move.motion 1 '' modelD ∩ modelA = ∅ ∧
    M.move.motion 1 (whitneyPt 4 (-1)) ≠ whitneyPt 4 (-1) := by
  refine ⟨?_,M.move.first_moves⟩
  rw [M.move.result,ActualAdaptedWhitneyMove.standard_intersection,sdiff_self]

end Poincare4D.R11F
