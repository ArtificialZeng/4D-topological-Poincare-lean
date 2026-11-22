import ActualWhiteheadCrossingFibers

noncomputable section
set_option autoImplicit false
open Set Function Topology Filter Real Metric

namespace Poincare4D.ActualDesignDatum
open BingShrinking.Whitehead

def crossingDepthInterval : Set ℝ := Ioo (-(1/2)) (1/2)

def standardCrossingBox (δ : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  crossingOpenSquare δ ×ˢ crossingDepthInterval

def actualCrossingBox (b : Bool) (u δ : ℝ) : Set (Real.Angle × ℂ) :=
  annularSignedProjection b ⁻¹' originalCrossingBase u δ ∩
    (fun x : Real.Angle × ℂ => x.2.im) ⁻¹' crossingDepthInterval

theorem actualCrossingBox_open (b : Bool) (u δ : ℝ) :
    IsOpen (actualCrossingBox b u δ) :=
  ((originalCrossingBase_open u δ).preimage (continuous_annularSignedProjection b)).inter
    (isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_snd))

theorem actualCrossingBoxes_disjoint {b : Bool} {d₁ d₂ : ℝ}
    (h₁ : OriginalCrossingRoom b 1 d₁) (h₂ : OriginalCrossingRoom b (-1) d₂) :
    Disjoint (actualCrossingBox b 1 d₁) (actualCrossingBox b (-1) d₂) :=
  Set.disjoint_left.mpr (fun _ hp hq => (Set.disjoint_left.mp
    (originalCrossingBases_disjoint h₁ h₂)) hp.1 hq.1)

def crossingPhysicalRead (b : Bool) (u : ℝ) (x : Real.Angle × ℂ) : (ℝ × ℝ) × ℝ :=
  (crossingRealRead u (annularSignedProjection b x),x.2.im)

def crossingPhysicalWrite (b : Bool) (u : ℝ) (q : (ℝ × ℝ) × ℝ) : Real.Angle × ℂ :=
  let p := crossingBaseWrite u q.1
  (p.1,Complex.mk (p.2-(if b then -q.2 else q.2)/2) q.2)

theorem crossingPhysicalWrite_im (b : Bool) (u : ℝ) (q : (ℝ × ℝ) × ℝ) :
    (crossingPhysicalWrite b u q).2.im = q.2 := rfl

theorem annularSignedProjection_formula (b : Bool) (x : Real.Angle × ℂ) :
    annularSignedProjection b x = (x.1,x.2.re+(if b then -x.2.im else x.2.im)/2) := by
  cases b <;> simp [annularSignedProjection,annularProjection,annularMirror,
    Complex.conj_re,Complex.conj_im]

theorem crossingPhysicalWrite_projection (b : Bool) (u : ℝ) (q : (ℝ × ℝ) × ℝ) :
    annularSignedProjection b (crossingPhysicalWrite b u q) = crossingBaseWrite u q.1 := by
  rw [annularSignedProjection_formula]
  refine Prod.ext rfl ?_
  change (crossingBaseWrite u q.1).2-(if b then -q.2 else q.2)/2+
    (if b then -q.2 else q.2)/2 = _
  exact sub_add_cancel _ _

theorem eq_of_annularSignedProjection_of_im {b : Bool} {x y : Real.Angle × ℂ}
    (h : annularSignedProjection b x = annularSignedProjection b y) (hDepth : x.2.im = y.2.im) :
    x = y := by
  rw [annularSignedProjection_formula,annularSignedProjection_formula] at h
  have h₂ := congrArg Prod.snd h
  simp only at h₂
  rw [hDepth] at h₂
  have h₁ := congrArg (fun q : Real.Angle × ℝ => q.1) h
  exact Prod.ext h₁ (Complex.ext (add_right_cancel h₂) hDepth)

theorem continuous_crossingPhysicalWrite (b : Bool) (u : ℝ) :
    Continuous (crossingPhysicalWrite b u) := by
  have h := (continuous_crossingBaseWrite u).comp
    (continuous_fst : Continuous (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ))
  have hz : Continuous (fun q : (ℝ × ℝ) × ℝ => (if b then -q.2 else q.2)/2) := by
    cases b
    · exact continuous_snd.div_const 2
    · exact continuous_snd.neg.div_const 2
  have hc := ((continuous_snd.comp h).sub hz).prodMk continuous_snd
  exact (continuous_fst.comp h).prodMk (Complex.equivRealProdCLM.symm.continuous.comp hc)

theorem crossingPhysicalWrite_norm_lt {b : Bool} {u δ : ℝ}
    (h : OriginalCrossingRoom b u δ) {q : (ℝ × ℝ) × ℝ} (hq : q ∈ standardCrossingBox δ) :
    ‖(crossingPhysicalWrite b u q).2‖ < 2 := by
  have hY : |(crossingBaseWrite u q.1).2| < 1/4 :=
    abs_lt.mpr (h.height q.1 (crossingOpenSquare_subset_closed δ hq.1))
  have hd : |q.2| < 1/2 := abs_lt.mpr hq.2
  let v : ℝ := if b then -q.2 else q.2
  have hv : |v| = |q.2| := by cases b <;> simp [v]
  have he := abs_sub ((crossingBaseWrite u q.1).2) (v/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),hv] at he
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  change |(crossingBaseWrite u q.1).2-v/2|+|q.2| < 2
  linarith

theorem crossingPhysicalWrite_mem (b : Bool) (u δ : ℝ) {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ standardCrossingBox δ) : crossingPhysicalWrite b u q ∈ actualCrossingBox b u δ := by
  refine ⟨?_,hq.2⟩
  change annularSignedProjection b (crossingPhysicalWrite b u q) ∈ originalCrossingBase u δ
  rw [crossingPhysicalWrite_projection]
  exact ⟨q.1,hq.1,rfl⟩

theorem crossingPhysicalRead_write {b : Bool} {u δ : ℝ} (h : OriginalCrossingRoom b u δ)
    {q : (ℝ × ℝ) × ℝ} (hq : q ∈ standardCrossingBox δ) :
    crossingPhysicalRead b u (crossingPhysicalWrite b u q) = q := by
  unfold crossingPhysicalRead
  rw [crossingPhysicalWrite_projection,crossingRealRead_write
    (h.angle q.1 (crossingOpenSquare_subset_closed δ hq.1)),crossingPhysicalWrite_im]

theorem crossingPhysicalRead_mem {b : Bool} {u δ : ℝ} (h : OriginalCrossingRoom b u δ)
    {x : Real.Angle × ℂ} (hx : x ∈ actualCrossingBox b u δ) :
    crossingPhysicalRead b u x ∈ standardCrossingBox δ := by
  obtain ⟨p,hp,he⟩ := hx.1
  refine ⟨?_,hx.2⟩
  change crossingRealRead u (annularSignedProjection b x) ∈ crossingOpenSquare δ
  rw [← he,crossingRealRead_write (h.angle p (crossingOpenSquare_subset_closed δ hp))]
  exact hp

theorem crossingPhysicalWrite_read {b : Bool} {u δ : ℝ} (h : OriginalCrossingRoom b u δ)
    {x : Real.Angle × ℂ} (hx : x ∈ actualCrossingBox b u δ) :
    crossingPhysicalWrite b u (crossingPhysicalRead b u x) = x := by
  obtain ⟨p,hp,he⟩ := hx.1
  apply eq_of_annularSignedProjection_of_im
  · rw [crossingPhysicalWrite_projection]
    change crossingBaseWrite u (crossingRealRead u (annularSignedProjection b x)) = _
    rw [← he,crossingRealRead_write (h.angle p (crossingOpenSquare_subset_closed δ hp))]
  · rfl

private theorem principalAngleRead_continuousAt {θ : Real.Angle}
    (hθ : θ ≠ ((-π : ℝ) : Real.Angle)) : ContinuousAt Real.Angle.toReal θ :=
  continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIoc (2*π) (-π) hθ)

theorem crossingPhysicalRead_continuousOn {b : Bool} {u δ : ℝ} (h : OriginalCrossingRoom b u δ) :
    ContinuousOn (crossingPhysicalRead b u) (actualCrossingBox b u δ) := by
  intro x hx
  obtain ⟨p,hp,he⟩ := hx.1
  let r := ((crossingStraighten u).symm p).1
  have hroom : r ∈ originalStraightRoom := h.angle p (crossingOpenSquare_subset_closed δ hp)
  have he₁ : (r : Real.Angle) = x.1 := by
    have hi := congrArg Prod.fst he
    exact hi
  have hxnon : x.1 ≠ ((-π : ℝ) : Real.Angle) := by
    intro hn
    have ha := he₁.trans hn
    rw [Real.Angle.coe_neg,Real.Angle.neg_coe_pi] at ha
    have hab := congrArg Real.Angle.toReal ha
    rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [hroom.1,pi_gt'],
      by linarith [hroom.2,pi_gt']⟩,
      Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [pi_gt'],le_rfl⟩] at hab
    linarith [hroom.2,pi_gt']
  have h₁ : ContinuousAt (fun x : Real.Angle × ℂ => x.1.toReal) x :=
    (principalAngleRead_continuousAt hxnon).comp continuous_fst.continuousAt
  have h₂ : ContinuousAt (fun x : Real.Angle × ℂ => (annularSignedProjection b x).2) x :=
    (continuous_snd.comp (continuous_annularSignedProjection b)).continuousAt
  have hc : ContinuousAt (fun x : Real.Angle × ℂ => crossingRealRead u (annularSignedProjection b x)) x :=
    (crossingStraighten u).continuous.continuousAt.comp (h₁.prodMk h₂)
  exact (hc.prodMk (Complex.continuous_im.comp continuous_snd).continuousAt).continuousWithinAt

/-- Actual open ambient crossing box, with the original physical depth. -/
def actualCrossingBoxChart {b : Bool} {u δ : ℝ} (h : OriginalCrossingRoom b u δ) :
    actualCrossingBox b u δ ≃ₜ standardCrossingBox δ where
  toFun x := ⟨crossingPhysicalRead b u x,crossingPhysicalRead_mem h x.property⟩
  invFun q := ⟨crossingPhysicalWrite b u q,crossingPhysicalWrite_mem b u δ q.property⟩
  left_inv x := Subtype.ext (crossingPhysicalWrite_read h x.property)
  right_inv q := Subtype.ext (crossingPhysicalRead_write h q.property)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
    (crossingPhysicalRead_continuousOn h)).subtype_mk _
  continuous_invFun := ((continuous_crossingPhysicalWrite b u).comp continuous_subtype_val).subtype_mk _

end Poincare4D.ActualDesignDatum
