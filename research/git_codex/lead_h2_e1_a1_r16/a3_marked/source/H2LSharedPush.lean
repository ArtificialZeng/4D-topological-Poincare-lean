import H2LSharedFlat

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff

namespace Poincare4D.H2L

private def clipSlit (r k s : ℝ) : ℝ := min k (min r (max 0 (2*r-|s|)))

private theorem clipSlit_nonneg {r k : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) (s : ℝ) :
    0 ≤ clipSlit r k s := le_min hk (le_min hr (le_max_left _ _))

private theorem clipSlit_le (r k s : ℝ) : clipSlit r k s ≤ r :=
  (min_le_right _ _).trans (min_le_left _ _)

private theorem clipSlit_inside {r k s : ℝ} (hk : k ≤ r) (hs : |s| ≤ r) : clipSlit r k s = k := by
  exact min_eq_left (le_min hk (hk.trans (le_trans (by linarith) (le_max_right _ _))))

private theorem clipSlit_outside {r k s : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) (hs : 2*r ≤ |s|) :
    clipSlit r k s = 0 := by
  unfold clipSlit
  rw [max_eq_left (sub_nonpos.2 hs),min_eq_right hr,min_eq_right hk]

private theorem lowerFiber_strict {r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hk' : k ≤ r) :
    StrictMono (fun s : ℝ => s-k*rimGate r s) := by
  intro x y hxy
  let d := (y-x)/(4*r)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.2 hxy.le) (by positivity)
  have ha : 2-|y|/(4*r) ≤ 2-|x|/(4*r)+d := by
    have hab := (abs_sub_abs_le_abs_sub x y).trans_eq (abs_of_neg (sub_neg.2 hxy))
    have hdiv := div_le_div_of_nonneg_right hab (show 0 ≤ 4*r by positivity)
    rw [sub_div,neg_sub] at hdiv
    linarith
  have hg : rimGate r y ≤ rimGate r x+d := by
    unfold rimGate
    rw [← max_add_add_right,← min_add_add_right]
    exact max_le_max (by linarith) (min_le_min (by linarith) ha)
  have hc := mul_le_mul_of_nonneg_left hg hk
  have hm := mul_le_mul_of_nonneg_right hk' hd
  have hquarter : r*d = (y-x)/4 := by dsimp [d]; field_simp
  rw [hquarter] at hm
  dsimp
  nlinarith only [hc,hm,hxy]

private def slitH {r : ℝ} (hr : 0 < r) (q : unitInterval × (ℝ × ℝ)) : ℝ × ℝ :=
  (q.2.1-(q.1:ℝ)*clipSlit r (slitInverse hr |q.2.2|) q.2.2*rimGate r q.2.1,q.2.2)

private def slitV (r : ℝ) (q : unitInterval × (ℝ × ℝ)) : ℝ × ℝ :=
  (q.2.1,q.2.2-(q.1:ℝ)*clipSlit r (slitProfile r (-q.2.1)) q.2.1*rimGate r q.2.2)

/-- The same ambient motion acts on both halves. Their shared interface
is retained, and the exterior between their rounded boundaries is a slit. -/
def sharedCutPush {r : ℝ} (hr : 0 < r) (q : unitInterval × (ℝ × ℝ)) : ℝ × ℝ :=
  slitV r (q.1,slitH hr q)

theorem sharedCutPush_continuous {r : ℝ} (hr : 0 < r) : Continuous (sharedCutPush hr) := by
  have hinv : Continuous (slitInverse hr : ℝ → ℝ) := (slitInverse hr).continuous
  have hprofile := (slitProfile_smooth r).continuous
  unfold sharedCutPush slitV slitH rimGate clipSlit
  fun_prop

@[simp] theorem sharedCutPush_start {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) :
    sharedCutPush hr (0,p) = p := by simp [sharedCutPush,slitV,slitH]

private theorem slitH_injective {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    Injective (fun p => slitH hr (t,p)) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  have hy : y = y' := congrArg Prod.snd h
  subst y'
  have h₀ := clipSlit_nonneg hr.le (slitInverse_abs_nonneg hr y) y
  have h₁ := mul_le_of_le_one_left h₀ t.property.2
  have hx : x = x' := (lowerFiber_strict hr (mul_nonneg t.property.1 h₀)
    (h₁.trans (clipSlit_le _ _ _))).injective (congrArg Prod.fst h)
  exact Prod.ext hx rfl

private theorem slitV_injective {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    Injective (fun p => slitV r (t,p)) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  have hx : x = x' := congrArg Prod.fst h
  subst x'
  have h₀ := clipSlit_nonneg hr.le (slitProfile_nonneg hr (-x)) x
  have h₁ := mul_le_of_le_one_left h₀ t.property.2
  have hy : y = y' := (lowerFiber_strict hr (mul_nonneg t.property.1 h₀)
    (h₁.trans (clipSlit_le _ _ _))).injective (congrArg Prod.snd h)
  exact Prod.ext rfl hy

theorem sharedCutPush_injective {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    Injective (fun p => sharedCutPush hr (t,p)) :=
  (slitV_injective hr t).comp (slitH_injective hr t)

theorem sharedCutPush_fixed {r : ℝ} (hr : 0 < r) (t : unitInterval) (p : ℝ × ℝ)
    (hp : 8*r ≤ |p.1| ∨ 8*r ≤ |p.2|) : sharedCutPush hr (t,p) = p := by
  unfold sharedCutPush
  obtain h | h := hp
  · have hh : slitH hr (t,p) = p := by
      apply Prod.ext <;> simp [slitH,rimGate_zero hr h]
    rw [hh]
    apply Prod.ext <;> simp [slitV,
      clipSlit_outside hr.le (slitProfile_nonneg hr _) (show 2*r ≤ |p.1| by linarith)]
  · have hh : slitH hr (t,p) = p := by
      apply Prod.ext <;> simp [slitH,
        clipSlit_outside hr.le (slitInverse_abs_nonneg hr _) (show 2*r ≤ |p.2| by linarith)]
    rw [hh]
    apply Prod.ext <;> simp [slitV,rimGate_zero hr h]

private def slitPreimage {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) : ℝ × ℝ :=
  let b := p.2 + slitProfile r (-p.1)
  (p.1+slitInverse hr |b|,b)

private theorem slitPreimage_push {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ} (hp : p ∈ rimSquare r) :
    sharedCutPush hr (1,slitPreimage hr p) = p := by
  let d := slitProfile r (-p.1)
  let b := p.2+d
  let a := p.1+slitInverse hr |b|
  have hpx : |p.1| ≤ r/8 := hp.1
  have hpy : |p.2| ≤ r/8 := hp.2
  have hd : 0 ≤ d := slitProfile_nonneg hr _
  have hd' : d ≤ r/8 := by
    by_cases h : 0 ≤ -p.1
    · linarith [slitProfile_le (r := r) h,neg_le_abs p.1]
    · change slitProfile r (-p.1) ≤ r/8
      rw [slitProfile_zero hr (le_of_not_ge h)]
      positivity
  have hb : |b| ≤ r/4 := by
    apply abs_le.2
    constructor <;> dsimp [b] <;> linarith [le_abs_self p.2,neg_le_abs p.2]
  have hinv : slitInverse hr |b| ≤ r := slitInverse_le_r hr (by linarith)
  have ha : |a| ≤ 9*r/8 := by
    apply abs_le.2
    constructor <;> dsimp [a] <;> linarith [slitInverse_abs_nonneg hr b,le_abs_self p.1,neg_le_abs p.1]
  change slitV r (1,slitH hr (1,(a,b))) = p
  have hh : slitH hr (1,(a,b)) = (p.1,b) := by
    refine Prod.ext ?_ rfl
    change a-((1:unitInterval):ℝ)*clipSlit r (slitInverse hr |b|) b*rimGate r a = p.1
    rw [clipSlit_inside hinv (by linarith),rimGate_plateau hr (by linarith)]
    simp [a]
  rw [hh]
  refine Prod.ext rfl ?_
  change b-((1:unitInterval):ℝ)*clipSlit r d p.1*rimGate r b = p.2
  rw [clipSlit_inside (by linarith) (by linarith),rimGate_plateau hr (by linarith)]
  simp [b]

def sharedHalf (upper : Bool) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ if upper then 0 ≤ p.2 else p.2 ≤ 0}

def sharedRounded (r : ℝ) (upper : Bool) : Set (ℝ × ℝ) :=
  {p | if upper then 0 ≤ p.2 else p.2 ≤ -2*slitProfile r (-p.1)}

private theorem slitPreimage_mem_iff {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) (side : Bool) :
    slitPreimage hr p ∈ sharedHalf side ↔ p ∈ sharedRounded r side := by
  let d := slitProfile r (-p.1)
  let b := p.2+d
  have hd : 0 ≤ d := slitProfile_nonneg hr _
  change (0 ≤ p.1+slitInverse hr |b| ∧ if side then 0 ≤ b else b ≤ 0) ↔ _
  rw [slitInverse_criterion hr (abs_nonneg b) p.1]
  cases side
  · change (d ≤ |b| ∧ b ≤ 0) ↔ p.2 ≤ -2*d
    constructor
    · rintro ⟨ha,hb⟩
      rw [abs_of_nonpos hb] at ha
      dsimp [b] at ha
      linarith
    · intro hp
      have hb : b ≤ 0 := by dsimp [b]; linarith
      exact ⟨by rw [abs_of_nonpos hb]; dsimp [b]; linarith,hb⟩
  · change (d ≤ |b| ∧ 0 ≤ b) ↔ 0 ≤ p.2
    constructor
    · rintro ⟨ha,hb⟩
      rw [abs_of_nonneg hb] at ha
      dsimp [b] at ha
      linarith
    · intro hp
      have hb : 0 ≤ b := add_nonneg hp hd
      exact ⟨by rw [abs_of_nonneg hb]; dsimp [b]; linarith,hb⟩

/-- Exact simultaneous local images, using the same injection and the
same support for both pieces. Their height germs are smooth graphs. -/
theorem sharedCutPush_images {r : ℝ} (hr : 0 < r) (upper : Bool) :
    ((fun p => sharedCutPush hr (1,p)) '' sharedHalf upper) ∩ rimSquare r =
      sharedRounded r upper ∩ rimSquare r := by
  ext p
  constructor
  · rintro ⟨⟨q,hq,h⟩,hp⟩
    have hq' := slitPreimage_push hr hp
    have he := sharedCutPush_injective hr (1:unitInterval) (h.trans hq'.symm)
    exact ⟨(slitPreimage_mem_iff hr p upper).1 (he ▸ hq),hp⟩
  · rintro ⟨hp,hsmall⟩
    exact ⟨⟨slitPreimage hr p,(slitPreimage_mem_iff hr p upper).2 hp,slitPreimage_push hr hsmall⟩,hsmall⟩

/-- The two local images have exactly the original half-ray in common.
The slit vanishes to all orders along its tip while each side stays regular. -/
theorem sharedRounded_inter {r : ℝ} (hr : 0 < r) :
    sharedRounded r true ∩ sharedRounded r false = {p | 0 ≤ p.1 ∧ p.2 = 0} := by
  ext p
  change (0 ≤ p.2 ∧ p.2 ≤ -2*slitProfile r (-p.1)) ↔ (0 ≤ p.1 ∧ p.2 = 0)
  constructor
  · rintro ⟨h₁,h₂⟩
    have hp : slitProfile r (-p.1) = 0 := by linarith [slitProfile_nonneg hr (-p.1)]
    refine ⟨?_,by linarith⟩
    by_contra! hneg
    have ht := Real.smoothTransition.pos_of_pos (div_pos (neg_pos.2 hneg) hr)
    have hd : 0 < slitProfile r (-p.1) := mul_pos (neg_pos.2 hneg) ht
    linarith
  · rintro ⟨h₁,h₂⟩
    rw [h₂,slitProfile_zero hr (neg_nonpos.2 h₁)]
    norm_num

theorem shared_height_germ (r : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => -p.2-2*slitProfile r (-p.1)) ∧
    ∀ p : ℝ × ℝ, HasDerivAt (fun t : ℝ => -(p.2+t)-2*slitProfile r (-p.1)) (-1) 0 := by
  have ht := (slitProfile_smooth r).comp (contDiff_fst.neg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => -p.1))
  exact ⟨contDiff_snd.neg.sub (contDiff_const.mul ht),
    fun p => ((hasDerivAt_id (0:ℝ)).const_add p.2).neg.sub_const _⟩

end Poincare4D.H2L
