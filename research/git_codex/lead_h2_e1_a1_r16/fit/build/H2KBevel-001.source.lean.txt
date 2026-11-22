import H2LSharedPush
import H2LRimShear

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff

namespace Poincare4D.H2K
open H2L

def bevelRise (r f : ℝ) : ℝ := max 0 (r-|f|)

theorem bevelRise_nonneg (r f : ℝ) : 0 ≤ bevelRise r f := le_max_left _ _

theorem bevelRise_le {r : ℝ} (hr : 0 ≤ r) (f : ℝ) : bevelRise r f ≤ r :=
  max_le hr (sub_le_self _ (abs_nonneg _))

/-- One shear makes both opposite quadrants into three-faced chambers.
The first depth is inward from the physical end. -/
def pairedBevel (r : ℝ) (z : unitInterval × (ℝ × ℝ)) : ℝ × ℝ :=
  (z.2.1+(z.1:ℝ)*bevelRise r z.2.2*rimGate r z.2.1,z.2.2)

theorem pairedBevel_continuous (r : ℝ) : Continuous (pairedBevel r) := by
  unfold pairedBevel bevelRise rimGate
  fun_prop

@[simp] theorem pairedBevel_start (r : ℝ) (p : ℝ × ℝ) :
    pairedBevel r (0,p) = p := by simp [pairedBevel]

theorem pairedBevel_fixed {r : ℝ} (hr : 0 < r) (t : unitInterval) (p : ℝ × ℝ)
    (h : 8*r ≤ |p.1| ∨ r ≤ |p.2|) : pairedBevel r (t,p) = p := by
  rcases h with h | h
  · simp [pairedBevel,rimGate_zero hr h]
  · simp [pairedBevel,bevelRise,max_eq_left (sub_nonpos.2 h)]

private theorem rimGate_down {r x y : ℝ} (hr : 0 < r) (hxy : x < y) :
    rimGate r x ≤ rimGate r y + (y-x)/(4*r) := by
  let a := (y-x)/(4*r)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have h : 2-|x|/(4*r) ≤ 2-|y|/(4*r)+a := by
    have hab := (abs_sub_abs_le_abs_sub y x).trans_eq (abs_of_pos (sub_pos.2 hxy))
    have hd := div_le_div_of_nonneg_right hab (show 0 ≤ 4*r by positivity)
    rw [sub_div] at hd
    linarith
  change max 0 (min 1 (2-|x|/(4*r))) ≤ max 0 (min 1 (2-|y|/(4*r)))+a
  rw [← max_add_add_right,← min_add_add_right]
  exact max_le_max (by linarith) (min_le_min (by linarith) h)

theorem pairedBevel_fiber_strict {r : ℝ} (hr : 0 < r) (t : unitInterval) (f : ℝ) :
    StrictMono (fun g => (pairedBevel r (t,(g,f))).1) := by
  intro x y hxy
  let a := (t:ℝ)*bevelRise r f
  have ha : 0 ≤ a := mul_nonneg t.property.1 (bevelRise_nonneg r f)
  have hle : a ≤ r :=
    (mul_le_of_le_one_left (bevelRise_nonneg r f) t.property.2).trans (bevelRise_le hr.le f)
  have hd : 0 ≤ (y-x)/(4*r) := by positivity
  have hstep := mul_le_mul_of_nonneg_left (rimGate_down hr hxy) ha
  have hscale := mul_le_mul_of_nonneg_right hle hd
  have hq : r*((y-x)/(4*r)) = (y-x)/4 := by field_simp
  rw [hq] at hscale
  change x+a*rimGate r x < y+a*rimGate r y
  nlinarith only [hstep,hscale,hxy]

theorem pairedBevel_injective {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    Injective (fun p => pairedBevel r (t,p)) := by
  rintro ⟨x,f⟩ ⟨y,g⟩ h
  have hfg : f = g := congrArg Prod.snd h
  subst g
  exact Prod.ext ((pairedBevel_fiber_strict hr t f).injective (congrArg Prod.fst h)) rfl

private theorem pairedBevel_fiber_surjective {r : ℝ} (hr : 0 < r) (t : unitInterval) (f : ℝ) :
    Surjective (fun g => (pairedBevel r (t,(g,f))).1) := by
  intro y
  let a := min y (-8*r)
  let b := max y (8*r)
  have ha : a ≤ -8*r := min_le_right _ _
  have hb : 8*r ≤ b := le_max_right _ _
  have ha' : a ≤ y := min_le_left _ _
  have hb' : y ≤ b := le_max_left _ _
  have hf := (pairedBevel_continuous r).fst.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const) :
      Continuous (fun g : ℝ => (t,(g,f))))
  have hpa := pairedBevel_fixed hr t (a,f) (Or.inl ((show 8*r ≤ -a by linarith).trans (neg_le_abs _)))
  have hpb := pairedBevel_fixed hr t (b,f) (Or.inl (hb.trans (le_abs_self _)))
  have hy : y ∈ Icc (pairedBevel r (t,(a,f))).1 (pairedBevel r (t,(b,f))).1 := by
    rw [hpa,hpb]
    exact ⟨ha',hb'⟩
  obtain ⟨g,_,hg⟩ := intermediate_value_Icc (ha'.trans hb') hf.continuousOn hy
  exact ⟨g,hg⟩

def bevelHalf (r : ℝ) (s : Bool) : Set (ℝ × ℝ) :=
  {p | bevelRise r p.2 ≤ p.1 ∧ if s then 0 ≤ p.2 else p.2 ≤ 0}

theorem pairedBevel_image {r : ℝ} (hr : 0 < r) (s : Bool) :
    (fun p => pairedBevel r (1,p)) '' sharedHalf s = bevelHalf r s := by
  have hzero (f : ℝ) : (pairedBevel r (1,(0,f))).1 = bevelRise r f := by
    simp [pairedBevel,rimGate_plateau hr (show |(0:ℝ)| ≤ 4*r by simp; positivity)]
  ext p
  constructor
  · rintro ⟨⟨g,f⟩,⟨hg,hf⟩,rfl⟩
    have h := (pairedBevel_fiber_strict hr 1 f).monotone hg
    rw [hzero] at h
    exact ⟨h,hf⟩
  · rintro ⟨hg,hf⟩
    obtain ⟨g,hg'⟩ := pairedBevel_fiber_surjective hr 1 p.2 p.1
    have h : 0 ≤ g := (pairedBevel_fiber_strict hr 1 p.2).le_iff_le.mp
      ((hzero p.2).trans_le (hg.trans_eq hg'.symm))
    exact ⟨(g,p.2),⟨h,hf⟩,Prod.ext hg' rfl⟩

theorem bevelHalf_pos_inequalities (r : ℝ) (p : ℝ × ℝ) :
    p ∈ bevelHalf r true ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ r ≤ p.1+p.2 := by
  constructor
  · rintro ⟨hg,hf⟩
    change 0 ≤ p.2 at hf
    unfold bevelRise at hg
    rw [abs_of_nonneg hf,max_le_iff] at hg
    exact ⟨hg.1,hf,by linarith [hg.2]⟩
  · rintro ⟨hg,hf,hs⟩
    refine ⟨?_,hf⟩
    rw [bevelRise,abs_of_nonneg hf]
    exact max_le hg (by linarith)

/-- On each transverse bevel use signed coordinates g,f with g+f ≥ r.
The second coordinate is the regular product height from cap to cut. -/
def bevelCoordinates (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1+p.2-r,p.1/(p.1+p.2))

def bevelPoint (r : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.1+r)*q.2,(q.1+r)*(1-q.2))

theorem bevelPoint_mem {r n t : ℝ} (hr : 0 < r) (hn : 0 ≤ n) (ht : t ∈ Icc (0:ℝ) 1) :
    bevelPoint r (n,t) ∈ bevelHalf r true := by
  rw [bevelHalf_pos_inequalities]
  have hs : 0 ≤ n+r := by linarith
  refine ⟨mul_nonneg hs ht.1,mul_nonneg hs (sub_nonneg.2 ht.2),?_⟩
  change r ≤ (n+r)*t+(n+r)*(1-t)
  nlinarith

theorem bevelCoordinates_read {r n t : ℝ} (hr : 0 < r) (hn : 0 ≤ n) :
    bevelCoordinates r (bevelPoint r (n,t)) = (n,t) := by
  have hp : (n+r)*t+(n+r)*(1-t) = n+r := by ring
  apply Prod.ext
  · change (n+r)*t+(n+r)*(1-t)-r = n
    rw [hp]
    ring
  · change (n+r)*t/((n+r)*t+(n+r)*(1-t)) = t
    rw [hp]
    field_simp [show n+r ≠ 0 by linarith]

theorem bevelCoordinates_height_smooth {r : ℝ} {p : ℝ × ℝ} (hp : p.1+p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (bevelCoordinates r z).2) p :=
  contDiffAt_fst.div (contDiffAt_fst.add contDiffAt_snd) hp

theorem bevelSide_line {r n h s : ℝ} (hr : 0 < r) (hn : 0 ≤ n)
    (_h₀ : h ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (h-1) h) :
    bevelPoint r (n,h-s) ∈ bevelHalf r true ∧
      bevelCoordinates r (bevelPoint r (n,h-s)) = (n,h-s) :=
  ⟨bevelPoint_mem hr hn ⟨by linarith [hs.2],by linarith [hs.1]⟩,bevelCoordinates_read hr hn⟩

end Poincare4D.H2K
