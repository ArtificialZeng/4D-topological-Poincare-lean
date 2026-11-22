import H2LRimShear

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff

namespace Poincare4D.H2L

def rimBefore : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∨ (0 ≤ p.1 ∧ p.2 ≤ 0)}

def rimAfter : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 ≤ p.1}

def rimSquare (r : ℝ) : Set (ℝ × ℝ) := {p | |p.1| ≤ r/8 ∧ |p.2| ≤ r/8}

private def rimPreimage (p : ℝ × ℝ) : ℝ × ℝ :=
  let x := p.1 - 2*max 0 p.2
  (x,p.2-max 0 (-x))

private theorem rimPreimage_push {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hp : p ∈ rimSquare r) : slabRimPush r (1,rimPreimage p) = p := by
  let x := p.1 - 2*max 0 p.2
  let y := p.2 - max 0 (-x)
  have hpx : |p.1| ≤ r/8 := hp.1
  have hpy : |p.2| ≤ r/8 := hp.2
  have hm : max 0 p.2 ≤ r/8 := max_le (by linarith) ((le_abs_self _).trans hpy)
  have hx : |x| ≤ 3*r/8 := by
    apply abs_le.2
    constructor <;> dsimp [x] <;> linarith [neg_le_abs p.1,le_abs_self p.1,le_max_left 0 p.2]
  have hn : max 0 (-x) ≤ 3*r/8 := max_le (by linarith) ((neg_le_abs _).trans hx)
  have hy : |y| ≤ r/2 := by
    apply abs_le.2
    constructor <;> dsimp [y] <;> linarith [neg_le_abs p.2,le_abs_self p.2,le_max_left 0 (-x)]
  change rimHorizontal r (1,rimVertical r (1,(x,y))) = p
  have hv : rimVertical r (1,(x,y)) = (x,p.2) := by
    refine Prod.ext ?_ ?_
    · rfl
    change y + ((1:unitInterval):ℝ)*rimRise r x*rimGate r y = p.2
    rw [rimRise_plateau hr.le (by linarith [neg_le_abs x]),rimGate_plateau hr (by linarith)]
    simp [y]
  rw [hv]
  refine Prod.ext ?_ ?_
  swap
  · rfl
  change x + 2*((1:unitInterval):ℝ)*rimRise r (-p.2)*rimGate r x = p.1
  rw [rimRise_plateau hr.le (by linarith [le_abs_self p.2]),rimGate_plateau hr (by linarith)]
  simp [x]

private theorem rimPreimage_mem_iff (p : ℝ × ℝ) : rimPreimage p ∈ rimBefore ↔ p ∈ rimAfter := by
  let x := p.1-2*max 0 p.2
  change (0 ≤ p.2-max 0 (-x) ∨ (0 ≤ x ∧ p.2-max 0 (-x) ≤ 0)) ↔ (0 ≤ p.1 ∧ p.2 ≤ p.1)
  by_cases hp : 0 ≤ p.2
  · have hx : x = p.1-2*p.2 := by dsimp [x]; rw [max_eq_right hp]
    by_cases h : 0 ≤ x
    · have h0 : max 0 (-x) = 0 := max_eq_left (neg_nonpos.2 h)
      rw [h0]
      exact ⟨fun _ => ⟨by linarith,by linarith⟩,fun _ => Or.inl (by linarith)⟩
    · have h0 : max 0 (-x) = -x := max_eq_right (by linarith)
      rw [h0]
      constructor
      · rintro (hu | ⟨hu,_⟩)
        · exact ⟨by linarith,by linarith⟩
        · exact False.elim (h hu)
      · rintro ⟨_,hu⟩
        exact Or.inl (by linarith)
  · have hx : x = p.1 := by dsimp [x]; rw [max_eq_left (by linarith),mul_zero,sub_zero]
    have hy : p.2-max 0 (-x) < 0 := by linarith [le_max_left 0 (-x)]
    constructor
    · rintro (hu | ⟨hu,_⟩)
      · linarith
      · exact ⟨by linarith,by linarith⟩
    · rintro ⟨hu,_⟩
      exact Or.inr ⟨by linarith,hy.le⟩

/-- A raw half-plane plus its carved slab had a concave rim. The image
is locally a convex corner, with one face in the unchanged slab. -/
theorem slabRimPush_local_image {r : ℝ} (hr : 0 < r) :
    ((fun p => slabRimPush r (1,p)) '' rimBefore) ∩ rimSquare r =
      rimAfter ∩ rimSquare r := by
  ext p
  constructor
  · rintro ⟨⟨q,hq,h⟩,hp⟩
    have he := slabRimPush_injective hr (1:unitInterval) (h.trans (rimPreimage_push hr hp).symm)
    exact ⟨(rimPreimage_mem_iff p).1 (he ▸ hq),hp⟩
  · rintro ⟨hp,hsmall⟩
    exact ⟨⟨rimPreimage p,(rimPreimage_mem_iff p).2 hp,rimPreimage_push hr hsmall⟩,hsmall⟩

/-- The retained slab facet is the side. The new inclined facet is the
lower mark. Their exact depths give regular height and unit descent. -/
def rimDepths (p : ℝ × ℝ) : ℝ × ℝ := (p.1-p.2,p.1)

theorem rimDepths_quadrant (p : ℝ × ℝ) :
    p ∈ rimAfter ↔ 0 ≤ (rimDepths p).1 ∧ 0 ≤ (rimDepths p).2 := by
  change (0 ≤ p.1 ∧ p.2 ≤ p.1) ↔ (0 ≤ p.1-p.2 ∧ 0 ≤ p.1)
  simp only [sub_nonneg, and_comm]

theorem rimHeight_germ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (rimDepths p).1) ∧
    ∀ p : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => (rimDepths q).1) p (0,1) = -1 := by
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1-p.2) := contDiff_fst.sub contDiff_snd
  refine ⟨hc,fun p => ?_⟩
  change fderiv ℝ ((Prod.fst : ℝ × ℝ → ℝ) - Prod.snd) p (0,1) = -1
  rw [fderiv_sub differentiableAt_fst differentiableAt_snd]
  norm_num [fderiv_fst,fderiv_snd]

end Poincare4D.H2L
