import CleanSphereArcsTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.CleanSphereArcs

/-- Signed determinant of the two actual displacement vectors. -/
def triangle (a b c : Plane) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

theorem triangle_swap (a b c : Plane) : triangle a c b = -triangle a b c := by
  simp only [triangle]; ring

theorem triangle_self_left (a b : Plane) : triangle a a b = 0 := by simp [triangle]
theorem triangle_self_right (a b : Plane) : triangle a b b = 0 := by simp only [triangle]; ring

/-- Avoid every line through each supplied distinct pair. The proof chooses
a first coordinate outside the finite vertical coordinates, then a second
coordinate outside all finite nonvertical line heights. -/
theorem exists_outside_finite_lines (L : Set (Plane × Plane)) (hL : L.Finite)
    (hne : ∀ p ∈ L, p.1 ≠ p.2) :
    ∃ c : Plane, ∀ p ∈ L, triangle p.1 p.2 c ≠ 0 := by
  obtain ⟨r,hr⟩ := (hL.image (fun p : Plane × Plane => p.1.1)).exists_notMem
  let height (p : Plane × Plane) : ℝ :=
    p.1.2 + (p.2.2-p.1.2)*(r-p.1.1)/(p.2.1-p.1.1)
  obtain ⟨s,hs⟩ := (hL.image height).exists_notMem
  refine ⟨(r,s),?_⟩
  intro p hp hzero
  have hrp : r ≠ p.1.1 := fun h => hr ⟨p,hp,h.symm⟩
  have hsp : s ≠ height p := fun h => hs ⟨p,hp,h.symm⟩
  change (p.2.1-p.1.1)*(s-p.1.2) - (p.2.2-p.1.2)*(r-p.1.1) = 0 at hzero
  by_cases hx : p.2.1 = p.1.1
  · have hy : p.2.2-p.1.2 ≠ 0 := by
      intro hy
      apply hne p hp
      exact Prod.ext hx.symm (by linarith)
    exact (mul_ne_zero hy (sub_ne_zero.mpr hrp)) (by rw [hx] at hzero; nlinarith)
  · have hden : p.2.1-p.1.1 ≠ 0 := sub_ne_zero.mpr hx
    have he : s-p.1.2 = (p.2.2-p.1.2)*(r-p.1.1)/(p.2.1-p.1.1) :=
      (eq_div_iff hden).mpr (by nlinarith [hzero])
    apply hsp
    dsimp only [height]
    linarith

/-- The elbow avoids the endpoint line and every line from either endpoint
to a forbidden point. No desired arc is supplied. -/
theorem exists_clean_elbow (F : Set Plane) (hF : F.Finite)
    (a b : Plane) (hab : a ≠ b) (ha : a ∉ F) (hb : b ∉ F) :
    ∃ c : Plane, triangle a b c ≠ 0 ∧
      (∀ p ∈ F, triangle a p c ≠ 0) ∧ (∀ p ∈ F, triangle b p c ≠ 0) := by
  let L : Set (Plane × Plane) :=
    (fun p => (a,p)) '' F ∪ (fun p => (b,p)) '' F ∪ {(a,b)}
  have hL : L.Finite := ((hF.image _).union (hF.image _)).union (finite_singleton _)
  have hne : ∀ p ∈ L, p.1 ≠ p.2 := by
    intro q hq
    rcases hq with (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)|hq
    · intro he
      change a = p at he
      exact ha (he.symm ▸ hp)
    · intro he
      change b = p at he
      exact hb (he.symm ▸ hp)
    · have he : q = (a,b) := mem_singleton_iff.mp hq
      simpa only [he] using hab
  obtain ⟨c,hc⟩ := exists_outside_finite_lines L hL hne
  refine ⟨c,hc (a,b) (Or.inr (mem_singleton _)),?_,?_⟩
  · intro p hp
    exact hc (a,p) (Or.inl (Or.inl ⟨p,hp,rfl⟩))
  · intro p hp
    exact hc (b,p) (Or.inl (Or.inr ⟨p,hp,rfl⟩))

end Poincare4D.CleanSphereArcs
