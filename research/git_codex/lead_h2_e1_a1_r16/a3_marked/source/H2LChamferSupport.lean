import H2LChamferPush

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology

namespace Poincare4D.H2L

/-- The isotopy has ambient support in a normal square, including outside
of the original quadrant. -/
theorem diagonalChamferPush_fixed_ambient {ε : ℝ} (hε : 0 < ε) (t : unitInterval)
    (p : ℝ × ℝ) (hp : 2*ε ≤ |p.1| ∨ 2*ε ≤ |p.2|) :
    diagonalChamferPush ε (t,p) = p := by
  have hd : diagonalDisplacement ε p = 0 := by
    unfold diagonalDisplacement
    apply max_eq_left
    by_cases hdiff : ε ≤ |p.1-p.2|
    · rw [cornerOffset_zero hε hdiff]
      linarith [abs_nonneg (min p.1 p.2)]
    · have h₁ : |p.1-p.2| < ε := lt_of_not_ge hdiff
      have h₂ := abs_sub_abs_le_abs_sub p.1 p.2
      have h₃ := abs_sub_abs_le_abs_sub p.2 p.1
      rw [abs_sub_comm] at h₃
      obtain h | h := hp
      · have ha : ε ≤ |min p.1 p.2| := by
          rcases le_total p.1 p.2 with h12 | h12
          · rw [min_eq_left h12]; linarith
          · rw [min_eq_right h12]; linarith
        linarith [cornerOffset_le hε.le (p.1-p.2)]
      · have ha : ε ≤ |min p.1 p.2| := by
          rcases le_total p.1 p.2 with h12 | h12
          · rw [min_eq_left h12]; linarith
          · rw [min_eq_right h12]; linarith
        linarith [cornerOffset_le hε.le (p.1-p.2)]
  apply Prod.ext <;> simp [diagonalChamferPush,hd]

section Parameter
variable {F : Type} [TopologicalSpace F]

/-- Product with the identity along the ridge, with movement time scaled
by a cutoff on the tangent coordinates. -/
def ridgeChamferPush (ε : ℝ) (bump : F → unitInterval)
    (z : unitInterval × (F × (ℝ × ℝ))) : F × (ℝ × ℝ) :=
  (z.2.1, diagonalChamferPush ε (z.1 * bump z.2.1,z.2.2))

theorem ridgeChamferPush_continuous (ε : ℝ) {bump : F → unitInterval} (h : Continuous bump) :
    Continuous (ridgeChamferPush ε bump) := by
  exact (continuous_fst.comp continuous_snd).prodMk
    ((diagonalChamferPush_continuous ε).comp ((continuous_fst.mul
      (h.comp (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))

@[simp] theorem ridgeChamferPush_start (ε : ℝ) (bump : F → unitInterval) (x : F × (ℝ × ℝ)) :
    ridgeChamferPush ε bump (0,x) = x := by
  simp [ridgeChamferPush]

theorem ridgeChamferPush_injective (ε : ℝ) (bump : F → unitInterval) (t : unitInterval) :
    Injective (fun x => ridgeChamferPush ε bump (t,x)) := by
  rintro ⟨x,p⟩ ⟨y,q⟩ h
  have hxy : x = y := congrArg Prod.fst h
  subst y
  have hpq : p = q := diagonalChamferPush_injective ε (t * bump x) (congrArg Prod.snd h)
  subst q
  rfl

def ridgeChamferBox (ε : ℝ) (K : Set F) : Set (F × (ℝ × ℝ)) :=
  K ×ˢ (Icc (-2*ε) (2*ε) ×ˢ Icc (-2*ε) (2*ε))

theorem ridgeChamferBox_compact {ε : ℝ} {K : Set F} (hK : IsCompact K) :
    IsCompact (ridgeChamferBox ε K) :=
  hK.prod (isCompact_Icc.prod isCompact_Icc)

theorem ridgeChamferPush_fixed {ε : ℝ} (hε : 0 < ε) {bump : F → unitInterval} {K : Set F}
    (h : ∀ x ∉ K, bump x = 0) (t : unitInterval) (x : F × (ℝ × ℝ))
    (hx : x ∉ ridgeChamferBox ε K) : ridgeChamferPush ε bump (t,x) = x := by
  rcases x with ⟨a,p⟩
  by_cases ha : a ∈ K
  · have hp : p ∉ Icc (-2*ε) (2*ε) ×ˢ Icc (-2*ε) (2*ε) := fun h => hx ⟨ha,h⟩
    have hpp : 2*ε ≤ |p.1| ∨ 2*ε ≤ |p.2| := by
      by_contra! hn
      exact hp ⟨⟨by linarith [neg_le_abs p.1],by linarith [le_abs_self p.1]⟩,
        ⟨by linarith [neg_le_abs p.2],by linarith [le_abs_self p.2]⟩⟩
    exact Prod.ext rfl (diagonalChamferPush_fixed_ambient hε _ p hpp)
  · simp [ridgeChamferPush,h a ha]

theorem ridgeChamferPush_mem_box_iff {ε : ℝ} (hε : 0 < ε) {bump : F → unitInterval}
    {K : Set F} (h : ∀ x ∉ K, bump x = 0) (t : unitInterval) (x : F × (ℝ × ℝ)) :
    ridgeChamferPush ε bump (t,x) ∈ ridgeChamferBox ε K ↔ x ∈ ridgeChamferBox ε K := by
  by_cases hx : x ∈ ridgeChamferBox ε K
  · refine ⟨fun _ => hx,fun _ => ?_⟩
    by_contra hy
    have hh := ridgeChamferPush_fixed hε h t _ hy
    have he := ridgeChamferPush_injective ε bump t hh
    exact hy (he.symm ▸ hx)
  · rw [ridgeChamferPush_fixed hε h t x hx]

/-- The middle of a cutoff plateau sees the entire chamfered quadrant in
its own normal fibre. -/
theorem ridgeChamferPush_image_fiber (ε : ℝ) (bump : F → unitInterval) {x : F}
    (hx : bump x = 1) :
    (fun p : ℝ × ℝ => ridgeChamferPush ε bump (1,(x,p))) '' {p | 0 ≤ p.1 ∧ 0 ≤ p.2} =
      {q : F × (ℝ × ℝ) | q.1 = x ∧ 0 ≤ H2F.chamfer ε q.2} := by
  ext q
  change _ ↔ q.1 = x ∧ q.2 ∈ {p : ℝ × ℝ | 0 ≤ H2F.chamfer ε p}
  rw [← diagonalChamferPush_image ε]
  change (∃ p, (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ ridgeChamferPush ε bump (1,(x,p)) = q) ↔
    q.1 = x ∧ ∃ p, (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ diagonalChamferPush ε (1,p) = q.2
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨rfl,p,hp,by simp [ridgeChamferPush,hx]⟩
  · rintro ⟨h₁,p,hp,h₂⟩
    refine ⟨p,hp,Prod.ext h₁.symm ?_⟩
    simpa [ridgeChamferPush,hx] using h₂

end Parameter
end Poincare4D.H2L
