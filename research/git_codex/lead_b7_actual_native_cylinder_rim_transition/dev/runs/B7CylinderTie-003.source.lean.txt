import B7CylinderCarrier

noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace Poincare4D.B7CylinderRim

open GlobalSelfPlumbing (Ambient)
open B7OuterCollar (CylinderCoords)
open BlockSpineConstruction (localCoordinates)
open B7Thinning (RootSign)
open FiniteBranchingPlumbingTower (LevelTree)

def localHeight (q : Ambient) : ℝ := min ‖q.1‖ ‖q.2‖ / N

/-- The actual height uses the smaller radius. At a positive tie its
derivatives along either side of a radial line disagree. -/
theorem localHeight_not_differentiable {q : Ambient}
    (he : ‖q.1‖ = ‖q.2‖) (hp : 0 < ‖q.1‖) :
    ¬ DifferentiableAt ℝ localHeight q := by
  intro hs
  let path : ℝ → Ambient := fun s => ((1+s) • q.1,q.2)
  have hc : DifferentiableAt ℝ path 0 :=
    (((differentiableAt_const (c := (1:ℝ))).add differentiableAt_id).smul
      (differentiableAt_const (c := q.1))).prodMk (differentiableAt_const (c := q.2))
  have heq : path 0 = q := by simp [path]
  have hs' : DifferentiableAt ℝ localHeight (path 0) := heq.symm ▸ hs
  have hd : DifferentiableAt ℝ (localHeight ∘ path) 0 := hs'.comp 0 hc
  let a := ‖q.1‖/N
  have hleft (s : ℝ) (h : s ∈ Icc (-(1/2) : ℝ) 0) :
      (localHeight ∘ path) s = a*s+a := by
    change min ‖(1+s) • q.1‖ ‖q.2‖ / N = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [h.1]),← he,min_eq_left]
    · unfold a
      ring
    · nlinarith [h.2]
  have hright (s : ℝ) (h : s ∈ Ici (0 : ℝ)) :
      (localHeight ∘ path) s = a := by
    change min ‖(1+s) • q.1‖ ‖q.2‖ / N = _
    have h0 : 0 ≤ s := h
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),← he,min_eq_right]
    nlinarith
  have hl := (((hasDerivAt_id (0:ℝ)).const_mul a).add_const a).hasDerivWithinAt.congr_of_mem
    hleft (show (0:ℝ) ∈ Icc (-(1/2) : ℝ) 0 by norm_num)
  have hr := (hasDerivAt_const (0:ℝ) a).hasDerivWithinAt.congr_of_mem
    hright (show (0:ℝ) ∈ Ici (0:ℝ) by simp)
  have ul : UniqueDiffWithinAt ℝ (Icc (-(1/2) : ℝ) 0) 0 :=
    uniqueDiffOn_Icc (by norm_num) _ (by norm_num)
  have ur := uniqueDiffWithinAt_Ici (0:ℝ)
  have h₁ := (hd.hasDerivAt.hasDerivWithinAt (s := Icc (-(1/2) : ℝ) 0)).derivWithin ul
  have h₂ := (hd.hasDerivAt.hasDerivWithinAt (s := Ici (0:ℝ))).derivWithin ur
  rw [hl.derivWithin ul] at h₁
  rw [hr.derivWithin ur] at h₂
  have ha : 0 < a := div_pos hp N_pos
  linarith

/-- An inverse in literal original local plumbing coordinates cannot be
smooth at a realized tie when it reads the pinned cylinder height. -/
theorem local_inverse_obstruction {Q : LevelTree} {q : Ambient} (g : Ambient → CylinderCoords)
    (he : ‖q.1‖ = ‖q.2‖) (hp : 0 < ‖q.1‖)
    (hread : ∀ᶠ z in 𝓝 q, ∃ u : FiniteKinkPlumbing.LocalPatches (RootSign Q),
      (localCoordinates (RootSign Q u.1) u.2 : Ambient) = z ∧
      (g z).2 = BlockSpineConstruction.height (RootSign Q)
        (FiniteKinkPlumbing.localsInclusion (RootSign Q) u)) :
    ¬ DifferentiableAt ℝ g q := by
  intro hg
  have h : (fun z => (g z).2) =ᶠ[𝓝 q] localHeight := by
    filter_upwards [hread] with z hz
    obtain ⟨u,hu,hg⟩ := hz
    rw [hg,local_height_read,hu]
    rfl
  exact localHeight_not_differentiable he hp (hg.snd.congr_of_eventuallyEq h.symm)

end Poincare4D.B7CylinderRim
