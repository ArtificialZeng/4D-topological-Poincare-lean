import PCA2Junction

/-! Common-half transport and an exact transition-shell scale discrepancy.
The frozen A3 quantifier is existential in eta, universal only in profiles. -/
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas

theorem isOpen_jBoxR2 (j : Bool) (δ ρ η : ℝ) : IsOpen (jBoxR2 j δ ρ η) := by
  have hx : Continuous (fun q : ℂ × ℂ => |q.1.re - jTau j|) :=
    ((Complex.continuous_re.comp continuous_fst).sub continuous_const).abs
  have hy : Continuous (fun q : ℂ × ℂ => |q.1.im|) :=
    (Complex.continuous_im.comp continuous_fst).abs
  have hi : Continuous (fun q : ℂ × ℂ => q.1.im) := Complex.continuous_im.comp continuous_fst
  have hz : Continuous (fun q : ℂ × ℂ => ‖q.2‖) := continuous_snd.norm
  exact ((isOpen_lt hx continuous_const).inter ((isOpen_lt hy continuous_const).inter
    ((isOpen_lt hz continuous_const).inter
      ((isOpen_lt hi continuous_const).union (isOpen_lt continuous_const hz)))))

/-- Smoothness transfers on the common half-box with the actual common cutoff. -/
theorem shared_half_smooth {negative : Bool} {δ ρ ε₀ : ℝ}
    (P : JunctionPreparation negative δ ρ ε₀) (j : Bool) :
    ContDiffOn ℝ ∞ (jPolarR2 negative j P.lam P.η₀) (jBoxR2 j δ ρ (P.η₀ / 2)) := by
  exact ((P.good j).1.mono (half_box_subset P j)).congr (shared_cone_eq P j)

/-- Invertibility also transfers in the common half-box, using equality on an open neighborhood. -/
theorem shared_half_invertible {negative : Bool} {δ ρ ε₀ : ℝ}
    (P : JunctionPreparation negative δ ρ ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ jBoxR2 j δ ρ (P.η₀ / 2)) (hparent : q.1.im ≤ 0) :
    (fderiv ℝ (jPolarR2 negative j P.lam P.η₀) q).IsInvertible := by
  have heq : jPolarR2 negative j P.lam P.η₀ =ᶠ[𝓝 q]
      jPolarR2 negative j P.lam (P.box j) :=
    Filter.eventually_of_mem ((isOpen_jBoxR2 j δ ρ (P.η₀ / 2)).mem_nhds hq)
      (fun x hx => shared_cone_eq P j x hx)
  rw [heq.fderiv_eq]
  exact (P.good j).2.2.1 q ⟨half_box_subset P j hq, hparent⟩

/-- At three quarters of the new box, changing the cutoff scale from eta to 2 eta
changes the radial row by exactly half the depth defect. Both points are inside the new box. -/
theorem shell_radial_difference (negative : Bool) (lam : ℝ → ℝ) {η : ℝ}
    (hη : 0 < η) (q : ℂ × ℂ) (hX : q.1.re = 3 * η / 4)
    (hd : 0 < regDepth lam (-q.1.im) q.2) (hdη : regDepth lam (-q.1.im) q.2 ≤ η) :
    (jPolarR2 negative false lam η q).1.re - (jPolarR2 negative false lam (2 * η) q).1.re =
      (regDepth lam (-q.1.im) q.2 + q.1.im) / 2 := by
  have hx : q.1.re - jTau false = 3 * η / 4 := by simpa only [jTau, Bool.false_eq_true, ↓reduceIte, sub_zero] using hX
  have hw : jWeightR false lam q = 0 := by
    have ht : 1 ≤ 2 * jSide false * (q.1.re - jTau false) / regDepth lam (-q.1.im) q.2 := by
      rw [le_div_iff₀ hd]
      simp only [jSide, Bool.false_eq_true, ↓reduceIte, mul_one, hx]
      linarith
    simp only [jWeightR, ite_eq_left hd, Real.smoothTransition.one_of_one_le ht, sub_self]
  have hcut : jCut η (q.1.re - jTau false) = 1 / 2 := by
    unfold jCut
    rw [hx, abs_of_pos (by positivity : 0 < 3 * η / 4)]
    have he : 2 - 2 * (3 * η / 4) / η = (1 / 2 : ℝ) := by field_simp; ring
    rw [he, RevPC.st_half]
  have hcut' : jCut (2 * η) (q.1.re - jTau false) = 1 := by
    apply jCut_inner (by positivity)
    rw [hx, abs_of_pos (by positivity : 0 < 3 * η / 4)]
    linarith
  unfold jPolarR2
  rw [hw, zero_smul, zero_smul, add_zero, add_zero]
  change ((jLocalR negative false lam q).1.re - jCut η (q.1.re - jTau false) *
      (regDepth lam (-q.1.im) q.2 - -q.1.im)) -
    ((jLocalR negative false lam q).1.re - jCut (2 * η) (q.1.re - jTau false) *
      (regDepth lam (-q.1.im) q.2 - -q.1.im)) = _
  rw [hcut, hcut']
  ring

/-- A nonzero defect prevents exact transport across the transition shell. -/
theorem shell_cones_ne (negative : Bool) (lam : ℝ → ℝ) {η : ℝ}
    (hη : 0 < η) (q : ℂ × ℂ) (hX : q.1.re = 3 * η / 4)
    (hd : 0 < regDepth lam (-q.1.im) q.2) (hdη : regDepth lam (-q.1.im) q.2 ≤ η)
    (hdef : 0 < regDepth lam (-q.1.im) q.2 + q.1.im) :
    jPolarR2 negative false lam η q ≠ jPolarR2 negative false lam (2 * η) q := by
  intro heq
  have hr := congrArg (fun p : ℂ × ℂ => p.1.re) heq
  have hdiff := shell_radial_difference negative lam hη q hX hd hdη
  linarith

end PCA2
end Poincare4D.ParentCollarLead
