import SBA5R4EndpointScale
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem negative_sigma_left {d t u : ℝ} (hd : 0 < d) (ht : t ≤ Real.pi/2) (hu : |u| < 1/16) :
    0 < (collarBase true d (t,u)).1 := by
  have hphase : t+u/2 < Real.pi := by linarith [(abs_lt.mp hu).2,Real.two_le_pi]
  have hg := (smoothGraph_strict_left hd hphase).1
  change 0 < (smoothGraph d (t+u/2)-t+u/2)/2
  linarith

theorem negative_sigma_right {d t u : ℝ} (hd : 0 < d) (ht : 3*Real.pi/2 ≤ t) (hu : |u| < 1/16) :
    (collarBase true d (t,u)).1 < 0 := by
  have hphase : Real.pi < t+u/2 := by linarith [(abs_lt.mp hu).1,Real.two_le_pi]
  have hg := (smoothGraph_strict_right hd hphase).1
  change (smoothGraph d (t+u/2)-t+u/2)/2 < 0
  linarith

theorem endpoint_local_sigma_sign (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hx : jSide j*(q.1.re-jTau j) = P.η₀) :
    if j then (collarCoordR (sign k) P.lam (toCollar q)).2.1 < 0
      else 0 < (collarCoordR (sign k) P.lam (toCollar q)).2.1 := by
  have hu : |q.2.re| < 1/16 := (Complex.abs_re_le_norm q.2).trans_lt (hq.1.2.1.trans_le P.ε_small)
  have hd := parent_regular P hq
  cases hs : sign k
  · cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte] at hx ⊢
    · change 0 < -(AffineMap.lineMap (leftParameter false) (rightParameter false) (2*q.1.re))
      norm_num [AffineMap.lineMap,leftParameter,rightParameter,gap,normalRadius,portRadius] at *
      nlinarith [P.η₀_small]
    · change -(AffineMap.lineMap (leftParameter false) (rightParameter false) (2*q.1.re)) < 0
      norm_num [AffineMap.lineMap,leftParameter,rightParameter,gap,normalRadius,portRadius] at *
      nlinarith [P.η₀_small]
  · have hscale := negative_collar_scale_bound P hs
    have hW : 0 < 2*(Real.pi+2*gap) := by norm_num [gap,normalRadius,portRadius]; linarith [Real.pi_pos]
    have hmul := (le_div_iff₀ hW).mp hscale
    cases j
    · have hqphase : q.1.re = P.η₀ := by simpa [jSide,jTau] using hx
      have ht : AffineMap.lineMap (leftParameter true) (rightParameter true) (2*q.1.re) ≤ Real.pi/2 := by
        rw [hqphase]
        simp only [AffineMap.lineMap_apply,leftParameter,rightParameter,↓reduceIte,vsub_eq_sub,vadd_eq_add,smul_eq_mul]
        nlinarith
      simp only [Bool.false_eq_true,↓reduceIte]
      change 0 < (collarBase true (regDepth P.lam (-q.1.im) q.2)
        (AffineMap.lineMap (leftParameter true) (rightParameter true) (2*q.1.re),q.2.re)).1
      exact negative_sigma_left hd ht hu
    · have hqphase : q.1.re = 1/2-P.η₀ := by simp [jSide,jTau] at hx; linarith
      have ht : 3*Real.pi/2 ≤ AffineMap.lineMap (leftParameter true) (rightParameter true) (2*q.1.re) := by
        rw [hqphase]
        simp only [AffineMap.lineMap_apply,leftParameter,rightParameter,↓reduceIte,vsub_eq_sub,vadd_eq_add,smul_eq_mul]
        nlinarith
      simp only [↓reduceIte]
      change (collarBase true (regDepth P.lam (-q.1.im) q.2)
        (AffineMap.lineMap (leftParameter true) (rightParameter true) (2*q.1.re),q.2.re)).1 < 0
      exact negative_sigma_right hd ht hu

theorem endpoint_local_sigma_ne_zero (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hx : jSide j*(q.1.re-jTau j) = P.η₀) :
    (collarCoordR (sign k) P.lam (toCollar q)).2.1 ≠ 0 := by
  have h := endpoint_local_sigma_sign P j q hq hx
  cases j
  · exact h.ne'
  · exact h.ne
end Poincare4D.SBA5.R4
