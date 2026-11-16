import SBA5R4OpenModel
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius)
open InteriorHalfSpace (E4)
open BoundaryPeriodicLocal (epsilon phaseConstant)

def writeLocalPolar (negative j : Bool) (y : E4) : Ambient :=
  let r₁ := collarRadius1 (y 0) (y 1)
  let r₂ := collarRadius2 (y 0) (y 1)
  (if j then ⟨r₂,r₁⟩ else ⟨r₁,r₂⟩,
    ⟨if j then epsilon negative*y 3+(if negative then 2*Real.pi else 0) else y 2,
      y 3+epsilon negative*y 2-phaseConstant negative⟩)

def readLocalPolar (negative j : Bool) (z : Ambient) : E4 :=
  let r := if j then collarRadialInv z.1.im z.1.re else collarRadialInv z.1.re z.1.im
  let a := if j then epsilon negative*jTheta negative z+(if negative then 2*Real.pi else 0) else z.2.re
  let b := if j then epsilon negative*z.2.re+(if negative then 2*Real.pi else 0) else jTheta negative z
  !₂[r.2,r.1,a,b]

theorem readLocalPolar_write (negative j : Bool) (y : E4) :
    readLocalPolar negative j (writeLocalPolar negative j y) = y := by
  ext i
  fin_cases i <;> cases j <;> cases negative <;>
    simp [readLocalPolar,writeLocalPolar,collarRadialInv_radius,epsilon,phaseConstant,jTheta] <;> ring

theorem jLocalR_write {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient) :
    jLocalR (sign k) j P.lam q = writeLocalPolar (sign k) j (localParentCoordinates P 0 0 q) := by
  cases j <;> cases hs : sign k <;>
    apply Prod.ext <;> apply Complex.ext <;>
    simp [writeLocalPolar,jLocalR,localParentCoordinates,collarCoordR,collarAngle,toCollar,hs,epsilon,phaseConstant] <;> ring

theorem writeLocalPolar_smooth (negative j : Bool) (y : E4) (hσ : y 1 ≠ 0) :
    ContDiffAt ℝ ∞ (writeLocalPolar negative j) y := by
  have h0 : ContDiffAt ℝ ∞ (fun z : E4 => z 0) y := by fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun z : E4 => z 1) y := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun z : E4 => z 2) y := by fun_prop
  have h3 : ContDiffAt ℝ ∞ (fun z : E4 => z 3) y := by fun_prop
  have hr : (y 1)^2+(y 0)^2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero hσ,sq_nonneg (y 0)]
  have hroot := ((h1.pow 2).add (h0.pow 2)).sqrt hr
  have hr1 : ContDiffAt ℝ ∞ (fun z : E4 => collarRadius1 (z 0) (z 1)) y := (contDiffAt_const.add ((h1.add hroot).div_const 2)).sub h0
  have hr2 : ContDiffAt ℝ ∞ (fun z : E4 => collarRadius2 (z 0) (z 1)) y := (contDiffAt_const.add ((h1.neg.add hroot).div_const 2)).sub h0
  cases j
  · exact (cda_complexMk hr1 hr2).prodMk
      (cda_complexMk h2 ((h3.add (contDiffAt_const.mul h2)).sub contDiffAt_const))
  · exact (cda_complexMk hr2 hr1).prodMk
      (cda_complexMk ((contDiffAt_const.mul h3).add contDiffAt_const)
        ((h3.add (contDiffAt_const.mul h2)).sub contDiffAt_const))

theorem readLocalPolar_smooth (negative j : Bool) (z : Ambient) (hσ : z.1.re ≠ z.1.im) :
    ContDiffAt ℝ ∞ (readLocalPolar negative j) z := by
  have h1 : ContDiffAt ℝ ∞ (fun z : Ambient => z.1.re) z := contDiff_re_fst.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun z : Ambient => z.1.im) z := contDiff_im_fst.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun z : Ambient => z.2.re) z := contDiff_re_snd.contDiffAt
  have h4 : ContDiffAt ℝ ∞ (fun z : Ambient => z.2.im) z := contDiff_im_snd.contDiffAt
  have rad (a b : ℝ) (hne : a ≠ b) : (a+b-2*normalRadius)^2+3*(a-b)^2 ≠ 0 := by
    have hh : 0 < (a-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith [sq_nonneg (a+b-2*normalRadius)]
  have radsmooth (a b : Ambient → ℝ) (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z) (hne : a z ≠ b z) :
      ContDiffAt ℝ ∞ (fun z => collarRadialInv (a z) (b z)) z := by
    have hsum : ContDiffAt ℝ ∞ (fun x => a x+b x-2*normalRadius) z := (ha.add hb).sub contDiffAt_const
    have hdiff := ha.sub hb
    have hr : ContDiffAt ℝ ∞ (fun x => Real.sqrt ((a x+b x-2*normalRadius)^2+3*(a x-b x)^2)) z := ((hsum.pow 2).add (contDiffAt_const.mul (hdiff.pow 2))).sqrt (rad _ _ hne)
    exact hdiff.prodMk (((contDiffAt_const.mul hsum).add hr).div_const 3)
  have hθ : ContDiffAt ℝ ∞ (jTheta negative) z := (h4.sub (contDiffAt_const.mul h3)).add contDiffAt_const
  cases j
  · have hr := radsmooth _ _ h1 h2 hσ
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact hr.snd
    · exact hr.fst
    · exact h3
    · exact hθ
  · have hr := radsmooth _ _ h2 h1 hσ.symm
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact hr.snd
    · exact hr.fst
    · exact (contDiffAt_const.mul hθ).add contDiffAt_const
    · exact (contDiffAt_const.mul h3).add contDiffAt_const
end Poincare4D.SBA5.R4
