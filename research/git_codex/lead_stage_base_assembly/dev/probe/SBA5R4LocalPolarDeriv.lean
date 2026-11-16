import SBA5R4LocalPolarCoords
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem toCollar_contDiff : ContDiff ℝ ∞ toCollar := by
  exact ((Complex.reCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd).prodMk
    (Complex.imCLM.contDiff.comp contDiff_fst).neg

theorem local_coordinates_smooth_of_corner (P : ParentCollarR2 sign k N) (q : Ambient)
    (hc : ContDiffAt ℝ ∞ (collarCoordR (sign k) P.lam) (toCollar q)) :
    ContDiffAt ℝ ∞ (localParentCoordinates P 0 0) q := by
  have h := hc.comp q toCollar_contDiff.contDiffAt
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact h.fst
  · exact h.snd.fst
  · exact h.snd.snd.fst.sub contDiffAt_const
  · exact h.snd.snd.snd.sub contDiffAt_const

theorem jLocalR_smooth_off_corner (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hc : ContDiffAt ℝ ∞ (collarCoordR (sign k) P.lam) (toCollar q))
    (hσ : (collarCoordR (sign k) P.lam (toCollar q)).2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (jLocalR (sign k) j P.lam) q := by
  have hs := (writeLocalPolar_smooth (sign k) j (localParentCoordinates P 0 0 q) hσ).comp q
    (local_coordinates_smooth_of_corner P q hc)
  have he : writeLocalPolar (sign k) j ∘ localParentCoordinates P 0 0 = jLocalR (sign k) j P.lam :=
    funext (fun r => (jLocalR_write P j r).symm)
  rw [he] at hs
  exact hs

theorem local_polar_radii_ne (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hσ : (collarCoordR (sign k) P.lam (toCollar q)).2.1 ≠ 0) :
    (jLocalR (sign k) j P.lam q).1.re ≠ (jLocalR (sign k) j P.lam q).1.im := by
  rw [jLocalR_write]
  intro he
  cases j
  · change collarRadius1 (localParentCoordinates P 0 0 q 0) (localParentCoordinates P 0 0 q 1) =
      collarRadius2 (localParentCoordinates P 0 0 q 0) (localParentCoordinates P 0 0 q 1) at he
    dsimp [collarRadius1,collarRadius2] at he
    apply hσ
    change localParentCoordinates P 0 0 q 1 = 0
    linarith
  · change collarRadius2 (localParentCoordinates P 0 0 q 0) (localParentCoordinates P 0 0 q 1) =
      collarRadius1 (localParentCoordinates P 0 0 q 0) (localParentCoordinates P 0 0 q 1) at he
    dsimp [collarRadius1,collarRadius2] at he
    apply hσ
    change localParentCoordinates P 0 0 q 1 = 0
    linarith

theorem local_polar_derivative_invertible (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hσ : (collarCoordR (sign k) P.lam (toCollar q)).2.1 ≠ 0) :
    (fderiv ℝ (jLocalR (sign k) j P.lam) q).IsInvertible := by
  obtain ⟨Q,hQ⟩ := parent_local_model_inverse P
  have hs := jLocalR_smooth_off_corner P j q (hQ q hq).1 hσ
  have hr := readLocalPolar_smooth (sign k) j (jLocalR (sign k) j P.lam q) (local_polar_radii_ne P j q hσ)
  have hh := fderiv_comp q (hr.differentiableAt (by simp)) (hs.differentiableAt (by simp))
  have he : readLocalPolar (sign k) j ∘ jLocalR (sign k) j P.lam = localParentCoordinates P 0 0 := by
    funext r
    rw [Function.comp_apply,jLocalR_write,readLocalPolar_write]
  rw [he] at hh
  obtain ⟨A,hA⟩ := local_coordinate_derivative_invertible P 0 0 q hq
  let B := fderiv ℝ (jLocalR (sign k) j P.lam) q
  let C := fderiv ℝ (readLocalPolar (sign k) j) (jLocalR (sign k) j P.lam q)
  have hCB : C.comp B = A.toContinuousLinearMap := hh.symm.trans hA.symm
  have hinj : Function.Injective B := by
    intro u v huv
    have heq := congrArg C huv
    change (C.comp B) u = (C.comp B) v at heq
    rw [hCB] at heq
    exact A.injective heq
  let e := (LinearMap.linearEquivOfInjective (B : Ambient →ₗ[ℝ] Ambient) hinj rfl).toContinuousLinearEquiv
  exact ⟨e,ContinuousLinearMap.ext fun _ => rfl⟩
end Poincare4D.SBA5.R4
