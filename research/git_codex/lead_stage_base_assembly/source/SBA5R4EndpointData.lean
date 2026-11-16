import SBA5R4LocalPortPin
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open InteriorHalfSpace (E4)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

def endpointModel (P : ParentCollarR2 sign k N) (j : Bool) : Ambient → Ambient :=
  jDisk (sign k) (FiniteKinkPorts.center (k,j)) ∘ jLocalR2 (sign k) j P.lam P.η₀

theorem regDepth_smooth_off_core (P : ParentCollarR2 sign k N) (q : Ambient)
    (hq : ExplicitFiniteGeneratorTubes.radius sign k < ‖q.2‖) :
    ContDiffAt ℝ ∞ (fun r : Ambient => regDepth P.lam (-r.1.im) r.2) q := by
  have hqpos : 0 < ‖q.2‖ := (ExplicitFiniteGeneratorTubes.radius_pos sign k).trans hq
  have hn : ContDiffAt ℝ ∞ (fun r : Ambient => ‖r.2‖) q :=
    (contDiffAt_norm ℝ (norm_pos_iff.mp hqpos)).comp q contDiffAt_snd
  have hl := P.lam_profile.1.contDiffAt.comp q hn
  have hp := P.lam_profile.2.2.1 _ hq
  have hi : ContDiffAt ℝ ∞ (fun r : Ambient => -r.1.im) q := contDiff_im_fst.contDiffAt.neg
  have hrad : (-q.1.im)^2+(P.lam ‖q.2‖)^2 ≠ 0 := by nlinarith [sq_pos_of_pos hp,sq_nonneg (-q.1.im)]
  exact ((hi.pow 2).add (hl.pow 2)).sqrt hrad

theorem redesign_smooth_of_constituents (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hx : q.1.re-jTau j ≠ 0)
    (hl : ContDiffAt ℝ ∞ (jLocalR (sign k) j P.lam) q)
    (hr : ContDiffAt ℝ ∞ (fun r : Ambient => regDepth P.lam (-r.1.im) r.2) q) :
    ContDiffAt ℝ ∞ (jLocalR2 (sign k) j P.lam P.η₀) q := by
  have hX : ContDiffAt ℝ ∞ (fun r : Ambient => r.1.re-jTau j) q := contDiff_re_fst.contDiffAt.sub contDiffAt_const
  have hcut : ContDiffAt ℝ ∞ (fun r : Ambient => jCut P.η₀ (r.1.re-jTau j)) q :=
    Real.smoothTransition.contDiffAt.comp q
      (contDiffAt_const.sub ((contDiffAt_const.mul (hX.abs hx)).div_const P.η₀))
  have hm := hcut.mul (hr.add contDiff_im_fst.contDiffAt)
  have hc := (Complex.ofRealCLM.contDiff.contDiffAt.comp q hm).prodMk
    (show ContDiffAt ℝ ∞ (fun _ : Ambient => (0 : ℂ)) q from contDiffAt_const)
  rw [redesign_correction_formula]
  exact hl.sub hc

theorem zero_local_radii_pos (σ : ℝ) : 0 < collarRadius1 0 σ ∧ 0 < collarRadius2 0 σ := by
  simp only [collarRadius1,collarRadius2,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,sub_zero]
  have hn : 0 < normalRadius := by norm_num [normalRadius]
  constructor <;> linarith [neg_abs_le σ,le_abs_self σ]

theorem endpoint_abs_phase (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hx : jSide j*(q.1.re-jTau j) = P.η₀) : |q.1.re-jTau j| = P.η₀ := by
  cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte] at hx ⊢
  · rw [abs_of_pos (by linarith [P.η₀_pos])]; linarith
  · rw [abs_of_neg (by linarith [P.η₀_pos])]; linarith

theorem endpoint_redesign_value (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hx : jSide j*(q.1.re-jTau j) = P.η₀) :
    jLocalR2 (sign k) j P.lam P.η₀ q = jLocalR (sign k) j P.lam q := by
  have hc := endpoint_cutoff_zero j P.η₀_pos q (endpoint_abs_phase P j q hx)
  simp [jLocalR2,hc]

theorem endpoint_model_derivative (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hx : jSide j*(q.1.re-jTau j) = P.η₀) :
    (fderiv ℝ (endpointModel P j) q).IsInvertible := by
  have hσ := endpoint_local_sigma_ne_zero P j q hq hx
  obtain ⟨Q,hQ⟩ := parent_local_model_inverse P
  have hl := jLocalR_smooth_off_corner P j q (hQ q hq).1 hσ
  have hr := regDepth_smooth_off_core P q (hq.2.resolve_left (by simp [hz]))
  have ha := endpoint_abs_phase P j q hx
  have hn : q.1.re-jTau j ≠ 0 := by intro h; rw [h,abs_zero] at ha; linarith [P.η₀_pos]
  have hs := redesign_smooth_of_constituents P j q hn hl hr
  have hi : (fderiv ℝ (jLocalR2 (sign k) j P.lam P.η₀) q).IsInvertible := by
    rw [endpoint_redesign_derivative_eq (sign k) j P.lam P.η₀_pos q ha
      (hl.differentiableAt (by simp)) (hr.differentiableAt (by simp))]
    exact local_polar_derivative_invertible P j q hq hσ
  have hp : 0 < (jLocalR2 (sign k) j P.lam P.η₀ q).1.re ∧
      0 < (jLocalR2 (sign k) j P.lam P.η₀ q).1.im := by
    rw [endpoint_redesign_value P j q hx,jLocalR_write]
    cases j
    · change 0 < collarRadius1 _ _ ∧ 0 < collarRadius2 _ _
      change 0 < collarRadius1 (-q.1.im) _ ∧ 0 < collarRadius2 (-q.1.im) _
      simpa [hz] using zero_local_radii_pos ((localParentCoordinates P 0 0 q) 1)
    · change 0 < collarRadius2 _ _ ∧ 0 < collarRadius1 _ _
      change 0 < collarRadius2 (-q.1.im) _ ∧ 0 < collarRadius1 (-q.1.im) _
      exact (by simpa [hz] using (zero_local_radii_pos ((localParentCoordinates P 0 0 q) 1)).symm)
  have hd : ContDiffAt ℝ ∞ (jDisk (sign k) (FiniteKinkPorts.center (k,j)))
      (jLocalR2 (sign k) j P.lam P.η₀ q) := (contDiff_jDisk _ _).contDiffAt
  exact derivative_invertible_comp _ _ q hs hd hi (disk_derivative_invertible _ _ _ hp.1 hp.2)

theorem endpoint_model_smooth_nearby (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hx : jSide j*(q.1.re-jTau j) = P.η₀) :
    ∀ᶠ r : Ambient in 𝓝 q, ContDiffAt ℝ ∞ (endpointModel P j) r := by
  obtain ⟨Q,hQ⟩ := local_neighborhood_inverse P hq
  have hσ := endpoint_local_sigma_ne_zero P j q hq hx
  have hc := (Filter.Eventually.self_of_nhds hQ).1.comp q toCollar_contDiff.contDiffAt
  have hn : ∀ᶠ r : Ambient in 𝓝 q, (collarCoordR (sign k) P.lam (toCollar r)).2.1 ≠ 0 :=
    hc.continuousAt.snd.fst.eventually (isOpen_ne.mem_nhds hσ)
  have hphase : q.1.re-jTau j ≠ 0 := by
    have he := endpoint_abs_phase P j q hx
    intro h; rw [h,abs_zero] at he; linarith [P.η₀_pos]
  have hpn : ∀ᶠ r : Ambient in 𝓝 q, r.1.re-jTau j ≠ 0 :=
    ((Complex.continuous_re.comp continuous_fst).continuousAt.sub continuousAt_const).eventually (isOpen_ne.mem_nhds hphase)
  have hcore : ∀ᶠ r : Ambient in 𝓝 q, ExplicitFiniteGeneratorTubes.radius sign k < ‖r.2‖ :=
    continuous_snd.norm.continuousAt.eventually (isOpen_Ioi.mem_nhds (hq.2.resolve_left (by simp [hz])))
  filter_upwards [hQ,hn,hpn,hcore] with r hr hs hp hc
  have hl := jLocalR_smooth_off_corner P j r hr.1 hs
  exact (contDiff_jDisk (sign k) (FiniteKinkPorts.center (k,j))).contDiffAt.comp r
    (redesign_smooth_of_constituents P j r hp hl (regDepth_smooth_off_core P r hc))
end Poincare4D.SBA5.R4
