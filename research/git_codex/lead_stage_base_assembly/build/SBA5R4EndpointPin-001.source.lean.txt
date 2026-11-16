import SBA5R4EndpointData
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open InteriorHalfSpace (E4)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem endpoint_local_data_nearby (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hx : jSide j*(q.1.re-jTau j) = P.η₀) :
    ∀ᶠ r : Ambient in 𝓝 q,
      (if j then (collarCoordR (sign k) P.lam (toCollar r)).2.1 < 0
        else 0 < (collarCoordR (sign k) P.lam (toCollar r)).2.1) ∧
      0 < collarRadius1 (-r.1.im) (collarCoordR (sign k) P.lam (toCollar r)).2.1 ∧
      0 < collarRadius2 (-r.1.im) (collarCoordR (sign k) P.lam (toCollar r)).2.1 ∧
      P.η₀/2 < jSide j*(r.1.re-jTau j) ∧ jSide j*(r.1.re-jTau j) < 2*P.η₀ := by
  obtain ⟨Q,hQ⟩ := parent_local_model_inverse P
  have hc := ((hQ q hq).1).comp q toCollar_contDiff.contDiffAt
  have hs := endpoint_local_sigma_sign P j q hq hx
  have hsn : ∀ᶠ r : Ambient in 𝓝 q, if j then (collarCoordR (sign k) P.lam (toCollar r)).2.1 < 0
      else 0 < (collarCoordR (sign k) P.lam (toCollar r)).2.1 := by
    cases j
    · exact hc.continuousAt.snd.fst.eventually (isOpen_Ioi.mem_nhds hs)
    · exact hc.continuousAt.snd.fst.eventually (isOpen_Iio.mem_nhds hs)
  have hM := (local_parent_coordinates_smooth P 0 0 q hq).continuousAt
  have hR₁ : Continuous (fun y : E4 => collarRadius1 (y 0) (y 1)) := by unfold collarRadius1; fun_prop
  have hR₂ : Continuous (fun y : E4 => collarRadius2 (y 0) (y 1)) := by unfold collarRadius2; fun_prop
  have hpos := zero_local_radii_pos ((collarCoordR (sign k) P.lam (toCollar q)).2.1)
  have hp₁ : 0 < collarRadius1 (-q.1.im) (collarCoordR (sign k) P.lam (toCollar q)).2.1 := by simpa [hz] using hpos.1
  have hp₂ : 0 < collarRadius2 (-q.1.im) (collarCoordR (sign k) P.lam (toCollar q)).2.1 := by simpa [hz] using hpos.2
  have hn₁ := (hR₁.continuousAt.comp hM).eventually (isOpen_Ioi.mem_nhds hp₁)
  have hn₂ := (hR₂.continuousAt.comp hM).eventually (isOpen_Ioi.mem_nhds hp₂)
  have hp : Continuous (fun r : Ambient => jSide j*(r.1.re-jTau j)) := by fun_prop
  have hpn := hp.continuousAt.eventually (isOpen_Ioo.mem_nhds
    (show P.η₀/2 < jSide j*(q.1.re-jTau j) ∧ jSide j*(q.1.re-jTau j) < 2*P.η₀ by rw [hx]; constructor <;> linarith [P.η₀_pos]))
  filter_upwards [hsn,hn₁,hn₂,hpn] with r hs h1 h2 hp
  exact ⟨hs,h1,h2,hp⟩

theorem cutoff_far_zero {η X : ℝ} (hη : 0 < η) (hX : η ≤ |X|) : jCut η X = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : 1 ≤ |X|/η := by rw [le_div_iff₀ hη]; simpa using hX
  change 2-2*|X|/η ≤ 0
  rw [show 2*|X|/η = 2*(|X|/η) by ring]
  linarith

theorem endpoint_model_pinning_nearby (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hx : jSide j*(q.1.re-jTau j) = P.η₀) :
    ∀ᶠ r : Ambient in 𝓝 q, r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      SBase.FullPortRep sign (k,j) (endpointModel P j r) (P.G r) := by
  filter_upwards [endpoint_local_data_nearby P j q hq hz hx,endpoint_polar_single_formula P j q hq hz hx]
    with r hr he hmem
  by_cases hc : jSide j*(r.1.re-jTau j) < P.η₀
  · obtain ⟨hreg,hg⟩ := P.cone_formula j r ⟨hmem.1,RevPC.parentPiece_im hmem⟩ (parent_regular P hmem)
      (by linarith [hr.2.2.2.1,P.η₀_pos]) hc
    change SBase.FullPortRep sign (k,j) (jDisk (sign k) (FiniteKinkPorts.center (k,j)) _) _
    rw [← he,hg]
    exact cdisk_fullPortRep (k,j) ⟨_,hreg⟩
  · have hc : P.η₀ ≤ jSide j*(r.1.re-jTau j) := le_of_not_gt hc
    have hphase : P.η₀ ≤ r.1.re ∧ r.1.re ≤ 1/2-P.η₀ := by
      cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte] at hc hr ⊢ <;>
        constructor <;> linarith [P.η₀_small]
    have habs : P.η₀ ≤ |r.1.re-jTau j| := by
      cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] at hc ⊢
      · exact hc.trans (le_abs_self _)
      · exact hc.trans (neg_le_abs _)
    have heq : jLocalR2 (sign k) j P.lam P.η₀ r = jLocalR (sign k) j P.lam r := by
      simp [jLocalR2,cutoff_far_zero P.η₀_pos habs]
    change SBase.FullPortRep sign (k,j) (jDisk (sign k) (FiniteKinkPorts.center (k,j)) _) _
    rw [heq]
    exact local_polar_fullPortRep P j r hmem hphase.1 hphase.2 hr.1 hr.2.1 hr.2.2.1

theorem endpoint_model_base_gt (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hx : jSide j*(q.1.re-jTau j) = P.η₀) :
    normalRadius < dist (endpointModel P j q).1 (FiniteKinkPorts.center (k,j)) := by
  have hs := endpoint_local_sigma_sign P j q hq hx
  have he := endpoint_redesign_value P j q hx
  change normalRadius < dist (jDisk (sign k) (FiniteKinkPorts.center (k,j)) (jLocalR2 (sign k) j P.lam P.η₀ q)).1 _
  rw [he,jLocalR_write,dist_eq_norm]
  simp only [jDisk,add_sub_cancel_left,norm_smul,norm_expI,mul_one]
  cases j
  · simp only [Bool.false_eq_true,↓reduceIte] at hs
    change normalRadius < ‖collarRadius1 (-q.1.im) (collarCoordR (sign k) P.lam (toCollar q)).2.1‖
    rw [hz,neg_zero,Real.norm_of_nonneg (zero_local_radii_pos _).1.le]
    simp only [collarRadius1,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,sub_zero,abs_of_pos hs]
    linarith
  · simp only [↓reduceIte] at hs
    change normalRadius < ‖collarRadius2 (-q.1.im) (collarCoordR (sign k) P.lam (toCollar q)).2.1‖
    rw [hz,neg_zero,Real.norm_of_nonneg (zero_local_radii_pos _).2.le]
    simp only [collarRadius2,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,sub_zero,abs_of_neg hs]
    linarith
end Poincare4D.SBA5.R4
