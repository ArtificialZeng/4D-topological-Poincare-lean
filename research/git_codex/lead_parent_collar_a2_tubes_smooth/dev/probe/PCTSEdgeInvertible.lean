import PCTSEdgeFormula
import PCTSEdgeDeriv
import PCTSPortInverse

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient)

/-- Local port-polar invertibility is inferred from the actual local chart coordinate
map and its exact disk representation. No global map-injection premise is used. -/
theorem local_polar_invertible {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : Ambient)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hn : q.1.im < 0) : (fderiv ℝ (jLocalR (sign k) j T.coordinates.lam) q).IsInvertible := by
  let A := fderiv ℝ (jLocalR (sign k) j T.coordinates.lam) q
  let B := fderiv ℝ (jDisk (sign k) (FiniteKinkPorts.center (k,j))) (jLocalR (sign k) j T.coordinates.lam q)
  have hl := edge_jLocalR_smooth (sign k) j T.coordinates.lam
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) T.coordinates.profile q hn
  have hh := fderiv_comp q ((contDiff_jDisk (sign k) (FiniteKinkPorts.center (k,j))).differentiable (by simp) _)
    (hl.differentiableAt (by simp))
  have heq : jDisk (sign k) (FiniteKinkPorts.center (k,j)) ∘ jLocalR (sign k) j T.coordinates.lam =
      localDiskF sign k j T.coordinates.lam := funext (jDisk_jLocalR sign k j T.coordinates.lam)
  rw [heq] at hh
  obtain ⟨e,he⟩ := localDiskF_invertible T j q hq hn
  have hBA : B.comp A = e.toContinuousLinearMap := hh.symm.trans he.symm
  have hinj : Function.Injective A := by
    intro u v h
    have hx := congrArg B h
    change (B.comp A) u = (B.comp A) v at hx
    rw [hBA] at hx
    exact e.injective hx
  let eA := (LinearMap.linearEquivOfInjective (A : Ambient →ₗ[ℝ] Ambient) hinj rfl).toContinuousLinearEquiv
  exact ⟨eA,ContinuousLinearMap.ext fun _ => rfl⟩

/-- Full polar differential invertibility on BOTH sides of the positive box edge,
using the junction certificate inside, flat-jet equality at the edge, and local facts outside. -/
theorem edge_polar_invertible {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (τ₀ : ℝ) (q : Ambient)
    (hq : q ∈ localEdge j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀) :
    (fderiv ℝ (jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η) q).IsInvertible := by
  have hp := hq.1.1.1
  have hn : q.1.im < 0 := hq.1.2
  have hlo := hq.2.1
  have hhi := hq.2.2
  have hη := T.coordinates.η_pos
  have hs0 : 0 ≤ jSide j*(q.1.re-jTau j) := by linarith
  have habs := nonneg_side_abs j q hs0
  rcases lt_trichotomy |q.1.re-jTau j| T.coordinates.η with hi|he|ho
  · have hbox : q ∈ jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) T.ρ T.coordinates.η := by
      refine ⟨hi,?_,hp.1.2.1.trans T.disk_lt,Or.inl hn⟩
      have hh := T.small.epsilon_bound
      exact hp.1.1.trans_le (by change T.small.data.ε ≤ T.small.data.η; linarith [T.small.data.η_pos])
    have hd0 : 0 < regDepth T.coordinates.lam (-q.1.im) q.2 := by
      unfold regDepth
      apply Real.sqrt_pos.2
      nlinarith [sq_nonneg (T.coordinates.lam ‖q.2‖)]
    have hd := (cda_regDepth (ExplicitFiniteGeneratorTubes.radius_pos sign k) T.coordinates.profile hd0).comp q contDiff_toCollar.contDiffAt
    have hs : ContDiffAt ℝ ∞ (fun x : Ambient => jSide j*(x.1.re-jTau j)) q :=
      contDiffAt_const.mul (contDiff_re_fst.contDiffAt.sub contDiffAt_const)
    have hbound : regDepth T.coordinates.lam (-q.1.im) q.2 < T.coordinates.η/8 := by
      have hD : 0 ≤ -q.1.im := neg_nonneg.mpr hp.2
      have hh := (neg_le_abs q.1.im).trans_lt hp.1.1
      exact (regDepth_le_add T.coordinates.profile hD q.2).trans_lt (by linarith [prepared_edge_fits T])
    have hgap : 0 < jSide j*(q.1.re-jTau j)-regDepth T.coordinates.lam (-q.1.im) q.2/2 := by linarith
    have hN₁ : ∀ᶠ x : Ambient in 𝓝 q, 0 < regDepth T.coordinates.lam (-x.1.im) x.2 :=
      hd.continuousAt.eventually (Ioi_mem_nhds hd0)
    have hN₂ : ∀ᶠ x : Ambient in 𝓝 q,
        0 < jSide j*(x.1.re-jTau j)-regDepth T.coordinates.lam (-x.1.im) x.2/2 :=
      (hs.sub (hd.div_const 2)).continuousAt.eventually (Ioi_mem_nhds hgap)
    have heq : jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η =ᶠ[𝓝 q]
        jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η := by
      filter_upwards [hN₁,hN₂] with x hx₁ hx₂
      exact (edge_local_polar (sign k) j T.coordinates.lam T.coordinates.η x hx₁ (by linarith)).symm
    rw [heq.fderiv_eq]
    exact (T.small.data.good j).2.2.1 q ⟨hbox,hn.le⟩
  · rw [edge_jLocalR2_fderiv_eq (sign k) j T.coordinates.lam
      (ExplicitFiniteGeneratorTubes.radius_pos sign k) T.coordinates.profile hη q hn he]
    exact local_polar_invertible T j q hp hn
  · have hN : ∀ᶠ x : Ambient in 𝓝 q, T.coordinates.η < |x.1.re-jTau j| :=
      (isOpen_lt continuous_const ((contDiff_re_fst.continuous.sub continuous_const).abs)).mem_nhds ho
    have heq : jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η =ᶠ[𝓝 q]
        jLocalR (sign k) j T.coordinates.lam := by
      filter_upwards [hN] with x hx
      exact jLocalR2_far (sign k) j T.coordinates.lam hη x hx.le
    rw [heq.fderiv_eq]
    exact local_polar_invertible T j q hp hn

/-- Differential invertibility of the SAME physical canonical-coordinate formula used
by local_edge_formula, on its entire two-sided edge interval. -/
theorem edgeDiskF_invertible {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (τ₀ : ℝ) (q : Ambient)
    (hq : q ∈ localEdge j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀) :
    (fderiv ℝ (edgeDiskF sign k j T.coordinates.lam T.coordinates.η) q).IsInvertible := by
  have hn : q.1.im < 0 := hq.1.2
  have hη := T.coordinates.η_pos
  have hlo := hq.2.1
  have hhi := hq.2.2
  have habs := nonneg_side_abs j q (by linarith)
  have hx : |q.1.re-jTau j| < 2*T.coordinates.η := by rw [habs]; linarith
  have hx0 : q.1.re-jTau j ≠ 0 := by
    apply abs_pos.mp
    rw [habs]
    linarith
  obtain ⟨hr,hρ,_⟩ := edge_disk_data T j q hq.1.1.1 hn hx
  have hR := edge_jLocalR2_smooth (sign k) j T.coordinates.lam
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) T.coordinates.profile T.coordinates.η q hn hx0
  obtain ⟨eR,heR⟩ := edge_polar_invertible T j τ₀ q hq
  obtain ⟨eD,heD⟩ := jDisk_invertible (sign k) (FiniteKinkPorts.center (k,j)) _ hr hρ
  refine ⟨eR.trans eD,?_⟩
  change eD.toContinuousLinearMap.comp eR.toContinuousLinearMap =
    fderiv ℝ (jDisk (sign k) (FiniteKinkPorts.center (k,j)) ∘ jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η) q
  rw [fderiv_comp q ((contDiff_jDisk _ _).differentiable (by simp) _) (hR.differentiableAt (by simp)),← heR,← heD]

end PCTS
end Poincare4D.ParentCollarLead
