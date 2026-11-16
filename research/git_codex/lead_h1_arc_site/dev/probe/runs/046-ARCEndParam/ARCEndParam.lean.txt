import ARCJetExtension
import ARCEndCoordinate
noncomputable section
open Set Function Metric Filter
open scoped Topology ContDiff NNReal
set_option linter.unusedSectionVars false
namespace ARC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Nontrivial E] [FiniteDimensional ℝ E]

/-- Compactly supported smooth endpoint graph straightening. The parameter η
is the actual local inverse of the scalar coordinate, with derivative one. -/
theorem endpoint_parameter_straightening {γ : ℝ → E} {q w : E}
    (hγ : ContDiff ℝ ∞ γ) (hγ1 : γ 1 = q) (hw : deriv γ 1 = w)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ w = 1) {R : ℝ} (hR : 0 < R) :
    ∃ (φ : E ≃ₜ E) (b : ℝ), 0 < b ∧
      ContDiff ℝ ∞ (φ : E → E) ∧ ContDiff ℝ ∞ (φ.symm : E → E) ∧
      φ q = q ∧ (∀ z, z ∉ ball q R → φ z = z) ∧
      ∀ t ∈ ball (1:ℝ) b, φ (γ t) = q + (t-1) • w := by
  obtain ⟨η, ε, hε, hηs, hη0, hηd, hright, hleft⟩ := endpoint_coordinate hγ hγ1 hw ℓ hℓ
  let S : Set E := ℓ ⁻¹' ball (0:ℝ) ε
  have hS : IsOpen S := isOpen_ball.preimage ℓ.continuous
  have hS0 : (0:E) ∈ S := by simpa [S] using hε
  let g : E → E := fun x => (η (ℓ x)-1) • w - (γ (η (ℓ x)) - q)
  have hηcomp : ContDiffOn ℝ ∞ (fun x => η (ℓ x)) S :=
    hηs.comp ℓ.contDiff.contDiffOn (fun _ hx => hx)
  have hgs : ContDiffOn ℝ ∞ g S :=
    ((hηcomp.sub contDiffOn_const).smul contDiffOn_const).sub
      ((hγ.comp_contDiffOn hηcomp).sub contDiffOn_const)
  have hg0 : g 0 = 0 := by simp [g, hη0, hγ1]
  have hηat : ContDiffAt ℝ ∞ η 0 := hηs.contDiffAt (ball_mem_nhds 0 hε)
  have hηder : HasDerivAt η 1 0 := by
    convert (hηat.differentiableAt (by simp)).hasDerivAt using 1
    exact hηd.symm
  have hcomder : HasDerivAt (γ ∘ η) w 0 := by
    have hγder : HasDerivAt γ w (η 0) := by
      rw [hη0]
      simpa only [hw] using ((hγ.differentiable (by simp)) 1).hasDerivAt
    simpa only [one_smul] using hγder.scomp 0 hηder
  have hlin : HasFDerivAt (fun x:E => γ (η (ℓ x))) (ℓ.smulRight w) 0 := by
    have hh0 : HasFDerivAt (γ ∘ η) (ContinuousLinearMap.toSpanSingleton ℝ w) (ℓ 0) := by
      simpa only [map_zero] using hcomder.hasFDerivAt
    have hh := hh0.comp (0:E) ℓ.hasFDerivAt
    convert hh using 1 <;> (ext x; simp)
  have hηlin : HasFDerivAt (fun x:E => η (ℓ x)) ℓ 0 := by
    have hh0 : HasFDerivAt η (ContinuousLinearMap.toSpanSingleton ℝ (1:ℝ)) (ℓ 0) := by
      simpa only [map_zero] using hηder.hasFDerivAt
    have hh := hh0.comp (0:E) ℓ.hasFDerivAt
    convert hh using 1 <;> (ext x; simp)
  have hgd : HasFDerivAt g (0 : E →L[ℝ] E) (0:E) := by
    have hh := ((hηlin.sub_const 1).smul_const w).sub (hlin.sub_const q)
    convert hh using 1 <;> (ext x; simp [g])
  obtain ⟨F, K, a, ha, hK, hFs, hFL, hFg, hFzero⟩ :=
    small_jet_extension hS hS0 hgs hg0 hgd.fderiv hR
  let φ₀ := perturbationHomeomorph hFL hK
  have hφ₀ := perturbation_smooth hFL hK hFs
  let shift : E ≃ₜ E := Homeomorph.addRight q
  let φ := (shift.symm.trans φ₀).trans shift
  have hform : ∀ z, φ z = z + F (z-q) := by
    intro z
    change (z + -q + F (z + -q)) + q = z + F (z-q)
    simp only [← sub_eq_add_neg]
    abel
  have hφs : ContDiff ℝ ∞ (φ:E→E) := by
    have heq : (φ:E→E) = fun z => z + F (z-q) := funext hform
    rw [heq]
    exact contDiff_id.add (hFs.comp (contDiff_id.sub contDiff_const))
  have hφi : ContDiff ℝ ∞ (φ.symm:E→E) := by
    change ContDiff ℝ ∞ (fun z => φ₀.symm (z + -q) + q)
    exact (hφ₀.2.comp (contDiff_id.add contDiff_const)).add contDiff_const
  have hF0 : F 0 = 0 := (hFg 0 (mem_ball_self ha)).trans hg0
  have hcurve : ContinuousAt (fun t => γ t - q) 1 :=
    hγ.continuous.continuousAt.sub continuousAt_const
  have hnear : {t | γ t - q ∈ ball (0:E) a} ∈ 𝓝 (1:ℝ) := by
    apply hcurve.preimage_mem_nhds
    simpa only [hγ1, sub_self] using ball_mem_nhds (0:E) ha
  obtain ⟨b, hb, hbsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hleft hnear)
  refine ⟨φ, b, hb, hφs, hφi, ?_, ?_, ?_⟩
  · rw [hform, sub_self, hF0, add_zero]
  · intro z hz
    rw [hform, hFzero (z-q) (by simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hz), add_zero]
  · intro t ht
    rw [hform, hFg _ (hbsub ht).2]
    change γ t + ((η (ℓ (γ t-q))-1) • w - (γ (η (ℓ (γ t-q))) - q)) = q + (t-1) • w
    rw [(hbsub ht).1]
    abel

end ARC
