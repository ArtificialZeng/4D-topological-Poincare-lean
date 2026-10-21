import TargetFloorPageReflection

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.BingShrinking.Whitehead

def bandMirrorRe (p : ℝ × ℂ) : ℝ × ℂ := (2*cA-p.1, p.2)
def bandMirrorIm (p : ℝ × ℂ) : ℝ × ℂ := (p.1, (starRingEnd ℂ) p.2)

theorem twice_cA_floor : 2*cA = sI+sIII := by rw [cA_eq]; unfold sI sIII; ring
theorem twice_cA_hook : 2*cA = sW1+sW2 := by rw [cA_eq]; unfold sW1 sW2; ring

theorem mirror_ΘI (σ : ℝ) : ΘIII (2*cA-σ) = ΘI σ := by
  rw [cA_eq]; unfold ΘIII ΘI; ring

theorem mirror_ΘIII (σ : ℝ) : ΘI (2*cA-σ) = ΘIII σ := by
  rw [cA_eq]; unfold ΘIII ΘI; ring

theorem mirror_φA (σ : ℝ) : φA (2*cA-σ) = -φA σ := by unfold φA; ring

theorem bandMirrorRe_mem {p : ℝ × ℂ} (hp : p ∈ Bpar) : bandMirrorRe p ∈ Bpar := by
  have hc := twice_cA_floor
  exact ⟨by dsimp [bandMirrorRe]; linarith [hp.2.1],
    by dsimp [bandMirrorRe]; linarith [hp.1], hp.2.2⟩

theorem bandMirrorIm_mem {p : ℝ × ℂ} (hp : p ∈ Bpar) : bandMirrorIm p ∈ Bpar :=
  ⟨hp.1, hp.2.1, by simpa [bandMirrorIm] using hp.2.2⟩

theorem bandPt_mirrorRe (c : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    bandPt c (bandMirrorRe p) = physicalReflect true false (bandPt c p) := by
  obtain ⟨σ, ζ⟩ := p
  have hc := twice_cA_hook
  have hf := twice_cA_floor
  change sI ≤ σ ∧ σ ≤ sIII ∧ ‖ζ‖ = 2 at hp
  dsimp [bandMirrorRe]
  rcases lt_or_ge σ sW1 with h1 | h1
  · rw [bandPt_arcI c hp.1 h1,
      bandPt_arcIII c (by linarith) (by linarith [hp.1]), mirror_ΘI]
    apply Prod.ext
    · rfl
    · cases c <;> norm_num [physicalReflect, refl_tf, bconj, map_ofNat] <;> ring
  · rcases le_or_gt σ sW2 with h2 | h2
    · rw [bandPt_hook c h1 h2, bandPt_hook c (by linarith) (by linarith)]
      apply Prod.ext
      · simp only [hookAPoint, mirror_φA, Real.cos_neg, physicalReflect]
      · apply Complex.ext
        · rw [hookAPoint_re]
          simp only [physicalReflect, refl_re, sgn, ite_true, hookAPoint_re,
            mirror_φA, Real.sin_neg]
          ring
        · rw [hookAPoint_im]
          simp only [physicalReflect, refl_im, sgn, Bool.false_eq_true, ite_false, one_mul,
            hookAPoint_im]
    · rw [bandPt_arcIII c h2 hp.2.1,
        bandPt_arcI c (by linarith [hp.2.1]) (by linarith), mirror_ΘIII]
      apply Prod.ext
      · rfl
      · cases c <;> norm_num [physicalReflect, refl_tf, bconj, map_ofNat] <;> ring

theorem bandPt_mirrorIm (c : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    bandPt c (bandMirrorIm p) = physicalReflect false true (bandPt c p) := by
  obtain ⟨σ, ζ⟩ := p
  change sI ≤ σ ∧ σ ≤ sIII ∧ ‖ζ‖ = 2 at hp
  dsimp [bandMirrorIm]
  rcases lt_or_ge σ sW1 with h1 | h1
  · rw [bandPt_arcI c hp.1 h1, bandPt_arcI c hp.1 h1]
    apply Prod.ext
    · rfl
    · cases c <;> norm_num [physicalReflect, refl_ft, bconj, map_ofNat]
  · rcases le_or_gt σ sW2 with h2 | h2
    · rw [bandPt_hook c h1 h2, bandPt_hook c h1 h2]
      apply Prod.ext
      · simp only [hookAPoint, Complex.conj_re, physicalReflect]
      · apply Complex.ext
        · rw [hookAPoint_re]
          simp only [physicalReflect, refl_re, sgn, Bool.false_eq_true, ite_false, one_mul,
            hookAPoint_re, Complex.conj_re]
        · rw [hookAPoint_im]
          simp only [physicalReflect, refl_im, sgn, ite_true, hookAPoint_im,
            Complex.conj_im]
          ring
    · rw [bandPt_arcIII c h2 hp.2.1, bandPt_arcIII c h2 hp.2.1]
      apply Prod.ext
      · rfl
      · cases c <;> norm_num [physicalReflect, refl_ft, bconj, map_ofNat]

theorem bandX_mirror (σ : ℝ) : bandX (2*cA-σ) = 1-bandX σ := by
  have hd : sIII-sI ≠ 0 := sub_ne_zero.mpr (ne_of_gt sI_lt_sIII)
  rw [twice_cA_floor]
  unfold bandX
  field_simp
  ring

theorem bandChart_mirrorRe (c : Bool) (p : ℝ × ℂ) :
    bandChart c (bandMirrorRe p) = reflectTor true false (bandChart c p) := by
  apply Prod.ext
  · change ((bandX (2*cA-p.1) : ℝ) : AddCircle (1:ℝ)) = -((bandX p.1 : ℝ) : AddCircle (1:ℝ))
    rw [bandX_mirror, ← AddCircle.coe_neg, coe_eq_coe_iff_int]
    exact ⟨1, by push_cast; ring⟩
  · rfl

theorem bandChart_mirrorIm (c : Bool) (p : ℝ × ℂ) :
    bandChart c (bandMirrorIm p) = reflectTor false true (bandChart c p) := by
  apply Prod.ext
  · rfl
  · change angCls (bconj c ((starRingEnd ℂ) p.2)) = -angCls (bconj c p.2)
    rw [bconj_conj, angCls_conj]

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
