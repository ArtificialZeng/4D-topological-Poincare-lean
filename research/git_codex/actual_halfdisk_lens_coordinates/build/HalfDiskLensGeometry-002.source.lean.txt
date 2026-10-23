import HalfDiskLensCore

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualHalfDiskLensCoordinates

theorem toLens_deficit {z : ℂ} (hz : z ∈ sourceHalfPlane) :
    (toLens z).1 * (1 - (toLens z).1) - (toLens z).2 =
      (1 - Complex.normSq z) / (4 * (1 + z.im)^2) := by
  have hd : 1 + z.im ≠ 0 := by change -1 < z.im at hz; linarith
  dsimp [toLens, Complex.normSq]
  field_simp
  ring

theorem halfDisk_in_source : upperHalfDisk ⊆ sourceHalfPlane := by
  intro z hz
  change -1 < z.im
  have hi := hz.2
  linarith

theorem lens_in_target : WholeWhitneyCollar.lens ⊆ targetHalfPlane := by
  intro p hp
  change p.2 < 1/2
  change p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ Icc 0 (p.1*(1-p.1)) at hp
  nlinarith [hp.2.2, sq_nonneg (p.1 - (1/2:ℝ))]

theorem toLens_halfDisk {z : ℂ} (hz : z ∈ upperHalfDisk) :
    toLens z ∈ WholeWhitneyCollar.lens := by
  have hsrc := halfDisk_in_source hz
  have hd : 0 < 1 + z.im := by have hi := hz.2; linarith
  have hnorm : z.re*z.re + z.im*z.im ≤ 1 := hz.1
  have hbound : -1 ≤ z.re ∧ z.re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg z.im, sq_nonneg (z.re+1), sq_nonneg (z.re-1)]
  have hlo : -1 ≤ z.re / (1 + z.im) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [hz.2]
  have hhi : z.re / (1 + z.im) ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [hz.2]
  have hdef : 0 ≤ (toLens z).1*(1-(toLens z).1) - (toLens z).2 := by
    rw [toLens_deficit hsrc]
    exact div_nonneg (sub_nonneg.mpr hz.1) (by positivity)
  change (toLens z).1 ∈ Icc (0:ℝ) 1 ∧ (toLens z).2 ∈ Icc 0 ((toLens z).1*(1-(toLens z).1))
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change 0 ≤ (1 + z.re/(1+z.im))/2; linarith
  · change (1 + z.re/(1+z.im))/2 ≤ 1; linarith
  · exact div_nonneg hz.2 (by positivity)
  · linarith

theorem fromLens_lens {p : ℝ × ℝ} (hp : p ∈ WholeWhitneyCollar.lens) :
    fromLens p ∈ upperHalfDisk := by
  have ht := lens_in_target hp
  have hs := fromLens_maps ht
  have hd : 0 < 1 - 2*p.2 := by change p.2 < 1/2 at ht; linarith
  have hpos : 0 < 4 * (1 + (fromLens p).im)^2 := by
    have hh : 0 < 1 + (fromLens p).im := by change -1 < (fromLens p).im at hs; linarith
    positivity
  have he := toLens_deficit hs
  rw [toLens_fromLens ht] at he
  have hp' : p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ Icc 0 (p.1*(1-p.1)) := hp
  have hh : 0 ≤ (1 - Complex.normSq (fromLens p))/(4*(1+(fromLens p).im)^2) := by
    rw [← he]; linarith [hp'.2.2]
  have hn := (le_div_iff₀ hpos).mp hh
  refine ⟨?_,?_⟩
  · nlinarith
  · exact div_nonneg (by linarith [hp'.2.1]) hd.le

theorem toLens_image_halfDisk : toLens '' upperHalfDisk = WholeWhitneyCollar.lens := by
  apply Subset.antisymm
  · rintro p ⟨z,hz,rfl⟩; exact toLens_halfDisk hz
  · intro p hp
    exact ⟨fromLens p,fromLens_lens hp,toLens_fromLens (lens_in_target hp)⟩

theorem halfDiskLensCoordinatesTarget_holds : halfDiskLensCoordinatesTarget := by
  exact ⟨lensChart,rfl,rfl,rfl,rfl,halfDisk_in_source,lens_in_target,
    toLens_image_halfDisk,toLens_real,toLens_circle⟩

end Poincare4D.ActualHalfDiskLensCoordinates
