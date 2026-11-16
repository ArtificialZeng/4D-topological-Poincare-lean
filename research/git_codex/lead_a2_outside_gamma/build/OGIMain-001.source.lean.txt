import OGIMonotone

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.OGI
open BoundaryPeriodicOutside GlobalSelfPlumbing

theorem x_factor_pos {t : ℝ} (ht : t ∈ Icc 0 1) (u : ℝ) :
    0 < 1+2*hump t-(portRadius+5*portRadius*hump t)*Real.sin (u/2) := by
  have hh := hump_nonneg ht
  have h := mul_le_mul_of_nonneg_left (Real.sin_le_one (u/2))
    (show 0 ≤ portRadius+5*portRadius*hump t by positivity)
  norm_num [portRadius] at *
  linarith

theorem x_nonneg_iff {t : ℝ} (ht : t ∈ Icc 0 1) (u : ℝ) :
    0 ≤ (gamma t u).re ↔ t ≤ 1/2 := by
  rw [gamma_re,gammaX]
  have hp := x_factor_pos ht u
  rw [mul_nonneg_iff_of_pos_right hp]
  constructor <;> intro h <;> linarith

theorem right_inj : InjOn (fun p : ℝ × ℝ => gamma p.1 p.2)
    (Icc (1/2:ℝ) 1 ×ˢ Icc (-(1/16:ℝ)) (1/16)) := by
  intro a ha b hb he
  change gamma a.1 a.2 = gamma b.1 b.2 at he
  have he' : gamma (1-a.1) a.2=gamma (1-b.1) b.2 := by rw [gamma_reflect,gamma_reflect,he]
  have hm := left_inj (x₁ := (1-a.1,a.2)) (x₂ := (1-b.1,b.2))
    ⟨⟨by linarith [ha.1.2],by linarith [ha.1.1]⟩,ha.2⟩
    ⟨⟨by linarith [hb.1.2],by linarith [hb.1.1]⟩,hb.2⟩ he'
  have h1 := congrArg Prod.fst hm
  have h2 := congrArg Prod.snd hm
  exact Prod.ext (by dsimp at h1; linarith) h2

theorem strip_inj : InjOn (fun p : ℝ × ℝ => gamma p.1 p.2)
    (Icc (0:ℝ) 1 ×ˢ Icc (-(1/16:ℝ)) (1/16)) := by
  intro a ha b hb he
  change gamma a.1 a.2 = gamma b.1 b.2 at he
  have hx : (gamma a.1 a.2).re=(gamma b.1 b.2).re := congrArg Complex.re he
  by_cases hal : a.1 ≤ 1/2
  · have hbl : b.1 ≤ 1/2 := (x_nonneg_iff hb.1 b.2).mp
      (hx ▸ (x_nonneg_iff ha.1 a.2).mpr hal)
    exact left_inj ⟨⟨ha.1.1,hal⟩,ha.2⟩ ⟨⟨hb.1.1,hbl⟩,hb.2⟩ he
  · have hbr : 1/2 ≤ b.1 := by
      by_contra h
      have hbl : b.1 ≤ 1/2 := by linarith
      have hna := (x_nonneg_iff ha.1 a.2).mp
        (hx.symm ▸ (x_nonneg_iff hb.1 b.2).mpr hbl)
      exact hal hna
    exact right_inj ⟨⟨by linarith,ha.1.2⟩,ha.2⟩ ⟨⟨hbr,hb.1.2⟩,hb.2⟩ he

end Poincare4D.ParentCollarLead.OGI
namespace Poincare4D.ParentCollarLead.PCA2

theorem outsideGammaInjective_holds : OutsideGammaInjective := by
  intro a ha b hb he
  exact OGI.strip_inj ⟨ha.1,⟨ha.2.1.le,ha.2.2.le⟩⟩
    ⟨hb.1,⟨hb.2.1.le,hb.2.2.le⟩⟩ he

end Poincare4D.ParentCollarLead.PCA2
