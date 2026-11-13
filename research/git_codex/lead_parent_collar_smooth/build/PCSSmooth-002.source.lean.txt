import PCSSmoothImplicit

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.ParentCollarLead

/-- The accepted global inverse is smooth on the regularity region's image. -/
theorem pcollCornerSmoothTarget_holds : pcollCornerSmoothTarget := by
  intro negative lam δ L κ hδ hl hL hK
  have hK' : L * (1 + 16 * (1 / 16 : ℝ)) < 1 := by norm_num at *; linarith
  have hlam := hl.2.2.2.1
  let S := slab (1 / 16)
  let R := regRegion δ (1 / 16)
  let F := collarCoordR negative lam
  let Q := cornerQ negative lam
  have hleft : ∀ p ∈ S, Q (F p) = p := fun p hp => cornerQ_left negative lam hL hK' hlam p hp
  have himage : F '' S = tSlab negative (1 / 16) := image_slab negative lam hL hK' hlam
  have hQ : ContinuousOn Q (F '' S) := by
    rw [himage]
    exact ((continuous_psi negative lam hl.1.continuous).comp_continuousOn
      (continuousOn_id.prodMk (rStar_continuousOn negative lam hl.1.continuous hL hK' hlam))).prodMk continuousOn_fst
  have hR : IsOpen R := isOpen_regRegion δ (1 / 16)
  have hS : IsOpen (F '' S) := by rw [himage]; exact isOpen_tSlab negative (1 / 16)
  have he : F '' R = (F '' S) ∩ Q ⁻¹' R := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,hp.1,rfl⟩,by change Q (F p) ∈ R; rw [hleft p hp.1]; exact hp⟩
    · rintro ⟨hz,hr⟩
      obtain ⟨p,hp,rfl⟩ := hz
      refine ⟨p,?_,rfl⟩
      change Q (F p) ∈ R at hr
      rwa [hleft p hp] at hr
  refine ⟨fun p hp => (cda_collarCoordR negative hδ hl (regDepth_pos hl hp.2)).contDiffWithinAt,
    by rw [he]; exact hQ.isOpen_inter_preimage hS hR,Q,?_,fun p hp => hleft p hp.1⟩
  rintro z ⟨p,hp,rfl⟩
  have hi : imOf negative (F p).2 = p.1.2.im := im_fwd negative (regDepth lam p.2 p.1.2) p.1
  have hz : F p ∈ tSlab negative (1 / 16) := by change |imOf negative (F p).2| < 1 / 16; rw [hi]; exact hp.1
  have hζ : (⟨p.1.2.re,imOf negative (F p).2⟩ : ℂ) = p.1.2 := Complex.ext rfl hi
  have hfix : phi negative lam (F p) p.1.2.re = p.1.2.re := by
    change (cornerInv negative (regDepth lam p.2 ⟨p.1.2.re,imOf negative (F p).2⟩)
      (cornerFwd negative (regDepth lam p.2 p.1.2) p.1)).2.re = p.1.2.re
    rw [hζ,cornerInv_fwd]
  have hr : rStar negative lam (F p) = p.1.2.re :=
    fix_unique negative lam hL hK' hlam hz.le (rStar_spec negative lam hL hK' hlam hz.le) hfix
  have hpos : 0 < regDepth lam (F p).1 ⟨rStar negative lam (F p),imOf negative (F p).2⟩ := by
    rw [hr,hζ]
    exact regDepth_pos hl hp.2
  have hs := cda_rStar negative hδ hl hL hK' hz hpos
  have hd := cda_depth_comp negative hδ hl contDiffAt_id hs hpos
  exact ((cda_cornerInv_comp negative hd contDiffAt_snd hpos.ne').prodMk contDiffAt_fst).contDiffWithinAt

end Poincare4D.ParentCollarLead
#print axioms Poincare4D.ParentCollarLead.pcollCornerSmoothTarget_holds
