import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_44_FlippedWideIncoming4D

/-! Reflect the whole normal disk of the existing regular base annulus
without changing either of its carrier images. This makes the seam
model's orientation correction compatible with the certified base turn. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

theorem cdx25B2_regular_annulus_flip
    (A : Cdx25B2RegularAnnulus M) (flipW : Bool) :
    ∃ A' : Cdx25B2RegularAnnulus M,
      A'.F '' cdx25B_annulus = A.F '' cdx25B_annulus ∧
      A'.F '' cdx25B_openAnnulus = A.F '' cdx25B_openAnnulus ∧
      (∀ q : attachingRegion, A'.F (handleToEuc4 q.1) =
        A.F (handleToEuc4 (s31cFlipAtt flipW q).1)) ∧
      (∀ q : attachingRegion,
        A'.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,tgReflY2D flipW q.1.2.1))) := by
  let J := s31cFlipNormal4D flipW
  have hj (p : Euc4) : J p = euc2ProdToEuc4 ((euc4ToEuc2Prod p).1,
      tgReflY2D flipW (euc4ToEuc2Prod p).2) := by
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod p]
    exact s31cFlipNormal4D_apply flipW _ _
  have hNorm (p : Euc4) :
      ‖(euc4ToEuc2Prod (J p)).1‖ = ‖(euc4ToEuc2Prod p).1‖ ∧
      ‖(euc4ToEuc2Prod (J p)).2‖ = ‖(euc4ToEuc2Prod p).2‖ := by
    rw [hj,euc4ToEuc2Prod_euc2ProdToEuc4,tgReflY2D_norm]
    exact ⟨rfl,rfl⟩
  have hAnn : MapsTo J cdx25B_annulus cdx25B_annulus := by
    intro p hp
    exact ⟨by rw [(hNorm p).1]; exact hp.1,by rw [(hNorm p).1]; exact hp.2.1,
      by rw [(hNorm p).2]; exact hp.2.2⟩
  have hOpenAnn : MapsTo J cdx25B_openAnnulus cdx25B_openAnnulus := by
    intro p hp
    exact ⟨by rw [(hNorm p).1]; exact hp.1,by rw [(hNorm p).1]; exact hp.2.1,
      by rw [(hNorm p).2]; exact hp.2.2⟩
  obtain ⟨hU,hcd,hbij⟩ := cdx25B2_precomp_regular (U := univ) (V := A.U)
    isOpen_univ A.hU A.hcd A.hbij J.contDiff.contDiffOn
      (fun p _ => by rw [J.fderiv]; exact s31cFlipNormal4D_bijective flipW)
  let A' : Cdx25B2RegularAnnulus M := {
    U := univ ∩ J ⁻¹' A.U
    F := A.F ∘ J
    hU := hU
    hSub := fun p hp => ⟨mem_univ _,A.hSub (hAnn hp)⟩
    hcd := hcd
    hbij := hbij
    hinj := fun p hp q hq he => (s31cFlipNormal4D_bijective flipW).1 (A.hinj (hAnn hp) (hAnn hq) he) }
  have hImage {S : Set Euc4} (hS : MapsTo J S S) : A'.F '' S = A.F '' S := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨J p,hS hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨J p,hS hp,congrArg A.F (s31cFlipNormal4D_invol flipW p)⟩
  refine ⟨A',hImage hAnn,hImage hOpenAnn,?_,?_⟩
  · intro q
    change A.F (J (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))) = _
    rw [s31cFlipNormal4D_apply]
    rfl
  · intro q
    change A.F (J (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1))) = _
    rw [s31cFlipNormal4D_apply]

#print axioms cdx25B2_regular_annulus_flip
end Poincare4DModern.Core
