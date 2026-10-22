import TriangularPath

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff
namespace Poincare4D.ActualTriangularPlumbingIsotopy
open ActualGlobalPlumbingCompatibility

/-- The ACTUAL original conjugated transition deforms to its literal
canonical signed swap. The signs come from the two original determinants. -/
theorem signedPlumbingTransitionTarget_holds : signedPlumbingTransitionTarget := by
  intro left right
  obtain ⟨_hdL,_hsL,L,hLP⟩ := triangularNormalizationTarget_holds left
  obtain ⟨_hdR,_hsR,R,hRP⟩ := triangularNormalizationTarget_holds right
  have hL := hLP
  have hR := hRP
  rcases hL with ⟨hLf,hLi,hLb,hLa,hLaxis,hLend,_hLN⟩
  rcases hR with ⟨hRf,hRi,hRb,hRa,hRaxis,hRend,_hRN⟩
  let T : ℝ → (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := fun t =>
    ((L t).trans (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ)).trans (R t).symm
  have hswap : ContDiff ℝ ∞ (Prod.swap : ℂ × ℂ → ℂ × ℂ) :=
    contDiff_snd.prodMk contDiff_fst
  have hf : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => T p.1 p.2) :=
    hRi.comp (contDiff_fst.prodMk (hswap.comp hLf))
  have hi : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => (T p.1).symm p.2) :=
    hLi.comp (contDiff_fst.prodMk (hswap.comp hRf))
  refine ⟨L,R,hLP,hRP,T,hf,hi,(fun _ _ => rfl),?_,?_,?_⟩
  · intro t ht
    dsimp only [T]
    rw [hLb t ht,hRb t ht]
    rfl
  · intro t ht
    dsimp only [T]
    rw [hLa t ht,hRa t ht]
  · intro u w
    change (R 1).symm (L 1 (u,w)).swap = _
    rw [hLend]
    apply (R 1).injective
    rw [(R 1).apply_symm_apply,hRend,reflection_involution]
    rfl

end Poincare4D.ActualTriangularPlumbingIsotopy
