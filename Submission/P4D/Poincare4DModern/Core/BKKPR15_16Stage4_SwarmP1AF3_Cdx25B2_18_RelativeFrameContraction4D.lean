import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_17_ExactPunctureBoundary4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A relative full-framing transition can be contracted over the base
disk, rather than interpolating two arbitrary normal matrices in a
possibly singular way. The contracted map keeps the zero section,
is identical to the transition wherever the cutoff is one, and
becomes a constant-in-base normal reparametrization where it is zero.
Its rank-four derivative along the whole zero section is proved here. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

abbrev Cdx25B2FrameProduct := Euc 2 × Euc 2

/-- Contract the base argument of the transition while retaining its
normal component. The tangential displacement is switched off smoothly. -/
def cdx25B2_contractFrame (τ : Cdx25B2FrameProduct → Cdx25B2FrameProduct)
    (χ : Euc 2 → ℝ) (p : Cdx25B2FrameProduct) : Cdx25B2FrameProduct :=
  let x := χ p.1 • p.1
  (p.1 + χ p.1 • ((τ (x,p.2)).1-x),(τ (x,p.2)).2)

theorem cdx25B2_contractFrame_one
    (τ : Cdx25B2FrameProduct → Cdx25B2FrameProduct) (χ : Euc 2 → ℝ)
    (p : Cdx25B2FrameProduct) (hχ : χ p.1 = 1) :
    cdx25B2_contractFrame τ χ p = τ p := by
  simp [cdx25B2_contractFrame,hχ]

theorem cdx25B2_contractFrame_zero
    (τ : Cdx25B2FrameProduct → Cdx25B2FrameProduct) (χ : Euc 2 → ℝ)
    (p : Cdx25B2FrameProduct) (hχ : χ p.1 = 0) :
    cdx25B2_contractFrame τ χ p = (p.1,(τ (0,p.2)).2) := by
  simp [cdx25B2_contractFrame,hχ]

theorem cdx25B2_contractFrame_core
    (τ : Cdx25B2FrameProduct → Cdx25B2FrameProduct) (χ : Euc 2 → ℝ)
    (u : Euc 2) (hτ : τ (χ u • u,0) = (χ u • u,0)) :
    cdx25B2_contractFrame τ χ (u,0) = (u,0) := by
  simp [cdx25B2_contractFrame,hτ]

/-- A coordinate transition fixing the zero section has identity
differential on the tangent plane. -/
theorem cdx25B2_transition_tangent
    {τ : Cdx25B2FrameProduct → Cdx25B2FrameProduct}
    {u : Euc 2} (hτ : DifferentiableAt ℝ τ (u,0))
    (hCore : ∀ᶠ v in 𝓝 u, τ (v,0) = (v,0)) (a : Euc 2) :
    fderiv ℝ τ (u,0) (a,0) = (a,0) := by
  let I : Euc 2 →L[ℝ] Cdx25B2FrameProduct :=
    (ContinuousLinearMap.id ℝ (Euc 2)).prod 0
  have hi : I u = (u,0) := rfl
  have hf : HasFDerivAt (τ ∘ I) ((fderiv ℝ τ (u,0)).comp I) u :=
    (hi.symm ▸ hτ.hasFDerivAt).comp u I.hasFDerivAt
  have hev : τ ∘ I =ᶠ[𝓝 u] I := hCore
  have he : (fderiv ℝ τ (u,0)).comp I = I := by
    rw [← hf.fderiv,hev.fderiv_eq,I.hasFDerivAt.fderiv]
  exact congrArg (fun L : Euc 2 →L[ℝ] Cdx25B2FrameProduct => L a) he

/-- The normal block of a regular transition fixing the zero section
is itself injective, even when its tangential-normal shear is nonzero. -/
theorem cdx25B2_transition_normal_inj
    (L : Cdx25B2FrameProduct →L[ℝ] Cdx25B2FrameProduct)
    (hL : Injective L) (hT : ∀ a : Euc 2, L (a,0) = (a,0)) :
    Injective (fun w : Euc 2 => (L (0,w)).2) := by
  intro a b hab
  let x := (L (0,a)).1 - (L (0,b)).1
  have he : L (0,a) = L ((x,0)+(0,b)) := by
    rw [map_add,hT]
    apply Prod.ext
    · change (L (0,a)).1 = x+(L (0,b)).1
      simp [x]
    · simpa using hab
  have h := congrArg (fun p : Cdx25B2FrameProduct => p.2) (hL he)
  simpa using h

/-- The relative contraction is smooth and regular at every point on
the zero section for which the contracted transition has its germ.
In particular no determinant-sign choice or linear interpolation
between incompatible frames is assumed. -/
theorem cdx25B2_contractFrame_regular
    {τ : Cdx25B2FrameProduct → Cdx25B2FrameProduct} {χ : Euc 2 → ℝ}
    (u : Euc 2) (hχ : ContDiffAt ℝ ∞ χ u)
    (hτ : ContDiffAt ℝ ∞ τ (χ u • u,0))
    (hReg : Bijective (fderiv ℝ τ (χ u • u,0)))
    (hCore : ∀ᶠ v in 𝓝 (χ u • u), τ (v,0) = (v,0)) :
    ContDiffAt ℝ ∞ (cdx25B2_contractFrame τ χ) (u,0) ∧
      Bijective (fderiv ℝ (cdx25B2_contractFrame τ χ) (u,0)) := by
  let p : Cdx25B2FrameProduct := (u,0)
  let s : Euc 2 → Euc 2 := fun v => χ v • v
  let A : Cdx25B2FrameProduct → Cdx25B2FrameProduct := fun v => (s v.1,v.2)
  let B : Cdx25B2FrameProduct → Cdx25B2FrameProduct := fun v => (s v.1,0)
  let R : Cdx25B2FrameProduct → Cdx25B2FrameProduct := (τ ∘ A)-B
  let L := fderiv ℝ τ (s u,0)
  let f := ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)
  let g := ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)
  have hs : ContDiffAt ℝ ∞ s u := hχ.smul contDiffAt_id
  have hsF : ContDiffAt ℝ ∞ (s ∘ f) p := hs.comp p f.contDiff.contDiffAt
  have hA : ContDiffAt ℝ ∞ A p := hsF.prodMk g.contDiff.contDiffAt
  have hB : ContDiffAt ℝ ∞ B p := hsF.prodMk contDiffAt_const
  have hR : ContDiffAt ℝ ∞ R p := (hτ.comp p hA).sub hB
  have hχF : ContDiffAt ℝ ∞ (χ ∘ f) p := hχ.comp p f.contDiff.contDiffAt
  have hRf : ContDiffAt ℝ ∞ (f ∘ R) p := f.contDiff.contDiffAt.comp p hR
  have hRg : ContDiffAt ℝ ∞ (g ∘ R) p := g.contDiff.contDiffAt.comp p hR
  have hPform : cdx25B2_contractFrame τ χ =
      (fun v : Cdx25B2FrameProduct => (f v + (χ ∘ f) v • (f ∘ R) v,(g ∘ R) v)) := by
    funext v
    simp [cdx25B2_contractFrame,f,g,R,A,B,s]
  have hP : ContDiffAt ℝ ∞ (cdx25B2_contractFrame τ χ) p := by
    rw [hPform]
    exact (f.contDiff.contDiffAt.add (hχF.smul hRf)).prodMk hRg
  have hR0 : R p = 0 := by
    change τ (χ u • u,0)-(χ u • u,0) = 0
    rw [hCore.self_of_nhds,sub_self]
  have htang := cdx25B2_transition_tangent (hτ.differentiableAt (by simp)) hCore
  let J := (fderiv ℝ s u).comp f
  have hsfd : HasFDerivAt (s ∘ f) J p :=
    (hs.differentiableAt (by simp)).hasFDerivAt.comp p f.hasFDerivAt
  have hafd : HasFDerivAt A (J.prod g) p := hsfd.prodMk g.hasFDerivAt
  have hbfd : HasFDerivAt B (J.prod 0) p := hsfd.prodMk (hasFDerivAt_const _ _)
  have hrfd : HasFDerivAt R (L.comp (J.prod g)-J.prod 0) p :=
    ((hτ.differentiableAt (by simp)).hasFDerivAt.comp p hafd).sub hbfd
  let LR := L.comp (J.prod g)-J.prod 0
  have hrval (a b : Euc 2) : LR (a,b) = L (0,b) := by
    change L (J (a,b),b)-(J (a,b),0) = L (0,b)
    rw [show (J (a,b),b) = (J (a,b),0)+(0,b) by simp,
        map_add,htang]
    abel
  have hrf := f.hasFDerivAt.comp p hrfd
  have hrg := g.hasFDerivAt.comp p hrfd
  have hχfd := (hχF.differentiableAt (by simp)).hasFDerivAt
  have hsmul := hχfd.smul hrf
  have hpf := (f.hasFDerivAt.add hsmul).prodMk hrg
  have hfd := hpf.fderiv
  have hval (a b : Euc 2) :
      fderiv ℝ (cdx25B2_contractFrame τ χ) p (a,b) =
        (a+χ u • (L (0,b)).1,(L (0,b)).2) := by
    rw [hPform]
    change (fderiv ℝ (fun x => (((f : Cdx25B2FrameProduct → Euc 2) + (χ ∘ f) • (f ∘ R)) x,(g ∘ R) x)) p) (a,b) = _
    rw [hfd]
    change (a + (χ u • (LR (a,b)).1 +
      (fderiv ℝ (χ ∘ f) p (a,b)) • (R p).1), (LR (a,b)).2) = _
    rw [hR0,hrval]
    simp
  have hn : Injective (fun w : Euc 2 => (L (0,w)).2) :=
    cdx25B2_transition_normal_inj L hReg.1 htang
  have hinj : Injective (fderiv ℝ (cdx25B2_contractFrame τ χ) p) := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ he
    rw [hval,hval] at he
    have he2 := congrArg (fun p : Cdx25B2FrameProduct => p.2) he
    have hb : b = b' := hn he2
    subst b'
    exact Prod.ext (add_right_cancel (congrArg Prod.fst he)) rfl
  exact ⟨hP,hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

#print axioms cdx25B2_contractFrame_one
#print axioms cdx25B2_contractFrame_zero
#print axioms cdx25B2_contractFrame_core
#print axioms cdx25B2_transition_tangent
#print axioms cdx25B2_transition_normal_inj
#print axioms cdx25B2_contractFrame_regular
end Poincare4DModern.Core
