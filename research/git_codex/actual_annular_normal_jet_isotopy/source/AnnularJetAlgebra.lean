import AnnularJetTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAnnularNormalJetIsotopy
open Set Function Filter Metric Topology
open scoped ContDiff
open ActualNativeNormalLinearization

variable {f : ℂ × ℂ → ℂ × ℂ} {O : Set ℂ} {rho : ℝ}

theorem whole_derivative_apply (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ f (O ×ˢ ball (0:ℂ) rho))
    (htrace : ∀ z∈O,f (z,0)=(z,0)) {z : ℂ} (hz : z∈O) (p : ℂ × ℂ) :
    (fderiv ℝ f (z,0)) p=(p.1+tangentialBlock f z p.2,normalBlock f z p.2) := by
  have ht : ∀ y∈O,f (y,0)=nativeAxis 0 y := by
    intro y hy
    simpa [nativeAxis] using htrace y hy
  have hh := native_horizontal_jet hO hr hf ht hz
  have hp := congrArg (fun L : ℂ →L[ℝ] (ℂ × ℂ) => L p.1) hh
  change (fderiv ℝ f (z,0)) (p.1,0)=(p.1,0) at hp
  have hs : (fderiv ℝ f (z,0)) p=
      (fderiv ℝ f (z,0)) (p.1,0)+(fderiv ℝ f (z,0)) (0,p.2) := by
    rw [←map_add]
    congr 1
    simp
  rw [hs,hp]
  ext <;> simp [tangentialBlock,normalBlock]

/-- The actual normal derivative is invertible because the full native
derivative is invertible and its horizontal block is literally identity. -/
theorem normal_invertible (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ f (O ×ˢ ball (0:ℂ) rho))
    (htrace : ∀ z∈O,f (z,0)=(z,0)) {z : ℂ} (hz : z∈O)
    (hInv : (fderiv ℝ f (z,0)).IsInvertible) : (normalBlock f z).IsInvertible := by
  obtain ⟨E,hE⟩ := hInv
  let g : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    (E.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=g)
  · apply ContinuousLinearMap.ext
    intro y
    have he : (fderiv ℝ f (z,0)) (E.symm (0,y))=(0,y) := by
      rw [←hE]
      exact E.apply_symm_apply _
    rw [whole_derivative_apply hO hr hf htrace hz] at he
    exact congrArg Prod.snd he
  · apply ContinuousLinearMap.ext
    intro y
    have he : E (-tangentialBlock f z y,y)=(0,normalBlock f z y) := by
      change E.toContinuousLinearMap _=_
      rw [hE,whole_derivative_apply hO hr hf htrace hz]
      simp
    have hi := congrArg (fun p : ℂ × ℂ => (E.symm p).2) he
    simpa [g] using hi.symm

def triangularMap (A B : ℂ →L[ℝ] ℂ) (t : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  ((ContinuousLinearMap.fst ℝ ℂ ℂ)+t • (B.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).prod
    (A.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem triangularMap_invertible (A B : ℂ →L[ℝ] ℂ) (hA : A.IsInvertible) (t : ℝ) :
    (triangularMap A B t).IsInvertible := by
  obtain ⟨E,hE⟩ := hA
  rw [←hE]
  let g : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ)-
      t • (B.comp (E.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))).prod
      (E.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=g)
  · apply ContinuousLinearMap.ext
    intro p
    change ((p.1-t • B (E.symm p.2))+t • B (E.symm p.2),E (E.symm p.2))=p
    simp
  · apply ContinuousLinearMap.ext
    intro p
    change (p.1+t • B p.2-t • B (E.symm (E p.2)),E.symm (E p.2))=p
    simp

theorem triangularJet_invertible {z : ℂ} (hA : (normalBlock f z).IsInvertible) (t : ℝ) :
    (triangularJet f t z).IsInvertible :=
  triangularMap_invertible (normalBlock f z) (tangentialBlock f z) hA t

end Poincare4D.ActualAnnularNormalJetIsotopy
