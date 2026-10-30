import AnnularCompactTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAnnularCompactSupportedIsotopy
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ActualAnnularNormalJetIsotopy ActualUniformZeroFamilyRoom

/-- The full spacetime block derivative is invertible when its actual spatial
slice is invertible. The time-to-space block is retained, not set to zero. -/
theorem augmented_linear_invertible (L : (ℝ × (ℂ × ℂ)) →L[ℝ] (ℂ × ℂ))
    (hL : (L.comp (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ))).IsInvertible) :
    ((ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)).prod L).IsInvertible := by
  obtain ⟨e,he⟩ := hL
  have hv : ∀ v : ℂ × ℂ,L (0,v)=e v := by
    intro v
    exact (congrArg (fun A : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) => A v) he).symm
  have hsplit : ∀ q : ℝ × (ℂ × ℂ),L q=L (q.1,0)+e q.2 := by
    intro q
    have hq : q=(q.1,0)+(0,q.2) := by ext <;> simp
    calc
      L q=L ((q.1,0)+(0,q.2)) := congrArg L hq
      _=L (q.1,0)+e q.2 := by rw [map_add,hv]
  let back : (ℝ × (ℂ × ℂ)) →L[ℝ] (ℝ × (ℂ × ℂ)) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)).prod
      (e.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))-
          L.comp ((ContinuousLinearMap.inl ℝ ℝ (ℂ × ℂ)).comp
            (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)))))
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=back)
  · apply ContinuousLinearMap.ext
    intro q
    apply Prod.ext
    · rfl
    · change L (q.1,e.symm (q.2-L (q.1,0)))=q.2
      rw [hsplit,e.apply_symm_apply]
      abel
  · apply ContinuousLinearMap.ext
    intro q
    apply Prod.ext
    · rfl
    · change e.symm (L q-L (q.1,0))=q.2
      rw [hsplit]
      simp

theorem augmented_family_native_invertible
    (Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (W : Set (ℝ × (ℂ × ℂ)))
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ Psi W)
    (q : ℝ × (ℂ × ℂ)) (hq : q∈W)
    (hSlice : (fderiv ℝ (fun p => Psi (q.1,p)) q.2).IsInvertible) :
    (fderiv ℝ (augmentedZeroFamily Psi) q).IsInvertible := by
  have hd := (hf.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
  have hcomp := (hd.hasFDerivAt.comp q.2
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) q.1 q.2)).fderiv
  have hSlice' : ((fderiv ℝ Psi q).comp
      (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ))).IsInvertible := by
    rw [←hcomp]
    exact hSlice
  have haug := (hasFDerivAt_fst (𝕜:=ℝ) (p:=q)).prodMk hd.hasFDerivAt
  have heq : fderiv ℝ (augmentedZeroFamily Psi) q=
      (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)).prod (fderiv ℝ Psi q) := haug.fderiv
  rw [heq]
  exact augmented_linear_invertible (fderiv ℝ Psi q) hSlice'

end Poincare4D.ActualAnnularCompactSupportedIsotopy
