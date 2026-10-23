import SeamParameters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCorrectedSeamImmersion
open Set Metric GlobalSelfPlumbing
open ActualCorrectedSeamSmoothPiecesNext ActualPeriodicBoundarySmoothPieces
open ActualBoundaryPieceImmersion ActualOutsideStripImmersion
open scoped ContDiff

def translatePhysical {n : ℕ} (k : Fin n) (p : Ambient) : Ambient :=
  (FiniteKinkGeneratorTubes.translation k p.1,p.2)

def untranslatePhysical {n : ℕ} (k : Fin n) (p : Ambient) : Ambient :=
  (p.1-FiniteKinkGeneratorTubes.blockCenter k,p.2)

theorem translatePhysical_contDiff {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (translatePhysical k) := by
  change ContDiff ℝ ∞ (fun p : Ambient => (FiniteKinkGeneratorTubes.blockCenter k+p.1,p.2))
  fun_prop

theorem translatePhysical_derivative_injective {n : ℕ} (k : Fin n) (p : Ambient) :
    Function.Injective (fderiv ℝ (translatePhysical k) p) := by
  apply derivative_injective_of_leftInverse (translatePhysical_contDiff k)
    (g := untranslatePhysical k)
  · unfold untranslatePhysical
    fun_prop
  · intro q
    change (FiniteKinkGeneratorTubes.blockCenter k+q.1-FiniteKinkGeneratorTubes.blockCenter k,q.2)=q
    simp

theorem outsideF_eq {n : ℕ} (sign : Fin n → Bool) (k : Fin n) :
    outsideF sign k = translatePhysical k ∘ (outsidePhysical (sign k) ∘ secondHalf sign k) := by
  funext p
  simp only [outsideF,translatePhysical,secondHalf,parameterMap,Function.comp_apply,
    scaleRatio,scaled,sub_eq_add_neg,neg_mul]

theorem local_physical_immersion {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (j : Piece) (p : ℝ × ℂ) (hp : p ∈ piece sign k (.inl j)) :
    Function.Injective (fderiv ℝ (physicalMap sign k (.inl j)) p) := by
  change Function.Injective (fderiv ℝ (extension (sign k) j ∘ firstHalf sign k) p)
  rw [fderiv_comp p ((extension_contDiff (sign k) j).differentiable (by simp) _)
    ((firstHalf_contDiff sign k).differentiable (by simp) p)]
  exact (boundaryPieceImmersionTarget_holds (sign k) j _ hp.2).comp
    (firstHalf_derivative_injective sign k p)

theorem outside_physical_immersion {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (p : ℝ × ℂ) (hp : p ∈ piece sign k (.inr ())) :
    Function.Injective (fderiv ℝ (physicalMap sign k (.inr ())) p) := by
  change Function.Injective (fderiv ℝ (outsideF sign k) p)
  rw [outsideF_eq]
  have ha := (secondHalf_contDiff sign k).differentiable (by simp) p
  have hb := (outsidePhysical_contDiff (sign k)).differentiable (by simp) (secondHalf sign k p)
  have hab := hb.comp p ha
  rw [fderiv_comp p ((translatePhysical_contDiff k).differentiable (by simp) _) hab]
  apply (translatePhysical_derivative_injective k _).comp
  rw [fderiv_comp p hb ha]
  have hs := secondHalf_mem_strip sign k p hp
  exact (outsideStripImmersionTarget_holds (sign k) _ hs.1 hs.2).comp
    (secondHalf_derivative_injective sign k p)

theorem parent_physical_immersion {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (i : Piece ⊕ Unit) (p : ℝ × ℂ) (hp : p ∈ piece sign k i) :
    Function.Injective (fderiv ℝ (physicalMap sign k i) p) := by
  cases i with
  | inl j => exact local_physical_immersion sign k j p hp
  | inr u => cases u; exact outside_physical_immersion sign k p hp

end Poincare4D.ActualCorrectedSeamImmersion
