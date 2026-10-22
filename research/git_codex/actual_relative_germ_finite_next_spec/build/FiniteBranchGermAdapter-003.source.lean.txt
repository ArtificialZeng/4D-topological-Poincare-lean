import FiniteGermAssemblyCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold Classical
namespace Poincare4D.ActualRelativeGermFinite
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualDoublePointPlumbing ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec ActualImmersionSelfPairs

variable {C : PartialDiffeomorph ICoord ICoord (ℂ × ℂ) (ℂ × ℂ) ∞}
  {c:ℂ} {S:Set ℂ} {a b:ℝ}

theorem translatedFamily_apply (N : BranchGermExtension C c S a b) (t:ℝ) (p:ℂ × ℂ) :
    translatedFamily N t p=shift c (N.D t (shift (-c) p)) := rfl

theorem translatedFamily_symm_apply (N : BranchGermExtension C c S a b) (t:ℝ) (p:ℂ × ℂ) :
    (translatedFamily N t).symm p=shift c ((N.D t).symm (shift (-c) p)) := rfl

theorem translatedFamily_shift (N : BranchGermExtension C c S a b) (t:ℝ) (p:ℂ × ℂ) :
    translatedFamily N t (shift c p)=shift c (N.D t p) := by
  rw [translatedFamily_apply,shift_neg_shift]

theorem translatedFamily_shift_inv (N : BranchGermExtension C c S a b) (t:ℝ) (p:ℂ × ℂ) :
    (translatedFamily N t).symm (shift c p)=shift c ((N.D t).symm p) := by
  rw [translatedFamily_symm_apply,shift_neg_shift]

theorem translatedFamily_smooth (N : BranchGermExtension C c S a b) :
    ContDiff ℝ ∞ (fun q:ℝ × (ℂ × ℂ)=>translatedFamily N q.1 q.2) ∧
    ContDiff ℝ ∞ (fun q:ℝ × (ℂ × ℂ)=>(translatedFamily N q.1).symm q.2) := by
  have hp : ContDiff ℝ ∞ (fun q:ℝ × (ℂ × ℂ)=>(q.1,shift (-c) q.2)) :=
    contDiff_fst.prodMk ((shift_smooth (-c)).comp contDiff_snd)
  constructor
  · simpa only [translatedFamily_apply,Function.comp_def] using!
      (shift_smooth c).comp (N.smooth.comp hp)
  · simpa only [translatedFamily_symm_apply,Function.comp_def] using!
      (shift_smooth c).comp (N.smooth_inv.comp hp)

theorem translatedFamily_initial (N : BranchGermExtension C c S a b) :
    translatedFamily N 0=Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞ := by
  apply DFunLike.ext
  intro p
  rw [translatedFamily_apply,N.initial]
  exact shift_shift_neg c p

theorem translatedFamily_outside (N : BranchGermExtension C c S a b) (t:ℝ) (p:ℂ × ℂ)
    (hp:p∉shift c '' N.Q) :
    translatedFamily N t p=p ∧ (translatedFamily N t).symm p=p := by
  have hn : shift (-c) p∉N.Q := fun hq=>hp ⟨shift (-c) p,hq,shift_shift_neg c p⟩
  constructor
  · rw [translatedFamily_apply,(N.outside t _ hn).1];exact shift_shift_neg c p
  · rw [translatedFamily_symm_apply,(N.outside t _ hn).2];exact shift_shift_neg c p

theorem translatedFamily_axis (N : BranchGermExtension C c S a b) (t:ℝ) (z:ℂ) :
    translatedFamily N t (z,0)=(z,0) ∧ (translatedFamily N t).symm (z,0)=(z,0) := by
  change shift c (N.D t (-c+z,0))=(z,0) ∧ shift c ((N.D t).symm (-c+z,0))=(z,0)
  rw [(N.axis t (-c+z)).1,(N.axis t (-c+z)).2]
  simp [shift]

/-- Genuine adapter from the local branch-extension record to the old generic
finite fold. Room separation/placement are geometric inputs to this intermediate
consumer only, and are not hypotheses of selectedSameJGermGlobalTarget. -/
theorem assemble_given_branch_extensions
    {ι:Type} [Fintype ι]
    (C : ι→PartialDiffeomorph ICoord ICoord (ℂ × ℂ) (ℂ × ℂ) ∞)
    (c : ι→ℂ) (S:Set ℂ) (a b:ℝ)
    (N : ∀ j,BranchGermExtension (C j) (c j) S a b)
    (D:Set (ℂ × ℂ))
    (hplace : ∀ j,shift (c j) '' branchRoom a b⊆D ∩ (interior S ×ˢ (univ:Set ℂ)))
    (hdisj : Pairwise (fun j k=>Disjoint
      (shift (c j) '' branchRoom a b) (shift (c k) '' branchRoom a b))) :
    Nonempty (FiniteAssembly (fun j=>translatedFamily (N j))
      (fun j=>shift (c j) '' branchRoom a b) (fun j=>shift (c j) '' (N j).Q) S D) := by
  exact finiteGermAssemblyTarget_holds ι (fun j=>translatedFamily (N j)) _ _ S D
    (fun j=>translatedFamily_smooth (N j)) (fun j=>translatedFamily_initial (N j))
    (fun j=>(N j).compact_Q.image (shift_smooth (c j)).continuous)
    (fun j=>image_mono (N j).support_sub) hplace hdisj
    (fun j=>translatedFamily_outside (N j)) (fun j=>translatedFamily_axis (N j))

end Poincare4D.ActualRelativeGermFinite
#print axioms Poincare4D.ActualRelativeGermFinite.assemble_given_branch_extensions
