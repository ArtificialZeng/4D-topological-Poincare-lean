import FiniteComposition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualGlobalSourceNormalization
open ActualGlobalPlumbingCompatibility ActualSupportedPlumbingIsotopy

theorem shift_neg_shift (c : ℂ) (p : Ambient) : shift (-c) (shift c p) = p := by
  rcases p with ⟨u,w⟩; simp [shift]
theorem shift_shift_neg (c : ℂ) (p : Ambient) : shift c (shift (-c) p) = p := by
  rcases p with ⟨u,w⟩; simp [shift]

def translation (c : ℂ) : Diff where
  toEquiv :=
    { toFun := shift c
      invFun := shift (-c)
      left_inv := shift_neg_shift c
      right_inv := shift_shift_neg c }
  contMDiff_toFun := ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contMDiff

theorem shift_smooth (c : ℂ) : ContDiff ℝ ∞ (shift c) :=
  (contDiff_const.add contDiff_fst).prodMk contDiff_snd

variable {C : TriangularChange} {R : Set Ambient} {ε : ℝ}
def translated (c : ℂ) (N : SourceNormalization C R ε) (t : ℝ) : Diff :=
  ((translation c).symm.trans (N.Psi t)).trans (translation c)

theorem translated_apply (c : ℂ) (N : SourceNormalization C R ε) (t : ℝ) (p : Ambient) :
    translated c N t p = shift c (N.Psi t (shift (-c) p)) := rfl

theorem translated_symm_apply (c : ℂ) (N : SourceNormalization C R ε) (t : ℝ) (p : Ambient) :
    (translated c N t).symm p = shift c ((N.Psi t).symm (shift (-c) p)) := rfl

theorem translated_shift (c : ℂ) (N : SourceNormalization C R ε) (t : ℝ) (p : Ambient) :
    translated c N t (shift c p) = shift c (N.Psi t p) := by
  rw [translated_apply,shift_neg_shift]
theorem translated_shift_inv (c : ℂ) (N : SourceNormalization C R ε) (t : ℝ) (p : Ambient) :
    (translated c N t).symm (shift c p) = shift c ((N.Psi t).symm p) := by
  rw [translated_symm_apply,shift_neg_shift]

theorem translated_smooth (c : ℂ) (N : SourceNormalization C R ε) :
    ContDiff ℝ ∞ (fun q : ℝ × Ambient => translated c N q.1 q.2) ∧
    ContDiff ℝ ∞ (fun q : ℝ × Ambient => (translated c N q.1).symm q.2) := by
  have hp : ContDiff ℝ ∞ (fun q : ℝ × Ambient => (q.1,shift (-c) q.2)) :=
    contDiff_fst.prodMk ((shift_smooth (-c)).comp contDiff_snd)
  constructor
  · simpa only [translated_apply,Function.comp_def] using! (shift_smooth c).comp (N.smooth.comp hp)
  · simpa only [translated_symm_apply,Function.comp_def] using! (shift_smooth c).comp (N.smooth_inv.comp hp)

theorem translated_initial (c : ℂ) (N : SourceNormalization C R ε) :
    translated c N 0 = Diffeomorph.refl 𝓘(ℝ,Ambient) Ambient ∞ := by
  apply DFunLike.ext
  intro p
  rw [translated_apply,N.initial_eq]
  exact shift_shift_neg c p

theorem translated_outside (c : ℂ) (N : SourceNormalization C R ε) (t : ℝ) :
    EqOn (translated c N t) id (shift c '' N.Q)ᶜ ∧
    EqOn (translated c N t).symm id (shift c '' N.Q)ᶜ := by
  have h (p : Ambient) (hp : p ∈ (shift c '' N.Q)ᶜ) : shift (-c) p ∈ N.Qᶜ := by
    intro hn
    exact hp ⟨shift (-c) p,hn,shift_shift_neg c p⟩
  constructor <;> intro p hp
  · rw [translated_apply,(N.outside t).1 (h p hp)]
    exact shift_shift_neg c p
  · rw [translated_symm_apply,(N.outside t).2 (h p hp)]
    exact shift_shift_neg c p

theorem translated_preserves (c : ℂ) (N : SourceNormalization C R ε) (t : ℝ) :
    MapsTo (translated c N t) (shift c '' R) (shift c '' R) ∧
    MapsTo (translated c N t).symm (shift c '' R) (shift c '' R) := by
  constructor <;> rintro p ⟨q,hq,rfl⟩
  · rw [translated_shift]; exact ⟨N.Psi t q,(N.preserves t).1 hq,rfl⟩
  · rw [translated_shift_inv]; exact ⟨(N.Psi t).symm q,(N.preserves t).2 hq,rfl⟩

theorem translated_axis (c : ℂ) (N : SourceNormalization C R ε) (t : ℝ) (z : ℂ) :
    translated c N t (z,0) = (z,0) ∧ (translated c N t).symm (z,0) = (z,0) := by
  change shift c (N.Psi t (-c+z,0)) = (z,0) ∧ shift c ((N.Psi t).symm (-c+z,0)) = (z,0)
  rw [(N.axis t (-c+z)).1,(N.axis t (-c+z)).2]
  simp [shift]
end Poincare4D.ActualGlobalSourceNormalization
