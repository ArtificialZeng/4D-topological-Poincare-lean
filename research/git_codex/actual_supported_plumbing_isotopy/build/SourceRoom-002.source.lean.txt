import TrackTube
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy

theorem mapsTo_of_fixed_compl (f : Ambient ≃ₘ[ℝ] Ambient) (R Q : Set Ambient)
    (hQR : Q ⊆ R) (hfix : EqOn f id Qᶜ) : MapsTo f R R := by
  intro x hx
  by_contra h
  have hfx : f x ∈ Qᶜ := fun hq => h (hQR hq)
  have heq : f x = x := f.injective (hfix hfx)
  apply h
  rwa [heq]

def conjugate (C : TriangularChange) (Φ : ℝ → (Ambient ≃ₘ[ℝ] Ambient))
    (t : ℝ) : Ambient ≃ₘ[ℝ] Ambient :=
  (C.Lambda.toDiffeomorph.trans (Φ t)).trans C.Lambda.symm.toDiffeomorph

theorem conjugate_apply (C : TriangularChange) (Φ : ℝ → (Ambient ≃ₘ[ℝ] Ambient))
    (t : ℝ) (p : Ambient) :
    conjugate C Φ t p = C.Lambda.symm (Φ t (C.Lambda p)) := rfl

theorem conjugate_symm_apply (C : TriangularChange) (Φ : ℝ → (Ambient ≃ₘ[ℝ] Ambient))
    (t : ℝ) (p : Ambient) :
    (conjugate C Φ t).symm p = C.Lambda.symm ((Φ t).symm (C.Lambda p)) := rfl

theorem sourceRoomTarget_holds : sourceRoomTarget := by
  intro C R hR h0
  let U := C.Lambda '' R
  have hU : IsOpen U := C.Lambda.toHomeomorph.isOpenMap _ hR
  have hU0 : (0:Ambient) ∈ U := ⟨0,h0,map_zero _⟩
  obtain ⟨ε,hε,htrack⟩ := small_track C U hU hU0
  have hK : IsCompact (closedPolydisk ε) :=
    (isCompact_closedBall (0:ℂ) ε).prod (isCompact_closedBall (0:ℂ) ε)
  obtain ⟨V,hV,hKV,Φ,hΦ,hΦi,hΦ0,heq,haxis,Q,hQ,hQU,houtside⟩ :=
    supportedPathTarget_holds C (closedPolydisk ε) U hK hU htrack
  have hKR : closedPolydisk ε ⊆ R := by
    intro x hx
    have h := htrack 0 ⟨le_rfl,by norm_num⟩ x hx
    rw [triangularPath_before C 0 le_rfl] at h
    rcases h with ⟨y,hy,hxy⟩
    exact C.Lambda.injective hxy ▸ hy
  let Q' := C.Lambda ⁻¹' Q
  have hQ' : IsCompact Q' := by
    have hh : Q' = C.Lambda.symm '' Q := by
      ext x
      constructor
      · intro hx
        exact ⟨C.Lambda x,hx,C.Lambda.symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change C.Lambda (C.Lambda.symm y) ∈ Q
        rwa [C.Lambda.apply_symm_apply]
    rw [hh]; exact hQ.image C.Lambda.symm.continuous
  have hQR : Q' ⊆ R := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hQU hx
    exact C.Lambda.injective he ▸ hy
  have houtside' : ∀ t, EqOn (conjugate C Φ t) id Q'ᶜ ∧
      EqOn (conjugate C Φ t).symm id Q'ᶜ := by
    intro t
    constructor <;> intro x hx
    · change C.Lambda.symm (Φ t (C.Lambda x)) = x
      rw [(houtside t).1 hx]
      exact C.Lambda.symm_apply_apply x
    · change C.Lambda.symm ((Φ t).symm (C.Lambda x)) = x
      rw [(houtside t).2 hx]
      exact C.Lambda.symm_apply_apply x
  have hpre : ContDiff ℝ ∞ (fun p : ℝ × Ambient => (p.1,C.Lambda p.2)) :=
    contDiff_fst.prodMk (C.Lambda.contDiff.comp contDiff_snd)
  have hs : ContDiff ℝ ∞ (fun p : ℝ × Ambient => conjugate C Φ p.1 p.2) := by
    simpa only [conjugate_apply,Function.comp_def] using!
      C.Lambda.symm.contDiff.comp (hΦ.comp hpre)
  have hsi : ContDiff ℝ ∞ (fun p : ℝ × Ambient => (conjugate C Φ p.1).symm p.2) := by
    simpa only [conjugate_symm_apply,Function.comp_def] using!
      C.Lambda.symm.contDiff.comp (hΦi.comp hpre)
  have hLambda (u : ℂ) : C.Lambda (u,0) = (u,0) := by rw [C.formula]; simp
  have hLambdai (u : ℂ) : C.Lambda.symm (u,0) = (u,0) := by
    apply C.Lambda.injective
    rw [C.Lambda.apply_symm_apply,hLambda]
  refine ⟨ε,hε,⟨{
    V := V ∩ R, open_V := hV.inter hR, core_sub := fun x hx => ⟨hKV hx,hKR hx⟩,
    V_sub := inter_subset_right, Phi := Φ, Psi := conjugate C Φ,
    conjugation := conjugate_apply C Φ, smooth := hs, smooth_inv := hsi,
    initial_eq := ?_, matching := ?_, axis := ?_, Q := Q', compact_Q := hQ',
    Q_sub := hQR, outside := houtside', preserves := ?_ }⟩⟩
  · apply DFunLike.ext
    intro x
    change C.Lambda.symm (Φ 0 (C.Lambda x)) = x
    rw [hΦ0]
    exact C.Lambda.symm_apply_apply x
  · intro t ht x hx
    rw [conjugate_apply,heq t ht x hx.1]
  · intro t u
    rw [conjugate_apply,conjugate_symm_apply,hLambda,(haxis t u).1,(haxis t u).2,hLambdai]
    exact ⟨rfl,rfl⟩
  · intro t
    exact ⟨mapsTo_of_fixed_compl _ R Q' hQR (houtside' t).1,
      mapsTo_of_fixed_compl _ R Q' hQR (houtside' t).2⟩

end Poincare4D.ActualSupportedPlumbingIsotopy
