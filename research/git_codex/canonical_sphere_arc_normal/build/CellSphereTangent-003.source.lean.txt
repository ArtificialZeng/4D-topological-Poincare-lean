import SphereCrossAlgebra

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
namespace Poincare4D.CanonicalSphereArcNormal
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

private theorem equalSet_val_range (S T : Set E3) (h : S=T)
    [ChartedSpace E2 T]
    (hr : ∀ u : T, (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : T → E3) u).range =
      (ℝ ∙ u.val)ᗮ) :
    let _ := equalSetChartedSpace (H:=E2) h
    ∀ u : S, (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : S → E3) u).range =
      (ℝ ∙ u.val)ᗮ := by
  subst T
  exact hr

private theorem equalSet_val_injective (S T : Set E3) (h : S=T)
    [ChartedSpace E2 T]
    (hi : ∀ u : T, Injective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : T → E3) u)) :
    let _ := equalSetChartedSpace (H:=E2) h
    ∀ u : S, Injective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : S → E3) u) := by
  subst T
  exact hi

theorem cell_sphere_inclusion_range (u : CellBoundary 3) :
    (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) u).range =
      (ℝ ∙ u.val)ᗮ := by
  apply equalSet_val_range _ _ cellBoundary3_set_eq_sphere _ u
  intro v
  convert! range_mvfderiv_subtypeVal v

theorem cell_sphere_inclusion_injective (u : CellBoundary 3) :
    Injective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) u) := by
  apply equalSet_val_injective _ _ cellBoundary3_set_eq_sphere _ u
  intro v
  convert! injective_mvfderiv_subtypeVal_sphere v

private theorem equalSet_codRestrict (S T : Set E3) (h : S=T)
    [ChartedSpace E2 T] (f : ℝ × ℝ → E3) (hs : ∀ z, f z ∈ S)
    (ht : ∀ z, f z ∈ T)
    (hf : ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) ∞ (fun z => (⟨f z,ht z⟩ : T))) :
    let _ := equalSetChartedSpace (H:=E2) h
    ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) ∞ (fun z => (⟨f z,hs z⟩ : S)) := by
  subst T
  exact hf

theorem cell_sphere_codRestrict_smooth (f : ℝ × ℝ → E3)
    (hf : ContDiff ℝ ∞ f) (hn : ∀ z, ‖f z‖ = 1) :
    ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) ∞ (fun z => (⟨f z,hn z⟩ : CellBoundary 3)) := by
  have hm : ∀ z, f z ∈ Metric.sphere (0:E3) 1 := by simpa using hn
  apply equalSet_codRestrict _ _ cellBoundary3_set_eq_sphere f hn hm
  exact hf.contMDiff.codRestrict_sphere hm

theorem ambient_velocity_chain (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) (t : ℝ) :
    mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) (γ t)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t 1) = ambientVelocity γ t := by
  have hc := mfderiv_comp t (cellBoundary3_val_smooth.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))
  exact (DFunLike.congr_fun hc 1).symm

theorem ambient_velocity_orthogonal (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) (t : ℝ) :
    ⟪(γ t).val,ambientVelocity γ t⟫_ℝ=0 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  rw [←cell_sphere_inclusion_range (γ t)]
  exact ⟨mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t 1,ambient_velocity_chain γ hγ t⟩

theorem ambient_velocity_smooth (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) : ContDiff ℝ ∞ (ambientVelocity γ) := by
  have h := (cellBoundary3_val_smooth.comp hγ).contDiff
  have hf := (contDiff_infty_iff_fderiv.mp h).2
  change ContDiff ℝ ∞ (fun t => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E3) (fun q => (γ q).val) t 1)
  simp_rw [mfderiv_eq_fderiv]
  exact hf.clm_apply (g:=fun _ => (1:ℝ)) contDiff_const

end Poincare4D.CanonicalSphereArcNormal
