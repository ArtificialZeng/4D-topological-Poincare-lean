import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4SmoothGropeAndDual4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Expose the precise normalizing diffeomorphism chosen by the actual
model-stage constructor. This allows an independently constructed global
smooth meridian sphere to be composed with the same exact product chart,
including its offpatch portions. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

set_option maxHeartbeats 800000 in
theorem SmoothModelSurfaceStage4D.ofMultiPuncturedBase_exists_normalization_v3
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {g : ℕ} (hg : 1 ≤ g)
    (u : Fin g → Euc2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < 1)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (F : Euc4 → M) (UF : Set Euc4)
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ x ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (hF_dom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ UF)
    (hF_inj : Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}))
    (hF_K : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖})) K)
    (hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p)
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K)
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      F (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - u j‖ = δ j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
        W ⊆ F '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc2) - u l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2}))) :
    let S := (SmoothModelSurfaceStage4D.ofMultiPuncturedBase hg u δ hδ0 hu_in hu_disj
      F UF hUF_open hF_cd hF_bij hF_dom hF_inj hF_K hF_b torusMap torusOpenDom
      htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K seamParam hseam_glue
      hbase_inter_torus hseam_open).val
    ∃ ψ : SmoothEucDiffeo 2,
      (∀ x : Euc2, 1 ≤ ‖x‖ → ψ.toEquiv x = x) ∧
      (∀ j : Fin g, ∀ w : Euc2, ‖w‖ ≤ 1 →
        ψ.toEquiv (punctureCenter g j + punctureRadius g • w) = u j + δ j • w) ∧
      S.baseMap = (fun z => F (euc2ProdToEuc4
        (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) := by
  classical
  let gaps : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun j : Fin g => 1 - (‖u j‖ + δ j))
  have hgne : gaps.Nonempty := Finset.insert_nonempty _ _
  let η : ℝ := (gaps.min' hgne) / 2
  have hη_pos : 0 < η := by
    dsimp only [η]; apply half_pos; rw [Finset.lt_min'_iff]
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · norm_num
    · rcases Finset.mem_image.mp hx' with ⟨j, -, rfl⟩; linarith [hu_in j]
  have hη_le_quarter : η ≤ 1 / 4 := by
    have hle : gaps.min' hgne ≤ 1 / 2 := Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
    dsimp only [η]; linarith
  have hu_in_η : ∀ j, ‖u j‖ + δ j < 1 - η := fun j => by
    have hle : gaps.min' hgne ≤ 1 - (‖u j‖ + δ j) :=
      Finset.min'_le gaps _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    have hpos_m : 0 < gaps.min' hgne := by dsimp only [η] at hη_pos; linarith
    dsimp only [η]; linarith
  have hv_in_η : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 - η := fun j => by
    linarith [punctureCenter_norm_add_radius_lt_quarter hg j, hη_le_quarter]
  have hv_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ := fun j₁ j₂ hne => by
    have hsep := punctureCenter_sep hg hne
    have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
    have hpos : (0 : ℝ) < 1 / (16 * (g : ℝ)) := by positivity
    rw [hrad] at hsep ⊢; linarith
  have hψ_ex := exists_2d_disc_moving_diffeo hη_pos (by linarith)
    u (punctureCenter g) δ (fun _ => punctureRadius g) hδ0 (fun _ => punctureRadius_pos hg)
    hu_in_η hv_in_η hu_disj hv_disj
  let ψ : SmoothEucDiffeo 2 := hψ_ex.choose
  have hψ_fix := hψ_ex.choose_spec.1
  have hψ_map := hψ_ex.choose_spec.2
  refine ⟨ψ, fun x hx => hψ_fix x (by linarith), hψ_map, rfl⟩

#print axioms SmoothModelSurfaceStage4D.ofMultiPuncturedBase_exists_normalization_v3
end Poincare4DModern.Core
