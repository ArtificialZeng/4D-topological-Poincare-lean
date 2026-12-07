import Poincare4DModern.Outer.BKKPR20_Step3_ImmersedPushoffAndArc5D
import Poincare4DModern.Outer.BKKPR20_Step3_A6_EuclideanNeckPrimitives5D
import Poincare4DModern.Outer.BKKPR20_Step2_NeckDropV2_4D
import Poincare4DModern.DiffTop.KupkaSmaleTransversality5D
import Poincare4DModern.DiffTop.SardTransversality

/-!
# Step 3 Closure Module 1 — Relative General-Position Perturbation for Regular Annular 2-Spheres

Provides the unified relative general-position perturbation theorem
`exists_annular_generic_rel_southPole_4d` needed for closing Frontier #7
(`Step3SelectedA7RawNeckProducerResidual5D`):
given a regular `AnnularCInfFramedSphere M ∅` inside open `W_open`, avoiding closed `K_cl` off
`southPoleS2`, whose `southPoleS2` is isolated from self-intersections and avoided by finitely many
external spheres `T b` and framed discs `F j` (with `F j` boundaries outside `W_open`), produces
a regular `AnnularCInfFramedSphere M ∅` agreeing identically with a radial fiber rescaling
`G.shiftFrame 0 r_sc` on an open neighborhood of `{southPoleS2} × ClosedD2`, staying in `W_open`,
avoiding `K_cl` off `southPoleS2`, and simultaneously finite self-transverse and finite transverse
to every `T b` and every `F j` (with all disc hits in `OpenD2`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

/-! ## Section 1: Basic Chart, Diffeomorphism & Finiteness Utilities -/

section Helpers

lemma isManifoldTransverseAt_symm_c7 {m₁ m₂ m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {α : Euc m₁ → M} {β : Euc m₂ → M} {x : Euc m₁} {y : Euc m₂}
    (htr : IsManifoldTransverseAt m α β x y) :
    IsManifoldTransverseAt m β α y x := fun hEq => by
  have h1 := htr hEq.symm
  dsimp only at h1 ⊢
  rw [hEq, sup_comm]
  exact h1

lemma isManifoldTransverseAt_comp_diffeo_c7 {m₁ m₂ m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {H : M ≃ₜ M}
    (hH_sm : ContMDiff (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H)
    (hHs_sm : ContMDiff (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H.symm)
    {α : Euc m₁ → M} {β : Euc m₂ → M} {x : Euc m₁} {y : Euc m₂}
    (hα : ContMDiffAt (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ α x)
    (hβ : ContMDiffAt (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc m)) ∞ β y)
    (htr : IsManifoldTransverseAt m α β x y) :
    IsManifoldTransverseAt m (H ∘ α) (H ∘ β) x y := by
  intro hEqH
  have hEq : α x = β y := H.injective hEqH
  have hspan0 := htr hEq
  let e₁ := chartAt (Euc m) (α x)
  let e₂ := chartAt (Euc m) (H (α x))
  have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) (α x)
  have he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) (H (α x))
  have hx₁ : α x ∈ e₁.source := mem_chart_source (Euc m) (α x)
  have hx₂ : H (α x) ∈ e₂.source := mem_chart_source (Euc m) (H (α x))
  have hfwd_cd : ContDiffAt ℝ ∞ (e₂ ∘ H ∘ e₁.symm) (e₁ (α x)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₁.symm (e₁ (α x)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt
        (e₁.open_target.mem_nhds (e₁.map_source hx₁))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H (e₁.symm (e₁ (α x))) := hH_sm.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₂ (H (e₁.symm (e₁ (α x)))) :=
      (contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt
        (e₂.open_source.mem_nhds (by rwa [e₁.left_inv hx₁]))
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ (α x)) (h2.comp (e₁ (α x)) h1))
  have hinv_cd : ContDiffAt ℝ ∞ (e₁ ∘ H.symm ∘ e₂.symm) (e₂ (H (α x))) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₂.symm (e₂ (H (α x))) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₂).contMDiffAt
        (e₂.open_target.mem_nhds (e₂.map_source hx₂))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H.symm (e₂.symm (e₂ (H (α x)))) :=
      hHs_sm.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₁ (H.symm (e₂.symm (e₂ (H (α x))))) :=
      (contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
        (e₁.open_source.mem_nhds (by rw [e₂.left_inv hx₂, H.symm_apply_apply]; exact hx₁))
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₂ (H (α x))) (h2.comp (e₂ (H (α x))) h1))
  have hcomp_id : (e₂ ∘ H ∘ e₁.symm) ∘ (e₁ ∘ H.symm ∘ e₂.symm) =ᶠ[𝓝 (e₂ (H (α x)))] id := by
    have hO : IsOpen (e₂.target ∩ e₂.symm ⁻¹' (H.symm ⁻¹' e₁.source)) :=
      e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target (e₁.open_source.preimage H.symm.continuous)
    have hmem : e₂ (H (α x)) ∈ e₂.target ∩ e₂.symm ⁻¹' (H.symm ⁻¹' e₁.source) :=
      ⟨e₂.map_source hx₂, by simp only [mem_preimage, e₂.left_inv hx₂, H.symm_apply_apply]; exact hx₁⟩
    filter_upwards [hO.mem_nhds hmem] with u hu
    simp only [Function.comp_apply, id_eq, e₁.left_inv hu.2, H.apply_symm_apply, e₂.right_inv hu.1]
  let L : Euc m →L[ℝ] Euc m := fderiv ℝ (e₂ ∘ H ∘ e₁.symm) (e₁ (α x))
  let R : Euc m →L[ℝ] Euc m := fderiv ℝ (e₁ ∘ H.symm ∘ e₂.symm) (e₂ (H (α x)))
  have hLR : L.comp R = ContinuousLinearMap.id ℝ (Euc m) := by
    have hpt : (e₁ ∘ H.symm ∘ e₂.symm) (e₂ (H (α x))) = e₁ (α x) := by
      simp only [Function.comp_apply, e₂.left_inv hx₂, H.symm_apply_apply]
    have hd := (hfwd_cd.differentiableAt (by simp)).hasFDerivAt
    rw [← hpt] at hd
    have h1 := (hd.comp (e₂ (H (α x))) (hinv_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hcomp_id.fderiv_eq, fderiv_id] at h1
    rw [show (e₁ ∘ H.symm ∘ e₂.symm) (e₂ (H (α x))) = e₁ (α x) from hpt] at h1
    exact h1.symm
  have hL_surj : Function.Surjective L := fun z => ⟨R z, by
    have := congrArg (fun T : Euc m →L[ℝ] Euc m => T z) hLR
    simpa using this⟩
  have hα_cd : ContDiffAt ℝ ∞ (e₁ ∘ α) x :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds hx₁)).comp x hα)
  have hβ_cd : ContDiffAt ℝ ∞ (e₁ ∘ β) y :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds (hEq ▸ hx₁))).comp y hβ)
  have hα_ev : e₂ ∘ (H ∘ α) =ᶠ[𝓝 x] (e₂ ∘ H ∘ e₁.symm) ∘ (e₁ ∘ α) := by
    filter_upwards [(hα.continuousAt).preimage_mem_nhds (e₁.open_source.mem_nhds hx₁)] with u hu
    simp only [Function.comp_apply, e₁.left_inv hu]
  have hβ_ev : e₂ ∘ (H ∘ β) =ᶠ[𝓝 y] (e₂ ∘ H ∘ e₁.symm) ∘ (e₁ ∘ β) := by
    filter_upwards [(hβ.continuousAt).preimage_mem_nhds (e₁.open_source.mem_nhds (hEq ▸ hx₁))] with u hu
    simp only [Function.comp_apply, e₁.left_inv hu]
  have hfd_α : fderiv ℝ (e₂ ∘ (H ∘ α)) x = L.comp (fderiv ℝ (e₁ ∘ α) x) := by
    rw [hα_ev.fderiv_eq]
    exact ((hfwd_cd.differentiableAt (by simp)).hasFDerivAt.comp x
      (hα_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hfd_β : fderiv ℝ (e₂ ∘ (H ∘ β)) y = L.comp (fderiv ℝ (e₁ ∘ β) y) := by
    rw [hβ_ev.fderiv_eq]
    have hd := (hfwd_cd.differentiableAt (by simp)).hasFDerivAt
    rw [hEq] at hd
    simpa [L, hEq] using (hd.comp y (hβ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
  change LinearMap.range (fderiv ℝ (e₂ ∘ (H ∘ α)) x).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e₂ ∘ (H ∘ β)) y).toLinearMap = ⊤
  rw [hfd_α, hfd_β]
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨u, rfl⟩ := hL_surj z
  have hu : u ∈ LinearMap.range (fderiv ℝ (e₁ ∘ α) x).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e₁ ∘ β) y).toLinearMap := by
    rw [hspan0]; trivial
  rcases Submodule.mem_sup.mp hu with ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩
  rw [← hab, map_add]
  exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩

lemma compDiffeo_bijective_fderiv_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅) (H : M ≃ₜ M)
    (hH_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ H)
    (hHs_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ H.symm)
    (hG_bij : ∀ (w : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G.framing (w, v)) ∘
        annularSphereLocalFramedMap4D G w) (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) :
    ∀ (w : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((G.compDiffeo H hH_sm).framing (w, v)) ∘
        annularSphereLocalFramedMap4D (G.compDiffeo H hH_sm) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) := by
  intro w v
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)
  let p₁ : M := G.framing (w, v)
  let p₂ : M := H p₁
  have hpt : annularSphereLocalFramedMap4D G w z₀ = p₁ := by
    dsimp only [z₀, p₁, annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact G.extMap_eq w v
  let e₁ := chartAt Euc4 p₁
  let e₂ := chartAt Euc4 p₂
  have he₁ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p₁
  have he₂ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p₂
  have hx₁ : p₁ ∈ e₁.source := mem_chart_source Euc4 p₁
  have hx₂ : p₂ ∈ e₂.source := mem_chart_source Euc4 p₂
  have hfwd : ContDiffAt ℝ ∞ (e₂ ∘ H ∘ e₁.symm) (e₁ p₁) := by
    have h1 := (contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt
      (e₁.open_target.mem_nhds (e₁.map_source hx₁))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ H (e₁.symm (e₁ p₁)) := hH_sm.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (H (e₁.symm (e₁ p₁))) :=
      (contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt
        (e₂.open_source.mem_nhds (by rw [e₁.left_inv hx₁]; exact hx₂))
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ p₁) (h2.comp (e₁ p₁) h1))
  have hinv : ContDiffAt ℝ ∞ (e₁ ∘ H.symm ∘ e₂.symm) (e₂ p₂) := by
    have h1 := (contMDiffOn_symm_of_mem_maximalAtlas he₂).contMDiffAt
      (e₂.open_target.mem_nhds (e₂.map_source hx₂))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ H.symm (e₂.symm (e₂ p₂)) := hHs_sm.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ (H.symm (e₂.symm (e₂ p₂))) :=
      (contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
        (e₁.open_source.mem_nhds (by rw [e₂.left_inv hx₂]; change H.symm (H p₁) ∈ e₁.source; rwa [H.symm_apply_apply]))
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₂ p₂) (h2.comp (e₂ p₂) h1))
  have hLR : (fderiv ℝ (e₂ ∘ H ∘ e₁.symm) (e₁ p₁)).comp
      (fderiv ℝ (e₁ ∘ H.symm ∘ e₂.symm) (e₂ p₂)) = ContinuousLinearMap.id ℝ Euc4 := by
    have hO : IsOpen (e₂.target ∩ e₂.symm ⁻¹' (H.symm ⁻¹' e₁.source)) :=
      e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target (e₁.open_source.preimage H.symm.continuous)
    have hmem : e₂ p₂ ∈ e₂.target ∩ e₂.symm ⁻¹' (H.symm ⁻¹' e₁.source) :=
      ⟨e₂.map_source hx₂, by simp only [mem_preimage, e₂.left_inv hx₂]; change H.symm (H p₁) ∈ e₁.source; rwa [H.symm_apply_apply]⟩
    have hcomp : (e₂ ∘ H ∘ e₁.symm) ∘ (e₁ ∘ H.symm ∘ e₂.symm) =ᶠ[𝓝 (e₂ p₂)] id := by
      filter_upwards [hO.mem_nhds hmem] with u hu
      simp only [Function.comp_apply, id_eq, e₁.left_inv hu.2, H.apply_symm_apply, e₂.right_inv hu.1]
    have hpt2 : (e₁ ∘ H.symm ∘ e₂.symm) (e₂ p₂) = e₁ p₁ := by
      simp only [Function.comp_apply, e₂.left_inv hx₂]; change e₁ (H.symm (H p₁)) = e₁ p₁; rw [H.symm_apply_apply]
    have hd := (hfwd.differentiableAt (by simp)).hasFDerivAt
    rw [← hpt2] at hd
    have h1 := (hd.comp (e₂ p₂) (hinv.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hcomp.fderiv_eq, fderiv_id] at h1
    rw [show (e₁ ∘ H.symm ∘ e₂.symm) (e₂ p₂) = e₁ p₁ from hpt2] at h1
    exact h1.symm
  have hL_surj : Function.Surjective (fderiv ℝ (e₂ ∘ H ∘ e₁.symm) (e₁ p₁)) := fun z =>
    ⟨fderiv ℝ (e₁ ∘ H.symm ∘ e₂.symm) (e₂ p₂) z, by
      have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T z) hLR; simpa using this⟩
  have hL_bij : Function.Bijective (fderiv ℝ (e₂ ∘ H ∘ e₁.symm) (e₁ p₁)) :=
    ⟨LinearMap.injective_iff_surjective.mpr hL_surj, hL_surj⟩
  have hF_cd : ContDiffAt ℝ ∞ (e₁ ∘ annularSphereLocalFramedMap4D G w) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
        (e₁.open_source.mem_nhds (hpt ▸ hx₁))).comp z₀
        (contMDiff_annularSphereLocalFramedMap4D G w).contMDiffAt)
  have hev : e₂ ∘ annularSphereLocalFramedMap4D (G.compDiffeo H hH_sm) w =ᶠ[𝓝 z₀]
      (e₂ ∘ H ∘ e₁.symm) ∘ (e₁ ∘ annularSphereLocalFramedMap4D G w) := by
    filter_upwards [((contMDiff_annularSphereLocalFramedMap4D G w).continuous.continuousAt).preimage_mem_nhds
      (e₁.open_source.mem_nhds (hpt ▸ hx₁))] with z hz
    change e₂ (H (annularSphereLocalFramedMap4D G w z)) = e₂ (H (e₁.symm (e₁ (annularSphereLocalFramedMap4D G w z))))
    rw [e₁.left_inv hz]
  change Function.Bijective (fderiv ℝ (e₂ ∘ annularSphereLocalFramedMap4D (G.compDiffeo H hH_sm) w) z₀)
  rw [hev.fderiv_eq]
  have hd := (hfwd.differentiableAt (by simp)).hasFDerivAt
  have hpt3 : (e₁ ∘ annularSphereLocalFramedMap4D G w) z₀ = e₁ p₁ := congrArg e₁ hpt
  rw [← hpt3] at hd
  rw [(hd.comp z₀ (hF_cd.differentiableAt (by simp)).hasFDerivAt).fderiv, hpt3]
  exact hL_bij.comp (hG_bij w v)

lemma bijective_fderiv_iff_chart_c7
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {F : Euc4 → M} {z : Euc4}
    (hF : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z)
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hsrc : F z ∈ e.source) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) ↔
      Function.Bijective (fderiv ℝ (e ∘ F) z) := by
  let e₀ := chartAt Euc4 (F z)
  have he₀ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F z)
  have hx₀ : F z ∈ e₀.source := mem_chart_source Euc4 (F z)
  have hfwd : ContDiffAt ℝ ∞ (e ∘ e₀.symm) (e₀ (F z)) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds (by rwa [e₀.left_inv hx₀]))).comp
        (e₀ (F z)) ((contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt
          (e₀.open_target.mem_nhds (e₀.map_source hx₀))))
  have hinv : ContDiffAt ℝ ∞ (e₀ ∘ e.symm) (e (F z)) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds (by rwa [e.left_inv hsrc]))).comp
        (e (F z)) ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hsrc))))
  have hLR : (fderiv ℝ (e ∘ e₀.symm) (e₀ (F z))).comp (fderiv ℝ (e₀ ∘ e.symm) (e (F z))) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have hO : IsOpen (e.target ∩ e.symm ⁻¹' e₀.source) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
    have hmem : e (F z) ∈ e.target ∩ e.symm ⁻¹' e₀.source :=
      ⟨e.map_source hsrc, by simp only [mem_preimage, e.left_inv hsrc]; exact hx₀⟩
    have hcomp : (e ∘ e₀.symm) ∘ (e₀ ∘ e.symm) =ᶠ[𝓝 (e (F z))] id := by
      filter_upwards [hO.mem_nhds hmem] with u hu
      simp only [Function.comp_apply, id_eq, e₀.left_inv hu.2, e.right_inv hu.1]
    have hpt : (e₀ ∘ e.symm) (e (F z)) = e₀ (F z) := by simp [e.left_inv hsrc]
    have hd := (hfwd.differentiableAt (by simp)).hasFDerivAt
    rw [← hpt] at hd
    have h1 := (hd.comp (e (F z)) (hinv.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hcomp.fderiv_eq, fderiv_id] at h1
    rw [show (e₀ ∘ e.symm) (e (F z)) = e₀ (F z) from hpt] at h1
    exact h1.symm
  let L := fderiv ℝ (e ∘ e₀.symm) (e₀ (F z))
  have hL_surj : Function.Surjective L := fun u => ⟨fderiv ℝ (e₀ ∘ e.symm) (e (F z)) u, by
    have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T u) hLR; simpa [L] using this⟩
  have hL_bij : Function.Bijective L := ⟨LinearMap.injective_iff_surjective.mpr hL_surj, hL_surj⟩
  have hF₀ : ContDiffAt ℝ ∞ (e₀ ∘ F) z :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds hx₀)).comp z hF)
  have hev : e ∘ F =ᶠ[𝓝 z] (e ∘ e₀.symm) ∘ (e₀ ∘ F) := by
    filter_upwards [hF.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds hx₀)] with u hu
    simp only [Function.comp_apply, e₀.left_inv hu]
  have hfd : fderiv ℝ (e ∘ F) z = L.comp (fderiv ℝ (e₀ ∘ F) z) := by
    rw [hev.fderiv_eq]
    exact ((hfwd.differentiableAt (by simp)).hasFDerivAt.comp z
      (hF₀.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hfd]
  constructor
  · intro hb; exact hL_bij.comp hb
  · intro hb
    have hinj : Function.Injective (fderiv ℝ (e₀ ∘ F) z) := fun a b hab =>
      hb.1 (by change L (fderiv ℝ (e₀ ∘ F) z a) = L (fderiv ℝ (e₀ ∘ F) z b); rw [hab])
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Transversality in any maximal-atlas chart is equivalent to `IsManifoldTransverseAt 4`. -/
lemma isManifoldTransverseAt_iff_chart_c7
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α β : Euc 2 → M} {x y : Euc 2}
    (hα : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α x)
    (hβ : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β y)
    (hEq : α x = β y)
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hsrc : α x ∈ e.source) :
    IsManifoldTransverseAt 4 α β x y ↔ IsTransverseAt (e ∘ α) (e ∘ β) x y := by
  let e₀ := chartAt Euc4 (α x)
  have he₀ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α x)
  have hx₀ : α x ∈ e₀.source := mem_chart_source Euc4 (α x)
  have hfwd : ContDiffAt ℝ ∞ (e ∘ e₀.symm) (e₀ (α x)) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds (by rwa [e₀.left_inv hx₀]))).comp
        (e₀ (α x)) ((contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt
          (e₀.open_target.mem_nhds (e₀.map_source hx₀))))
  have hinv : ContDiffAt ℝ ∞ (e₀ ∘ e.symm) (e (α x)) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds (by rwa [e.left_inv hsrc]))).comp
        (e (α x)) ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hsrc))))
  have hLR : (fderiv ℝ (e ∘ e₀.symm) (e₀ (α x))).comp (fderiv ℝ (e₀ ∘ e.symm) (e (α x))) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have hO : IsOpen (e.target ∩ e.symm ⁻¹' e₀.source) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
    have hmem : e (α x) ∈ e.target ∩ e.symm ⁻¹' e₀.source :=
      ⟨e.map_source hsrc, by simp only [mem_preimage, e.left_inv hsrc]; exact hx₀⟩
    have hcomp : (e ∘ e₀.symm) ∘ (e₀ ∘ e.symm) =ᶠ[𝓝 (e (α x))] id := by
      filter_upwards [hO.mem_nhds hmem] with u hu
      simp only [Function.comp_apply, id_eq, e₀.left_inv hu.2, e.right_inv hu.1]
    have hpt : (e₀ ∘ e.symm) (e (α x)) = e₀ (α x) := by simp [e.left_inv hsrc]
    have hd := (hfwd.differentiableAt (by simp)).hasFDerivAt
    rw [← hpt] at hd
    have h1 := (hd.comp (e (α x)) (hinv.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hcomp.fderiv_eq, fderiv_id] at h1
    rw [show (e₀ ∘ e.symm) (e (α x)) = e₀ (α x) from hpt] at h1
    exact h1.symm
  let L := fderiv ℝ (e ∘ e₀.symm) (e₀ (α x))
  have hL_surj : Function.Surjective L := fun z => ⟨fderiv ℝ (e₀ ∘ e.symm) (e (α x)) z, by
    have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T z) hLR; simpa [L] using this⟩
  have hL_bij : Function.Bijective L := ⟨LinearMap.injective_iff_surjective.mpr hL_surj, hL_surj⟩
  have hα₀ : ContDiffAt ℝ ∞ (e₀ ∘ α) x :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds hx₀)).comp x hα)
  have hβ₀ : ContDiffAt ℝ ∞ (e₀ ∘ β) y :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds (hEq ▸ hx₀))).comp y hβ)
  have hα_ev : e ∘ α =ᶠ[𝓝 x] (e ∘ e₀.symm) ∘ (e₀ ∘ α) := by
    filter_upwards [hα.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds hx₀)] with u hu
    simp only [Function.comp_apply, e₀.left_inv hu]
  have hβ_ev : e ∘ β =ᶠ[𝓝 y] (e ∘ e₀.symm) ∘ (e₀ ∘ β) := by
    filter_upwards [hβ.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds (hEq ▸ hx₀))] with u hu
    simp only [Function.comp_apply, e₀.left_inv hu]
  have hfd_α : fderiv ℝ (e ∘ α) x = L.comp (fderiv ℝ (e₀ ∘ α) x) := by
    rw [hα_ev.fderiv_eq]
    exact ((hfwd.differentiableAt (by simp)).hasFDerivAt.comp x
      (hα₀.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hfd_β : fderiv ℝ (e ∘ β) y = L.comp (fderiv ℝ (e₀ ∘ β) y) := by
    rw [hβ_ev.fderiv_eq]
    have hd := (hfwd.differentiableAt (by simp)).hasFDerivAt
    rw [hEq] at hd
    simpa [L, hEq] using (hd.comp y (hβ₀.differentiableAt (by simp)).hasFDerivAt).fderiv
  constructor
  · intro htr _
    have hsp := htr hEq
    rw [hfd_α, hfd_β]
    refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨u, rfl⟩ := hL_bij.2 z
    have hu : u ∈ LinearMap.range (fderiv ℝ (e₀ ∘ α) x).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e₀ ∘ β) y).toLinearMap := by rw [hsp]; trivial
    rcases Submodule.mem_sup.mp hu with ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩
    rw [← hab, map_add]; exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩
  · intro htr _
    have hsp := htr (congrArg e hEq)
    rw [hfd_α, hfd_β] at hsp
    refine eq_top_iff.mpr fun u _ => ?_
    have hLu : L u ∈ LinearMap.range (L.comp (fderiv ℝ (e₀ ∘ α) x)).toLinearMap ⊔
        LinearMap.range (L.comp (fderiv ℝ (e₀ ∘ β) y)).toLinearMap := by rw [hsp]; trivial
    rcases Submodule.mem_sup.mp hLu with ⟨_, ⟨a, ha⟩, _, ⟨b, hb⟩, hab⟩
    have hEq' : L (fderiv ℝ (e₀ ∘ α) x a + fderiv ℝ (e₀ ∘ β) y b) = L u := by
      rw [map_add]; exact (congrArg₂ (· + ·) ha hb).trans hab
    rw [← hL_bij.1 hEq']
    exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩

/-- Compact isolated-point finiteness. -/
lemma finite_of_isCompact_isolated_c7 {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsCompact S)
    (hiso : ∀ p ∈ S, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ S, q ∈ U → q = p) :
    S.Finite := by
  choose U hUo hUp hUuniq using fun p : S => hiso p.1 p.2
  obtain ⟨F, hFcov⟩ := hS.elim_nhds_subcover' (fun p hp => U ⟨p, hp⟩)
    (fun p hp => (hUo ⟨p, hp⟩).mem_nhds (hUp ⟨p, hp⟩))
  refine (F.finite_toSet.image Subtype.val).subset ?_
  intro q hq
  rcases mem_iUnion₂.mp (hFcov hq) with ⟨p, hpF, hqU⟩
  exact ⟨p, hpF, (hUuniq p q hq hqU).symm⟩

/-- Transversality at `(x₀, y₀)` in `Euc 2 × Euc 2` makes `(x₀, y₀)` an isolated solution of
`α x = β y`. -/
lemma isolated_of_isManifoldTransverseAt_c7
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α β : Euc 2 → M} {x₀ y₀ : Euc 2}
    (hα : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α x₀)
    (hβ : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β y₀)
    (hEq : α x₀ = β y₀)
    (htr : IsManifoldTransverseAt 4 α β x₀ y₀) :
    ∃ r > 0, ∀ x y : Euc 2, dist x x₀ < r → dist y y₀ < r → α x = β y → x = x₀ ∧ y = y₀ := by
  let e := chartAt Euc4 (α x₀)
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α x₀)
  have hx₀ : α x₀ ∈ e.source := mem_chart_source Euc4 (α x₀)
  have hα_cd : ContDiffAt ℝ ∞ (e ∘ α) x₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx₀)).comp x₀ hα)
  have hβ_cd : ContDiffAt ℝ ∞ (e ∘ β) y₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds (hEq ▸ hx₀))).comp y₀ hβ)
  let h22 : 2 + 2 = 4 := rfl
  let F : Euc4 → Euc4 := diffMap h22 (e ∘ α) (e ∘ β)
  let z₀ : Euc4 := prodEucEquiv h22 (x₀, y₀)
  have hF_cd : ContDiffAt ℝ ∞ F z₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun z => (e ∘ α) (projLeft h22 z)) z₀ := by
      have hp : projLeft h22 z₀ = x₀ := by simp [z₀]
      exact (hp ▸ hα_cd).comp z₀ (projLeft h22).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun z => (e ∘ β) (projRight h22 z)) z₀ := by
      have hp : projRight h22 z₀ = y₀ := by simp [z₀]
      exact (hp ▸ hβ_cd).comp z₀ (projRight h22).contDiff.contDiffAt
    exact h1.sub h2
  have hdet : LinearMap.det (fderiv ℝ F z₀).toLinearMap ≠ 0 := by
    have hd₁ : DifferentiableAt ℝ (e ∘ α) (projLeft h22 z₀) := by
      simpa [z₀] using hα_cd.differentiableAt (by simp)
    have hd₂ : DifferentiableAt ℝ (e ∘ β) (projRight h22 z₀) := by
      simpa [z₀] using hβ_cd.differentiableAt (by simp)
    rw [fderiv_diffMap_det_ne_zero_iff h22 hd₁ hd₂]
    simpa [z₀] using htr hEq
  have hbij : Function.Bijective (fderiv ℝ F z₀) := by
    have hinj : Function.Injective (fderiv ℝ F z₀) := (det_ne_zero_iff_injective _).mp hdet
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ F z₀)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hstrict : HasStrictFDerivAt F (L : Euc4 →L[ℝ] Euc4) z₀ := hF_cd.hasStrictFDerivAt (by simp)
  let ph := hstrict.toOpenPartialHomeomorph F
  obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.isOpen_iff.mp ph.open_source z₀ hstrict.mem_toOpenPartialHomeomorph_source
  obtain ⟨r₂, hr₂, _⟩ := Metric.mem_nhds_iff.mp (hα.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx₀))
  obtain ⟨r₃, hr₃, _⟩ := Metric.mem_nhds_iff.mp (hβ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hEq ▸ hx₀)))
  let r := min (r₁ / 2) (min r₂ r₃)
  refine ⟨r, lt_min (half_pos hr₁) (lt_min hr₂ hr₃), fun x y hx hy hxy => ?_⟩
  let z : Euc4 := prodEucEquiv h22 (x, y)
  have hz_ball : z ∈ Metric.ball z₀ r₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖z - z₀‖ ^ 2 = dist x x₀ ^ 2 + dist y y₀ ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : (z - z₀) 0 = x 0 - x₀ 0 := rfl
      have h1 : (z - z₀) 1 = x 1 - x₀ 1 := rfl
      have h2 : (z - z₀) 2 = y 0 - y₀ 0 := rfl
      have h3 : (z - z₀) 3 = y 1 - y₀ 1 := rfl
      simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2, h3, PiLp.sub_apply]
      ring
    have hx' : dist x x₀ < r₁ / 2 := hx.trans_le (min_le_left _ _)
    have hy' : dist y y₀ < r₁ / 2 := hy.trans_le (min_le_left _ _)
    nlinarith [norm_nonneg (z - z₀), dist_nonneg (x := x) (y := x₀), dist_nonneg (x := y) (y := y₀)]
  have hFz : F z = F z₀ := by
    simp only [F, diffMap, z, z₀, projLeft_prodEucEquiv, projRight_prodEucEquiv, Function.comp_apply]
    rw [hxy, hEq, sub_self, sub_self]
  have hzeq : z = z₀ := ph.injOn (hr₁sub hz_ball) hstrict.mem_toOpenPartialHomeomorph_source hFz
  have hpeq := (prodEucEquiv h22).injective hzeq
  exact ⟨congrArg Prod.fst hpeq, congrArg Prod.snd hpeq⟩

private lemma exists_sphereLocalInv4D_nbhd_c7 (w : SphereS2) {r : ℝ} (hr : 0 < r) :
    ∃ U : Set SphereS2, IsOpen U ∧ w ∈ U ∧
      ∀ a ∈ U, dist (sphereLocalInv4D w a.1) (sphereLocalCoord4D w) < r ∧
        sphereLocalParam4D w (sphereLocalInv4D w a.1) = a.1 := by
  have hcont : ContinuousAt (fun a : SphereS2 => sphereLocalInv4D w a.1) w :=
    (contDiffAt_sphereLocalInv4D w).continuousAt.comp continuous_subtype_val.continuousAt
  have hO1 : IsOpen {a : SphereS2 | if 0 ≤ w.1 2 then -1 < a.1 2 else a.1 2 < 1} := by
    by_cases hw : 0 ≤ w.1 2
    · simpa [hw] using isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
    · simpa [hw] using isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
  have hwO1 : w ∈ {a : SphereS2 | if 0 ≤ w.1 2 then -1 < a.1 2 else a.1 2 < 1} := by
    change (if 0 ≤ w.1 2 then -1 < w.1 2 else w.1 2 < 1); split_ifs with hw <;> linarith
  have hnhds : {a : SphereS2 | dist (sphereLocalInv4D w a.1) (sphereLocalCoord4D w) < r} ∈ 𝓝 w :=
    hcont.eventually (Metric.ball_mem_nhds (sphereLocalCoord4D w) hr)
  obtain ⟨V, hVsub, hVo, hwV⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hnhds (hO1.mem_nhds hwO1))
  refine ⟨V, hVo, hwV, fun a ha => ⟨(hVsub ha).1, sphereLocalParam4D_sphereLocalInv4D w a.2 ?_⟩⟩
  have ha1 := (hVsub ha).2; change (if 0 ≤ w.1 2 then -1 < a.1 2 else a.1 2 < 1) at ha1
  split_ifs with hw
  · rw [ite_eq_left hw] at ha1; linarith
  · rw [ite_eq_right hw] at ha1; linarith

/-- Uniform diagonal separation for any `AnnularCInfFramedSphere`. -/
lemma annular_core_uniform_separation_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) :
    ∃ δ > 0, ∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ → G.core w₁ = G.core w₂ → δ ≤ dist w₁ w₂ := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hloc : ∀ w : SphereS2, ∃ r > 0, Set.InjOn G.core (Metric.ball w (2 * r)) := by
    intro w
    obtain ⟨U, hU, hUinj⟩ := G.locally_injective (w, z₀)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨r / 2, half_pos hr, fun a ha b hb hEq => ?_⟩
    have haU : (a, z₀) ∈ U := hrU (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using ha)
    have hbU : (b, z₀) ∈ U := hrU (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hb)
    exact congrArg Prod.fst (hUinj haU hbU hEq)
  choose r hr_pos hr_inj using hloc
  obtain ⟨F, _, hFcov⟩ := (isCompact_univ : IsCompact (univ : Set SphereS2)).elim_nhds_subcover
    (fun w => Metric.ball w (r w)) (fun w _ => Metric.ball_mem_nhds w (hr_pos w))
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hm := hFcov (mem_univ northPoleS2); simp [hemp] at hm
  let δ := F.inf' hFne r
  refine ⟨δ, (Finset.lt_inf'_iff hFne).mpr fun w _ => hr_pos w, fun w₁ w₂ hne hEq => ?_⟩
  by_contra hlt; push Not at hlt
  rcases mem_iUnion₂.mp (hFcov (mem_univ w₁)) with ⟨c, hcF, hw₁c⟩
  have hδc : δ ≤ r c := Finset.inf'_le r hcF
  have h1 : w₁ ∈ Metric.ball c (2 * r c) := by
    rw [Metric.mem_ball] at hw₁c ⊢; linarith [hr_pos c]
  have h2 : w₂ ∈ Metric.ball c (2 * r c) := by
    rw [Metric.mem_ball] at hw₁c ⊢
    calc dist w₂ c ≤ dist w₂ w₁ + dist w₁ c := dist_triangle _ _ _
      _ = dist w₁ w₂ + dist w₁ c := by rw [dist_comm]
      _ < δ + r c := add_lt_add hlt hw₁c
      _ ≤ 2 * r c := by linarith
  exact hne (hr_inj c h1 h2 hEq)

/-- A globally self-transverse `AnnularCInfFramedSphere` has finitely many self-double points. -/
theorem annular_selfDoublePoints_finite_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K)
    (htr : ∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ →
      IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D G w₁)
        (annularSphereLocalCoreMap4D G w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂)) :
    {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G.core p.1 = G.core p.2}.Finite := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨δ, hδ_pos, hsep⟩ := annular_core_uniform_separation_c7 G
  let S : Set (SphereS2 × SphereS2) := {p | δ ≤ dist p.1 p.2 ∧ G.core p.1 = G.core p.2}
  have hSeq : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G.core p.1 = G.core p.2} = S := by
    ext ⟨w₁, w₂⟩; constructor
    · rintro ⟨hne, hEq⟩; exact ⟨hsep w₁ w₂ hne hEq, hEq⟩
    · rintro ⟨hd, hEq⟩; exact ⟨fun h => by rw [h, dist_self] at hd; linarith, hEq⟩
  rw [hSeq]
  have hScpt : IsCompact S :=
    ((isClosed_le continuous_const (continuous_fst.dist continuous_snd)).inter
      (isClosed_eq (G.core.continuous.comp continuous_fst) (G.core.continuous.comp continuous_snd))).isCompact
  refine finite_of_isCompact_isolated_c7 hScpt ?_
  rintro ⟨w₁, w₂⟩ ⟨hd, hEq⟩
  have hne : w₁ ≠ w₂ := fun h => by rw [h, dist_self] at hd; linarith
  have hEq' : annularSphereLocalCoreMap4D G w₁ (sphereLocalCoord4D w₁) =
      annularSphereLocalCoreMap4D G w₂ (sphereLocalCoord4D w₂) := by
    rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hEq
  obtain ⟨r, hr, hiso⟩ := isolated_of_isManifoldTransverseAt_c7
    (contMDiff_annularSphereLocalCoreMap4D G w₁).contMDiffAt
    (contMDiff_annularSphereLocalCoreMap4D G w₂).contMDiffAt hEq' (htr w₁ w₂ hne)
  obtain ⟨U₁, hU₁o, hw₁U, hU₁⟩ := exists_sphereLocalInv4D_nbhd_c7 w₁ hr
  obtain ⟨U₂, hU₂o, hw₂U, hU₂⟩ := exists_sphereLocalInv4D_nbhd_c7 w₂ hr
  refine ⟨U₁ ×ˢ U₂, hU₁o.prod hU₂o, ⟨hw₁U, hw₂U⟩, ?_⟩
  rintro ⟨a₁, a₂⟩ ⟨_, hEqA⟩ ⟨ha₁, ha₂⟩
  have h1 : annularSphereLocalCoreMap4D G w₁ (sphereLocalInv4D w₁ a₁.1) = G.core a₁ := by
    change G.extMap (sphereLocalParam4D w₁ (sphereLocalInv4D w₁ a₁.1), 0) = _
    rw [(hU₁ a₁ ha₁).2]; exact G.extMap_eq a₁ ⟨0, mem_closedBall_self zero_le_one⟩
  have h2 : annularSphereLocalCoreMap4D G w₂ (sphereLocalInv4D w₂ a₂.1) = G.core a₂ := by
    change G.extMap (sphereLocalParam4D w₂ (sphereLocalInv4D w₂ a₂.1), 0) = _
    rw [(hU₂ a₂ ha₂).2]; exact G.extMap_eq a₂ ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨he₁, he₂⟩ := hiso _ _ (hU₁ a₁ ha₁).1 (hU₂ a₂ ha₂).1 (h1.trans (hEqA.trans h2.symm))
  exact Prod.ext (Subtype.ext (by rw [← (hU₁ a₁ ha₁).2, he₁, sphereLocalParam4D_apply_coord]))
    (Subtype.ext (by rw [← (hU₂ a₂ ha₂).2, he₂, sphereLocalParam4D_apply_coord]))

/-- Two mutually transverse `AnnularCInfFramedSphere`s have finitely many intersection pairs. -/
theorem annular_pairInter_finite_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K₁ K₂ : Set M} (T : AnnularCInfFramedSphere M K₁) (G : AnnularCInfFramedSphere M K₂)
    (htr : ∀ w₁ w₂ : SphereS2,
      IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D T w₁)
        (annularSphereLocalCoreMap4D G w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂)) :
    {p : SphereS2 × SphereS2 | T.core p.1 = G.core p.2}.Finite := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hScpt : IsCompact {p : SphereS2 × SphereS2 | T.core p.1 = G.core p.2} :=
    (isClosed_eq (T.core.continuous.comp continuous_fst) (G.core.continuous.comp continuous_snd)).isCompact
  refine finite_of_isCompact_isolated_c7 hScpt ?_
  rintro ⟨w₁, w₂⟩ hEq
  have hEq' : annularSphereLocalCoreMap4D T w₁ (sphereLocalCoord4D w₁) =
      annularSphereLocalCoreMap4D G w₂ (sphereLocalCoord4D w₂) := by
    rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hEq
  obtain ⟨r, hr, hiso⟩ := isolated_of_isManifoldTransverseAt_c7
    (contMDiff_annularSphereLocalCoreMap4D T w₁).contMDiffAt
    (contMDiff_annularSphereLocalCoreMap4D G w₂).contMDiffAt hEq' (htr w₁ w₂)
  obtain ⟨U₁, hU₁o, hw₁U, hU₁⟩ := exists_sphereLocalInv4D_nbhd_c7 w₁ hr
  obtain ⟨U₂, hU₂o, hw₂U, hU₂⟩ := exists_sphereLocalInv4D_nbhd_c7 w₂ hr
  refine ⟨U₁ ×ˢ U₂, hU₁o.prod hU₂o, ⟨hw₁U, hw₂U⟩, ?_⟩
  rintro ⟨a₁, a₂⟩ hEqA ⟨ha₁, ha₂⟩
  have h1 : annularSphereLocalCoreMap4D T w₁ (sphereLocalInv4D w₁ a₁.1) = T.core a₁ := by
    change T.extMap (sphereLocalParam4D w₁ (sphereLocalInv4D w₁ a₁.1), 0) = _
    rw [(hU₁ a₁ ha₁).2]; exact T.extMap_eq a₁ ⟨0, mem_closedBall_self zero_le_one⟩
  have h2 : annularSphereLocalCoreMap4D G w₂ (sphereLocalInv4D w₂ a₂.1) = G.core a₂ := by
    change G.extMap (sphereLocalParam4D w₂ (sphereLocalInv4D w₂ a₂.1), 0) = _
    rw [(hU₂ a₂ ha₂).2]; exact G.extMap_eq a₂ ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨he₁, he₂⟩ := hiso _ _ (hU₁ a₁ ha₁).1 (hU₂ a₂ ha₂).1 (h1.trans (hEqA.trans h2.symm))
  exact Prod.ext (Subtype.ext (by rw [← (hU₁ a₁ ha₁).2, he₁, sphereLocalParam4D_apply_coord]))
    (Subtype.ext (by rw [← (hU₂ a₂ ha₂).2, he₂, sphereLocalParam4D_apply_coord]))

/-- A `CInfFramedDisc` and an `AnnularCInfFramedSphere` meeting transversely have finitely many
intersection pairs. -/
theorem disc_annularInter_finite_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K₁ K₂ : Set M} {b_D : FramedDiskBoundary M K₁}
    (F : CInfFramedDisc b_D) (G : AnnularCInfFramedSphere M K₂)
    (htr : ∀ (u : ClosedD2) (w : SphereS2),
      IsManifoldTransverseAt 4 (discCoreMap4D F)
        (annularSphereLocalCoreMap4D G w) u.1 (sphereLocalCoord4D w)) :
    {p : ClosedD2 × SphereS2 | F.core p.1 = G.core p.2}.Finite := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hScpt : IsCompact {p : ClosedD2 × SphereS2 | F.core p.1 = G.core p.2} :=
    (isClosed_eq (F.core.continuous.comp continuous_fst) (G.core.continuous.comp continuous_snd)).isCompact
  refine finite_of_isCompact_isolated_c7 hScpt ?_
  rintro ⟨u₀, w₀⟩ hEq
  have hEq' : discCoreMap4D F u₀.1 = annularSphereLocalCoreMap4D G w₀ (sphereLocalCoord4D w₀) := by
    rw [annularSphereLocalCoreMap4D_apply_coord]
    exact (F.extMap_eq (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hEq
  have hF_md : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F) :=
    F.contMDiff_extMap.comp (euc4ToEuc2ProdCLE_A6.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  obtain ⟨r, hr, hiso⟩ := isolated_of_isManifoldTransverseAt_c7
    hF_md.contMDiffAt (contMDiff_annularSphereLocalCoreMap4D G w₀).contMDiffAt hEq' (htr u₀ w₀)
  obtain ⟨U₂, hU₂o, hw₂U, hU₂⟩ := exists_sphereLocalInv4D_nbhd_c7 w₀ hr
  refine ⟨Metric.ball u₀ r ×ˢ U₂, Metric.isOpen_ball.prod hU₂o, ⟨Metric.mem_ball_self hr, hw₂U⟩, ?_⟩
  rintro ⟨u, a⟩ hEqA ⟨hu, haU⟩
  have h1 : discCoreMap4D F u.1 = F.core u := F.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have h2 : annularSphereLocalCoreMap4D G w₀ (sphereLocalInv4D w₀ a.1) = G.core a := by
    change G.extMap (sphereLocalParam4D w₀ (sphereLocalInv4D w₀ a.1), 0) = _
    rw [(hU₂ a haU).2]; exact G.extMap_eq a ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨he₁, he₂⟩ := hiso u.1 (sphereLocalInv4D w₀ a.1) hu (hU₂ a haU).1 (h1.trans (hEqA.trans h2.symm))
  exact Prod.ext (Subtype.ext he₁) (Subtype.ext (by rw [← (hU₂ a haU).2, he₂, sphereLocalParam4D_apply_coord]))

/-- Local injectivity at every `(w, v) ∈ S² × D²` follows automatically from `bijective fderiv`. -/
lemma annular_locally_injective_of_bijective_fderiv_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (extMap : Euc 3 × Euc 2 → M)
    (hsm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extMap annularSphereDomain)
    (hbij : ∀ (w : SphereS2) (v : ClosedD2),
      let F := fun z : Euc4 => extMap (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extMap (w.1, v.1)) ∘ F)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) :
    ∀ p : SphereS2 × ClosedD2, ∃ U ∈ 𝓝 p,
      Set.InjOn (fun q : SphereS2 × ClosedD2 => extMap (q.1.1, q.2.1)) U := by
  rintro ⟨w₀, v₀⟩
  let F : Euc4 → M := fun z => extMap (sphereLocalParam4D w₀ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D w₀, v₀.1)
  have hF_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F :=
    hsm.comp_contMDiff
      ((((contDiff_sphereLocalParam4D w₀).comp (contDiff_fst.comp euc4ToEuc2ProdCLE_A6.contDiff)).prodMk
        (contDiff_snd.comp euc4ToEuc2ProdCLE_A6.contDiff)).contMDiff)
      (fun z => mem_annularSphereDomain_of_sphere ⟨_, sphereLocalParam4D_mem_sphere w₀ _⟩ _)
  have hFz₀ : F z₀ = extMap (w₀.1, v₀.1) := by
    dsimp only [F, z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
  let e := chartAt Euc4 (extMap (w₀.1, v₀.1))
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (extMap (w₀.1, v₀.1))
  have hcd : ContDiffAt ℝ ∞ (e ∘ F) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
        (e.open_source.mem_nhds (hFz₀ ▸ mem_chart_source Euc4 _))).comp z₀ hF_md.contMDiffAt)
  let hb := hbij w₀ v₀
  let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ F) z₀)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hstrict : HasStrictFDerivAt (e ∘ F) (L : Euc4 →L[ℝ] Euc4) z₀ := hcd.hasStrictFDerivAt (by simp)
  let ph := hstrict.toOpenPartialHomeomorph (e ∘ F)
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp ph.open_source z₀ hstrict.mem_toOpenPartialHomeomorph_source
  obtain ⟨U₁, hU₁o, hw₀U, hU₁⟩ := exists_sphereLocalInv4D_nbhd_c7 w₀ (half_pos hr)
  refine ⟨U₁ ×ˢ Metric.ball v₀ (r / 2), (hU₁o.prod Metric.isOpen_ball).mem_nhds ⟨hw₀U, Metric.mem_ball_self (half_pos hr)⟩, ?_⟩
  rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩ hEq
  let za := euc2ProdToEuc4 (sphereLocalInv4D w₀ a₁.1, b₁.1)
  let zb := euc2ProdToEuc4 (sphereLocalInv4D w₀ a₂.1, b₂.1)
  have hball (a : SphereS2) (b : ClosedD2) (ha : a ∈ U₁) (hb : b ∈ Metric.ball v₀ (r / 2)) :
      euc2ProdToEuc4 (sphereLocalInv4D w₀ a.1, b.1) ∈ ph.source := by
    apply hrsub
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖euc2ProdToEuc4 (sphereLocalInv4D w₀ a.1, b.1) - z₀‖ ^ 2 =
        dist (sphereLocalInv4D w₀ a.1) (sphereLocalCoord4D w₀) ^ 2 + dist b.1 v₀.1 ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : (euc2ProdToEuc4 (sphereLocalInv4D w₀ a.1, b.1) - z₀) 0 =
          sphereLocalInv4D w₀ a.1 0 - sphereLocalCoord4D w₀ 0 := rfl
      have h1 : (euc2ProdToEuc4 (sphereLocalInv4D w₀ a.1, b.1) - z₀) 1 =
          sphereLocalInv4D w₀ a.1 1 - sphereLocalCoord4D w₀ 1 := rfl
      have h2 : (euc2ProdToEuc4 (sphereLocalInv4D w₀ a.1, b.1) - z₀) 2 = b.1 0 - v₀.1 0 := rfl
      have h3 : (euc2ProdToEuc4 (sphereLocalInv4D w₀ a.1, b.1) - z₀) 3 = b.1 1 - v₀.1 1 := rfl
      simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2, h3, PiLp.sub_apply]
      ring
    have h1 := (hU₁ a ha).1
    have h2 : dist b.1 v₀.1 < r / 2 := hb
    nlinarith [norm_nonneg (euc2ProdToEuc4 (sphereLocalInv4D w₀ a.1, b.1) - z₀),
      dist_nonneg (x := sphereLocalInv4D w₀ a.1) (y := sphereLocalCoord4D w₀),
      dist_nonneg (x := b.1) (y := v₀.1)]
  have hFa : F za = extMap (a₁.1, b₁.1) := by
    dsimp only [F, za]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, (hU₁ a₁ ha₁).2]
  have hFb : F zb = extMap (a₂.1, b₂.1) := by
    dsimp only [F, zb]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, (hU₁ a₂ ha₂).2]
  have hEq' : extMap (a₁.1, b₁.1) = extMap (a₂.1, b₂.1) := hEq
  have hzEq : za = zb := ph.injOn (hball a₁ b₁ ha₁ hb₁) (hball a₂ b₂ ha₂ hb₂) (by
    change e (F za) = e (F zb); rw [hFa, hFb, hEq'])
  have hpEq := congrArg euc4ToEuc2Prod hzEq
  simp only [za, zb, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hpEq
  exact Prod.ext (Subtype.ext (by rw [← (hU₁ a₁ ha₁).2, ← (hU₁ a₂ ha₂).2, hpEq.1])) (Subtype.ext hpEq.2)

/-- Change of stereographic sphere chart on `S²`: `IsManifoldTransverseAt` is invariant under
switching between `sphereS2HemispherePlus` and `sphereS2HemisphereMinusOriented`! -/
lemma annular_core_transverse_hemisphere_iff_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) (w₀ w : SphereS2) (u : Euc 2)
    (hu : sphereLocalParam4D w₀ u = w.1) (β : Euc 2 → M) (y : Euc 2) :
    IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D G w₀) β u y ↔
      IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D G w) β (sphereLocalCoord4D w) y := by
  have hEq_pt : annularSphereLocalCoreMap4D G w₀ u = annularSphereLocalCoreMap4D G w (sphereLocalCoord4D w) := by
    change G.extMap (sphereLocalParam4D w₀ u, 0) = G.extMap (sphereLocalParam4D w (sphereLocalCoord4D w), 0)
    rw [hu, sphereLocalParam4D_apply_coord]
  -- Check whether `w₀` and `w` use the same hemisphere chart; if opposite, `w.1 2` is strictly between `-1` and `1`!
  by_cases hs : (0 ≤ w₀.1 2) ↔ (0 ≤ w.1 2)
  · have hfun : annularSphereLocalCoreMap4D G w₀ = annularSphereLocalCoreMap4D G w := by
      funext t; change G.extMap (sphereLocalParam4D w₀ t, 0) = G.extMap (sphereLocalParam4D w t, 0)
      unfold sphereLocalParam4D; by_cases h0 : 0 ≤ w₀.1 2
      · rw [ite_eq_left h0, ite_eq_left (hs.mp h0)]
      · rw [ite_eq_right h0, ite_eq_right (mt hs.mpr h0)]
    have hu_eq : u = sphereLocalCoord4D w := by
      have hinv := congrArg (sphereLocalInv4D w) hu
      have hden : (if 0 ≤ w.1 2 then 1 + w.1 2 ≠ 0 else 1 - w.1 2 ≠ 0) := by
        split_ifs with h <;> [linarith; (push Not at h; linarith)]
      have h1 : sphereLocalInv4D w (sphereLocalParam4D w₀ u) = u := by
        have hp : sphereLocalParam4D w₀ u = sphereLocalParam4D w u := by
          unfold sphereLocalParam4D; by_cases h0 : 0 ≤ w₀.1 2
          · rw [ite_eq_left h0, ite_eq_left (hs.mp h0)]
          · rw [ite_eq_right h0, ite_eq_right (mt hs.mpr h0)]
        rw [hp]; exact sphereLocalInv4D_sphereLocalParam4D_self w u
      rw [h1] at hinv; exact hinv
    rw [hfun, hu_eq]
  · -- Opposite hemispheres: use `inv4D w ∘ param4D w₀` as a local diffeomorphism `τ` at `u`!
    let τ : Euc 2 → Euc 2 := fun t => sphereLocalInv4D w (sphereLocalParam4D w₀ t)
    have hτu : τ u = sphereLocalCoord4D w := by dsimp [τ]; rw [hu]; rfl
    have hw_not_pole : (if 0 ≤ w.1 2 then 1 + w.1 2 ≠ 0 else 1 - w.1 2 ≠ 0) := by
      split_ifs with h <;> [linarith; (push Not at h; linarith)]
    have hw0_not_pole : (if 0 ≤ w₀.1 2 then 1 + w.1 2 ≠ 0 else 1 - w.1 2 ≠ 0) := by
      have hne1 : w.1 2 ≠ 1 := by
        intro h1
        have hpos : 0 ≤ w.1 2 := by linarith
        have hneg0 : ¬ 0 ≤ w₀.1 2 := fun h0 => hs (by simp [h0, hpos])
        have hparam : sphereS2HemisphereMinusOriented u = w.1 := by
          simpa [sphereLocalParam4D, hneg0] using hu
        have hz := congrArg (fun x : Euc 3 => x 2) hparam
        simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
          WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hz
        rw [h1] at hz
        have hden : (0 : ℝ) < 1 + (u 0) ^ 2 + (-u 1) ^ 2 := by positivity
        have := (div_eq_iff hden.ne').mp hz; linarith
      have hnem1 : w.1 2 ≠ -1 := by
        intro hm1
        have hneg : ¬ 0 ≤ w.1 2 := by linarith
        have hpos0 : 0 ≤ w₀.1 2 := by by_contra h0; exact hs (by simp [h0, hneg])
        have hparam : sphereS2HemispherePlus u = w.1 := by
          simpa [sphereLocalParam4D, hpos0] using hu
        have hz := congrArg (fun x : Euc 3 => x 2) hparam
        simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] at hz
        rw [hm1] at hz
        have hden : (0 : ℝ) < 1 + (u 0) ^ 2 + (u 1) ^ 2 := by positivity
        have := (div_eq_iff hden.ne').mp hz; linarith
      split_ifs
      · intro h0; exact hnem1 (by linarith)
      · intro h0; exact hne1 (by linarith)
    have hτ_cd : ContDiffAt ℝ ∞ τ u := by
      have h1 : ContDiffAt ℝ ∞ (sphereLocalInv4D w) w.1 := by
        unfold sphereLocalInv4D; split_ifs with hw
        · have hd : 1 + w.1 2 ≠ 0 := by simpa [hw] using hw_not_pole
          have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 => ![x 0 / (1 + x 2), x 1 / (1 + x 2)]) w.1 :=
            contDiffAt_pi.mpr fun i => by
              fin_cases i
              · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
                  (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hd
              · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
                  (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hd
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp _ hpi
        · have hd : 1 - w.1 2 ≠ 0 := by simpa [hw] using hw_not_pole
          have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 => ![x 0 / (1 - x 2), -(x 1 / (1 - x 2))]) w.1 :=
            contDiffAt_pi.mpr fun i => by
              fin_cases i
              · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
                  (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hd
              · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
                  (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hd).neg
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp _ hpi
      exact (hu ▸ h1).comp u (contDiff_sphereLocalParam4D w₀).contDiffAt
    let σ : Euc 2 → Euc 2 := fun t => sphereLocalInv4D w₀ (sphereLocalParam4D w t)
    have hσ_cd : ContDiffAt ℝ ∞ σ (sphereLocalCoord4D w) := by
      have h1 : ContDiffAt ℝ ∞ (sphereLocalInv4D w₀) w.1 := by
        unfold sphereLocalInv4D; split_ifs with hw0
        · have hd : 1 + w.1 2 ≠ 0 := by simpa [hw0] using hw0_not_pole
          have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 => ![x 0 / (1 + x 2), x 1 / (1 + x 2)]) w.1 :=
            contDiffAt_pi.mpr fun i => by
              fin_cases i
              · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
                  (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hd
              · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
                  (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hd
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp _ hpi
        · have hd : 1 - w.1 2 ≠ 0 := by simpa [hw0] using hw0_not_pole
          have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 => ![x 0 / (1 - x 2), -(x 1 / (1 - x 2))]) w.1 :=
            contDiffAt_pi.mpr fun i => by
              fin_cases i
              · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
                  (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hd
              · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
                  (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hd).neg
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp _ hpi
      have hp : sphereLocalParam4D w (sphereLocalCoord4D w) = w.1 := sphereLocalParam4D_apply_coord w
      exact (hp ▸ h1).comp _ (contDiff_sphereLocalParam4D w).contDiffAt
    have hcomp_ev : annularSphereLocalCoreMap4D G w₀ =ᶠ[𝓝 u] (annularSphereLocalCoreMap4D G w) ∘ τ := by
      have hopen : IsOpen {t : Euc 2 | if 0 ≤ w.1 2 then 1 + (sphereLocalParam4D w₀ t) 2 ≠ 0
          else 1 - (sphereLocalParam4D w₀ t) 2 ≠ 0} := by
        split_ifs
        · exact isOpen_ne.preimage (continuous_const.add
            ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (contDiff_sphereLocalParam4D w₀).continuous))
        · exact isOpen_ne.preimage (continuous_const.sub
            ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (contDiff_sphereLocalParam4D w₀).continuous))
      have hmem : u ∈ {t : Euc 2 | if 0 ≤ w.1 2 then 1 + (sphereLocalParam4D w₀ t) 2 ≠ 0
          else 1 - (sphereLocalParam4D w₀ t) 2 ≠ 0} := by
        change (if 0 ≤ w.1 2 then 1 + (sphereLocalParam4D w₀ u) 2 ≠ 0 else 1 - (sphereLocalParam4D w₀ u) 2 ≠ 0)
        rwa [hu]
      filter_upwards [hopen.mem_nhds hmem] with t ht
      change G.extMap (sphereLocalParam4D w₀ t, 0) = G.extMap (sphereLocalParam4D w (sphereLocalInv4D w (sphereLocalParam4D w₀ t)), 0)
      rw [sphereLocalParam4D_sphereLocalInv4D w (sphereLocalParam4D_mem_sphere w₀ t) ht]
    have hστ_ev : σ ∘ τ =ᶠ[𝓝 u] id := by
      have hopen : IsOpen {t : Euc 2 | if 0 ≤ w.1 2 then 1 + (sphereLocalParam4D w₀ t) 2 ≠ 0
          else 1 - (sphereLocalParam4D w₀ t) 2 ≠ 0} := by
        split_ifs
        · exact isOpen_ne.preimage (continuous_const.add
            ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (contDiff_sphereLocalParam4D w₀).continuous))
        · exact isOpen_ne.preimage (continuous_const.sub
            ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (contDiff_sphereLocalParam4D w₀).continuous))
      have hmem : u ∈ {t : Euc 2 | if 0 ≤ w.1 2 then 1 + (sphereLocalParam4D w₀ t) 2 ≠ 0
          else 1 - (sphereLocalParam4D w₀ t) 2 ≠ 0} := by
        change (if 0 ≤ w.1 2 then 1 + (sphereLocalParam4D w₀ u) 2 ≠ 0 else 1 - (sphereLocalParam4D w₀ u) 2 ≠ 0)
        rwa [hu]
      filter_upwards [hopen.mem_nhds hmem] with t ht
      change sphereLocalInv4D w₀ (sphereLocalParam4D w (sphereLocalInv4D w (sphereLocalParam4D w₀ t))) = t
      rw [sphereLocalParam4D_sphereLocalInv4D w (sphereLocalParam4D_mem_sphere w₀ t) ht,
        sphereLocalInv4D_sphereLocalParam4D_self w₀ t]
    have hτ_bij : Function.Bijective (fderiv ℝ τ u) := by
      have hd := ((hτu ▸ hσ_cd).differentiableAt (by simp)).hasFDerivAt.comp u
        (hτ_cd.differentiableAt (by simp)).hasFDerivAt
      have h1 := hd.fderiv
      rw [hστ_ev.fderiv_eq, fderiv_id] at h1
      have hinj : Function.Injective (fderiv ℝ τ u) := fun a b hab => by
        have := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T a) h1
        have := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T b) h1
        have hcompa : fderiv ℝ σ (τ u) (fderiv ℝ τ u a) = a := by
          simpa using congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T a) h1.symm
        have hcompb : fderiv ℝ σ (τ u) (fderiv ℝ τ u b) = b := by
          simpa using congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T b) h1.symm
        rw [← hcompa, ← hcompb, hab]
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := chartAt Euc4 (annularSphereLocalCoreMap4D G w (sphereLocalCoord4D w))
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
        (annularSphereLocalCoreMap4D G w (sphereLocalCoord4D w))
    have hcdG : ContDiffAt ℝ ∞ (e ∘ annularSphereLocalCoreMap4D G w) (sphereLocalCoord4D w) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (contMDiff_annularSphereLocalCoreMap4D G w).contMDiffAt)
    have hrange : LinearMap.range (fderiv ℝ (e ∘ annularSphereLocalCoreMap4D G w₀) u).toLinearMap =
        LinearMap.range (fderiv ℝ (e ∘ annularSphereLocalCoreMap4D G w) (sphereLocalCoord4D w)).toLinearMap := by
      have hev' : e ∘ annularSphereLocalCoreMap4D G w₀ =ᶠ[𝓝 u] (e ∘ annularSphereLocalCoreMap4D G w) ∘ τ :=
        hcomp_ev.fun_comp e
      rw [hev'.fderiv_eq]
      have hd := ((hτu ▸ hcdG).differentiableAt (by simp)).hasFDerivAt.comp u
        (hτ_cd.differentiableAt (by simp)).hasFDerivAt
      rw [hd.fderiv, hτu]
      ext z; constructor
      · rintro ⟨a, rfl⟩; exact ⟨fderiv ℝ τ u a, rfl⟩
      · rintro ⟨a, rfl⟩; obtain ⟨b, hb⟩ := hτ_bij.2 a
        exact ⟨b, by simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hb]⟩
    unfold IsManifoldTransverseAt
    rw [hEq_pt]
    change (annularSphereLocalCoreMap4D G w (sphereLocalCoord4D w) = β y →
        LinearMap.range (fderiv ℝ (e ∘ annularSphereLocalCoreMap4D G w₀) u).toLinearMap ⊔ _ = ⊤) ↔ _
    rw [hrange]

end Helpers

/-! ## Section 2: Single-Patch Smooth Perturbation of an `AnnularCInfFramedSphere` -/

section PatchPerturb

private def smoothRadialBump_c7 (r₁ r₂ t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - r₁) / (r₂ - r₁))

private lemma smoothRadialBump_c7_contDiff (r₁ r₂ : ℝ) :
    ContDiff ℝ ∞ (smoothRadialBump_c7 r₁ r₂) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

private lemma smoothRadialBump_c7_eq_one {r₁ r₂ t : ℝ} (h12 : r₁ < r₂) (ht : t ≤ r₁) :
    smoothRadialBump_c7 r₁ r₂ t = 1 := by
  unfold smoothRadialBump_c7
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]

private lemma smoothRadialBump_c7_eq_zero {r₁ r₂ t : ℝ} (h12 : r₁ < r₂) (ht : r₂ ≤ t) :
    smoothRadialBump_c7 r₁ r₂ t = 0 := by
  unfold smoothRadialBump_c7
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)), sub_self]

private lemma smoothRadialBump_c7_bounds (r₁ r₂ t : ℝ) :
    0 ≤ smoothRadialBump_c7 r₁ r₂ t ∧ smoothRadialBump_c7 r₁ r₂ t ≤ 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
   sub_le_self 1 (Real.smoothTransition.nonneg _)⟩

private def patchWeight_c7 (c : SphereS2) (ρ δ_rad : ℝ) (q : Euc 3 × Euc 2) : ℝ :=
  smoothRadialBump_c7 ((δ_rad / 2) ^ 2) ((3 / 4 * δ_rad) ^ 2) ((‖q.1‖ ^ 2 - 1) ^ 2) *
  smoothRadialBump_c7 ((5 / 4 * ρ) ^ 2) ((3 / 2 * ρ) ^ 2) (‖unitVec3 q.1 - c.1‖ ^ 2) *
  smoothRadialBump_c7 ((5 / 4 : ℝ) ^ 2) ((7 / 4 : ℝ) ^ 2) (‖q.2‖ ^ 2)

private lemma patchWeight_c7_contDiffOn (c : SphereS2) (ρ δ_rad : ℝ) :
    ContDiffOn ℝ ∞ (patchWeight_c7 c ρ δ_rad) annularSphereDomain := by
  intro q hq
  have hqne : q.1 ≠ 0 := hq.1
  have h1 : ContDiffAt ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      smoothRadialBump_c7 ((δ_rad / 2) ^ 2) ((3 / 4 * δ_rad) ^ 2) ((‖p.1‖ ^ 2 - 1) ^ 2)) q :=
    (smoothRadialBump_c7_contDiff _ _).contDiffAt.comp q
      ((((contDiff_norm_sq ℝ).comp contDiff_fst).sub contDiff_const).pow 2).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      smoothRadialBump_c7 ((5 / 4 * ρ) ^ 2) ((3 / 2 * ρ) ^ 2) (‖unitVec3 p.1 - c.1‖ ^ 2)) q :=
    (smoothRadialBump_c7_contDiff _ _).contDiffAt.comp q
      ((contDiff_norm_sq ℝ).contDiffAt.comp _
        (((contDiffAt_unitVec3 hqne).comp q contDiffAt_fst).sub contDiffAt_const))
  have h3 : ContDiffAt ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      smoothRadialBump_c7 ((5 / 4 : ℝ) ^ 2) ((7 / 4 : ℝ) ^ 2) (‖p.2‖ ^ 2)) q :=
    (smoothRadialBump_c7_contDiff _ _).contDiffAt.comp q
      ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt
  exact ((h1.mul h2).mul h3).contDiffWithinAt

private lemma patchWeight_c7_bounds (c : SphereS2) (ρ δ_rad : ℝ) (q : Euc 3 × Euc 2) :
    0 ≤ patchWeight_c7 c ρ δ_rad q ∧ patchWeight_c7 c ρ δ_rad q ≤ 1 := by
  have h1 := smoothRadialBump_c7_bounds ((δ_rad / 2) ^ 2) ((3 / 4 * δ_rad) ^ 2) ((‖q.1‖ ^ 2 - 1) ^ 2)
  have h2 := smoothRadialBump_c7_bounds ((5 / 4 * ρ) ^ 2) ((3 / 2 * ρ) ^ 2) (‖unitVec3 q.1 - c.1‖ ^ 2)
  have h3 := smoothRadialBump_c7_bounds ((5 / 4 : ℝ) ^ 2) ((7 / 4 : ℝ) ^ 2) (‖q.2‖ ^ 2)
  unfold patchWeight_c7
  exact ⟨mul_nonneg (mul_nonneg h1.1 h2.1) h3.1,
    calc _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 zero_le_one) h3.2 h3.1 (by norm_num)
      _ = 1 := by norm_num⟩

private lemma patchWeight_c7_eq_one {c : SphereS2} {ρ δ_rad : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ_rad) {q : Euc 3 × Euc 2}
    (hq1 : |‖q.1‖ ^ 2 - 1| ≤ δ_rad / 2) (hq2 : ‖unitVec3 q.1 - c.1‖ ≤ 5 / 4 * ρ) (hq3 : ‖q.2‖ ≤ 5 / 4) :
    patchWeight_c7 c ρ δ_rad q = 1 := by
  unfold patchWeight_c7
  have h1 : (‖q.1‖ ^ 2 - 1) ^ 2 ≤ (δ_rad / 2) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (‖q.1‖ ^ 2 - 1)]) hq1
  have h2 : ‖unitVec3 q.1 - c.1‖ ^ 2 ≤ (5 / 4 * ρ) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (unitVec3 q.1 - c.1)]) hq2
  have h3 : ‖q.2‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg q.2]) hq3
  rw [smoothRadialBump_c7_eq_one (by nlinarith) h1,
      smoothRadialBump_c7_eq_one (by nlinarith) h2,
      smoothRadialBump_c7_eq_one (by norm_num) h3, mul_one, mul_one]

private lemma patchWeight_c7_eq_zero_of_out {c : SphereS2} {ρ δ_rad : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ_rad) {q : Euc 3 × Euc 2}
    (hout : 3 / 4 * δ_rad ≤ |‖q.1‖ ^ 2 - 1| ∨ 3 / 2 * ρ ≤ ‖unitVec3 q.1 - c.1‖ ∨ 7 / 4 ≤ ‖q.2‖) :
    patchWeight_c7 c ρ δ_rad q = 0 := by
  unfold patchWeight_c7
  rcases hout with h1 | h2 | h3
  · have hs : (3 / 4 * δ_rad) ^ 2 ≤ (‖q.1‖ ^ 2 - 1) ^ 2 := by
      rw [← sq_abs (‖q.1‖ ^ 2 - 1)]; nlinarith [abs_nonneg (‖q.1‖ ^ 2 - 1)]
    rw [smoothRadialBump_c7_eq_zero (by nlinarith) hs, zero_mul, zero_mul]
  · have hs : (3 / 2 * ρ) ^ 2 ≤ ‖unitVec3 q.1 - c.1‖ ^ 2 := sq_le_sq' (by linarith) h2
    rw [smoothRadialBump_c7_eq_zero (by nlinarith) hs, mul_zero, zero_mul]
  · have hs : (7 / 4 : ℝ) ^ 2 ≤ ‖q.2‖ ^ 2 := sq_le_sq' (by linarith) h3
    rw [smoothRadialBump_c7_eq_zero (by norm_num) hs, mul_zero]

private def patchInOpen_c7 (c : SphereS2) (ρ δ_rad : ℝ) : Set (Euc 3 × Euc 2) :=
  {q | q.1 ≠ 0 ∧ |‖q.1‖ ^ 2 - 1| < δ_rad ∧ ‖unitVec3 q.1 - c.1‖ < 2 * ρ ∧ ‖q.2‖ < 2}

private lemma isOpen_patchInOpen_c7 (c : SphereS2) (ρ δ_rad : ℝ) :
    IsOpen (patchInOpen_c7 c ρ δ_rad) := by
  have h0 : IsOpen {q : Euc 3 × Euc 2 | q.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  have h1 : IsOpen {q : Euc 3 × Euc 2 | |‖q.1‖ ^ 2 - 1| < δ_rad} :=
    isOpen_lt (((continuous_fst.norm.pow 2).sub continuous_const).abs) continuous_const
  have h2 : IsOpen {q : Euc 3 × Euc 2 | q.1 ≠ 0 ∧ ‖unitVec3 q.1 - c.1‖ < 2 * ρ} := by
    have hcont : ContinuousOn (fun q : Euc 3 × Euc 2 => ‖unitVec3 q.1 - c.1‖) {q | q.1 ≠ 0} := fun q hq =>
      (((contDiffAt_unitVec3 hq).continuousAt.comp continuousAt_fst).sub continuousAt_const).norm.continuousWithinAt
    exact hcont.isOpen_inter_preimage h0 isOpen_Iio
  have h3 : IsOpen {q : Euc 3 × Euc 2 | ‖q.2‖ < 2} := isOpen_lt continuous_snd.norm continuous_const
  have heq : patchInOpen_c7 c ρ δ_rad =
      ({q | q.1 ≠ 0 ∧ ‖unitVec3 q.1 - c.1‖ < 2 * ρ} ∩ {q | |‖q.1‖ ^ 2 - 1| < δ_rad}) ∩ {q | ‖q.2‖ < 2} := by
    ext q; simp [patchInOpen_c7]; tauto
  rw [heq]; exact (h2.inter h1).inter h3

private def patchExtMap_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅) (e : OpenPartialHomeomorph M Euc4)
    (c : SphereS2) (ρ δ_rad : ℝ) (b : Euc4) (q : Euc 3 × Euc 2) : M :=
  if q ∈ patchInOpen_c7 c ρ δ_rad then
    e.symm (e (G.extMap q) + patchWeight_c7 c ρ δ_rad q • b)
  else G.extMap q

private lemma patchExtMap_c7_eq_of_out
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅) (e : OpenPartialHomeomorph M Euc4)
    {c : SphereS2} {ρ δ_rad : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ_rad)
    (hsrc : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, G.extMap q ∈ e.source)
    (b : Euc4) {q : Euc 3 × Euc 2}
    (hout : 3 / 4 * δ_rad ≤ |‖q.1‖ ^ 2 - 1| ∨ 3 / 2 * ρ ≤ ‖unitVec3 q.1 - c.1‖ ∨ 7 / 4 ≤ ‖q.2‖) :
    patchExtMap_c7 G e c ρ δ_rad b q = G.extMap q := by
  unfold patchExtMap_c7
  split_ifs with h
  · rw [patchWeight_c7_eq_zero_of_out hρ hδ hout, zero_smul, add_zero, e.left_inv (hsrc q h)]
  · rfl

private lemma patchExtMap_c7_contMDiffOn
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅) {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : SphereS2} {ρ δ_rad r_tgt : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ_rad)
    (hsrc : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, G.extMap q ∈ e.source)
    (htgt : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, Metric.ball (e (G.extMap q)) r_tgt ⊆ e.target)
    {b : Euc4} (hb : ‖b‖ < r_tgt) :
    ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ (patchExtMap_c7 G e c ρ δ_rad b) annularSphereDomain := by
  intro q hq
  by_cases hIn : q ∈ patchInOpen_c7 c ρ δ_rad
  · have hO : patchInOpen_c7 c ρ δ_rad ∈ 𝓝 q := (isOpen_patchInOpen_c7 c ρ δ_rad).mem_nhds hIn
    have hGe : ContDiffAt ℝ ∞ (e ∘ G.extMap) q :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds (hsrc q hIn))).comp q
          (G.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hq)))
    have hw : ContDiffAt ℝ ∞ (patchWeight_c7 c ρ δ_rad) q :=
      (patchWeight_c7_contDiffOn c ρ δ_rad).contDiffAt (isOpen_annularSphereDomain.mem_nhds hq)
    have hsum : ContDiffAt ℝ ∞ (fun p => e (G.extMap p) + patchWeight_c7 c ρ δ_rad p • b) q :=
      hGe.add (hw.smul contDiffAt_const)
    have hmem_tgt : e (G.extMap q) + patchWeight_c7 c ρ δ_rad q • b ∈ e.target := by
      apply htgt q hIn
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hwb := patchWeight_c7_bounds c ρ δ_rad q
      rw [abs_of_nonneg hwb.1]
      exact (mul_le_of_le_one_left (norm_nonneg b) hwb.2).trans_lt hb
    have hsymm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm
        (e (G.extMap q) + patchWeight_c7 c ρ δ_rad q • b) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hmem_tgt)
    have hmd : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (fun p => e.symm (e (G.extMap p) + patchWeight_c7 c ρ δ_rad p • b)) q :=
      hsymm.comp q hsum.contMDiffAt
    have hev : patchExtMap_c7 G e c ρ δ_rad b =ᶠ[𝓝 q]
        fun p => e.symm (e (G.extMap p) + patchWeight_c7 c ρ δ_rad p • b) := by
      filter_upwards [hO] with p hp; simp [patchExtMap_c7, hp]
    exact (hmd.congr_of_eventuallyEq hev).contMDiffWithinAt
  · have hqne : q.1 ≠ 0 := hq.1
    have hout : 3 / 4 * δ_rad < |‖q.1‖ ^ 2 - 1| ∨ 3 / 2 * ρ < ‖unitVec3 q.1 - c.1‖ ∨ 7 / 4 < ‖q.2‖ := by
      unfold patchInOpen_c7 at hIn; simp only [mem_ofPred_eq, not_and_or, not_lt] at hIn
      rcases hIn with h0 | h1 | h2 | h3
      · exact (h0 hqne).elim
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    have hO_out : {p : Euc 3 × Euc 2 | p.1 ≠ 0 ∧ (3 / 4 * δ_rad < |‖p.1‖ ^ 2 - 1| ∨
        3 / 2 * ρ < ‖unitVec3 p.1 - c.1‖ ∨ 7 / 4 < ‖p.2‖)} ∈ 𝓝 q := by
      have h0 : IsOpen {p : Euc 3 × Euc 2 | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
      have h1 : IsOpen {p : Euc 3 × Euc 2 | 3 / 4 * δ_rad < |‖p.1‖ ^ 2 - 1|} :=
        isOpen_lt continuous_const (((continuous_fst.norm.pow 2).sub continuous_const).abs)
      have h2 : IsOpen {p : Euc 3 × Euc 2 | p.1 ≠ 0 ∧ 3 / 2 * ρ < ‖unitVec3 p.1 - c.1‖} := by
        have hcont : ContinuousOn (fun p : Euc 3 × Euc 2 => ‖unitVec3 p.1 - c.1‖) {p | p.1 ≠ 0} := fun p hp =>
          (((contDiffAt_unitVec3 hp).continuousAt.comp continuousAt_fst).sub continuousAt_const).norm.continuousWithinAt
        exact hcont.isOpen_inter_preimage h0 isOpen_Ioi
      have h3 : IsOpen {p : Euc 3 × Euc 2 | 7 / 4 < ‖p.2‖} := isOpen_lt continuous_const continuous_snd.norm
      have ho : IsOpen ({p : Euc 3 × Euc 2 | p.1 ≠ 0} ∩
          ({p | 3 / 4 * δ_rad < |‖p.1‖ ^ 2 - 1|} ∪
           ({p | p.1 ≠ 0 ∧ 3 / 2 * ρ < ‖unitVec3 p.1 - c.1‖} ∪ {p | 7 / 4 < ‖p.2‖}))) :=
        h0.inter (h1.union (h2.union h3))
      refine Filter.mem_of_superset (ho.mem_nhds ?_) ?_
      · refine ⟨hqne, ?_⟩
        rcases hout with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨hqne, h⟩)
        · exact Or.inr (Or.inr h)
      · rintro p ⟨hp0, h | ⟨_, h⟩ | h⟩
        · exact ⟨hp0, Or.inl h⟩
        · exact ⟨hp0, Or.inr (Or.inl h)⟩
        · exact ⟨hp0, Or.inr (Or.inr h)⟩
    have hev : patchExtMap_c7 G e c ρ δ_rad b =ᶠ[𝓝 q] G.extMap := by
      filter_upwards [hO_out] with p ⟨_, hp⟩
      apply patchExtMap_c7_eq_of_out G e hρ hδ hsrc b
      rcases hp with h | h | h
      · exact Or.inl h.le
      · exact Or.inr (Or.inl h.le)
      · exact Or.inr (Or.inr h.le)
    exact ((G.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hq)).congr_of_eventuallyEq hev).contMDiffWithinAt

/-- Continuous dependence of `patchExtMap_c7 G e c ρ δ_rad b q` on `(b, q)` near `b = 0`. -/
private lemma patchExtMap_c7_tendsto_zero
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅) {e : OpenPartialHomeomorph M Euc4}
    {c : SphereS2} {ρ δ_rad r_tgt : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ_rad)
    (hsrc : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, G.extMap q ∈ e.source)
    (_htgt : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, Metric.ball (e (G.extMap q)) r_tgt ⊆ e.target)
    {b : ℕ → Euc4} {q : ℕ → Euc 3 × Euc 2} {q₀ : Euc 3 × Euc 2}
    (hb : Tendsto b atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 q₀))
    (hq₀ : q₀ ∈ annularSphereDomain) :
    Tendsto (fun n => patchExtMap_c7 G e c ρ δ_rad (b n) (q n)) atTop (𝓝 (G.extMap q₀)) := by
  by_cases hIn : q₀ ∈ patchInOpen_c7 c ρ δ_rad
  · have hq_in : ∀ᶠ n in atTop, q n ∈ patchInOpen_c7 c ρ δ_rad :=
      hq.eventually ((isOpen_patchInOpen_c7 c ρ δ_rad).mem_nhds hIn)
    have hGe_cont : ContinuousAt (e ∘ G.extMap) q₀ :=
      (e.continuousOn.continuousAt (e.open_source.mem_nhds (hsrc q₀ hIn))).comp
        (G.contMDiffOn_extMap.continuousOn.continuousAt (isOpen_annularSphereDomain.mem_nhds hq₀))
    have hw_cont : ContinuousAt (patchWeight_c7 c ρ δ_rad) q₀ :=
      (patchWeight_c7_contDiffOn c ρ δ_rad).continuousOn.continuousAt (isOpen_annularSphereDomain.mem_nhds hq₀)
    have harg : Tendsto (fun n => e (G.extMap (q n)) + patchWeight_c7 c ρ δ_rad (q n) • b n) atTop
        (𝓝 (e (G.extMap q₀))) := by
      have h1 := hGe_cont.tendsto.comp hq
      have h2 := (hw_cont.tendsto.comp hq).smul hb
      simpa using h1.add h2
    have hsymm : ContinuousAt e.symm (e (G.extMap q₀)) :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source (hsrc q₀ hIn)))
    have hlim : Tendsto (fun n => e.symm (e (G.extMap (q n)) + patchWeight_c7 c ρ δ_rad (q n) • b n)) atTop
        (𝓝 (G.extMap q₀)) := by
      have h := hsymm.tendsto.comp harg
      rw [e.left_inv (hsrc q₀ hIn)] at h
      exact h
    exact hlim.congr' (hq_in.mono fun n hn => by simp [patchExtMap_c7, hn])
  · have hout : 3 / 4 * δ_rad < |‖q₀.1‖ ^ 2 - 1| ∨ 3 / 2 * ρ < ‖unitVec3 q₀.1 - c.1‖ ∨ 7 / 4 < ‖q₀.2‖ := by
      unfold patchInOpen_c7 at hIn; simp only [mem_ofPred_eq, not_and_or, not_lt] at hIn
      rcases hIn with h0 | h1 | h2 | h3
      · exact (h0 hq₀.1).elim
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    have hq_out : ∀ᶠ n in atTop,
        3 / 4 * δ_rad ≤ |‖(q n).1‖ ^ 2 - 1| ∨ 3 / 2 * ρ ≤ ‖unitVec3 (q n).1 - c.1‖ ∨ 7 / 4 ≤ ‖(q n).2‖ := by
      rcases hout with h | h | h
      · have hlim : Tendsto (fun n => |‖(q n).1‖ ^ 2 - 1|) atTop (𝓝 |‖q₀.1‖ ^ 2 - 1|) :=
          (((continuous_fst.norm.pow 2).sub continuous_const).abs).continuousAt.tendsto.comp hq
        exact (hlim.eventually (Ioi_mem_nhds h)).mono fun _ hn => Or.inl hn.le
      · have hcont : ContinuousAt (fun p : Euc 3 × Euc 2 => ‖unitVec3 p.1 - c.1‖) q₀ :=
          (((contDiffAt_unitVec3 hq₀.1).continuousAt.comp continuousAt_fst).sub continuousAt_const).norm
        exact ((hcont.tendsto.comp hq).eventually (Ioi_mem_nhds h)).mono fun _ hn => Or.inr (Or.inl hn.le)
      · have hlim : Tendsto (fun n => ‖(q n).2‖) atTop (𝓝 ‖q₀.2‖) :=
          continuous_snd.norm.continuousAt.tendsto.comp hq
        exact (hlim.eventually (Ioi_mem_nhds h)).mono fun _ hn => Or.inr (Or.inr hn.le)
    have hGlim := (G.contMDiffOn_extMap.continuousOn.continuousAt
      (isOpen_annularSphereDomain.mem_nhds hq₀)).tendsto.comp hq
    exact hGlim.congr' (hq_out.mono fun n hn => (patchExtMap_c7_eq_of_out G e hρ hδ hsrc (b n) hn).symm)

/-- For `‖b‖` sufficiently small, `patchExtMap_c7 G e c ρ δ_rad b` yields a regular
`AnnularCInfFramedSphere M ∅`! -/
private lemma exists_patch_regular_margin_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅)
    (hG_bij : ∀ (w : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G.framing (w, v)) ∘
        annularSphereLocalFramedMap4D G w) (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : SphereS2} {ρ δ_rad r_tgt : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ_rad) (hr_tgt : 0 < r_tgt)
    (hsrc : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, G.extMap q ∈ e.source)
    (htgt : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, Metric.ball (e (G.extMap q)) r_tgt ⊆ e.target) :
    ∃ η > 0, η ≤ r_tgt ∧ ∀ b : Euc4, ‖b‖ < η →
      ∀ (w : SphereS2) (v : ClosedD2),
        let F := fun z : Euc4 => patchExtMap_c7 G e c ρ δ_rad b
          (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
        Function.Bijective (fderiv ℝ (chartAt Euc4 (patchExtMap_c7 G e c ρ δ_rad b (w.1, v.1)) ∘ F)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  by_contra hno; push Not at hno
  choose b hb_norm w v hnot using fun n : ℕ =>
    hno (min (r_tgt / 2) (1 / ((n : ℝ) + 1))) (lt_min (half_pos hr_tgt) (by positivity))
      (min_le_left _ _ |>.trans (by linarith))
  have hb_lt_tgt : ∀ n, ‖b n‖ < r_tgt := fun n =>
    (hb_norm n).trans_le ((min_le_left _ _).trans (by linarith))
  have hb_tend : Tendsto b atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hb_norm n).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem : ∀ n, ‖(w n).1 - c.1‖ ≤ 3 / 2 * ρ := by
    intro n; by_contra hgt; push Not at hgt
    have hout : 3 / 2 * ρ < ‖unitVec3 (w n).1 - c.1‖ := by rwa [unitVec3_of_mem_sphere (w n).2]
    let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D (w n), (v n).1)
    have hpt_eq : patchExtMap_c7 G e c ρ δ_rad (b n) ((w n).1, (v n).1) = G.framing (w n, v n) := by
      rw [patchExtMap_c7_eq_of_out G e hρ hδ hsrc (b n) (q := ((w n).1, (v n).1)) (Or.inr (Or.inl hout.le))]
      exact G.extMap_eq _ _
    have hev : (fun z : Euc4 => patchExtMap_c7 G e c ρ δ_rad (b n)
          (sphereLocalParam4D (w n) (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) =ᶠ[𝓝 z₀]
        annularSphereLocalFramedMap4D G (w n) := by
      have hcont : ContinuousAt (fun z : Euc4 =>
          ‖unitVec3 (sphereLocalParam4D (w n) (euc4ToEuc2Prod z).1) - c.1‖) z₀ := by
        have hne : sphereLocalParam4D (w n) (euc4ToEuc2Prod z₀).1 ≠ 0 :=
          (mem_annularSphereDomain_of_sphere ⟨_, sphereLocalParam4D_mem_sphere _ _⟩ 0).1
        have hsp_cont : Continuous (fun z : Euc4 => sphereLocalParam4D (w n) (euc4ToEuc2Prod z).1) :=
          (contDiff_sphereLocalParam4D (w n)).continuous.comp (continuous_fst.comp euc4ToEuc2ProdCLE_A6.continuous)
        exact ((ContinuousAt.comp (f := fun z : Euc4 => sphereLocalParam4D (w n) (euc4ToEuc2Prod z).1)
          (contDiffAt_unitVec3 hne).continuousAt hsp_cont.continuousAt).sub continuousAt_const).norm
      have hval : 3 / 2 * ρ < ‖unitVec3 (sphereLocalParam4D (w n) (euc4ToEuc2Prod z₀).1) - c.1‖ := by
        dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact hout
      filter_upwards [hcont.eventually (Ioi_mem_nhds hval)] with z hz
      exact patchExtMap_c7_eq_of_out G e hρ hδ hsrc (b n)
        (q := (sphereLocalParam4D (w n) (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) (Or.inr (Or.inl hz.le))
    apply hnot n
    dsimp only
    rw [hpt_eq, (hev.fun_comp (chartAt Euc4 (G.framing (w n, v n)))).fderiv_eq]
    exact hG_bij (w n) (v n)
  -- Since each `(w n, v n)` has `‖(w n).1 - c.1‖ ≤ 3/2 * ρ`, split by which hemisphere occurs infinitely often!
  have hcase : ∀ (sgn : Bool),
      (∀ N, ∃ n ≥ N, (0 ≤ (w n).1 2) ↔ sgn = true) → False := by
    intro sgn hinf
    let param : Euc 2 → Euc 3 := if sgn then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
    have hparam_cd : ContDiff ℝ ∞ param := by
      dsimp only [param]; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    have hparam_mem : ∀ u, param u ∈ SphereS2 := by
      intro u; dsimp only [param]; split_ifs
      · exact sphereS2HemispherePlus_mem_sphere u
      · exact sphereS2HemisphereMinusOriented_mem_sphere u
    -- Extract a subsequence `ψ` with constant hemisphere `sgn`!
    have hex_seq : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, (0 ≤ (w (ψ k)).1 2) ↔ sgn = true := by
      have hstep : ∀ N, ∃ n ≥ N, (0 ≤ (w n).1 2) ↔ sgn = true := hinf
      let f : ℕ → ℕ := Nat.rec (hstep 0).choose (fun _ prev => (hstep (prev + 1)).choose)
      have hf_mono : StrictMono f := strictMono_nat_of_lt_succ fun k =>
        Nat.lt_of_succ_le (hstep (f k + 1)).choose_spec.1
      have hf_prop : ∀ k, (0 ≤ (w (f k)).1 2) ↔ sgn = true := fun k => by
        cases k with
        | zero => exact (hstep 0).choose_spec.2
        | succ k => exact (hstep (f k + 1)).choose_spec.2
      exact ⟨f, hf_mono, hf_prop⟩
    obtain ⟨ψ, hψ_mono, hψ_sgn⟩ := hex_seq
    obtain ⟨⟨w₀, v₀⟩, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_univ : IsCompact (univ : Set (SphereS2 × ClosedD2))).tendsto_subseq
      (fun k => mem_univ (w (ψ k), v (ψ k)))
    let idx := ψ ∘ φ
    have hidx_mono : StrictMono idx := hψ_mono.comp hφ_mono
    have hw_tend : Tendsto (fun k => w (idx k)) atTop (𝓝 w₀) := continuous_fst.continuousAt.tendsto.comp hφ_tend
    have hv_tend : Tendsto (fun k => v (idx k)) atTop (𝓝 v₀) := continuous_snd.continuousAt.tendsto.comp hφ_tend
    have hb_sub : Tendsto (fun k => b (idx k)) atTop (𝓝 0) := hb_tend.comp hidx_mono.tendsto_atTop
    have hw₀_le : ‖w₀.1 - c.1‖ ≤ 3 / 2 * ρ :=
      isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const
        |>.mem_of_tendsto hw_tend (Eventually.of_forall fun k => hmem (idx k))
    have hw₀_sgn : (sgn = true → 0 ≤ w₀.1 2) ∧ (sgn = false → w₀.1 2 ≤ 0) := by
      constructor
      · intro hs
        exact isClosed_le continuous_const ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val)
          |>.mem_of_tendsto hw_tend (Eventually.of_forall fun k => (hψ_sgn (φ k)).mpr hs)
      · intro hs
        exact isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
          |>.mem_of_tendsto hw_tend (Eventually.of_forall fun k => by
            have hn : ¬ 0 ≤ (w (idx k)).1 2 := fun h => by
              have := (hψ_sgn (φ k)).mp h; rw [hs] at this; exact Bool.false_ne_true this
            exact (not_le.mp hn).le)
    -- Compute the limit coordinate `u₀` of `sphereLocalCoord4D (w (idx k))` in the fixed chart `param`!
    let coord : SphereS2 → Euc 2 := fun a =>
      if sgn then WithLp.toLp 2 ![a.1 0 / (1 + a.1 2), a.1 1 / (1 + a.1 2)]
      else WithLp.toLp 2 ![a.1 0 / (1 - a.1 2), -(a.1 1 / (1 - a.1 2))]
    have hcoord_eq : ∀ k, sphereLocalCoord4D (w (idx k)) = coord (w (idx k)) := fun k => by
      dsimp only [coord, sphereLocalCoord4D, sphereLocalInv4D]
      cases hs : sgn
      · have hn : ¬ 0 ≤ (w (idx k)).1 2 := fun h => by
          have := (hψ_sgn (φ k)).mp h; rw [hs] at this; exact Bool.false_ne_true this
        simp [hn]
      · have hp : 0 ≤ (w (idx k)).1 2 := (hψ_sgn (φ k)).mpr hs
        simp [hp]
    have hcoord_cont : ContinuousAt coord w₀ := by
      dsimp only [coord]; cases hs : sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hd : 1 - w₀.1 2 ≠ 0 := by linarith [hw₀_sgn.2 hs]
        have hpi : ContinuousAt (fun a : SphereS2 => ![a.1 0 / (1 - a.1 2), -(a.1 1 / (1 - a.1 2))]) w₀ :=
          continuousAt_pi.mpr fun i => by
            fin_cases i
            · exact ((PiLp.continuous_apply 2 _ (0 : Fin 3)).comp continuous_subtype_val).continuousAt.div
                (continuousAt_const.sub ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val).continuousAt) hd
            · exact (((PiLp.continuous_apply 2 _ (1 : Fin 3)).comp continuous_subtype_val).continuousAt.div
                (continuousAt_const.sub ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val).continuousAt) hd).neg
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp hpi
      · simp only [↓reduceIte]
        have hd : 1 + w₀.1 2 ≠ 0 := by linarith [hw₀_sgn.1 hs]
        have hpi : ContinuousAt (fun a : SphereS2 => ![a.1 0 / (1 + a.1 2), a.1 1 / (1 + a.1 2)]) w₀ :=
          continuousAt_pi.mpr fun i => by
            fin_cases i
            · exact ((PiLp.continuous_apply 2 _ (0 : Fin 3)).comp continuous_subtype_val).continuousAt.div
                (continuousAt_const.add ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val).continuousAt) hd
            · exact ((PiLp.continuous_apply 2 _ (1 : Fin 3)).comp continuous_subtype_val).continuousAt.div
                (continuousAt_const.add ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val).continuousAt) hd
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp hpi
    let z₀ : Euc4 := euc2ProdToEuc4 (coord w₀, v₀.1)
    let zk : ℕ → Euc4 := fun k => euc2ProdToEuc4 (sphereLocalCoord4D (w (idx k)), (v (idx k)).1)
    have hzk_tend : Tendsto zk atTop (𝓝 z₀) := by
      have h1 : Tendsto (fun k => sphereLocalCoord4D (w (idx k))) atTop (𝓝 (coord w₀)) :=
        (hcoord_cont.tendsto.comp hw_tend).congr fun k => (hcoord_eq k).symm
      have h2 : Tendsto (fun k => (v (idx k)).1) atTop (𝓝 v₀.1) :=
        continuous_subtype_val.continuousAt.tendsto.comp hv_tend
      exact euc4ToEuc2ProdCLE_A6.symm.continuous.continuousAt.tendsto.comp (h1.prodMk_nhds h2)
    have hparam_w₀ : param (coord w₀) = w₀.1 := by
      have hlim1 : Tendsto (fun k => param (sphereLocalCoord4D (w (idx k)))) atTop (𝓝 (param (coord w₀))) :=
        hparam_cd.continuous.continuousAt.tendsto.comp
          ((hcoord_cont.tendsto.comp hw_tend).congr fun k => (hcoord_eq k).symm)
      have hlim2 : Tendsto (fun k => (w (idx k)).1) atTop (𝓝 w₀.1) :=
        continuous_subtype_val.continuousAt.tendsto.comp hw_tend
      have heq_k : ∀ k, param (sphereLocalCoord4D (w (idx k))) = (w (idx k)).1 := fun k => by
        have hpeq : param = sphereLocalParam4D (w (idx k)) := by
          funext u; dsimp only [param, sphereLocalParam4D]; cases hs : sgn
          · have hn : ¬ 0 ≤ (w (idx k)).1 2 := fun h => by
              have := (hψ_sgn (φ k)).mp h; rw [hs] at this; exact Bool.false_ne_true this
            simp [hn]
          · have hp : 0 ≤ (w (idx k)).1 2 := (hψ_sgn (φ k)).mpr hs
            simp [hp]
        rw [hpeq, sphereLocalParam4D_apply_coord]
      exact tendsto_nhds_unique (hlim1.congr heq_k) hlim2
    -- Define the single-chart maps `F0` and `B0` in the fixed chart `e`!
    let liftZ : Euc4 → Euc 3 × Euc 2 := fun z => (param (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    have hlift_cd : ContDiff ℝ ∞ liftZ :=
      (hparam_cd.comp (contDiff_fst.comp euc4ToEuc2ProdCLE_A6.contDiff)).prodMk
        (contDiff_snd.comp euc4ToEuc2ProdCLE_A6.contDiff)
    have hlift_dom : ∀ z, liftZ z ∈ annularSphereDomain := fun z =>
      mem_annularSphereDomain_of_sphere ⟨_, hparam_mem _⟩ _
    let U_in : Set Euc4 := liftZ ⁻¹' patchInOpen_c7 c ρ δ_rad
    have hUin_open : IsOpen U_in := (isOpen_patchInOpen_c7 c ρ δ_rad).preimage hlift_cd.continuous
    have hlift_z₀ : liftZ z₀ = (w₀.1, v₀.1) := by
      dsimp only [liftZ, z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hparam_w₀]
    have hz₀_in : z₀ ∈ U_in := by
      change liftZ z₀ ∈ patchInOpen_c7 c ρ δ_rad
      rw [hlift_z₀]
      refine ⟨(mem_annularSphereDomain_of_sphere w₀ 0).1, ?_, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm.mp w₀.2]; norm_num; exact hδ
      · rw [unitVec3_of_mem_sphere w₀.2]; linarith
      · exact (mem_closedBall_zero_iff.mp v₀.2).trans_lt (by norm_num)
    let F0 : Euc4 → Euc4 := fun z => e (G.extMap (liftZ z))
    let B0 : Euc4 → ℝ := fun z => patchWeight_c7 c ρ δ_rad (liftZ z)
    have hF0_cd : ContDiffOn ℝ ∞ F0 U_in := by
      intro z hz
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds (hsrc _ hz))).comp z
          ((G.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds (hlift_dom z))).comp z
            hlift_cd.contMDiff.contMDiffAt))).contDiffWithinAt
    have hB0_cd : ContDiffOn ℝ ∞ B0 U_in := fun z _ =>
      ((patchWeight_c7_contDiffOn c ρ δ_rad).contDiffAt
        (isOpen_annularSphereDomain.mem_nhds (hlift_dom z))).comp z hlift_cd.contDiffAt |>.contDiffWithinAt
    -- For large `k`, `zk k ∈ U_in`, so `det (fderiv F0 (zk k) + (fderiv B0 (zk k)).smulRight (b (idx k))) = 0`!
    have hdet_zero : ∀ᶠ k in atTop,
        LinearMap.det (fderiv ℝ F0 (zk k) + (fderiv ℝ B0 (zk k)).smulRight (b (idx k))).toLinearMap = 0 := by
      filter_upwards [hzk_tend.eventually (hUin_open.mem_nhds hz₀_in)] with k hzk_in
      have hpeq : param = sphereLocalParam4D (w (idx k)) := by
        funext u; dsimp only [param, sphereLocalParam4D]; cases hs : sgn
        · have hn : ¬ 0 ≤ (w (idx k)).1 2 := fun h => by
            have := (hψ_sgn (φ k)).mp h; rw [hs] at this; exact Bool.false_ne_true this
          simp [hn]
        · have hp : 0 ≤ (w (idx k)).1 2 := (hψ_sgn (φ k)).mpr hs
          simp [hp]
      let Fk : Euc4 → M := fun z => patchExtMap_c7 G e c ρ δ_rad (b (idx k)) (liftZ z)
      have hFk_eq : Fk = fun z => patchExtMap_c7 G e c ρ δ_rad (b (idx k))
          (sphereLocalParam4D (w (idx k)) (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := by
        funext z; simp [Fk, liftZ, hpeq]
      have hFk_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Fk :=
        (patchExtMap_c7_contMDiffOn G he hρ hδ hsrc htgt (hb_lt_tgt (idx k))).comp_contMDiff
          hlift_cd.contMDiff hlift_dom
      have hFk_pt : Fk (zk k) = patchExtMap_c7 G e c ρ δ_rad (b (idx k)) ((w (idx k)).1, (v (idx k)).1) := by
        rw [hFk_eq]; dsimp only [zk]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
      have hFk_src : Fk (zk k) ∈ e.source := by
        dsimp only [Fk, patchExtMap_c7]
        rw [ite_eq_left hzk_in]
        apply e.map_target
        apply htgt _ hzk_in
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hwb := patchWeight_c7_bounds c ρ δ_rad (liftZ (zk k))
        rw [abs_of_nonneg hwb.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hwb.2).trans_lt (hb_lt_tgt (idx k))
      have heFk_ev : e ∘ Fk =ᶠ[𝓝 (zk k)] fun z => F0 z + B0 z • b (idx k) := by
        filter_upwards [hUin_open.mem_nhds hzk_in] with z hz
        have hz' : liftZ z ∈ patchInOpen_c7 c ρ δ_rad := hz
        dsimp only [Function.comp_apply, Fk, patchExtMap_c7, F0, B0]
        rw [ite_eq_left hz']
        apply e.right_inv
        apply htgt _ hz
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hwb := patchWeight_c7_bounds c ρ δ_rad (liftZ z)
        rw [abs_of_nonneg hwb.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hwb.2).trans_lt (hb_lt_tgt (idx k))
      have hfd_eq : fderiv ℝ (e ∘ Fk) (zk k) = fderiv ℝ F0 (zk k) + (fderiv ℝ B0 (zk k)).smulRight (b (idx k)) := by
        rw [heFk_ev.fderiv_eq]
        have h1 := ((hF0_cd.contDiffAt (hUin_open.mem_nhds hzk_in)).differentiableAt (by simp)).hasFDerivAt
        have h2 := ((hB0_cd.contDiffAt (hUin_open.mem_nhds hzk_in)).differentiableAt (by simp)).hasFDerivAt
        exact (h1.add (h2.smul_const (b (idx k)))).fderiv
      have hnb : ¬ Function.Bijective (fderiv ℝ (e ∘ Fk) (zk k)) := by
        intro hb_e
        apply hnot (idx k)
        have h1 := (bijective_fderiv_iff_chart_c7 hFk_md.contMDiffAt he hFk_src).mpr hb_e
        rw [hFk_pt] at h1
        simpa only [hFk_eq] using h1
      rw [← hfd_eq]
      by_contra hne
      have hinj : Function.Injective (fderiv ℝ (e ∘ Fk) (zk k)) := (det_ne_zero_iff_injective _).mp hne
      exact hnb ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    -- Take the limit as `k → ∞`: `det (fderiv F0 z₀) = 0`, contradicting regularity of `G` at `(w₀, v₀)`!
    have hfdF_lim : Tendsto (fun k => fderiv ℝ F0 (zk k)) atTop (𝓝 (fderiv ℝ F0 z₀)) :=
      ((hF0_cd.continuousOn_fderiv_of_isOpen hUin_open (by simp)).continuousAt
        (hUin_open.mem_nhds hz₀_in)).tendsto.comp hzk_tend
    have hfdB_lim : Tendsto (fun k => fderiv ℝ B0 (zk k)) atTop (𝓝 (fderiv ℝ B0 z₀)) :=
      ((hB0_cd.continuousOn_fderiv_of_isOpen hUin_open (by simp)).continuousAt
        (hUin_open.mem_nhds hz₀_in)).tendsto.comp hzk_tend
    have hsmul_lim : Tendsto (fun k => (fderiv ℝ B0 (zk k)).smulRight (b (idx k))) atTop (𝓝 0) := by
      have hcont : Continuous (fun p : (Euc4 →L[ℝ] ℝ) × Euc4 => p.1.smulRight p.2) :=
        (ContinuousLinearMap.smulRightL ℝ Euc4 Euc4).continuous₂
      have h := hcont.continuousAt.tendsto.comp (hfdB_lim.prodMk_nhds hb_sub)
      simpa only [Function.comp_def, ContinuousLinearMap.smulRight_zero] using h
    have hsum_lim : Tendsto (fun k => fderiv ℝ F0 (zk k) + (fderiv ℝ B0 (zk k)).smulRight (b (idx k))) atTop
        (𝓝 (fderiv ℝ F0 z₀)) := by simpa using hfdF_lim.add hsmul_lim
    have hdet_lim : Tendsto (fun k => LinearMap.det (fderiv ℝ F0 (zk k) +
        (fderiv ℝ B0 (zk k)).smulRight (b (idx k))).toLinearMap) atTop
        (𝓝 (LinearMap.det (fderiv ℝ F0 z₀).toLinearMap)) :=
      ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp hsum_lim
    have hdet0 : LinearMap.det (fderiv ℝ F0 z₀).toLinearMap = 0 :=
      tendsto_nhds_unique hdet_lim (tendsto_const_nhds.congr' (hdet_zero.mono fun _ h => h.symm))
    -- Yet `F0 = e ∘ G.extMap ∘ liftZ` has bijective `fderiv` at `z₀` because `G` is regular at `(w₀, v₀)`!
    have hbij0 : Function.Bijective (fderiv ℝ F0 z₀) := by
      let F_raw : Euc4 → M := fun z => G.extMap (liftZ z)
      have hFraw_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_raw :=
        G.contMDiffOn_extMap.comp_contMDiff hlift_cd.contMDiff hlift_dom
      have hFraw_pt : F_raw z₀ = G.framing (w₀, v₀) := by
        dsimp only [F_raw, liftZ, z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hparam_w₀]; exact G.extMap_eq w₀ v₀
      rw [show F0 = e ∘ F_raw from rfl]
      apply (bijective_fderiv_iff_chart_c7 hFraw_md.contMDiffAt he (hsrc _ hz₀_in)).mp
      -- Compare `F_raw` at `z₀` with `annularSphereLocalFramedMap4D G w₀` at `(sphereLocalCoord4D w₀, v₀.1)`!
      by_cases hsame : (0 ≤ w₀.1 2) ↔ sgn = true
      · have hpeq : param = sphereLocalParam4D w₀ := by
          funext u; dsimp only [param, sphereLocalParam4D]; cases hs : sgn
          · have hn : ¬ 0 ≤ w₀.1 2 := fun h => by have := hsame.mp h; rw [hs] at this; exact Bool.false_ne_true this
            simp [hn]
          · simp [hsame.mpr hs]
        have hceq : coord w₀ = sphereLocalCoord4D w₀ := by
          dsimp only [coord, sphereLocalCoord4D, sphereLocalInv4D]; cases hs : sgn
          · have hn : ¬ 0 ≤ w₀.1 2 := fun h => by have := hsame.mp h; rw [hs] at this; exact Bool.false_ne_true this
            simp [hn]
          · simp [hsame.mpr hs]
        have hFeq : F_raw = annularSphereLocalFramedMap4D G w₀ := by
          funext z; simp [F_raw, liftZ, hpeq, annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
        rw [hFraw_pt, hFeq, show z₀ = euc2ProdToEuc4 (sphereLocalCoord4D w₀, v₀.1) by simp [z₀, hceq]]
        exact hG_bij w₀ v₀
      · -- Opposite hemisphere only happens at the equator `w₀.1 2 = 0`!
        have hw₀z : w₀.1 2 = 0 := by
          cases hs : sgn
          · have hle := hw₀_sgn.2 hs
            have hge : 0 ≤ w₀.1 2 := by by_contra h; exact hsame (by simp [h, hs])
            linarith
          · have hge := hw₀_sgn.1 hs
            have hnot : ¬ 0 ≤ w₀.1 2 := fun h => hsame (by simp [h, hs])
            exact (hnot hge).elim
        -- At the equator `w₀.1 2 = 0`, `sgn = false` (`sphereS2HemisphereMinusOriented`), `0 ≤ w₀.1 2` (`sphereS2HemispherePlus`)!
        have hs_false : sgn = false := by
          cases hs : sgn
          · rfl
          · exact (hsame (by simp [hw₀z, hs])).elim
        -- Transition map `T : Euc4 → Euc4` sending `(u, v) ↦ (sphereLocalInv4D w₀ (param u), v)` is a local diffeo at `z₀`!
        let τ : Euc 2 → Euc 2 := fun u => sphereLocalInv4D w₀ (param u)
        let σ : Euc 2 → Euc 2 := fun u =>
          WithLp.toLp 2 ![(sphereLocalParam4D w₀ u) 0 / (1 - (sphereLocalParam4D w₀ u) 2),
            -((sphereLocalParam4D w₀ u) 1 / (1 - (sphereLocalParam4D w₀ u) 2))]
        have hτ_pt : τ (coord w₀) = sphereLocalCoord4D w₀ := by
          dsimp [τ]; rw [hparam_w₀]; rfl
        have hτ_cd : ContDiffAt ℝ ∞ τ (coord w₀) := by
          have hd : 1 + w₀.1 2 ≠ 0 := by rw [hw₀z]; norm_num
          have h1 : ContDiffAt ℝ ∞ (sphereLocalInv4D w₀) w₀.1 := by
            have hfn : sphereLocalInv4D w₀ = fun x : Euc 3 => WithLp.toLp 2 ![x 0 / (1 + x 2), x 1 / (1 + x 2)] := by
              funext x; unfold sphereLocalInv4D; rw [ite_eq_left (by linarith : 0 ≤ w₀.1 2)]
            rw [hfn]
            have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 => ![x 0 / (1 + x 2), x 1 / (1 + x 2)]) w₀.1 :=
              contDiffAt_pi.mpr fun i => by
                fin_cases i
                · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
                    (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hd
                · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
                    (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hd
            exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp _ hpi
          exact (hparam_w₀ ▸ h1).comp _ hparam_cd.contDiffAt
        have hσ_cd : ContDiffAt ℝ ∞ σ (sphereLocalCoord4D w₀) := by
          have hd : 1 - w₀.1 2 ≠ 0 := by rw [hw₀z]; norm_num
          have h1 : ContDiffAt ℝ ∞ (fun x : Euc 3 =>
              WithLp.toLp 2 ![x 0 / (1 - x 2), -(x 1 / (1 - x 2))]) w₀.1 := by
            have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 => ![x 0 / (1 - x 2), -(x 1 / (1 - x 2))]) w₀.1 :=
              contDiffAt_pi.mpr fun i => by
                fin_cases i
                · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
                    (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hd
                · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
                    (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hd).neg
            exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp _ hpi
          exact (sphereLocalParam4D_apply_coord w₀ ▸ h1).comp _ (contDiff_sphereLocalParam4D w₀).contDiffAt
        have hopen_p : IsOpen {u : Euc 2 | 1 + (param u) 2 ≠ 0} :=
          isOpen_ne.preimage (continuous_const.add ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp hparam_cd.continuous))
        have hmem_p : coord w₀ ∈ {u : Euc 2 | 1 + (param u) 2 ≠ 0} := by
          change 1 + (param (coord w₀)) 2 ≠ 0; rw [hparam_w₀, hw₀z]; norm_num
        have hστ : σ ∘ τ =ᶠ[𝓝 (coord w₀)] id := by
          filter_upwards [hopen_p.mem_nhds hmem_p] with u hu
          have hparam_eq : sphereLocalParam4D w₀ (τ u) = param u := by
            apply sphereLocalParam4D_sphereLocalInv4D w₀ (hparam_mem u)
            rw [ite_eq_left (by linarith : 0 ≤ w₀.1 2)]; exact hu
          change WithLp.toLp 2 ![(sphereLocalParam4D w₀ (τ u)) 0 / (1 - (sphereLocalParam4D w₀ (τ u)) 2),
            -((sphereLocalParam4D w₀ (τ u)) 1 / (1 - (sphereLocalParam4D w₀ (τ u)) 2))] = u
          rw [hparam_eq]
          have hpm : param u = sphereS2HemisphereMinusOriented u := by simp [param, hs_false]
          rw [hpm]
          have hsp := sphereLocalInv4D_sphereLocalParam4D_self southPoleS2 u
          unfold sphereLocalInv4D sphereLocalParam4D at hsp
          have hns : ¬ (0 : ℝ) ≤ southPoleS2.1 2 := by norm_num [southPoleS2]
          rw [ite_eq_right hns, ite_eq_right hns] at hsp
          exact hsp
        have hτ_bij : Function.Bijective (fderiv ℝ τ (coord w₀)) := by
          have hd := ((hτ_pt ▸ hσ_cd).differentiableAt (by simp)).hasFDerivAt.comp _
            (hτ_cd.differentiableAt (by simp)).hasFDerivAt
          have h1 := hd.fderiv; rw [hστ.fderiv_eq, fderiv_id] at h1
          have hinj : Function.Injective (fderiv ℝ τ (coord w₀)) := fun a b hab => by
            have ha : fderiv ℝ σ (τ (coord w₀)) (fderiv ℝ τ (coord w₀) a) = a := by
              simpa using congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T a) h1.symm
            have hb : fderiv ℝ σ (τ (coord w₀)) (fderiv ℝ τ (coord w₀) b) = b := by
              simpa using congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T b) h1.symm
            rw [← ha, ← hb, hab]
          exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
        let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (τ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
        have hT0 : T z₀ = euc2ProdToEuc4 (sphereLocalCoord4D w₀, v₀.1) := by
          simp [T, z₀, hτ_pt]
        have hT_fd : HasFDerivAt T (euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp
            (((fderiv ℝ τ (coord w₀)).comp euc4PrjL_A6).prod euc4PrjR_A6)) z₀ := by
          have hp : euc4PrjL_A6 z₀ = coord w₀ := by
            dsimp only [z₀]; rw [euc4PrjL_A6_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
          have h1 : HasFDerivAt (fun z => τ (euc4PrjL_A6 z)) ((fderiv ℝ τ (coord w₀)).comp euc4PrjL_A6) z₀ := by
            have hτd := (hτ_cd.differentiableAt (by simp)).hasFDerivAt
            rw [← hp] at hτd
            have hc := hτd.comp z₀ euc4PrjL_A6.hasFDerivAt
            rw [hp] at hc
            exact hc
          exact euc4ToEuc2ProdCLE_A6.symm.hasFDerivAt.comp z₀ (h1.prodMk euc4PrjR_A6.hasFDerivAt)
        have hT_bij : Function.Bijective (fderiv ℝ T z₀) := by
          rw [hT_fd.fderiv]
          have hinj : Function.Injective (euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp
              (((fderiv ℝ τ (coord w₀)).comp euc4PrjL_A6).prod euc4PrjR_A6)) := fun a b hab => by
            have hh := congrArg euc4ToEuc2ProdCLE_A6 hab
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
              ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hh
            exact euc4ToEuc2ProdCLE_A6.injective (Prod.ext (hτ_bij.1 hh.1) hh.2)
          exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
        have hFev : F_raw =ᶠ[𝓝 z₀] annularSphereLocalFramedMap4D G w₀ ∘ T := by
          have hcL : ContinuousAt euc4PrjL_A6 z₀ := euc4PrjL_A6.continuous.continuousAt
          have hptL : euc4PrjL_A6 z₀ = coord w₀ := by
            dsimp only [z₀]; rw [euc4PrjL_A6_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
          filter_upwards [hcL.eventually (hptL ▸ hopen_p.mem_nhds hmem_p)] with z hz
          change G.extMap (param (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) =
            G.extMap (sphereLocalParam4D w₀ (τ (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2)
          rw [sphereLocalParam4D_sphereLocalInv4D w₀ (hparam_mem _)]
          rw [ite_eq_left (by linarith : 0 ≤ w₀.1 2)]; exact hz
        let e₀ := chartAt Euc4 (G.framing (w₀, v₀))
        have he₀ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G.framing (w₀, v₀))
        have hG_cd : ContDiffAt ℝ ∞ (e₀ ∘ annularSphereLocalFramedMap4D G w₀) (T z₀) := by
          rw [hT0]
          have hptG : annularSphereLocalFramedMap4D G w₀ (euc2ProdToEuc4 (sphereLocalCoord4D w₀, v₀.1)) =
              G.framing (w₀, v₀) := by
            dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact G.extMap_eq w₀ v₀
          exact contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt
              (e₀.open_source.mem_nhds (hptG ▸ mem_chart_source Euc4 _))).comp _
              (contMDiff_annularSphereLocalFramedMap4D G w₀).contMDiffAt)
        have hcomp_eq : e₀ ∘ (annularSphereLocalFramedMap4D G w₀ ∘ T) = (e₀ ∘ annularSphereLocalFramedMap4D G w₀) ∘ T := rfl
        rw [hFraw_pt, (hFev.fun_comp e₀).fderiv_eq, hcomp_eq,
          ((hG_cd.differentiableAt (by simp)).hasFDerivAt.comp z₀ hT_fd).fderiv, ← hT_fd.fderiv, hT0]
        exact (hG_bij w₀ v₀).comp hT_bij
    exact (det_ne_zero_iff_injective _).mpr hbij0.1 hdet0
  by_cases hpos : ∀ N, ∃ n ≥ N, 0 ≤ (w n).1 2
  · exact hcase true (fun N => by obtain ⟨n, hn, h⟩ := hpos N; exact ⟨n, hn, by simp [h]⟩)
  · push Not at hpos; obtain ⟨N₀, hN₀⟩ := hpos
    exact hcase false (fun N => ⟨max N N₀, le_max_left _ _, by
      have h := hN₀ (max N N₀) (le_max_right _ _)
      simp [not_le.mpr h]⟩)

/-- Package `patchExtMap_c7` as a genuine regular `AnnularCInfFramedSphere M ∅`! -/
private def mkPatchAnnular_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅) {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : SphereS2} {ρ δ_rad r_tgt : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ_rad)
    (hsrc : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, G.extMap q ∈ e.source)
    (htgt : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, Metric.ball (e (G.extMap q)) r_tgt ⊆ e.target)
    {b : Euc4} (hb : ‖b‖ < r_tgt)
    (hbij : ∀ (w : SphereS2) (v : ClosedD2),
      let F := fun z : Euc4 => patchExtMap_c7 G e c ρ δ_rad b
        (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
      Function.Bijective (fderiv ℝ (chartAt Euc4 (patchExtMap_c7 G e c ρ δ_rad b (w.1, v.1)) ∘ F)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) :
    AnnularCInfFramedSphere M ∅ :=
  let hsm := patchExtMap_c7_contMDiffOn G he hρ hδ hsrc htgt hb
  { framing :=
      { toFun := fun q => patchExtMap_c7 G e c ρ δ_rad b (q.1.1, q.2.1)
        continuous_toFun := by
          have hcont : Continuous (fun q : SphereS2 × ClosedD2 => (q.1.1, q.2.1)) :=
            (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
          exact hsm.continuousOn.comp_continuous hcont (fun q => mem_annularSphereDomain_of_sphere q.1 q.2.1) }
    disjoint_K := Set.disjoint_empty _
    locally_injective := annular_locally_injective_of_bijective_fderiv_c7 _ hsm hbij
    extMap := patchExtMap_c7 G e c ρ δ_rad b
    contMDiffOn_extMap := hsm
    extMap_eq := fun _ _ => rfl }

/-- Co-Lipschitz lower bound for an injective `C¹` immersion on a compact ball in `SphereS2` mapped
into a chart `e`: small `C¹` perturbations stay injective on that compact ball! -/
private lemma exists_patch_preserve_injOn_ball_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅)
    (hG_bij : ∀ (w : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G.framing (w, v)) ∘
        annularSphereLocalFramedMap4D G w) (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : SphereS2} {ρ δ_rad r_tgt : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ_rad) (hr_tgt : 0 < r_tgt)
    (hsrc : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, G.extMap q ∈ e.source)
    (htgt : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, Metric.ball (e (G.extMap q)) r_tgt ⊆ e.target)
    {K_inj : Set SphereS2} (hK_cpt : IsCompact K_inj) (hG_inj : Set.InjOn G.core K_inj) :
    ∃ η > 0, η ≤ r_tgt ∧ ∀ b : Euc4, ‖b‖ < η →
      Set.InjOn (fun w : SphereS2 => patchExtMap_c7 G e c ρ δ_rad b (w.1, 0)) K_inj := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  by_contra hno; push Not at hno
  have hex : ∀ n : ℕ, ∃ (b : Euc4), ‖b‖ < min (r_tgt / 2) (1 / ((n : ℝ) + 1)) ∧
      ∃ w₁ ∈ K_inj, ∃ w₂ ∈ K_inj,
        patchExtMap_c7 G e c ρ δ_rad b (w₁.1, 0) = patchExtMap_c7 G e c ρ δ_rad b (w₂.1, 0) ∧ w₁ ≠ w₂ := fun n => by
    have h := hno (min (r_tgt / 2) (1 / ((n : ℝ) + 1))) (lt_min (half_pos hr_tgt) (by positivity))
      ((min_le_left _ _).trans (by linarith))
    rcases h with ⟨b, hb, hninj⟩
    unfold Set.InjOn at hninj; push Not at hninj
    rcases hninj with ⟨w₁, hw₁, w₂, hw₂, hEq, hne⟩
    exact ⟨b, hb, w₁, hw₁, w₂, hw₂, hEq, hne⟩
  choose b hb_norm w₁ hw₁ w₂ hw₂ hEq hne using hex
  have hb_lt_tgt : ∀ n, ‖b n‖ < r_tgt := fun n => (hb_norm n).trans_le ((min_le_left _ _).trans (by linarith))
  have hb_tend : Tendsto b atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hb_norm n).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, φ, hφ_mono, hφ_tend⟩ := (hK_cpt.prod hK_cpt).tendsto_subseq
    (x := fun n => (w₁ n, w₂ n)) (fun n => ⟨hw₁ n, hw₂ n⟩)
  have hw₁_tend : Tendsto (fun k => w₁ (φ k)) atTop (𝓝 a₁) := continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hw₂_tend : Tendsto (fun k => w₂ (φ k)) atTop (𝓝 a₂) := continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hb_sub : Tendsto (fun k => b (φ k)) atTop (𝓝 0) := hb_tend.comp hφ_mono.tendsto_atTop
  have hlim1 : Tendsto (fun k => patchExtMap_c7 G e c ρ δ_rad (b (φ k)) ((w₁ (φ k)).1, 0)) atTop (𝓝 (G.core a₁)) := by
    have hq : Tendsto (fun k => ((w₁ (φ k)).1, (0 : Euc 2))) atTop (𝓝 (a₁.1, (0 : Euc 2))) :=
      (continuous_subtype_val.continuousAt.tendsto.comp hw₁_tend).prodMk_nhds tendsto_const_nhds
    have h := patchExtMap_c7_tendsto_zero G hρ hδ hsrc htgt hb_sub hq (mem_annularSphereDomain_of_sphere a₁ 0)
    rw [G.extMap_eq a₁ ⟨0, mem_closedBall_self zero_le_one⟩] at h; exact h
  have hlim2 : Tendsto (fun k => patchExtMap_c7 G e c ρ δ_rad (b (φ k)) ((w₂ (φ k)).1, 0)) atTop (𝓝 (G.core a₂)) := by
    have hq : Tendsto (fun k => ((w₂ (φ k)).1, (0 : Euc 2))) atTop (𝓝 (a₂.1, (0 : Euc 2))) :=
      (continuous_subtype_val.continuousAt.tendsto.comp hw₂_tend).prodMk_nhds tendsto_const_nhds
    have h := patchExtMap_c7_tendsto_zero G hρ hδ hsrc htgt hb_sub hq (mem_annularSphereDomain_of_sphere a₂ 0)
    rw [G.extMap_eq a₂ ⟨0, mem_closedBall_self zero_le_one⟩] at h; exact h
  have ha_eq : a₁ = a₂ := hG_inj ha₁ ha₂ (tendsto_nhds_unique hlim1 (hlim2.congr fun k => (hEq (φ k)).symm))
  subst ha_eq
  -- Both `w₁ (φ k)` and `w₂ (φ k)` converge to `a₁`: use the uniform derivative lower bound at `a₁`!
  let ea := chartAt Euc4 (G.core a₁)
  have hea := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G.core a₁)
  let u₀ : Euc 2 := sphereLocalCoord4D a₁
  -- Switch to chart `e` if `(a₁.1, 0) ∈ patchInOpen_c7`, or use `ea` if outside `patchInOpen_c7` (where map is `G.core`!).
  by_cases hIn : (a₁.1, (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad
  · let f₀ : Euc 2 → Euc4 := fun u => e (G.extMap (sphereLocalParam4D a₁ u, 0))
    let β₀ : Euc 2 → ℝ := fun u => patchWeight_c7 c ρ δ_rad (sphereLocalParam4D a₁ u, 0)
    let Uu : Set (Euc 2) := (fun u => (sphereLocalParam4D a₁ u, (0 : Euc 2))) ⁻¹' patchInOpen_c7 c ρ δ_rad
    have hUu_open : IsOpen Uu := (isOpen_patchInOpen_c7 c ρ δ_rad).preimage
      ((contDiff_sphereLocalParam4D a₁).continuous.prodMk continuous_const)
    have hu₀_in : u₀ ∈ Uu := by
      change (sphereLocalParam4D a₁ (sphereLocalCoord4D a₁), (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad
      rwa [sphereLocalParam4D_apply_coord]
    have hf₀_cd : ContDiffOn ℝ ∞ f₀ Uu := fun u hu =>
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds (hsrc _ hu))).comp u
          ((G.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds
            (mem_annularSphereDomain_of_sphere ⟨_, sphereLocalParam4D_mem_sphere a₁ u⟩ 0))).comp u
            ((contDiff_sphereLocalParam4D a₁).prodMk contDiff_const).contMDiff.contMDiffAt))).contDiffWithinAt
    have hβ₀_cd : ContDiffOn ℝ ∞ β₀ Uu := fun u _ => by
      have h1 : ContDiffAt ℝ ∞ (patchWeight_c7 c ρ δ_rad) (sphereLocalParam4D a₁ u, (0 : Euc 2)) :=
        (patchWeight_c7_contDiffOn c ρ δ_rad).contDiffAt (isOpen_annularSphereDomain.mem_nhds
          (mem_annularSphereDomain_of_sphere ⟨_, sphereLocalParam4D_mem_sphere a₁ u⟩ 0))
      have h2 : ContDiffAt ℝ ∞ (fun x : Euc 2 => (sphereLocalParam4D a₁ x, (0 : Euc 2))) u :=
        ((contDiff_sphereLocalParam4D a₁).prodMk contDiff_const).contDiffAt
      exact (h1.comp u h2).contDiffWithinAt
    have hf₀_inj : Function.Injective (fderiv ℝ f₀ u₀) := by
      have hG_b := (bijective_fderiv_iff_chart_c7 (contMDiff_annularSphereLocalFramedMap4D G a₁).contMDiffAt he
        (by
          have hpt : annularSphereLocalFramedMap4D G a₁ (euc2ProdToEuc4 (u₀, 0)) = G.extMap (a₁.1, 0) := by
            dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
          rw [hpt]; exact hsrc _ hIn)).mp (by
            have hpt : annularSphereLocalFramedMap4D G a₁ (euc2ProdToEuc4 (u₀, 0)) = G.framing (a₁, ⟨0, mem_closedBall_self zero_le_one⟩) := by
              dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
              exact G.extMap_eq a₁ ⟨0, mem_closedBall_self zero_le_one⟩
            rw [hpt]; exact hG_bij a₁ ⟨0, mem_closedBall_self zero_le_one⟩)
      have hcomp : f₀ = (e ∘ annularSphereLocalFramedMap4D G a₁) ∘ euc4IncL_A6 := by
        funext u
        change e (G.extMap (sphereLocalParam4D a₁ u, 0)) = e (annularSphereLocalFramedMap4D G a₁ (euc4IncL_A6 u))
        rw [euc4IncL_A6_apply]
        dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hdiff : DifferentiableAt ℝ (e ∘ annularSphereLocalFramedMap4D G a₁) (euc4IncL_A6 u₀) := by
        have hpt : annularSphereLocalFramedMap4D G a₁ (euc4IncL_A6 u₀) = G.extMap (a₁.1, 0) := by
          rw [euc4IncL_A6_apply]
          dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
        exact (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds (hpt ▸ hsrc _ hIn))).comp _
            (contMDiff_annularSphereLocalFramedMap4D G a₁).contMDiffAt)).differentiableAt (by simp)
      rw [hcomp, (hdiff.hasFDerivAt.comp u₀ euc4IncL_A6.hasFDerivAt).fderiv]
      exact hG_b.1.comp (fun x y hxy => by
        have := congrArg euc4PrjL_A6 hxy; simpa [euc4PrjL_A6, euc4IncL_A6] using this)
    -- `f₀` has a positive lower bound `c₀ > 0` on `‖fderiv f₀ u₀ v‖ ≥ c₀ * ‖v‖`, hence `‖f₀(x) - f₀(y)‖ ≥ (c₀/2) * ‖x - y‖` on a small ball!
    have hL_bound : ∃ c₀ > 0, ∀ v : Euc 2, c₀ * ‖v‖ ≤ ‖fderiv ℝ f₀ u₀ v‖ := by
      have hcpt : IsCompact (Metric.sphere (0 : Euc 2) 1) := isCompact_sphere 0 1
      have hne_s : (Metric.sphere (0 : Euc 2) 1).Nonempty :=
        ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
      obtain ⟨v₀, hv₀, hmin⟩ := hcpt.exists_isMinOn hne_s (fderiv ℝ f₀ u₀).continuous.norm.continuousOn
      have hpos : 0 < ‖fderiv ℝ f₀ u₀ v₀‖ := norm_pos_iff.mpr fun h0 => by
        have hv0 : v₀ = 0 := hf₀_inj (h0.trans (map_zero _).symm)
        have hn := mem_sphere_zero_iff_norm.mp hv₀; rw [hv0, norm_zero] at hn; norm_num at hn
      refine ⟨‖fderiv ℝ f₀ u₀ v₀‖, hpos, fun v => ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      · have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Euc 2) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
        have hm := isMinOn_iff.mp hmin _ hu
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv))] at hm
        calc ‖fderiv ℝ f₀ u₀ v₀‖ * ‖v‖ ≤ (‖v‖⁻¹ * ‖fderiv ℝ f₀ u₀ v‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right hm (norm_nonneg v)
          _ = ‖fderiv ℝ f₀ u₀ v‖ := by field_simp [norm_ne_zero_iff.mpr hv]
    obtain ⟨c₀, hc₀_pos, hc₀_bd⟩ := hL_bound
    have hfd_cont : ContinuousAt (fderiv ℝ f₀) u₀ :=
      (hf₀_cd.continuousOn_fderiv_of_isOpen hUu_open (by simp)).continuousAt (hUu_open.mem_nhds hu₀_in)
    have hβfd_cont : ContinuousAt (fderiv ℝ β₀) u₀ :=
      (hβ₀_cd.continuousOn_fderiv_of_isOpen hUu_open (by simp)).continuousAt (hUu_open.mem_nhds hu₀_in)
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hUu_open u₀ hu₀_in
    obtain ⟨r₂, hr₂, hr₂_bd⟩ := Metric.continuousAt_iff.mp hfd_cont (c₀ / 4) (by positivity)
    obtain ⟨r₃, hr₃, hr₃_bd⟩ := Metric.continuousAt_iff.mp hβfd_cont 1 one_pos
    let r := min r₁ (min r₂ r₃)
    have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
    obtain ⟨Ua, hUao, ha₁U, hUa⟩ := exists_sphereLocalInv4D_nbhd_c7 a₁ hr
    let Mβ : ℝ := ‖fderiv ℝ β₀ u₀‖ + 1
    have hMβ_pos : 0 < Mβ := by positivity
    have hev_k : ∀ᶠ k in atTop, w₁ (φ k) ∈ Ua ∧ w₂ (φ k) ∈ Ua ∧ ‖b (φ k)‖ < c₀ / (4 * Mβ) :=
      (hw₁_tend.eventually (hUao.mem_nhds ha₁U)).and
        ((hw₂_tend.eventually (hUao.mem_nhds ha₁U)).and
          ((hb_sub.eventually (Metric.ball_mem_nhds (0 : Euc4) (show (0 : ℝ) < c₀ / (4 * Mβ) by positivity))).mono fun _ h => by
            simpa [Metric.mem_ball, dist_zero_right] using h))
    obtain ⟨k, hw₁U, hw₂U, hbk⟩ := hev_k.exists
    let u₁ := sphereLocalInv4D a₁ (w₁ (φ k)).1
    let u₂ := sphereLocalInv4D a₁ (w₂ (φ k)).1
    have hu₁_ball : u₁ ∈ Metric.ball u₀ r := (hUa _ hw₁U).1
    have hu₂_ball : u₂ ∈ Metric.ball u₀ r := (hUa _ hw₂U).1
    have hu_ne : u₁ ≠ u₂ := fun h => hne (φ k) (Subtype.ext (by
      rw [← (hUa _ hw₁U).2, ← (hUa _ hw₂U).2]; exact congrArg (sphereLocalParam4D a₁) h))
    have hEq_e : f₀ u₁ + β₀ u₁ • b (φ k) = f₀ u₂ + β₀ u₂ • b (φ k) := by
      have hin1 : (sphereLocalParam4D a₁ u₁, (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad :=
        hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hu₁_ball)
      have hin2 : (sphereLocalParam4D a₁ u₂, (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad :=
        hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hu₂_ball)
      have h1 : patchExtMap_c7 G e c ρ δ_rad (b (φ k)) ((w₁ (φ k)).1, 0) = e.symm (f₀ u₁ + β₀ u₁ • b (φ k)) := by
        rw [← (hUa _ hw₁U).2]
        change patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D a₁ u₁, 0) = _
        dsimp only [patchExtMap_c7, f₀, β₀]; rw [ite_eq_left hin1]
      have h2 : patchExtMap_c7 G e c ρ δ_rad (b (φ k)) ((w₂ (φ k)).1, 0) = e.symm (f₀ u₂ + β₀ u₂ • b (φ k)) := by
        rw [← (hUa _ hw₂U).2]
        change patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D a₁ u₂, 0) = _
        dsimp only [patchExtMap_c7, f₀, β₀]; rw [ite_eq_left hin2]
      have hm1 : f₀ u₁ + β₀ u₁ • b (φ k) ∈ e.target := by
        apply htgt _ hin1
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hwb := patchWeight_c7_bounds c ρ δ_rad (sphereLocalParam4D a₁ u₁, 0)
        rw [abs_of_nonneg hwb.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hwb.2).trans_lt (hb_lt_tgt (φ k))
      have hm2 : f₀ u₂ + β₀ u₂ • b (φ k) ∈ e.target := by
        apply htgt _ hin2
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hwb := patchWeight_c7_bounds c ρ δ_rad (sphereLocalParam4D a₁ u₂, 0)
        rw [abs_of_nonneg hwb.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hwb.2).trans_lt (hb_lt_tgt (φ k))
      have hEqk := hEq (φ k)
      rw [h1, h2] at hEqk
      have := congrArg e hEqk
      rwa [e.right_inv hm1, e.right_inv hm2] at this
    -- Mean value theorem on `g(u) := (f₀ u - fderiv f₀ u₀ u) + β₀ u • b (φ k)` on convex `Metric.ball u₀ r`!
    let g : Euc 2 → Euc4 := fun u => (f₀ u - fderiv ℝ f₀ u₀ u) + β₀ u • b (φ k)
    have hg_diff : ∀ u ∈ Metric.ball u₀ r, DifferentiableAt ℝ g u := fun u hu => by
      have huU : u ∈ Uu := hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hu)
      exact (((hf₀_cd.contDiffAt (hUu_open.mem_nhds huU)).differentiableAt (by simp)).sub
        (fderiv ℝ f₀ u₀).differentiableAt).add
        (((hβ₀_cd.contDiffAt (hUu_open.mem_nhds huU)).differentiableAt (by simp)).smul_const _)
    have hg_bd : ∀ u ∈ Metric.ball u₀ r, ‖fderiv ℝ g u‖ ≤ c₀ / 2 := fun u hu => by
      have huU : u ∈ Uu := hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hu)
      have h1 := ((hf₀_cd.contDiffAt (hUu_open.mem_nhds huU)).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((hβ₀_cd.contDiffAt (hUu_open.mem_nhds huU)).differentiableAt (by simp)).hasFDerivAt
      have hfd : fderiv ℝ g u = (fderiv ℝ f₀ u - fderiv ℝ f₀ u₀) + (fderiv ℝ β₀ u).smulRight (b (φ k)) :=
        ((h1.sub (fderiv ℝ f₀ u₀).hasFDerivAt).add (h2.smul_const (b (φ k)))).fderiv
      rw [hfd]
      have hb1 : ‖fderiv ℝ f₀ u - fderiv ℝ f₀ u₀‖ < c₀ / 4 := by
        rw [← dist_eq_norm]; exact hr₂_bd ((Metric.mem_ball.mp hu).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hβu : ‖fderiv ℝ β₀ u‖ ≤ Mβ := by
        have hd : dist (fderiv ℝ β₀ u) (fderiv ℝ β₀ u₀) < 1 :=
          hr₃_bd ((Metric.mem_ball.mp hu).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        rw [dist_eq_norm] at hd
        have htri : ‖fderiv ℝ β₀ u‖ ≤ ‖fderiv ℝ β₀ u - fderiv ℝ β₀ u₀‖ + ‖fderiv ℝ β₀ u₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (fderiv ℝ β₀ u - fderiv ℝ β₀ u₀) (fderiv ℝ β₀ u₀)
        dsimp only [Mβ]; linarith
      have hb2 : ‖(fderiv ℝ β₀ u).smulRight (b (φ k))‖ ≤ c₀ / 4 := by
        have hsm : ‖(fderiv ℝ β₀ u).smulRight (b (φ k))‖ ≤ ‖fderiv ℝ β₀ u‖ * ‖b (φ k)‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => by
            rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_assoc, mul_comm ‖b (φ k)‖, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right ((fderiv ℝ β₀ u).le_opNorm v) (norm_nonneg _)
        have hbk' : ‖b (φ k)‖ < c₀ / (4 * Mβ) := by simpa [Metric.mem_ball, dist_zero_right] using hbk
        have hprod : Mβ * ‖b (φ k)‖ < c₀ / 4 := by
          have := mul_lt_mul_of_pos_left hbk' hMβ_pos
          have heq : Mβ * (c₀ / (4 * Mβ)) = c₀ / 4 := by field_simp [hMβ_pos.ne']
          linarith
        nlinarith [norm_nonneg (b (φ k)), norm_nonneg (fderiv ℝ β₀ u)]
      exact (norm_add_le _ _).trans (by linarith)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bd (convex_ball u₀ r) hu₂_ball hu₁_ball
    have hgsub : g u₁ - g u₂ = -(fderiv ℝ f₀ u₀ (u₁ - u₂)) := by
      dsimp only [g]; rw [map_sub]
      have h0 : (f₀ u₁ + β₀ u₁ • b (φ k)) - (f₀ u₂ + β₀ u₂ • b (φ k)) = 0 := sub_eq_zero.mpr hEq_e
      calc (f₀ u₁ - fderiv ℝ f₀ u₀ u₁ + β₀ u₁ • b (φ k)) - (f₀ u₂ - fderiv ℝ f₀ u₀ u₂ + β₀ u₂ • b (φ k))
          = ((f₀ u₁ + β₀ u₁ • b (φ k)) - (f₀ u₂ + β₀ u₂ • b (φ k))) - (fderiv ℝ f₀ u₀ u₁ - fderiv ℝ f₀ u₀ u₂) := by abel
        _ = -(fderiv ℝ f₀ u₀ u₁ - fderiv ℝ f₀ u₀ u₂) := by rw [h0, zero_sub]
    rw [hgsub, norm_neg] at hmv
    have hlow := hc₀_bd (u₁ - u₂)
    have hpos : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne)
    nlinarith
  · -- Outside `patchInOpen_c7`: near `a₁`, `patchExtMap_c7 = G.core`, contradicting `G.locally_injective`!
    have hout : 3 / 2 * ρ < ‖a₁.1 - c.1‖ := by
      unfold patchInOpen_c7 at hIn; simp only [mem_ofPred_eq, not_and_or, not_lt] at hIn
      rcases hIn with h0 | h1 | h2 | h3
      · exact (h0 (mem_annularSphereDomain_of_sphere a₁ 0).1).elim
      · rw [mem_sphere_zero_iff_norm.mp a₁.2] at h1; norm_num at h1; linarith
      · rw [unitVec3_of_mem_sphere a₁.2] at h2; linarith
      · norm_num at h3
    obtain ⟨Uloc, hUloc, hUloc_inj⟩ := G.locally_injective (a₁, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨r_l, hr_l, hr_lU⟩ := Metric.mem_nhds_iff.mp hUloc
    have hev : ∀ᶠ k in atTop, dist (w₁ (φ k)) a₁ < r_l ∧ dist (w₂ (φ k)) a₁ < r_l ∧
        3 / 2 * ρ < ‖(w₁ (φ k)).1 - c.1‖ ∧ 3 / 2 * ρ < ‖(w₂ (φ k)).1 - c.1‖ := by
      have h1 := hw₁_tend.eventually (Metric.ball_mem_nhds a₁ hr_l)
      have h2 := hw₂_tend.eventually (Metric.ball_mem_nhds a₁ hr_l)
      have h3 := ((continuous_subtype_val.sub continuous_const).norm.continuousAt.tendsto.comp hw₁_tend).eventually
        (Ioi_mem_nhds hout)
      have h4 := ((continuous_subtype_val.sub continuous_const).norm.continuousAt.tendsto.comp hw₂_tend).eventually
        (Ioi_mem_nhds hout)
      exact h1.and (h2.and (h3.and h4))
    obtain ⟨k, h1, h2, h3, h4⟩ := hev.exists
    have hpeq1 : patchExtMap_c7 G e c ρ δ_rad (b (φ k)) ((w₁ (φ k)).1, 0) = G.core (w₁ (φ k)) := by
      rw [patchExtMap_c7_eq_of_out G e hρ hδ hsrc (b (φ k))
        (Or.inr (Or.inl (by rw [unitVec3_of_mem_sphere (w₁ (φ k)).2]; exact h3.le)))]
      exact G.extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩
    have hpeq2 : patchExtMap_c7 G e c ρ δ_rad (b (φ k)) ((w₂ (φ k)).1, 0) = G.core (w₂ (φ k)) := by
      rw [patchExtMap_c7_eq_of_out G e hρ hδ hsrc (b (φ k))
        (Or.inr (Or.inl (by rw [unitVec3_of_mem_sphere (w₂ (φ k)).2]; exact h4.le)))]
      exact G.extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩
    have hEqG : G.framing (w₁ (φ k), ⟨0, mem_closedBall_self zero_le_one⟩) =
        G.framing (w₂ (φ k), ⟨0, mem_closedBall_self zero_le_one⟩) := hpeq1.symm.trans ((hEq (φ k)).trans hpeq2)
    have hmem1 : (w₁ (φ k), (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ Uloc :=
      hr_lU (by rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact h1)
    have hmem2 : (w₂ (φ k), (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ Uloc :=
      hr_lU (by rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact h2)
    exact hne (φ k) (congrArg Prod.fst (hUloc_inj hmem1 hmem2 hEqG))

/-- Preservation of self-transversality on `K_prev × SphereS2` under small `patchExtMap_c7` perturbations! -/
private lemma exists_patch_preserve_selfTransverse_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅)
    (hG_bij : ∀ (w : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G.framing (w, v)) ∘
        annularSphereLocalFramedMap4D G w) (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : SphereS2} {ρ δ_rad r_tgt : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ_rad) (hr_tgt : 0 < r_tgt)
    (hsrc : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, G.extMap q ∈ e.source)
    (htgt : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, Metric.ball (e (G.extMap q)) r_tgt ⊆ e.target)
    {K_prev : Set SphereS2} (hKp_cpt : IsCompact K_prev)
    (hKp_tr : ∀ w₁ ∈ K_prev, ∀ w₂ : SphereS2, w₁ ≠ w₂ →
      IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D G w₁)
        (annularSphereLocalCoreMap4D G w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂))
    {η_reg : ℝ} (hη_reg : 0 < η_reg) (hη_le : η_reg ≤ r_tgt)
    (hreg_b : ∀ b : Euc4, ‖b‖ < η_reg →
      ∀ (w : SphereS2) (v : ClosedD2),
        let F := fun z : Euc4 => patchExtMap_c7 G e c ρ δ_rad b
          (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
        Function.Bijective (fderiv ℝ (chartAt Euc4 (patchExtMap_c7 G e c ρ δ_rad b (w.1, v.1)) ∘ F)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) :
    ∃ (η : ℝ) (_ : 0 < η) (hη_reg_le : η ≤ η_reg), ∀ (b : Euc4) (hb : ‖b‖ < η),
      let Gb := mkPatchAnnular_c7 G he hρ hδ hsrc htgt (hb.trans_le (hη_reg_le.trans hη_le))
        (hreg_b b (hb.trans_le hη_reg_le))
      ∀ w₁ ∈ K_prev, ∀ w₂ : SphereS2, w₁ ≠ w₂ →
        IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D Gb w₁)
          (annularSphereLocalCoreMap4D Gb w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  -- Step 1: Uniform diagonal separation `δ_sep > 0` for all sufficiently small `b` via a finite cover of `SphereS2`!
  have hloc_inj : ∀ w : SphereS2, ∃ r > 0, Set.InjOn G.core (Metric.closedBall w (2 * r)) := by
    intro w
    obtain ⟨U, hU, hUinj⟩ := G.locally_injective (w, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨r / 3, by positivity, fun a ha b hb hEq => ?_⟩
    have haU : (a, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ U := hrU (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact (Metric.mem_closedBall.mp ha).trans_lt (by linarith))
    have hbU : (b, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ U := hrU (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact (Metric.mem_closedBall.mp hb).trans_lt (by linarith))
    exact congrArg Prod.fst (hUinj haU hbU hEq)
  choose r_inj hr_pos hr_inj using hloc_inj
  obtain ⟨Fc, _, hFcov⟩ := (isCompact_univ : IsCompact (univ : Set SphereS2)).elim_nhds_subcover
    (fun w => Metric.ball w (r_inj w)) (fun w _ => Metric.ball_mem_nhds w (hr_pos w))
  have hFc_ne : Fc.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hm := hFcov (mem_univ northPoleS2); simp [hemp] at hm
  have hη_c : ∀ a : Fc, ∃ η > 0, η ≤ r_tgt ∧ ∀ b : Euc4, ‖b‖ < η →
      Set.InjOn (fun w : SphereS2 => patchExtMap_c7 G e c ρ δ_rad b (w.1, 0))
        (Metric.closedBall a.1 (2 * r_inj a.1)) := fun a =>
    exists_patch_preserve_injOn_ball_c7 G hG_bij he hρ hδ hr_tgt hsrc htgt
      Metric.isClosed_closedBall.isCompact (hr_inj a.1)
  choose η_c hηc_pos hηc_le hηc_inj using hη_c
  let η_sep : ℝ := min η_reg (Finset.univ.fold min r_tgt (fun a : Fc => η_c a))
  have hηsep_pos : 0 < η_sep := by
    refine lt_min hη_reg ?_
    have hfold : ∀ s : Finset Fc, 0 < s.fold min r_tgt (fun a : Fc => η_c a) := fun s => by
      induction s using Finset.induction with
      | empty => exact hr_tgt
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hηc_pos a) ih
    exact hfold Finset.univ
  have hηsep_c : ∀ a : Fc, η_sep ≤ η_c a := fun a => by
    have hfold : ∀ s : Finset Fc, a ∈ s → s.fold min r_tgt (fun x : Fc => η_c x) ≤ η_c a := fun s ha => by
      induction s using Finset.induction with
      | empty => exact (Finset.notMem_empty _ ha).elim
      | insert x s _ ih =>
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp ha with rfl | hmem
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hmem)
    exact (min_le_right _ _).trans (hfold Finset.univ (Finset.mem_univ a))
  let δ_sep : ℝ := Fc.inf' hFc_ne r_inj
  have hδsep_pos : 0 < δ_sep := (Finset.lt_inf'_iff hFc_ne).mpr fun a _ => hr_pos a
  have hsep_b : ∀ b : Euc4, ‖b‖ < η_sep → ∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ →
      patchExtMap_c7 G e c ρ δ_rad b (w₁.1, 0) = patchExtMap_c7 G e c ρ δ_rad b (w₂.1, 0) →
      δ_sep ≤ dist w₁ w₂ := fun b hb w₁ w₂ hne hEq => by
    by_contra hlt; push Not at hlt
    rcases mem_iUnion₂.mp (hFcov (mem_univ w₁)) with ⟨a, haF, hw₁a⟩
    have hδa : δ_sep ≤ r_inj a := Finset.inf'_le r_inj haF
    have h1 : w₁ ∈ Metric.closedBall a (2 * r_inj a) := Metric.mem_closedBall.mpr (by
      have := Metric.mem_ball.mp hw₁a; linarith [hr_pos a])
    have h2 : w₂ ∈ Metric.closedBall a (2 * r_inj a) := Metric.mem_closedBall.mpr (by
      have := Metric.mem_ball.mp hw₁a
      calc dist w₂ a ≤ dist w₂ w₁ + dist w₁ a := dist_triangle _ _ _
        _ = dist w₁ w₂ + dist w₁ a := by rw [dist_comm]
        _ ≤ 2 * r_inj a := by linarith)
    exact hne (hηc_inj ⟨a, haF⟩ b (hb.trans_le (hηsep_c ⟨a, haF⟩)) h1 h2 hEq)
  -- Step 2: Compactness contradiction on `{(w₁, w₂) ∈ K_prev × SphereS2 | δ_sep ≤ dist w₁ w₂}`!
  by_contra hno; push Not at hno
  have hex : ∀ n : ℕ, ∃ (b : Euc4) (hb : ‖b‖ < min η_sep (1 / ((n : ℝ) + 1))),
      ∃ w₁ ∈ K_prev, ∃ w₂ : SphereS2, w₁ ≠ w₂ ∧
        ¬ IsManifoldTransverseAt 4
          (annularSphereLocalCoreMap4D (mkPatchAnnular_c7 G he hρ hδ hsrc htgt
            (hb.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans hη_le))
            (hreg_b b (hb.trans_le ((min_le_left _ _).trans (min_le_left _ _))))) w₁)
          (annularSphereLocalCoreMap4D (mkPatchAnnular_c7 G he hρ hδ hsrc htgt
            (hb.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans hη_le))
            (hreg_b b (hb.trans_le ((min_le_left _ _).trans (min_le_left _ _))))) w₂)
          (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂) := fun n => by
    have h := hno (min η_sep (1 / ((n : ℝ) + 1))) (lt_min hηsep_pos (by positivity))
      ((min_le_left _ _).trans (min_le_left _ _))
    dsimp only at h; push Not at h
    rcases h with ⟨b, hb, w₁, hw₁, w₂, hne, hnt⟩
    exact ⟨b, hb, w₁, hw₁, w₂, hne, hnt⟩
  choose b hb_norm w₁ hw₁ w₂ hne hnot using hex
  have hb_sep : ∀ n, ‖b n‖ < η_sep := fun n => (hb_norm n).trans_le (min_le_left _ _)
  have hb_reg : ∀ n, ‖b n‖ < η_reg := fun n => (hb_sep n).trans_le (min_le_left _ _)
  have hb_tgt : ∀ n, ‖b n‖ < r_tgt := fun n => (hb_reg n).trans_le hη_le
  have hb_tend : Tendsto b atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hb_norm n).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  have hcol : ∀ n, patchExtMap_c7 G e c ρ δ_rad (b n) ((w₁ n).1, 0) =
      patchExtMap_c7 G e c ρ δ_rad (b n) ((w₂ n).1, 0) := fun n => by
    by_contra hneq; apply hnot n; intro heq
    have h1 : annularSphereLocalCoreMap4D (mkPatchAnnular_c7 G he hρ hδ hsrc htgt (hb_tgt n)
        (hreg_b (b n) (hb_reg n))) (w₁ n) (sphereLocalCoord4D (w₁ n)) =
        patchExtMap_c7 G e c ρ δ_rad (b n) ((w₁ n).1, 0) := by
      dsimp only [annularSphereLocalCoreMap4D, annularLocalCoreMap4D, mkPatchAnnular_c7]
      rw [sphereLocalParam4D_apply_coord]
    have h2 : annularSphereLocalCoreMap4D (mkPatchAnnular_c7 G he hρ hδ hsrc htgt (hb_tgt n)
        (hreg_b (b n) (hb_reg n))) (w₂ n) (sphereLocalCoord4D (w₂ n)) =
        patchExtMap_c7 G e c ρ δ_rad (b n) ((w₂ n).1, 0) := by
      dsimp only [annularSphereLocalCoreMap4D, annularLocalCoreMap4D, mkPatchAnnular_c7]
      rw [sphereLocalParam4D_apply_coord]
    exact (hneq (h1.symm.trans (heq.trans h2))).elim
  have hdist : ∀ n, δ_sep ≤ dist (w₁ n) (w₂ n) := fun n => hsep_b (b n) (hb_sep n) (w₁ n) (w₂ n) (hne n) (hcol n)
  obtain ⟨⟨a₁, a₂⟩, ⟨ha₁, _⟩, φ, hφ_mono, hφ_tend⟩ := (hKp_cpt.prod isCompact_univ).tendsto_subseq
    (x := fun n => (w₁ n, w₂ n)) (fun n => ⟨hw₁ n, mem_univ (w₂ n)⟩)
  have hw₁_tend : Tendsto (fun k => w₁ (φ k)) atTop (𝓝 a₁) := continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hw₂_tend : Tendsto (fun k => w₂ (φ k)) atTop (𝓝 a₂) := continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hb_sub : Tendsto (fun k => b (φ k)) atTop (𝓝 0) := hb_tend.comp hφ_mono.tendsto_atTop
  have ha_dist : δ_sep ≤ dist a₁ a₂ :=
    isClosed_le continuous_const (continuous_fst.dist continuous_snd) |>.mem_of_tendsto hφ_tend
      (Eventually.of_forall fun k => hdist (φ k))
  have ha_ne : a₁ ≠ a₂ := fun h => by rw [h, dist_self] at ha_dist; linarith
  have hlim1 : Tendsto (fun k => patchExtMap_c7 G e c ρ δ_rad (b (φ k)) ((w₁ (φ k)).1, 0)) atTop (𝓝 (G.core a₁)) := by
    have hq : Tendsto (fun k => ((w₁ (φ k)).1, (0 : Euc 2))) atTop (𝓝 (a₁.1, (0 : Euc 2))) :=
      (continuous_subtype_val.continuousAt.tendsto.comp hw₁_tend).prodMk_nhds tendsto_const_nhds
    have h := patchExtMap_c7_tendsto_zero G hρ hδ hsrc htgt hb_sub hq (mem_annularSphereDomain_of_sphere a₁ 0)
    rw [G.extMap_eq a₁ ⟨0, mem_closedBall_self zero_le_one⟩] at h; exact h
  have hlim2 : Tendsto (fun k => patchExtMap_c7 G e c ρ δ_rad (b (φ k)) ((w₂ (φ k)).1, 0)) atTop (𝓝 (G.core a₂)) := by
    have hq : Tendsto (fun k => ((w₂ (φ k)).1, (0 : Euc 2))) atTop (𝓝 (a₂.1, (0 : Euc 2))) :=
      (continuous_subtype_val.continuousAt.tendsto.comp hw₂_tend).prodMk_nhds tendsto_const_nhds
    have h := patchExtMap_c7_tendsto_zero G hρ hδ hsrc htgt hb_sub hq (mem_annularSphereDomain_of_sphere a₂ 0)
    rw [G.extMap_eq a₂ ⟨0, mem_closedBall_self zero_le_one⟩] at h; exact h
  have ha_col : G.core a₁ = G.core a₂ := tendsto_nhds_unique hlim1 (hlim2.congr fun k => (hcol (φ k)).symm)
  -- Use fixed chart `e₀ := chartAt Euc4 (G.core a₁)` and fixed sphere charts `sphereLocalParam4D a₁`, `sphereLocalParam4D a₂`!
  let e₀ := chartAt Euc4 (G.core a₁)
  have he₀ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G.core a₁)
  have htr_a : IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D G a₁) (annularSphereLocalCoreMap4D G a₂)
      (sphereLocalCoord4D a₁) (sphereLocalCoord4D a₂) := hKp_tr a₁ ha₁ a₂ ha_ne
  -- For any `a : SphereS2` with `G.core a = G.core a₁`, `e₀ ∘ patchExtMap_c7(b_k) ∘ sphereLocalParam4D a` converges in `C¹` to `e₀ ∘ annularSphereLocalCoreMap4D G a`!
  have hc1_lim (a : SphereS2) (haG : G.core a = G.core a₁) (ws : ℕ → SphereS2)
      (hws : Tendsto ws atTop (𝓝 a)) :
      ∃ U : Set SphereS2, IsOpen U ∧ a ∈ U ∧
        (∀ w ∈ U, sphereLocalParam4D a (sphereLocalInv4D a w.1) = w.1) ∧
        Tendsto (fun k => fderiv ℝ (e₀ ∘ fun u => patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D a u, 0))
            (sphereLocalInv4D a (ws k).1)) atTop
          (𝓝 (fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D G a) (sphereLocalCoord4D a))) := by
    obtain ⟨U, hUo, haU, hU⟩ := exists_sphereLocalInv4D_nbhd_c7 a one_pos
    have hu_tend : Tendsto (fun k => sphereLocalInv4D a (ws k).1) atTop (𝓝 (sphereLocalCoord4D a)) := by
      have hcont : ContinuousAt (fun x : SphereS2 => sphereLocalInv4D a x.1) a := by
        -- reuse continuity from `exists_sphereLocalInv4D_nbhd_c7` via `Metric.tendsto_nhds`
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨V, hVo, haV, hV⟩ := exists_sphereLocalInv4D_nbhd_c7 a hε
        obtain ⟨δ, hδp, hδV⟩ := Metric.isOpen_iff.mp hVo a haV
        exact ⟨δ, hδp, fun x hx => (hV x (hδV hx)).1⟩
      exact hcont.tendsto.comp hws
    refine ⟨U, hUo, haU, fun w hw => (hU w hw).2, ?_⟩
    by_cases hIn : (a.1, (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad
    · -- Inside `patchInOpen_c7`: express via `e₀ ∘ e.symm ∘ (e ∘ G + weight • b)`!
      let f_e : Euc 2 → Euc4 := fun u => e (G.extMap (sphereLocalParam4D a u, 0))
      let w_e : Euc 2 → ℝ := fun u => patchWeight_c7 c ρ δ_rad (sphereLocalParam4D a u, 0)
      let τ : Euc4 → Euc4 := e₀ ∘ e.symm
      have hG_src : G.extMap (a.1, 0) ∈ e.source := hsrc _ hIn
      have hG_e0 : G.extMap (a.1, 0) ∈ e₀.source := by
        rw [G.extMap_eq a ⟨0, mem_closedBall_self zero_le_one⟩]
        change G.core a ∈ e₀.source; rw [haG]; exact mem_chart_source Euc4 _
      let O_tgt : Set Euc4 := e.target ∩ e.symm ⁻¹' e₀.source
      have hOtgt_open : IsOpen O_tgt := e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
      have hτ_cd : ContDiffOn ℝ ∞ τ O_tgt := fun z hz =>
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds hz.2)).comp z
            ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hz.1)))).contDiffWithinAt
      let Uu : Set (Euc 2) := (fun u => (sphereLocalParam4D a u, (0 : Euc 2))) ⁻¹' patchInOpen_c7 c ρ δ_rad
      have hUu_open : IsOpen Uu := (isOpen_patchInOpen_c7 c ρ δ_rad).preimage
        ((contDiff_sphereLocalParam4D a).continuous.prodMk continuous_const)
      have hu₀_in : sphereLocalCoord4D a ∈ Uu := by
        change (sphereLocalParam4D a (sphereLocalCoord4D a), (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad
        rwa [sphereLocalParam4D_apply_coord]
      have hfe_cd : ContDiffOn ℝ ∞ f_e Uu := fun u hu =>
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds (hsrc _ hu))).comp u
            ((G.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds
              (mem_annularSphereDomain_of_sphere ⟨_, sphereLocalParam4D_mem_sphere a u⟩ 0))).comp u
              ((contDiff_sphereLocalParam4D a).prodMk contDiff_const).contMDiff.contMDiffAt))).contDiffWithinAt
      have hwe_cd : ContDiffOn ℝ ∞ w_e Uu := fun u _ => by
        have h1 : ContDiffAt ℝ ∞ (patchWeight_c7 c ρ δ_rad) (sphereLocalParam4D a u, (0 : Euc 2)) :=
          (patchWeight_c7_contDiffOn c ρ δ_rad).contDiffAt (isOpen_annularSphereDomain.mem_nhds
            (mem_annularSphereDomain_of_sphere ⟨_, sphereLocalParam4D_mem_sphere a u⟩ 0))
        have h2 : ContDiffAt ℝ ∞ (fun x : Euc 2 => (sphereLocalParam4D a x, (0 : Euc 2))) u :=
          ((contDiff_sphereLocalParam4D a).prodMk contDiff_const).contDiffAt
        exact (h1.comp u h2).contDiffWithinAt
      have hz₀_O : f_e (sphereLocalCoord4D a) ∈ O_tgt := by
        have hp : f_e (sphereLocalCoord4D a) = e (G.extMap (a.1, 0)) := by
          dsimp [f_e]; rw [sphereLocalParam4D_apply_coord]
        rw [hp]; exact ⟨e.map_source hG_src, by rwa [mem_preimage, e.left_inv hG_src]⟩
      have harg_tend : Tendsto (fun k => f_e (sphereLocalInv4D a (ws k).1) +
          w_e (sphereLocalInv4D a (ws k).1) • b (φ k)) atTop (𝓝 (f_e (sphereLocalCoord4D a))) := by
        have h1 := (hfe_cd.continuousOn.continuousAt (hUu_open.mem_nhds hu₀_in)).tendsto.comp hu_tend
        have h2 := ((hwe_cd.continuousOn.continuousAt (hUu_open.mem_nhds hu₀_in)).tendsto.comp hu_tend).smul hb_sub
        simpa using h1.add h2
      have hfd_fe : Tendsto (fun k => fderiv ℝ f_e (sphereLocalInv4D a (ws k).1)) atTop
          (𝓝 (fderiv ℝ f_e (sphereLocalCoord4D a))) :=
        ((hfe_cd.continuousOn_fderiv_of_isOpen hUu_open (by simp)).continuousAt
          (hUu_open.mem_nhds hu₀_in)).tendsto.comp hu_tend
      have hfd_we : Tendsto (fun k => fderiv ℝ w_e (sphereLocalInv4D a (ws k).1)) atTop
          (𝓝 (fderiv ℝ w_e (sphereLocalCoord4D a))) :=
        ((hwe_cd.continuousOn_fderiv_of_isOpen hUu_open (by simp)).continuousAt
          (hUu_open.mem_nhds hu₀_in)).tendsto.comp hu_tend
      have hfd_τ : Tendsto (fun k => fderiv ℝ τ (f_e (sphereLocalInv4D a (ws k).1) +
          w_e (sphereLocalInv4D a (ws k).1) • b (φ k))) atTop
          (𝓝 (fderiv ℝ τ (f_e (sphereLocalCoord4D a)))) :=
        ((hτ_cd.continuousOn_fderiv_of_isOpen hOtgt_open (by simp)).continuousAt
          (hOtgt_open.mem_nhds hz₀_O)).tendsto.comp harg_tend
      have hfd_inner : Tendsto (fun k => fderiv ℝ f_e (sphereLocalInv4D a (ws k).1) +
          (fderiv ℝ w_e (sphereLocalInv4D a (ws k).1)).smulRight (b (φ k))) atTop
          (𝓝 (fderiv ℝ f_e (sphereLocalCoord4D a))) := by
        have hsm : Tendsto (fun k => (fderiv ℝ w_e (sphereLocalInv4D a (ws k).1)).smulRight (b (φ k))) atTop (𝓝 0) := by
          have hc : Continuous (fun p : (Euc 2 →L[ℝ] ℝ) × Euc4 => p.1.smulRight p.2) :=
            (ContinuousLinearMap.smulRightL ℝ (Euc 2) Euc4).continuous₂
          have h := hc.continuousAt.tendsto.comp (hfd_we.prodMk_nhds hb_sub)
          simpa only [Function.comp_def, ContinuousLinearMap.smulRight_zero] using h
        simpa using hfd_fe.add hsm
      have hcomp_lim : Tendsto (fun k => (fderiv ℝ τ (f_e (sphereLocalInv4D a (ws k).1) +
          w_e (sphereLocalInv4D a (ws k).1) • b (φ k))).comp
          (fderiv ℝ f_e (sphereLocalInv4D a (ws k).1) +
            (fderiv ℝ w_e (sphereLocalInv4D a (ws k).1)).smulRight (b (φ k)))) atTop
          (𝓝 ((fderiv ℝ τ (f_e (sphereLocalCoord4D a))).comp (fderiv ℝ f_e (sphereLocalCoord4D a)))) :=
        (ContinuousLinearMap.compL ℝ (Euc 2) Euc4 Euc4).continuous₂.continuousAt.tendsto.comp
          (hfd_τ.prodMk_nhds hfd_inner)
      have hlim_eq : (fderiv ℝ τ (f_e (sphereLocalCoord4D a))).comp (fderiv ℝ f_e (sphereLocalCoord4D a)) =
          fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D G a) (sphereLocalCoord4D a) := by
        have hev0 : e₀ ∘ annularSphereLocalCoreMap4D G a =ᶠ[𝓝 (sphereLocalCoord4D a)] τ ∘ f_e := by
          filter_upwards [hUu_open.mem_nhds hu₀_in] with u hu
          simp only [Function.comp_apply, τ, f_e, annularSphereLocalCoreMap4D, annularLocalCoreMap4D,
            e.left_inv (hsrc _ hu)]
        rw [hev0.fderiv_eq]
        exact (((hτ_cd.contDiffAt (hOtgt_open.mem_nhds hz₀_O)).differentiableAt (by simp)).hasFDerivAt.comp _
          ((hfe_cd.contDiffAt (hUu_open.mem_nhds hu₀_in)).differentiableAt (by simp)).hasFDerivAt).fderiv.symm
      rw [hlim_eq] at hcomp_lim
      refine hcomp_lim.congr' ?_
      filter_upwards [hu_tend.eventually (hUu_open.mem_nhds hu₀_in), harg_tend.eventually (hOtgt_open.mem_nhds hz₀_O)]
        with k huk hargk
      have hevk : (e₀ ∘ fun u => patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D a u, 0)) =ᶠ[𝓝 (sphereLocalInv4D a (ws k).1)]
          τ ∘ fun u => f_e u + w_e u • b (φ k) := by
        filter_upwards [hUu_open.mem_nhds huk] with u hu
        have hu' : (sphereLocalParam4D a u, (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad := hu
        dsimp only [Function.comp_apply, patchExtMap_c7, τ, f_e, w_e]
        rw [ite_eq_left hu']
      rw [hevk.fderiv_eq]
      have hd1 := ((hfe_cd.contDiffAt (hUu_open.mem_nhds huk)).differentiableAt (by simp)).hasFDerivAt
      have hd2 := ((hwe_cd.contDiffAt (hUu_open.mem_nhds huk)).differentiableAt (by simp)).hasFDerivAt
      have hd_add : HasFDerivAt (fun u => f_e u + w_e u • b (φ k))
          (fderiv ℝ f_e (sphereLocalInv4D a (ws k).1) + (fderiv ℝ w_e (sphereLocalInv4D a (ws k).1)).smulRight (b (φ k)))
          (sphereLocalInv4D a (ws k).1) := hd1.add (hd2.smul_const (b (φ k)))
      have hd_τ := ((hτ_cd.contDiffAt (hOtgt_open.mem_nhds hargk)).differentiableAt (by simp)).hasFDerivAt
      exact (HasFDerivAt.comp (sphereLocalInv4D a (ws k).1) hd_τ hd_add).fderiv.symm
    · -- Outside `patchInOpen_c7`: locally identical to `G.extMap`!
      have hout : 3 / 2 * ρ < ‖a.1 - c.1‖ := by
        unfold patchInOpen_c7 at hIn; simp only [mem_ofPred_eq, not_and_or, not_lt] at hIn
        rcases hIn with h0 | h1 | h2 | h3
        · exact (h0 (mem_annularSphereDomain_of_sphere a 0).1).elim
        · rw [mem_sphere_zero_iff_norm.mp a.2] at h1; norm_num at h1; linarith
        · rw [unitVec3_of_mem_sphere a.2] at h2; linarith
        · norm_num at h3
      let O_out : Set (Euc 2) := {u | 3 / 2 * ρ < ‖sphereLocalParam4D a u - c.1‖} ∩
        (annularSphereLocalCoreMap4D G a) ⁻¹' e₀.source
      have hOout_open : IsOpen O_out :=
        (isOpen_lt continuous_const (((contDiff_sphereLocalParam4D a).continuous.sub continuous_const).norm)).inter
          (e₀.open_source.preimage (contMDiff_annularSphereLocalCoreMap4D G a).continuous)
      have hu₀_out : sphereLocalCoord4D a ∈ O_out := by
        refine ⟨by change 3 / 2 * ρ < ‖sphereLocalParam4D a (sphereLocalCoord4D a) - c.1‖; rw [sphereLocalParam4D_apply_coord]; exact hout, ?_⟩
        change annularSphereLocalCoreMap4D G a (sphereLocalCoord4D a) ∈ e₀.source
        rw [annularSphereLocalCoreMap4D_apply_coord, haG]; exact mem_chart_source Euc4 _
      have hcdG : ContDiffOn ℝ ∞ (e₀ ∘ annularSphereLocalCoreMap4D G a) O_out := fun u hu =>
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds hu.2)).comp u
            (contMDiff_annularSphereLocalCoreMap4D G a).contMDiffAt)).contDiffWithinAt
      have hlimG : Tendsto (fun k => fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D G a) (sphereLocalInv4D a (ws k).1)) atTop
          (𝓝 (fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D G a) (sphereLocalCoord4D a))) :=
        ((hcdG.continuousOn_fderiv_of_isOpen hOout_open (by simp)).continuousAt
          (hOout_open.mem_nhds hu₀_out)).tendsto.comp hu_tend
      refine hlimG.congr' ?_
      filter_upwards [hu_tend.eventually (hOout_open.mem_nhds hu₀_out)] with k huk
      have hev : (e₀ ∘ fun u => patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D a u, 0)) =ᶠ[𝓝 (sphereLocalInv4D a (ws k).1)]
          e₀ ∘ annularSphereLocalCoreMap4D G a := by
        filter_upwards [hOout_open.mem_nhds huk] with u hu
        have h1 := patchExtMap_c7_eq_of_out G e hρ hδ hsrc (b (φ k))
          (q := (sphereLocalParam4D a u, 0))
          (Or.inr (Or.inl (by rw [unitVec3_of_mem_sphere (sphereLocalParam4D_mem_sphere a u)]; exact hu.1.le)))
        exact congrArg e₀ h1
      exact hev.fderiv_eq.symm
  obtain ⟨U₁, hU₁o, ha₁U, hU₁p, hfd₁_lim⟩ := hc1_lim a₁ rfl (fun k => w₁ (φ k)) hw₁_tend
  obtain ⟨U₂, hU₂o, ha₂U, hU₂p, hfd₂_lim⟩ := hc1_lim a₂ ha_col.symm (fun k => w₂ (φ k)) hw₂_tend
  -- Combine `hfd₁_lim` and `hfd₂_lim` into `transverseDiffMap` and take `det`!
  let h22 : 2 + 2 = 4 := rfl
  let TD (L₁ L₂ : Euc 2 →L[ℝ] Euc4) : Euc4 →L[ℝ] Euc4 :=
    L₁.comp (projLeft h22) + L₂.comp (projRight h22)
  have hTD_cont : Continuous (fun p : (Euc 2 →L[ℝ] Euc4) × (Euc 2 →L[ℝ] Euc4) =>
      LinearMap.det (TD p.1 p.2).toLinearMap) := by
    have h1 : Continuous (fun p : (Euc 2 →L[ℝ] Euc4) × (Euc 2 →L[ℝ] Euc4) => TD p.1 p.2) :=
      ((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projLeft h22)).continuous.comp continuous_fst |>.add
        (((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projRight h22)).continuous.comp continuous_snd)
    exact ContinuousLinearMap.continuous_det.comp h1
  have hdet_zero_ev : ∀ᶠ k in atTop,
      LinearMap.det (TD
        (fderiv ℝ (e₀ ∘ fun u => patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D a₁ u, 0))
          (sphereLocalInv4D a₁ (w₁ (φ k)).1))
        (fderiv ℝ (e₀ ∘ fun u => patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D a₂ u, 0))
          (sphereLocalInv4D a₂ (w₂ (φ k)).1))).toLinearMap = 0 := by
    filter_upwards [hw₁_tend.eventually (hU₁o.mem_nhds ha₁U), hw₂_tend.eventually (hU₂o.mem_nhds ha₂U),
      hlim1.eventually (e₀.open_source.mem_nhds (mem_chart_source Euc4 _))] with k hw₁k hw₂k hsrc_k
    let Gb := mkPatchAnnular_c7 G he hρ hδ hsrc htgt (hb_tgt (φ k)) (hreg_b (b (φ k)) (hb_reg (φ k)))
    have h1 : ¬ IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D Gb a₁) (annularSphereLocalCoreMap4D Gb a₂)
        (sphereLocalInv4D a₁ (w₁ (φ k)).1) (sphereLocalInv4D a₂ (w₂ (φ k)).1) := by
      intro ht
      apply hnot (φ k)
      have ht1 := (annular_core_transverse_hemisphere_iff_c7 Gb a₁ (w₁ (φ k)) _ (hU₁p _ hw₁k) _ _).mp ht
      have ht2 := (annular_core_transverse_hemisphere_iff_c7 Gb a₂ (w₂ (φ k)) _ (hU₂p _ hw₂k) _ _).mp
        (isManifoldTransverseAt_symm_c7 ht1)
      exact isManifoldTransverseAt_symm_c7 ht2
    have hEqk : annularSphereLocalCoreMap4D Gb a₁ (sphereLocalInv4D a₁ (w₁ (φ k)).1) =
        annularSphereLocalCoreMap4D Gb a₂ (sphereLocalInv4D a₂ (w₂ (φ k)).1) := by
      change patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D a₁ (sphereLocalInv4D a₁ (w₁ (φ k)).1), 0) =
        patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D a₂ (sphereLocalInv4D a₂ (w₂ (φ k)).1), 0)
      rw [hU₁p _ hw₁k, hU₂p _ hw₂k]; exact hcol (φ k)
    have hsrc_pt : annularSphereLocalCoreMap4D Gb a₁ (sphereLocalInv4D a₁ (w₁ (φ k)).1) ∈ e₀.source := by
      change patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D a₁ (sphereLocalInv4D a₁ (w₁ (φ k)).1), 0) ∈ _
      rw [hU₁p _ hw₁k]; exact hsrc_k
    have h2 : ¬ IsTransverseAt (e₀ ∘ annularSphereLocalCoreMap4D Gb a₁)
        (e₀ ∘ annularSphereLocalCoreMap4D Gb a₂)
        (sphereLocalInv4D a₁ (w₁ (φ k)).1) (sphereLocalInv4D a₂ (w₂ (φ k)).1) :=
      mt (isManifoldTransverseAt_iff_chart_c7 (contMDiff_annularSphereLocalCoreMap4D Gb a₁).contMDiffAt
        (contMDiff_annularSphereLocalCoreMap4D Gb a₂).contMDiffAt hEqk he₀ hsrc_pt).mpr h1
    by_contra hdet_ne
    apply h2; intro _
    rw [← range_add_comp_proj h22, ← det_ne_zero_iff_range_eq_top]
    exact hdet_ne
  have hdet0 := tendsto_nhds_unique (hTD_cont.continuousAt.tendsto.comp (hfd₁_lim.prodMk_nhds hfd₂_lim))
    (tendsto_const_nhds.congr' (hdet_zero_ev.mono fun _ h => h.symm))
  have htr_top := htr_a (by
    rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact ha_col)
  have hEq_a : annularSphereLocalCoreMap4D G a₁ (sphereLocalCoord4D a₁) = G.core a₁ :=
    annularSphereLocalCoreMap4D_apply_coord G a₁
  have htr_top' : LinearMap.range (fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D G a₁) (sphereLocalCoord4D a₁)).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D G a₂) (sphereLocalCoord4D a₂)).toLinearMap = ⊤ := by
    simpa only [e₀, hEq_a] using htr_top
  rw [← range_add_comp_proj h22, ← det_ne_zero_iff_range_eq_top] at htr_top'
  exact htr_top' hdet0

/-- Preservation of external target transversality on `ClosedD2 × K_prev` under small
`patchExtMap_c7` perturbations! -/
private lemma exists_patch_preserve_extTransverse_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅)
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : SphereS2} {ρ δ_rad r_tgt : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ_rad)
    (hsrc : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, G.extMap q ∈ e.source)
    (htgt : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, Metric.ball (e (G.extMap q)) r_tgt ⊆ e.target)
    {K_prev : Set SphereS2} (hKp_cpt : IsCompact K_prev)
    {m_ext : ℕ} (target : Fin m_ext → Euc 2 → M)
    (htarget_sm : ∀ a : Fin m_ext, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (target a))
    (hKp_ext : ∀ (a : Fin m_ext) (y : Euc 2), y ∈ Metric.closedBall (0 : Euc 2) 1 → ∀ w ∈ K_prev,
      IsManifoldTransverseAt 4 (target a) (annularSphereLocalCoreMap4D G w) y (sphereLocalCoord4D w))
    {η_reg : ℝ} (hη_reg : 0 < η_reg) (hη_le : η_reg ≤ r_tgt)
    (hreg_b : ∀ b : Euc4, ‖b‖ < η_reg →
      ∀ (w : SphereS2) (v : ClosedD2),
        let F := fun z : Euc4 => patchExtMap_c7 G e c ρ δ_rad b
          (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
        Function.Bijective (fderiv ℝ (chartAt Euc4 (patchExtMap_c7 G e c ρ δ_rad b (w.1, v.1)) ∘ F)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) :
    ∃ (η : ℝ) (_ : 0 < η) (hη_reg_le : η ≤ η_reg), ∀ (b : Euc4) (hb : ‖b‖ < η),
      let Gb := mkPatchAnnular_c7 G he hρ hδ hsrc htgt (hb.trans_le (hη_reg_le.trans hη_le))
        (hreg_b b (hb.trans_le hη_reg_le))
      ∀ (a : Fin m_ext) (y : Euc 2), y ∈ Metric.closedBall (0 : Euc 2) 1 → ∀ w ∈ K_prev,
        IsManifoldTransverseAt 4 (target a) (annularSphereLocalCoreMap4D Gb w) y (sphereLocalCoord4D w) := by
  have hsingle : ∀ a : Fin m_ext, ∃ (η : ℝ) (_ : 0 < η) (hη_reg_le : η ≤ η_reg), ∀ (b : Euc4) (hb : ‖b‖ < η),
      let Gb := mkPatchAnnular_c7 G he hρ hδ hsrc htgt (hb.trans_le (hη_reg_le.trans hη_le))
        (hreg_b b (hb.trans_le hη_reg_le))
      ∀ (y : Euc 2), y ∈ Metric.closedBall (0 : Euc 2) 1 → ∀ w ∈ K_prev,
        IsManifoldTransverseAt 4 (target a) (annularSphereLocalCoreMap4D Gb w) y (sphereLocalCoord4D w) := by
    intro a
    by_contra hno; push Not at hno
    have hex : ∀ n : ℕ, ∃ (b : Euc4) (hb : ‖b‖ < min η_reg (1 / ((n : ℝ) + 1))),
        ∃ y ∈ Metric.closedBall (0 : Euc 2) 1, ∃ w ∈ K_prev,
          ¬ IsManifoldTransverseAt 4 (target a)
            (annularSphereLocalCoreMap4D (mkPatchAnnular_c7 G he hρ hδ hsrc htgt
              (hb.trans_le ((min_le_left _ _).trans hη_le)) (hreg_b b (hb.trans_le (min_le_left _ _)))) w)
            y (sphereLocalCoord4D w) := fun n => by
      have h := hno (min η_reg (1 / ((n : ℝ) + 1))) (lt_min hη_reg (by positivity)) (min_le_left _ _)
      dsimp only at h; push Not at h
      rcases h with ⟨b, hb, y, hy, w, hw, hnt⟩
      exact ⟨b, hb, y, hy, w, hw, hnt⟩
    choose b hb_norm y hy w hw hnot using hex
    have hb_reg : ∀ n, ‖b n‖ < η_reg := fun n => (hb_norm n).trans_le (min_le_left _ _)
    have hb_tgt : ∀ n, ‖b n‖ < r_tgt := fun n => (hb_reg n).trans_le hη_le
    have hb_tend : Tendsto b atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (hb_norm n).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
    have hcol : ∀ n, target a (y n) = patchExtMap_c7 G e c ρ δ_rad (b n) ((w n).1, 0) := fun n => by
      by_contra hneq; apply hnot n; intro heq
      have h2 : annularSphereLocalCoreMap4D (mkPatchAnnular_c7 G he hρ hδ hsrc htgt (hb_tgt n)
          (hreg_b (b n) (hb_reg n))) (w n) (sphereLocalCoord4D (w n)) =
          patchExtMap_c7 G e c ρ δ_rad (b n) ((w n).1, 0) := by
        dsimp only [annularSphereLocalCoreMap4D, annularLocalCoreMap4D, mkPatchAnnular_c7]
        rw [sphereLocalParam4D_apply_coord]
      exact (hneq (heq.trans h2)).elim
    obtain ⟨⟨y₀, w₀⟩, ⟨hy₀, hw₀⟩, φ, hφ_mono, hφ_tend⟩ :=
      ((isCompact_closedBall (0 : Euc 2) 1).prod hKp_cpt).tendsto_subseq
        (x := fun n => (y n, w n)) (fun n => ⟨hy n, hw n⟩)
    have hy_tend : Tendsto (fun k => y (φ k)) atTop (𝓝 y₀) := continuous_fst.continuousAt.tendsto.comp hφ_tend
    have hw_tend : Tendsto (fun k => w (φ k)) atTop (𝓝 w₀) := continuous_snd.continuousAt.tendsto.comp hφ_tend
    have hb_sub : Tendsto (fun k => b (φ k)) atTop (𝓝 0) := hb_tend.comp hφ_mono.tendsto_atTop
    have hlim1 : Tendsto (fun k => target a (y (φ k))) atTop (𝓝 (target a y₀)) :=
      (htarget_sm a).continuous.continuousAt.tendsto.comp hy_tend
    have hlim2 : Tendsto (fun k => patchExtMap_c7 G e c ρ δ_rad (b (φ k)) ((w (φ k)).1, 0)) atTop (𝓝 (G.core w₀)) := by
      have hq : Tendsto (fun k => ((w (φ k)).1, (0 : Euc 2))) atTop (𝓝 (w₀.1, (0 : Euc 2))) :=
        (continuous_subtype_val.continuousAt.tendsto.comp hw_tend).prodMk_nhds tendsto_const_nhds
      have h := patchExtMap_c7_tendsto_zero G hρ hδ hsrc htgt hb_sub hq (mem_annularSphereDomain_of_sphere w₀ 0)
      rw [G.extMap_eq w₀ ⟨0, mem_closedBall_self zero_le_one⟩] at h; exact h
    have hcol₀ : target a y₀ = G.core w₀ := tendsto_nhds_unique hlim1 (hlim2.congr fun k => (hcol (φ k)).symm)
    let e₀ := chartAt Euc4 (G.core w₀)
    have he₀ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G.core w₀)
    -- `C¹` convergence of `e₀ ∘ target a` at `y (φ k)`
    let O_t : Set (Euc 2) := (target a) ⁻¹' e₀.source
    have hOt_open : IsOpen O_t := e₀.open_source.preimage (htarget_sm a).continuous
    have hy₀_Ot : y₀ ∈ O_t := by change target a y₀ ∈ e₀.source; rw [hcol₀]; exact mem_chart_source Euc4 _
    have hcd_t : ContDiffOn ℝ ∞ (e₀ ∘ target a) O_t := fun u hu =>
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds hu)).comp u
          (htarget_sm a).contMDiffAt)).contDiffWithinAt
    have hfd_t_lim : Tendsto (fun k => fderiv ℝ (e₀ ∘ target a) (y (φ k))) atTop
        (𝓝 (fderiv ℝ (e₀ ∘ target a) y₀)) :=
      ((hcd_t.continuousOn_fderiv_of_isOpen hOt_open (by simp)).continuousAt
        (hOt_open.mem_nhds hy₀_Ot)).tendsto.comp hy_tend
    -- `C¹` convergence of `e₀ ∘ patchExtMap_c7(b (φ k)) ∘ sphereLocalParam4D w₀` at `sphereLocalInv4D w₀ (w (φ k)).1`
    obtain ⟨Uw, hUwo, hw₀U, hUw⟩ := exists_sphereLocalInv4D_nbhd_c7 w₀ one_pos
    have hu_tend : Tendsto (fun k => sphereLocalInv4D w₀ (w (φ k)).1) atTop (𝓝 (sphereLocalCoord4D w₀)) := by
      have hcont : ContinuousAt (fun x : SphereS2 => sphereLocalInv4D w₀ x.1) w₀ := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨V, hVo, hwV, hV⟩ := exists_sphereLocalInv4D_nbhd_c7 w₀ hε
        obtain ⟨δ, hδp, hδV⟩ := Metric.isOpen_iff.mp hVo w₀ hwV
        exact ⟨δ, hδp, fun x hx => (hV x (hδV hx)).1⟩
      exact hcont.tendsto.comp hw_tend
    have hfd_g_lim : Tendsto (fun k => fderiv ℝ (e₀ ∘ fun u => patchExtMap_c7 G e c ρ δ_rad (b (φ k))
          (sphereLocalParam4D w₀ u, 0)) (sphereLocalInv4D w₀ (w (φ k)).1)) atTop
        (𝓝 (fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D G w₀) (sphereLocalCoord4D w₀))) := by
      by_cases hIn : (w₀.1, (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad
      · let f_e : Euc 2 → Euc4 := fun u => e (G.extMap (sphereLocalParam4D w₀ u, 0))
        let w_e : Euc 2 → ℝ := fun u => patchWeight_c7 c ρ δ_rad (sphereLocalParam4D w₀ u, 0)
        let τ : Euc4 → Euc4 := e₀ ∘ e.symm
        have hG_src : G.extMap (w₀.1, 0) ∈ e.source := hsrc _ hIn
        have hG_e0 : G.extMap (w₀.1, 0) ∈ e₀.source := by
          rw [G.extMap_eq w₀ ⟨0, mem_closedBall_self zero_le_one⟩]; exact mem_chart_source Euc4 _
        let O_tgt : Set Euc4 := e.target ∩ e.symm ⁻¹' e₀.source
        have hOtgt_open : IsOpen O_tgt := e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
        have hτ_cd : ContDiffOn ℝ ∞ τ O_tgt := fun z hz =>
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds hz.2)).comp z
              ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hz.1)))).contDiffWithinAt
        let Uu : Set (Euc 2) := (fun u => (sphereLocalParam4D w₀ u, (0 : Euc 2))) ⁻¹' patchInOpen_c7 c ρ δ_rad
        have hUu_open : IsOpen Uu := (isOpen_patchInOpen_c7 c ρ δ_rad).preimage
          ((contDiff_sphereLocalParam4D w₀).continuous.prodMk continuous_const)
        have hu₀_in : sphereLocalCoord4D w₀ ∈ Uu := by
          change (sphereLocalParam4D w₀ (sphereLocalCoord4D w₀), (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad
          rwa [sphereLocalParam4D_apply_coord]
        have hfe_cd : ContDiffOn ℝ ∞ f_e Uu := fun u hu =>
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds (hsrc _ hu))).comp u
              ((G.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds
                (mem_annularSphereDomain_of_sphere ⟨_, sphereLocalParam4D_mem_sphere w₀ u⟩ 0))).comp u
                ((contDiff_sphereLocalParam4D w₀).prodMk contDiff_const).contMDiff.contMDiffAt))).contDiffWithinAt
        have hwe_cd : ContDiffOn ℝ ∞ w_e Uu := fun u _ => by
          have h1 : ContDiffAt ℝ ∞ (patchWeight_c7 c ρ δ_rad) (sphereLocalParam4D w₀ u, (0 : Euc 2)) :=
            (patchWeight_c7_contDiffOn c ρ δ_rad).contDiffAt (isOpen_annularSphereDomain.mem_nhds
              (mem_annularSphereDomain_of_sphere ⟨_, sphereLocalParam4D_mem_sphere w₀ u⟩ 0))
          have h2 : ContDiffAt ℝ ∞ (fun x : Euc 2 => (sphereLocalParam4D w₀ x, (0 : Euc 2))) u :=
            ((contDiff_sphereLocalParam4D w₀).prodMk contDiff_const).contDiffAt
          exact (h1.comp u h2).contDiffWithinAt
        have hz₀_O : f_e (sphereLocalCoord4D w₀) ∈ O_tgt := by
          have hp : f_e (sphereLocalCoord4D w₀) = e (G.extMap (w₀.1, 0)) := by
            dsimp [f_e]; rw [sphereLocalParam4D_apply_coord]
          rw [hp]; exact ⟨e.map_source hG_src, by rwa [mem_preimage, e.left_inv hG_src]⟩
        have harg_tend : Tendsto (fun k => f_e (sphereLocalInv4D w₀ (w (φ k)).1) +
            w_e (sphereLocalInv4D w₀ (w (φ k)).1) • b (φ k)) atTop (𝓝 (f_e (sphereLocalCoord4D w₀))) := by
          have h1 := (hfe_cd.continuousOn.continuousAt (hUu_open.mem_nhds hu₀_in)).tendsto.comp hu_tend
          have h2 := ((hwe_cd.continuousOn.continuousAt (hUu_open.mem_nhds hu₀_in)).tendsto.comp hu_tend).smul hb_sub
          simpa using h1.add h2
        have hfd_fe : Tendsto (fun k => fderiv ℝ f_e (sphereLocalInv4D w₀ (w (φ k)).1)) atTop
            (𝓝 (fderiv ℝ f_e (sphereLocalCoord4D w₀))) :=
          ((hfe_cd.continuousOn_fderiv_of_isOpen hUu_open (by simp)).continuousAt
            (hUu_open.mem_nhds hu₀_in)).tendsto.comp hu_tend
        have hfd_we : Tendsto (fun k => fderiv ℝ w_e (sphereLocalInv4D w₀ (w (φ k)).1)) atTop
            (𝓝 (fderiv ℝ w_e (sphereLocalCoord4D w₀))) :=
          ((hwe_cd.continuousOn_fderiv_of_isOpen hUu_open (by simp)).continuousAt
            (hUu_open.mem_nhds hu₀_in)).tendsto.comp hu_tend
        have hfd_τ : Tendsto (fun k => fderiv ℝ τ (f_e (sphereLocalInv4D w₀ (w (φ k)).1) +
            w_e (sphereLocalInv4D w₀ (w (φ k)).1) • b (φ k))) atTop
            (𝓝 (fderiv ℝ τ (f_e (sphereLocalCoord4D w₀)))) :=
          ((hτ_cd.continuousOn_fderiv_of_isOpen hOtgt_open (by simp)).continuousAt
            (hOtgt_open.mem_nhds hz₀_O)).tendsto.comp harg_tend
        have hfd_inner : Tendsto (fun k => fderiv ℝ f_e (sphereLocalInv4D w₀ (w (φ k)).1) +
            (fderiv ℝ w_e (sphereLocalInv4D w₀ (w (φ k)).1)).smulRight (b (φ k))) atTop
            (𝓝 (fderiv ℝ f_e (sphereLocalCoord4D w₀))) := by
          have hsm : Tendsto (fun k => (fderiv ℝ w_e (sphereLocalInv4D w₀ (w (φ k)).1)).smulRight (b (φ k))) atTop (𝓝 0) := by
            have hc : Continuous (fun p : (Euc 2 →L[ℝ] ℝ) × Euc4 => p.1.smulRight p.2) :=
              (ContinuousLinearMap.smulRightL ℝ (Euc 2) Euc4).continuous₂
            have h := hc.continuousAt.tendsto.comp (hfd_we.prodMk_nhds hb_sub)
            simpa only [Function.comp_def, ContinuousLinearMap.smulRight_zero] using h
          simpa using hfd_fe.add hsm
        have hcomp_lim : Tendsto (fun k => (fderiv ℝ τ (f_e (sphereLocalInv4D w₀ (w (φ k)).1) +
            w_e (sphereLocalInv4D w₀ (w (φ k)).1) • b (φ k))).comp
            (fderiv ℝ f_e (sphereLocalInv4D w₀ (w (φ k)).1) +
              (fderiv ℝ w_e (sphereLocalInv4D w₀ (w (φ k)).1)).smulRight (b (φ k)))) atTop
            (𝓝 ((fderiv ℝ τ (f_e (sphereLocalCoord4D w₀))).comp (fderiv ℝ f_e (sphereLocalCoord4D w₀)))) :=
          (ContinuousLinearMap.compL ℝ (Euc 2) Euc4 Euc4).continuous₂.continuousAt.tendsto.comp
            (hfd_τ.prodMk_nhds hfd_inner)
        have hlim_eq : (fderiv ℝ τ (f_e (sphereLocalCoord4D w₀))).comp (fderiv ℝ f_e (sphereLocalCoord4D w₀)) =
            fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D G w₀) (sphereLocalCoord4D w₀) := by
          have hev0 : e₀ ∘ annularSphereLocalCoreMap4D G w₀ =ᶠ[𝓝 (sphereLocalCoord4D w₀)] τ ∘ f_e := by
            filter_upwards [hUu_open.mem_nhds hu₀_in] with u hu
            simp only [Function.comp_apply, τ, f_e, annularSphereLocalCoreMap4D, annularLocalCoreMap4D,
              e.left_inv (hsrc _ hu)]
          rw [hev0.fderiv_eq]
          exact (((hτ_cd.contDiffAt (hOtgt_open.mem_nhds hz₀_O)).differentiableAt (by simp)).hasFDerivAt.comp _
            ((hfe_cd.contDiffAt (hUu_open.mem_nhds hu₀_in)).differentiableAt (by simp)).hasFDerivAt).fderiv.symm
        rw [hlim_eq] at hcomp_lim
        refine hcomp_lim.congr' ?_
        filter_upwards [hu_tend.eventually (hUu_open.mem_nhds hu₀_in), harg_tend.eventually (hOtgt_open.mem_nhds hz₀_O)]
          with k huk hargk
        have hevk : (e₀ ∘ fun u => patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D w₀ u, 0)) =ᶠ[𝓝 (sphereLocalInv4D w₀ (w (φ k)).1)]
            τ ∘ fun u => f_e u + w_e u • b (φ k) := by
          filter_upwards [hUu_open.mem_nhds huk] with u hu
          have hu' : (sphereLocalParam4D w₀ u, (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad := hu
          dsimp only [Function.comp_apply, patchExtMap_c7, τ, f_e, w_e]
          rw [ite_eq_left hu']
        rw [hevk.fderiv_eq]
        have hd1 := ((hfe_cd.contDiffAt (hUu_open.mem_nhds huk)).differentiableAt (by simp)).hasFDerivAt
        have hd2 := ((hwe_cd.contDiffAt (hUu_open.mem_nhds huk)).differentiableAt (by simp)).hasFDerivAt
        have hd_add : HasFDerivAt (fun u => f_e u + w_e u • b (φ k))
            (fderiv ℝ f_e (sphereLocalInv4D w₀ (w (φ k)).1) + (fderiv ℝ w_e (sphereLocalInv4D w₀ (w (φ k)).1)).smulRight (b (φ k)))
            (sphereLocalInv4D w₀ (w (φ k)).1) := hd1.add (hd2.smul_const (b (φ k)))
        have hd_τ := ((hτ_cd.contDiffAt (hOtgt_open.mem_nhds hargk)).differentiableAt (by simp)).hasFDerivAt
        exact (HasFDerivAt.comp (sphereLocalInv4D w₀ (w (φ k)).1) hd_τ hd_add).fderiv.symm
      · have hout : 3 / 2 * ρ < ‖w₀.1 - c.1‖ := by
          unfold patchInOpen_c7 at hIn; simp only [mem_ofPred_eq, not_and_or, not_lt] at hIn
          rcases hIn with h0 | h1 | h2 | h3
          · exact (h0 (mem_annularSphereDomain_of_sphere w₀ 0).1).elim
          · rw [mem_sphere_zero_iff_norm.mp w₀.2] at h1; norm_num at h1; linarith
          · rw [unitVec3_of_mem_sphere w₀.2] at h2; linarith
          · norm_num at h3
        let O_out : Set (Euc 2) := {u | 3 / 2 * ρ < ‖sphereLocalParam4D w₀ u - c.1‖} ∩
          (annularSphereLocalCoreMap4D G w₀) ⁻¹' e₀.source
        have hOout_open : IsOpen O_out :=
          (isOpen_lt continuous_const (((contDiff_sphereLocalParam4D w₀).continuous.sub continuous_const).norm)).inter
            (e₀.open_source.preimage (contMDiff_annularSphereLocalCoreMap4D G w₀).continuous)
        have hu₀_out : sphereLocalCoord4D w₀ ∈ O_out := by
          refine ⟨by change 3 / 2 * ρ < ‖sphereLocalParam4D w₀ (sphereLocalCoord4D w₀) - c.1‖; rw [sphereLocalParam4D_apply_coord]; exact hout, ?_⟩
          change annularSphereLocalCoreMap4D G w₀ (sphereLocalCoord4D w₀) ∈ e₀.source
          rw [annularSphereLocalCoreMap4D_apply_coord]; exact mem_chart_source Euc4 _
        have hcdG : ContDiffOn ℝ ∞ (e₀ ∘ annularSphereLocalCoreMap4D G w₀) O_out := fun u hu =>
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds hu.2)).comp u
              (contMDiff_annularSphereLocalCoreMap4D G w₀).contMDiffAt)).contDiffWithinAt
        have hlimG : Tendsto (fun k => fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D G w₀) (sphereLocalInv4D w₀ (w (φ k)).1)) atTop
            (𝓝 (fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D G w₀) (sphereLocalCoord4D w₀))) :=
          ((hcdG.continuousOn_fderiv_of_isOpen hOout_open (by simp)).continuousAt
            (hOout_open.mem_nhds hu₀_out)).tendsto.comp hu_tend
        refine hlimG.congr' ?_
        filter_upwards [hu_tend.eventually (hOout_open.mem_nhds hu₀_out)] with k huk
        have hev : (e₀ ∘ fun u => patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D w₀ u, 0)) =ᶠ[𝓝 (sphereLocalInv4D w₀ (w (φ k)).1)]
            e₀ ∘ annularSphereLocalCoreMap4D G w₀ := by
          filter_upwards [hOout_open.mem_nhds huk] with u hu
          have h1 := patchExtMap_c7_eq_of_out G e hρ hδ hsrc (b (φ k))
            (q := (sphereLocalParam4D w₀ u, 0))
            (Or.inr (Or.inl (by rw [unitVec3_of_mem_sphere (sphereLocalParam4D_mem_sphere w₀ u)]; exact hu.1.le)))
          exact congrArg e₀ h1
        exact hev.fderiv_eq.symm
    let h22 : 2 + 2 = 4 := rfl
    let TD (L₁ L₂ : Euc 2 →L[ℝ] Euc4) : Euc4 →L[ℝ] Euc4 :=
      L₁.comp (projLeft h22) + L₂.comp (projRight h22)
    have hTD_cont : Continuous (fun p : (Euc 2 →L[ℝ] Euc4) × (Euc 2 →L[ℝ] Euc4) =>
        LinearMap.det (TD p.1 p.2).toLinearMap) := by
      have h1 : Continuous (fun p : (Euc 2 →L[ℝ] Euc4) × (Euc 2 →L[ℝ] Euc4) => TD p.1 p.2) :=
        ((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projLeft h22)).continuous.comp continuous_fst |>.add
          (((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projRight h22)).continuous.comp continuous_snd)
      exact ContinuousLinearMap.continuous_det.comp h1
    have hdet_zero_ev : ∀ᶠ k in atTop,
        LinearMap.det (TD
          (fderiv ℝ (e₀ ∘ target a) (y (φ k)))
          (fderiv ℝ (e₀ ∘ fun u => patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D w₀ u, 0))
            (sphereLocalInv4D w₀ (w (φ k)).1))).toLinearMap = 0 := by
      filter_upwards [hw_tend.eventually (hUwo.mem_nhds hw₀U),
        hlim1.eventually (e₀.open_source.mem_nhds (hcol₀ ▸ mem_chart_source Euc4 _))] with k hwk hsrc_k
      let Gb := mkPatchAnnular_c7 G he hρ hδ hsrc htgt (hb_tgt (φ k)) (hreg_b (b (φ k)) (hb_reg (φ k)))
      have h1 : ¬ IsManifoldTransverseAt 4 (target a) (annularSphereLocalCoreMap4D Gb w₀)
          (y (φ k)) (sphereLocalInv4D w₀ (w (φ k)).1) := by
        intro ht
        apply hnot (φ k)
        have ht2 := (annular_core_transverse_hemisphere_iff_c7 Gb w₀ (w (φ k)) _ (hUw _ hwk).2 _ _).mp
          (isManifoldTransverseAt_symm_c7 ht)
        exact isManifoldTransverseAt_symm_c7 ht2
      have hEqk : target a (y (φ k)) = annularSphereLocalCoreMap4D Gb w₀ (sphereLocalInv4D w₀ (w (φ k)).1) := by
        change target a (y (φ k)) = patchExtMap_c7 G e c ρ δ_rad (b (φ k)) (sphereLocalParam4D w₀ (sphereLocalInv4D w₀ (w (φ k)).1), 0)
        rw [(hUw _ hwk).2]; exact hcol (φ k)
      have h2 : ¬ IsTransverseAt (e₀ ∘ target a) (e₀ ∘ annularSphereLocalCoreMap4D Gb w₀)
          (y (φ k)) (sphereLocalInv4D w₀ (w (φ k)).1) :=
        mt (isManifoldTransverseAt_iff_chart_c7 (htarget_sm a).contMDiffAt
          (contMDiff_annularSphereLocalCoreMap4D Gb w₀).contMDiffAt hEqk he₀ hsrc_k).mpr h1
      by_contra hdet_ne
      apply h2; intro _
      rw [← range_add_comp_proj h22, ← det_ne_zero_iff_range_eq_top]
      exact hdet_ne
    have hdet0 := tendsto_nhds_unique (hTD_cont.continuousAt.tendsto.comp (hfd_t_lim.prodMk_nhds hfd_g_lim))
      (tendsto_const_nhds.congr' (hdet_zero_ev.mono fun _ h => h.symm))
    have htr_top := hKp_ext a y₀ hy₀ w₀ hw₀ (by
      rw [annularSphereLocalCoreMap4D_apply_coord]; exact hcol₀)
    have htr_top' : LinearMap.range (fderiv ℝ (e₀ ∘ target a) y₀).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e₀ ∘ annularSphereLocalCoreMap4D G w₀) (sphereLocalCoord4D w₀)).toLinearMap = ⊤ := by
      simpa only [e₀, hcol₀] using htr_top
    rw [← range_add_comp_proj h22, ← det_ne_zero_iff_range_eq_top] at htr_top'
    exact htr_top' hdet0
  choose ηa hηa_pos hηa_le hηa_spec using hsingle
  let η_all : ℝ := Finset.univ.fold min η_reg ηa
  have hηall_pos : 0 < η_all := by
    have hf : ∀ s : Finset (Fin m_ext), 0 < s.fold min η_reg ηa := fun s => by
      induction s using Finset.induction with
      | empty => exact hη_reg
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hηa_pos a) ih
    exact hf Finset.univ
  have hηall_le : η_all ≤ η_reg := by
    have hf : ∀ s : Finset (Fin m_ext), s.fold min η_reg ηa ≤ η_reg := fun s => by
      induction s using Finset.induction with
      | empty => exact le_rfl
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
    exact hf Finset.univ
  have hηall_a (a : Fin m_ext) : η_all ≤ ηa a := by
    have hf : ∀ s : Finset (Fin m_ext), a ∈ s → s.fold min η_reg ηa ≤ ηa a := fun s ha => by
      induction s using Finset.induction with
      | empty => exact (Finset.notMem_empty _ ha).elim
      | insert x s _ ih =>
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp ha with rfl | hm
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hm)
    exact hf Finset.univ (Finset.mem_univ a)
  exact ⟨η_all, hηall_pos, hηall_le, fun b hb a y hy w hw =>
    hηa_spec a b (hb.trans_le (hηall_a a)) y hy w hw⟩

/-- One single-patch Sard general-position step: simultaneously achieves self-transversality on
`closedBall c ρ × SphereS2` AND transversality against all smooth external 2D charts
`target : Fin m_ext → Euc 2 → M` on `ClosedD2 × closedBall c ρ`, while preserving regularity
and previously achieved transversality on `K_prev`! -/
private lemma exists_singlePatch_generic_step_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅)
    (hG_bij : ∀ (w : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G.framing (w, v)) ∘
        annularSphereLocalFramedMap4D G w) (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : SphereS2} {ρ δ_rad r_tgt : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ_rad) (hr_tgt : 0 < r_tgt)
    (hsrc : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, G.extMap q ∈ e.source)
    (htgt : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, Metric.ball (e (G.extMap q)) r_tgt ⊆ e.target)
    (hG_inj_patch : Set.InjOn G.core (Metric.closedBall c (2 * ρ)))
    {K_prev : Set SphereS2} (hKp_cpt : IsCompact K_prev)
    (hKp_tr : ∀ w₁ ∈ K_prev, ∀ w₂ : SphereS2, w₁ ≠ w₂ →
      IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D G w₁)
        (annularSphereLocalCoreMap4D G w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂))
    {m_ext : ℕ} (target : Fin m_ext → Euc 2 → M)
    (htarget_sm : ∀ a : Fin m_ext, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (target a))
    (hKp_ext : ∀ (a : Fin m_ext) (y : Euc 2), y ∈ Metric.closedBall (0 : Euc 2) 1 → ∀ w ∈ K_prev,
      IsManifoldTransverseAt 4 (target a) (annularSphereLocalCoreMap4D G w) y (sphereLocalCoord4D w))
    {η_ext : ℝ} (hη_ext : 0 < η_ext) (hη_ext_le : η_ext ≤ r_tgt) :
    ∃ (b : Euc4) (hb : ‖b‖ < η_ext) (hbij : ∀ (w : SphereS2) (v : ClosedD2),
      let F := fun z : Euc4 => patchExtMap_c7 G e c ρ δ_rad b
        (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
      Function.Bijective (fderiv ℝ (chartAt Euc4 (patchExtMap_c7 G e c ρ δ_rad b (w.1, v.1)) ∘ F)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))),
      let Gb := mkPatchAnnular_c7 G he hρ hδ hsrc htgt (hb.trans_le hη_ext_le) hbij
      (∀ w₁ ∈ K_prev ∪ Metric.closedBall c ρ, ∀ w₂ : SphereS2, w₁ ≠ w₂ →
        IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D Gb w₁)
          (annularSphereLocalCoreMap4D Gb w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂)) ∧
      (∀ (a : Fin m_ext) (y : Euc 2), y ∈ Metric.closedBall (0 : Euc 2) 1 →
        ∀ w ∈ K_prev ∪ Metric.closedBall c ρ,
          IsManifoldTransverseAt 4 (target a) (annularSphereLocalCoreMap4D Gb w) y (sphereLocalCoord4D w)) := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨η_reg, hηreg_pos, hηreg_le, hreg_b⟩ :=
    exists_patch_regular_margin_c7 G hG_bij he hρ hδ hr_tgt hsrc htgt
  obtain ⟨η_inj, hηinj_pos, _, hinj_b⟩ :=
    exists_patch_preserve_injOn_ball_c7 G hG_bij he hρ hδ hr_tgt hsrc htgt
      Metric.isClosed_closedBall.isCompact hG_inj_patch
  obtain ⟨η_prev, hηprev_pos, hηprev_le, hprev_b⟩ :=
    exists_patch_preserve_selfTransverse_c7 G hG_bij he hρ hδ hr_tgt hsrc htgt
      hKp_cpt hKp_tr hηreg_pos hηreg_le hreg_b
  obtain ⟨η_eprev, hηeprev_pos, _, hprev_ext_b⟩ :=
    exists_patch_preserve_extTransverse_c7 G he hρ hδ hsrc htgt
      hKp_cpt target htarget_sm hKp_ext hηreg_pos hηreg_le hreg_b
  let K_in : Set SphereS2 := Metric.closedBall c ρ
  have hKin_cpt : IsCompact K_in := Metric.isClosed_closedBall.isCompact
  have hKin_in : ∀ w ∈ K_in, (w.1, (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad := fun w hw => by
    refine ⟨(mem_annularSphereDomain_of_sphere w 0).1, ?_, ?_, by norm_num⟩
    · rw [mem_sphere_zero_iff_norm.mp w.2]; norm_num; exact hδ
    · rw [unitVec3_of_mem_sphere w.2]; exact (Metric.mem_closedBall.mp hw).trans_lt (by linarith)
  have hKin_e_cont : ContinuousOn (fun w : SphereS2 => e (G.core w)) K_in := fun w hw =>
    ((e.continuousOn.continuousAt (e.open_source.mem_nhds (by
      change G.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ e.source
      rw [← G.extMap_eq w ⟨0, mem_closedBall_self zero_le_one⟩]; exact hsrc _ (hKin_in w hw)))).comp
      G.core.continuous.continuousAt).continuousWithinAt
  have hKin_e_cpt : IsCompact ((fun w : SphereS2 => e (G.core w)) '' K_in) :=
    hKin_cpt.image_of_continuousOn hKin_e_cont
  obtain ⟨η_t0, hηt0_pos, hηt0_sub⟩ := hKin_e_cpt.exists_thickening_subset_open e.open_target
    (by
      rintro _ ⟨w, hw, rfl⟩; apply e.map_source
      change G.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ e.source
      rw [← G.extMap_eq w ⟨0, mem_closedBall_self zero_le_one⟩]; exact hsrc _ (hKin_in w hw))
  let η_t := min (η_t0 / 2) 1
  have hηt_pos : 0 < η_t := lt_min (half_pos hηt0_pos) one_pos
  have hcth_sub : Metric.cthickening (η_t / 2) ((fun w : SphereS2 => e (G.core w)) '' K_in) ⊆ e.target :=
    (Metric.cthickening_subset_thickening' (by positivity) (by dsimp [η_t]; linarith [min_le_left (η_t0 / 2) 1]) _).trans hηt0_sub
  have hcth_cpt : IsCompact (Metric.cthickening (η_t / 2) ((fun w : SphereS2 => e (G.core w)) '' K_in)) :=
    hKin_e_cpt.cthickening
  let K_M_box : Set M := e.symm '' Metric.cthickening (η_t / 2) ((fun w : SphereS2 => e (G.core w)) '' K_in)
  have hM_cpt : IsCompact K_M_box :=
    hcth_cpt.image_of_continuousOn (e.continuousOn_symm.mono hcth_sub)
  have hM_src : K_M_box ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩; exact e.map_target (hcth_sub hz)
  -- Cover `K_in` (A charts)
  have hcov_in : ∀ w ∈ K_in, ∃ r > 0,
      ∀ u ∈ Metric.ball (sphereLocalCoord4D w) r, (sphereLocalParam4D w u, (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad := by
    intro w hw
    have hO : IsOpen ((fun u => (sphereLocalParam4D w u, (0 : Euc 2))) ⁻¹' patchInOpen_c7 c ρ δ_rad) :=
      (isOpen_patchInOpen_c7 c ρ δ_rad).preimage ((contDiff_sphereLocalParam4D w).continuous.prodMk continuous_const)
    have hmem : sphereLocalCoord4D w ∈ (fun u => (sphereLocalParam4D w u, (0 : Euc 2))) ⁻¹' patchInOpen_c7 c ρ δ_rad := by
      change (sphereLocalParam4D w (sphereLocalCoord4D w), (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad
      rw [sphereLocalParam4D_apply_coord]; exact hKin_in w hw
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hO _ hmem
    exact ⟨r, hr, fun u hu => hrsub hu⟩
  choose rA hrA_pos hrA_sub using fun w : K_in => hcov_in w.1 w.2
  choose UA hUAo hUAmem hUAspec using fun w : K_in => exists_sphereLocalInv4D_nbhd_c7 w.1 (hrA_pos w)
  obtain ⟨FA, hFAcov⟩ := hKin_cpt.elim_nhds_subcover' (fun w hw => UA ⟨w, hw⟩)
    (fun w hw => (hUAo ⟨w, hw⟩).mem_nhds (hUAmem ⟨w, hw⟩))
  -- Cover `K_out_M` (B_self charts)
  let K_out_M : Set SphereS2 := G.core ⁻¹' K_M_box ∩ (Metric.ball c (2 * ρ))ᶜ
  have hKout_cpt : IsCompact K_out_M :=
    ((hM_cpt.isClosed.preimage G.core.continuous).inter Metric.isOpen_ball.isClosed_compl).isCompact
  have hcov_out : ∀ w ∈ K_out_M, ∃ r > 0,
      ∀ u ∈ Metric.ball (sphereLocalCoord4D w) r, annularSphereLocalCoreMap4D G w u ∈ e.source := by
    intro w hw
    have hO : IsOpen (annularSphereLocalCoreMap4D G w ⁻¹' e.source) :=
      e.open_source.preimage (contMDiff_annularSphereLocalCoreMap4D G w).continuous
    have hmem : sphereLocalCoord4D w ∈ annularSphereLocalCoreMap4D G w ⁻¹' e.source := by
      change annularSphereLocalCoreMap4D G w (sphereLocalCoord4D w) ∈ e.source
      rw [annularSphereLocalCoreMap4D_apply_coord]; exact hM_src hw.1
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hO _ hmem
    exact ⟨r, hr, fun u hu => hrsub hu⟩
  choose rB hrB_pos hrB_sub using fun w : K_out_M => hcov_out w.1 w.2
  choose UB hUBo hUBmem hUBspec using fun w : K_out_M => exists_sphereLocalInv4D_nbhd_c7 w.1 (hrB_pos w)
  obtain ⟨FB, hFBcov⟩ := hKout_cpt.elim_nhds_subcover' (fun w hw => UB ⟨w, hw⟩)
    (fun w hw => (hUBo ⟨w, hw⟩).mem_nhds (hUBmem ⟨w, hw⟩))
  -- Cover `K_ext_hit a` for each `a : Fin m_ext` (B_ext charts)
  let K_ext_hit (a : Fin m_ext) : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1 ∩ (target a) ⁻¹' K_M_box
  have hKext_cpt (a : Fin m_ext) : IsCompact (K_ext_hit a) :=
    (isCompact_closedBall 0 1).inter_right (hM_cpt.isClosed.preimage (htarget_sm a).continuous)
  have hcov_ext : ∀ (a : Fin m_ext) (y : K_ext_hit a), ∃ r > 0,
      ∀ u ∈ Metric.ball y.1 r, target a u ∈ e.source := by
    intro a y
    have hO : IsOpen ((target a) ⁻¹' e.source) := e.open_source.preimage (htarget_sm a).continuous
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hO y.1 (hM_src y.2.2)
    exact ⟨r, hr, fun u hu => hrsub hu⟩
  choose rE hrE_pos hrE_sub using hcov_ext
  have hFE_ex : ∀ a : Fin m_ext, ∃ FE : Finset (K_ext_hit a),
      K_ext_hit a ⊆ ⋃ y ∈ FE, Metric.ball y.1 (rE a y) := fun a =>
    (hKext_cpt a).elim_nhds_subcover' (fun y hy => Metric.ball y (rE a ⟨y, hy⟩))
      (fun y hy => Metric.ball_mem_nhds y (hrE_pos a ⟨y, hy⟩))
  choose FE hFEcov using hFE_ex
  let LA := FA.toList
  let LB := FB.toList
  let LE (a : Fin m_ext) := (FE a).toList
  let IdxExt := Σ a : Fin m_ext, Fin (LE a).length
  let N_ext : ℕ := Fintype.card IdxExt
  let e_ext : IdxExt ≃ Fin N_ext := Fintype.equivFin IdxExt
  let B_tot : ℕ := LB.length + N_ext
  let U₁ (i : Fin LA.length) : Set (Euc 2) := Metric.ball (sphereLocalCoord4D (LA.get i).1) (rA (LA.get i))
  let f₁ (i : Fin LA.length) : Euc 2 → Euc4 := e ∘ annularSphereLocalCoreMap4D G (LA.get i).1
  let U₂ (j : Fin B_tot) : Set (Euc 2) :=
    if h : j.1 < LB.length then Metric.ball (sphereLocalCoord4D (LB.get ⟨j.1, h⟩).1) (rB (LB.get ⟨j.1, h⟩))
    else
      let ar := e_ext.symm ⟨j.1 - LB.length, by omega⟩
      Metric.ball ((LE ar.1).get ar.2).1 (rE ar.1 ((LE ar.1).get ar.2))
  let f₂ (j : Fin B_tot) : Euc 2 → Euc4 :=
    if h : j.1 < LB.length then e ∘ annularSphereLocalCoreMap4D G (LB.get ⟨j.1, h⟩).1
    else
      let ar := e_ext.symm ⟨j.1 - LB.length, by omega⟩
      e ∘ target ar.1
  have hU₂_open : ∀ j : Fin B_tot, IsOpen (U₂ j) := fun j => by
    dsimp only [U₂]; split_ifs <;> exact Metric.isOpen_ball
  have hf₁_diff : ∀ i, DifferentiableOn ℝ (f₁ i) (U₁ i) := fun i u hu => by
    have hsrc_u : annularSphereLocalCoreMap4D G (LA.get i).1 u ∈ e.source := hsrc _ (hrA_sub (LA.get i) u hu)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc_u)).comp u
        (contMDiff_annularSphereLocalCoreMap4D G _).contMDiffAt)).differentiableAt (by simp) |>.differentiableWithinAt
  have hf₂_diff : ∀ j, DifferentiableOn ℝ (f₂ j) (U₂ j) := fun j u hu => by
    dsimp only [f₂, U₂] at hu ⊢
    split_ifs at hu ⊢ with h
    · have hsrc_u : annularSphereLocalCoreMap4D G (LB.get ⟨j.1, h⟩).1 u ∈ e.source := hrB_sub (LB.get ⟨j.1, h⟩) u hu
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc_u)).comp u
          (contMDiff_annularSphereLocalCoreMap4D G _).contMDiffAt)).differentiableAt (by simp) |>.differentiableWithinAt
    · let ar := e_ext.symm ⟨j.1 - LB.length, by omega⟩
      have hsrc_u : target ar.1 u ∈ e.source := hrE_sub ar.1 ((LE ar.1).get ar.2) u hu
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc_u)).comp u
          (htarget_sm ar.1).contMDiffAt)).differentiableAt (by simp) |>.differentiableWithinAt
  let η_all : ℝ := min (min η_ext (min η_prev η_eprev)) (min η_inj (η_t / 2))
  have hηall_pos : 0 < η_all :=
    lt_min (lt_min hη_ext (lt_min hηprev_pos hηeprev_pos)) (lt_min hηinj_pos (half_pos hηt_pos))
  obtain ⟨b, hb_norm, hb_tr⟩ := exists_small_translation_transverse_fin (rfl : 2 + 2 = 4)
    (fun _ => Metric.isOpen_ball) hU₂_open hf₁_diff hf₂_diff hηall_pos
  have hb_ext : ‖b‖ < η_ext := hb_norm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hb_prev : ‖b‖ < η_prev := hb_norm.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hb_eprev : ‖b‖ < η_eprev := hb_norm.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hb_reg : ‖b‖ < η_reg := hb_prev.trans_le hηprev_le
  have hb_inj : ‖b‖ < η_inj := hb_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hb_t : ‖b‖ < η_t / 2 := hb_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨b, hb_ext, hreg_b b hb_reg, ?_, ?_⟩
  · -- Part 1: self-transversality on `(K_prev ∪ closedBall c ρ) × SphereS2`
    intro w₁ hw₁ w₂ hne
    rcases hw₁ with hw₁_prev | hw₁_in
    · exact hprev_b b hb_prev w₁ hw₁_prev w₂ hne
    · let Gb := mkPatchAnnular_c7 G he hρ hδ hsrc htgt (hb_ext.trans_le hη_ext_le) (hreg_b b hb_reg)
      by_cases hw₂_in : w₂ ∈ Metric.ball c (2 * ρ)
      · intro hEq
        have hEq' : patchExtMap_c7 G e c ρ δ_rad b (w₁.1, 0) = patchExtMap_c7 G e c ρ δ_rad b (w₂.1, 0) := by
          rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord] at hEq
          exact hEq
        exact (hne (hinj_b b hb_inj (Metric.closedBall_subset_closedBall (by linarith) hw₁_in)
          (Metric.ball_subset_closedBall hw₂_in) hEq')).elim
      · intro hEq
        have hEq_core : Gb.core w₁ = Gb.core w₂ := by
          simpa only [annularSphereLocalCoreMap4D_apply_coord] using hEq
        have hw₁_wt : patchWeight_c7 c ρ δ_rad (w₁.1, 0) = 1 :=
          patchWeight_c7_eq_one hρ hδ (by rw [mem_sphere_zero_iff_norm.mp w₁.2]; norm_num; linarith)
            (by rw [unitVec3_of_mem_sphere w₁.2]; exact (Metric.mem_closedBall.mp hw₁_in).trans (by linarith)) (by norm_num)
        have hGb1 : Gb.core w₁ = e.symm (e (G.core w₁) + b) := by
          change patchExtMap_c7 G e c ρ δ_rad b (w₁.1, 0) = _
          simp only [patchExtMap_c7, ite_eq_left (hKin_in w₁ hw₁_in), hw₁_wt, one_smul]
          rw [G.extMap_eq w₁ ⟨0, mem_closedBall_self zero_le_one⟩]; rfl
        have hw₂_out : 3 / 2 * ρ < ‖w₂.1 - c.1‖ := by
          have hge : 2 * ρ ≤ dist w₂ c := not_lt.mp (by simpa [Metric.mem_ball] using hw₂_in)
          change 2 * ρ ≤ ‖w₂.1 - c.1‖ at hge; linarith
        have hGb2 : Gb.core w₂ = G.core w₂ := by
          change patchExtMap_c7 G e c ρ δ_rad b (w₂.1, 0) = _
          rw [patchExtMap_c7_eq_of_out G e hρ hδ hsrc b (q := (w₂.1, 0))
            (Or.inr (Or.inl (by rw [unitVec3_of_mem_sphere w₂.2]; exact hw₂_out.le)))]
          exact G.extMap_eq w₂ ⟨0, mem_closedBall_self zero_le_one⟩
        have hw₂_Kout : w₂ ∈ K_out_M := by
          refine ⟨?_, hw₂_in⟩
          change G.core w₂ ∈ K_M_box
          rw [← hGb2, ← hEq_core, hGb1]
          refine ⟨e (G.core w₁) + b, ?_, rfl⟩
          exact Metric.thickening_subset_cthickening _ _
            (Metric.mem_thickening_iff.mpr ⟨e (G.core w₁), ⟨w₁, hw₁_in, rfl⟩,
              by rw [dist_eq_norm, add_sub_cancel_left]; exact hb_t⟩)
        rcases mem_iUnion₂.mp (hFAcov hw₁_in) with ⟨a, haFA, hw₁UA⟩
        rcases List.mem_iff_get.mp (Finset.mem_toList.mpr haFA) with ⟨i, hi⟩
        rcases mem_iUnion₂.mp (hFBcov hw₂_Kout) with ⟨a', ha'FB, hw₂UB⟩
        rcases List.mem_iff_get.mp (Finset.mem_toList.mpr ha'FB) with ⟨j₀, hj₀⟩
        let j : Fin B_tot := ⟨j₀.1, Nat.lt_of_lt_of_le j₀.2 (Nat.le_add_right _ _)⟩
        let u₁ := sphereLocalInv4D (LA.get i).1 w₁.1
        let u₂ := sphereLocalInv4D (LB.get j₀).1 w₂.1
        have hu₁_in : u₁ ∈ U₁ i := by
          dsimp only [u₁, U₁]; rw [hi]; exact (hUAspec a w₁ hw₁UA).1
        have hu₂_in : u₂ ∈ U₂ j := by
          dsimp only [U₂, u₂]; rw [dite_eq_left j₀.2]
          change sphereLocalInv4D (LB.get j₀).1 w₂.1 ∈ Metric.ball (sphereLocalCoord4D (LB.get j₀).1) (rB (LB.get j₀))
          rw [hj₀]; exact (hUBspec a' w₂ hw₂UB).1
        have hp₁ : sphereLocalParam4D (LA.get i).1 u₁ = w₁.1 := by
          dsimp only [u₁]; rw [hi]; exact (hUAspec a w₁ hw₁UA).2
        have hp₂ : sphereLocalParam4D (LB.get j₀).1 u₂ = w₂.1 := by
          dsimp only [u₂]; rw [hj₀]; exact (hUBspec a' w₂ hw₂UB).2
        have hsrc_pt : Gb.core w₁ ∈ e.source := by
          rw [hGb1]; apply e.map_target; apply hcth_sub
          exact Metric.thickening_subset_cthickening _ _
            (Metric.mem_thickening_iff.mpr ⟨e (G.core w₁), ⟨w₁, hw₁_in, rfl⟩,
              by rw [dist_eq_norm, add_sub_cancel_left]; exact hb_t⟩)
        have hev₁ : e ∘ annularSphereLocalCoreMap4D Gb (LA.get i).1 =ᶠ[𝓝 u₁] fun u => f₁ i u + b := by
          have hO₁ : IsOpen (U₁ i ∩ {u | ‖sphereLocalParam4D (LA.get i).1 u - c.1‖ < 5 / 4 * ρ}) :=
            Metric.isOpen_ball.inter (isOpen_lt (((contDiff_sphereLocalParam4D _).continuous.sub continuous_const).norm) continuous_const)
          have hm₁ : u₁ ∈ U₁ i ∩ {u | ‖sphereLocalParam4D (LA.get i).1 u - c.1‖ < 5 / 4 * ρ} :=
            ⟨hu₁_in, by change ‖sphereLocalParam4D (LA.get i).1 u₁ - c.1‖ < 5 / 4 * ρ; rw [hp₁]; exact (Metric.mem_closedBall.mp hw₁_in).trans_lt (by linarith)⟩
          filter_upwards [hO₁.mem_nhds hm₁] with u ⟨huU, hu54⟩
          have hin : (sphereLocalParam4D (LA.get i).1 u, (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad :=
            hrA_sub (LA.get i) u huU
          have hwt : patchWeight_c7 c ρ δ_rad (sphereLocalParam4D (LA.get i).1 u, 0) = 1 :=
            patchWeight_c7_eq_one hρ hδ
              (by rw [mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere _ u)]; norm_num; linarith)
              (by rw [unitVec3_of_mem_sphere (sphereLocalParam4D_mem_sphere _ u)]; exact hu54.le) (by norm_num)
          change e (patchExtMap_c7 G e c ρ δ_rad b (sphereLocalParam4D (LA.get i).1 u, 0)) =
            e (G.extMap (sphereLocalParam4D (LA.get i).1 u, 0)) + b
          simp only [patchExtMap_c7, ite_eq_left hin, hwt, one_smul]
          apply e.right_inv; apply htgt _ hin
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact hb_ext.trans_le hη_ext_le
        have hev₂ : e ∘ annularSphereLocalCoreMap4D Gb (LB.get j₀).1 =ᶠ[𝓝 u₂] f₂ j := by
          have hO₂ : IsOpen {u : Euc 2 | 3 / 2 * ρ < ‖sphereLocalParam4D (LB.get j₀).1 u - c.1‖} :=
            isOpen_lt continuous_const (((contDiff_sphereLocalParam4D _).continuous.sub continuous_const).norm)
          have hm₂ : u₂ ∈ {u : Euc 2 | 3 / 2 * ρ < ‖sphereLocalParam4D (LB.get j₀).1 u - c.1‖} := by
            change 3 / 2 * ρ < ‖sphereLocalParam4D (LB.get j₀).1 u₂ - c.1‖; rw [hp₂]; exact hw₂_out
          filter_upwards [hO₂.mem_nhds hm₂] with u hu
          have hf2j : f₂ j = e ∘ annularSphereLocalCoreMap4D G (LB.get j₀).1 := by
            dsimp only [f₂]; rw [dite_eq_left j₀.2]
          rw [hf2j]
          change e (patchExtMap_c7 G e c ρ δ_rad b (sphereLocalParam4D (LB.get j₀).1 u, 0)) =
            e (G.extMap (sphereLocalParam4D (LB.get j₀).1 u, 0))
          rw [patchExtMap_c7_eq_of_out G e hρ hδ hsrc b (q := (sphereLocalParam4D (LB.get j₀).1 u, 0))
            (Or.inr (Or.inl (by rw [unitVec3_of_mem_sphere (sphereLocalParam4D_mem_sphere _ u)]; exact hu.le)))]
        have htr_e : IsTransverseAt (e ∘ annularSphereLocalCoreMap4D Gb (LA.get i).1)
            (e ∘ annularSphereLocalCoreMap4D Gb (LB.get j₀).1) u₁ u₂ := by
          intro hEqe
          have h1 := hb_tr i j u₁ hu₁_in u₂ hu₂_in (by
            have h1e := hev₁.eq_of_nhds
            have h2e := hev₂.eq_of_nhds
            exact h1e.symm.trans (hEqe.trans h2e))
          rwa [← hev₁.fderiv_eq, ← hev₂.fderiv_eq] at h1
        have hEqij : annularSphereLocalCoreMap4D Gb (LA.get i).1 u₁ = annularSphereLocalCoreMap4D Gb (LB.get j₀).1 u₂ := by
          change Gb.extMap (sphereLocalParam4D (LA.get i).1 u₁, 0) = Gb.extMap (sphereLocalParam4D (LB.get j₀).1 u₂, 0)
          rw [hp₁, hp₂]; exact hEq_core
        have hsrc_ij : annularSphereLocalCoreMap4D Gb (LA.get i).1 u₁ ∈ e.source := by
          change Gb.extMap (sphereLocalParam4D (LA.get i).1 u₁, 0) ∈ e.source; rw [hp₁]; exact hsrc_pt
        have htr_ij : IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D Gb (LA.get i).1)
            (annularSphereLocalCoreMap4D Gb (LB.get j₀).1) u₁ u₂ :=
          (isManifoldTransverseAt_iff_chart_c7 (contMDiff_annularSphereLocalCoreMap4D Gb _).contMDiffAt
            (contMDiff_annularSphereLocalCoreMap4D Gb _).contMDiffAt hEqij he hsrc_ij).mpr htr_e
        have htr_1 := (annular_core_transverse_hemisphere_iff_c7 Gb (LA.get i).1 w₁ u₁ hp₁ _ _).mp htr_ij
        have htr_2 := (annular_core_transverse_hemisphere_iff_c7 Gb (LB.get j₀).1 w₂ u₂ hp₂ _ _).mp
          (isManifoldTransverseAt_symm_c7 htr_1)
        exact isManifoldTransverseAt_symm_c7 htr_2 hEq
  · -- Part 2: external target transversality on `ClosedD2 × (K_prev ∪ closedBall c ρ)`
    intro a y hy w₁ hw₁
    rcases hw₁ with hw₁_prev | hw₁_in
    · exact hprev_ext_b b hb_eprev a y hy w₁ hw₁_prev
    · let Gb := mkPatchAnnular_c7 G he hρ hδ hsrc htgt (hb_ext.trans_le hη_ext_le) (hreg_b b hb_reg)
      intro hEq
      have hEq_core : target a y = Gb.core w₁ := by
        simpa only [annularSphereLocalCoreMap4D_apply_coord] using hEq
      have hw₁_wt : patchWeight_c7 c ρ δ_rad (w₁.1, 0) = 1 :=
        patchWeight_c7_eq_one hρ hδ (by rw [mem_sphere_zero_iff_norm.mp w₁.2]; norm_num; linarith)
          (by rw [unitVec3_of_mem_sphere w₁.2]; exact (Metric.mem_closedBall.mp hw₁_in).trans (by linarith)) (by norm_num)
      have hGb1 : Gb.core w₁ = e.symm (e (G.core w₁) + b) := by
        change patchExtMap_c7 G e c ρ δ_rad b (w₁.1, 0) = _
        simp only [patchExtMap_c7, ite_eq_left (hKin_in w₁ hw₁_in), hw₁_wt, one_smul]
        rw [G.extMap_eq w₁ ⟨0, mem_closedBall_self zero_le_one⟩]; rfl
      have hy_Kext : y ∈ K_ext_hit a := by
        refine ⟨hy, ?_⟩
        change target a y ∈ K_M_box
        rw [hEq_core, hGb1]
        refine ⟨e (G.core w₁) + b, ?_, rfl⟩
        exact Metric.thickening_subset_cthickening _ _
          (Metric.mem_thickening_iff.mpr ⟨e (G.core w₁), ⟨w₁, hw₁_in, rfl⟩,
            by rw [dist_eq_norm, add_sub_cancel_left]; exact hb_t⟩)
      rcases mem_iUnion₂.mp (hFAcov hw₁_in) with ⟨aA, haFA, hw₁UA⟩
      rcases List.mem_iff_get.mp (Finset.mem_toList.mpr haFA) with ⟨i, hi⟩
      rcases mem_iUnion₂.mp (hFEcov a hy_Kext) with ⟨y₀, hy₀FE, hy_ball⟩
      rcases List.mem_iff_get.mp (Finset.mem_toList.mpr hy₀FE) with ⟨r, hr⟩
      let idx_ar : IdxExt := ⟨a, r⟩
      let j : Fin B_tot := ⟨LB.length + (e_ext idx_ar).1, by have := (e_ext idx_ar).2; omega⟩
      have hj_nlt : ¬ j.1 < LB.length := by dsimp only [j]; omega
      have hj_sub : (⟨j.1 - LB.length, by omega⟩ : Fin N_ext) = e_ext idx_ar := Fin.ext (by simp [j])
      have har_eq : e_ext.symm ⟨j.1 - LB.length, by omega⟩ = idx_ar := by rw [hj_sub, Equiv.symm_apply_apply]
      let u₁ := sphereLocalInv4D (LA.get i).1 w₁.1
      have hu₁_in : u₁ ∈ U₁ i := by
        dsimp only [u₁, U₁]; rw [hi]; exact (hUAspec aA w₁ hw₁UA).1
      have hp₁ : sphereLocalParam4D (LA.get i).1 u₁ = w₁.1 := by
        dsimp only [u₁]; rw [hi]; exact (hUAspec aA w₁ hw₁UA).2
      have hy_U2 : y ∈ U₂ j := by
        dsimp only [U₂]; rw [dite_eq_right hj_nlt]
        change y ∈ Metric.ball ((LE (e_ext.symm ⟨j.1 - LB.length, by omega⟩).1).get
          (e_ext.symm ⟨j.1 - LB.length, by omega⟩).2).1 _
        rw [har_eq]; change y ∈ Metric.ball ((LE a).get r).1 (rE a ((LE a).get r))
        rw [hr]; exact hy_ball
      have hf2j : f₂ j = e ∘ target a := by
        dsimp only [f₂]; rw [dite_eq_right hj_nlt]
        change e ∘ target (e_ext.symm ⟨j.1 - LB.length, by omega⟩).1 = e ∘ target a
        rw [har_eq]
      have hsrc_pt : Gb.core w₁ ∈ e.source := by
        rw [hGb1]; apply e.map_target; apply hcth_sub
        exact Metric.thickening_subset_cthickening _ _
          (Metric.mem_thickening_iff.mpr ⟨e (G.core w₁), ⟨w₁, hw₁_in, rfl⟩,
            by rw [dist_eq_norm, add_sub_cancel_left]; exact hb_t⟩)
      have hev₁ : e ∘ annularSphereLocalCoreMap4D Gb (LA.get i).1 =ᶠ[𝓝 u₁] fun u => f₁ i u + b := by
        have hO₁ : IsOpen (U₁ i ∩ {u | ‖sphereLocalParam4D (LA.get i).1 u - c.1‖ < 5 / 4 * ρ}) :=
          Metric.isOpen_ball.inter (isOpen_lt (((contDiff_sphereLocalParam4D _).continuous.sub continuous_const).norm) continuous_const)
        have hm₁ : u₁ ∈ U₁ i ∩ {u | ‖sphereLocalParam4D (LA.get i).1 u - c.1‖ < 5 / 4 * ρ} :=
          ⟨hu₁_in, by change ‖sphereLocalParam4D (LA.get i).1 u₁ - c.1‖ < 5 / 4 * ρ; rw [hp₁]; exact (Metric.mem_closedBall.mp hw₁_in).trans_lt (by linarith)⟩
        filter_upwards [hO₁.mem_nhds hm₁] with u ⟨huU, hu54⟩
        have hin : (sphereLocalParam4D (LA.get i).1 u, (0 : Euc 2)) ∈ patchInOpen_c7 c ρ δ_rad :=
          hrA_sub (LA.get i) u huU
        have hwt : patchWeight_c7 c ρ δ_rad (sphereLocalParam4D (LA.get i).1 u, 0) = 1 :=
          patchWeight_c7_eq_one hρ hδ
            (by rw [mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere _ u)]; norm_num; linarith)
            (by rw [unitVec3_of_mem_sphere (sphereLocalParam4D_mem_sphere _ u)]; exact hu54.le) (by norm_num)
        change e (patchExtMap_c7 G e c ρ δ_rad b (sphereLocalParam4D (LA.get i).1 u, 0)) =
          e (G.extMap (sphereLocalParam4D (LA.get i).1 u, 0)) + b
        simp only [patchExtMap_c7, ite_eq_left hin, hwt, one_smul]
        apply e.right_inv; apply htgt _ hin
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hb_ext.trans_le hη_ext_le
      have htr_e : IsTransverseAt (e ∘ annularSphereLocalCoreMap4D Gb (LA.get i).1) (e ∘ target a) u₁ y := by
        intro hEqe
        have h1 := hb_tr i j u₁ hu₁_in y hy_U2 (by
          have h1e := hev₁.eq_of_nhds
          rw [hf2j]
          exact h1e.symm.trans hEqe)
        rw [← hev₁.fderiv_eq, hf2j] at h1
        exact h1
      have hEqij : annularSphereLocalCoreMap4D Gb (LA.get i).1 u₁ = target a y := by
        change Gb.extMap (sphereLocalParam4D (LA.get i).1 u₁, 0) = target a y
        rw [hp₁]; exact hEq_core.symm
      have hsrc_ij : annularSphereLocalCoreMap4D Gb (LA.get i).1 u₁ ∈ e.source := by
        change Gb.extMap (sphereLocalParam4D (LA.get i).1 u₁, 0) ∈ e.source; rw [hp₁]; exact hsrc_pt
      have htr_ij : IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D Gb (LA.get i).1) (target a) u₁ y :=
        (isManifoldTransverseAt_iff_chart_c7 (contMDiff_annularSphereLocalCoreMap4D Gb _).contMDiffAt
          (htarget_sm a).contMDiffAt hEqij he hsrc_ij).mpr htr_e
      have htr_1 := (annular_core_transverse_hemisphere_iff_c7 Gb (LA.get i).1 w₁ u₁ hp₁ _ _).mp htr_ij
      exact isManifoldTransverseAt_symm_c7 htr_1 hEq

end PatchPerturb

/-! ## Section 3: Unified Relative General-Position Perturbation Theorem -/

section GenericRelSouthPole

/-- Helper: preserve an arbitrary open target condition on a compact subset of `annularSphereDomain`
under small `patchExtMap_c7` perturbations. -/
private lemma exists_patch_preserve_open_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅) {e : OpenPartialHomeomorph M Euc4}
    {c : SphereS2} {ρ δ_rad r_tgt : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ_rad) (hr_tgt : 0 < r_tgt)
    (hsrc : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, G.extMap q ∈ e.source)
    (htgt : ∀ q ∈ patchInOpen_c7 c ρ δ_rad, Metric.ball (e (G.extMap q)) r_tgt ⊆ e.target)
    {C : Set (Euc 3 × Euc 2)} (hC_cpt : IsCompact C) (hC_dom : C ⊆ annularSphereDomain)
    {O : Set M} (hO : IsOpen O) (hGO : ∀ q ∈ C, G.extMap q ∈ O) :
    ∃ η > 0, η ≤ r_tgt ∧ ∀ b : Euc4, ‖b‖ < η → ∀ q ∈ C, patchExtMap_c7 G e c ρ δ_rad b q ∈ O := by
  by_contra hno; push Not at hno
  choose b hb q hq hnot using fun n : ℕ =>
    hno (min (r_tgt / 2) (1 / ((n : ℝ) + 1))) (lt_min (half_pos hr_tgt) (by positivity))
      ((min_le_left _ _).trans (by linarith))
  have hb_tend : Tendsto b atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hb n).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨q₀, hq₀, φ, hφ_mono, hφ_tend⟩ := hC_cpt.tendsto_subseq hq
  have hlim := patchExtMap_c7_tendsto_zero G hρ hδ hsrc htgt (hb_tend.comp hφ_mono.tendsto_atTop)
    hφ_tend (hC_dom hq₀)
  obtain ⟨k, hk⟩ := (hlim.eventually (hO.mem_nhds (hGO q₀ hq₀))).exists
  exact hnot (φ k) hk

private lemma sphereLocalCoord4D_mem_closedBall_c7 (w : SphereS2) :
    sphereLocalCoord4D w ∈ Metric.closedBall (0 : Euc 2) 1 := by
  rw [mem_closedBall_zero_iff]
  have hsq_w := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq_w
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at hsq_w
  have hsq : ‖sphereLocalCoord4D w‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    dsimp only [sphereLocalCoord4D, sphereLocalInv4D]; split_ifs with hw
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hd : 0 < 1 + w.1 2 := by linarith
      rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hd)]
      nlinarith [sq_nonneg (w.1 2)]
    · push Not at hw
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
      have hd : 0 < 1 - w.1 2 := by linarith
      rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hd)]
      nlinarith [sq_nonneg (w.1 2)]
  nlinarith [norm_nonneg (sphereLocalCoord4D w)]

/-- **Main Theorem (`exists_annular_generic_rel_southPole_4d`)**:
Given a regular `AnnularCInfFramedSphere M ∅` inside open `W_open`, avoiding closed `K_cl` off
`southPoleS2`, whose `southPoleS2` is isolated from self-intersections and avoided by finitely many
external spheres `T b` and framed discs `F j` (with `F j` boundaries outside `W_open`), produces a
regular `G' : AnnularCInfFramedSphere M ∅` and `(r_sc, η_fix)` such that:
1. `G'.framing` and `G'.extMap` agree identically with `G.shiftFrame 0 r_sc` on an open neighborhood
   of `{southPoleS2} × ClosedD2`,
2. `Set.range G'.framing ⊆ W_open`,
3. `∀ w ≠ southPoleS2, ∀ v, G'.framing (w, v) ∉ K_cl`,
4. `bijective fderiv` everywhere on `S² × D²`,
5. `G'` is globally **finite self-transverse**,
6. `G'` is globally **finite transverse to every `T b`**,
7. `G'` is globally **finite transverse to every `F j`** with all hits in `OpenD2`! -/
theorem exists_annular_generic_rel_southPole_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅)
    (hG_bij : ∀ (w : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G.framing (w, v)) ∘
        annularSphereLocalFramedMap4D G w) (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    {W_open : Set M} (hW_open : IsOpen W_open) (hG_W : Set.range G.framing ⊆ W_open)
    {K_cl : Set M} (hK_cl : IsClosed K_cl)
    (hG_K : ∀ (w : SphereS2) (v : ClosedD2), w ≠ southPoleS2 → G.framing (w, v) ∉ K_cl)
    (hG_pole_iso : ∀ w : SphereS2, G.core w = G.core southPoleS2 → w = southPoleS2)
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M ∅)
    (hT_avoid_pole : ∀ b : Fin m, G.core southPoleS2 ∉ Set.range (T b).core)
    {n : ℕ} {K_D : Set M} {b_D : Fin n → FramedDiskBoundary M K_D}
    (F : ∀ j : Fin n, CInfFramedDisc (b_D j))
    (hF_avoid_pole : ∀ j : Fin n, G.core southPoleS2 ∉ Set.range (F j).core)
    (hF_bdy_out : ∀ j : Fin n, Set.range (b_D j).map ⊆ W_openᶜ) :
    ∃ (G' : AnnularCInfFramedSphere M ∅) (r_sc η_fix : ℝ) (hr_sc : 0 < r_sc) (hr_sc1 : r_sc ≤ 1),
      0 < η_fix ∧
      (∀ (w : SphereS2) (v : ClosedD2), w.1 2 ≤ -1 + η_fix →
        G'.framing (w, v) = (G.shiftFrame 0 r_sc hr_sc (by simpa using hr_sc1)).framing (w, v)) ∧
      (∀ (w : Euc 3) (v : Euc 2), w ≠ 0 → (unitVec3 w) 2 < -1 + η_fix →
        G'.extMap (w, v) = (G.shiftFrame 0 r_sc hr_sc (by simpa using hr_sc1)).extMap (w, v)) ∧
      Set.range G'.framing ⊆ W_open ∧
      (∀ (w : SphereS2) (v : ClosedD2), w ≠ southPoleS2 → G'.framing (w, v) ∉ K_cl) ∧
      (∀ (w : SphereS2) (v : ClosedD2),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (G'.framing (w, v)) ∘
          annularSphereLocalFramedMap4D G' w) (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G'.core p.1 = G'.core p.2}.Finite ∧
      (∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ →
        IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D G' w₁)
          (annularSphereLocalCoreMap4D G' w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂)) ∧
      (∀ b : Fin m,
        {p : SphereS2 × SphereS2 | (T b).core p.1 = G'.core p.2}.Finite ∧
        ∀ w₁ w₂ : SphereS2, IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D (T b) w₁)
          (annularSphereLocalCoreMap4D G' w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂)) ∧
      (∀ j : Fin n,
        {p : ClosedD2 × SphereS2 | (F j).core p.1 = G'.core p.2}.Finite ∧
        (∀ (u : ClosedD2) (w : SphereS2), (F j).core u = G'.core w → (u : Euc 2) ∈ OpenD2) ∧
        ∀ (u : ClosedD2) (w : SphereS2), IsManifoldTransverseAt 4 (discCoreMap4D (F j))
          (annularSphereLocalCoreMap4D G' w) u.1 (sphereLocalCoord4D w)) := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Build the unified external target family `target : Fin (m + m + n) → Euc 2 → M`
  let m_ext : ℕ := m + m + n
  let target : Fin m_ext → Euc 2 → M := fun a =>
    if h1 : a.1 < m then fun u => (T ⟨a.1, h1⟩).extMap (sphereS2HemispherePlus u, 0)
    else if h2 : a.1 < m + m then fun u => (T ⟨a.1 - m, by omega⟩).extMap (sphereS2HemisphereMinusOriented u, 0)
    else discCoreMap4D (F ⟨a.1 - (m + m), by omega⟩)
  have htarget_sm : ∀ a : Fin m_ext, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (target a) := fun a => by
    dsimp only [target]; split_ifs with h1 h2
    · exact (T ⟨a.1, h1⟩).contMDiffOn_extMap.comp_contMDiff
        (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff
        (fun u => mem_annularSphereDomain_of_sphere ⟨_, sphereS2HemispherePlus_mem_sphere u⟩ 0)
    · exact (T ⟨a.1 - m, by omega⟩).contMDiffOn_extMap.comp_contMDiff
        (contDiff_sphereS2HemisphereMinusOriented.prodMk contDiff_const).contMDiff
        (fun u => mem_annularSphereDomain_of_sphere ⟨_, sphereS2HemisphereMinusOriented_mem_sphere u⟩ 0)
    · exact (F ⟨a.1 - (m + m), by omega⟩).contMDiff_extMap.comp
        (euc4ToEuc2ProdCLE_A6.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  let Bad_TF : Set M := (⋃ b : Fin m, Set.range (T b).core) ∪ (⋃ j : Fin n, Set.range (F j).core)
  have hBad_cl : IsClosed Bad_TF :=
    (isClosed_iUnion_of_finite fun b => (isCompact_range (T b).core.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun j => (isCompact_range (F j).core.continuous).isClosed)
  have hsp_not_bad : G.core southPoleS2 ∉ Bad_TF := by
    rintro (hT | hF)
    · rcases mem_iUnion.mp hT with ⟨b, hb⟩; exact hT_avoid_pole b hb
    · rcases mem_iUnion.mp hF with ⟨j, hj⟩; exact hF_avoid_pole j hj
  have htarget_mem_bad : ∀ (a : Fin m_ext) (y : Euc 2), y ∈ Metric.closedBall (0 : Euc 2) 1 → target a y ∈ Bad_TF := by
    intro a y hy
    dsimp only [target]; split_ifs with h1 h2
    · apply Or.inl; refine mem_iUnion.mpr ⟨⟨a.1, h1⟩, ⟨⟨sphereS2HemispherePlus y, sphereS2HemispherePlus_mem_sphere y⟩, ?_⟩⟩
      exact ((T ⟨a.1, h1⟩).extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩).symm
    · apply Or.inl; refine mem_iUnion.mpr ⟨⟨a.1 - m, by omega⟩, ⟨⟨sphereS2HemisphereMinusOriented y, sphereS2HemisphereMinusOriented_mem_sphere y⟩, ?_⟩⟩
      exact ((T ⟨a.1 - m, by omega⟩).extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩).symm
    · apply Or.inr; refine mem_iUnion.mpr ⟨⟨a.1 - (m + m), by omega⟩, ⟨⟨y, hy⟩, ?_⟩⟩
      exact ((F ⟨a.1 - (m + m), by omega⟩).extMap_eq (⟨y, hy⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  -- Step 1: Isolate a small cap `{w | w.1 2 ≤ -1 + 2 * η_pole}` around `southPoleS2` with zero self-hits AND zero hits with `Bad_TF`!
  obtain ⟨Uloc_p, hUloc_p, hUloc_p_inj⟩ := G.locally_injective (southPoleS2, ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨r_p, hr_p, hr_pU⟩ := Metric.mem_nhds_iff.mp hUloc_p
  have hηpole_ex : ∃ η_pole > (0 : ℝ), η_pole ≤ 1 / 8 ∧
      (∀ w₁ w₂ : SphereS2, w₁.1 2 ≤ -1 + 2 * η_pole → G.core w₁ = G.core w₂ → w₁ = w₂) ∧
      (∀ w : SphereS2, w.1 2 ≤ -1 + 2 * η_pole → G.core w ∉ Bad_TF) := by
    let C_far : Set SphereS2 := {w | r_p ≤ dist w southPoleS2}
    have hCfar_cpt : IsCompact C_far :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
    have hGfar_cl : IsClosed (G.core '' C_far) := (hCfar_cpt.image G.core.continuous).isClosed
    have hsp_not : G.core southPoleS2 ∉ G.core '' C_far := by
      rintro ⟨w, hw, hEq⟩
      have hws := hG_pole_iso w hEq
      subst hws; change r_p ≤ dist southPoleS2 southPoleS2 at hw; rw [dist_self] at hw; linarith
    have hO_sp : IsOpen ((G.core ⁻¹' (G.core '' C_far)ᶜ ∩ G.core ⁻¹' Bad_TFᶜ) ∩ Metric.ball southPoleS2 r_p) :=
      ((hGfar_cl.isOpen_compl.preimage G.core.continuous).inter
        (hBad_cl.isOpen_compl.preimage G.core.continuous)).inter Metric.isOpen_ball
    obtain ⟨r_s, hr_s, hr_s_sub⟩ := Metric.isOpen_iff.mp hO_sp southPoleS2 ⟨⟨hsp_not, hsp_not_bad⟩, Metric.mem_ball_self hr_p⟩
    let η_pole := min (1 / 8 : ℝ) (r_s ^ 2 / 8)
    have hdist_lt (w : SphereS2) (hw : w.1 2 ≤ -1 + 2 * η_pole) : dist w southPoleS2 < r_s := by
      have hsq : dist w southPoleS2 ^ 2 = 2 * (1 + w.1 2) := by
        rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hn := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
        simp only [PiLp.sub_apply, southPoleS2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_zero, sub_neg_eq_add,
          Real.norm_eq_abs, sq_abs, one_pow] at hn ⊢
        linarith
      have hle : 2 * (1 + w.1 2) ≤ 4 * η_pole := by linarith
      have hlt : 4 * η_pole < r_s ^ 2 := by
        have : η_pole ≤ r_s ^ 2 / 8 := min_le_right _ _
        nlinarith [sq_pos_of_pos hr_s]
      nlinarith [dist_nonneg (x := w) (y := southPoleS2)]
    refine ⟨η_pole, lt_min (by norm_num) (by positivity), min_le_left _ _, fun w₁ w₂ hw₁ hEq => ?_, fun w hw => ?_⟩
    · have hw₁_O := hr_s_sub (Metric.mem_ball.mpr (hdist_lt w₁ hw₁))
      have hw₂_ball : w₂ ∈ Metric.ball southPoleS2 r_p := by
        by_contra hnot
        have hfar : w₂ ∈ C_far := by simpa [C_far, Metric.mem_ball] using hnot
        exact hw₁_O.1.1 ⟨w₂, hfar, hEq.symm⟩
      have hm1 : (w₁, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ Uloc_p :=
        hr_pU (by rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hw₁_O.2)
      have hm2 : (w₂, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ Uloc_p :=
        hr_pU (by rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hw₂_ball)
      exact congrArg Prod.fst (hUloc_p_inj hm1 hm2 hEq)
    · exact (hr_s_sub (Metric.mem_ball.mpr (hdist_lt w hw))).1.2
  obtain ⟨η_pole, hηp_pos, _, hpole_iso, hpole_bad⟩ := hηpole_ex
  -- Step 2: Cover `K_work := {w | -1 + η_pole ≤ w.1 2}` by finitely many chart balls `closedBall (c i) (ρ i)`
  -- whose `2 * ρ i`-balls stay strictly above `-1 + η_pole / 2`!
  let K_work : Set SphereS2 := {w | -1 + η_pole ≤ w.1 2}
  let K_cap_inj : Set SphereS2 := {w | w.1 2 ≤ -1 + η_pole}
  let C_mid : Set SphereS2 := {w | -1 + η_pole / 2 ≤ w.1 2}
  have hKwork_cpt : IsCompact K_work :=
    (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val)).isCompact
  have hKcap_cpt : IsCompact K_cap_inj :=
    (isClosed_le ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val) continuous_const).isCompact
  have hCmid_cpt : IsCompact C_mid :=
    (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val)).isCompact
  have hpatch_loc : ∀ w ∈ K_work, ∃ (ρ δ_rad r_v r_tgt : ℝ),
      0 < ρ ∧ 0 < δ_rad ∧ δ_rad ≤ 1 / 4 ∧ 0 < r_v ∧ r_v ≤ 1 / 2 ∧ 0 < r_tgt ∧
      (∀ u : SphereS2, dist u w ≤ 2 * ρ → -1 + η_pole / 2 < u.1 2) ∧
      Set.InjOn G.core (Metric.closedBall w (2 * ρ)) ∧
      (∀ q : Euc 3 × Euc 2, q.1 ≠ 0 → |‖q.1‖ ^ 2 - 1| ≤ δ_rad → ‖unitVec3 q.1 - w.1‖ ≤ 2 * ρ → ‖q.2‖ ≤ 2 * r_v →
        G.extMap q ∈ (chartAt Euc4 (G.core w)).source ∧
        Metric.ball ((chartAt Euc4 (G.core w)) (G.extMap q)) r_tgt ⊆ (chartAt Euc4 (G.core w)).target) := by
    intro w hw
    let ew := chartAt Euc4 (G.core w)
    have hsrc0 : G.extMap (w.1, 0) ∈ ew.source := by
      rw [G.extMap_eq w ⟨0, mem_closedBall_self zero_le_one⟩]; exact mem_chart_source Euc4 _
    obtain ⟨r_t0, hrt0, hrt0_sub⟩ := Metric.isOpen_iff.mp ew.open_target (ew (G.extMap (w.1, 0))) (ew.map_source hsrc0)
    have hO_q : IsOpen (annularSphereDomain ∩ G.extMap ⁻¹' (ew.source ∩ ew ⁻¹' Metric.ball (ew (G.extMap (w.1, 0))) (r_t0 / 2))) :=
      G.contMDiffOn_extMap.continuousOn.isOpen_inter_preimage isOpen_annularSphereDomain
        (ew.continuousOn.isOpen_inter_preimage ew.open_source Metric.isOpen_ball)
    have hq0_O : (w.1, (0 : Euc 2)) ∈ annularSphereDomain ∩ G.extMap ⁻¹' (ew.source ∩ ew ⁻¹' Metric.ball (ew (G.extMap (w.1, 0))) (r_t0 / 2)) :=
      ⟨mem_annularSphereDomain_of_sphere w 0, hsrc0, Metric.mem_ball_self (half_pos hrt0)⟩
    obtain ⟨r_q, hrq, hrq_sub⟩ := Metric.isOpen_iff.mp hO_q (w.1, (0 : Euc 2)) hq0_O
    obtain ⟨Uloc, hUloc, hUloc_inj⟩ := G.locally_injective (w, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨r_loc, hrloc, hrlocU⟩ := Metric.mem_nhds_iff.mp hUloc
    let ρ := min (min (η_pole / 8) (r_loc / 3)) (r_q / 8)
    let δ_rad := min (1 / 4 : ℝ) (r_q / 4)
    let r_v := min (1 / 2 : ℝ) (r_q / 4)
    have hρ : 0 < ρ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hδ : 0 < δ_rad := lt_min (by norm_num) (by positivity)
    have hrv : 0 < r_v := lt_min (by norm_num) (by positivity)
    refine ⟨ρ, δ_rad, r_v, r_t0 / 2, hρ, hδ, min_le_left _ _, hrv, min_le_left _ _, half_pos hrt0, ?_, ?_, ?_⟩
    · intro u hu
      have hcoord : |u.1 2 - w.1 2| ≤ dist u w := by
        simpa [Subtype.dist_eq, dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (u.1 - w.1) (2 : Fin 3)
      have h1 : 2 * ρ ≤ η_pole / 4 := by
        have : ρ ≤ η_pole / 8 := (min_le_left _ _).trans (min_le_left _ _); linarith
      have hw' : -1 + η_pole ≤ w.1 2 := hw
      linarith [(abs_le.mp hcoord).1]
    · intro a ha b hb hEq
      have haU : (a, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ Uloc := hrlocU (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        have : ρ ≤ r_loc / 3 := (min_le_left _ _).trans (min_le_right _ _)
        exact (Metric.mem_closedBall.mp ha).trans_lt (by linarith))
      have hbU : (b, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ Uloc := hrlocU (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        have : ρ ≤ r_loc / 3 := (min_le_left _ _).trans (min_le_right _ _)
        exact (Metric.mem_closedBall.mp hb).trans_lt (by linarith))
      exact congrArg Prod.fst (hUloc_inj haU hbU hEq)
    · intro q hqne hq1 hq2 hq3
      have hq_ball : q ∈ Metric.ball (w.1, (0 : Euc 2)) r_q := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        constructor
        · rw [dist_eq_norm]
          have hnorm_diff : |‖q.1‖ - 1| ≤ δ_rad := by
            have h1 : |‖q.1‖ - 1| * (‖q.1‖ + 1) = |‖q.1‖ ^ 2 - 1| := by
              rw [show ‖q.1‖ ^ 2 - 1 = (‖q.1‖ - 1) * (‖q.1‖ + 1) by ring, abs_mul,
                abs_of_nonneg (add_nonneg (norm_nonneg q.1) zero_le_one)]
            nlinarith [norm_nonneg q.1, abs_nonneg (‖q.1‖ - 1)]
          have htri : ‖q.1 - w.1‖ ≤ ‖q.1 - unitVec3 q.1‖ + ‖unitVec3 q.1 - w.1‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (q.1 - unitVec3 q.1) (unitVec3 q.1 - w.1)
          have hrad : ‖q.1 - unitVec3 q.1‖ = |‖q.1‖ - 1| := by
            have h1 : q.1 - unitVec3 q.1 = (‖q.1‖ - 1) • unitVec3 q.1 := by
              rw [sub_smul, one_smul]; unfold unitVec3
              rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hqne), one_smul]
            rw [h1, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp (unitVec3_mem_sphere hqne), mul_one]
          have hρq : ρ ≤ r_q / 8 := min_le_right _ _
          have hδq : δ_rad ≤ r_q / 4 := min_le_right _ _
          linarith
        · rw [dist_zero_right]
          have hrvq : r_v ≤ r_q / 4 := min_le_right _ _
          linarith
      have hO_mem := (hrq_sub hq_ball).2
      refine ⟨hO_mem.1, fun z hz => hrt0_sub ?_⟩
      rw [Metric.mem_ball] at hz ⊢
      have h1 : dist (ew (G.extMap q)) (ew (G.extMap (w.1, 0))) < r_t0 / 2 := hO_mem.2
      exact (dist_triangle z (ew (G.extMap q)) (ew (G.extMap (w.1, 0)))).trans_lt (by linarith)
  choose ρ_w δ_w rv_w rt_w hρw hδw hδw1 hrvw _ hrtw hpole_w hinj_w hchart_w using
    fun w : K_work => hpatch_loc w.1 w.2
  obtain ⟨Fc, hFcov⟩ := hKwork_cpt.elim_nhds_subcover'
    (fun w hw => Metric.ball w (ρ_w ⟨w, hw⟩))
    (fun w hw => Metric.ball_mem_nhds w (hρw ⟨w, hw⟩))
  let Lc := Fc.toList
  let N : ℕ := Lc.length
  let c (i : Fin N) : SphereS2 := (Lc.get i).1
  let ρ (i : Fin N) : ℝ := ρ_w (Lc.get i)
  let δ_rad (i : Fin N) : ℝ := δ_w (Lc.get i)
  let r_tgt (i : Fin N) : ℝ := rt_w (Lc.get i)
  let e (i : Fin N) : OpenPartialHomeomorph M Euc4 := chartAt Euc4 (G.core (c i))
  have he_max (i : Fin N) : e i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _
  let r_sc : ℝ := Finset.univ.fold min (1 / 2 : ℝ) (fun i : Fin N => rv_w (Lc.get i))
  have hr_sc_pos : 0 < r_sc := by
    have hfold : ∀ s : Finset (Fin N), 0 < s.fold min (1 / 2 : ℝ) (fun i => rv_w (Lc.get i)) := fun s => by
      induction s using Finset.induction with
      | empty => norm_num
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hrvw (Lc.get a)) ih
    exact hfold Finset.univ
  have hr_sc_le1 : r_sc ≤ 1 := by
    have hle : r_sc ≤ 1 / 2 := by
      have hfold : ∀ s : Finset (Fin N), s.fold min (1 / 2 : ℝ) (fun i => rv_w (Lc.get i)) ≤ 1 / 2 := fun s => by
        induction s using Finset.induction with
        | empty => exact le_rfl
        | insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
      exact hfold Finset.univ
    linarith
  have hr_sc_i (i : Fin N) : r_sc ≤ rv_w (Lc.get i) := by
    have hfold : ∀ s : Finset (Fin N), i ∈ s → s.fold min (1 / 2 : ℝ) (fun j => rv_w (Lc.get j)) ≤ rv_w (Lc.get i) := fun s hi => by
      induction s using Finset.induction with
      | empty => exact (Finset.notMem_empty _ hi).elim
      | insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hi with rfl | hm
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hm)
    exact hfold Finset.univ (Finset.mem_univ i)
  let G0 : AnnularCInfFramedSphere M ∅ := G.shiftFrame 0 r_sc hr_sc_pos (by simpa using hr_sc_le1)
  have hG0_core : G0.core = G.core := by
    ext w; change G.framing (w, ⟨0 + r_sc • 0, _⟩) = G.framing (w, ⟨0, _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
  have hG0_bij := G.shiftFrame_bijective_fderiv hG_bij 0 r_sc hr_sc_pos (by simpa using hr_sc_le1)
  have hG0_W : Set.range G0.framing ⊆ W_open :=
    (G.shiftFrame_range_subset 0 r_sc hr_sc_pos (by simpa using hr_sc_le1)).trans hG_W
  have hG0_K : ∀ (w : SphereS2) (v : ClosedD2), w ≠ southPoleS2 → G0.framing (w, v) ∉ K_cl := by
    intro w v hw; change G.framing (w, _) ∉ K_cl; exact hG_K w _ hw
  let patchClos (i : Fin N) : Set (Euc 3 × Euc 2) :=
    {q | |‖q.1‖ ^ 2 - 1| ≤ δ_rad i ∧ ‖q.1‖ ≥ 1 / 2 ∧ ‖unitVec3 q.1 - (c i).1‖ ≤ 2 * ρ i ∧ ‖q.2‖ ≤ 2}
  have hpatchClos_sub_dom (i : Fin N) : patchClos i ⊆ annularSphereDomain := fun q hq =>
    ⟨fun h0 => by have h := hq.2.1; rw [h0, norm_zero] at h; norm_num at h, trivial⟩
  have hpatchClos_cpt (i : Fin N) : IsCompact (patchClos i) := by
    have hcl : IsClosed (patchClos i) := by
      have h1 : IsClosed {q : Euc 3 × Euc 2 | |‖q.1‖ ^ 2 - 1| ≤ δ_rad i} :=
        isClosed_le (((continuous_fst.norm.pow 2).sub continuous_const).abs) continuous_const
      have h2 : IsClosed {q : Euc 3 × Euc 2 | 1 / 2 ≤ ‖q.1‖} := isClosed_le continuous_const continuous_fst.norm
      have h3 : IsClosed {q : Euc 3 × Euc 2 | ‖q.2‖ ≤ 2} := isClosed_le continuous_snd.norm continuous_const
      have h4 : IsClosed {q : Euc 3 × Euc 2 | 1 / 2 ≤ ‖q.1‖ ∧ ‖unitVec3 q.1 - (c i).1‖ ≤ 2 * ρ i} := by
        have hcont : ContinuousOn (fun q : Euc 3 × Euc 2 => ‖unitVec3 q.1 - (c i).1‖) {q | 1 / 2 ≤ ‖q.1‖} := fun q hq =>
          (((contDiffAt_unitVec3 (fun h0 => by
              have hq' : (1 / 2 : ℝ) ≤ ‖q.1‖ := hq; rw [h0, norm_zero] at hq'; norm_num at hq')).continuousAt.comp
            continuousAt_fst).sub continuousAt_const).norm.continuousWithinAt
        exact hcont.preimage_isClosed_of_isClosed h2 isClosed_Iic
      have heq : patchClos i = ({q | |‖q.1‖ ^ 2 - 1| ≤ δ_rad i} ∩
          {q | 1 / 2 ≤ ‖q.1‖ ∧ ‖unitVec3 q.1 - (c i).1‖ ≤ 2 * ρ i}) ∩ {q | ‖q.2‖ ≤ 2} := by
        ext q; simp [patchClos]; tauto
      rw [heq]; exact (h1.inter h4).inter h3
    have hbd : Bornology.IsBounded (patchClos i) := by
      refine (Metric.isBounded_closedBall (x := ((0 : Euc 3), (0 : Euc 2))) (r := 3)).subset ?_
      rintro q ⟨h1, _, _, h3⟩
      rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right, max_le_iff]
      have hδ1 : δ_rad i ≤ 1 / 4 := hδw1 (Lc.get i)
      have hq1 : ‖q.1‖ ≤ 3 := by nlinarith [(abs_le.mp h1).2, norm_nonneg q.1]
      exact ⟨hq1, h3.trans (by norm_num)⟩
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hpatchIn_sub_clos (i : Fin N) : patchInOpen_c7 (c i) (ρ i) (δ_rad i) ⊆ patchClos i := by
    intro q ⟨_, h1, h2, h3⟩
    have hδ1 : δ_rad i ≤ 1 / 4 := hδw1 (Lc.get i)
    have hge : 1 / 2 ≤ ‖q.1‖ := by nlinarith [(abs_lt.mp h1).1, norm_nonneg q.1]
    exact ⟨h1.le, hge, h2.le, h3.le⟩
  have hG0_chart : ∀ i : Fin N, ∀ q ∈ patchClos i,
      G0.extMap q ∈ (e i).source ∧ Metric.ball ((e i) (G0.extMap q)) (r_tgt i) ⊆ (e i).target := by
    intro i q hq
    have hqne : q.1 ≠ 0 := (hpatchClos_sub_dom i hq).1
    have hq2 : ‖r_sc • q.2‖ ≤ 2 * rv_w (Lc.get i) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_sc_pos]
      have hle := hr_sc_i i; nlinarith [hq.2.2.2, norm_nonneg q.2]
    have h1 := hchart_w (Lc.get i) (q.1, r_sc • q.2) hqne hq.1 hq.2.2.1 hq2
    simpa only [G0, AnnularCInfFramedSphere.shiftFrame, zero_add] using h1
  -- Step 3: Finite induction over `k ≤ N` patches covering `K_work`!
  have hind : ∀ k ≤ N, ∃ Gk : AnnularCInfFramedSphere M ∅,
      (∀ (w : Euc 3) (v : Euc 2), w ≠ 0 → (unitVec3 w) 2 ≤ -1 + η_pole / 2 → Gk.extMap (w, v) = G0.extMap (w, v)) ∧
      Set.range Gk.framing ⊆ W_open ∧
      (∀ (w : SphereS2) (v : ClosedD2), w ≠ southPoleS2 → Gk.framing (w, v) ∉ K_cl) ∧
      Set.InjOn Gk.core K_cap_inj ∧
      (∀ w ∈ K_cap_inj, Gk.core w ∉ Bad_TF) ∧
      (∀ (w : SphereS2) (v : ClosedD2),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Gk.framing (w, v)) ∘
          annularSphereLocalFramedMap4D Gk w) (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      (∀ i : Fin N, Set.InjOn Gk.core (Metric.closedBall (c i) (2 * ρ i))) ∧
      (∀ i : Fin N, ∃ r_t > 0, ∀ q ∈ patchClos i,
        Gk.extMap q ∈ (e i).source ∧ Metric.ball ((e i) (Gk.extMap q)) r_t ⊆ (e i).target) ∧
      (∀ i : Fin N, i.1 < k → ∀ w₁ ∈ Metric.closedBall (c i) (ρ i), ∀ w₂ : SphereS2, w₁ ≠ w₂ →
        IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D Gk w₁)
          (annularSphereLocalCoreMap4D Gk w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂)) ∧
      (∀ i : Fin N, i.1 < k → ∀ (a : Fin m_ext) (y : Euc 2), y ∈ Metric.closedBall (0 : Euc 2) 1 →
        ∀ w ∈ Metric.closedBall (c i) (ρ i),
          IsManifoldTransverseAt 4 (target a) (annularSphereLocalCoreMap4D Gk w) y (sphereLocalCoord4D w)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨G0, fun _ _ _ _ => rfl, hG0_W, hG0_K, ?_, ?_, hG0_bij, ?_, ?_,
        fun i hi => by omega, fun i hi => by omega⟩
      · intro w₁ hw₁ w₂ _ hEq
        rw [hG0_core] at hEq
        exact hpole_iso w₁ w₂ (by have : w₁.1 2 ≤ -1 + η_pole := hw₁; linarith) hEq
      · intro w hw
        rw [hG0_core]
        exact hpole_bad w (by have : w.1 2 ≤ -1 + η_pole := hw; linarith)
      · intro i; rw [hG0_core]; exact hinj_w (Lc.get i)
      · intro i; exact ⟨r_tgt i, hrtw (Lc.get i), hG0_chart i⟩
    | succ k ih =>
      obtain ⟨Gk, hGk_fix, hGk_W, hGk_K, hGk_cap_inj, hGk_cap_bad, hGk_bij, hGk_inj, hGk_ch,
        hGk_tr, hGk_ext_tr⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin N := ⟨k, hk⟩
      obtain ⟨rt_idx, hrt_idx, hch_idx⟩ := hGk_ch idx
      have hsrc_idx : ∀ q ∈ patchInOpen_c7 (c idx) (ρ idx) (δ_rad idx), Gk.extMap q ∈ (e idx).source :=
        fun q hq => (hch_idx q (hpatchIn_sub_clos idx hq)).1
      have htgt_idx : ∀ q ∈ patchInOpen_c7 (c idx) (ρ idx) (δ_rad idx),
          Metric.ball ((e idx) (Gk.extMap q)) rt_idx ⊆ (e idx).target :=
        fun q hq => (hch_idx q (hpatchIn_sub_clos idx hq)).2
      -- Margin 1: `Set.range framing ⊆ W_open`
      let S_fr : Set (Euc 3 × Euc 2) := SphereS2 ×ˢ Metric.closedBall (0 : Euc 2) 1
      have hSfr_cpt : IsCompact S_fr := (isCompact_sphere (0 : Euc 3) 1).prod (isCompact_closedBall 0 1)
      have hSfr_dom : S_fr ⊆ annularSphereDomain := fun q hq => mem_annularSphereDomain_of_sphere ⟨q.1, hq.1⟩ q.2
      obtain ⟨η_W, hηW_pos, _, hηW⟩ := exists_patch_preserve_open_c7 Gk (hρw (Lc.get idx)) (hδw (Lc.get idx)) hrt_idx
        hsrc_idx htgt_idx hSfr_cpt hSfr_dom hW_open (fun q hq => by
          rw [Gk.extMap_eq ⟨q.1, hq.1⟩ ⟨q.2, hq.2⟩]; exact hGk_W ⟨_, rfl⟩)
      -- Margin 2: `C_mid ×ˢ ClosedD2` avoids `K_cl`
      let S_mid : Set (Euc 3 × Euc 2) := (Subtype.val '' C_mid) ×ˢ Metric.closedBall (0 : Euc 2) 1
      have hSmid_cpt : IsCompact S_mid := (hCmid_cpt.image continuous_subtype_val).prod (isCompact_closedBall 0 1)
      have hSmid_dom : S_mid ⊆ annularSphereDomain := by
        rintro ⟨x, y⟩ ⟨⟨w, _, rfl⟩, _⟩; exact mem_annularSphereDomain_of_sphere w y
      obtain ⟨η_K, hηK_pos, _, hηK⟩ := exists_patch_preserve_open_c7 Gk (hρw (Lc.get idx)) (hδw (Lc.get idx)) hrt_idx
        hsrc_idx htgt_idx hSmid_cpt hSmid_dom hK_cl.isOpen_compl (by
          rintro ⟨x, y⟩ ⟨⟨w, hw, rfl⟩, hv⟩
          rw [Gk.extMap_eq w ⟨y, hv⟩]
          apply hGk_K w ⟨y, hv⟩
          intro hsp; subst hsp; change -1 + η_pole / 2 ≤ -1 at hw; linarith)
      -- Margin 3a: `Set.InjOn core K_cap_inj`
      obtain ⟨η_CI, hηCI_pos, _, hηCI⟩ := exists_patch_preserve_injOn_ball_c7 Gk hGk_bij (he_max idx)
        (hρw (Lc.get idx)) (hδw (Lc.get idx)) hrt_idx hsrc_idx htgt_idx hKcap_cpt hGk_cap_inj
      -- Margin 3b: `K_cap_inj ×ˢ {0}` avoids `Bad_TF`
      let S_cap0 : Set (Euc 3 × Euc 2) := (Subtype.val '' K_cap_inj) ×ˢ {(0 : Euc 2)}
      have hScap0_cpt : IsCompact S_cap0 := (hKcap_cpt.image continuous_subtype_val).prod isCompact_singleton
      have hScap0_dom : S_cap0 ⊆ annularSphereDomain := by
        rintro ⟨x, y⟩ ⟨⟨w, _, rfl⟩, _⟩; exact mem_annularSphereDomain_of_sphere w y
      obtain ⟨η_CB, hηCB_pos, _, hηCB⟩ := exists_patch_preserve_open_c7 Gk (hρw (Lc.get idx)) (hδw (Lc.get idx)) hrt_idx
        hsrc_idx htgt_idx hScap0_cpt hScap0_dom hBad_cl.isOpen_compl (by
          rintro ⟨x, y⟩ ⟨⟨w, hw, rfl⟩, hy⟩
          have hy0 : y = 0 := Set.mem_singleton_iff.mp hy
          subst hy0
          rw [Gk.extMap_eq w ⟨0, mem_closedBall_self zero_le_one⟩]; exact hGk_cap_bad w hw)
      -- Margin 4: `Set.InjOn core (closedBall (c i) (2 * ρ i))` for all `i : Fin N`
      have hη_inj_all : ∀ i : Fin N, ∃ η > 0, η ≤ rt_idx ∧ ∀ b : Euc4, ‖b‖ < η →
          Set.InjOn (fun w : SphereS2 => patchExtMap_c7 Gk (e idx) (c idx) (ρ idx) (δ_rad idx) b (w.1, 0))
            (Metric.closedBall (c i) (2 * ρ i)) := fun i =>
        exists_patch_preserve_injOn_ball_c7 Gk hGk_bij (he_max idx) (hρw (Lc.get idx)) (hδw (Lc.get idx)) hrt_idx
          hsrc_idx htgt_idx Metric.isClosed_closedBall.isCompact (hGk_inj i)
      choose ηI hηI_pos _ hηI_spec using hη_inj_all
      -- Margin 5: chart containment on `patchClos i` for all `i : Fin N`
      have hη_ch_all : ∀ i : Fin N, ∃ η > 0, ∃ rt' > 0, ∀ b : Euc4, ‖b‖ < η → ∀ q ∈ patchClos i,
          patchExtMap_c7 Gk (e idx) (c idx) (ρ idx) (δ_rad idx) b q ∈ (e i).source ∧
          Metric.ball ((e i) (patchExtMap_c7 Gk (e idx) (c idx) (ρ idx) (δ_rad idx) b q)) rt' ⊆ (e i).target := by
        intro i
        obtain ⟨rt_i, hrt_i, hch_i⟩ := hGk_ch i
        let O_i : Set M := (e i).source ∩ (e i) ⁻¹' Metric.thickening (rt_i / 2) ((e i ∘ Gk.extMap) '' patchClos i)
        have hOi_open : IsOpen O_i :=
          (e i).continuousOn.isOpen_inter_preimage (e i).open_source Metric.isOpen_thickening
        have hGi_O : ∀ q ∈ patchClos i, Gk.extMap q ∈ O_i := fun q hq =>
          ⟨(hch_i q hq).1, Metric.self_subset_thickening (half_pos hrt_i) _ ⟨q, hq, rfl⟩⟩
        obtain ⟨η_i, hηi_pos, _, hηi⟩ := exists_patch_preserve_open_c7 Gk (hρw (Lc.get idx)) (hδw (Lc.get idx)) hrt_idx
          hsrc_idx htgt_idx (hpatchClos_cpt i) (hpatchClos_sub_dom i) hOi_open hGi_O
        refine ⟨η_i, hηi_pos, rt_i / 2, half_pos hrt_i, fun b hb q hq => ?_⟩
        have hm := hηi b hb q hq
        refine ⟨hm.1, fun z hz => ?_⟩
        rcases Metric.mem_thickening_iff.mp hm.2 with ⟨_, ⟨q', hq', rfl⟩, hd⟩
        exact (hch_i q' hq').2 (Metric.mem_ball.mpr
          ((dist_triangle z ((e i) (patchExtMap_c7 Gk (e idx) (c idx) (ρ idx) (δ_rad idx) b q)) ((e i) (Gk.extMap q'))).trans_lt (by
            have hz' : dist z ((e i) (patchExtMap_c7 Gk (e idx) (c idx) (ρ idx) (δ_rad idx) b q)) < rt_i / 2 :=
              Metric.mem_ball.mp hz
            have hd' : dist ((e i) (patchExtMap_c7 Gk (e idx) (c idx) (ρ idx) (δ_rad idx) b q)) ((e i) (Gk.extMap q')) < rt_i / 2 := hd
            linarith)))
      choose ηC hηC_pos rtC hrtC_pos hηC_spec using hη_ch_all
      let η_I : ℝ := Finset.univ.fold min rt_idx ηI
      let η_C : ℝ := Finset.univ.fold min rt_idx ηC
      have hηI_p : 0 < η_I := by
        have hf : ∀ s : Finset (Fin N), 0 < s.fold min rt_idx ηI := fun s => by
          induction s using Finset.induction with
          | empty => exact hrt_idx
          | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hηI_pos a) ih
        exact hf Finset.univ
      have hηC_p : 0 < η_C := by
        have hf : ∀ s : Finset (Fin N), 0 < s.fold min rt_idx ηC := fun s => by
          induction s using Finset.induction with
          | empty => exact hrt_idx
          | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hηC_pos a) ih
        exact hf Finset.univ
      have hηI_mem (i : Fin N) : η_I ≤ ηI i := by
        have hf : ∀ s : Finset (Fin N), i ∈ s → s.fold min rt_idx ηI ≤ ηI i := fun s hi => by
          induction s using Finset.induction with
          | empty => exact (Finset.notMem_empty _ hi).elim
          | insert a s _ ih =>
            rw [Finset.fold_insert_idem]
            rcases Finset.mem_insert.mp hi with rfl | hm
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (ih hm)
        exact hf Finset.univ (Finset.mem_univ i)
      have hηC_mem (i : Fin N) : η_C ≤ ηC i := by
        have hf : ∀ s : Finset (Fin N), i ∈ s → s.fold min rt_idx ηC ≤ ηC i := fun s hi => by
          induction s using Finset.induction with
          | empty => exact (Finset.notMem_empty _ hi).elim
          | insert a s _ ih =>
            rw [Finset.fold_insert_idem]
            rcases Finset.mem_insert.mp hi with rfl | hm
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (ih hm)
        exact hf Finset.univ (Finset.mem_univ i)
      let η_ext : ℝ := min (min rt_idx (min η_W η_K)) (min (min η_CI η_CB) (min η_I η_C))
      have hηext_pos : 0 < η_ext :=
        lt_min (lt_min hrt_idx (lt_min hηW_pos hηK_pos)) (lt_min (lt_min hηCI_pos hηCB_pos) (lt_min hηI_p hηC_p))
      have hηext_le : η_ext ≤ rt_idx := (min_le_left _ _).trans (min_le_left _ _)
      let K_prev : Set SphereS2 := ⋃ j ∈ {j : Fin N | j.1 < k}, Metric.closedBall (c j) (ρ j)
      have hKp_cpt : IsCompact K_prev :=
        (Set.toFinite {j : Fin N | j.1 < k}).isCompact_biUnion fun _ _ => Metric.isClosed_closedBall.isCompact
      have hKp_tr : ∀ w₁ ∈ K_prev, ∀ w₂ : SphereS2, w₁ ≠ w₂ →
          IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D Gk w₁)
            (annularSphereLocalCoreMap4D Gk w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂) := fun w₁ hw₁ w₂ hne => by
        rcases mem_iUnion₂.mp hw₁ with ⟨j, hj, hw₁j⟩; exact hGk_tr j hj w₁ hw₁j w₂ hne
      have hKp_ext : ∀ (a : Fin m_ext) (y : Euc 2), y ∈ Metric.closedBall (0 : Euc 2) 1 → ∀ w ∈ K_prev,
          IsManifoldTransverseAt 4 (target a) (annularSphereLocalCoreMap4D Gk w) y (sphereLocalCoord4D w) := fun a y hy w hw => by
        rcases mem_iUnion₂.mp hw with ⟨j, hj, hwj⟩; exact hGk_ext_tr j hj a y hy w hwj
      obtain ⟨b, hb_ext, hbij_b, htr_b, hext_b⟩ := exists_singlePatch_generic_step_c7 Gk hGk_bij (he_max idx)
        (hρw (Lc.get idx)) (hδw (Lc.get idx)) hrt_idx hsrc_idx htgt_idx (hGk_inj idx)
        hKp_cpt hKp_tr target htarget_sm hKp_ext hηext_pos hηext_le
      let Gb := mkPatchAnnular_c7 Gk (he_max idx) (hρw (Lc.get idx)) (hδw (Lc.get idx)) hsrc_idx htgt_idx
        (hb_ext.trans_le hηext_le) hbij_b
      have hb_W : ‖b‖ < η_W := hb_ext.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hb_K : ‖b‖ < η_K := hb_ext.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hb_CI : ‖b‖ < η_CI := hb_ext.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      have hb_CB : ‖b‖ < η_CB := hb_ext.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      have hb_I (i : Fin N) : ‖b‖ < ηI i :=
        hb_ext.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (hηI_mem i))))
      have hb_C (i : Fin N) : ‖b‖ < ηC i :=
        hb_ext.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (hηC_mem i))))
      have hfix_b : ∀ (w : Euc 3) (v : Euc 2), w ≠ 0 → (unitVec3 w) 2 ≤ -1 + η_pole / 2 → Gb.extMap (w, v) = G0.extMap (w, v) := by
        intro w v hne hwz
        have hgt : 2 * ρ idx < ‖unitVec3 w - (c idx).1‖ := by
          by_contra hle; push Not at hle
          have hu : (⟨unitVec3 w, unitVec3_mem_sphere hne⟩ : SphereS2).1 2 > -1 + η_pole / 2 :=
            hpole_w (Lc.get idx) ⟨unitVec3 w, unitVec3_mem_sphere hne⟩ hle
          change (unitVec3 w) 2 > -1 + η_pole / 2 at hu
          linarith
        have heq := patchExtMap_c7_eq_of_out Gk (e idx) (hρw (Lc.get idx)) (hδw (Lc.get idx)) hsrc_idx b
          (q := (w, v)) (Or.inr (Or.inl (by linarith [hρw (Lc.get idx)])))
        exact heq.trans (hGk_fix w v hne hwz)
      refine ⟨Gb, hfix_b, ?_, ?_, hηCI b hb_CI, ?_, hbij_b, fun i => hηI_spec i b (hb_I i),
        fun i => ⟨rtC i, hrtC_pos i, hηC_spec i b (hb_C i)⟩, ?_, ?_⟩
      · rintro _ ⟨⟨w, v⟩, rfl⟩; exact hηW b hb_W (w.1, v.1) ⟨w.2, v.2⟩
      · intro w v hwne
        by_cases hmid : -1 + η_pole / 2 ≤ w.1 2
        · exact hηK b hb_K (w.1, v.1) ⟨⟨w, hmid, rfl⟩, v.2⟩
        · push Not at hmid
          have hfx := hfix_b w.1 v.1 (mem_annularSphereDomain_of_sphere w 0).1
            (by rw [unitVec3_of_mem_sphere w.2]; exact hmid.le)
          change Gb.extMap (w.1, v.1) ∉ K_cl
          rw [hfx, G0.extMap_eq w v]; exact hG0_K w v hwne
      · intro w hw; exact hηCB b hb_CB (w.1, 0) ⟨⟨w, hw, rfl⟩, rfl⟩
      · intro i hi w₁ hw₁ w₂ hne
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact htr_b w₁ (Or.inl (mem_iUnion₂.mpr ⟨i, hlt, hw₁⟩)) w₂ hne
        · have hi_eq : i = idx := Fin.ext heq; subst hi_eq
          exact htr_b w₁ (Or.inr hw₁) w₂ hne
      · intro i hi a y hy w hw
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hext_b a y hy w (Or.inl (mem_iUnion₂.mpr ⟨i, hlt, hw⟩))
        · have hi_eq : i = idx := Fin.ext heq; subst hi_eq
          exact hext_b a y hy w (Or.inr hw)
  obtain ⟨G', hG'_fix, hG'_W, hG'_K, hG'_cap_inj, hG'_cap_bad, hG'_bij, _, _, hG'_tr, hG'_ext_tr⟩ := hind N le_rfl
  -- Step 4: Global self-transversality on ALL of `SphereS2 × SphereS2` (ZERO gap!)
  have hG'_all_self : ∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ →
      IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D G' w₁)
        (annularSphereLocalCoreMap4D G' w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂) := by
    intro w₁ w₂ hne
    by_cases hw₁ : -1 + η_pole ≤ w₁.1 2
    · rcases mem_iUnion₂.mp (hFcov hw₁) with ⟨a, haF, hw₁a⟩
      rcases List.mem_iff_get.mp (Finset.mem_toList.mpr haF) with ⟨i, hi⟩
      exact hG'_tr i i.2 w₁ (Metric.ball_subset_closedBall (by rw [← hi] at hw₁a; exact hw₁a)) w₂ hne
    · by_cases hw₂ : -1 + η_pole ≤ w₂.1 2
      · rcases mem_iUnion₂.mp (hFcov hw₂) with ⟨a, haF, hw₂a⟩
        rcases List.mem_iff_get.mp (Finset.mem_toList.mpr haF) with ⟨i, hi⟩
        have hswap := hG'_tr i i.2 w₂ (Metric.ball_subset_closedBall (by rw [← hi] at hw₂a; exact hw₂a)) w₁ hne.symm
        exact fun hEq => by simpa [hEq, sup_comm] using hswap hEq.symm
      · push Not at hw₁ hw₂
        intro hEq
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord] at hEq
        exact (hne (hG'_cap_inj hw₁.le hw₂.le hEq)).elim
  -- Step 5: Global external transversality against every `target a` on ALL of `ClosedD2 × SphereS2` (ZERO gap!)
  have hG'_all_ext : ∀ (a : Fin m_ext) (y : Euc 2), y ∈ Metric.closedBall (0 : Euc 2) 1 → ∀ w : SphereS2,
      IsManifoldTransverseAt 4 (target a) (annularSphereLocalCoreMap4D G' w) y (sphereLocalCoord4D w) := by
    intro a y hy w
    by_cases hw : -1 + η_pole ≤ w.1 2
    · rcases mem_iUnion₂.mp (hFcov hw) with ⟨a', haF, hwa⟩
      rcases List.mem_iff_get.mp (Finset.mem_toList.mpr haF) with ⟨i, hi⟩
      exact hG'_ext_tr i i.2 a y hy w (Metric.ball_subset_closedBall (by rw [← hi] at hwa; exact hwa))
    · push Not at hw
      intro hEq
      rw [annularSphereLocalCoreMap4D_apply_coord] at hEq
      exact (hG'_cap_bad w hw.le (hEq ▸ htarget_mem_bad a y hy)).elim
  -- Step 6: Package `T b` and `F j` transversality, finiteness, and `OpenD2` hits!
  have hT_all : ∀ b : Fin m,
      {p : SphereS2 × SphereS2 | (T b).core p.1 = G'.core p.2}.Finite ∧
      ∀ w₁ w₂ : SphereS2, IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D (T b) w₁)
        (annularSphereLocalCoreMap4D G' w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂) := by
    intro b
    have htr : ∀ w₁ w₂ : SphereS2, IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D (T b) w₁)
        (annularSphereLocalCoreMap4D G' w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂) := by
      intro w₁ w₂
      by_cases hpos : 0 ≤ w₁.1 2
      · let a : Fin m_ext := ⟨b.1, by omega⟩
        have hteq : target a = annularSphereLocalCoreMap4D (T b) w₁ := by
          funext u; dsimp only [target, a]; rw [dite_eq_left b.2]
          simp [annularSphereLocalCoreMap4D, annularLocalCoreMap4D, sphereLocalParam4D, hpos]
        rw [← hteq]
        exact hG'_all_ext a (sphereLocalCoord4D w₁) (sphereLocalCoord4D_mem_closedBall_c7 w₁) w₂
      · let a : Fin m_ext := ⟨m + b.1, by omega⟩
        have hteq : target a = annularSphereLocalCoreMap4D (T b) w₁ := by
          funext u; dsimp only [target, a]
          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          have hsub : (⟨m + b.1 - m, by omega⟩ : Fin m) = b := Fin.ext (by simp)
          rw [hsub]
          simp [annularSphereLocalCoreMap4D, annularLocalCoreMap4D, sphereLocalParam4D, hpos]
        rw [← hteq]
        exact hG'_all_ext a (sphereLocalCoord4D w₁) (sphereLocalCoord4D_mem_closedBall_c7 w₁) w₂
    exact ⟨annular_pairInter_finite_c7 (T b) G' htr, htr⟩
  have hF_all : ∀ j : Fin n,
      {p : ClosedD2 × SphereS2 | (F j).core p.1 = G'.core p.2}.Finite ∧
      (∀ (u : ClosedD2) (w : SphereS2), (F j).core u = G'.core w → (u : Euc 2) ∈ OpenD2) ∧
      ∀ (u : ClosedD2) (w : SphereS2), IsManifoldTransverseAt 4 (discCoreMap4D (F j))
        (annularSphereLocalCoreMap4D G' w) u.1 (sphereLocalCoord4D w) := by
    intro j
    have htr : ∀ (u : ClosedD2) (w : SphereS2), IsManifoldTransverseAt 4 (discCoreMap4D (F j))
        (annularSphereLocalCoreMap4D G' w) u.1 (sphereLocalCoord4D w) := by
      intro u w
      let a : Fin m_ext := ⟨m + m + j.1, by omega⟩
      have hteq : target a = discCoreMap4D (F j) := by
        dsimp only [target, a]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        have hsub : (⟨m + m + j.1 - (m + m), by omega⟩ : Fin n) = j := Fin.ext (by simp)
        rw [hsub]
      rw [← hteq]
      exact hG'_all_ext a u.1 u.2 w
    have hopen : ∀ (u : ClosedD2) (w : SphereS2), (F j).core u = G'.core w → (u : Euc 2) ∈ OpenD2 := by
      intro u w hEq
      by_contra hnot
      have hle : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
      have hge : 1 ≤ ‖u.1‖ := not_lt.mp (by simpa [OpenD2, Metric.mem_ball, dist_zero_right] using hnot)
      have hnorm : ‖u.1‖ = 1 := le_antisymm hle hge
      let p : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
        by simpa [attachingRegion, BoundaryS1, Metric.mem_sphere, dist_zero_right] using hnorm⟩
      have hbdy : (F j).core u = (b_D j).map p := (F j).agrees_boundary p
      have hout : G'.core w ∈ W_openᶜ := hF_bdy_out j ⟨p, hbdy.symm.trans hEq⟩
      exact hout (hG'_W ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    exact ⟨disc_annularInter_finite_c7 (F j) G' htr, hopen, htr⟩
  refine ⟨G', r_sc, η_pole / 2, hr_sc_pos, hr_sc_le1, half_pos hηp_pos, ?_, ?_, hG'_W, hG'_K, hG'_bij,
    annular_selfDoublePoints_finite_c7 G' hG'_all_self, hG'_all_self, hT_all, hF_all⟩
  · intro w v hw
    rw [← G'.extMap_eq w v, ← G0.extMap_eq w v]
    exact hG'_fix w.1 v.1 (mem_annularSphereDomain_of_sphere w 0).1
      (by rw [unitVec3_of_mem_sphere w.2]; exact hw)
  · intro w v hne hw
    exact hG'_fix w v hne hw.le

end GenericRelSouthPole

end Poincare4DModern.Outer
