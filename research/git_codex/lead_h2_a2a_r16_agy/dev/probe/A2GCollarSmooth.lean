import A2GSimpleCollar
import Mathlib.Geometry.Manifold.Instances.Icc
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-!
# Smoothness and tangent-map injectivity of boundary collars on `W U`

With respect to `CappedBoundary.cappedChartedSpace U` / `nativeModel`:
* `contMDiff_collarBottom`, `contMDiff_collarTop`: smooth (`ContMDiff nativeModel nativeModel ∞`)
  collar embeddings on both faces `P × Icc 0 w` and `U × Icc 0 w` whenever `δ₀`, `δ₁` are smooth.
* `mfderiv_collarBottom_injective`, `mfderiv_collarTop_injective`: injective tangent map
  (`mfderiv`) at every point of both faces, including boundary points `a = 0` and `a = w`.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2G
open Section10Skeleton ProperCobordism H2R5 NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem mfderiv_subtypeVal_Icc_injective {a b : ℝ} [Fact (a < b)] (z : Set.Icc a b) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc a b → ℝ) z) := by
  let L : TangentSpace (𝓡∂ 1) z →ₗ[ℝ] ℝ :=
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc a b → ℝ) z).toLinearMap
  have hs : Surjective L := fun y => ⟨y • (1 : TangentSpace (𝓡∂ 1) z), by
    rw [map_smul]
    change y • mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc a b → ℝ) z 1 = y
    rw [mfderiv_subtypeVal_Icc_one]
    exact mul_one y⟩
  have hd : Module.finrank ℝ (TangentSpace (𝓡∂ 1) z) = Module.finrank ℝ ℝ := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = Module.finrank ℝ ℝ
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs

theorem contMDiff_collarBottom {w : ℝ} [Fact (0 < w)] {δ₀ : P → ℝ}
    (hδ₀ : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ δ₀)
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2) :
    ContMDiff nativeModel nativeModel ∞ (collarBottom U w δ₀ h₀) := by
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) (collarBottom U w δ₀ h₀)).mp
  refine contMDiff_fst.prodMk ?_
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  have hreal : ContMDiff nativeModel 𝓘(ℝ, ℝ) ∞ (fun q : P × Set.Icc (0 : ℝ) w => (q.2 : ℝ) * δ₀ q.1) :=
    ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := w)).comp contMDiff_snd).mul
      (hδ₀.comp contMDiff_fst)
  exact ⟨hreal.continuous.subtype_mk _, hreal⟩

theorem contMDiff_collarTop {w : ℝ} [Fact (0 < w)] {δ₁ : U → ℝ}
    (hδ₁ : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ δ₁)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2) :
    ContMDiff nativeModel nativeModel ∞ (collarTop U w δ₁ h₁) := by
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) (collarTop U w δ₁ h₁)).mp
  refine (contMDiff_subtype_val.comp contMDiff_fst).prodMk ?_
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  have hreal : ContMDiff nativeModel 𝓘(ℝ, ℝ) ∞
      (fun q : U × Set.Icc (0 : ℝ) w => 1 - (q.2 : ℝ) * δ₁ q.1) :=
    contMDiff_const.sub
      (((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := w)).comp contMDiff_snd).mul
        (hδ₁.comp contMDiff_fst))
  exact ⟨hreal.continuous.subtype_mk _, hreal⟩

theorem mfderiv_collarBottom_injective {w : ℝ} [Fact (0 < w)] {δ₀ : P → ℝ}
    (hδ₀ : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ δ₀)
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (q : P × Set.Icc (0 : ℝ) w) :
    Injective (mfderiv nativeModel nativeModel (collarBottom U w δ₀ h₀) q) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hf_diff : MDifferentiableAt nativeModel nativeModel (collarBottom U w δ₀ h₀) q :=
    (contMDiff_collarBottom U hδ₀ h₀).mdifferentiableAt (by simp)
  have hfval_diff : MDifferentiableAt nativeModel nativeModel
      (fun x => (collarBottom U w δ₀ h₀ x : P × unitInterval)) q :=
    (MDifferentiableAt.subtypeVal_comp_iff (U := CappedBoundary.cappedOpen U)
      (collarBottom U w δ₀ h₀) q).mpr hf_diff
  have heq_mfd : mfderiv nativeModel nativeModel
      (fun x => (collarBottom U w δ₀ h₀ x : P × unitInterval)) q =
      mfderiv nativeModel nativeModel (collarBottom U w δ₀ h₀) q :=
    DifferentialGeometry.mfderiv_subtypeVal_comp (U := CappedBoundary.cappedOpen U)
      (collarBottom U w δ₀ h₀) q
  have hv_val : mfderiv nativeModel nativeModel
      (fun x => (collarBottom U w δ₀ h₀ x : P × unitInterval)) q v = 0 :=
    (congrArg (fun L => L v) heq_mfd).trans hv
  have hv1 : v.1 = 0 := by
    have hcomp := mfderiv_comp q (mdifferentiableAt_fst (I := 𝓘(ℝ, Euclidean4)) (I' := 𝓡∂ 1))
      hfval_diff
    have h1 := congrArg (fun L => L v) hcomp
    change mfderiv nativeModel 𝓘(ℝ, Euclidean4) Prod.fst q v =
      mfderiv nativeModel 𝓘(ℝ, Euclidean4) Prod.fst (collarBottom U w δ₀ h₀ q : P × unitInterval)
        (mfderiv nativeModel nativeModel (fun x => (collarBottom U w δ₀ h₀ x : P × unitInterval)) q v)
      at h1
    rw [hv_val, map_zero, mfderiv_fst] at h1
    exact h1
  have hv2 : v.2 = 0 := by
    let slice : Set.Icc (0 : ℝ) w → P × Set.Icc (0 : ℝ) w := fun a => (q.1, a)
    have hslice_diff : MDifferentiableAt (𝓡∂ 1) nativeModel slice q.2 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hslice_v : mfderiv (𝓡∂ 1) nativeModel slice q.2 v.2 = v := by
      have hpm := mfderiv_prodMk (I := 𝓡∂ 1) (I' := 𝓘(ℝ, Euclidean4)) (I'' := 𝓡∂ 1)
        (f := fun _ : Set.Icc (0 : ℝ) w => q.1) (g := id)
        mdifferentiableAt_const mdifferentiableAt_id (x := q.2)
      have h1 := congrArg (fun L => L v.2) hpm
      change mfderiv (𝓡∂ 1) nativeModel slice q.2 v.2 =
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, Euclidean4) (fun _ : Set.Icc (0 : ℝ) w => q.1) q.2 v.2,
          mfderiv (𝓡∂ 1) (𝓡∂ 1) id q.2 v.2) at h1
      rw [mfderiv_const, mfderiv_id] at h1
      exact h1.trans (Prod.ext hv1.symm rfl)
    let proj2 : P × unitInterval → ℝ := fun z => (z.2 : ℝ)
    have hproj2_diff : MDifferentiableAt nativeModel 𝓘(ℝ, ℝ) proj2
        (collarBottom U w δ₀ h₀ q : P × unitInterval) :=
      ((contMDiff_subtypeVal_Icc (n := ∞)).comp contMDiff_snd).mdifferentiableAt (by simp)
    have hzero : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
        (fun a : Set.Icc (0 : ℝ) w => (a : ℝ) * δ₀ q.1) q.2 v.2 = 0 := by
      have hcomp1 := mfderiv_comp q.2 (hproj2_diff.comp q hfval_diff) hslice_diff
      have hcomp2 := mfderiv_comp q hproj2_diff hfval_diff
      have h1 := congrArg (fun L => L v.2) hcomp1
      have h2 := congrArg (fun L => L v) hcomp2
      change mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun a : Set.Icc (0 : ℝ) w => (a : ℝ) * δ₀ q.1) q.2 v.2 =
        mfderiv nativeModel 𝓘(ℝ, ℝ) (proj2 ∘ fun x => (collarBottom U w δ₀ h₀ x : P × unitInterval))
          q (mfderiv (𝓡∂ 1) nativeModel slice q.2 v.2) at h1
      rw [h1, hslice_v]
      refine h2.trans ?_
      change mfderiv nativeModel 𝓘(ℝ, ℝ) proj2 (collarBottom U w δ₀ h₀ q : P × unitInterval)
        (mfderiv nativeModel nativeModel (fun x => (collarBottom U w δ₀ h₀ x : P × unitInterval)) q v)
        = 0
      rw [hv_val, map_zero]
    let t : ℝ := mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc (0 : ℝ) w → ℝ) q.2 v.2
    have hlin : (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
        (fun a : Set.Icc (0 : ℝ) w => (a : ℝ) * δ₀ q.1) q.2 v.2 : ℝ) = t * δ₀ q.1 := by
      have hmul_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r * δ₀ q.1) (q.2 : ℝ) :=
        ((contMDiff_id (n := ∞)).mul contMDiff_const).mdifferentiableAt (by simp)
      have hsub_diff : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ)
          (Subtype.val : Set.Icc (0 : ℝ) w → ℝ) q.2 :=
        (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp q.2 hmul_diff hsub_diff
      have h1 := congrArg (fun L => L v.2) hcomp
      change (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun a : Set.Icc (0 : ℝ) w => (a : ℝ) * δ₀ q.1) q.2 v.2 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r * δ₀ q.1) (q.2 : ℝ) t at h1
      rw [h1, mfderiv_eq_fderiv]
      have hfder : HasFDerivAt (fun r : ℝ => r * δ₀ q.1)
          (δ₀ q.1 • ContinuousLinearMap.id ℝ ℝ) (q.2 : ℝ) :=
        (hasFDerivAt_id (q.2 : ℝ)).mul_const (δ₀ q.1)
      rw [hfder.fderiv]
      show δ₀ q.1 * t = t * δ₀ q.1
      ring
    have hzero' : t * δ₀ q.1 = 0 := hlin.symm.trans hzero
    have ht0 : t = 0 := (mul_eq_zero.mp hzero').resolve_right (h₀ q.1).1.ne'
    exact mfderiv_subtypeVal_Icc_injective q.2 (ht0.trans (map_zero _).symm)
  exact Prod.ext hv1 hv2

theorem mfderiv_collarTop_injective {w : ℝ} [Fact (0 < w)] {δ₁ : U → ℝ}
    (hδ₁ : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ δ₁)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2)
    (q : U × Set.Icc (0 : ℝ) w) :
    Injective (mfderiv nativeModel nativeModel (collarTop U w δ₁ h₁) q) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hf_diff : MDifferentiableAt nativeModel nativeModel (collarTop U w δ₁ h₁) q :=
    (contMDiff_collarTop U hδ₁ h₁).mdifferentiableAt (by simp)
  have hfval_diff : MDifferentiableAt nativeModel nativeModel
      (fun x => (collarTop U w δ₁ h₁ x : P × unitInterval)) q :=
    (MDifferentiableAt.subtypeVal_comp_iff (U := CappedBoundary.cappedOpen U)
      (collarTop U w δ₁ h₁) q).mpr hf_diff
  have heq_mfd : mfderiv nativeModel nativeModel
      (fun x => (collarTop U w δ₁ h₁ x : P × unitInterval)) q =
      mfderiv nativeModel nativeModel (collarTop U w δ₁ h₁) q :=
    DifferentialGeometry.mfderiv_subtypeVal_comp (U := CappedBoundary.cappedOpen U)
      (collarTop U w δ₁ h₁) q
  have hv_val : mfderiv nativeModel nativeModel
      (fun x => (collarTop U w δ₁ h₁ x : P × unitInterval)) q v = 0 :=
    (congrArg (fun L => L v) heq_mfd).trans hv
  have hv1 : v.1 = 0 := by
    have hcomp := mfderiv_comp q (mdifferentiableAt_fst (I := 𝓘(ℝ, Euclidean4)) (I' := 𝓡∂ 1))
      hfval_diff
    have h1 := congrArg (fun L => L v) hcomp
    change mfderiv nativeModel 𝓘(ℝ, Euclidean4) ((Subtype.val : U → P) ∘ Prod.fst) q v =
      mfderiv nativeModel 𝓘(ℝ, Euclidean4) Prod.fst (collarTop U w δ₁ h₁ q : P × unitInterval)
        (mfderiv nativeModel nativeModel (fun x => (collarTop U w δ₁ h₁ x : P × unitInterval)) q v)
      at h1
    rw [hv_val, map_zero] at h1
    have hcomp2 := mfderiv_comp q
      (DifferentialGeometry.hasMFDerivAt_subtype_val (I := 𝓘(ℝ, Euclidean4)) U q.1).mdifferentiableAt
      (mdifferentiableAt_fst (I := 𝓘(ℝ, Euclidean4)) (I' := 𝓡∂ 1))
    rw [hcomp2, ContinuousLinearMap.comp_apply, DifferentialGeometry.mfderiv_subtype_val,
      mfderiv_fst] at h1
    exact h1
  have hv2 : v.2 = 0 := by
    let slice : Set.Icc (0 : ℝ) w → U × Set.Icc (0 : ℝ) w := fun a => (q.1, a)
    have hslice_diff : MDifferentiableAt (𝓡∂ 1) nativeModel slice q.2 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hslice_v : mfderiv (𝓡∂ 1) nativeModel slice q.2 v.2 = v := by
      have hpm := mfderiv_prodMk (I := 𝓡∂ 1) (I' := 𝓘(ℝ, Euclidean4)) (I'' := 𝓡∂ 1)
        (f := fun _ : Set.Icc (0 : ℝ) w => q.1) (g := id)
        mdifferentiableAt_const mdifferentiableAt_id (x := q.2)
      have h1 := congrArg (fun L => L v.2) hpm
      change mfderiv (𝓡∂ 1) nativeModel slice q.2 v.2 =
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, Euclidean4) (fun _ : Set.Icc (0 : ℝ) w => q.1) q.2 v.2,
          mfderiv (𝓡∂ 1) (𝓡∂ 1) id q.2 v.2) at h1
      rw [mfderiv_const, mfderiv_id] at h1
      exact h1.trans (Prod.ext hv1.symm rfl)
    let proj2 : P × unitInterval → ℝ := fun z => (z.2 : ℝ)
    have hproj2_diff : MDifferentiableAt nativeModel 𝓘(ℝ, ℝ) proj2
        (collarTop U w δ₁ h₁ q : P × unitInterval) :=
      ((contMDiff_subtypeVal_Icc (n := ∞)).comp contMDiff_snd).mdifferentiableAt (by simp)
    have hzero : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
        (fun a : Set.Icc (0 : ℝ) w => 1 - (a : ℝ) * δ₁ q.1) q.2 v.2 = 0 := by
      have hcomp1 := mfderiv_comp q.2 (hproj2_diff.comp q hfval_diff) hslice_diff
      have hcomp2 := mfderiv_comp q hproj2_diff hfval_diff
      have h1 := congrArg (fun L => L v.2) hcomp1
      have h2 := congrArg (fun L => L v) hcomp2
      change mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun a : Set.Icc (0 : ℝ) w => 1 - (a : ℝ) * δ₁ q.1) q.2 v.2 =
        mfderiv nativeModel 𝓘(ℝ, ℝ) (proj2 ∘ fun x => (collarTop U w δ₁ h₁ x : P × unitInterval))
          q (mfderiv (𝓡∂ 1) nativeModel slice q.2 v.2) at h1
      rw [h1, hslice_v]
      refine h2.trans ?_
      change mfderiv nativeModel 𝓘(ℝ, ℝ) proj2 (collarTop U w δ₁ h₁ q : P × unitInterval)
        (mfderiv nativeModel nativeModel (fun x => (collarTop U w δ₁ h₁ x : P × unitInterval)) q v)
        = 0
      rw [hv_val, map_zero]
    let t : ℝ := mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc (0 : ℝ) w → ℝ) q.2 v.2
    have hlin : (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
        (fun a : Set.Icc (0 : ℝ) w => 1 - (a : ℝ) * δ₁ q.1) q.2 v.2 : ℝ) = -(t * δ₁ q.1) := by
      have hmul_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => 1 - r * δ₁ q.1) (q.2 : ℝ) :=
        (contMDiff_const.sub ((contMDiff_id (n := ∞)).mul contMDiff_const)).mdifferentiableAt
          (by simp)
      have hsub_diff : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ)
          (Subtype.val : Set.Icc (0 : ℝ) w → ℝ) q.2 :=
        (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp q.2 hmul_diff hsub_diff
      have h1 := congrArg (fun L => L v.2) hcomp
      change (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun a : Set.Icc (0 : ℝ) w => 1 - (a : ℝ) * δ₁ q.1) q.2 v.2 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => 1 - r * δ₁ q.1) (q.2 : ℝ) t at h1
      rw [h1, mfderiv_eq_fderiv]
      have hfder : HasFDerivAt (fun r : ℝ => 1 - r * δ₁ q.1)
          (0 - (δ₁ q.1 • ContinuousLinearMap.id ℝ ℝ)) (q.2 : ℝ) :=
        (hasFDerivAt_const (1 : ℝ) (q.2 : ℝ)).sub ((hasFDerivAt_id (q.2 : ℝ)).mul_const (δ₁ q.1))
      rw [hfder.fderiv]
      show (0 : ℝ) - δ₁ q.1 * t = -(t * δ₁ q.1)
      ring
    have hzero' : t * δ₁ q.1 = 0 := neg_eq_zero.mp (hlin.symm.trans hzero)
    have ht0 : t = 0 := (mul_eq_zero.mp hzero').resolve_right (h₁ q.1).1.ne'
    exact mfderiv_subtypeVal_Icc_injective q.2 (ht0.trans (map_zero _).symm)
  exact Prod.ext hv1 hv2

end Poincare4D.A2G
